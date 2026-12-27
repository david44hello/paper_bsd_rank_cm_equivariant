#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
# kernel_replay.sh — independent kernel replay for BSDRankCM:
#   (a) per-module native leanchecker replay over all 13 leaf BSDRankCM.* modules
#       (plus verification that root BSDRankCM declares 0 constants),
#   (b) split-file enumeration via readModuleDataParts (handling .olean/.olean.server/.olean.private,
#       nameLiteral escaping, and isUnsafe/isPartial filtering) + full leanexport,
#   (c) independent external export kernel checkers (each exits non-zero on failure).
# Use `--test` to verify fail-closed control flow on an intentional failing checker.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

run_checked() {
  local label="$1"
  shift
  local rc=0
  "$@" || rc=$?
  if [[ "$rc" -ne 0 ]]; then
    echo "FAIL $label (exit $rc)" >&2
    return "$rc"
  fi
  echo "PASS $label"
}

if [[ "${1:-}" == "--test" ]]; then
  if run_checked "intentional-fail" false >/dev/null 2>&1; then
    echo "FAIL: --test expected non-zero exit on failing checker" >&2
    exit 1
  fi
  echo "PASS --test: failing checker aborts with non-zero exit."
  exit 0
fi

LIB_NAME="BSDRankCM"
LEAF_MODULES=(
  BSDRankCM.Defs.CyclicSpan
  BSDRankCM.Defs.AnalyticEngine
  BSDRankCM.Defs.DirectionAlgebra
  BSDRankCM.Defs.DescentRelations
  BSDRankCM.Defs.ArithmeticObjects
  BSDRankCM.Defs.ExternalInputs
  BSDRankCM.Proofs.CyclicSpan
  BSDRankCM.Proofs.AnalyticEngine
  BSDRankCM.Proofs.DirectionAlgebra
  BSDRankCM.Proofs.DescentRelations
  BSDRankCM.Proofs.Witnesses
  BSDRankCM.Proofs.PaperMain
  BSDRankCM.Paper.Statements
)

WORK_DIR=".lake/kernel_replay/run.$(date +%Y%m%d_%H%M%S)"
mkdir -p "$WORK_DIR"

echo "== (a) Per-module native leanchecker replay (13 leaf modules) =="
for mod in "${LEAF_MODULES[@]}"; do
  run_checked "leanchecker $mod" lake env leanchecker "$mod"
done

echo "== (b) Split-file enumeration via readModuleDataParts and full leanexport =="
cat > "$WORK_DIR/ListConstants.lean" <<'EOF'
import Lean
open Lean

def nameLiteral (name : Name) : Except String String := do
  let parts ← name.componentsRev.reverse.mapM fun
    | .str _ part => match Name.escapePart part with
      | some escaped => pure escaped
      | none => throw s!"cannot write {name} as a name literal"
    | .num _ index => pure (toString index)
    | .anonymous => throw s!"anonymous component in {name}"
  return ".".intercalate parts

def main (oleanFiles : List String) : IO Unit := do
  for file in oleanFiles do
    let server : System.FilePath := file ++ ".server"
    let privateFile : System.FilePath := file ++ ".private"
    let split ← server.pathExists
    unless split == (← privateFile.pathExists) do
      throw (IO.userError s!"missing counterpart artifact for {file}")
    let files : Array System.FilePath :=
      if split then #[file, server, privateFile] else #[file]
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back?
      | throw (IO.userError s!"incomplete module data for {file}")
    unless data.isModule == split do
      throw (IO.userError s!"wrong module mode for {file}")
    for info in data.constants do
      if info.isUnsafe || info.isPartial then
        IO.eprintln s!"skipped unsafe/partial: {info.name}"
      else
        match nameLiteral info.name with
        | .ok literal => IO.println literal
        | .error message => throw (IO.userError message)
EOF

OLEAN_ROOT=".lake/build/lib/lean"
ROOT_COUNT=$(lake env lean --run "$WORK_DIR/ListConstants.lean" "$OLEAN_ROOT/BSDRankCM.olean" | wc -l)
if [[ "$ROOT_COUNT" -ne 0 ]]; then
  echo "FAIL: expected 0 constants in root BSDRankCM.olean, found $ROOT_COUNT" >&2
  exit 1
fi
echo "PASS root BSDRankCM.olean declares 0 constants."

LEAF_OLEANS=()
for mod in "${LEAF_MODULES[@]}"; do
  LEAF_OLEANS+=("$OLEAN_ROOT/${mod//./\/}.olean")
done

lake env lean --run "$WORK_DIR/ListConstants.lean" "${LEAF_OLEANS[@]}" | LC_ALL=C sort -u > "$WORK_DIR/constants.txt"
COUNT=$(wc -l < "$WORK_DIR/constants.txt")
echo "Listed $COUNT safe declarations across all 13 leaf $LIB_NAME modules."
if [[ "$COUNT" -eq 0 ]]; then
  echo "FAIL: no safe $LIB_NAME declarations listed." >&2
  exit 1
fi

EXPORT_FILE="$WORK_DIR/${LIB_NAME}_export.ndjson"
mapfile -t CONSTS < "$WORK_DIR/constants.txt"
lake env leanexport "$LIB_NAME" -- "${CONSTS[@]}" > "$EXPORT_FILE"
echo "Exported $(wc -l < "$EXPORT_FILE") NDJSON records to $EXPORT_FILE."

echo "== (c) Independent export kernel checkers =="
run_checked "leanchecker --from-export" lake env leanchecker --from-export "$EXPORT_FILE"
run_checked "leanchecker-paranoid --from-export" lake env leanchecker-paranoid --from-export "$EXPORT_FILE"
run_checked "lean4lean --import" lake env lean4lean --import "$EXPORT_FILE"
run_checked "con-leche --verified" lake env con-leche --verified "$EXPORT_FILE"
run_checked "con-ron --verified" lake env con-ron --verified "$EXPORT_FILE"

NANODA_STATUS="SKIPPED (nanoda_bin not found on PATH)"
if NANODA_BIN="$(lake env which nanoda_bin 2>/dev/null || command -v nanoda_bin 2>/dev/null || true)" && [[ -n "$NANODA_BIN" ]]; then
  cat > "$WORK_DIR/nanoda.json" <<EOF
{
  "export_file_path": "$PWD/$EXPORT_FILE",
  "use_stdin": false,
  "num_threads": ${LEAN_NUM_THREADS:-4},
  "stack_size_bytes": 67108864,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
EOF
  run_checked "nanoda_bin ($NANODA_BIN)" "$NANODA_BIN" "$WORK_DIR/nanoda.json"
  NANODA_STATUS="PASS ($NANODA_BIN)"
else
  echo "SKIPPED nanoda_bin: not found on PATH (standalone nanoda run separately when installed)."
fi

echo "SUMMARY: 5/5 required export checkers PASS; nanoda_bin: $NANODA_STATUS."
