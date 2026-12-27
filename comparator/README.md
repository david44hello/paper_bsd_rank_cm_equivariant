# Comparator Challenge Package (`BSDRankCM`)

This directory contains the standalone `lake comparator` challenge specification for the 30 mapped declarations of `BSDRankCM`:

- `Challenge.lean`: Exact statement signatures matching `../lean/BSDRankCM/Paper/Statements.lean` with open `sorry` proof bodies.
- `comparator.json`: Theorem list (30 declarations), permitted axioms (`propext`, `Classical.choice`, `Quot.sound`), and `enable_nanoda: true`.
- `lakefile.toml`: Combined build configuration for `Challenge` and `BSDRankCM`.

To judge a solution against the challenge from a workspace containing `Challenge.lean`, `comparator.json`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, and `BSDRankCM`:
```bash
lake comparator --config=comparator.json
lake comparator --config=comparator.json --paranoid
```
