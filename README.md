# The Birch and Swinnerton-Dyer Rank Conjecture Over CM Fields and the Equivariant Rank Formula for Nonabelian Extensions

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v1 (December 21, 2026, 15:05 UTC)  
**Zenodo DOI:** https://doi.org/10.5281/zenodo.25494520 (latest version: https://doi.org/10.5281/zenodo.25494519)  
**MSC 2020:** 11G40 (Primary); 11G05, 11F80, 11R42 (Secondary)

## Summary

We prove the Birch and Swinnerton-Dyer rank equality for every elliptic curve over every CM number field, without a descent hypothesis. For an elliptic curve without complex multiplication over a totally real or CM field F we also prove the Birch–Swinnerton-Dyer–Deligne–Gross conjecture for every complex representation of Gal(P/F), whenever P/F is finite Galois and P is abelian over a totally real or CM intermediate field Galois over F. This includes arbitrary nonsolvable totally real and CM Galois extensions. The multiplicity of each irreducible representation in the Mordell–Weil group equals the central order of the corresponding Artin twist, with no rationality restriction on its character. We extend Chandler's arithmetic intersection argument by placing character projectors on stabilizers of embeddings, proving descent at individual degree-one places and then applying induction. The analytic inputs are completed L-function theorems from potential automorphy. The leading coefficient formula remains open.

## Contents

- `bsd_rank_cm_equivariant_v1.pdf` — Preprint PDF (18 pages).
- `bsd_rank_cm_equivariant_v1.tex` — Self-contained LaTeX source (`amsart`, builds cleanly with `pdflatex`).
- [`timestamps/`](https://github.com/david44hello/paper_bsd_rank_cm_equivariant/tree/main/timestamps) — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps).

## Build Instructions

```bash
pdflatex -interaction=nonstopmode bsd_rank_cm_equivariant_v1.tex
pdflatex -interaction=nonstopmode bsd_rank_cm_equivariant_v1.tex
```

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-21 15:09:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981080** (`2026-12-21 15:38:23 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
