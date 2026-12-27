# The Birch and Swinnerton-Dyer Rank Conjecture Proven Over CM Fields and for Nonabelian Artin Twists

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/IMNSY.VSTZD  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25607795  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25494519

## Abstract

We prove the Birch and Swinnerton-Dyer rank equality for every elliptic curve over every CM number field, with no restriction on the j-invariant or on descent to a totally real subfield. For any elliptic curve E without complex multiplication over a totally real or CM field F, and any finite Galois extension P/F that is abelian over a Galois totally real or CM intermediate field, we also prove the Birch–Swinnerton-Dyer–Deligne–Gross conjecture for every complex representation ρ of Gal(P/F): the intertwining dimension dim_C Hom_{Gal(P/F)}(ρ, E(P) ⊗_Z C) equals ord_{s=1} L(E/F, ρ, s). This includes arbitrary nonsolvable totally real and CM Galois extensions and removes every rationality condition on the character of ρ. We combine Frobenius permutations of conjugate embeddings with character projectors inside an arithmetic intersection framework, prove rationality of the constructed points using all degree-one places, and lift from cyclic subgroups by linear induction. The leading coefficient formula remains open.

## Contents

- `paper/bsd_rank_cm_equivariant_v2.pdf`: the paper (v2, 22 pages).
- `paper/bsd_rank_cm_equivariant_v2.tex`: its LaTeX source.
- `paper/fig1_bsd_cm_equivariant.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 formalization (`lean/`), Comparator challenge (`comparator/`), and repository documentation: Copyright (C) Dave Goel 2026–now, licensed under the Apache License, Version 2.0 (`LICENSE-APACHE`). See `LICENSE` for full repository licensing terms.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd_rank_cm_equivariant/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd_rank_cm_equivariant/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-21 15:09:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981080** (`2026-12-21 15:38:23 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd_rank_cm_equivariant/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd_rank_cm_equivariant/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 17:12:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981456** (`2026-12-24 17:52:55 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
