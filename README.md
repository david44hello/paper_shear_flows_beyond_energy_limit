# Global stability of three-dimensional shear flows beyond the energy limit

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/CVKKT.NFXKV  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25588197  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25547909

## Abstract

Below what Reynolds number does a flow return to its laminar state after a disturbance of any size? For three-dimensional disturbances the general answer has been the energy method of Reynolds (1895) and Orr (1907), which works up to the energy limit, beyond which some disturbances gain energy, at least for a moment. Whether global stability extends further was open. We prove that it does for plane Couette, plane Poiseuille and pipe flow. For each of them it holds up to one Reynolds number above the smallest energy limit, the same for every length, infinite ones included. The proof gives no value for it, and for the last two flows it needs computer assistance. Physically, a large disturbance weakens the shear that feeds it, and a small one is soon carried into a shape that loses energy. In a given periodic channel or pipe the energy limit is the true one if and only if linear instability starts at it. Rigorous computations raise the guaranteed Reynolds number from 20.73 to 24.25 for plane Couette flow in a small periodic cell, and by 5 percent for a short periodic pipe.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/tree/main/lean . All main theorems but Theorem 4 are proved in Lean, with no step of this paper and no result of the literature assumed: Theorems 1–3 and 5–7 and Proposition 1. Theorem 4, which is new in version 3, is not proved in Lean yet. The proved results are stated in 25 theorems and checked with lake comparator using nanoda 0.4.32. These also cover the energy method and the field of Section 2, the existence of Leray–Hopf solutions in periodic channels and pipes, the fact that R* is the smallest energy limit over all periods, the bounds for R* after Proposition 1, and lower bounds for the ratios R_c/R_E in Tables 2 and 3, with the upper bounds for R_E in the caption of Table 3. Some proofs take another route: Theorem 1 with a functional in place of Lemma 3, and Theorems 6 and 7, Proposition 1 for plane Poiseuille and pipe flow and the lower bounds for R* with integer certificates, checked by Lean's kernel, in place of the finite matrices of Appendices C and D. Also not formalized: the property ∂_t u ∈ L^(4/3)(V′) of solutions, that H and V are the closures of smooth fields by which Lean defines them, the explicit size of the ball in Lemma 4, the existence of solutions in the infinite channel and pipe, formula (23) and the sentence on very narrow boxes after Theorem 3, the energy identity in Remark 1, Table 1, the last column of Table 2, the decimals of R_E in Tables 2 and 3 and its wavenumbers in Table 2, the value 91.04 in Section 6, the smoothness and zero average of the critical fields in Lemma 1, Remarks 2–5, and Section 7.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000137&version=2

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_shear_flows_beyond_energy_limit/

## Contents

- `paper/shear_flows_beyond_energy_limit_v3.pdf`: the paper (v3, 37 pages).
- `paper/shear_flows_beyond_energy_limit_v3.tex`: its LaTeX source.
- `paper/figures/fig_size_against_R.pdf, paper/figures/fig_rotation.pdf, paper/figures/fig_two_curves.pdf, paper/figures/fig_couette_decay.pdf, paper/figures/fig_rotating_onset.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 00:44:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981256** (`2026-12-23 01:11:44 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 03:54:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981388** (`2026-12-24 04:19:06 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 05:12:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981399** (`2026-12-24 05:59:36 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
