# Global stability of three-dimensional shear flows beyond the energy limit

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/CVKKT.NFXKV  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25581561  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25547909

## Abstract

Below which speed does a flow return to its smooth laminar state after a disturbance of any size? Since Reynolds in 1895 and Orr in 1907 the general proof for three-dimensional disturbances has been the energy method, which works as long as no disturbance can grow in energy even for a moment. Whether laminar flow is globally stable beyond this limit has remained open, as far as we know, for plane Couette, plane Poiseuille and pipe flow. We prove that it is, in periodic channels and pipes of any length and in infinitely long ones: up to a common Reynolds number strictly above the classical energy limit every disturbance of finite energy decays exponentially, at a rate that depends neither on its size nor on the length. We also settle when the energy method is exact: in periodic channels, with or without rotation about the spanwise axis, and in periodic pipes, the energy limit is the true limit of global stability if and only if it is also the limit of linear stability. The reason is physical. A disturbance can hold its energy only through its Reynolds stress; the stress changes the mean flow, and in the changed mean flow the disturbance must decay. The proof constructs Lyapunov functionals. Computations with rigorous error control, which also enter the result for all lengths of plane Poiseuille and pipe flow, give explicit bounds: the proven range of global stability grows by almost 17 percent for plane Couette flow in the periodic cell in which self-sustained turbulence is often studied, and by 5 percent for flow in a short pipe.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). Theorems 1–6 and Proposition 1 are proved in Lean for Leray–Hopf solutions of the Navier–Stokes equations, with no step of this paper and no result of the literature assumed. The existence of these solutions in periodic channels and pipes is proved as well, and so are the bounds for R* after Proposition 1 and lower bounds for the ratios R_c/R_E in Tables 2 and 3. Some proofs take another route: Theorem 1 without Lemmas 1, 2 and 5, Theorem 4 without the use of (H2), and Theorems 5 and 6 and Proposition 1 with integer certificates, checked by Lean's kernel, in place of ball arithmetic. Not formalized: the existence of solutions in the infinite channel and pipe, formula (24) and the sentence on very narrow boxes after Theorem 3, the energy identity for the field in Section 4, the exact number, the position and the nondegeneracy of the critical wavevectors, the bounds 20.60 < R* < 20.70, R* < 49.70 and R* < 81.55 and the narrower ranges of wavevectors in Appendix C, Table 1, the last column of Table 2, the decimals of R_E, the remarks, and Section 7.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_shear_flows_beyond_energy_limit/

## Contents

- `paper/shear_flows_beyond_energy_limit_v2.pdf`: the paper (v2, 31 pages).
- `paper/shear_flows_beyond_energy_limit_v2.tex`: its LaTeX source.
- `paper/figures/fig_couette_decay.pdf, paper/figures/fig_rotating_onset.pdf`: the figures.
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
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 03:54:17 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-24 03:54 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
