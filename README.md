# Plane Couette, plane Poiseuille and pipe flow stay globally stable beyond the energy limit

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/CVKKT.NFXKV  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25626908  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25547909  
**Hexagon Math:** https://hexagonmath.org/2612.07008

## Abstract

Below what Reynolds number does a flow return to its laminar state after a disturbance of any size? For three-dimensional disturbances the general answer has been the energy method of Reynolds (1895) and Orr (1907), beyond which some disturbances gain energy at first. For plane Couette, plane Poiseuille and pipe flow we know of no earlier proof that global stability in three dimensions extends further. We prove that it does: in every periodic channel or pipe they are globally stable somewhat beyond the energy limit of that domain. The harder result holds for all periods at once: for each flow we prove global stability up to one bound, strictly larger than the smallest energy limit over all periods. This bound also holds in the infinite channel or pipe, for solutions of finite energy. The bound comes from a compactness argument, which gives no value for it. The argument needs that the critical waves of the energy method are finitely many and simple; we prove this by hand for plane Couette flow and by rigorous computation for the other two. The idea is that just above the energy limit a large disturbance weakens the shear that feeds it, while the linearized flow soon carries a small one into a shape that loses energy. More generally, for a parallel flow whose profile depends only on the height in a periodic channel or on the radius in a periodic pipe, the energy limit is the limit of global stability if and only if it is also the limit of linear stability. Rigorous computations prove global stability up to 24.25 in a small periodic plane Couette cell (energy limit 20.73) and up to 87.3 in a short periodic pipe (energy limit 82.88).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32; pinned snapshot at [`v4.01`](https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/tree/v4.01/lean)). All seven main theorems and Proposition 1 are proved in Lean 4 using only Lean's three standard axioms, with no custom axioms, no step of this paper assumed, no external results assumed, and no external computer checks taken on trust. The 22 compared statements use the hypotheses of the paper and no extra results as assumptions, and the integer certificates are checked in Lean. The mean pressure gradient is prescribed throughout; Theorem 4 is proved for rotating plane Couette flow in a periodic box with positive periods where every critical field is independent of the streamwise coordinate, showing that for all rotation numbers `q` sufficiently close to `1/2` (neighborhood depending only on the box) the global and linear stability limits both equal `R_E / (2√(q(1-q)))`. Four additional results — the energy method, existence of Leray–Hopf solutions for all initial states in periodic domains, the meaning of the least energy limit `R*`, and the calculation of Remark 1 — are proved in the library outside the comparison. For the infinite channel and pipe, Theorem 5 gives decay for every Leray–Hopf solution while existence on those domains is outside this formalization; also outside the formalization are the standard Sobolev/density identifications of `H`, `V`, and the weak formulation (including `∂_t u ∈ L^{4/3}(V')`), Appendix A.5, the extension to other periods in Section 6, refinements around Theorem 4 (box conditions, separate decay rates, and the full-interval `0 < q < 1` instability statement of Appendix A.4), auxiliary regularity assertions, some numerical values in Tables 1–3, Remarks 2–5, and Section 7 simulations; see [`lean/README.md`](lean/README.md) and the [proof guide](lean/WHAT_TO_READ.md).

Theorem numbers as in version 4 of the paper.

Palomar entry (earlier `v3.03` package; `v4.01` update queued): https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000137&version=2

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_shear_flows_beyond_energy_limit/

## Contents

- `paper/shear_flows_beyond_energy_limit_v4.pdf`: the paper (v4, 44 pages).
- `paper/shear_flows_beyond_energy_limit_v4.tex`: its LaTeX source.
- `paper/figures/fig_size_against_R.pdf, paper/figures/fig_rotation.pdf, paper/figures/fig_two_curves.pdf, paper/figures/fig_runs.pdf`: the figures.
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
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 10:50:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981549** (`2026-12-25 11:52:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
