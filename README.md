# Global stability of three-dimensional shear flows beyond the energy limit

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Preprint (MathPreprints):** [https://mathpreprints.org/CVKKT.NFXKV](https://mathpreprints.org/CVKKT.NFXKV)
**Zenodo (v1):** [https://doi.org/10.5281/zenodo.25547910](https://doi.org/10.5281/zenodo.25547910) (all versions: [https://doi.org/10.5281/zenodo.25547909](https://doi.org/10.5281/zenodo.25547909))
**GitHub (v1):** [https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/tree/v1](https://github.com/david44hello/paper_shear_flows_beyond_energy_limit/tree/v1)

## Abstract

Below which speed does a flow return to its smooth laminar state after a disturbance of any size? Since Reynolds in 1895 and Orr in 1907 the general proof for three-dimensional disturbances has been the energy method, which works as long as no disturbance can grow in energy even for a moment. Whether laminar flow is globally stable beyond this limit has remained open, as far as we know, for plane Couette, plane Poiseuille and pipe flow. We prove that it is, in periodic channels and pipes of any length and in infinitely long ones: up to a common Reynolds number strictly above the classical energy limit every disturbance of finite energy decays exponentially, at a rate that depends neither on its size nor on the length. We also settle when the energy method is exact: in periodic channels, with or without rotation about the spanwise axis, and in periodic pipes, the energy limit is the true limit of global stability if and only if it is also the limit of linear stability. The reason is physical. A disturbance can hold its energy only through its Reynolds stress; the stress changes the mean flow, and in the changed mean flow the disturbance must decay. The proof is constructive. Computations with rigorous error control, which also enter the result for all lengths of plane Poiseuille and pipe flow, give explicit bounds: the proven range of global stability grows by almost 17 percent for plane Couette flow in the periodic cell in which self-sustained turbulence is often studied, and by 5 percent for flow in a short pipe.

## Contents

- `paper/shear_flows_beyond_energy_limit_v1.pdf`: compiled PDF (`31` pages, v1).
- `paper/shear_flows_beyond_energy_limit.tex`: standalone LaTeX source (self-contained bibliography).
- `paper/figures/`: vector PDF figures (`fig_couette_decay.pdf`, `fig_rotating_onset.pdf`).
- `timestamps/`: cryptographic timestamp proofs (RFC 3161 + OpenTimestamps) committed immediately upon publication.
- `CITATION.cff` and `SHA256SUMS`: citation metadata and file checksums.

## Build

```bash
cd paper
pdflatex -interaction=nonstopmode shear_flows_beyond_energy_limit.tex
pdflatex -interaction=nonstopmode shear_flows_beyond_energy_limit.tex
pdflatex -interaction=nonstopmode shear_flows_beyond_energy_limit.tex
```

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 00:44:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981256** (`2026-12-23 01:11:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

## Acknowledgments

This work was done overwhelmingly by AI models, under author's supervision and steer, variously using Anthropic's Claude, OpenAI's ChatGPT and Google's Gemini. The author stands behind every result in this paper and assumes full responsibility for its correctness.

## Rights

All rights reserved. Copyright (C) 2026 Dave Goel.
