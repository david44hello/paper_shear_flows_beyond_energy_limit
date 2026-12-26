<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel verifies the proofs in the library. | Passed |
| nanoda | An independent proof checker verifies the proofs of the selected statements. | Passed |
| Comparator | The theorems proved by the library match all 22 selected Lean statements. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_shear_flows_beyond_energy_limit/
<!-- LIVE-LINKS-END -->

# Plane Couette, plane Poiseuille and pipe flow stay globally stable beyond the energy limit: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_shear_flows_beyond_energy_limit).

Theorem numbers as in version 4 of the paper.

All seven main theorems and Proposition 1 are proved in Lean 4. The 22 compared statements use the hypotheses of the paper and no extra results as assumptions. There are no custom axioms and no external computer checks taken on trust. The integer certificates are checked in Lean.

The mean pressure gradient is prescribed throughout. Theorem 4 concerns rotating plane Couette flow in a box with positive periods where every critical field is independent of the streamwise coordinate. For all rotation numbers `q` sufficiently close to `1/2`, the global and linear limits both equal `R_E / (2√(q(1-q)))`. The neighborhood depends only on the box.

The library also proves the energy method, the existence of Leray–Hopf solutions for all initial states in periodic domains, the meaning of the least energy limit and the calculation of Remark 1. These four results are outside the comparison.

For the infinite channel and pipe, Theorem 5 gives decay for every Leray–Hopf solution. Existence on those domains is outside this formalization. The Lean definition uses the integral equation tested against smooth, divergence-free fields that vanish near the walls. The paper tests against all of `V` and requires a time derivative locally in `L^{4/3}(V')`. The passage to this formulation by the usual Sobolev estimate and density is outside the formalization. Lean uses closures of the same test fields in the energy and dissipation norms to define `H` and `V`. The identification with the equivalent boundary descriptions in the paper is outside the proof.

The package omits Appendix A.5, the extension to other periods in Section 6 and several refinements around Theorem 4. These include the box conditions and separate decay rates discussed after the theorem, and the final instability statement of Appendix A.4 for the whole interval `0 < q < 1`. Other omissions include auxiliary regularity assertions, some numerical values in Tables 1–3, Remarks 2–5 and the simulations. The [proof guide](WHAT_TO_READ.md) lists them and explains where the proofs differ from those in the paper.

`RegistryChallenge.lean` is the one file with open proofs. It states the 22 compared theorems, with all definitions, for an independent check with `lake comparator`.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 32 distinct declarations across 32 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Every statement uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them for the 26 statements and the example for Theorem 4, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
