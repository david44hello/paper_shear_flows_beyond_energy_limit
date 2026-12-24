# Global stability of three-dimensional shear flows beyond the energy limit: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_shear_flows_beyond_energy_limit).

This folder proves Theorems 1, 2, 3, 5, 6 and 7 and Proposition 1 of the paper in Lean 4 (numbers of version 3), for the objects of the paper itself: parallel flows in channels and pipes, divergence-free disturbances that vanish at the walls, and Leray–Hopf solutions of the Navier–Stokes equations for the disturbance.

Theorem 4 is not formalized. Theorem 4 is new in version 3. The present Theorems 5, 6 and 7 are Theorems 4, 5 and 6 of versions 1 and 2.

No result of other authors is assumed. The existence of Leray–Hopf solutions, which the paper cites, is proved here too, for periodic channels and pipes (`leray_hopf_existence`). The computations with rigorous error bounds of the paper are replaced by certificates in integers that Lean's kernel checks.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements, the places where a proof takes another route than the paper, and what is not formalized.

`RegistryChallenge.lean` is the one file with open proofs. It states the 25 compared theorems, with all definitions, for an independent check with `lake comparator`.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 30 distinct declarations across 30 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Every statement uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them for the 25 statements, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
