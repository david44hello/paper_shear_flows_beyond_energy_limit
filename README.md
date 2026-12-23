# Global stability of three-dimensional shear flows beyond the energy limit

Lean 4 proofs of the theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25547909](https://doi.org/10.5281/zenodo.25547909)).

The energy method shows that the laminar state of a parallel flow is globally stable below the energy limit $`R_E`$. The paper proves that plane Couette, plane Poiseuille and pipe flow are globally stable beyond it, for three-dimensional disturbances, in periodic channels and pipes of any length and in infinite ones, and it says for which flows the energy limit is exact. All statements here are about the actual objects: the incompressible Navier–Stokes equations for the disturbance of a parallel flow, divergence-free fields that vanish at the walls, and Leray–Hopf solutions of any size.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and twenty-four theorems. It imports Mathlib only. The library in `lean/ShearStability/` proves the theorems, and `lean/RegistrySolution.lean` collects them. No theorem takes a result of other authors as a hypothesis. All periods are positive.

1. **When the energy method is exact** (Theorem 1): `thm_iff`. For a parallel flow with a smooth nonconstant profile in a periodic channel, with or without rotation, or in a periodic pipe without rotation: $`R_G = R_E`$ if and only if $`R_L = R_E`$, if and only if the critical fields of the energy method contain an eigenvector of the skew part of the linearized operator. With `energy_method` (the facts of Section 2) and `leray_hopf_existence` (every initial state in $`H`$ has a Leray–Hopf solution at every positive viscosity), both for the same flows.
2. **Beyond the energy limit** (Theorem 2): `thm_shear`, for the same flows: $`R_G > R_E`$ for all periods if the profile has a nonzero slope at a wall and $`U'/2 - q`$ is not identically zero. The named cases: `thm_shear_pipe`, `thm_shear_couette` ($`q \ne 1/2`$), `thm_shear_poiseuille`, `thm_shear_channel` (every flow without rotation in a periodic channel, with a smooth profile and a nonzero slope at a wall).
3. **Rotating plane Couette flow** (Theorem 3): `thm_rot`. $`R_G > R_E`$ for every rotation number $`q \ne 1/2`$. For $`q = 1/2`$ both limits agree if and only if some nonzero critical field does not depend on $`x`$.
4. **One margin for all lengths** (Theorem 4): `thm_periods`, for a flow as in item 2 (nonzero slope at a wall, $`U'/2 - q`$ not identically zero) that meets the conditions (H1) and (H2) on the critical wavevectors. There are $`\delta > 0`$ and a positive rate $`\lambda`$ such that for $`0 < R \le R^* + \delta`$ every solution decays like $`\|u(t)\| \le 2 e^{-\lambda t} \|u(0)\|`$, for all periods and also in the infinite channel or pipe. `least_energy_limit` shows for every flow with a smooth nonconstant profile (without rotation in the pipe) that $`R^*`$ is the smallest energy limit over all periods.
5. **The conditions hold for the three classical flows** (Proposition 1): `prop_H1_couette`, `prop_H1_poiseuille`, `prop_H1_pipe`. So Theorem 4 holds for them without a further condition: `thm_periods_couette` (for $`q \ne 1/2`$), `thm_periods_poiseuille`, `thm_periods_pipe`. The bounds $`49.45 < R^* < 49.72`$ for plane Poiseuille flow and $`81.40 < R^* < 81.60`$ for pipe flow, with ranges for the critical wavevectors: `prop_H1_poiseuille_numbers`, `prop_H1_pipe_numbers`.
6. **Explicit bounds** (Theorems 5 and 6): `thm_numbers`, plane Couette flow without rotation with spanwise period $`1.2\pi`$ and streamwise period $`1.75\pi, 2\pi, 3\pi, 4\pi`$ is globally stable for $`0 < R \le 24.25, 23.63, 22.07, 21.50`$. `numbers_beyond_energy_limit` shows that these values exceed $`R_E`$ by the factors $`1.169, 1.139, 1.064, 1.037`$ at least. `thm_pipe`, pipe flow with period $`2\pi/a_0`$, $`a_0 = 5/2, 1, 5/8, 1/2, 5/16`$, is globally stable for $`0 < R \le 87.3, 82.7, 82.3, 82.2, 82.0`$. `pipe_beyond_energy_limit` shows that these values exceed $`R_E`$ by the factors $`1.053, 1.014, 1.008, 1.008, 1.005`$ at least.
7. **A field that can be checked by hand** (Section 4): `hand_field`.

The guide in the [`lean` folder](lean/README.md) explains the definitions, the structure of the proofs, where they take another route than the paper, and what is not formalized.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
