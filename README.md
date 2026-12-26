# Plane Couette, plane Poiseuille and pipe flow stay globally stable beyond the energy limit

Lean 4 proofs of Theorems 1 to 7 and Proposition 1 of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25547909](https://doi.org/10.5281/zenodo.25547909)), with the numbers of version 4. Theorem 4 is new in version 3. The present Theorems 5, 6 and 7 are Theorems 4, 5 and 6 of versions 1 and 2.

The energy method shows that the laminar state of a parallel flow is globally stable below the energy limit $`R_E`$. The paper proves that plane Couette flow without rotation, plane Poiseuille flow without rotation and pipe flow are globally stable beyond it, for three-dimensional disturbances, in periodic channels and pipes of any length and in infinite ones (there Lean proves that every solution decays, not that solutions exist), and it says for which flows the energy limit is exact. All statements here are about the actual objects: the incompressible Navier–Stokes equations for the disturbance of a parallel flow, divergence-free fields with zero normal component in the energy space and the no-slip condition in the dissipation space, and Leray–Hopf solutions of any size.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and twenty-two theorems. It imports Mathlib only. The library in `lean/ShearStability/` proves the theorems, and `lean/RegistrySolution.lean` collects them. No theorem takes a result of other authors as a hypothesis. All periods are positive. The mean pressure gradient is prescribed. Lengths are in units of half the channel width or of the pipe radius, $`R = 1/\nu`$, and $`\|u\|`$ is the $`L^2`$ norm. Plane Couette flow is $`U = y`$, plane Poiseuille flow $`U = 1 - y^2`$, pipe flow $`U = 1 - r^2`$. Rotation with the number $`q`$ adds the force $`q\,(v, -u, 0)`$ to the equation of the disturbance $`(u, v, w)`$.

1. **When the energy method is exact** (Theorem 1): `thm_iff`. For a parallel flow in a periodic channel with or without rotation, or in a periodic pipe without rotation, take a profile smooth and nonconstant on the physical interval (as a function of the squared radius in a pipe): $`R_G = R_E`$ if and only if $`R_L = R_E`$, if and only if the critical fields of the energy method contain an eigenvector of the skew part of the linearized operator (complex fields are allowed).
2. **Beyond the energy limit** (Theorem 2): `thm_shear`, for the same flows: $`R_G > R_E`$ for all periods if the profile has a nonzero slope at a wall and $`U'/2 - q`$ is not identically zero. The named cases: `thm_shear_pipe`, `thm_shear_couette` ($`q \ne 1/2`$), `thm_shear_poiseuille`, `thm_shear_channel` (every flow without rotation in a channel with positive periods, a profile smooth on `[-1,1]` and a nonzero slope at a wall).
3. **Rotating plane Couette flow** (Theorem 3): `thm_rot`. $`R_G > R_E`$ for every rotation number $`q \ne 1/2`$. For $`q = 1/2`$ `R_G = R_E` if and only if some nonzero critical field does not depend on $`x`$.
4. **Near half rotation** (Theorem 4), `thm_nearhalf`. In a periodic plane Couette box with every critical field independent of the streamwise coordinate, the global and linear limits both equal $`R_E/(2\sqrt{q(1-q)})`$ for all $`q`$ sufficiently close to $`1/2`$. The neighborhood depends only on the box.
5. **One margin for all lengths** (Theorem 5): `thm_periods`, for an admissible flow in a periodic or infinite domain (nonzero slope at a wall, $`U'/2 - q`$ not identically zero) that meets the condition (H): the supremum $`\nu^* = 1/R^*`$ is attained at finitely many wavevectors, none of them zero, and is a simple eigenvalue at each of them. There are $`\delta > 0`$ and a positive rate $`\lambda`$ such that for $`0 < R \le R^* + \delta`$ at every nonnegative time each solution satisfies $`\|u(t)\| \le 2 e^{-\lambda t} \|u(0)\|`$, for all positive periods in the same geometry and in its infinite counterpart.
6. **The condition holds for the three classical flows** (Proposition 1): `prop_H1_couette`, `prop_H1_poiseuille`, `prop_H1_pipe`. So Theorem 5 holds for them without a further condition: `thm_periods_couette` (for $`q \ne 1/2`$), `thm_periods_poiseuille` (every rotation number), `thm_periods_pipe`. The bounds $`20.66 < R^* < 20.67`$ for plane Couette flow, $`49.60 < R^* < 49.70`$ for plane Poiseuille flow and $`81.40 < R^* < 81.55`$ for pipe flow, with the form of the critical wavevectors ($`a = 0`$ in the plane flows, angular number $`\pm1`$ in the pipe): `prop_H1_couette_numbers`, `prop_H1_poiseuille_numbers`, `prop_H1_pipe_numbers`.
7. **Explicit bounds** (Theorems 6 and 7): `thm_numbers`, plane Couette flow without rotation with spanwise period $`1.2\pi`$ and streamwise period $`1.75\pi, 2\pi, 3\pi, 4\pi`$ is globally stable for $`0 < R \le 24.25, 23.63, 22.07, 21.50`$. `numbers_beyond_energy_limit` shows that these values exceed $`R_E`$ by the factors $`1.169, 1.139, 1.064, 1.037`$ at least. `thm_pipe`, pipe flow with period $`2\pi/a_0`$, $`a_0 = 5/2, 1, 5/8, 1/2, 5/16`$, is globally stable for $`0 < R \le 87.3, 82.7, 82.3, 82.2, 82.0`$. `pipe_beyond_energy_limit` shows that these values exceed $`R_E`$ by the factors $`1.053, 1.014, 1.008, 1.008, 1.005`$ at least.

The library also proves four supporting results outside the comparison. They are `leray_hopf_existence` for the same periodic flows as in Theorem 1, `energy_method` for those flows, `least_energy_limit` for the flows of Section 2 and `hand_field` for the calculation in Remark 1.

The guide in the [`lean` folder](lean/README.md) explains the definitions, the structure of the proofs, where they take another route than the paper, and what is not formalized.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
