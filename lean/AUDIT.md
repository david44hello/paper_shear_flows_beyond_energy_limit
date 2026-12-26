# Kernel axiom audit

Lean reported dependencies for 32 distinct declarations in 32 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ShearStability.Abstract.EnergySystem.eventually_small` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.Abstract.EnergySystem.stable_of_trap` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.Abstract.EnergySystem.trap_of_shift` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.Abstract.gronwall_jump` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.Near.short_box` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.ShearFlow.exists_shiftV` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.energy_method` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.hand_field` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.least_energy_limit` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.leray_hopf_existence` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.numbers_beyond_energy_limit` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.pipe_beyond_energy_limit` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.prop_H1_couette` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.prop_H1_couette_numbers` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.prop_H1_pipe` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.prop_H1_pipe_numbers` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.prop_H1_poiseuille` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.prop_H1_poiseuille_numbers` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.thm_iff` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.thm_nearhalf` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.thm_numbers` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.thm_periods` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.thm_periods_couette` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.thm_periods_pipe` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.thm_periods_poiseuille` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.thm_pipe` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.thm_rot` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.thm_shear` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.thm_shear_channel` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.thm_shear_couette` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.thm_shear_pipe` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShearStability.thm_shear_poiseuille` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
