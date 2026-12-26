-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Frame
public import ShearStability.Near.Make
public import ShearStability.Existence.Injective
public import ShearStability.Paper.TheoremTwo

/-!
# The two projections in the channel
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {X Z : ℝ}

abbrev system (hX : 0 < X) (hZ : 0 < Z) (q : ℝ) : EnergySystem (Vel X Z) (Grad X Z) :=
  (couette X Z q).system (couette_admissible hX hZ q) trivial

theorem split_of_average (hX : 0 < X) (hZ : 0 < Z) (A : Average X Z) :
    ∃ M : Split (system hX hZ (1 / 2)), M.P = A.P ∧ M.J = A.J := by
  obtain ⟨hpp, hjj, hpj, hjp, hpV, hjV, hpH, hjH⟩ := Average.properties hX hZ A
  let R : Submodule ℝ (Vel X Z) :=
    LinearMap.range ((embVH (D X Z)).comp A.J).toLinearMap
  have hjEmb (v : Grad X Z) :
      R.topologicalClosure.starProjection (embVH (D X Z) v) = embVH (D X Z) (A.J v) := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact Submodule.le_topologicalClosure R ⟨v, rfl⟩
    · rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal']
      rintro _ ⟨w, rfl⟩
      change inner ℝ (embVH (D X Z) v - embVH (D X Z) (A.J v))
        (embVH (D X Z) (A.J w)) = 0
      rw [inner_sub_left, hjH v (A.J w), hjj w, sub_self]
  have htest (v : Grad X Z) :
      v ∈ (system hX hZ (1 / 2)).test ↔ ∃ f, Rep v f := Iff.rfl
  have hinner (v w : Grad X Z) :
      inner ℝ v w = inner ℝ (embVH (D X Z) v) (embVH (D X Z) w) +
        (system hX hZ (1 / 2)).dir v w := rfl
  refine ⟨{
    P := A.P
    J := A.J
    j := R.topologicalClosure.starProjection
    pp := hpp
    jj := hjj
    pj := hpj
    jp := hjp
    pV := hpV
    jV := hjV
    pH := hpH
    jH := R.topologicalClosure.inner_starProjection_left_eq_right
    jEmb := hjEmb
    jNorm := R.topologicalClosure.norm_starProjection_apply_le
    pTest := ?_
    jTest := ?_
    pDir := ?_
  }, rfl, rfl⟩
  · intro v hv
    obtain ⟨f, hf⟩ := (htest v).1 hv
    exact (htest (A.P v)).2 ⟨avg X f, A.mean hf⟩
  · intro v hv
    obtain ⟨f, hf⟩ := (htest v).1 hv
    exact (htest (A.J v)).2 ⟨first (avg X f), A.component hf⟩
  · intro v w
    have h := hpV v w
    rw [hinner (A.P v) w, hinner v (A.P w), hpH v w] at h
    exact add_left_cancel h

end ShearStability.Near

end
