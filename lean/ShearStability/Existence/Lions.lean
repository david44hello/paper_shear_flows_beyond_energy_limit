-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic
public import ShearStability.Existence.WeakLimit

/-!
# The inequality of Lions for a compact operator
-/

@[expose] public section

namespace ShearStability.Existence

open Set Filter Topology

private theorem lions_eq_zero_of_total_inner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ → H}
    (hd : Dense (Submodule.span ℝ (range d) : Set H))
    {z : H} (hz : ∀ i, inner ℝ z (d i) = 0) :
    z = 0 := by
  let Z : Submodule ℝ H :=
    { carrier := {h : H | inner ℝ z h = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change inner ℝ z (a + b) = 0
        rw [inner_add_right, ha, hb, add_zero]
      smul_mem' := by
        intro a b hb
        change inner ℝ z (a • b) = 0
        rw [inner_smul_right, hb, mul_zero] }
  have hspan :
      (Submodule.span ℝ (range d) : Set H) ⊆ (Z : Set H) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hz i
  have hclosed : IsClosed (Z : Set H) := by
    change IsClosed {h : H | inner ℝ z h = (0 : ℝ)}
    exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hzclosure :
      z ∈ closure (Submodule.span ℝ (range d) : Set H) := by
    rw [hd.closure_eq]
    exact Set.mem_univ z
  have hzmem : z ∈ (Z : Set H) :=
    (closure_minimal hspan hclosed) hzclosure
  have hzself : inner ℝ z z = 0 := hzmem
  exact inner_self_eq_zero.mp hzself

private theorem lions_normalize_bad_vector
    {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : V →L[ℝ] H} {d : ℕ → H}
    {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} {C : ℝ} (hC : 0 ≤ C) {v : V}
    (hbad :
      ε * ‖v‖ ^ 2 +
          C * ∑ i ∈ Finset.range N, inner ℝ (T v) (d i) ^ 2 <
        ‖T v‖ ^ 2) :
    ∃ u : V,
      ‖T u‖ = 1 ∧
      ε * ‖u‖ ^ 2 < 1 ∧
      C * ∑ i ∈ Finset.range N, inner ℝ (T u) (d i) ^ 2 < 1 := by
  have hsum :
      0 ≤ ∑ i ∈ Finset.range N, inner ℝ (T v) (d i) ^ 2 := by
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hepspart : 0 ≤ ε * ‖v‖ ^ 2 :=
    mul_nonneg (le_of_lt hε) (sq_nonneg _)
  have hCpart :
      0 ≤ C * ∑ i ∈ Finset.range N, inner ℝ (T v) (d i) ^ 2 :=
    mul_nonneg hC hsum
  have hTv : 0 < ‖T v‖ := by
    have hsq : 0 < ‖T v‖ ^ 2 :=
      lt_of_le_of_lt (add_nonneg hepspart hCpart) hbad
    nlinarith [norm_nonneg (T v)]
  have hepsbad : ε * ‖v‖ ^ 2 < ‖T v‖ ^ 2 := by
    linarith only [hbad, hCpart]
  have hCbad :
      C * ∑ i ∈ Finset.range N, inner ℝ (T v) (d i) ^ 2 <
        ‖T v‖ ^ 2 := by
    linarith only [hbad, hepspart]
  let u : V := ‖T v‖⁻¹ • v
  have hTu : T u = ‖T v‖⁻¹ • T v := by
    dsimp [u]
    exact T.map_smul _ _
  have hunit : ‖T u‖ = 1 := by
    rw [hTu, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hTv)]
    exact inv_mul_cancel₀ (ne_of_gt hTv)
  have hnormu : ‖u‖ ^ 2 = ‖v‖ ^ 2 / ‖T v‖ ^ 2 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hTv), mul_pow, inv_pow, div_eq_mul_inv]
    ring
  have hcoord (i : ℕ) :
      inner ℝ (T u) (d i) ^ 2 =
        inner ℝ (T v) (d i) ^ 2 / ‖T v‖ ^ 2 := by
    rw [hTu, real_inner_smul_left, mul_pow, inv_pow, div_eq_mul_inv]
    ring
  have hsumu :
      (∑ i ∈ Finset.range N, inner ℝ (T u) (d i) ^ 2) =
        (∑ i ∈ Finset.range N, inner ℝ (T v) (d i) ^ 2) /
          ‖T v‖ ^ 2 := by
    simp_rw [hcoord]
    rw [Finset.sum_div]
  refine ⟨u, hunit, ?_, ?_⟩
  · rw [hnormu, ← mul_div_assoc]
    exact (div_lt_one (sq_pos_of_pos hTv)).mpr hepsbad
  · rw [hsumu, ← mul_div_assoc]
    exact (div_lt_one (sq_pos_of_pos hTv)).mpr hCbad

private theorem lions_compact_positive_sum
    {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ → H}
    (hd : Dense (Submodule.span ℝ (range d) : Set H))
    {K : Set H} (hK : IsCompact K)
    (hzero : ∀ z ∈ K, z ≠ 0) :
    ∃ N : ℕ, ∀ z ∈ K,
      0 < ∑ i ∈ Finset.range N, inner ℝ z (d i) ^ 2 := by
  classical
  have hopen (i : ℕ) :
      IsOpen {z : H | inner ℝ z (d i) ≠ 0} := by
    exact
      (isClosed_eq
        (continuous_id.inner continuous_const) continuous_const).isOpen_compl
  have hcover :
      K ⊆ ⋃ i : ℕ, {z : H | inner ℝ z (d i) ≠ 0} := by
    intro z hz
    by_contra hn
    apply hzero z hz
    apply lions_eq_zero_of_total_inner hd
    intro i
    by_contra hi
    exact hn (Set.mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun i : ℕ => {z : H | inner ℝ z (d i) ≠ 0})
    hopen hcover
  let N : ℕ := s.sup id + 1
  refine ⟨N, ?_⟩
  intro z hz
  have hzcover := hs hz
  simp only [Set.mem_iUnion] at hzcover
  rcases hzcover with ⟨i, his, hi⟩
  have hi0 : inner ℝ z (d i) ≠ 0 := hi
  have hiN : i ∈ Finset.range N := by
    apply Finset.mem_range.mpr
    change i < s.sup id + 1
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) his)
  have hterm :
      inner ℝ z (d i) ^ 2 ≤
        ∑ j ∈ Finset.range N, inner ℝ z (d j) ^ 2 :=
    Finset.single_le_sum
      (fun j _ => sq_nonneg (inner ℝ z (d j))) hiN
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi0) hterm

/--
Finitely many coordinates uniformly separate the unit vectors in the image
of a bounded ball.
-/
private theorem lions_compact_finite_control
    {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : V →L[ℝ] H} (hT : IsCompactOperator T)
    {d : ℕ → H}
    (hd : Dense (Submodule.span ℝ (range d) : Set H))
    (R : ℝ) :
    ∃ N : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ u : V, ‖u‖ ≤ R → ‖T u‖ = 1 →
        c ≤ ∑ i ∈ Finset.range N, inner ℝ (T u) (d i) ^ 2 := by
  classical
  let K : Set H :=
    closure (T '' Metric.closedBall (0 : V) R) ∩
      {z : H | ‖z‖ = 1}
  have hK : IsCompact K := by
    exact (hT.isCompact_closure_image_closedBall R).inter_right
      (isClosed_eq continuous_norm continuous_const)
  have hmem (u : V) (hu : ‖u‖ ≤ R) (huunit : ‖T u‖ = 1) :
      T u ∈ K := by
    refine ⟨subset_closure ?_, huunit⟩
    refine ⟨u, ?_, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  by_cases hne : K.Nonempty
  · have hzero : ∀ z ∈ K, z ≠ 0 := by
      intro z hz hz0
      have hzunit : ‖z‖ = 1 := hz.2
      simpa [hz0] using hzunit
    obtain ⟨N, hpos⟩ := lions_compact_positive_sum hd hK hzero
    let F : H → ℝ :=
      fun z => ∑ i ∈ Finset.range N, inner ℝ z (d i) ^ 2
    have hF : Continuous F := by
      dsimp [F]
      fun_prop
    obtain ⟨z, hz, hzmin⟩ :=
      hK.exists_isMinOn hne hF.continuousOn
    refine ⟨N, F z, hpos z hz, ?_⟩
    intro u hu huunit
    change F z ≤ F (T u)
    apply hzmin
    exact hmem u hu huunit
  · refine ⟨0, 1, zero_lt_one, ?_⟩
    intro u hu huunit
    exact False.elim (hne ⟨T u, hmem u hu huunit⟩)

/-- For a compact operator `T` the norm of `T v` is controlled by a small multiple of the norm of `v` and finitely many products of `T v` with the elements of a total sequence. -/
theorem lions {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : V →L[ℝ] H} (hT : IsCompactOperator T)
    {d : ℕ → H} (hd : Dense (Submodule.span ℝ (range d) : Set H)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ v : V, ‖T v‖ ^ 2 ≤ ε * ‖v‖ ^ 2 + C * ∑ i ∈ Finset.range N, inner ℝ (T v) (d i) ^ 2 := by
  classical
  by_contra h
  let R : ℝ := 1 / ε + 1
  obtain ⟨N, c, hc, hcontrol⟩ :=
    lions_compact_finite_control hT hd R
  have hC : 0 ≤ 1 / c :=
    le_of_lt (one_div_pos.mpr hc)
  have hbad :
      ∃ v : V,
        ε * ‖v‖ ^ 2 +
            (1 / c) * ∑ i ∈ Finset.range N, inner ℝ (T v) (d i) ^ 2 <
          ‖T v‖ ^ 2 := by
    by_contra hn
    apply h
    refine ⟨N, 1 / c, hC, ?_⟩
    intro v
    exact le_of_not_gt (fun hv => hn ⟨v, hv⟩)
  obtain ⟨v, hv⟩ := hbad
  obtain ⟨u, huunit, hueps, husum⟩ :=
    lions_normalize_bad_vector (T := T) (d := d) hε hC hv
  have husq : ‖u‖ ^ 2 < 1 / ε := by
    apply (lt_div_iff₀ hε).mpr
    nlinarith only [hueps]
  have hnorm_le : ‖u‖ ≤ ‖u‖ ^ 2 + 1 := by
    nlinarith [sq_nonneg (‖u‖ - 1), norm_nonneg u]
  have huR : ‖u‖ ≤ R := by
    dsimp [R]
    linarith only [hnorm_le, husq]
  have hge :
      c ≤ ∑ i ∈ Finset.range N, inner ℝ (T u) (d i) ^ 2 :=
    hcontrol u huR huunit
  have hquot :
      (∑ i ∈ Finset.range N, inner ℝ (T u) (d i) ^ 2) / c < 1 := by
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using husum
  have hlt :
      (∑ i ∈ Finset.range N, inner ℝ (T u) (d i) ^ 2) < c :=
    (div_lt_one hc).mp hquot
  exact (not_lt_of_ge hge) hlt

end ShearStability.Existence
