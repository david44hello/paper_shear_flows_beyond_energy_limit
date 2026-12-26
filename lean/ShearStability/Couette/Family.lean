-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
public import Mathlib.Tactic

/-!
# The kernels of an analytic family of nonnegative operators
-/

@[expose] public section

namespace ShearStability.Couette

open Filter Set Topology

private def OperatorCoercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) : Prop :=
  ∃ ε > 0, ∀ x, ε * ‖x‖ ^ 2 ≤ (inner ℂ x (A x)).re

/-- A quantitative perturbation estimate, without a symmetry assumption. -/
private theorem coercive_perturb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B : H →L[ℂ] H} {ε : ℝ}
    (hε : 0 < ε)
    (hA : ∀ x, ε * ‖x‖ ^ 2 ≤ (inner ℂ x (A x)).re)
    (hBA : ‖B - A‖ < ε / 2) :
    ∀ x, (ε / 2) * ‖x‖ ^ 2 ≤ (inner ℂ x (B x)).re := by
  intro x
  have hdiff :
      (inner ℂ x (A x)).re - (inner ℂ x (B x)).re ≤
        ‖B - A‖ * ‖x‖ ^ 2 := by
    calc
      (inner ℂ x (A x)).re - (inner ℂ x (B x)).re =
          (inner ℂ x ((A - B) x)).re := by
            simp only [ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]
      _ ≤ ‖inner ℂ x ((A - B) x)‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖(A - B) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A - B‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((A - B).le_opNorm x) (norm_nonneg x)
      _ = ‖B - A‖ * ‖x‖ ^ 2 := by
        rw [norm_sub_rev]
        ring
  have herror :
      ‖B - A‖ * ‖x‖ ^ 2 ≤ (ε / 2) * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_of_lt hBA) (sq_nonneg ‖x‖)
  linarith only [hA x, hdiff, herror]

private theorem eventually_operatorCoercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {L : ℝ → H →L[ℂ] H} {b : ℝ}
    (hL : ContinuousAt L b) (hA : OperatorCoercive (L b)) :
    ∀ᶠ c in 𝓝 b, OperatorCoercive (L c) := by
  rcases hA with ⟨ε, hε, hAε⟩
  have hnear : ∀ᶠ c in 𝓝 b, ‖L c - L b‖ < ε / 2 := by
    simpa only [dist_eq_norm] using
      ((Metric.tendsto_nhds.mp hL) (ε / 2) (half_pos hε))
  filter_upwards [hnear] with c hc
  exact ⟨ε / 2, half_pos hε, coercive_perturb hε hAε hc⟩

private theorem isOpen_positive_operatorCoercive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L : ℝ → H →L[ℂ] H) (hL : ∀ b > 0, AnalyticAt ℝ L b) :
    IsOpen {b : ℝ | 0 < b ∧ OperatorCoercive (L b)} := by
  rw [isOpen_iff_mem_nhds]
  intro b hb
  have hcoercive : ∀ᶠ c in 𝓝 b, OperatorCoercive (L c) :=
    eventually_operatorCoercive (hL b hb.1).continuousAt hb.2
  filter_upwards [Ioi_mem_nhds hb.1, hcoercive] with c hcpos hc
  exact ⟨hcpos, hc⟩

private theorem not_operatorCoercive_of_nonzero_kernel {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {x : H} (hx : x ≠ 0) (hAx : A x = 0) :
    ¬ OperatorCoercive A := by
  rintro ⟨ε, hε, hA⟩
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hpos : 0 < ε * ‖x‖ ^ 2 := mul_pos hε (pow_pos hnorm 2)
  have hzero : ε * ‖x‖ ^ 2 ≤ 0 := by
    simpa [hAx] using hA x
  exact (not_le_of_gt hpos) hzero

/-- A coercive operator on the complete ambient space is a unit. -/
private theorem isUnit_of_operatorCoercive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : OperatorCoercive A) :
    IsUnit A := by
  rcases hA with ⟨ε, hε, hbound⟩
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A
    (c := ⟨ε, hε.le⟩) hε ?_
  intro x
  change ‖x‖ ^ 2 * ε ≤ ‖inner ℂ (A x) x‖
  calc
    ‖x‖ ^ 2 * ε = ε * ‖x‖ ^ 2 := mul_comm _ _
    _ ≤ (inner ℂ x (A x)).re := hbound x
    _ ≤ ‖inner ℂ x (A x)‖ := Complex.re_le_norm _
    _ = ‖inner ℂ (A x) x‖ := norm_inner_symm _ _

private theorem bad_set_subset_Icc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (L : ℝ → H →L[ℂ] H) {b₁ b₂ : ℝ}
    (hfar : ∀ b > 0, b < b₁ ∨ b₂ < b → OperatorCoercive (L b)) :
    {b : ℝ | 0 < b ∧ ¬ OperatorCoercive (L b)} ⊆ Icc b₁ b₂ := by
  intro b hb
  constructor
  · by_contra h
    exact hb.2 (hfar b hb.1 (Or.inl (lt_of_not_ge h)))
  · by_contra h
    exact hb.2 (hfar b hb.1 (Or.inr (lt_of_not_ge h)))

private theorem isCompact_bad_set {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (L : ℝ → H →L[ℂ] H)
    (hL : ∀ b > 0, AnalyticAt ℝ L b) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hfar : ∀ b > 0, b < b₁ ∨ b₂ < b → OperatorCoercive (L b)) :
    IsCompact {b : ℝ | 0 < b ∧ ¬ OperatorCoercive (L b)} := by
  have hEq :
      {b : ℝ | 0 < b ∧ ¬ OperatorCoercive (L b)} =
        Icc b₁ b₂ ∩ {b : ℝ | 0 < b ∧ OperatorCoercive (L b)}ᶜ := by
    ext b
    constructor
    · intro hb
      refine ⟨bad_set_subset_Icc L hfar hb, ?_⟩
      rintro ⟨_, hc⟩
      exact hb.2 hc
    · rintro ⟨hb, hnot⟩
      have hpos : 0 < b := lt_of_lt_of_le hb₁ hb.1
      exact ⟨hpos, fun hc => hnot ⟨hpos, hc⟩⟩
  have hclosed :
      IsClosed {b : ℝ | 0 < b ∧ ¬ OperatorCoercive (L b)} := by
    rw [hEq]
    exact isClosed_Icc.inter
      (isOpen_positive_operatorCoercive L hL).isClosed_compl
  exact isCompact_Icc.of_isClosed_subset hclosed (bad_set_subset_Icc L hfar)

/-- A quadratic lower bound passes to the closure of its domain of validity. -/
private theorem quadratic_bound_on_closure {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (ε : ℝ) {s : Set H}
    (hs : ∀ x ∈ s, ε * ‖x‖ ^ 2 ≤ (inner ℂ x (A x)).re)
    {x : H} (hx : x ∈ closure s) :
    ε * ‖x‖ ^ 2 ≤ (inner ℂ x (A x)).re := by
  have hleft : Continuous (fun y : H => ε * ‖y‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  have hright : Continuous (fun y : H => (inner ℂ y (A y)).re) :=
    Complex.continuous_re.comp (continuous_id.inner A.continuous)
  have hsubset : s ⊆ {y : H | ε * ‖y‖ ^ 2 ≤ (inner ℂ y (A y)).re} := hs
  exact (closure_minimal hsubset (isClosed_le hleft hright)) hx

/-- The augmented quadratic lower bound also passes to the closure. -/
private theorem augmented_bound_on_closure {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (f : H →L[ℂ] ℂ) (ε : ℝ) {s : Set H}
    (hs : ∀ x ∈ s,
      ε * ‖x‖ ^ 2 ≤ (inner ℂ x (A x)).re + ‖f x‖ ^ 2)
    {x : H} (hx : x ∈ closure s) :
    ε * ‖x‖ ^ 2 ≤ (inner ℂ x (A x)).re + ‖f x‖ ^ 2 := by
  have hleft : Continuous (fun y : H => ε * ‖y‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  have hright :
      Continuous (fun y : H => (inner ℂ y (A y)).re + ‖f y‖ ^ 2) :=
    (Complex.continuous_re.comp (continuous_id.inner A.continuous)).add
      (f.continuous.norm.pow 2)
  have hsubset :
      s ⊆ {y : H | ε * ‖y‖ ^ 2 ≤ (inner ℂ y (A y)).re + ‖f y‖ ^ 2} := hs
  exact (closure_minimal hsubset (isClosed_le hleft hright)) hx

private theorem coercive_of_dense_kernel {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (S : Submodule ℂ H) (ℓ : S →ₗ[ℂ] ℂ)
    (hker : Dense (S.subtype '' (LinearMap.ker ℓ : Set S)))
    (hgap : ∃ ε > 0, ∀ x : S, ℓ x = 0 →
      ε * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (x : H) (A x)).re) :
    OperatorCoercive A := by
  rcases hgap with ⟨ε, hε, hgap⟩
  refine ⟨ε, hε, ?_⟩
  intro x
  refine quadratic_bound_on_closure A ε
    (s := S.subtype '' (LinearMap.ker ℓ : Set S)) ?_ (hker x)
  rintro _ ⟨y, hy, rfl⟩
  change ℓ y = 0 at hy
  exact hgap y hy

/-- Density of the kernel inside a dense submodule implies ambient density. -/
private theorem dense_image_of_dense_submodule_kernel {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Submodule ℂ H) (hS : Dense (S : Set H)) (ℓ : S →ₗ[ℂ] ℂ)
    (hker : Dense (LinearMap.ker ℓ : Set S)) :
    Dense (S.subtype '' (LinearMap.ker ℓ : Set S)) := by
  let t : Set H := S.subtype '' (LinearMap.ker ℓ : Set S)
  have hpre : IsClosed (S.subtype ⁻¹' closure t) :=
    isClosed_closure.preimage continuous_subtype_val
  have hsub : (LinearMap.ker ℓ : Set S) ⊆ S.subtype ⁻¹' closure t := by
    intro x hx
    exact subset_closure ⟨x, hx, rfl⟩
  have hsub' :
      closure (LinearMap.ker ℓ : Set S) ⊆ S.subtype ⁻¹' closure t :=
    closure_minimal hsub hpre
  have hSsub : (S : Set H) ⊆ closure t := by
    intro x hx
    exact hsub' (hker (⟨x, hx⟩ : S))
  have hfull : closure (S : Set H) ⊆ closure t :=
    closure_minimal hSsub isClosed_closure
  intro x
  exact hfull (hS x)

/-- The only case not settled by the gap and density has a continuous form. -/
private theorem continuous_form_of_not_dense_image_kernel {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Submodule ℂ H) (hS : Dense (S : Set H)) (ℓ : S →ₗ[ℂ] ℂ)
    (hker : ¬ Dense (S.subtype '' (LinearMap.ker ℓ : Set S))) :
    Continuous ℓ := by
  apply ℓ.continuous_of_isClosed_ker
  rcases ℓ.isClosed_or_dense_ker with hclosed | hdense
  · exact hclosed
  · exact False.elim
      (hker (dense_image_of_dense_submodule_kernel S hS ℓ hdense))

/-- Extend a continuous linear form from the dense submodule. -/
private theorem exists_continuous_form_extension {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Submodule ℂ H) (hS : Dense (S : Set H))
    (ℓ : S →ₗ[ℂ] ℂ) (hℓ : Continuous ℓ) :
    ∃ f : H →L[ℂ] ℂ, ∀ x : S, f (x : H) = ℓ x := by
  classical
  let f₀ : S →L[ℂ] ℂ := { toLinearMap := ℓ, cont := hℓ }
  have hrange : Set.range S.subtypeL = (S : Set H) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hdense : DenseRange S.subtypeL := by
    intro x
    rw [hrange]
    exact hS x
  refine ⟨f₀.extend S.subtypeL, ?_⟩
  intro x
  exact f₀.extend_eq hdense isUniformEmbedding_subtype_val.isUniformInducing x

private theorem exists_normalized_form_vector {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ℓ : V →ₗ[ℂ] ℂ) (hℓ : ℓ ≠ 0) :
    ∃ v : V, ℓ v = 1 := by
  classical
  have hex : ∃ v : V, ℓ v ≠ 0 := by
    by_contra h
    push_neg at h
    apply hℓ
    ext v
    simpa using h v
  rcases hex with ⟨v, hv⟩
  refine ⟨(ℓ v)⁻¹ • v, ?_⟩
  simp [smul_eq_mul, hv]

private theorem quadratic_le_norm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (x : H) :
    (inner ℂ x (A x)).re ≤ ‖A‖ * ‖x‖ ^ 2 := by
  calc
    (inner ℂ x (A x)).re ≤ ‖inner ℂ x (A x)‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x)
    _ = ‖A‖ * ‖x‖ ^ 2 := by ring

/-- The parallelogram estimate for a nonnegative quadratic form. -/
private theorem quadratic_sub_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H)
    (hnonneg : ∀ x, 0 ≤ (inner ℂ x (A x)).re) (x y : H) :
    (inner ℂ (x - y) (A (x - y))).re ≤
      2 * (inner ℂ x (A x)).re + 2 * (inner ℂ y (A y)).re := by
  have h := hnonneg (x + y)
  simp only [map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, Complex.add_re, Complex.sub_re] at h ⊢
  linarith

private theorem norm_sq_le_two_sub_add {H : Type*} [NormedAddCommGroup H]
    (x y : H) :
    ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    calc
      ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
  have hpos :
      0 ≤ (‖x - y‖ + ‖y‖ - ‖x‖) * (‖x - y‖ + ‖y‖ + ‖x‖) :=
    mul_nonneg (sub_nonneg.mpr htri) (by positivity)
  nlinarith only [hpos, sq_nonneg (‖x - y‖ - ‖y‖)]

/-- Adding the squared value of the form supplies the missing coercive direction.
This estimate is proved on `S`, before extending a continuous form to `H`. -/
private theorem gap_implies_augmented_gap {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H)
    (hnonneg : ∀ x, 0 ≤ (inner ℂ x (A x)).re)
    (S : Submodule ℂ H) (ℓ : S →ₗ[ℂ] ℂ) (u : S) (hu : ℓ u = 1)
    (hgap : ∃ ε > 0, ∀ x : S, ℓ x = 0 →
      ε * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (x : H) (A x)).re) :
    ∃ δ > 0, ∀ x : S,
      δ * ‖(x : H)‖ ^ 2 ≤
        (inner ℂ (x : H) (A x)).re + ‖ℓ x‖ ^ 2 := by
  rcases hgap with ⟨ε, hε, hgap⟩
  let C : ℝ := 4 + (4 * ‖A‖ + 2 * ε) * ‖(u : H)‖ ^ 2
  have hD : 0 ≤ 4 * ‖A‖ + 2 * ε := by positivity
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨ε / C, div_pos hε hC, ?_⟩
  intro x
  let y : S := (ℓ x) • u
  have hy : ℓ (x - y) = 0 := by
    simp [y, hu, smul_eq_mul]
  have hgap' :
      ε * ‖(x : H) - (y : H)‖ ^ 2 ≤
        (inner ℂ ((x : H) - (y : H)) (A ((x : H) - (y : H)))).re := by
    simpa only [Submodule.coe_sub] using hgap (x - y) hy
  have hnorm := norm_sq_le_two_sub_add (x : H) (y : H)
  have hquad := quadratic_sub_le A hnonneg (x : H) (y : H)
  have hQy := quadratic_le_norm A (y : H)
  have hmain :
      ε * ‖(x : H)‖ ^ 2 ≤
        4 * (inner ℂ (x : H) (A x)).re +
          (4 * ‖A‖ + 2 * ε) * ‖(y : H)‖ ^ 2 := by
    nlinarith only [hgap', hquad, hQy,
      mul_le_mul_of_nonneg_left hnorm hε.le]
  have hy_norm :
      ‖(y : H)‖ ^ 2 = ‖ℓ x‖ ^ 2 * ‖(u : H)‖ ^ 2 := by
    change ‖(ℓ x) • (u : H)‖ ^ 2 = _
    rw [norm_smul, mul_pow]
  rw [hy_norm] at hmain
  have hrem :
      0 ≤ ((4 * ‖A‖ + 2 * ε) * ‖(u : H)‖ ^ 2) *
        (inner ℂ (x : H) (A x)).re :=
    mul_nonneg (mul_nonneg hD (sq_nonneg ‖(u : H)‖)) (hnonneg (x : H))
  have hM :
      ε * ‖(x : H)‖ ^ 2 ≤
        C * ((inner ℂ (x : H) (A x)).re + ‖ℓ x‖ ^ 2) := by
    dsimp only [C]
    nlinarith only [hmain, hrem, sq_nonneg ‖ℓ x‖]
  calc
    (ε / C) * ‖(x : H)‖ ^ 2 = (ε * ‖(x : H)‖ ^ 2) / C := by ring
    _ ≤ (inner ℂ (x : H) (A x)).re + ‖ℓ x‖ ^ 2 :=
      (div_le_iff₀ hC).2 (by nlinarith only [hM])

/-- The rank-one augmentation associated with the extended form. -/
private noncomputable def rankOneAugmentation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (f : H →L[ℂ] ℂ) : H →L[ℂ] H :=
  A + f.adjoint.comp f

private theorem rankOneAugmentation_apply {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (f : H →L[ℂ] ℂ) (x : H) :
    rankOneAugmentation A f x = A x + (f x) • f.adjoint 1 := by
  have hrank : f.adjoint (f x) = (f x) • f.adjoint 1 := by
    simpa only [smul_eq_mul, mul_one] using
      (f.adjoint.map_smul (f x) (1 : ℂ))
  change A x + f.adjoint (f x) = _
  rw [hrank]

private theorem rankOneAugmentation_quadratic {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (f : H →L[ℂ] ℂ) (x : H) :
    (inner ℂ x (rankOneAugmentation A f x)).re =
      (inner ℂ x (A x)).re + ‖f x‖ ^ 2 := by
  change (inner ℂ x (A x + f.adjoint (f x))).re = _
  rw [inner_add_right, Complex.add_re,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp [pow_two, Complex.mul_re]

private theorem coercive_rankOneAugmentation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (f : H →L[ℂ] ℂ)
    (haug : ∃ ε > 0, ∀ x : H,
      ε * ‖x‖ ^ 2 ≤ (inner ℂ x (A x)).re + ‖f x‖ ^ 2) :
    OperatorCoercive (rankOneAugmentation A f) := by
  rcases haug with ⟨ε, hε, hbound⟩
  refine ⟨ε, hε, ?_⟩
  intro x
  rw [rankOneAugmentation_quadratic]
  exact hbound x

private theorem isUnit_rankOneAugmentation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (f : H →L[ℂ] ℂ)
    (haug : ∃ ε > 0, ∀ x : H,
      ε * ‖x‖ ^ 2 ≤ (inner ℂ x (A x)).re + ‖f x‖ ^ 2) :
    IsUnit (rankOneAugmentation A f) :=
  isUnit_of_operatorCoercive (coercive_rankOneAugmentation A f haug)

private theorem operator_apply_ringInverse {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (hA : IsUnit A) (x : H) :
    A ((Ring.inverse A) x) = x := by
  change (A * Ring.inverse A) x = (1 : H →L[ℂ] H) x
  exact congrArg (fun B : H →L[ℂ] H => B x) (Ring.mul_inverse_cancel A hA)

private theorem operator_ringInverse_apply {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (hA : IsUnit A) (x : H) :
    (Ring.inverse A) (A x) = x := by
  change (Ring.inverse A * A) x = (1 : H →L[ℂ] H) x
  exact congrArg (fun B : H →L[ℂ] H => B x) (Ring.inverse_mul_cancel A hA)

/-- The vector used in the scalar rank-one criterion. -/
private noncomputable def rankOneInverseVector {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (f : H →L[ℂ] ℂ) : H :=
  (Ring.inverse (rankOneAugmentation A f)) (f.adjoint 1)

private theorem rankOneInverseVector_spec {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (f : H →L[ℂ] ℂ)
    (hT : IsUnit (rankOneAugmentation A f)) :
    rankOneAugmentation A f (rankOneInverseVector A f) = f.adjoint 1 := by
  unfold rankOneInverseVector
  exact operator_apply_ringInverse (rankOneAugmentation A f) hT (f.adjoint 1)

/-- The kernel criterion is algebraic once the augmentation is invertible. -/
private theorem exists_nonzero_kernel_iff_rankOneInverse_value_eq_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (f : H →L[ℂ] ℂ)
    (hT : IsUnit (rankOneAugmentation A f)) :
    (∃ x : H, x ≠ 0 ∧ A x = 0) ↔ f (rankOneInverseVector A f) = 1 := by
  constructor
  · rintro ⟨x, hx, hAx⟩
    have hTx : rankOneAugmentation A f x = (f x) • f.adjoint 1 := by
      rw [rankOneAugmentation_apply, hAx, zero_add]
    have hxrep : x = (f x) • rankOneInverseVector A f := by
      calc
        x = (Ring.inverse (rankOneAugmentation A f))
            (rankOneAugmentation A f x) :=
          (operator_ringInverse_apply (rankOneAugmentation A f) hT x).symm
        _ = (Ring.inverse (rankOneAugmentation A f))
            ((f x) • f.adjoint 1) := by rw [hTx]
        _ = (f x) • rankOneInverseVector A f := by
          simp only [map_smul, rankOneInverseVector]
    have hfx : f x ≠ 0 := by
      intro hz
      apply hx
      calc
        x = (f x) • rankOneInverseVector A f := hxrep
        _ = 0 := by rw [hz, zero_smul]
    have hprod : f x = f x * f (rankOneInverseVector A f) := by
      simpa only [map_smul, smul_eq_mul] using congrArg f hxrep
    apply mul_left_cancel₀ hfx
    simpa only [mul_one] using hprod.symm
  · intro hvalue
    have hv : rankOneInverseVector A f ≠ 0 := by
      intro hz
      have h01 : (0 : ℂ) = 1 := by
        simpa only [hz, map_zero] using hvalue
      exact zero_ne_one h01
    refine ⟨rankOneInverseVector A f, hv, ?_⟩
    have hspec := rankOneInverseVector_spec A f hT
    rw [rankOneAugmentation_apply, hvalue, one_smul] at hspec
    exact add_eq_right.mp hspec

private theorem not_operatorCoercive_of_rankOneInverse_value_eq_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (f : H →L[ℂ] ℂ)
    (hT : IsUnit (rankOneAugmentation A f))
    (hvalue : f (rankOneInverseVector A f) = 1) :
    ¬ OperatorCoercive A := by
  rcases (exists_nonzero_kernel_iff_rankOneInverse_value_eq_one A f hT).2 hvalue with
    ⟨x, hx, hAx⟩
  exact not_operatorCoercive_of_nonzero_kernel hx hAx

private theorem rankOneInverse_value_ne_one_of_operatorCoercive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (f : H →L[ℂ] ℂ)
    (hT : IsUnit (rankOneAugmentation A f)) (hA : OperatorCoercive A) :
    f (rankOneInverseVector A f) ≠ 1 := by
  intro hvalue
  exact (not_operatorCoercive_of_rankOneInverse_value_eq_one A f hT hvalue) hA

/-- A nonnegative symmetric unit has a uniformly positive quadratic form. -/
private theorem operatorCoercive_of_nonnegative_symmetric_isUnit {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H)
    (hsymm : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y))
    (hnonneg : ∀ x, 0 ≤ (inner ℂ x (A x)).re)
    (hA : IsUnit A) :
    OperatorCoercive A := by
  have hsmall (x : H) :
      ‖A x‖ ^ 2 ≤ (‖A‖ + 1) ^ 2 * (inner ℂ x (A x)).re := by
    let t : ℝ := ‖A‖ + 1
    have hcross :
        inner ℂ x (A (A x)) = inner ℂ (A x) (A x) :=
      (hsymm x (A x)).symm
    have hexpand :
        (inner ℂ ((t : ℂ) • x - A x)
          (A ((t : ℂ) • x - A x))).re =
          t ^ 2 * (inner ℂ x (A x)).re -
            2 * t * ‖A x‖ ^ 2 + (inner ℂ (A x) (A (A x))).re := by
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal, hcross,
        inner_self_eq_norm_sq_to_K]
      simp [Complex.mul_re, pow_two] <;> ring
    have hpos := hnonneg ((t : ℂ) • x - A x)
    rw [hexpand] at hpos
    have hupper := quadratic_le_norm A (A x)
    have hnormprod : 0 ≤ ‖A‖ * ‖A x‖ ^ 2 :=
      mul_nonneg (norm_nonneg A) (sq_nonneg ‖A x‖)
    dsimp only [t] at hpos
    nlinarith only [hpos, hupper, hnormprod, sq_nonneg ‖A x‖]
  let R : H →L[ℂ] H := Ring.inverse A
  let C : ℝ := (‖R‖ + 1) ^ 2 * (‖A‖ + 1) ^ 2
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨1 / C, div_pos zero_lt_one hC, ?_⟩
  intro x
  have hnorm : ‖x‖ ≤ (‖R‖ + 1) * ‖A x‖ := by
    calc
      ‖x‖ = ‖R (A x)‖ := by
        rw [show R (A x) = x from operator_ringInverse_apply A hA x]
      _ ≤ ‖R‖ * ‖A x‖ := R.le_opNorm (A x)
      _ ≤ (‖R‖ + 1) * ‖A x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (A x))
  have hsq : ‖x‖ ^ 2 ≤ (‖R‖ + 1) ^ 2 * ‖A x‖ ^ 2 := by
    calc
      ‖x‖ ^ 2 ≤ ((‖R‖ + 1) * ‖A x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) hnorm 2
      _ = (‖R‖ + 1) ^ 2 * ‖A x‖ ^ 2 := mul_pow _ _ _
  have hfinal : ‖x‖ ^ 2 ≤ C * (inner ℂ x (A x)).re := by
    calc
      ‖x‖ ^ 2 ≤ (‖R‖ + 1) ^ 2 * ‖A x‖ ^ 2 := hsq
      _ ≤ (‖R‖ + 1) ^ 2 *
          ((‖A‖ + 1) ^ 2 * (inner ℂ x (A x)).re) :=
        mul_le_mul_of_nonneg_left (hsmall x) (sq_nonneg (‖R‖ + 1))
      _ = C * (inner ℂ x (A x)).re := by
        dsimp only [C]
        ring
  calc
    (1 / C) * ‖x‖ ^ 2 = ‖x‖ ^ 2 / C := by ring
    _ ≤ (inner ℂ x (A x)).re :=
      (div_le_iff₀ hC).2 (by simpa only [mul_comm] using hfinal)

/-- The nonvanishing scalar criterion gives an explicit inverse for `A`. -/
private theorem isUnit_of_rankOneInverse_value_ne_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (f : H →L[ℂ] ℂ)
    (hT : IsUnit (rankOneAugmentation A f))
    (hvalue : f (rankOneInverseVector A f) ≠ 1) :
    IsUnit A := by
  let R : H →L[ℂ] H := Ring.inverse (rankOneAugmentation A f)
  let w : H := rankOneInverseVector A f
  let d : ℂ := 1 - f w
  have hd : d ≠ 0 := by
    dsimp only [d, w]
    exact sub_ne_zero.mpr (Ne.symm hvalue)
  have hR_A (x : H) : R (A x) = x - (f x) • w := by
    have h := operator_ringInverse_apply (rankOneAugmentation A f) hT x
    rw [rankOneAugmentation_apply, map_add, map_smul] at h
    exact eq_sub_iff_add_eq.mpr h
  have hA_R (x : H) : A (R x) = x - (f (R x)) • f.adjoint 1 := by
    have h := operator_apply_ringInverse (rankOneAugmentation A f) hT x
    rw [rankOneAugmentation_apply] at h
    exact eq_sub_iff_add_eq.mpr h
  have hAw : A w = d • f.adjoint 1 := by
    calc
      A w = f.adjoint 1 - (f w) • f.adjoint 1 := hA_R (f.adjoint 1)
      _ = d • f.adjoint 1 := by
        dsimp only [d]
        rw [sub_smul, one_smul]
  have hcoeff (a : ℂ) : (d⁻¹ * a) * d = a := by
    calc
      (d⁻¹ * a) * d = (d⁻¹ * d) * a := by ring
      _ = a := by rw [inv_mul_cancel₀ hd, one_mul]
  let B : H →L[ℂ] H := R + d⁻¹ • ((f.comp R).smulRight w)
  have hB (x : H) : B x = R x + (d⁻¹ * f (R x)) • w := by
    change R x + d⁻¹ • ((f (R x)) • w) = _
    rw [smul_smul]
  refine ⟨⟨A, B, ?_, ?_⟩, rfl⟩
  · ext x
    change A (B x) = x
    rw [hB, map_add, map_smul, hA_R, hAw, smul_smul, hcoeff]
    exact sub_add_cancel _ _
  · ext x
    change B (A x) = x
    have hc : d⁻¹ * (f x - f x * f w) = f x := by
      calc
        d⁻¹ * (f x - f x * f w) = (d⁻¹ * f x) * d := by
          dsimp only [d]
          ring
        _ = f x := hcoeff (f x)
    simp only [hB, hR_A, map_sub, map_smul, smul_eq_mul]
    rw [hc, sub_add_cancel]

private theorem operatorCoercive_of_rankOneInverse_value_ne_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (f : H →L[ℂ] ℂ)
    (hsymm : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y))
    (hnonneg : ∀ x, 0 ≤ (inner ℂ x (A x)).re)
    (hT : IsUnit (rankOneAugmentation A f))
    (hvalue : f (rankOneInverseVector A f) ≠ 1) :
    OperatorCoercive A :=
  operatorCoercive_of_nonnegative_symmetric_isUnit A hsymm hnonneg
    (isUnit_of_rankOneInverse_value_ne_one A f hT hvalue)

private theorem analyticAt_rankOneAugmentation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : ℝ → H →L[ℂ] H} {b : ℝ}
    (f : H →L[ℂ] ℂ) (hL : AnalyticAt ℝ L b) :
    AnalyticAt ℝ (fun c => rankOneAugmentation (L c) f) b := by
  change AnalyticAt ℝ (fun c => L c + f.adjoint.comp f) b
  exact hL.add analyticAt_const

/-- Inversion and evaluation make the scalar criterion analytic. -/
private theorem analyticAt_rankOneInverse_value {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : ℝ → H →L[ℂ] H} {b : ℝ}
    (f : H →L[ℂ] ℂ)
    (hTanalytic : AnalyticAt ℝ (fun c => rankOneAugmentation (L c) f) b)
    (hT : IsUnit (rankOneAugmentation (L b) f)) :
    AnalyticAt ℝ (fun c => f (rankOneInverseVector (L c) f)) b := by
  have hi : AnalyticAt ℝ Ring.inverse (rankOneAugmentation (L b) f) :=
    (analyticOnNhd_inverse (𝕜 := ℝ) (A := H →L[ℂ] H)) _ hT
  let e : (H →L[ℂ] H) →L[ℝ] ℂ :=
    (f.comp (ContinuousLinearMap.apply ℂ H (f.adjoint 1))).restrictScalars ℝ
  have he : AnalyticAt ℝ e (Ring.inverse (rankOneAugmentation (L b) f)) := by
    first
    | exact e.analyticAt
    | exact e.analyticAt _
  have hinv :
      AnalyticAt ℝ
        (fun c => Ring.inverse (rankOneAugmentation (L c) f)) b := by
    exact AnalyticAt.comp (𝕜 := ℝ)
      (g := fun T : H →L[ℂ] H => Ring.inverse T)
      (f := fun c : ℝ => rankOneAugmentation (L c) f)
      (x := b) hi hTanalytic
  change AnalyticAt ℝ
    (fun c => e (Ring.inverse (rankOneAugmentation (L c) f))) b
  exact AnalyticAt.comp (𝕜 := ℝ)
    (g := fun T : H →L[ℂ] H => e T)
    (f := fun c : ℝ => Ring.inverse (rankOneAugmentation (L c) f))
    (x := b) he hinv

/-- The remaining pointwise spectral criterion and scalar isolated-zero argument.
The augmentation is already analytic and invertible, and its inverse scalar
is known not to be identically one. -/
private theorem finite_bad_of_compact_of_scalar_good_of_unit_augmentation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H) (f : H →L[ℂ] ℂ)
    (hTanalytic : ∀ b > 0,
      AnalyticAt ℝ (fun c => rankOneAugmentation (L c) f) b)
    (hsymm : ∀ b x y, inner ℂ (L b x) y = inner ℂ x (L b y))
    (hnonneg : ∀ b > 0, ∀ x, 0 ≤ (inner ℂ x (L b x)).re)
    (hunit : ∀ b > 0, IsUnit (rankOneAugmentation (L b) f))
    (hcompact : IsCompact {b : ℝ | 0 < b ∧ ¬ OperatorCoercive (L b)})
    (hgood : ∃ b > 0, f (rankOneInverseVector (L b) f) ≠ 1) :
    {b : ℝ | 0 < b ∧ ¬ OperatorCoercive (L b)}.Finite := by
  let g : ℝ → ℂ := fun b => f (rankOneInverseVector (L b) f) - 1
  have hg : AnalyticOnNhd ℝ g (Ioi 0) := by
    intro b hb
    exact (analyticAt_rankOneInverse_value f (hTanalytic b hb)
      (hunit b hb)).sub analyticAt_const
  have hne : ∀ᶠ b in codiscreteWithin (Ioi (0 : ℝ)), g b ≠ 0 := by
    rcases hg.eqOn_zero_or_eventually_ne_zero_of_preconnected
        isPreconnected_Ioi with hall | hdisc
    · rcases hgood with ⟨b, hb, hgoodb⟩
      have hz : g b = 0 := hall hb
      change f (rankOneInverseVector (L b) f) - 1 = 0 at hz
      exact False.elim (hgoodb (sub_eq_zero.mp hz))
    · exact hdisc
  have hd :
      ∀ᶠ b in codiscreteWithin
        {b : ℝ | 0 < b ∧ ¬ OperatorCoercive (L b)}, g b ≠ 0 :=
    hne.filter_mono (Filter.codiscreteWithin_mono (fun b hb => hb.1))
  have hfinite :
      ({b : ℝ | 0 < b ∧ ¬ OperatorCoercive (L b)} \
        {b : ℝ | g b ≠ 0}).Finite :=
    hcompact.finite_sdiff_of_mem_codiscreteWithin hd
  apply hfinite.subset
  intro b hb
  refine ⟨hb, ?_⟩
  intro hgb
  have hv : f (rankOneInverseVector (L b) f) ≠ 1 := by
    intro hv
    apply hgb
    change f (rankOneInverseVector (L b) f) - 1 = 0
    rw [hv, sub_self]
  exact hb.2 (operatorCoercive_of_rankOneInverse_value_ne_one
    (L b) f (hsymm b) (hnonneg b hb.1) (hunit b hb.1) hv)

/-- Ambient-space spectral-analytic reduction after extending the form and
the augmented quadratic estimate. -/
private theorem finite_bad_of_compact_of_good_of_extended_augmented_gap {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H)
    (hL : ∀ b > 0, AnalyticAt ℝ L b)
    (hsymm : ∀ b x y, inner ℂ (L b x) y = inner ℂ x (L b y))
    (hnonneg : ∀ b > 0, ∀ x, 0 ≤ (inner ℂ x (L b x)).re)
    (f : H →L[ℂ] ℂ)
    (haug : ∀ b > 0, ∃ ε > 0, ∀ x : H,
      ε * ‖x‖ ^ 2 ≤ (inner ℂ x (L b x)).re + ‖f x‖ ^ 2)
    (hcompact : IsCompact {b : ℝ | 0 < b ∧ ¬ OperatorCoercive (L b)})
    (hgood : ∃ b > 0, OperatorCoercive (L b)) :
    {b : ℝ | 0 < b ∧ ¬ OperatorCoercive (L b)}.Finite := by
  have hunit : ∀ b > 0, IsUnit (rankOneAugmentation (L b) f) := by
    intro b hb
    exact isUnit_rankOneAugmentation (L b) f (haug b hb)
  refine finite_bad_of_compact_of_scalar_good_of_unit_augmentation
    L f ?_ hsymm hnonneg hunit hcompact ?_
  · intro b hb
    exact analyticAt_rankOneAugmentation f (hL b hb)
  · rcases hgood with ⟨b, hb, hcoercive⟩
    exact ⟨b, hb,
      rankOneInverse_value_ne_one_of_operatorCoercive
        (L b) f (hunit b hb) hcoercive⟩

/-- Remaining analytic reduction: extend the continuous form, invert its
coercive rank-one augmentation, and apply the scalar isolated-zero theorem. -/
private theorem finite_bad_of_compact_of_good_of_augmented_gap {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H)
    (hL : ∀ b > 0, AnalyticAt ℝ L b)
    (hsymm : ∀ b x y, inner ℂ (L b x) y = inner ℂ x (L b y))
    (hnonneg : ∀ b > 0, ∀ x, 0 ≤ (inner ℂ x (L b x)).re)
    (S : Submodule ℂ H) (hS : Dense (S : Set H)) (ℓ : S →ₗ[ℂ] ℂ)
    (hℓ : Continuous ℓ)
    (haug : ∀ b > 0, ∃ ε > 0, ∀ x : S,
      ε * ‖(x : H)‖ ^ 2 ≤
        (inner ℂ (x : H) (L b x)).re + ‖ℓ x‖ ^ 2)
    (hcompact : IsCompact {b : ℝ | 0 < b ∧ ¬ OperatorCoercive (L b)})
    (hgood : ∃ b > 0, OperatorCoercive (L b)) :
    {b : ℝ | 0 < b ∧ ¬ OperatorCoercive (L b)}.Finite := by
  classical
  rcases exists_continuous_form_extension S hS ℓ hℓ with ⟨f, hf⟩
  refine finite_bad_of_compact_of_good_of_extended_augmented_gap
    L hL hsymm hnonneg f ?_ hcompact hgood
  intro b hb
  rcases haug b hb with ⟨ε, hε, hbound⟩
  refine ⟨ε, hε, ?_⟩
  intro x
  refine augmented_bound_on_closure (L b) f ε
    (s := (S : Set H)) ?_ (hS x)
  intro y hy
  have hyf : f y = ℓ (⟨y, hy⟩ : S) := hf ⟨y, hy⟩
  rw [hyf]
  exact hbound ⟨y, hy⟩

/-- The remaining spectral-analytic argument, with compactness and one good
parameter supplied separately. -/
private theorem finite_bad_of_compact_of_good {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H)
    (hL : ∀ b > 0, AnalyticAt ℝ L b)
    (hsymm : ∀ b x y, inner ℂ (L b x) y = inner ℂ x (L b y))
    (hnonneg : ∀ b > 0, ∀ x, 0 ≤ (inner ℂ x (L b x)).re)
    (S : Submodule ℂ H) (hS : Dense (S : Set H)) (ℓ : S →ₗ[ℂ] ℂ)
    (hgap : ∀ b > 0, ∃ ε > 0, ∀ x : S, ℓ x = 0 →
      ε * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (x : H) (L b x)).re)
    (hcompact : IsCompact {b : ℝ | 0 < b ∧ ¬ OperatorCoercive (L b)})
    (hgood : ∃ b > 0, OperatorCoercive (L b)) :
    {b : ℝ | 0 < b ∧ ¬ OperatorCoercive (L b)}.Finite := by
  classical
  by_cases hker : Dense (S.subtype '' (LinearMap.ker ℓ : Set S))
  · apply Set.finite_empty.subset
    intro b hb
    exact False.elim
      (hb.2 (coercive_of_dense_kernel (L b) S ℓ hker (hgap b hb.1)))
  · have hcont : Continuous ℓ :=
      continuous_form_of_not_dense_image_kernel S hS ℓ hker
    have hne : ℓ ≠ 0 := by
      intro hz
      apply hker
      apply dense_image_of_dense_submodule_kernel S hS ℓ
      intro x
      apply subset_closure
      change ℓ x = 0
      simp only [hz, LinearMap.zero_apply]
    rcases exists_normalized_form_vector ℓ hne with ⟨u, hu⟩
    refine finite_bad_of_compact_of_good_of_augmented_gap L hL hsymm hnonneg
      S hS ℓ hcont ?_ hcompact hgood
    intro b hb
    exact gap_implies_augmented_gap (L b) (hnonneg b hb) S ℓ u hu (hgap b hb)

/-- Let `L b` be nonnegative symmetric operators that depend analytically on `b > 0`, coercive on the kernel of one linear functional, and
coercive for small and for large `b`. Then `L b` is coercive for all `b > 0` except finitely many. -/
theorem finite_not_coercive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (hL : ∀ b > 0, AnalyticAt ℝ L b) (hsymm : ∀ b x y, inner ℂ (L b x) y = inner ℂ x (L b y))
    (hnonneg : ∀ b > 0, ∀ x, 0 ≤ (inner ℂ x (L b x)).re) (S : Submodule ℂ H) (hS : Dense (S : Set H)) (ℓ : S →ₗ[ℂ] ℂ)
    (hgap : ∀ b > 0, ∃ ε > 0, ∀ x : S, ℓ x = 0 → ε * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (x : H) (L b x)).re) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hfar : ∀ b > 0, b < b₁ ∨ b₂ < b → ∃ ε > 0, ∀ x, ε * ‖x‖ ^ 2 ≤ (inner ℂ x (L b x)).re) :
    {b : ℝ | 0 < b ∧ ¬ ∃ ε > 0, ∀ x, ε * ‖x‖ ^ 2 ≤ (inner ℂ x (L b x)).re}.Finite := by
  change {b : ℝ | 0 < b ∧ ¬ OperatorCoercive (L b)}.Finite
  refine finite_bad_of_compact_of_good L hL hsymm hnonneg S hS ℓ hgap
    (isCompact_bad_set L hL hb₁ hfar) ?_
  refine ⟨b₁ / 2, half_pos hb₁, ?_⟩
  exact hfar (b₁ / 2) (half_pos hb₁) (Or.inl (by linarith))

end ShearStability.Couette
