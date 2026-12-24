-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-!
# The gap of a nonnegative form with a compact part
-/

@[expose] public section

namespace ShearStability.Periods

open Filter Topology
open scoped ComplexConjugate

private theorem linear_coefficient_eq_zero
    (b d : ℝ) (hd : 0 ≤ d)
    (h : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * d) :
    b = 0 := by
  have hd1 : d + 1 ≠ 0 := by linarith
  have hmul :=
    mul_nonneg (h (-b / (d + 1))) (sq_nonneg (d + 1))
  have heq :
      (2 * (-b / (d + 1)) * b + (-b / (d + 1)) ^ 2 * d) *
          (d + 1) ^ 2 =
        -(b ^ 2) * (d + 2) := by
    field_simp [hd1] <;> ring
  rw [heq] at hmul
  have hb2 : b ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg (sq_nonneg b) hd]
  have hb0 : b ^ 2 = 0 := le_antisymm hb2 (sq_nonneg b)
  exact sq_eq_zero_iff.mp hb0

private theorem form_smul_left
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (a : ℂ) (x y : V) :
    B (a • x) y = conj a * B x y := by
  have h :=
    congrArg (fun F : V →L[ℂ] ℂ => F y) (map_smulₛₗ B a x)
  simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul] using h

private theorem null_annihilates
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hsymm : ∀ u v, B u v = conj (B v u))
    (hnonneg : ∀ v, 0 ≤ (B v v).re)
    (n : V) (hn : (B n n).re = 0) :
    ∀ v, B n v = 0 := by
  have hexpand (z : V) (t : ℝ) :
      (B (n + (t : ℂ) • z) (n + (t : ℂ) • z)).re =
        (B n n).re + 2 * t * (B n z).re +
          t ^ 2 * (B z z).re := by
    have ht : conj (t : ℂ) = (t : ℂ) := by simp
    have hcomplex :
        B (n + (t : ℂ) • z) (n + (t : ℂ) • z) =
          B n n + (t : ℂ) * B n z +
            (t : ℂ) * conj (B n z) +
              ((t : ℂ) * (t : ℂ)) * B z z := by
      calc
        B (n + (t : ℂ) • z) (n + (t : ℂ) • z) =
            B n (n + (t : ℂ) • z) +
              conj (t : ℂ) * B z (n + (t : ℂ) • z) := by
          have h :=
            congrArg
              (fun F : V →L[ℂ] ℂ => F (n + (t : ℂ) • z))
              (map_add B n ((t : ℂ) • z))
          simpa only [ContinuousLinearMap.add_apply, form_smul_left] using h
        _ = (B n n + (t : ℂ) * B n z) +
              conj (t : ℂ) * (B z n + (t : ℂ) * B z z) := by
          simp only [map_add, map_smul, smul_eq_mul]
        _ = B n n + (t : ℂ) * B n z +
              (t : ℂ) * conj (B n z) +
                ((t : ℂ) * (t : ℂ)) * B z z := by
          rw [ht, hsymm z n]
          ring
    rw [hcomplex]
    simp [Complex.mul_re, pow_two] <;> ring
  have hre (z : V) : (B n z).re = 0 := by
    apply linear_coefficient_eq_zero
      (B n z).re (B z z).re (hnonneg z)
    intro t
    have hpos := hnonneg (n + (t : ℂ) • z)
    rw [hexpand z t, hn] at hpos
    simpa only [zero_add] using hpos
  intro v
  have him : (B n v).im = 0 := by
    have hi := hre (Complex.I • v)
    simpa [map_smul, smul_eq_mul, Complex.mul_re] using hi
  apply Complex.ext
  · simpa only [Complex.zero_re] using hre v
  · simpa only [Complex.zero_im] using him

private def formKernel
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ) : Submodule ℂ V where
  carrier := {n | ∀ v, B n v = 0}
  zero_mem' := by
    intro v
    simp
  add_mem' := by
    intro x y hx hy v
    simp [map_add, hx v, hy v]
  smul_mem' := by
    intro a x hx v
    simp [map_smulₛₗ, hx v]

private theorem mem_formKernel_iff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hsymm : ∀ u v, B u v = conj (B v u))
    (hnonneg : ∀ v, 0 ≤ (B v v).re)
    (v : V) :
    v ∈ formKernel B ↔ (B v v).re = 0 := by
  constructor
  · intro hv
    change ∀ w : V, B v w = 0 at hv
    simp only [hv v, Complex.zero_re]
  · intro hv
    change ∀ w : V, B v w = 0
    exact null_annihilates B hsymm hnonneg v hv

private theorem formKernel_isClosed
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ) :
    IsClosed (formKernel B : Set V) := by
  change IsClosed {x : V | ∀ v : V, B x v = 0}
  have hset :
      {x : V | ∀ v : V, B x v = 0} =
        ⋂ v : V, {x : V | B x v = 0} := by
    ext x
    simp
  rw [hset]
  apply isClosed_iInter
  intro v
  exact isClosed_eq (by fun_prop) continuous_const

private theorem form_real_smul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (t : ℝ) (v : V) :
    (B ((t : ℂ) • v) ((t : ℂ) • v)).re =
      t ^ 2 * (B v v).re := by
  have ht : conj (t : ℂ) = (t : ℂ) := by simp
  rw [form_smul_left, ht, map_smul]
  simp [smul_eq_mul, Complex.mul_re, pow_two] <;> ring

private theorem form_parallelogram
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (x y : V) :
    (B (x - y) (x - y)).re + (B (x + y) (x + y)).re =
      2 * (B x x).re + 2 * (B y y).re := by
  have hcomplex :
      B (x - y) (x - y) + B (x + y) (x + y) =
        2 * B x x + 2 * B y y := by
    simp only [map_sub, map_add, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply]
    ring
  simpa [Complex.mul_re] using congrArg Complex.re hcomplex

private theorem form_sub_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hnonneg : ∀ v, 0 ≤ (B v v).re)
    (x y : V) :
    (B (x - y) (x - y)).re ≤
      2 * (B x x).re + 2 * (B y y).re := by
  have hp := form_parallelogram B x y
  have hpos := hnonneg (x + y)
  linarith

private theorem form_sub_kernel
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hsymm : ∀ u v, B u v = conj (B v u))
    (v n : V) (hn : n ∈ formKernel B) :
    (B (v - n) (v - n)).re = (B v v).re := by
  change ∀ w : V, B n w = 0 at hn
  have hvn : B v n = 0 := by
    rw [hsymm v n, hn v]
    simp
  have hcomplex : B (v - n) (v - n) = B v v := by
    simp only [map_sub, ContinuousLinearMap.sub_apply, hn, hvn, sub_zero]
  rw [hcomplex]

/-- Normalize a vector witnessing failure of a lower bound. -/
private theorem normalize_form_lt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (K : Submodule ℂ V)
    (x : V) (hxK : x ∈ K)
    {a : ℝ} (hsmall : (B x x).re < a * ‖x‖ ^ 2) :
    ∃ y : V, y ∈ K ∧ ‖y‖ = 1 ∧ (B y y).re < a := by
  have hx0 : x ≠ 0 := by
    intro h
    subst x
    simpa using hsmall
  have hxnormne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hxnormpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, K.smul_mem _ hxK, ?_, ?_⟩
  · rw [norm_smul]
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hxnormpos), inv_mul_cancel₀ hxnormne]
  · rw [form_real_smul]
    have heq : ‖x‖⁻¹ ^ 2 * (a * ‖x‖ ^ 2) = a := by
      field_simp [hxnormne] <;> ring
    calc
      ‖x‖⁻¹ ^ 2 * (B x x).re <
          ‖x‖⁻¹ ^ 2 * (a * ‖x‖ ^ 2) :=
        mul_lt_mul_of_pos_left hsmall
          (sq_pos_of_pos (inv_pos.mpr hxnormpos))
      _ = a := heq

/-- Vanishing form values and a Cauchy compact part force a Cauchy sequence. -/
private theorem form_small_cauchy
    {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (J : V →L[ℂ] H)
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hnonneg : ∀ v, 0 ≤ (B v v).re)
    {c C : ℝ} (hc : 0 < c)
    (hcoer : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re + C * ‖J v‖ ^ 2)
    (x : ℕ → V)
    (hQ : Tendsto (fun n => (B (x n) (x n)).re) atTop (𝓝 0))
    (hJx : CauchySeq fun n => J (x n)) :
    CauchySeq x := by
  rw [Metric.cauchySeq_iff] at hJx ⊢
  intro ε hε
  let η : ℝ := c * ε ^ 2 / (8 * (|C| + 1))
  have hdenpos : 0 < 8 * (|C| + 1) := by positivity
  have hden : 8 * (|C| + 1) ≠ 0 := ne_of_gt hdenpos
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hηeq : η * (8 * (|C| + 1)) = c * ε ^ 2 := by
    dsimp [η]
    exact div_mul_cancel₀ _ hden
  have hQevent :
      ∀ᶠ n in atTop, (B (x n) (x n)).re < η :=
    hQ.eventually (gt_mem_nhds hη)
  obtain ⟨NQ, hNQ⟩ := eventually_atTop.1 hQevent
  obtain ⟨NJ, hNJ⟩ := hJx (min η 1) (lt_min hη zero_lt_one)
  refine ⟨max NQ NJ, ?_⟩
  intro i hi j hj
  have hiQ : NQ ≤ i := (le_max_left NQ NJ).trans hi
  have hjQ : NQ ≤ j := (le_max_left NQ NJ).trans hj
  have hiJ : NJ ≤ i := (le_max_right NQ NJ).trans hi
  have hjJ : NJ ≤ j := (le_max_right NQ NJ).trans hj
  have hQi : (B (x i) (x i)).re < η := hNQ i hiQ
  have hQj : (B (x j) (x j)).re < η := hNQ j hjQ
  have hdist :
      dist (J (x i)) (J (x j)) < min η 1 :=
    hNJ i hiJ j hjJ
  have hdη : ‖J (x i) - J (x j)‖ < η := by
    simpa only [dist_eq_norm] using
      lt_of_lt_of_le hdist (min_le_left η 1)
  have hd1 : ‖J (x i) - J (x j)‖ < 1 := by
    simpa only [dist_eq_norm] using
      lt_of_lt_of_le hdist (min_le_right η 1)
  have hd2 :
      ‖J (x i) - J (x j)‖ ^ 2 ≤ ‖J (x i) - J (x j)‖ := by
    have hmul :=
      mul_le_mul_of_nonneg_left (le_of_lt hd1)
        (norm_nonneg (J (x i) - J (x j)))
    nlinarith only [hmul]
  have hCbound :
      C * ‖J (x i) - J (x j)‖ ^ 2 ≤ |C| * η := by
    calc
      C * ‖J (x i) - J (x j)‖ ^ 2 ≤
          |C| * ‖J (x i) - J (x j)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
      _ ≤ |C| * ‖J (x i) - J (x j)‖ :=
        mul_le_mul_of_nonneg_left hd2 (abs_nonneg C)
      _ ≤ |C| * η :=
        mul_le_mul_of_nonneg_left (le_of_lt hdη) (abs_nonneg C)
  have hcoerij := hcoer (x i - x j)
  have hJsub : J (x i - x j) = J (x i) - J (x j) :=
    map_sub J _ _
  rw [hJsub] at hcoerij
  have hform := form_sub_le B hnonneg (x i) (x j)
  have hbound : c * ‖x i - x j‖ ^ 2 < c * ε ^ 2 := by
    nlinarith only [hcoerij, hform, hCbound, hQi, hQj, hηeq, hη,
      mul_nonneg (abs_nonneg C) (le_of_lt hη)]
  have hsq : ‖x i - x j‖ ^ 2 < ε ^ 2 := by
    by_contra h
    have hle : ε ^ 2 ≤ ‖x i - x j‖ ^ 2 := le_of_not_gt h
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hc)
    exact (not_lt_of_ge hmul) hbound
  have hnormlt : ‖x i - x j‖ < ε :=
    (sq_lt_sq₀ (norm_nonneg _) (le_of_lt hε)).mp hsq
  simpa only [dist_eq_norm] using hnormlt

/-- The form has a positive lower bound on the orthogonal complement of its kernel. -/
private theorem exists_orthogonal_gap
    {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (J : V →L[ℂ] H)
    (hJ : ∀ x : ℕ → V, (∃ R, ∀ n, ‖x n‖ ≤ R) →
      ∃ s : ℕ → ℕ, StrictMono s ∧ CauchySeq fun n => J (x (s n)))
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hsymm : ∀ u v, B u v = conj (B v u))
    (hnonneg : ∀ v, 0 ≤ (B v v).re)
    {c C : ℝ} (hc : 0 < c)
    (hcoer : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re + C * ‖J v‖ ^ 2) :
    ∃ m > 0, ∀ x : V, x ∈ (formKernel B)ᗮ →
      m * ‖x‖ ^ 2 ≤ (B x x).re := by
  classical
  by_contra hgap
  push_neg at hgap
  have hunit :
      ∀ j : ℕ, ∃ x : V,
        x ∈ (formKernel B)ᗮ ∧ ‖x‖ = 1 ∧
          (B x x).re < (1 / 2 : ℝ) ^ j := by
    intro j
    obtain ⟨x, hxorth, hxsmall⟩ :=
      hgap ((1 / 2 : ℝ) ^ j) (by positivity)
    exact normalize_form_lt B (formKernel B)ᗮ x hxorth hxsmall
  choose x hxorth hxnorm hxsmall using hunit
  have hbounded : ∃ R : ℝ, ∀ n, ‖x n‖ ≤ R :=
    ⟨1, fun n => (hxnorm n).le⟩
  obtain ⟨s, hs, hJs⟩ := hJ x hbounded
  have hrate :
      Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hQx :
      Tendsto (fun n => (B (x n) (x n)).re) atTop (𝓝 0) :=
    squeeze_zero (fun n => hnonneg (x n))
      (fun n => (hxsmall n).le) hrate
  have hQsub :
      Tendsto (fun n => (B (x (s n)) (x (s n))).re) atTop (𝓝 0) :=
    hQx.comp hs.tendsto_atTop
  have hCauchy : CauchySeq (fun n => x (s n)) :=
    form_small_cauchy J B hnonneg hc hcoer
      (fun n => x (s n)) hQsub hJs
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hynorm : ‖y‖ = 1 := by
    have hnormlim :
        Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 ‖y‖) := by
      simpa only [hxnorm] using hy.norm
    exact tendsto_nhds_unique hnormlim tendsto_const_nhds
  have hQcont : Continuous (fun v : V => (B v v).re) := by
    fun_prop
  have hyQ : (B y y).re = 0 :=
    tendsto_nhds_unique ((hQcont.tendsto y).comp hy) hQsub
  have hyorth : y ∈ (formKernel B)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hinnerzero : ∀ n : ℕ, inner ℂ u (x (s n)) = 0 := by
      intro n
      exact ((formKernel B).mem_orthogonal _).mp (hxorth (s n)) u hu
    have hinnercont : Continuous (fun v : V => inner ℂ u v) := by
      fun_prop
    have hinnerlim :
        Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (inner ℂ u y)) := by
      simpa only [Function.comp_def, hinnerzero] using
        ((hinnercont.tendsto y).comp hy)
    exact tendsto_nhds_unique hinnerlim tendsto_const_nhds
  have hyK : y ∈ formKernel B :=
    (mem_formKernel_iff B hsymm hnonneg y).mpr hyQ
  have hself : inner ℂ y y = 0 :=
    ((formKernel B).mem_orthogonal y).mp hyorth y hyK
  have hyzero : y = 0 := inner_self_eq_zero.mp hself
  norm_num [hyzero] at hynorm

/-- The remaining compactness step, expressed without the controlled operator. -/
private theorem exists_kernel_representative_gap
    {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (J : V →L[ℂ] H)
    (hJ : ∀ x : ℕ → V, (∃ R, ∀ n, ‖x n‖ ≤ R) →
      ∃ s : ℕ → ℕ, StrictMono s ∧ CauchySeq fun n => J (x (s n)))
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hsymm : ∀ u v, B u v = conj (B v u))
    (hnonneg : ∀ v, 0 ≤ (B v v).re)
    {c C : ℝ} (hc : 0 < c)
    (hcoer : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re + C * ‖J v‖ ^ 2) :
    ∃ m > 0, ∀ v : V, ∃ n : V,
      n ∈ formKernel B ∧ m * ‖v - n‖ ^ 2 ≤ (B v v).re := by
  letI : CompleteSpace (formKernel B) :=
    (formKernel_isClosed B).completeSpace_coe
  obtain ⟨m, hm, hgap⟩ :=
    exists_orthogonal_gap J hJ B hsymm hnonneg hc hcoer
  refine ⟨m, hm, ?_⟩
  intro v
  obtain ⟨n, hn, horth⟩ :=
    Submodule.HasOrthogonalProjection.exists_orthogonal
      (K := formKernel B) v
  refine ⟨n, hn, ?_⟩
  calc
    m * ‖v - n‖ ^ 2 ≤ (B (v - n) (v - n)).re :=
      hgap (v - n) horth
    _ = (B v v).re := form_sub_kernel B hsymm v n hn

/-- A nonnegative form that is coercive up to a compact part controls every bounded operator that vanishes on its kernel. -/
theorem exists_gap {V H H' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup H]
    [NormedSpace ℂ H] [NormedAddCommGroup H'] [NormedSpace ℂ H'] (J : V →L[ℂ] H)
    (hJ : ∀ x : ℕ → V, (∃ R, ∀ n, ‖x n‖ ≤ R) → ∃ s : ℕ → ℕ, StrictMono s ∧ CauchySeq fun n => J (x (s n)))
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ) (hsymm : ∀ u v, B u v = conj (B v u)) (hnonneg : ∀ v, 0 ≤ (B v v).re) {c C : ℝ} (hc : 0 < c)
    (hcoer : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re + C * ‖J v‖ ^ 2) (T : V →L[ℂ] H') (hT : ∀ v, (B v v).re = 0 → T v = 0) :
    ∃ M > 0, ∀ v, ‖T v‖ ^ 2 ≤ M * (B v v).re := by
  obtain ⟨m, hm, hgap⟩ :=
    exists_kernel_representative_gap J hJ B hsymm hnonneg hc hcoer
  have hcoeff : 0 ≤ ‖T‖ ^ 2 / m :=
    div_nonneg (sq_nonneg _) (le_of_lt hm)
  refine ⟨‖T‖ ^ 2 / m + 1, by linarith, ?_⟩
  intro v
  obtain ⟨n, hn, hnv⟩ := hgap v
  have hnq : (B n n).re = 0 :=
    (mem_formKernel_iff B hsymm hnonneg n).mp hn
  have hnT : T n = 0 := hT n hnq
  have hnorm : ‖T v‖ ≤ ‖T‖ * ‖v - n‖ := by
    simpa only [map_sub, hnT, sub_zero] using T.le_opNorm (v - n)
  have hsq : ‖T v‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖v - n‖ ^ 2 := by
    have hmul :=
      mul_le_mul hnorm hnorm (norm_nonneg (T v))
        (mul_nonneg (norm_nonneg T) (norm_nonneg (v - n)))
    nlinarith only [hmul]
  have hscaled :
      ‖T‖ ^ 2 * ‖v - n‖ ^ 2 ≤
        (‖T‖ ^ 2 / m) * (B v v).re := by
    calc
      ‖T‖ ^ 2 * ‖v - n‖ ^ 2 =
          (‖T‖ ^ 2 / m) * (m * ‖v - n‖ ^ 2) := by
        field_simp [ne_of_gt hm] <;> ring
      _ ≤ (‖T‖ ^ 2 / m) * (B v v).re :=
        mul_le_mul_of_nonneg_left hnv hcoeff
  calc
    ‖T v‖ ^ 2 ≤ (‖T‖ ^ 2 / m) * (B v v).re :=
      hsq.trans hscaled
    _ ≤ (‖T‖ ^ 2 / m + 1) * (B v v).re := by
      nlinarith only [hnonneg v]

end ShearStability.Periods
