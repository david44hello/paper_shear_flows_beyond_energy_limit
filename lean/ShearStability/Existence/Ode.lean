-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Global solutions of an ordinary differential equation with a one-sided linear bound
-/

@[expose] public section

namespace ShearStability.Existence

open MeasureTheory Set Filter Topology
open scoped NNReal

private noncomputable def radialScale {X : Type*} [NormedAddCommGroup X] (R : ℝ) (x : X) : ℝ :=
  if ‖x‖ ≤ R then 1 else R / ‖x‖

private noncomputable def radialProj {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : ℝ) (x : X) : X :=
  radialScale R x • x

private lemma radialScale_pos {X : Type*} [NormedAddCommGroup X] {R : ℝ} (hR : 0 < R) (x : X) :
    0 < radialScale R x := by
  unfold radialScale
  split_ifs with h
  · exact one_pos
  · exact div_pos hR (hR.trans (not_le.mp h))

private lemma radialScale_le_one {X : Type*} [NormedAddCommGroup X] {R : ℝ} (hR : 0 < R) (x : X) :
    radialScale R x ≤ 1 := by
  unfold radialScale
  split_ifs with h
  · exact le_rfl
  · exact (div_le_one (hR.trans (not_le.mp h))).mpr (le_of_lt (not_le.mp h))

private lemma radialProj_eq_self {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : ℝ} {x : X} (hx : ‖x‖ ≤ R) : radialProj R x = x := by
  simp [radialProj, radialScale, hx]

private lemma norm_radialProj_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : ℝ} (hR : 0 < R) (x : X) : ‖radialProj R x‖ ≤ R := by
  unfold radialProj radialScale
  split_ifs with h
  · simpa using h
  · have hx : 0 < ‖x‖ := hR.trans (not_le.mp h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hx.le), div_mul_cancel₀ R hx.ne']

private lemma radialProj_mem_closedBall {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : ℝ} (hR : 0 < R) (x : X) : radialProj R x ∈ Metric.closedBall (0 : X) R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_radialProj_le hR x

private lemma norm_radialProj_sub_le_of_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : ℝ} (hR : 0 < R) {x y : X} (hxy : ‖x‖ ≤ ‖y‖) :
    ‖radialProj R x - radialProj R y‖ ≤ 2 * ‖x - y‖ := by
  set tx := radialScale R x
  set ty := radialScale R y
  have htx0 : 0 < tx := radialScale_pos hR x
  have htx1 : tx ≤ 1 := radialScale_le_one hR x
  have hdecomp : radialProj R x - radialProj R y = tx • (x - y) + (tx - ty) • y := by
    simp only [radialProj, tx, ty, smul_sub, sub_smul]
    abel
  have hdiff_nonneg : 0 ≤ tx - ty := by
    unfold tx ty radialScale
    split_ifs with hx hy hy
    · linarith
    · have : R / ‖y‖ ≤ 1 := (div_le_one (hR.trans (not_le.mp hy))).mpr (le_of_lt (not_le.mp hy))
      linarith
    · exact absurd (hxy.trans hy) hx
    · have hx0 : 0 < ‖x‖ := hR.trans (not_le.mp hx)
      have : R / ‖y‖ ≤ R / ‖x‖ := div_le_div_of_nonneg_left hR.le hx0 hxy
      linarith
  have hterm2 : (tx - ty) * ‖y‖ ≤ ‖x - y‖ := by
    have hnyx : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le y x
    unfold tx ty radialScale
    split_ifs with hx hy hy
    · simp only [sub_self, zero_mul]
      exact norm_nonneg _
    · have hy0 : 0 < ‖y‖ := hR.trans (not_le.mp hy)
      have hmul : (1 - R / ‖y‖) * ‖y‖ = ‖y‖ - R := by
        rw [sub_mul, one_mul, div_mul_cancel₀ R hy0.ne']
      linarith
    · exact absurd (hxy.trans hy) hx
    · have hx0 : 0 < ‖x‖ := hR.trans (not_le.mp hx)
      have hy0 : 0 < ‖y‖ := hR.trans (not_le.mp hy)
      have hmul : (R / ‖x‖ - R / ‖y‖) * ‖y‖ = (R / ‖x‖) * (‖y‖ - ‖x‖) := by
        rw [sub_mul, mul_sub, div_mul_cancel₀ R hy0.ne', div_mul_cancel₀ R hx0.ne']
      have hRx1 : R / ‖x‖ ≤ 1 := (div_le_one hx0).mpr (le_of_lt (not_le.mp hx))
      have h1 : (R / ‖x‖) * (‖y‖ - ‖x‖) ≤ 1 * (‖y‖ - ‖x‖) :=
        mul_le_mul_of_nonneg_right hRx1 (sub_nonneg.mpr hxy)
      linarith
  rw [hdecomp]
  calc ‖tx • (x - y) + (tx - ty) • y‖
      ≤ ‖tx • (x - y)‖ + ‖(tx - ty) • y‖ := norm_add_le _ _
    _ = tx * ‖x - y‖ + (tx - ty) * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg htx0.le, Real.norm_of_nonneg hdiff_nonneg]
    _ ≤ 1 * ‖x - y‖ + ‖x - y‖ := by
        have hterm1 : tx * ‖x - y‖ ≤ 1 * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right htx1 (norm_nonneg _)
        linarith
    _ = 2 * ‖x - y‖ := by ring

private lemma lipschitzWith_radialProj {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : ℝ} (hR : 0 < R) : LipschitzWith 2 (radialProj R : X → X) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact norm_radialProj_sub_le_of_norm_le hR hxy
  · rw [norm_sub_rev (radialProj R x), norm_sub_rev x]
    exact norm_radialProj_sub_le_of_norm_le hR hyx

private lemma exists_lipschitzOn_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {f : X → X} (hf : ContDiff ℝ 1 f) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.closedBall (0 : X) R) := by
  have hcomp : IsCompact (Metric.closedBall (0 : X) R) := isCompact_closedBall 0 R
  have hcont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨L, hL⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨Real.toNNReal (max L 0), ?_⟩
  refine (convex_closedBall (0 : X) R).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => (hf.differentiable (by simp)).differentiableAt) ?_
  intro x hx
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal (max L 0) (le_max_right L 0)]
  exact (hL x hx).trans (le_max_left L 0)

private lemma exists_lipschitz_truncated {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {f : X → X} (hf : ContDiff ℝ 1 f)
    {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x => f (radialProj R x)) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOn_closedBall hf R
  refine ⟨K * 2, fun x y => ?_⟩
  calc edist (f (radialProj R x)) (f (radialProj R y))
      ≤ K * edist (radialProj R x) (radialProj R y) :=
        hK (radialProj_mem_closedBall hR x) (radialProj_mem_closedBall hR y)
    _ ≤ K * ((2 : ℝ≥0) * edist x y) := by
        gcongr
        exact lipschitzWith_radialProj hR x y
    _ = ↑(K * 2) * edist x y := by
        simp [ENNReal.coe_mul, mul_assoc]

private def clampIcc {a b : ℝ} (hab : a ≤ b) (s : ℝ) : Icc a b :=
  ⟨max a (min b s), le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma continuous_clampIcc {a b : ℝ} (hab : a ≤ b) : Continuous (clampIcc hab) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma clampIcc_of_mem {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Icc a b) :
    clampIcc hab s = ⟨s, hs⟩ :=
  Subtype.ext (by simp [clampIcc, min_eq_right hs.2, max_eq_right hs.1])

private lemma exists_ode_short {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {g : X → X} {K : ℝ≥0} (hg : LipschitzWith K g)
    {a b : ℝ} (hab : a ≤ b) (hKb : (K : ℝ) * (b - a) ≤ 1 / 2) (xₐ : X) :
    ∃ x : ℝ → X, x a = xₐ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt x (g (x t)) (Icc a b) t := by
  let uExt (u : C(Icc a b, X)) : ℝ → X := fun s => u (clampIcc hab s)
  have huExt_cont (u : C(Icc a b, X)) : Continuous (fun s => g (uExt u s)) :=
    hg.continuous.comp (u.continuous.comp (continuous_clampIcc hab))
  let F (u : C(Icc a b, X)) : ℝ → X :=
    fun t => xₐ + intervalIntegral (fun s => g (uExt u s)) a t volume
  have hF_deriv (u : C(Icc a b, X)) (t : ℝ) : HasDerivAt (F u) (g (uExt u t)) t := by
    have hcont := huExt_cont u
    have hi := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable a t)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter
      hcont.continuousAt
    exact hi.const_add xₐ
  have hF_cont (u : C(Icc a b, X)) : Continuous (F u) :=
    continuous_iff_continuousAt.mpr fun t => (hF_deriv u t).continuousAt
  let Φ : C(Icc a b, X) → C(Icc a b, X) :=
    fun u => ⟨fun t => F u t.1, (hF_cont u).comp continuous_subtype_val⟩
  have hΦ : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    refine ((Φ u - Φ v).norm_le (mul_nonneg (by norm_num) (norm_nonneg _))).mpr fun t => ?_
    change ‖F u t.1 - F v t.1‖ ≤ (1 / 2 : ℝ) * ‖u - v‖
    have hsub : F u t.1 - F v t.1 =
        intervalIntegral (fun s => g (uExt u s) - g (uExt v s)) a t.1 volume := by
      simp only [F, add_sub_add_left_eq_sub]
      exact (intervalIntegral.integral_sub
        ((huExt_cont u).intervalIntegrable a t.1)
        ((huExt_cont v).intervalIntegrable a t.1)).symm
    rw [hsub]
    have hbound : ∀ s ∈ uIoc a t.1, ‖g (uExt u s) - g (uExt v s)‖ ≤ (K : ℝ) * ‖u - v‖ := by
      intro s _
      have h1 : ‖g (uExt u s) - g (uExt v s)‖ ≤ (K : ℝ) * ‖uExt u s - uExt v s‖ := by
        simpa only [dist_eq_norm] using hg.dist_le_mul (uExt u s) (uExt v s)
      have h2 : ‖uExt u s - uExt v s‖ ≤ ‖u - v‖ :=
        (u - v).norm_coe_le_norm (clampIcc hab s)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hta : |t.1 - a| ≤ b - a := by
      rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]
      exact sub_le_sub_right t.2.2 a
    calc ‖intervalIntegral (fun s => g (uExt u s) - g (uExt v s)) a t.1 volume‖
        ≤ (K : ℝ) * ‖u - v‖ * |t.1 - a| := hint
      _ ≤ (K : ℝ) * ‖u - v‖ * (b - a) :=
          mul_le_mul_of_nonneg_left hta (mul_nonneg K.coe_nonneg (norm_nonneg _))
      _ = ((K : ℝ) * (b - a)) * ‖u - v‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖u - v‖ := mul_le_mul_of_nonneg_right hKb (norm_nonneg _)
  obtain ⟨u, hu, _⟩ := hΦ.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨F u, ?_, ?_⟩
  · simp [F, intervalIntegral.integral_same]
  · intro t ht
    have hFu : F u t = uExt u t := by
      have h1 : (Φ u) ⟨t, ht⟩ = u ⟨t, ht⟩ := congr_arg (fun w : C(Icc a b, X) => w ⟨t, ht⟩) hu
      simpa [Φ, uExt, clampIcc_of_mem hab ht] using h1
    rw [hFu]
    exact (hF_deriv u t).hasDerivWithinAt

private lemma glue_ode_Icc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → X} {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) {x₁ x₂ : ℝ → X}
    (hx₁ : ∀ t ∈ Icc 0 a, HasDerivWithinAt x₁ (g (x₁ t)) (Icc 0 a) t)
    (hx₂ : ∀ t ∈ Icc a b, HasDerivWithinAt x₂ (g (x₂ t)) (Icc a b) t)
    (hjoin : x₁ a = x₂ a) :
    ∃ x : ℝ → X, x 0 = x₁ 0 ∧ ∀ t ∈ Icc 0 b, HasDerivWithinAt x (g (x t)) (Icc 0 b) t := by
  let x : ℝ → X := fun t => if t ≤ a then x₁ t else x₂ t
  refine ⟨x, if_pos ha0, fun t ht => ?_⟩
  rcases lt_trichotomy t a with hlt | hta | hgt
  · have hxt : x t = x₁ t := if_pos hlt.le
    have hmem : Icc 0 a ∈ 𝓝[Icc 0 b] t :=
      mem_nhdsWithin.mpr ⟨Iio a, isOpen_Iio, hlt, fun τ hτ => ⟨hτ.2.1, le_of_lt hτ.1⟩⟩
    have heq : x =ᶠ[𝓝[Icc 0 b] t] x₁ :=
      Filter.EventuallyEq.filter_mono
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun τ hτ => if_pos (le_of_lt hτ))
        nhdsWithin_le_nhds
    rw [hxt]
    exact ((hx₁ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq heq hxt
  · rw [hta]
    have hxt : x a = x₁ a := if_pos le_rfl
    have hleft : HasDerivWithinAt x (g (x a)) (Icc 0 a) a := by
      rw [hxt]
      exact (hx₁ a ⟨ha0, le_rfl⟩).congr (fun τ hτ => if_pos hτ.2) hxt
    have hright : HasDerivWithinAt x (g (x a)) (Icc a b) a := by
      have hxa2 : x a = x₂ a := hxt.trans hjoin
      rw [hxa2]
      refine (hx₂ a ⟨le_rfl, hab⟩).congr (fun τ hτ => ?_) hxa2
      by_cases hτa : τ ≤ a
      · have hτeq : τ = a := le_antisymm hτa hτ.1
        rw [hτeq]
        exact hxa2
      · exact if_neg hτa
    rw [← Icc_union_Icc_eq_Icc ha0 hab]
    rw [hasDerivWithinAt_iff_tendsto_slope] at hleft hright ⊢
    rw [Set.union_diff_distrib, nhdsWithin_union]
    exact hleft.sup hright
  · have hxt : x t = x₂ t := if_neg (not_le.mpr hgt)
    have hmem : Icc a b ∈ 𝓝[Icc 0 b] t :=
      mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hgt, fun τ hτ => ⟨le_of_lt hτ.1, hτ.2.2⟩⟩
    have heq : x =ᶠ[𝓝[Icc 0 b] t] x₂ :=
      Filter.EventuallyEq.filter_mono
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun τ hτ => if_neg (not_le.mpr hτ))
        nhdsWithin_le_nhds
    rw [hxt]
    exact ((hx₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq heq hxt

private lemma exists_ode_of_lipschitz {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {g : X → X} {K : ℝ≥0} (hg : LipschitzWith K g)
    {T : ℝ} (hT : 0 ≤ T) (x₀ : X) :
    ∃ x : ℝ → X, x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (g (x t)) (Icc 0 T) t := by
  let N : ℕ := ⌈2 * (K : ℝ) * T⌉₊ + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let δ : ℝ := T / (N : ℝ)
  have hδ0 : 0 ≤ δ := div_nonneg hT hNpos.le
  have hNδ : (N : ℝ) * δ = T := mul_div_cancel₀ T hNpos.ne'
  have h2KT : 2 * (K : ℝ) * T ≤ (N : ℝ) := by
    have hceil : 2 * (K : ℝ) * T ≤ (⌈2 * (K : ℝ) * T⌉₊ : ℝ) := Nat.le_ceil _
    dsimp [N]
    push_cast
    linarith
  have hKδ : (K : ℝ) * δ ≤ 1 / 2 := by
    have hrew : (K : ℝ) * δ = (K : ℝ) * T / (N : ℝ) := by dsimp [δ]; ring
    rw [hrew, div_le_iff₀ hNpos]
    linarith
  have hind : ∀ n : ℕ, ∃ x : ℝ → X,
      x 0 = x₀ ∧ ∀ t ∈ Icc 0 ((n : ℝ) * δ), HasDerivWithinAt x (g (x t)) (Icc 0 ((n : ℝ) * δ)) t := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => x₀, rfl, fun t ht => ?_⟩
      have hset : Icc (0 : ℝ) ((0 : ℕ) * δ) = {0} := by simp
      rw [hset] at ht ⊢
      have ht0 : t = 0 := mem_singleton_iff.mp ht
      subst ht0
      rw [hasDerivWithinAt_iff_tendsto_slope, Set.diff_self, nhdsWithin_empty]
      exact tendsto_bot
    | succ n ih =>
      obtain ⟨x₁, hx₁0, hx₁⟩ := ih
      let a : ℝ := (n : ℝ) * δ
      let b : ℝ := ((n + 1 : ℕ) : ℝ) * δ
      have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg n) hδ0
      have hba : b - a = δ := by dsimp [a, b]; push_cast; ring
      have hab : a ≤ b := by linarith
      obtain ⟨x₂, hx₂a, hx₂⟩ := exists_ode_short hg hab (by rwa [hba]) (x₁ a)
      obtain ⟨x, hx0, hx⟩ := glue_ode_Icc ha0 hab hx₁ hx₂ hx₂a.symm
      exact ⟨x, hx0.trans hx₁0, hx⟩
  obtain ⟨x, hx0, hx⟩ := hind N
  rw [hNδ] at hx
  exact ⟨x, hx0, hx⟩

private lemma norm_le_exp_mul_of_inner_deriv_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) {z z' : ℝ → X}
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (z' t) (Icc 0 T) t)
    (hbound : ∀ t ∈ Icc 0 T, inner ℝ (z' t) (z t) ≤ M * ‖z t‖ ^ 2) :
    ∀ t ∈ Icc 0 T, ‖z t‖ ≤ Real.exp (M * t) * ‖z 0‖ := by
  let φ : ℝ → ℝ := fun t => Real.exp (-(2 * M) * t) * ‖z t‖ ^ 2
  have hφ_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt φ
        (Real.exp (-(2 * M) * t) * (2 * inner ℝ (z' t) (z t) - 2 * M * ‖z t‖ ^ 2))
        (Icc 0 T) t := by
    intro t ht
    have hnormsq : HasDerivWithinAt (fun τ => ‖z τ‖ ^ 2) (2 * inner ℝ (z' t) (z t)) (Icc 0 T) t := by
      have hi := HasDerivWithinAt.inner ℝ (hz t ht) (hz t ht)
      have hfun : (fun τ => inner ℝ (z τ) (z τ)) = (fun τ => ‖z τ‖ ^ 2) :=
        funext fun τ => real_inner_self_eq_norm_sq (z τ)
      rw [hfun] at hi
      convert hi using 1
      rw [real_inner_comm (z t) (z' t)]
      ring
    have hexp : HasDerivWithinAt (fun τ => Real.exp (-(2 * M) * τ))
        (Real.exp (-(2 * M) * t) * -(2 * M)) (Icc 0 T) t := by
      have hlin : HasDerivWithinAt (fun τ => -(2 * M) * τ) (-(2 * M) * 1) (Icc 0 T) t :=
        (hasDerivWithinAt_id t (Icc 0 T)).const_mul (-(2 * M))
      convert hlin.exp using 1
      ring
    convert hexp.mul hnormsq using 1
    ring
  have hφ_cont : ContinuousOn φ (Icc 0 T) := fun t ht => (hφ_deriv t ht).continuousWithinAt
  have hφ_anti : AntitoneOn φ (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hφ_cont
      (fun t ht => (hφ_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [hbound t (interior_subset ht)]))
  intro t ht
  have hle : φ t ≤ φ 0 := hφ_anti (left_mem_Icc.mpr hT) ht ht.1
  have hsq : ‖z t‖ ^ 2 ≤ (Real.exp (M * t) * ‖z 0‖) ^ 2 := by
    have h1 : Real.exp (-(2 * M) * t) * ‖z t‖ ^ 2 ≤ ‖z 0‖ ^ 2 := by
      simpa [φ] using hle
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * M * t)).le
    have hexp_mul : Real.exp (2 * M * t) * (Real.exp (-(2 * M) * t) * ‖z t‖ ^ 2) = ‖z t‖ ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]
      have : 2 * M * t + -(2 * M) * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have hexp_sq : Real.exp (2 * M * t) * ‖z 0‖ ^ 2 = (Real.exp (M * t) * ‖z 0‖) ^ 2 := by
      rw [show 2 * M * t = M * t + M * t by ring, Real.exp_add, ← sq, mul_pow]
    linarith
  have hnonneg1 : 0 ≤ ‖z t‖ := norm_nonneg _
  have hnonneg2 : 0 ≤ Real.exp (M * t) * ‖z 0‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  nlinarith

private lemma inner_radialProj_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : X → X} {C : ℝ} (hC : ∀ x, inner ℝ (f x) x ≤ C * ‖x‖ ^ 2)
    {R : ℝ} (hR : 0 < R) (x : X) :
    inner ℝ (f (radialProj R x)) x ≤ |C| * ‖x‖ ^ 2 := by
  set θ := radialScale R x
  have hθ0 : 0 < θ := radialScale_pos hR x
  have hθ1 : θ ≤ 1 := radialScale_le_one hR x
  have h1 : θ * inner ℝ (f (θ • x)) x = inner ℝ (f (θ • x)) (θ • x) := by
    rw [inner_smul_right]
  have h2 : inner ℝ (f (θ • x)) (θ • x) ≤ C * (θ ^ 2 * ‖x‖ ^ 2) := by
    have := hC (θ • x)
    rwa [norm_smul, Real.norm_of_nonneg hθ0.le, mul_pow] at this
  have hmul : θ * inner ℝ (f (θ • x)) x ≤ θ * (C * θ * ‖x‖ ^ 2) := by
    rw [h1]
    calc inner ℝ (f (θ • x)) (θ • x)
        ≤ C * (θ ^ 2 * ‖x‖ ^ 2) := h2
      _ = θ * (C * θ * ‖x‖ ^ 2) := by ring
  have h3 : inner ℝ (f (θ • x)) x ≤ C * θ * ‖x‖ ^ 2 := le_of_mul_le_mul_left hmul hθ0
  have h4 : C * θ ≤ |C| := by
    calc C * θ ≤ |C| * θ := mul_le_mul_of_nonneg_right (le_abs_self C) hθ0.le
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hθ1 (abs_nonneg C)
      _ = |C| := mul_one _
  exact h3.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖x‖))

private lemma exists_local_solution {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {f : X → X} (hf : ContDiff ℝ 1 f) {C : ℝ}
    (hC : ∀ x, inner ℝ (f x) x ≤ C * ‖x‖ ^ 2) (x₀ : X) {T : ℝ} (hT : 0 ≤ T) :
    ∃ x : ℝ → X, x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (f (x t)) (Icc 0 T) t := by
  let R : ℝ := Real.exp (|C| * T) * ‖x₀‖ + 1
  have hR : 0 < R := by
    have : 0 ≤ Real.exp (|C| * T) * ‖x₀‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    linarith
  obtain ⟨K, hK⟩ := exists_lipschitz_truncated hf hR
  obtain ⟨x, hx0, hx⟩ := exists_ode_of_lipschitz hK hT x₀
  have hnorm : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ Real.exp (|C| * t) * ‖x 0‖ :=
    norm_le_exp_mul_of_inner_deriv_le hT (abs_nonneg C) hx
      (fun t _ => inner_radialProj_le hC hR (x t))
  refine ⟨x, hx0, fun t ht => ?_⟩
  have hxt_le : ‖x t‖ ≤ R := by
    have h1 := hnorm t ht
    rw [hx0] at h1
    have h2 : Real.exp (|C| * t) ≤ Real.exp (|C| * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg C))
    have h3 : Real.exp (|C| * t) * ‖x₀‖ ≤ Real.exp (|C| * T) * ‖x₀‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    linarith
  have hproj : radialProj R (x t) = x t := radialProj_eq_self hxt_le
  simpa only [hproj] using hx t ht

private lemma unique_local_solution {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {f : X → X} (hf : ContDiff ℝ 1 f)
    {T : ℝ} (hT : 0 ≤ T) {x y : ℝ → X}
    (hx0 : x 0 = y 0)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (f (x t)) (Icc 0 T) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, x t = y t := by
  have hx_cont : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have hy_cont : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  let R : ℝ := max Rx Ry
  obtain ⟨K, hK⟩ := exists_lipschitzOn_closedBall hf R
  have hsub_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun τ => x τ - y τ) (f (x t) - f (y t)) (Icc 0 T) t :=
    fun t ht => (hx t ht).sub (hy t ht)
  have hbound : ∀ t ∈ Icc 0 T,
      inner ℝ (f (x t) - f (y t)) (x t - y t) ≤ (K : ℝ) * ‖x t - y t‖ ^ 2 := by
    intro t ht
    have hxm : x t ∈ Metric.closedBall (0 : X) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hRx t ht).trans (le_max_left Rx Ry)
    have hym : y t ∈ Metric.closedBall (0 : X) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hRy t ht).trans (le_max_right Rx Ry)
    have hlip : ‖f (x t) - f (y t)‖ ≤ (K : ℝ) * ‖x t - y t‖ := by
      have hed : edist (f (x t)) (f (y t)) ≤ (K : ℝ≥0) * edist (x t) (y t) := hK hxm hym
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) hed
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← dist_edist, ← dist_edist,
        dist_eq_norm, dist_eq_norm] at h1
      exact h1
    calc inner ℝ (f (x t) - f (y t)) (x t - y t)
        ≤ ‖f (x t) - f (y t)‖ * ‖x t - y t‖ := real_inner_le_norm _ _
      _ ≤ ((K : ℝ) * ‖x t - y t‖) * ‖x t - y t‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ = (K : ℝ) * ‖x t - y t‖ ^ 2 := by ring
  have hnorm := norm_le_exp_mul_of_inner_deriv_le hT K.coe_nonneg hsub_deriv hbound
  intro t ht
  have h0 : ‖x t - y t‖ ≤ 0 := by
    have := hnorm t ht
    simpa [hx0] using this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- A smooth vector field `f` on a space of finite dimension with `⟨f x, x⟩ ≤ C ‖x‖²` has a solution for all times `t ≥ 0`. -/
theorem exists_global_ode {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] {f : X → X} (hf : ContDiff ℝ 1 f) {C : ℝ}
    (hC : ∀ x, inner ℝ (f x) x ≤ C * ‖x‖ ^ 2) (x₀ : X) :
    ∃ x : ℝ → X, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt x (f (x t)) (Ici 0) t := by
  have hex : ∀ n : ℕ, ∃ x : ℝ → X,
      x 0 = x₀ ∧ ∀ t ∈ Icc 0 (n : ℝ), HasDerivWithinAt x (f (x t)) (Icc 0 (n : ℝ)) t :=
    fun n => exists_local_solution hf hC x₀ (Nat.cast_nonneg n)
  choose sol hsol0 hsol_deriv using hex
  have hagree : ∀ {m n : ℕ}, m ≤ n → ∀ t ∈ Icc 0 (m : ℝ), sol m t = sol n t := by
    intro m n hmn
    have hsub : Icc (0 : ℝ) (m : ℝ) ⊆ Icc (0 : ℝ) (n : ℝ) :=
      Icc_subset_Icc_right (Nat.cast_le.mpr hmn)
    exact unique_local_solution hf (Nat.cast_nonneg m) ((hsol0 m).trans (hsol0 n).symm)
      (hsol_deriv m) (fun t ht => (hsol_deriv n t (hsub ht)).mono hsub)
  let x : ℝ → X := fun t => sol (⌈t⌉₊ + 1) t
  refine ⟨x, ?_, ?_⟩
  · exact hsol0 (⌈(0 : ℝ)⌉₊ + 1)
  · intro t ht
    let n : ℕ := ⌈t⌉₊ + 1
    have htn : t < (n : ℝ) := by
      have hceil : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
      have : (n : ℝ) = (⌈t⌉₊ : ℝ) + 1 := by simp [n]
      linarith
    have hx_eq : ∀ τ ∈ Icc 0 (n : ℝ), x τ = sol n τ := by
      intro τ hτ
      change sol (⌈τ⌉₊ + 1) τ = sol n τ
      have hτm : τ ≤ ((⌈τ⌉₊ + 1 : ℕ) : ℝ) := by
        have hceil : τ ≤ (⌈τ⌉₊ : ℝ) := Nat.le_ceil τ
        push_cast
        linarith
      rcases le_total (⌈τ⌉₊ + 1) n with hle | hle
      · exact hagree hle τ ⟨hτ.1, hτm⟩
      · exact (hagree hle τ hτ).symm
    have hmem : Icc 0 (n : ℝ) ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Iio (n : ℝ), isOpen_Iio, htn, fun τ hτ => ⟨hτ.2, le_of_lt hτ.1⟩⟩
    have heq : x =ᶠ[𝓝[Ici 0] t] sol n := Filter.eventually_of_mem hmem hx_eq
    have hxt : x t = sol n t := hx_eq t ⟨ht, htn.le⟩
    rw [hxt]
    exact ((hsol_deriv n t ⟨ht, htn.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq heq hxt

end ShearStability.Existence
