-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.PipeMode
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# The mode of the pipe that depends on the radius only

Its equations are solved by hand: the radial component is `c / r`, the axial one `c log r`, the angular one
`c (r - 1 / r)`. Only `0` has a finite Dirichlet integral over the disc.
-/

@[expose] public section

namespace ShearStability.Pipe

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Real ComplexConjugate

/-! ## The lemma of du Bois-Reymond on `(0, 1)` -/

/-- A smooth function that vanishes outside a compact interval inside `(0, 1)`. -/
structure IsBump (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  support : ∃ y₁ y₂, 0 < y₁ ∧ y₂ < 1 ∧ ∀ y, y ∉ Icc y₁ y₂ → χ y = 0

theorem exists_Icc_of_isCompact {K : Set ℝ} (hK : IsCompact K) (h : K ⊆ Ioo 0 1) :
    ∃ y₁ y₂, 0 < y₁ ∧ y₂ < 1 ∧ K ⊆ Icc y₁ y₂ := by
  rcases K.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by simp [h0]⟩
  · obtain ⟨y₁, h1, h2⟩ := hK.exists_isLeast h0
    obtain ⟨y₂, h3, h4⟩ := hK.exists_isGreatest h0
    exact ⟨y₁, y₂, (h h1).1, (h h3).2, fun y hy => ⟨h2 hy, h4 hy⟩⟩

theorem integrable_bump_smul {H : ℝ → ℂ} (hH : ∀ y, 0 < y → IntegrableOn H (Ioo y 1)) {χ : ℝ → ℝ}
    (hc : Continuous χ) (hs : ∃ y₁ y₂, 0 < y₁ ∧ y₂ < 1 ∧ ∀ y, y ∉ Icc y₁ y₂ → χ y = 0) :
    Integrable fun y => χ y • H y := by
  obtain ⟨y₁, y₂, h1, h2, h3⟩ := hs
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc y₁ y₂))
  have hH' : Integrable ((Ioo (y₁ / 2) 1).indicator H) :=
    (integrable_indicator_iff measurableSet_Ioo).2 (hH _ (by positivity))
  have h4 : Integrable fun y => χ y • (Ioo (y₁ / 2) 1).indicator H y := by
    refine hH'.bdd_smul (max C 0) hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ Icc y₁ y₂
    · exact (hC y hy).trans (le_max_left _ _)
    · rw [h3 y hy, norm_zero]; exact le_max_right _ _
  refine h4.congr (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Icc y₁ y₂
  · simp only
    rw [indicator_of_mem]
    exact ⟨by linarith [hy.1], hy.2.trans_lt h2⟩
  · simp [h3 y hy]

theorem integral_eq_intervalIntegral {F : ℝ → ℂ} (hs : ∃ y₁ y₂, 0 < y₁ ∧ y₂ < 1 ∧ ∀ y, y ∉ Icc y₁ y₂ → F y = 0) :
    ∫ y, F y = ∫ y in (0 : ℝ)..1, F y := by
  obtain ⟨y₁, y₂, h1, h2, h3⟩ := hs
  refine (intervalIntegral.integral_eq_integral_of_support_subset fun y hy => ?_).symm
  by_contra hn
  exact hy (h3 y fun hm => hn ⟨h1.trans_le hm.1, hm.2.trans h2.le⟩)

theorem exists_const_of_integral_deriv {H : ℝ → ℂ} (hH : ∀ y, 0 < y → IntegrableOn H (Ioo y 1))
    (h : ∀ χ, IsBump χ → ∫ y in (0 : ℝ)..1, ((deriv χ y : ℝ) : ℂ) * H y = 0) : ∃ c : ℂ, ∀ᵐ r ∂radial, H r = c := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  set χ₀ : ℝ → ℝ := b.normed volume with hχ₀
  have s₀ : ∀ y, y ∉ Icc (1 / 4 : ℝ) (3 / 4) → χ₀ y = 0 := by
    intro y hy
    have : y ∉ Function.support χ₀ := by
      rw [hχ₀, b.support_normed_eq, Real.ball_eq_Ioo]
      intro hm
      have h1 : (1 / 2 : ℝ) - 1 / 4 < y := hm.1
      have h2 : y < 1 / 2 + 1 / 4 := hm.2
      exact hy ⟨by linarith, by linarith⟩
    simpa using this
  have c₀ : ContDiff ℝ ∞ χ₀ := b.contDiff_normed
  have i₀ : ∫ y, χ₀ y = 1 := b.integral_normed
  have b₀ : ∃ y₁ y₂, 0 < y₁ ∧ y₂ < 1 ∧ ∀ y, y ∉ Icc y₁ y₂ → χ₀ y = 0 := ⟨1 / 4, 3 / 4, by norm_num, by norm_num, s₀⟩
  set c : ℂ := ∫ y, χ₀ y • H y with hc
  refine ⟨c, ?_⟩
  rw [ae_radial_iff, ae_restrict_iff' measurableSet_Ioo]
  have hloc : LocallyIntegrableOn (fun y => H y - c) (Ioo 0 1) := by
    intro x hx
    refine ⟨Ioo (x / 2) 1, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith [hx.1]) hx.2), ?_⟩
    exact (hH _ (by linarith [hx.1])).sub (integrableOn_const (by simp))
  have key := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ψ hψ hcomp hsub => ?_
  · filter_upwards [key] with y hy hm
    exact sub_eq_zero.1 (hy hm)
  obtain ⟨y₁, y₂, h1, h2, h3⟩ := exists_Icc_of_isCompact hcomp hsub
  have sψ : ∀ y, y ∉ Icc y₁ y₂ → ψ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun hm => hy (h3 hm)
  set I := ∫ y, ψ y with hI
  set η : ℝ → ℝ := fun y => ψ y - I * χ₀ y with hη
  have cη : ContDiff ℝ ∞ η := hψ.sub (contDiff_const.mul c₀)
  have iψ : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hcomp
  have iχ : Integrable χ₀ := b.integrable_normed
  have hηI : ∫ y, η y = 0 := by
    rw [hη, integral_sub iψ (iχ.const_mul _), integral_const_mul, i₀, mul_one, sub_self]
  set z₁ := min y₁ (1 / 4) with hz₁
  set z₂ := max y₂ (3 / 4) with hz₂
  have z1 : 0 < z₁ := lt_min h1 (by norm_num)
  have z2 : z₂ < 1 := max_lt h2 (by norm_num)
  have sη : ∀ y, y ∉ Icc z₁ z₂ → η y = 0 := by
    intro y hy
    have a1 : y ∉ Icc y₁ y₂ := fun hm => hy ⟨(min_le_left _ _).trans hm.1, hm.2.trans (le_max_left _ _)⟩
    have a2 : y ∉ Icc (1 / 4 : ℝ) (3 / 4) := fun hm =>
      hy ⟨(min_le_right _ _).trans hm.1, hm.2.trans (le_max_right _ _)⟩
    simp [hη, sψ y a1, s₀ y a2]
  set χ : ℝ → ℝ := fun r => ∫ y in (0 : ℝ)..r, η y with hχ
  have dχ : ∀ r, HasDerivAt χ (η r) r := fun r => cη.continuous.integral_hasStrictDerivAt 0 r |>.hasDerivAt
  have dχ' : deriv χ = η := funext fun r => (dχ r).deriv
  have bχ : IsBump χ := by
    refine ⟨contDiff_infty_iff_deriv.2 ⟨fun r => (dχ r).differentiableAt, by rw [dχ']; exact cη⟩, z₁, z₂, z1, z2, ?_⟩
    intro r hr
    by_cases hr1 : r < z₁
    · have : ∀ y ∈ uIcc 0 r, η y = 0 := fun y hy => sη y fun hm => by
        have : y ≤ max 0 r := hy.2
        rcases le_max_iff.1 this with h | h <;> linarith [hm.1]
      simp only [hχ]
      rw [intervalIntegral.integral_congr this]
      simp
    · have hr2 : z₂ < r := by
        by_contra hn
        exact hr ⟨not_lt.1 hr1, not_lt.1 hn⟩
      simp only [hχ]
      rw [intervalIntegral.integral_eq_integral_of_support_subset, hηI]
      intro y hy
      by_contra hn
      exact hy (sη y fun hm => hn ⟨z1.trans_le hm.1, hm.2.trans hr2.le⟩)
  have h5 := h χ bχ
  rw [dχ', ← integral_eq_intervalIntegral (F := fun y => (η y : ℂ) * H y)
    ⟨z₁, z₂, z1, z2, fun y hy => by simp [sη y hy]⟩] at h5
  have j1 := integrable_bump_smul hH hψ.continuous ⟨y₁, y₂, h1, h2, sψ⟩
  have j2 := integrable_bump_smul hH c₀.continuous b₀
  have h6 : ∫ y, (η y : ℂ) * H y = (∫ y, ψ y • H y) - I * c := by
    rw [hc, ← integral_const_mul, ← integral_sub j1 (j2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hη, Complex.real_smul]
    push_cast
    ring
  have h7 : ∫ y, ψ y • (H y - c) = (∫ y, ψ y • H y) - I * c := by
    simp only [smul_sub]
    rw [integral_sub j1 (iψ.smul_const c), integral_smul_const, Complex.real_smul]
  rw [h7, ← h6, h5]

/-- Integration by parts against a smooth function with compact support in `(0, 1)`. -/
theorem integral_deriv_bump {Φ Φ' : ℝ → ℂ} (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' r) r)
    (hc : ContinuousOn Φ' (Ioo 0 1)) {χ : ℝ → ℝ} (hχ : IsBump χ) :
    ∫ r in (0 : ℝ)..1, (Φ' r * χ r + Φ r * ((deriv χ r : ℝ) : ℂ)) = 0 := by
  obtain ⟨y₁, y₂, h1, h2, h3⟩ := hχ.support
  set z₁ := min y₁ (1 / 2) / 2 with hz₁
  set z₂ := (max y₂ (1 / 2) + 1) / 2 with hz₂
  have a1 : 0 < min y₁ (1 / 2) := lt_min h1 (by norm_num)
  have a2 : max y₂ (1 / 2) < 1 := max_lt h2 (by norm_num)
  have a3 : min y₁ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have a4 : 1 / 2 ≤ max y₂ (1 / 2) := le_max_right _ _
  have a5 : min y₁ (1 / 2) ≤ y₁ := min_le_left _ _
  have a6 : y₂ ≤ max y₂ (1 / 2) := le_max_left _ _
  have hle : z₁ ≤ z₂ := by linarith
  have hsub : Icc z₁ z₂ ⊆ Ioo 0 1 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hz : ∀ y, y ∉ Icc y₁ y₂ → Φ' y * χ y + Φ y * ((deriv χ y : ℝ) : ℂ) = 0 := by
    intro y hy
    have h4 : χ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with t ht
      exact h3 t ht
    rw [h3 y hy, h4.deriv_eq]
    simp
  have hs : Function.support (fun r => Φ' r * χ r + Φ r * ((deriv χ r : ℝ) : ℂ)) ⊆ Ioc z₁ z₂ := by
    intro y hy
    by_contra hn
    exact hy (hz y fun hm => hn ⟨by linarith [hm.1], by linarith [hm.2]⟩)
  rw [← integral_eq_intervalIntegral ⟨y₁, y₂, h1, h2, hz⟩, ← intervalIntegral.integral_eq_integral_of_support_subset hs]
  have hdχ : ∀ r, HasDerivAt (fun r => (χ r : ℂ)) ((deriv χ r : ℝ) : ℂ) r := fun r =>
    ((hχ.smooth.differentiable (by simp)).differentiableAt.hasDerivAt).ofReal_comp
  have hcχ : Continuous fun r => ((deriv χ r : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hχ.smooth.continuous_deriv (by simp))
  have hcχ0 : Continuous fun r => (χ r : ℂ) := Complex.continuous_ofReal.comp hχ.smooth.continuous
  have hcΦ : ContinuousOn Φ (Icc z₁ z₂) := fun r hr => (hd r (hsub hr)).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => Φ r * χ r)]
  · rw [h3 z₁ fun hm => by linarith [hm.1], h3 z₂ fun hm => by linarith [hm.2]]
    simp
  · intro r hr
    rw [uIcc_of_le hle] at hr
    exact (hd r (hsub hr)).fun_mul (hdχ r)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    exact ((hc.mono hsub).mul hcχ0.continuousOn).add (hcΦ.mul hcχ.continuousOn)

/-! ## Primitives and constants -/

theorem hasDerivAt_primitive {f g G : ℝ → ℂ} (hg : Integrable g radial) (hG : ContinuousOn G (Ioo 0 1))
    (h : ∀ᵐ r ∂radial, g r = G r) (hf : ∀ r, f r = -∫ s in r..1, g s) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt f (G r) r := by
  have h1 : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ᵐ s ∂volume.restrict (Ioc y 1), g s = G s := by
    intro y hy
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hy.1.le) le_rfl) (ae_radial_iff.1 h)
  have h2 : IntervalIntegrable G volume r 1 := by
    refine (intervalIntegrable_of_radial hg hr.1 hr.2.le).congr_ae ?_
    rw [uIoc_of_le hr.2.le]
    exact h1 r hr
  have h3 := intervalIntegral.integral_hasDerivAt_left h2
    (hG.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hG.continuousAt (isOpen_Ioo.mem_nhds hr))
  have h4 : f =ᶠ[𝓝 r] fun x => -∫ s in x..1, G s := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    rw [hf x, intervalIntegral.integral_congr_ae_restrict]
    rw [uIoc_of_le hx.2.le]
    exact h1 x hx
  refine (h3.fun_neg.congr_of_eventuallyEq h4).congr_deriv ?_
  ring

theorem continuousOn_primitive {f g : ℝ → ℂ} (hg : Integrable g radial) (hf : ∀ r, f r = -∫ s in r..1, g s) :
    ContinuousOn f (Ioc 0 1) := by
  intro r hr
  have h1 : IntegrableOn g (uIcc (r / 2) 1) := by
    rw [uIcc_of_le (by linarith [hr.2, hr.1]), integrableOn_Icc_iff_integrableOn_Ioo]
    exact integrableOn_of_radial hg (by linarith [hr.1])
  have h2 := (intervalIntegral.continuousOn_primitive_interval_left h1).neg
  rw [uIcc_of_le (by linarith [hr.2, hr.1])] at h2
  have h3 : ContinuousWithinAt f (Icc (r / 2) 1) r := by
    refine (h2 r ⟨by linarith [hr.1], hr.2⟩).congr (fun x _ => hf x) (hf r)
  refine h3.mono_of_mem_nhdsWithin ?_
  have : Ioc 0 1 ∩ Ioi (r / 2) ⊆ Icc (r / 2) 1 := fun x hx => ⟨le_of_lt hx.2, hx.1.2⟩
  exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by linarith [hr.1])))) this

theorem const_to_wall {K : ℝ → ℂ} (hc : ContinuousOn K (Ioc 0 1)) (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt K 0 r) :
    ∀ r ∈ Ioc (0 : ℝ) 1, K r = K 1 := by
  intro r hr
  exact (constant_of_has_deriv_right_zero (hc.mono fun x hx => ⟨hr.1.trans_le hx.1, hx.2⟩)
    (fun x hx => (hd x ⟨hr.1.trans_le hx.1, hx.2⟩).hasDerivWithinAt) 1 ⟨hr.2, le_rfl⟩).symm

theorem const_inside {K : ℝ → ℂ} (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt K 0 r) :
    ∀ r ∈ Ioo (0 : ℝ) 1, K r = K (1 / 2) := by
  intro r hr
  have hsub : Icc (min r (1 / 2)) (max r (1 / 2)) ⊆ Ioo 0 1 := fun x hx =>
    ⟨(lt_min hr.1 (by norm_num)).trans_le hx.1, hx.2.trans_lt (max_lt hr.2 (by norm_num))⟩
  have h1 := constant_of_has_deriv_right_zero (f := K) (a := min r (1 / 2)) (b := max r (1 / 2))
    (fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (hsub (Ico_subset_Icc_self hx))).hasDerivWithinAt)
  rw [h1 r ⟨min_le_left _ _, le_max_left _ _⟩, h1 (1 / 2) ⟨min_le_right _ _, le_max_right _ _⟩]

/-- A square integrable function on the disc has no pole of first order at the axis. -/
theorem eq_zero_of_pole {k : ℝ → ℂ} (hk : MemLp k 2 radial) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ r ∂radial, r < 1 / 2 → C / r ≤ ‖k r‖) : C = 0 := by
  by_contra hne
  have hC' : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
  have h1 : Integrable (fun r => ‖k r‖ ^ 2) radial := hk.integrable_norm_pow two_ne_zero
  have h2 : IntegrableOn (fun r => r * ‖k r‖ ^ 2) (Ioo 0 1) := by
    unfold radial at h1
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [ENNReal.toReal_ofReal hr.1.le, smul_eq_mul]
  have h3 : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo 0 (1 / 2)) := by
    have h4 : IntegrableOn (fun r => (C ^ 2)⁻¹ * (r * ‖k r‖ ^ 2)) (Ioo 0 (1 / 2)) :=
      (h2.mono_set (Ioo_subset_Ioo_right (by norm_num))).const_mul _
    refine h4.mono' measurable_inv.aestronglyMeasurable ?_
    have h5 := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1)) le_rfl)
      (ae_radial_iff.1 h)
    filter_upwards [h5, ae_restrict_mem measurableSet_Ioo] with r hr hr0
    have h6 := hr hr0.2
    have hr1 := hr0.1
    rw [Real.norm_of_nonneg (by positivity)]
    have h7 : (C / r) ^ 2 ≤ ‖k r‖ ^ 2 := by gcongr
    calc r⁻¹ = (C ^ 2)⁻¹ * (r * (C / r) ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  have h8 : IntervalIntegrable (fun r : ℝ => r⁻¹) volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 h3
  rw [intervalIntegrable_inv_iff] at h8
  rcases h8 with h8 | h8
  · norm_num at h8
  · exact h8 (by simp)

/-! ## The mode -/

/-- The test mode with one component. -/
noncomputable def bumpMode (k : Fin 3) (χ : ℝ → ℝ) (r : ℝ) (i : Fin 3) : ℂ := if i = k then (χ r : ℂ) else 0

theorem isTest_bumpMode {k : Fin 3} (hk : k ≠ 1) {χ : ℝ → ℝ} (hχ : IsBump χ) {a : ℝ} (ha : a = 0) :
    (pipeCoeff a 0).IsTest (bumpMode k χ) where
  smooth := by
    refine contDiff_pi.2 fun i => ?_
    by_cases hi : i = k
    · simp only [bumpMode, hi, if_true]
      exact Complex.ofRealCLM.contDiff.comp hχ.smooth
    · simp only [bumpMode, hi, if_false]
      exact contDiff_const
  support := by
    obtain ⟨y₁, y₂, h1, h2, h3⟩ := hχ.support
    refine ⟨y₁, y₂, h1, h2, fun y hy => funext fun i => ?_⟩
    simp [bumpMode, h3 y hy]
  divergence_eq_zero y _ _ := by
    have h1 : ∀ t, bumpMode k χ t 1 = 0 := fun t => by simp [bumpMode, Ne.symm hk]
    simp [h1, pipeCoeff, ha]

section ZeroMode

variable {Lx : ℝ} {P : ℝ → ℝ} (hF : ShearFlow.Admissible ⟨.pipe Lx, P, 0⟩) {ν θ : ℝ} {w₁ w₂ : Pair (.pipe Lx)}
  (h : ShearFlow.IsNeutral ⟨.pipe Lx, P, 0⟩ ν θ w₁ w₂)

include hF h

/-- The radial component vanishes, because of the divergence condition. -/
theorem modeF_radial : ∀ y ∈ Ioc (0 : ℝ) 1, modeF w₁ w₂ 0 0 y 1 = 0 := by
  have hc := continuousOn_primitive (integrable_modeG w₁ w₂ 0 0 1) (f := fun r => modeF w₁ w₂ 0 0 r 1) fun r => rfl
  have hofR : ContinuousOn (fun r : ℝ => (r : ℂ)) (Ioo 0 1) := Complex.continuous_ofReal.continuousOn
  have hG : ContinuousOn (fun r : ℝ => -modeF w₁ w₂ 0 0 r 1 / r) (Ioo 0 1) :=
    (hc.mono Ioo_subset_Ioc_self).neg.div hofR fun r hr => by exact_mod_cast hr.1.ne'
  have hae : ∀ᵐ r ∂radial, modeG w₁ w₂ 0 0 r 1 = -modeF w₁ w₂ 0 0 r 1 / r := by
    filter_upwards [modeRel_modeF hF h 0 0, ae_radial_mem] with r hr hr0
    have hr1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.1.ne'
    have h4 := hr.2.2.2
    rw [eq_div_iff hr1]
    simp only [Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul, add_zero] at h4
    linear_combination h4
  have hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r : ℝ => (r : ℂ) * modeF w₁ w₂ 0 0 r 1) 0 r := by
    intro r hr
    have hr1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    have h1 := hasDerivAt_primitive (f := fun r => modeF w₁ w₂ 0 0 r 1) (integrable_modeG w₁ w₂ 0 0 1) hG hae
      (fun r => rfl) hr
    refine ((hasDerivAt_id r).ofReal_comp.fun_mul h1).congr_deriv ?_
    field_simp
    simp
  intro y hy
  have h2 := const_to_wall (K := fun r : ℝ => (r : ℂ) * modeF w₁ w₂ 0 0 r 1)
    ((Complex.continuous_ofReal.continuousOn).mul hc) hd y hy
  have hy1 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.1.ne'
  have h3 : modeF w₁ w₂ 0 0 1 1 = 0 := by simp [modeF]
  simp only [h3, mul_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_left hy1

/-- The axial component vanishes. -/
theorem modeF_axial (hν : 0 < ν) : ∀ y ∈ Ioo (0 : ℝ) 1, modeF w₁ w₂ 0 0 y 0 = 0 := by
  have h1 := modeF_radial hF h
  have hint : ∀ y, 0 < y → IntegrableOn (fun r : ℝ => (r : ℂ) * modeG w₁ w₂ 0 0 r 0) (Ioo y 1) := fun y hy =>
    (integrableOn_of_radial (integrable_modeG w₁ w₂ 0 0 0) hy).bdd_mul (c := 1)
      Complex.continuous_ofReal.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [Complex.norm_real, Real.norm_of_nonneg (hy.trans hr.1).le]
        exact hr.2.le)
  obtain ⟨c, hc⟩ := exists_const_of_integral_deriv hint fun χ hχ => by
    have h2 := modeF_critical hF h 0 0 hν (bumpMode 0 χ) (isTest_bumpMode (by decide) hχ (by simp))
    rw [← h2]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le zero_le_one] at hy
    rcases hy.1.eq_or_lt with h0 | h0
    · simp [← h0]
    · have h3 : deriv (fun t => bumpMode 0 χ t 0) y = ((deriv χ y : ℝ) : ℂ) := by
        simp only [bumpMode, if_true]
        exact ((hχ.smooth.differentiable (by simp)).differentiableAt.hasDerivAt).ofReal_comp.deriv
      simp only [Fin.sum_univ_three, h3, Complex.conj_ofReal, h1 y ⟨h0, hy.2⟩]
      simp only [bumpMode, critMatrix]
      simp
      ring
  have hk : MemLp (fun r => modeG w₁ w₂ 0 0 r 0) 2 radial := memLp_hat (memLp_cylR w₁ w₂ 0)
  have hc0 : ‖c‖ = 0 := eq_zero_of_pole hk (norm_nonneg c) (by
    filter_upwards [hc, ae_radial_mem] with r hr hr0 _
    rw [← hr, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.1.le, mul_div_cancel_left₀ _ hr0.1.ne'])
  have hg : ∀ᵐ r ∂radial, modeG w₁ w₂ 0 0 r 0 = 0 := by
    filter_upwards [hc, ae_radial_mem] with r hr hr0
    rw [norm_eq_zero.1 hc0] at hr
    exact (mul_eq_zero.1 hr).resolve_left (by exact_mod_cast hr0.1.ne')
  intro y hy
  have h5 : ∫ s in y..1, modeG w₁ w₂ 0 0 s 0 = ∫ s in y..1, (0 : ℂ) := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le hy.2.le, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hy.1.le) le_rfl) (ae_radial_iff.1 hg)
  simp only [modeF, h5]
  simp

/-- The angular component vanishes. -/
theorem modeF_angular (hν : 0 < ν) : ∀ y ∈ Ioo (0 : ℝ) 1, modeF w₁ w₂ 0 0 y 2 = 0 := by
  have h1 := modeF_radial hF h
  set f : ℝ → ℂ := fun r => modeF w₁ w₂ 0 0 r 2 with hfdef
  set g : ℝ → ℂ := fun r => modeG w₁ w₂ 0 0 r 2 with hgdef
  have hgi : Integrable g radial := integrable_modeG w₁ w₂ 0 0 2
  have hc : ContinuousOn f (Ioc 0 1) := continuousOn_primitive hgi fun r => rfl
  have hofR : ∀ s : Set ℝ, ContinuousOn (fun r : ℝ => (r : ℂ)) s := fun s => Complex.continuous_ofReal.continuousOn
  have hne : ∀ r ∈ Ioo (0 : ℝ) 1, (r : ℂ) ≠ 0 := fun r hr => by exact_mod_cast hr.1.ne'
  have hq : ContinuousOn (fun r : ℝ => f r / r) (Ioo 0 1) := (hc.mono Ioo_subset_Ioc_self).div (hofR _) hne
  set Φ : ℝ → ℂ := fun r => ∫ s in (1 / 2 : ℝ)..r, f s / s with hΦ
  have hsub : ∀ r ∈ Ioo (0 : ℝ) 1, uIcc (1 / 2) r ⊆ Ioo 0 1 := fun r hr =>
    (convex_Ioo (0 : ℝ) 1).ordConnected.uIcc_subset (by norm_num) hr
  have dΦ : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (f r / r) r := fun r hr =>
    intervalIntegral.integral_hasDerivAt_right ((hq.mono (hsub r hr)).intervalIntegrable)
      (hq.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hq.continuousAt (isOpen_Ioo.mem_nhds hr))
  have cΦ : ContinuousOn Φ (Ioo 0 1) := fun r hr => (dΦ r hr).continuousAt.continuousWithinAt
  have hq1 : ContinuousOn (fun r : ℝ => f r / r) (Ioc 0 1) :=
    hc.div (hofR _) fun r hr => by exact_mod_cast hr.1.ne'
  have iq : ∀ y, 0 < y → IntegrableOn (fun r : ℝ => f r / r) (Ioo y 1) := fun y hy =>
    ((hq1.mono fun r hr => ⟨hy.trans_le hr.1, hr.2⟩).integrableOn_Icc (a := y) (b := 1)).mono_set Ioo_subset_Icc_self
  have iΦ : ∀ y, 0 < y → IntegrableOn Φ (Ioo y 1) := by
    intro y hy
    have hm : 0 < min y (1 / 2) := lt_min hy (by norm_num)
    have hm1 : min y (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have i1 : IntervalIntegrable (fun r : ℝ => f r / r) volume (min y (1 / 2)) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hm1]
      exact hq1.mono fun r hr => ⟨hm.trans_le hr.1, hr.2⟩
    have i2 := intervalIntegral.continuousOn_primitive_interval' i1 (a := 1 / 2)
      (by rw [uIcc_of_le hm1]; exact ⟨min_le_right _ _, by norm_num⟩)
    rw [uIcc_of_le hm1] at i2
    exact i2.integrableOn_Icc.mono_set fun r hr => ⟨(min_le_left _ _).trans hr.1.le, hr.2.le⟩
  have ig : ∀ y, 0 < y → IntegrableOn (fun r : ℝ => (r : ℂ) * g r) (Ioo y 1) := fun y hy =>
    (integrableOn_of_radial hgi hy).bdd_mul (c := 1)
      Complex.continuous_ofReal.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [Complex.norm_real, Real.norm_of_nonneg (hy.trans hr.1).le]
        exact hr.2.le)
  obtain ⟨c, hcst⟩ := exists_const_of_integral_deriv (H := fun r => (r : ℂ) * g r - Φ r)
      (fun y hy => (ig y hy).sub (iΦ y hy)) fun χ hχ => by
    have e1 := modeF_critical hF h 0 0 hν (bumpMode 2 χ) (isTest_bumpMode (by decide) hχ (by simp))
    have e2 := integral_deriv_bump dΦ hq hχ
    have bχ' : ∃ y₁ y₂, 0 < y₁ ∧ y₂ < 1 ∧ ∀ y, y ∉ Icc y₁ y₂ → deriv χ y = 0 := by
      obtain ⟨y₁, y₂, k1, k2, k3⟩ := hχ.support
      refine ⟨y₁, y₂, k1, k2, fun y hy => ?_⟩
      have h4 : χ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with t ht
        exact k3 t ht
      rw [h4.deriv_eq]; simp
    have cχ' : Continuous (deriv χ) := hχ.smooth.continuous_deriv (by simp)
    have iA := (integrable_bump_smul ig cχ' bχ').intervalIntegrable (a := 0) (b := 1)
    have iB := (integrable_bump_smul iq hχ.smooth.continuous hχ.support).intervalIntegrable (a := 0) (b := 1)
    have iC := (integrable_bump_smul iΦ cχ' bχ').intervalIntegrable (a := 0) (b := 1)
    have e1' : ∫ y in (0 : ℝ)..1, (deriv χ y • ((y : ℂ) * g y) + χ y • (f y / y)) = 0 := by
      rw [← e1]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le zero_le_one] at hy
      rcases hy.1.eq_or_lt with h0 | h0
      · simp [← h0]
      · have hy1 : (y : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
        have h3 : deriv (fun t => bumpMode 2 χ t 2) y = ((deriv χ y : ℝ) : ℂ) := by
          simp only [bumpMode, if_true]
          exact ((hχ.smooth.differentiable (by simp)).differentiableAt.hasDerivAt).ofReal_comp.deriv
        simp only [Fin.sum_univ_three, h3, Complex.conj_ofReal, h1 y ⟨h0, hy.2⟩]
        simp only [bumpMode, critMatrix]
        simp
        field_simp
        ring
    have e2' : ∫ y in (0 : ℝ)..1, (χ y • (f y / y) + deriv χ y • Φ y) = 0 := by
      rw [← e2]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [Complex.real_smul]
      ring
    rw [intervalIntegral.integral_add iA iB] at e1'
    rw [intervalIntegral.integral_add iB iC] at e2'
    have e3 : ∫ y in (0 : ℝ)..1, ((deriv χ y : ℝ) : ℂ) * ((y : ℂ) * g y - Φ y) =
        ∫ y in (0 : ℝ)..1, (deriv χ y • ((y : ℂ) * g y) - deriv χ y • Φ y) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [Complex.real_smul]
      ring
    rw [e3, intervalIntegral.integral_sub iA iC]
    linear_combination e1' - e2'
  set G : ℝ → ℂ := fun r => (Φ r + c) / r with hGdef
  have cG : ContinuousOn G (Ioo 0 1) := (cΦ.add continuousOn_const).div (hofR _) hne
  have hgG : ∀ᵐ r ∂radial, g r = G r := by
    filter_upwards [hcst, ae_radial_mem] with r hr hr0
    rw [hGdef, eq_div_iff (hne r hr0)]
    linear_combination hr
  have df : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f (G r) r := fun r hr =>
    hasDerivAt_primitive hgi cG hgG (fun r => rfl) hr
  have dK : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r : ℝ => G r + f r / r) 0 r := by
    intro r hr
    have hr1 := hne r hr
    have hid := (hasDerivAt_id r).ofReal_comp
    refine ((((dΦ r hr).add_const c).fun_div hid hr1).fun_add ((df r hr).fun_div hid hr1)).congr_deriv ?_
    simp only [hGdef, id, Complex.ofReal_one]
    field_simp
    ring
  set κ : ℂ := G (1 / 2) + f (1 / 2) / ((1 / 2 : ℝ) : ℂ) with hκ
  have hK : ∀ r ∈ Ioo (0 : ℝ) 1, G r + f r / r = κ := const_inside dK
  have dL : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r : ℝ => (r : ℂ) * f r - κ / 2 * ((r : ℂ) * r)) 0 r := by
    intro r hr
    have hr1 := hne r hr
    have hid := (hasDerivAt_id r).ofReal_comp
    refine ((hid.fun_mul (df r hr)).fun_sub ((hid.fun_mul hid).const_mul (κ / 2))).congr_deriv ?_
    rw [← hK r hr]
    simp only [id, Complex.ofReal_one]
    field_simp
    ring
  have cL : ContinuousOn (fun r : ℝ => (r : ℂ) * f r - κ / 2 * ((r : ℂ) * r)) (Ioc 0 1) :=
    ((hofR _).mul hc).sub (continuousOn_const.mul ((hofR _).mul (hofR _)))
  have hL : ∀ r ∈ Ioo (0 : ℝ) 1, (r : ℂ) * f r = κ / 2 * ((r : ℂ) * r - 1) := by
    intro r hr
    have h2 := const_to_wall cL dL r ⟨hr.1, hr.2.le⟩
    have h3 : f 1 = 0 := by simp [hfdef, modeF]
    simp only [h3, Complex.ofReal_one] at h2
    linear_combination h2
  have hk : MemLp (fun r => hat Lx (2 * π * (0 : ℤ) / Lx) 0 (cylT (cplxG w₁.snd w₂.snd) 1) r) 2 radial :=
    memLp_hat (memLp_cylT w₁ w₂ 1)
  have hκ0 : ‖κ‖ / 2 = 0 := eq_zero_of_pole hk (by positivity) (by
    filter_upwards [modeRel_modeF hF h 0 0, ae_radial_mem] with r hr hr0 hr2
    have hr1 := hne r hr0
    have e1 : hat Lx (2 * π * (0 : ℤ) / Lx) 0 (cylT (cplxG w₁.snd w₂.snd) 1) r =
        κ * ((((1 - r * r) / (2 * r * r) : ℝ)) : ℂ) := by
      have e2 : f r = κ / 2 * ((r : ℂ) * r - 1) / r := by
        rw [eq_div_iff hr1]
        linear_combination hL r hr0
      rw [hr.2.2.1 1]
      have e3 : angularMode 0 (modeF w₁ w₂ 0 0 r) 1 = -f r := by simp [angularMode, hfdef]
      rw [e3, e2]
      push_cast
      field_simp
      ring
    rw [e1, norm_mul, Complex.norm_real]
    have hr3 := hr0.1
    have e4 : 0 ≤ (1 - r * r) / (2 * r * r) := by
      have : r * r ≤ 1 := by nlinarith [hr0.2]
      exact div_nonneg (by linarith) (by positivity)
    rw [Real.norm_of_nonneg e4, div_div, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hr3 hr3, mul_pos (mul_pos hr3 hr3) hr3])
  have hκz : κ = 0 := norm_eq_zero.1 (by linarith)
  intro y hy
  have h2 := hL y hy
  rw [hκz, zero_div, zero_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left (hne y hy)

/-- The mode that depends on the radius only vanishes. -/
theorem modeF_zero (hν : 0 < ν) : ∀ y ∈ Ioo (0 : ℝ) 1, modeF w₁ w₂ 0 0 y = 0 := by
  intro y hy
  funext i
  fin_cases i
  · exact modeF_axial hF h hν y hy
  · exact modeF_radial hF h y ⟨hy.1, hy.2.le⟩
  · exact modeF_angular hF h hν y hy

end ZeroMode

end ShearStability.Pipe
