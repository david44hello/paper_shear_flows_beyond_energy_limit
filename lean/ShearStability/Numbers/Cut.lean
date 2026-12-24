-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Transfer
public import ShearStability.Numbers.WallCut
public import ShearStability.Concrete.WallLayer

/-!
# The profiles with a cut-off near the walls

The exact profiles of the shift and of the roll vanish at the walls, but not near them. A cut-off in a layer of width `η` changes the projections and the gradient terms by small
multiples of the norms, and the quadratic terms by `O(η²)` times the dissipation.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval ContDiff ENNReal

namespace ShearStability.Cert

variable {P₁ P₂ : ℝ} {u : Point → Vec}

/-! ## Estimates for mean values -/

private theorem integrableOn_cell {f : Point → ℝ} (hf : Continuous f) : IntegrableOn f (Domain.channel P₁ P₂).cell := by
  obtain ⟨K, hK, hsub⟩ := (Domain.channel P₁ P₂).exists_isCompact_cell_subset trivial
  exact (hf.continuousOn.integrableOn_compact hK).mono_set hsub

theorem meanBox_mono (h₁ : 0 < P₁) (h₂ : 0 < P₂) {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ p ∈ (Domain.channel P₁ P₂).cell, f p ≤ g p) :
    meanBox P₁ P₂ f ≤ meanBox P₁ P₂ g := by
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (integrableOn_cell hf) (integrableOn_cell hg) ?_) (by positivity)
  filter_upwards [ae_restrict_mem (Domain.channel P₁ P₂).measurableSet_cell] with p hp using h p hp

theorem abs_meanBox_le (h₁ : 0 < P₁) (h₂ : 0 < P₂) {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ p ∈ (Domain.channel P₁ P₂).cell, |f p| ≤ g p) :
    |meanBox P₁ P₂ f| ≤ meanBox P₁ P₂ g := by
  rw [abs_le]
  constructor
  · have hn : Continuous fun p => -1 * g p := continuous_const.mul hg
    have := meanBox_mono h₁ h₂ hn hf fun p hp => by have := (abs_le.1 (h p hp)).1; linarith
    rw [meanBox_const_mul] at this
    linarith
  · exact meanBox_mono h₁ h₂ hf hg fun p hp => (abs_le.1 (h p hp)).2

/-- The inequality of Cauchy and Schwarz for mean values. -/
theorem sq_meanBox_mul_le (h₁ : 0 < P₁) (h₂ : 0 < P₂) {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (meanBox P₁ P₂ fun p => f p * g p) ^ 2 ≤ (meanBox P₁ P₂ fun p => f p ^ 2) * meanBox P₁ P₂ fun p => g p ^ 2 := by
  have h := sq_integral_mul_le (μ := volume.restrict (Domain.channel P₁ P₂).cell) (integrableOn_cell (hf.pow 2)) (integrableOn_cell (hg.pow 2)) (integrableOn_cell (hf.mul hg))
  have hP : 0 ≤ ((P₁ * P₂)⁻¹) ^ 2 := by positivity
  have h' := mul_le_mul_of_nonneg_left h hP
  simp only [meanBox]
  calc _ = ((P₁ * P₂)⁻¹) ^ 2 * (∫ p in (Domain.channel P₁ P₂).cell, f p * g p) ^ 2 := by ring
    _ ≤ _ := h'
    _ = _ := by ring

/-- A mean value against a wave with profiles `P`, `Z` is at most the product of the norms. -/
private theorem wave_le (h₁ : 0 < P₁) (h₂ : 0 < P₂) {P Z : ℝ → ℝ} (hP : Continuous P) (hZ : Continuous Z) {w : Point → Vec} (k1 : Continuous fun p => w p 1)
    (k2 : Continuous fun p => w p 2) {f : Point → ℝ} (hf : Continuous f)
    (h : ∀ p, f p ^ 2 ≤ (P p.2.1 ^ 2 + Z p.2.1 ^ 2) * (w p 1 ^ 2 + w p 2 ^ 2)) :
    (meanBox P₁ P₂ f) ^ 2 ≤ (∫ y in (-1 : ℝ)..1, (P y ^ 2 + Z y ^ 2)) * meanBox P₁ P₂ fun p => w p 1 ^ 2 + w p 2 ^ 2 := by
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have cPZ : Continuous fun y => P y ^ 2 + Z y ^ 2 := (hP.pow 2).add (hZ.pow 2)
  have ca : Continuous fun p : Point => √(P p.2.1 ^ 2 + Z p.2.1 ^ 2) := (cPZ.comp hy).sqrt
  have cb' : Continuous fun p : Point => w p 1 ^ 2 + w p 2 ^ 2 := (k1.pow 2).add (k2.pow 2)
  have cb : Continuous fun p : Point => √(w p 1 ^ 2 + w p 2 ^ 2) := cb'.sqrt
  have h3 := abs_meanBox_le h₁ h₂ hf (ca.mul cb) fun p _ => by
    change |f p| ≤ √(P p.2.1 ^ 2 + Z p.2.1 ^ 2) * √(w p 1 ^ 2 + w p 2 ^ 2)
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.abs_le_sqrt (h p)
  have h4 := sq_meanBox_mul_le h₁ h₂ ca cb
  have e1 : (meanBox P₁ P₂ fun p => √(P p.2.1 ^ 2 + Z p.2.1 ^ 2) ^ 2) = ∫ y in (-1 : ℝ)..1, (P y ^ 2 + Z y ^ 2) := by
    rw [← meanBox_height h₁ h₂ cPZ]
    exact congrArg _ (funext fun p => Real.sq_sqrt (by positivity))
  have e2 : (meanBox P₁ P₂ fun p => √(w p 1 ^ 2 + w p 2 ^ 2) ^ 2) = meanBox P₁ P₂ fun p => w p 1 ^ 2 + w p 2 ^ 2 :=
    congrArg _ (funext fun p => Real.sq_sqrt (by positivity))
  rw [e1, e2] at h4
  refine le_trans ?_ h4
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h3 2

private theorem wave_sq (a b x y c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (a * x * c - b * y * s) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
  have h1 : (a * x * c - b * y * s) ^ 2 ≤ ((a * x) ^ 2 + (b * y) ^ 2) * (c ^ 2 + s ^ 2) := by nlinarith [sq_nonneg (a * x * s + b * y * c)]
  rw [h, mul_one] at h1
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg y), mul_nonneg (sq_nonneg b) (sq_nonneg x)]

theorem projC_sq_le (h₁ : 0 < P₁) (h₂ : 0 < P₂) {P Z : ℝ → ℝ} (hP : Continuous P) (hZ : Continuous Z) {w : Point → Vec} (k1 : Continuous fun p => w p 1)
    (k2 : Continuous fun p => w p 2) : projC P₁ P₂ P Z w ^ 2 ≤ (∫ y in (-1 : ℝ)..1, (P y ^ 2 + Z y ^ 2)) * meanBox P₁ P₂ fun p => w p 1 ^ 2 + w p 2 ^ 2 :=
  wave_le h₁ h₂ hP hZ k1 k2 (continuous_waveC hP hZ k1 k2 _) fun p => wave_sq _ _ _ _ _ _ (Real.cos_sq_add_sin_sq _)

theorem projS_sq_le (h₁ : 0 < P₁) (h₂ : 0 < P₂) {P Z : ℝ → ℝ} (hP : Continuous P) (hZ : Continuous Z) {w : Point → Vec} (k1 : Continuous fun p => w p 1)
    (k2 : Continuous fun p => w p 2) : projS P₁ P₂ P Z w ^ 2 ≤ (∫ y in (-1 : ℝ)..1, (P y ^ 2 + Z y ^ 2)) * meanBox P₁ P₂ fun p => w p 1 ^ 2 + w p 2 ^ 2 :=
  wave_le h₁ h₂ hP hZ k1 k2 (continuous_waveS hP hZ k1 k2 _) fun p => by
    have := wave_sq (P p.2.1) (-Z p.2.1) (w p 1) (w p 2) (Real.sin (2 * Real.pi / P₂ * p.2.2)) (Real.cos (2 * Real.pi / P₂ * p.2.2)) (Real.sin_sq_add_cos_sq _)
    rw [neg_sq] at this
    refine le_trans (le_of_eq ?_) this
    ring

/-- The two components of `u` in the cross-section. -/
theorem mean_cross_le (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) :
    (meanBox P₁ P₂ fun p => u p 1 ^ 2 + u p 2 ^ 2) ≤ meanBox P₁ P₂ fun p => ‖u p‖ ^ 2 :=
  meanBox_mono h₁ h₂ (((continuous_cpt hu 1).pow 2).add ((continuous_cpt hu 2).pow 2)) ((continuous_field hu).norm.pow 2) fun p _ => by
    rw [norm_sq_field]; nlinarith [sq_nonneg (u p 0)]

/-- The two components of a derivative of `u` in the cross-section. -/
theorem mean_grad_cross_le (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) (j : Fin 3) :
    (meanBox P₁ P₂ fun p => dField j u p 1 ^ 2 + dField j u p 2 ^ 2) ≤ meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2 :=
  meanBox_mono h₁ h₂ (((continuous_grad_cpt hu j 1).pow 2).add ((continuous_grad_cpt hu j 2).pow 2)) (continuous_norm_grad hu) fun p _ => by
    rw [norm_sq_grad]
    have h1 : ∑ i, gradient u p (j, i) ^ 2 ≤ ∑ j, ∑ i, gradient u p (j, i) ^ 2 :=
      Finset.single_le_sum (f := fun j => ∑ i, gradient u p (j, i) ^ 2) (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [Fin.sum_univ_three] at h1
    change gradient u p (j, 1) ^ 2 + gradient u p (j, 2) ^ 2 ≤ _
    nlinarith [sq_nonneg (gradient u p (j, 0))]

/-- The inequality of Poincaré for a test field. -/
theorem mean_sq_le (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) :
    (meanBox P₁ P₂ fun p => ‖u p‖ ^ 2) ≤ 4 * meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2 := by
  obtain ⟨w, hw, hw₁, hw₂⟩ := IsTestField.exists_pair (D := .channel P₁ P₂) trivial hu
  have h := norm_sq_le_snd (D := .channel P₁ P₂) ⟨h₁, h₂⟩ trivial (testPairs_le_spaceV _ hw)
  rw [WithLp.prod_norm_sq_eq_of_L2, norm_fst_sq h₁ h₂ hw₁, norm_snd_sq h₁ h₂ hw₂] at h
  have hP : 0 < P₁ * P₂ := mul_pos h₁ h₂
  refine le_of_mul_le_mul_left ?_ hP
  linarith

/-- A term with a bounded weight that is zero outside the layer of width `η` at the walls. -/
theorem layer_le (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) {η C : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) (hC : 0 ≤ C) {g : ℝ → ℝ}
    (h0 : ∀ y, |y| < 1 - η → g y = 0) (hb : ∀ y ∈ Icc (-1 : ℝ) 1, |g y| ≤ C) :
    (meanBox P₁ P₂ fun p => |g p.2.1| * ‖u p‖ ^ 2) ≤ 16 * C * η ^ 2 * meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2 := by
  obtain ⟨w, -, hw₁, hw₂⟩ := IsTestField.exists_pair (D := .channel P₁ P₂) trivial hu
  have hlayer := (Domain.channel P₁ P₂).measurableSet_layer (2 * η)
  have hsub : (Domain.channel P₁ P₂).layer (2 * η) ⊆ (Domain.channel P₁ P₂).cell := fun p hp => hp.1
  have key := lintegral_layer_le (.channel P₁ P₂) trivial (δ := 2 * η) (by linarith) (by linarith) hu.wallField hw₂
  have hcu : Continuous fun p => ‖u p‖ ^ 2 := (continuous_field hu).norm.pow 2
  have hi : IntegrableOn (fun p => ‖u p‖ ^ 2) ((Domain.channel P₁ P₂).layer (2 * η)) := (integrableOn_cell hcu).mono_set hsub
  have h3 : ∫ p in (Domain.channel P₁ P₂).layer (2 * η), ‖u p‖ ^ 2 ≤ 4 * (2 * η) ^ 2 * ‖w.snd‖ ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun p => by positivity)]
    have e1 : ∀ p, ENNReal.ofReal (‖u p‖ ^ 2) = ‖u p‖ₑ ^ 2 := fun p => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
    simp only [e1]
    refine key.trans (le_of_eq ?_)
    have e3 : ENNReal.ofReal (4 * (2 * η) ^ 2 * ‖w.snd‖ ^ 2) = ENNReal.ofReal 4 * ENNReal.ofReal (2 * η) ^ 2 * ENNReal.ofReal ‖w.snd‖ ^ 2 := by
      rw [ENNReal.ofReal_mul (p := 4 * (2 * η) ^ 2) (by positivity), ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_pow (p := 2 * η) (by linarith),
        ENNReal.ofReal_pow (p := ‖w.snd‖) (norm_nonneg _)]
    rw [e3, ← ofReal_norm_eq_enorm]
    norm_num
  have h4 : ∫ p in (Domain.channel P₁ P₂).cell, |g p.2.1| * ‖u p‖ ^ 2 ≤ C * ∫ p in (Domain.channel P₁ P₂).layer (2 * η), ‖u p‖ ^ 2 := by
    rw [← integral_const_mul]
    have e2 : ∫ p in (Domain.channel P₁ P₂).layer (2 * η), C * ‖u p‖ ^ 2 =
        ∫ p in (Domain.channel P₁ P₂).cell, ((Domain.channel P₁ P₂).layer (2 * η)).indicator (fun p => C * ‖u p‖ ^ 2) p := by
      rw [setIntegral_indicator hlayer, inter_eq_right.2 hsub]
    rw [e2]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => by positivity) ?_ ?_
    · exact ((integrableOn_cell (continuous_const.mul hcu)).indicator hlayer)
    · filter_upwards [ae_restrict_mem (Domain.channel P₁ P₂).measurableSet_cell] with p hp
      have hp2 : |p.2.1| < 1 := hp.2.1
      by_cases hl : p ∈ (Domain.channel P₁ P₂).layer (2 * η)
      · rw [indicator_of_mem hl]
        exact mul_le_mul_of_nonneg_right (hb _ (abs_le.1 hp2.le)) (by positivity)
      · rw [indicator_of_notMem hl]
        have h5 : p.2.1 ^ 2 < 1 - 2 * η := not_le.1 fun h => hl ⟨hp, h⟩
        have h6 : |p.2.1| < 1 - η := by
          rw [← sq_abs] at h5
          by_contra h7
          have h8 := not_lt.1 h7
          nlinarith [abs_nonneg p.2.1]
        rw [h0 _ h6, abs_zero, zero_mul]
  rw [norm_snd_sq h₁ h₂ hw₂] at h3
  have hP : 0 < (P₁ * P₂)⁻¹ := by positivity
  have h5 := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h3 hC)) hP.le
  refine le_trans h5 (le_of_eq ?_)
  have hP' : P₁ * P₂ ≠ 0 := by positivity
  field_simp
  ring

/-- The coupling with a weight that is zero outside the layer. -/
theorem abs_coupling_le (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) {η C : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) (hC : 0 ≤ C) {T B : ℝ → ℝ}
    (hT : Continuous T) (hB : Continuous B) (h0 : ∀ y, |y| < 1 - η → T y = 0 ∧ B y = 0) (hb : ∀ y ∈ Icc (-1 : ℝ) 1, |T y| + |B y| ≤ C) :
    |couplingC P₁ P₂ T B u| ≤ 16 * C * η ^ 2 * (meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2) ∧
      |couplingS P₁ P₂ T B u| ≤ 16 * C * η ^ 2 * meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2 := by
  have k1 := continuous_cpt hu 1
  have k2 := continuous_cpt hu 2
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have hl := layer_le h₁ h₂ hu hη hη' hC (g := fun y => |T y| + |B y|) (fun y hy => by simp only [(h0 y hy).1, (h0 y hy).2, abs_zero, add_zero])
    (fun y hy => by rw [abs_of_nonneg (by positivity)]; exact hb y hy)
  have cg : Continuous fun p : Point => |(|T p.2.1| + |B p.2.1|)| * ‖u p‖ ^ 2 := (((hT.comp hy).abs.add (hB.comp hy).abs).abs).mul ((continuous_field hu).norm.pow 2)
  have hB2 : Continuous fun y => 2 * B y := continuous_const.mul hB
  have point : ∀ (T B x y z c s : ℝ), c ^ 2 + s ^ 2 = 1 → |T * (x ^ 2 - y ^ 2) * c - 2 * B * (x * y) * s| ≤ |(|T| + |B|)| * (z ^ 2 + x ^ 2 + y ^ 2) := by
    intro T B x y z c s h
    have hc : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg s])
    have hs : |s| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg c])
    have a1 : |x ^ 2 - y ^ 2| ≤ z ^ 2 + x ^ 2 + y ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have a2 : |2 * (x * y)| ≤ z ^ 2 + x ^ 2 + y ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_nonneg z]
    have hz : 0 ≤ z ^ 2 + x ^ 2 + y ^ 2 := by positivity
    have b1 : |T * (x ^ 2 - y ^ 2) * c| ≤ |T| * (z ^ 2 + x ^ 2 + y ^ 2) := by
      rw [abs_mul, abs_mul]
      calc _ ≤ |T| * (z ^ 2 + x ^ 2 + y ^ 2) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left a1 (abs_nonneg _)) hc (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    have b2 : |2 * B * (x * y) * s| ≤ |B| * (z ^ 2 + x ^ 2 + y ^ 2) := by
      rw [show 2 * B * (x * y) * s = B * (2 * (x * y)) * s by ring, abs_mul, abs_mul]
      calc _ ≤ |B| * (z ^ 2 + x ^ 2 + y ^ 2) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left a2 (abs_nonneg _)) hs (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    rw [abs_of_nonneg (by positivity : 0 ≤ |T| + |B|), add_mul]
    exact (abs_sub _ _).trans (add_le_add b1 b2)
  constructor
  · refine le_trans (abs_meanBox_le h₁ h₂ (continuous_waveC hT hB2 ((k1.pow 2).sub (k2.pow 2)) (k1.mul k2) _) cg fun p _ => ?_) hl
    rw [norm_sq_field]
    exact point _ _ _ _ _ _ _ (Real.cos_sq_add_sin_sq _)
  · refine le_trans (abs_meanBox_le h₁ h₂ (continuous_waveS hT hB2 ((k1.pow 2).sub (k2.pow 2)) (k1.mul k2) _) cg fun p _ => ?_) hl
    rw [norm_sq_field]
    have := point (T p.2.1) (-B p.2.1) (u p 1) (u p 2) (u p 0) (Real.sin (2 * Real.pi / P₂ * p.2.2)) (Real.cos (2 * Real.pi / P₂ * p.2.2)) (Real.sin_sq_add_cos_sq _)
    rw [abs_neg] at this
    refine le_trans (le_of_eq (congrArg _ ?_)) this
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
    ring

/-! ## The integral of a square over the layers -/

/-- The integral of a bounded continuous function that is zero outside the layers. -/
theorem integral_layers_le {g : ℝ → ℝ} (hg : Continuous g) {η C : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) (h0 : ∀ y, |y| < 1 - η → g y = 0)
    (hb : ∀ y ∈ Icc (-1 : ℝ) 1, |g y| ≤ C) : ∫ y in (-1 : ℝ)..1, g y ≤ 2 * C * η := by
  have i := fun a b => hg.intervalIntegrable (μ := volume) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (i (-1) (-(1 - η))) (i (-(1 - η)) 1), ← intervalIntegral.integral_add_adjacent_intervals (i (-(1 - η)) (1 - η)) (i (1 - η) 1)]
  have hmid : ∫ y in (-(1 - η))..(1 - η), g y = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => h0 y (abs_lt.2 hy)
  have b1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := -(1 - η)) (f := g) (C := C) fun y hy => by
    rw [uIoc_of_le (by linarith)] at hy
    exact hb y ⟨hy.1.le, by linarith [hy.2]⟩
  have b2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - η) (b := 1) (f := g) (C := C) fun y hy => by
    rw [uIoc_of_le (by linarith)] at hy
    exact hb y ⟨by linarith [hy.1], hy.2⟩
  rw [show -(1 - η) - -1 = η by ring, abs_of_pos hη, Real.norm_eq_abs] at b1
  rw [show 1 - (1 - η) = η by ring, abs_of_pos hη, Real.norm_eq_abs] at b2
  rw [hmid]
  linarith [le_abs_self (∫ y in (-1 : ℝ)..(-(1 - η)), g y), le_abs_self (∫ y in (1 - η)..1, g y)]

/-! ## The cut-off profiles -/

private theorem eq_near {f g : ℝ → ℝ} {η y : ℝ} (h : ∀ y, |y| < 1 - η → f y = g y) (hy : |y| < 1 - η) : f =ᶠ[nhds y] g := by
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with x hx using h x hx

private theorem profile_of_smooth {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (hz : ∃ ρ < 1, ∀ y : ℝ, ρ ≤ |y| → S y = 0) : Profile S (deriv S) (deriv (deriv S)) where
  smooth := hS
  d₁ y := (hS.differentiable (by simp) y).hasDerivAt
  d₂ y := ((contDiff_infty_iff_deriv.1 hS).2.differentiable (by simp) y).hasDerivAt
  zero := hz

/-- **The roll with a cut-off.** The differences to the exact profile are small, and the second differences live in the layers. -/
theorem exists_cut_roll {R R₁ R₂ Q : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q) (hR : ∀ y, R y = (1 - y ^ 2) ^ 2 * Q y) (d₁ : ∀ y, HasDerivAt R (R₁ y) y)
    (d₂ : ∀ y, HasDerivAt R₁ (R₂ y) y) (cR₂ : Continuous R₂) {β : ℝ} (hβ : 1 ≤ β) {ε : ℝ} (hε : 0 < ε) :
    ∃ S S₁ S₂ : ℝ → ℝ, Profile S S₁ S₂ ∧ ∫ y in (-1 : ℝ)..1, ((S y - R y) ^ 2 + (S₁ y / β - R₁ y / β) ^ 2) ≤ ε ∧
      ∫ y in (-1 : ℝ)..1, ((S₁ y - R₁ y) ^ 2 + (S₂ y / β - R₂ y / β) ^ 2) ≤ ε ∧
      ∃ η C : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 0 ≤ C ∧ 16 * C * η ^ 2 ≤ ε ∧ (∀ y, |y| < 1 - η → S₁ y - R₁ y = 0 ∧ (β * S y + S₂ y / β) / 2 - (β * R y + R₂ y / β) / 2 = 0) ∧
        ∀ y ∈ Icc (-1 : ℝ) 1, |S₁ y - R₁ y| + |(β * S y + S₂ y / β) / 2 - (β * R y + R₂ y / β) / 2| ≤ C := by
  obtain ⟨A, hA, hcut⟩ := ShearStability.exists_cut_double hQ
  have hβ0 : 0 < β := by linarith
  obtain ⟨η, hη, hη4, hη1, hsmall1, hsmall2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ η ≤ 1 ∧ 4 * A ^ 2 * η ≤ ε ∧ 16 * (A * (β + 2)) * η ^ 2 ≤ ε := by
    have hK : 0 < 4 * A ^ 2 + 16 * (A * (β + 2)) := by positivity
    refine ⟨min (1 / 4) (ε / (4 * A ^ 2 + 16 * (A * (β + 2)))), lt_min (by norm_num) (by positivity), min_le_left _ _, (min_le_left _ _).trans (by norm_num), ?_, ?_⟩
    · have h1 : (4 * A ^ 2 + 16 * (A * (β + 2))) * min (1 / 4) (ε / (4 * A ^ 2 + 16 * (A * (β + 2)))) ≤ ε :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans (le_of_eq (by field_simp))
      have h2 : 0 ≤ 16 * (A * (β + 2)) * min (1 / 4) (ε / (4 * A ^ 2 + 16 * (A * (β + 2)))) := by positivity
      linarith
    · have h0 : 0 ≤ min (1 / 4) (ε / (4 * A ^ 2 + 16 * (A * (β + 2)))) := by positivity
      have h1 : (4 * A ^ 2 + 16 * (A * (β + 2))) * min (1 / 4) (ε / (4 * A ^ 2 + 16 * (A * (β + 2)))) ≤ ε :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans (le_of_eq (by field_simp))
      have h2 : min (1 / 4) (ε / (4 * A ^ 2 + 16 * (A * (β + 2)))) ^ 2 ≤ min (1 / 4) (ε / (4 * A ^ 2 + 16 * (A * (β + 2)))) := by
        have := min_le_left (1 / 4) (ε / (4 * A ^ 2 + 16 * (A * (β + 2))))
        nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 16 * (A * (β + 2)))
      have h4 : 0 ≤ 4 * A ^ 2 * min (1 / 4) (ε / (4 * A ^ 2 + 16 * (A * (β + 2)))) := by positivity
      linarith
  obtain ⟨S, sS, zS, inS, bS⟩ := hcut η ⟨hη, by linarith⟩
  have eR : (fun y => (1 - y ^ 2) ^ 2 * Q y) = R := funext fun y => (hR y).symm
  have eR₁ : deriv R = R₁ := funext fun y => (d₁ y).deriv
  have eR₂ : deriv R₁ = R₂ := funext fun y => (d₂ y).deriv
  rw [eR, eR₁, eR₂] at bS
  simp only [← hR] at bS
  have H := profile_of_smooth sS zS
  have cS := H.smooth.continuous
  have cS₁ := H.smooth₁.continuous
  have cS₂ := H.smooth₂.continuous
  have cR : Continuous R := continuous_iff_continuousAt.2 fun y => (d₁ y).continuousAt
  have cR₁ : Continuous R₁ := continuous_iff_continuousAt.2 fun y => (d₂ y).continuousAt
  have in0 : ∀ y, |y| < 1 - η → S y = R y := fun y hy => (inS y hy).trans (hR y).symm
  have in1 : ∀ y, |y| < 1 - η → deriv S y = R₁ y := fun y hy => by rw [(eq_near in0 hy).deriv_eq, eR₁]
  have in2 : ∀ y, |y| < 1 - η → deriv (deriv S) y = R₂ y := fun y hy => by rw [(eq_near in1 hy).deriv_eq, eR₂]
  have hdiv : ∀ x : ℝ, |x / β| ≤ |x| := fun x => by rw [abs_div, abs_of_pos hβ0]; exact div_le_self (abs_nonneg _) hβ
  have sqb : ∀ {x C : ℝ}, |x| ≤ C → x ^ 2 ≤ C ^ 2 := fun {x C} h => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  have hη2 : η ^ 2 ≤ η := by nlinarith
  refine ⟨S, deriv S, deriv (deriv S), H, ?_, ?_, η, A * (β + 2), hη, hη4, by positivity, hsmall2, fun y hy => ?_, fun y hy => ?_⟩
  · have c : Continuous fun y => (S y - R y) ^ 2 + (deriv S y / β - R₁ y / β) ^ 2 := by fun_prop
    refine (intervalIntegral.integral_mono_on (by norm_num) (c.intervalIntegrable _ _) (continuous_const.intervalIntegrable (μ := volume) (-1) 1) (g := fun _ => 2 * A ^ 2 * η)
      fun y hy => ?_).trans (by rw [intervalIntegral.integral_const, smul_eq_mul]; linarith)
    obtain ⟨b0, b1, -⟩ := bS y hy
    have c0 := sqb (b0.trans (mul_le_mul_of_nonneg_left hη2 hA.le))
    have c1 := sqb ((hdiv (deriv S y - R₁ y)).trans b1)
    rw [sub_div] at c1
    have c2 : (A * η) ^ 2 ≤ A ^ 2 * η := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hη2 hA2
    linarith
  · have c : Continuous fun y => (deriv S y - R₁ y) ^ 2 + (deriv (deriv S) y / β - R₂ y / β) ^ 2 := by fun_prop
    refine (integral_layers_le c hη hη4 (C := 2 * A ^ 2) (fun y hy => by rw [in1 y hy, in2 y hy]; ring) fun y hy => ?_).trans (by linarith)
    obtain ⟨-, b1, b2⟩ := bS y hy
    have c0 := sqb (b1.trans (mul_le_of_le_one_right hA.le hη1))
    have c1 := sqb ((hdiv (deriv (deriv S) y - R₂ y)).trans b2)
    rw [sub_div] at c1
    rw [abs_of_nonneg (by positivity)]
    linarith
  · rw [in0 y hy, in1 y hy, in2 y hy]
    exact ⟨sub_self _, sub_self _⟩
  · obtain ⟨b0, b1, b2⟩ := bS y hy
    have c0 : |S y - R y| ≤ A := b0.trans (mul_le_of_le_one_right hA.le (hη2.trans hη1))
    have c1 : |deriv S y - R₁ y| ≤ A := b1.trans (mul_le_of_le_one_right hA.le hη1)
    have c2 := (hdiv (deriv (deriv S) y - R₂ y)).trans b2
    have e : (β * S y + deriv (deriv S) y / β) / 2 - (β * R y + R₂ y / β) / 2 = β / 2 * (S y - R y) + 1 / 2 * ((deriv (deriv S) y - R₂ y) / β) := by ring
    have c3 : |β / 2 * (S y - R y) + 1 / 2 * ((deriv (deriv S) y - R₂ y) / β)| ≤ β / 2 * A + 1 / 2 * A := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left c0 (by positivity)
      · rw [abs_mul, abs_of_pos (by norm_num)]; exact mul_le_mul_of_nonneg_left c2 (by norm_num)
    rw [e]
    nlinarith [mul_pos hA hβ0]

/-- **The shift with a cut-off.** -/
theorem exists_cut_shift {h h₁ Q : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q) (hh : ∀ y, h y = (1 - y ^ 2) * Q y) (d₁ : ∀ y, HasDerivAt h (h₁ y) y) (ch₁ : Continuous h₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G G₁ G₂ : ℝ → ℝ, Profile G G₁ G₂ ∧ ∫ y in (-1 : ℝ)..1, (G y - h y) ^ 2 ≤ ε ∧ ∫ y in (-1 : ℝ)..1, (G₁ y - h₁ y) ^ 2 ≤ ε ∧
      ∃ η C : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 0 ≤ C ∧ 16 * C * η ^ 2 ≤ ε ∧ (∀ y, |y| < 1 - η → G₁ y - h₁ y = 0) ∧ ∀ y ∈ Icc (-1 : ℝ) 1, |G₁ y - h₁ y| ≤ C := by
  obtain ⟨A, hA, hcut⟩ := ShearStability.exists_cut_single hQ
  obtain ⟨η, hη, hη4, hη1, hsmall1, hsmall2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ η ≤ 1 ∧ 2 * A ^ 2 * η ≤ ε ∧ 16 * A * η ^ 2 ≤ ε := by
    have hK : 0 < 2 * A ^ 2 + 16 * A := by positivity
    have h1 : (2 * A ^ 2 + 16 * A) * min (1 / 4) (ε / (2 * A ^ 2 + 16 * A)) ≤ ε := (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans (le_of_eq (by field_simp))
    have h0 : 0 < min (1 / 4) (ε / (2 * A ^ 2 + 16 * A)) := lt_min (by norm_num) (by positivity)
    have h2 := min_le_left (1 / 4) (ε / (2 * A ^ 2 + 16 * A))
    refine ⟨_, h0, h2, h2.trans (by norm_num), ?_, ?_⟩
    · have : 0 ≤ 16 * A * min (1 / 4) (ε / (2 * A ^ 2 + 16 * A)) := by positivity
      linarith
    · have h3 : min (1 / 4) (ε / (2 * A ^ 2 + 16 * A)) ^ 2 ≤ min (1 / 4) (ε / (2 * A ^ 2 + 16 * A)) := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 16 * A)
      have : 0 ≤ 2 * A ^ 2 * min (1 / 4) (ε / (2 * A ^ 2 + 16 * A)) := by positivity
      linarith
  obtain ⟨S, sS, zS, inS, bS⟩ := hcut η ⟨hη, by linarith⟩
  have eR : (fun y => (1 - y ^ 2) * Q y) = h := funext fun y => (hh y).symm
  have eR₁ : deriv h = h₁ := funext fun y => (d₁ y).deriv
  rw [eR, eR₁] at bS
  simp only [← hh] at bS
  have H := profile_of_smooth sS zS
  have cS := H.smooth.continuous
  have cS₁ := H.smooth₁.continuous
  have ch : Continuous h := continuous_iff_continuousAt.2 fun y => (d₁ y).continuousAt
  have in0 : ∀ y, |y| < 1 - η → S y = h y := fun y hy => (inS y hy).trans (hh y).symm
  have in1 : ∀ y, |y| < 1 - η → deriv S y = h₁ y := fun y hy => by rw [(eq_near in0 hy).deriv_eq, eR₁]
  have sqb : ∀ {x C : ℝ}, |x| ≤ C → x ^ 2 ≤ C ^ 2 := fun {x C} h => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  refine ⟨S, deriv S, deriv (deriv S), H, ?_, ?_, η, A, hη, hη4, hA.le, hsmall2, fun y hy => by rw [in1 y hy, sub_self], fun y hy => (bS y hy).2⟩
  · have c : Continuous fun y => (S y - h y) ^ 2 := by fun_prop
    refine (integral_layers_le c hη hη4 (C := A ^ 2) (fun y hy => by rw [in0 y hy]; ring) fun y hy => ?_).trans (by linarith)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sqb ((bS y hy).1.trans (mul_le_of_le_one_right hA.le hη1))
  · have c : Continuous fun y => (deriv S y - h₁ y) ^ 2 := by fun_prop
    refine (integral_layers_le c hη hη4 (C := A ^ 2) (fun y hy => by rw [in1 y hy]; ring) fun y hy => ?_).trans (by linarith)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sqb (bS y hy).2

end ShearStability.Cert
