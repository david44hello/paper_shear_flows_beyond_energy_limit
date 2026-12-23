-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Channel.Box
public import ShearStability.Paper.TheoremOne
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Streamwise rolls in plane Couette flow

The field `(F(y) cos βz, V(y) cos βz, -V'(y)/β sin βz)`, its production and its dissipation, and the lower bound for `ν_E` that
it gives.
-/

@[expose] public section

namespace ShearStability.Roll

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ## Products of a function of `y` and a function of `z` -/

theorem partialD_mul_split {f g : ℝ → ℝ} {f' g' : ℝ} {p : Point} (hf : HasDerivAt f f' p.2.1)
    (hg : HasDerivAt g g' p.2.2) (j : Fin 3) : partialD j (fun p => f p.2.1 * g p.2.2) p =
      (axis j).2.1 * (f' * g p.2.2) + (axis j).2.2 * (f p.2.1 * g') := by
  have hy : HasFDerivAt (fun p : Point => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have hz : HasFDerivAt (fun p : Point => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h := (hf.comp_hasFDerivAt p hy).mul (hg.comp_hasFDerivAt p hz)
  have h' : fderiv ℝ (fun p : Point => f p.2.1 * g p.2.2) p = _ := h.fderiv
  rw [partialD, h']
  simp
  ring

theorem integral_box_split {Lx Lz : ℝ} (hLx : 0 ≤ Lx) (hLz : 0 ≤ Lz) (a c : ℝ → ℝ) :
    ∫ p, a p.2.1 * c p.2.2 ∂(Domain.channel Lx Lz).boxMeasure =
      Lx * ((∫ y in (-1 : ℝ)..1, a y) * ∫ z in (0 : ℝ)..Lz, c z) := by
  have h := integral_prod_mul (μ := volume.restrict (Ioo 0 Lx))
    (ν := Channel.lineMeasure.prod (volume.restrict (Ioo 0 Lz))) (fun _ : ℝ => (1 : ℝ)) fun q : ℝ × ℝ => a q.1 * c q.2
  simp only [one_mul] at h
  rw [Channel.boxMeasure_eq, h, integral_prod_mul, intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le hLz, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  congr 1
  simp [hLx]

theorem integral_cos_sq_period {β L : ℝ} (hβ : β ≠ 0) (h : β * L = 2 * Real.pi) :
    ∫ z in (0 : ℝ)..L, Real.cos (β * z) ^ 2 = L / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun z => Real.cos z ^ 2) hβ, integral_cos_sq, h]
  simp only [mul_zero, Real.sin_zero, Real.sin_two_pi, smul_eq_mul]
  rw [← h]
  field_simp
  ring

theorem integral_sin_sq_period {β L : ℝ} (hβ : β ≠ 0) (h : β * L = 2 * Real.pi) :
    ∫ z in (0 : ℝ)..L, Real.sin (β * z) ^ 2 = L / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun z => Real.sin z ^ 2) hβ, integral_sin_sq, h]
  simp only [mul_zero, Real.sin_zero, Real.sin_two_pi, smul_eq_mul]
  rw [← h]
  field_simp
  ring

/-! ## The field -/

/-- The roll with the profiles `F` and `V`. The function `V₁` is the derivative of `V`. -/
noncomputable def rollField (β : ℝ) (F V V₁ : ℝ → ℝ) (p : Point) : Vec :=
  WithLp.toLp 2 ![F p.2.1 * Real.cos (β * p.2.2), V p.2.1 * Real.cos (β * p.2.2),
    -(1 / β * V₁ p.2.1) * Real.sin (β * p.2.2)]

/-- The profiles of a roll that vanishes near the walls, with their derivatives. -/
structure RollData (F F₁ V V₁ V₂ : ℝ → ℝ) : Prop where
  smooth_F : ContDiff ℝ ∞ F
  smooth_V : ContDiff ℝ ∞ V
  deriv_F : ∀ y, HasDerivAt F (F₁ y) y
  deriv_V : ∀ y, HasDerivAt V (V₁ y) y
  deriv_V₁ : ∀ y, HasDerivAt V₁ (V₂ y) y
  zero_near_walls : ∃ ρ < 1, ∀ y, ρ ≤ |y| → F y = 0 ∧ V y = 0

theorem hasDerivAt_cos_mul (β z : ℝ) : HasDerivAt (fun z => Real.cos (β * z)) (-(β * Real.sin (β * z))) z := by
  have h := ((hasDerivAt_id z).const_mul β).cos
  simp only [id, mul_one] at h
  exact h.congr_deriv (by ring)

theorem hasDerivAt_sin_mul (β z : ℝ) : HasDerivAt (fun z => Real.sin (β * z)) (β * Real.cos (β * z)) z := by
  have h := ((hasDerivAt_id z).const_mul β).sin
  simp only [id, mul_one] at h
  exact h.congr_deriv (by ring)

namespace RollData

variable {β : ℝ} {F F₁ V V₁ V₂ : ℝ → ℝ} (H : RollData F F₁ V V₁ V₂)

include H

theorem smooth_V₁ : ContDiff ℝ ∞ V₁ := by
  have h : deriv V = V₁ := funext fun y => (H.deriv_V y).deriv
  rw [← h]
  exact (contDiff_infty_iff_deriv.1 H.smooth_V).2

theorem continuous_F₁ : Continuous F₁ := by
  have h : deriv F = F₁ := funext fun y => (H.deriv_F y).deriv
  rw [← h]
  exact (contDiff_infty_iff_deriv.1 H.smooth_F).2.continuous

theorem continuous_V₂ : Continuous V₂ := by
  have h : deriv V₁ = V₂ := funext fun y => (H.deriv_V₁ y).deriv
  rw [← h]
  exact (contDiff_infty_iff_deriv.1 H.smooth_V₁).2.continuous

theorem gradient_zero_component (β : ℝ) (p : Point) (j : Fin 3) : gradient (rollField β F V V₁) p (j, 0) =
    (axis j).2.1 * (F₁ p.2.1 * Real.cos (β * p.2.2)) +
      (axis j).2.2 * (F p.2.1 * -(β * Real.sin (β * p.2.2))) :=
  partialD_mul_split (H.deriv_F _) (hasDerivAt_cos_mul β _) j

theorem gradient_one_component (β : ℝ) (p : Point) (j : Fin 3) : gradient (rollField β F V V₁) p (j, 1) =
    (axis j).2.1 * (V₁ p.2.1 * Real.cos (β * p.2.2)) +
      (axis j).2.2 * (V p.2.1 * -(β * Real.sin (β * p.2.2))) :=
  partialD_mul_split (H.deriv_V _) (hasDerivAt_cos_mul β _) j

theorem gradient_two_component (β : ℝ) (p : Point) (j : Fin 3) : gradient (rollField β F V V₁) p (j, 2) =
    (axis j).2.1 * (-(1 / β * V₂ p.2.1) * Real.sin (β * p.2.2)) +
      (axis j).2.2 * (-(1 / β * V₁ p.2.1) * (β * Real.cos (β * p.2.2))) :=
  partialD_mul_split (f := fun y => -(1 / β * V₁ y)) ((H.deriv_V₁ _).const_mul (1 / β)).neg (hasDerivAt_sin_mul β _) j

theorem isTestField {Lx Lz : ℝ} (hβ : β ≠ 0) (h : β * Lz = 2 * Real.pi) :
    IsTestField (.channel Lx Lz) (rollField β F V V₁) where
  smooth := by
    have hy : ContDiff ℝ ∞ fun p : Point => p.2.1 := by fun_prop
    have hF := H.smooth_F.comp hy
    have hV := H.smooth_V.comp hy
    have hV₁ := H.smooth_V₁.comp hy
    have hc : ContDiff ℝ ∞ fun p : Point => Real.cos (β * p.2.2) := by fun_prop
    have hs : ContDiff ℝ ∞ fun p : Point => Real.sin (β * p.2.2) := by fun_prop
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact hF.mul hc
    · exact hV.mul hc
    · exact ((contDiff_const (c := 1 / β)).mul hV₁).neg.mul hs
  repeats := by
    refine ⟨fun p => by simp [rollField], fun p => ?_⟩
    have hz : β * (p.2.2 + Lz) = β * p.2.2 + 2 * Real.pi := by rw [mul_add, h]
    simp [rollField, hz]
  divergence_eq_zero p := by
    have h₀ := H.gradient_zero_component β p 0
    have h₁ := H.gradient_one_component β p 1
    have h₂ := H.gradient_two_component β p 2
    rw [divergence_eq_sum_gradient, Fin.sum_univ_three, h₀, h₁, h₂]
    simp only [axis]
    simp
    field_simp
    ring
  zero_near_walls := by
    obtain ⟨ρ, hρ, hzero⟩ := H.zero_near_walls
    refine ⟨(ρ + 1) / 2, by linarith, fun p hp => ?_⟩
    have hp' : ρ < |p.2.1| := by
      have : (ρ + 1) / 2 ≤ |p.2.1| := hp
      linarith
    have hV₁ : V₁ p.2.1 = 0 := by
      have hev : V =ᶠ[𝓝 p.2.1] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hp'] with y hy
        exact (hzero y (le_of_lt hy)).2
      rw [← (H.deriv_V p.2.1).deriv, hev.deriv_eq, deriv_const]
    ext i
    fin_cases i <;> simp [rollField, (hzero _ hp'.le).1, (hzero _ hp'.le).2, hV₁]

theorem norm_gradient_sq (hβ : β ≠ 0) (p : Point) : ‖gradient (rollField β F V V₁) p‖ ^ 2 =
    (F₁ p.2.1 ^ 2 + 2 * V₁ p.2.1 ^ 2) * Real.cos (β * p.2.2) ^ 2 +
      (V₂ p.2.1 ^ 2 / β ^ 2 + β ^ 2 * (F p.2.1 ^ 2 + V p.2.1 ^ 2)) * Real.sin (β * p.2.2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, H.gradient_zero_component, H.gradient_one_component, H.gradient_two_component, axis]
  simp
  field_simp
  ring

theorem integral_norm_gradient_sq {Lx Lz : ℝ} (hLx : 0 < Lx) (hLz : 0 < Lz) (hβ : β ≠ 0) (h : β * Lz = 2 * Real.pi) :
    ∫ p, ‖gradient (rollField β F V V₁) p‖ ^ 2 ∂(Domain.channel Lx Lz).boxMeasure =
      Lx * Lz / 2 * ∫ y in (-1 : ℝ)..1, (F₁ y ^ 2 + 2 * V₁ y ^ 2 + (V₂ y ^ 2 / β ^ 2 + β ^ 2 * (F y ^ 2 + V y ^ 2))) := by
  have hF := H.smooth_F.continuous
  have hV := H.smooth_V.continuous
  have hF₁ := H.continuous_F₁
  have hV₁ := H.smooth_V₁.continuous
  have hV₂ := H.continuous_V₂
  have hA : Continuous fun y => F₁ y ^ 2 + 2 * V₁ y ^ 2 := by fun_prop
  have hB : Continuous fun y => V₂ y ^ 2 / β ^ 2 + β ^ 2 * (F y ^ 2 + V y ^ 2) := by fun_prop
  have hint : ∀ f : Point → ℝ, Continuous f → Integrable f (Domain.channel Lx Lz).boxMeasure := fun f hf =>
    (memLp_of_continuous (D := .channel Lx Lz) trivial hf).integrable one_le_two
  simp only [H.norm_gradient_sq hβ]
  rw [integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
    integral_box_split hLx.le hLz.le (fun y => F₁ y ^ 2 + 2 * V₁ y ^ 2) fun z => Real.cos (β * z) ^ 2,
    integral_box_split hLx.le hLz.le (fun y => V₂ y ^ 2 / β ^ 2 + β ^ 2 * (F y ^ 2 + V y ^ 2)) fun z => Real.sin (β * z) ^ 2,
    integral_cos_sq_period hβ h, integral_sin_sq_period hβ h,
    intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)]
  ring

end RollData

/-! ## The bound for `ν_E` -/

theorem admissible_couette {Lx Lz : ℝ} (hLx : 0 < Lx) (hLz : 0 < Lz) (q : ℝ) : (couette Lx Lz q).Admissible where
  periods := ⟨hLx, hLz⟩
  smooth_channel _ := contDiffOn_id
  smooth_pipe h := h.elim
  shear_channel _ := ⟨0, by norm_num, by change deriv (fun y : ℝ => y) 0 ≠ 0; simp⟩
  shear_pipe h := h.elim
  no_rotation_pipe h := h.elim

theorem productionDensity_couette (Lx Lz q : ℝ) (f : Vec) (p : Point) :
    (couette Lx Lz q).productionDensity f p = f 0 * f 1 := by
  have hbase : (couette Lx Lz q).base = fun p : Point => p.2.1 := rfl
  rw [ShearFlow.productionDensity, hbase]
  simp only [partialD_snd_fst, Fin.sum_univ_three, axis]
  simp

theorem norm_sq_eq_integral {D : Domain} (f : L2Mat D) : ‖f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂D.boxMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- A roll that vanishes near the walls gives a lower bound for `ν_E`. -/
theorem RollData.le_criticalViscosity {β Lx Lz q : ℝ} {F F₁ V V₁ V₂ : ℝ → ℝ} (H : RollData F F₁ V V₁ V₂) (hLx : 0 < Lx)
    (hLz : 0 < Lz) (hβ : β ≠ 0) (h : β * Lz = 2 * Real.pi) :
    -∫ y in (-1 : ℝ)..1, F y * V y ≤ (couette Lx Lz q).criticalViscosity *
      ∫ y in (-1 : ℝ)..1, (F₁ y ^ 2 + 2 * V₁ y ^ 2 + (V₂ y ^ 2 / β ^ 2 + β ^ 2 * (F y ^ 2 + V y ^ 2))) := by
  obtain ⟨w, hw, hw₁, hw₂⟩ := IsTestField.exists_pair (D := .channel Lx Lz) trivial (H.isTestField hβ h)
  have hmin := (energy_method_proof (couette Lx Lz q) (admissible_couette hLx hLz q) trivial).2.2.1
    (couette Lx Lz q).criticalViscosity w (testPairs_le_spaceV _ hw)
  rw [sub_self, zero_mul] at hmin
  have hdiss : ‖w.snd‖ ^ 2 = Lx * Lz / 2 *
      ∫ y in (-1 : ℝ)..1, (F₁ y ^ 2 + 2 * V₁ y ^ 2 + (V₂ y ^ 2 / β ^ 2 + β ^ 2 * (F y ^ 2 + V y ^ 2))) := by
    rw [norm_sq_eq_integral, ← H.integral_norm_gradient_sq hLx hLz hβ h]
    refine integral_congr_ae ?_
    filter_upwards [hw₂] with p hp
    simp only [hp]
  have hprod : (couette Lx Lz q).production w.fst = Lx * Lz / 2 * ∫ y in (-1 : ℝ)..1, F y * V y := by
    have hdens : (couette Lx Lz q).production w.fst =
        ∫ p, (F p.2.1 * V p.2.1) * Real.cos (β * p.2.2) ^ 2 ∂(Domain.channel Lx Lz).boxMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hw₁] with p hp
      refine (productionDensity_couette Lx Lz q (w.fst p) p).trans ?_
      rw [hp]
      change F p.2.1 * Real.cos (β * p.2.2) * (V p.2.1 * Real.cos (β * p.2.2)) = _
      ring
    rw [hdens, integral_box_split hLx.le hLz.le (fun y => F y * V y) fun z => Real.cos (β * z) ^ 2,
      integral_cos_sq_period hβ h]
    ring
  have hmin' : 0 ≤ (couette Lx Lz q).criticalViscosity * ‖w.snd‖ ^ 2 + (couette Lx Lz q).production w.fst := hmin
  rw [hdiss, hprod] at hmin'
  have hpos : 0 < Lx * Lz / 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  linarith

end ShearStability.Roll
