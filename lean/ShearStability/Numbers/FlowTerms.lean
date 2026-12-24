-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Transfer

/-!
# Global stability of plane Couette flow from two inequalities for test fields

The frame `stable_of_numbers` for the energy system of plane Couette flow: the mean flow and the rolls do not see the production and the skew part, and all inequalities pass
from the test fields to `V` by density.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval ContDiff

namespace ShearStability.Cert

open Fourier

variable {P₁ P₂ : ℝ} {u : Point → Vec}

/-! ## Mean values that vanish -/

/-- The component normal to the walls has no mean value at a fixed height. -/
theorem meanBox_normal (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) {a : ℝ → ℝ} (ha : Continuous a) :
    (meanBox P₁ P₂ fun p => a p.2.1 * u p 1) = 0 := by
  have h := meanBox_weight (P₁ := P₁) (P₂ := P₂) ha (continuous_cpt hu 1)
  have m0 : IsMode 0 0 (coefU P₁ P₂ u (0, 0)) (coefV P₁ P₂ u (0, 0)) (coefO P₁ P₂ u (0, 0)) := by simpa using isMode_coef h₁ h₂ hu (0, 0)
  have e : ∀ y, coeff P₁ P₂ (fun p => ((u p 1 : ℝ) : ℂ)) (0, 0) y = 0 := m0.normal_eq_zero
  simp only [e, mul_zero, intervalIntegral.integral_zero] at h
  exact_mod_cast h

/-- A derivative in the direction of the stream has no mean value at a fixed height. -/
theorem meanBox_stream (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) {a : ℝ → ℝ} (ha : Continuous a) (i : Fin 3) :
    (meanBox P₁ P₂ fun p => a p.2.1 * gradient u p (0, i)) = 0 := by
  have h := meanBox_weight (P₁ := P₁) (P₂ := P₂) ha (continuous_grad_cpt hu 0 i)
  have e : ∀ y, coeff P₁ P₂ (fun p => ((gradient u p (0, i) : ℝ) : ℂ)) (0, 0) y = 0 := fun y => by
    have e1 : (fun p => ((gradient u p (0, i) : ℝ) : ℂ)) = fun p => fderiv ℝ (cpt u i) p (axis 0) := funext fun p => (fderiv_cpt hu i 0 p).symm
    rw [e1, coeff_deriv_stream h₁ h₂ (isBoxField_cpt hu i)]
    simp
  simp only [e, mul_zero, intervalIntegral.integral_zero] at h
  exact_mod_cast h

/-- A derivative in the direction of the stream has no projection on a roll. -/
theorem proj_stream (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) {P Z : ℝ → ℝ} (hP : Continuous P) (hZ : Continuous Z) :
    projC P₁ P₂ P Z (dField 0 u) = 0 ∧ projS P₁ P₂ P Z (dField 0 u) = 0 := by
  have h := integral_proj_of_continuous h₂ (P₁ := P₁) (continuous_dField hu 0 1) (continuous_dField hu 0 2) hP hZ
  have e1 : ∀ y, coefV P₁ P₂ (dField 0 u) (0, 1) y = 0 := fun y => by
    change coeff P₁ P₂ (cpt (dField 0 u) 1) (0, 1) y = 0
    rw [cpt_dField hu, coeff_deriv_stream h₁ h₂ (isBoxField_cpt hu 1)]
    simp
  have e2 : ∀ y, coefO P₁ P₂ (dField 0 u) (0, 1) y = 0 := fun y => by
    change -Complex.I * coeff P₁ P₂ (cpt (dField 0 u) 2) (0, 1) y = 0
    rw [cpt_dField hu, coeff_deriv_stream h₁ h₂ (isBoxField_cpt hu 2)]
    simp
  simp only [e1, e2, mul_zero, add_zero, intervalIntegral.integral_zero] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp at hr hi
  exact ⟨hr.symm, hi⟩

/-! ## The rolls -/

variable {S S₁ S₂ : ℝ → ℝ}

theorem integral_roll_sq (h₁ : 0 < P₁) (h₂ : 0 < P₂) (H : Profile S S₁ S₂) {φ : L2Vec (.channel P₁ P₂)} {t : ℝ} (ht : t = 0 ∨ t = Real.pi / 2)
    (hφ : φ =ᵐ[(Domain.channel P₁ P₂).boxMeasure] rollAt (2 * Real.pi / P₂) S S₁ t) :
    ‖φ‖ ^ 2 = P₁ * P₂ * ((∫ y in (-1 : ℝ)..1, (S y ^ 2 + (S₁ y / (2 * Real.pi / P₂)) ^ 2)) / 2) := by
  have hβ : 2 * Real.pi / P₂ ≠ 0 := by positivity
  have hper : 2 * Real.pi / P₂ * P₂ = 2 * Real.pi := by field_simp
  have c0 := H.smooth.continuous
  have c1 := H.smooth₁.continuous
  have cS : Continuous fun y => S y ^ 2 := c0.pow 2
  have cZ : Continuous fun y => (S₁ y / (2 * Real.pi / P₂)) ^ 2 := (c1.div_const _).pow 2
  have hint : ∀ f : Point → ℝ, Continuous f → Integrable f (Domain.channel P₁ P₂).boxMeasure := fun f hf =>
    (memLp_of_continuous (D := .channel P₁ P₂) trivial hf).integrable one_le_two
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have cs : Continuous fun p : Point => Real.cos (2 * Real.pi / P₂ * p.2.2) ^ 2 := by fun_prop
  have sn : Continuous fun p : Point => Real.sin (2 * Real.pi / P₂ * p.2.2) ^ 2 := by fun_prop
  have k1 : Continuous fun p : Point => S p.2.1 ^ 2 * Real.cos (2 * Real.pi / P₂ * p.2.2) ^ 2 := (cS.comp hy).mul cs
  have k2 : Continuous fun p : Point => (S₁ p.2.1 / (2 * Real.pi / P₂)) ^ 2 * Real.sin (2 * Real.pi / P₂ * p.2.2) ^ 2 := (cZ.comp hy).mul sn
  have k3 : Continuous fun p : Point => S p.2.1 ^ 2 * Real.sin (2 * Real.pi / P₂ * p.2.2) ^ 2 := (cS.comp hy).mul sn
  have k4 : Continuous fun p : Point => (S₁ p.2.1 / (2 * Real.pi / P₂)) ^ 2 * Real.cos (2 * Real.pi / P₂ * p.2.2) ^ 2 := (cZ.comp hy).mul cs
  rw [← real_inner_self_eq_norm_sq, inner_vec_eq hφ hφ, intervalIntegral.integral_add (cS.intervalIntegrable _ _) (cZ.intervalIntegrable _ _)]
  rcases ht with rfl | rfl
  · have e : ∀ p : Point, rollAt (2 * Real.pi / P₂) S S₁ 0 p 0 * rollAt (2 * Real.pi / P₂) S S₁ 0 p 0 + rollAt (2 * Real.pi / P₂) S S₁ 0 p 1 * rollAt (2 * Real.pi / P₂) S S₁ 0 p 1 +
        rollAt (2 * Real.pi / P₂) S S₁ 0 p 2 * rollAt (2 * Real.pi / P₂) S S₁ 0 p 2 = S p.2.1 ^ 2 * Real.cos (2 * Real.pi / P₂ * p.2.2) ^ 2 +
        (S₁ p.2.1 / (2 * Real.pi / P₂)) ^ 2 * Real.sin (2 * Real.pi / P₂ * p.2.2) ^ 2 := fun p => by
      simp only [rollAt, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    simp only [e]
    rw [integral_add (hint _ k1) (hint _ k2), Roll.integral_box_split h₁.le h₂.le (fun y => S y ^ 2) fun z => Real.cos (2 * Real.pi / P₂ * z) ^ 2,
      Roll.integral_box_split h₁.le h₂.le (fun y => (S₁ y / (2 * Real.pi / P₂)) ^ 2) fun z => Real.sin (2 * Real.pi / P₂ * z) ^ 2, Roll.integral_cos_sq_period hβ hper,
      Roll.integral_sin_sq_period hβ hper]
    ring
  · have e : ∀ p : Point, rollAt (2 * Real.pi / P₂) S S₁ (Real.pi / 2) p 0 * rollAt (2 * Real.pi / P₂) S S₁ (Real.pi / 2) p 0 +
        rollAt (2 * Real.pi / P₂) S S₁ (Real.pi / 2) p 1 * rollAt (2 * Real.pi / P₂) S S₁ (Real.pi / 2) p 1 +
        rollAt (2 * Real.pi / P₂) S S₁ (Real.pi / 2) p 2 * rollAt (2 * Real.pi / P₂) S S₁ (Real.pi / 2) p 2 = S p.2.1 ^ 2 * Real.sin (2 * Real.pi / P₂ * p.2.2) ^ 2 +
        (S₁ p.2.1 / (2 * Real.pi / P₂)) ^ 2 * Real.cos (2 * Real.pi / P₂ * p.2.2) ^ 2 := fun p => by
      simp only [rollAt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
      ring
    simp only [e]
    rw [integral_add (hint _ k3) (hint _ k4), Roll.integral_box_split h₁.le h₂.le (fun y => S y ^ 2) fun z => Real.sin (2 * Real.pi / P₂ * z) ^ 2,
      Roll.integral_box_split h₁.le h₂.le (fun y => (S₁ y / (2 * Real.pi / P₂)) ^ 2) fun z => Real.cos (2 * Real.pi / P₂ * z) ^ 2, Roll.integral_cos_sq_period hβ hper,
      Roll.integral_sin_sq_period hβ hper]
    ring

theorem integral_sin_mul_cos_period {β L : ℝ} (hβ : β ≠ 0) (h : β * L = 2 * Real.pi) : ∫ z in (0 : ℝ)..L, Real.sin (β * z) * Real.cos (β * z) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun z => Real.sin z * Real.cos z) hβ, integral_sin_mul_cos₁, h]
  simp

theorem inner_rolls (h₁ : 0 < P₁) (h₂ : 0 < P₂) (H : Profile S S₁ S₂) {φ ψ : L2Vec (.channel P₁ P₂)}
    (hφ : φ =ᵐ[(Domain.channel P₁ P₂).boxMeasure] rollAt (2 * Real.pi / P₂) S S₁ 0) (hψ : ψ =ᵐ[(Domain.channel P₁ P₂).boxMeasure] rollAt (2 * Real.pi / P₂) S S₁ (Real.pi / 2)) :
    inner ℝ φ ψ = 0 := by
  have hβ : 2 * Real.pi / P₂ ≠ 0 := by positivity
  have hper : 2 * Real.pi / P₂ * P₂ = 2 * Real.pi := by field_simp
  rw [inner_vec_eq hφ hψ]
  have e : ∀ p : Point, rollAt (2 * Real.pi / P₂) S S₁ 0 p 0 * rollAt (2 * Real.pi / P₂) S S₁ (Real.pi / 2) p 0 +
      rollAt (2 * Real.pi / P₂) S S₁ 0 p 1 * rollAt (2 * Real.pi / P₂) S S₁ (Real.pi / 2) p 1 +
      rollAt (2 * Real.pi / P₂) S S₁ 0 p 2 * rollAt (2 * Real.pi / P₂) S S₁ (Real.pi / 2) p 2 =
      (S p.2.1 ^ 2 - (S₁ p.2.1 / (2 * Real.pi / P₂)) ^ 2) * (Real.sin (2 * Real.pi / P₂ * p.2.2) * Real.cos (2 * Real.pi / P₂ * p.2.2)) := fun p => by
    simp only [rollAt, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    ring
  simp only [e]
  rw [Roll.integral_box_split h₁.le h₂.le (fun y => S y ^ 2 - (S₁ y / (2 * Real.pi / P₂)) ^ 2) fun z => Real.sin (2 * Real.pi / P₂ * z) * Real.cos (2 * Real.pi / P₂ * z),
    integral_sin_mul_cos_period hβ hper]
  ring

theorem inner_shift_roll {G : ℝ → ℝ} {t β : ℝ} {g φ : L2Vec (.channel P₁ P₂)} (hg : g =ᵐ[(Domain.channel P₁ P₂).boxMeasure] shiftField G)
    (hφ : φ =ᵐ[(Domain.channel P₁ P₂).boxMeasure] rollAt β S S₁ t) : inner ℝ g φ = 0 := by
  rw [inner_vec_eq hg hφ]
  have e : ∀ p : Point, shiftField G p 0 * rollAt β S S₁ t p 0 + shiftField G p 1 * rollAt β S S₁ t p 1 + shiftField G p 2 * rollAt β S S₁ t p 2 = 0 := fun p => by
    simp [shiftField, rollAt]
  simp only [e, integral_zero]

/-! ## The production and the skew part -/

section Forms

variable (h₁ : 0 < P₁) (h₂ : 0 < P₂)

/-- The derivative of the base flow. -/
theorem sum_base (f : Vec) (p : Point) : (∑ j, f j * partialD j (couette P₁ P₂ 0).base p) = f 1 := by
  have hbase : (couette P₁ P₂ 0).base = fun p : Point => p.2.1 := rfl
  rw [hbase]
  simp only [partialD_snd_fst, Fin.sum_univ_three, axis]
  simp

theorem prodForm_couette (hF : (couette P₁ P₂ 0).Admissible) (hper : (couette P₁ P₂ 0).domain.IsPeriodic) {f g : L2Vec (.channel P₁ P₂)} {φ ψ : Point → Vec}
    (hf : f =ᵐ[(Domain.channel P₁ P₂).boxMeasure] φ) (hg : g =ᵐ[(Domain.channel P₁ P₂).boxMeasure] ψ) :
    (couette P₁ P₂ 0).prodForm hF hper f g = ∫ p, (φ p 0 * ψ p 1 + ψ p 0 * φ p 1) / 2 ∂(Domain.channel P₁ P₂).boxMeasure := by
  refine (ShearFlow.prodForm_apply _ hF hper f g).trans (integral_congr_ae ?_)
  filter_upwards [hf, hg] with p h1 h2
  change (f p 0 * (∑ j, g p j * partialD j (couette P₁ P₂ 0).base p) + g p 0 * ∑ j, f p j * partialD j (couette P₁ P₂ 0).base p) / 2 = _
  rw [sum_base, sum_base, h1, h2]

theorem skewForm_couette {w φ : Pair (.channel P₁ P₂)} {v ψ : Point → Vec} (hw₁ : w.fst =ᵐ[(Domain.channel P₁ P₂).boxMeasure] v)
    (hw₂ : w.snd =ᵐ[(Domain.channel P₁ P₂).boxMeasure] gradient v) (hφ : φ.fst =ᵐ[(Domain.channel P₁ P₂).boxMeasure] ψ) :
    (couette P₁ P₂ 0).skewForm w φ = ∫ p, (-p.2.1 * (gradient v p (0, 0) * ψ p 0 + gradient v p (0, 1) * ψ p 1 + gradient v p (0, 2) * ψ p 2) -
      (v p 1 * ψ p 0 - v p 0 * ψ p 1) / 2) ∂(Domain.channel P₁ P₂).boxMeasure := by
  refine integral_congr_ae ?_
  filter_upwards [hw₁, hw₂, hφ] with p h1 h2 h3
  change -p.2.1 * (∑ i, w.snd p (0, i) * φ.fst p i) - ((∑ j, w.fst p j * partialD j (couette P₁ P₂ 0).base p) * φ.fst p 0 -
    w.fst p 0 * ∑ j, φ.fst p j * partialD j (couette P₁ P₂ 0).base p) / 2 + 0 * (w.fst p 1 * φ.fst p 0 - w.fst p 0 * φ.fst p 1) = _
  rw [sum_base, sum_base, h1, h2, h3, Fin.sum_univ_three]
  ring

include h₁ h₂

theorem prod_shift (hF : (couette P₁ P₂ 0).Admissible) (hper : (couette P₁ P₂ 0).domain.IsPeriodic) (H : Profile S S₁ S₂) {f g : L2Vec (.channel P₁ P₂)}
    (hu : IsTestField (.channel P₁ P₂) u) (hf : f =ᵐ[(Domain.channel P₁ P₂).boxMeasure] u) (hg : g =ᵐ[(Domain.channel P₁ P₂).boxMeasure] shiftField S) :
    (couette P₁ P₂ 0).prodForm hF hper g f = 0 := by
  have c0 := H.smooth.continuous
  rw [prodForm_couette hF hper hg hf, integral_box_eq h₁ h₂]
  have e : (fun p : Point => (shiftField S p 0 * u p 1 + u p 0 * shiftField S p 1) / 2) = fun p => S p.2.1 / 2 * u p 1 := funext fun p => by simp [shiftField]; ring
  rw [e, meanBox_normal h₁ h₂ hu (c0.div_const 2), mul_zero]

theorem skew_shift (H : Profile S S₁ S₂) {w φ : Pair (.channel P₁ P₂)} (hu : IsTestField (.channel P₁ P₂) u) (hw₁ : w.fst =ᵐ[(Domain.channel P₁ P₂).boxMeasure] u)
    (hw₂ : w.snd =ᵐ[(Domain.channel P₁ P₂).boxMeasure] gradient u) (hφ : φ.fst =ᵐ[(Domain.channel P₁ P₂).boxMeasure] shiftField S) :
    (couette P₁ P₂ 0).skewForm w φ = 0 := by
  have c0 := H.smooth.continuous
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have ca : Continuous fun y : ℝ => -y * S y := continuous_neg.mul c0
  have cb : Continuous fun y : ℝ => S y / 2 := c0.div_const 2
  rw [skewForm_couette hw₁ hw₂ hφ, integral_box_eq h₁ h₂]
  have e : (fun p : Point => -p.2.1 * (gradient u p (0, 0) * shiftField S p 0 + gradient u p (0, 1) * shiftField S p 1 + gradient u p (0, 2) * shiftField S p 2) -
      (u p 1 * shiftField S p 0 - u p 0 * shiftField S p 1) / 2) = fun p => -p.2.1 * S p.2.1 * gradient u p (0, 0) - S p.2.1 / 2 * u p 1 := funext fun p => by
    simp [shiftField]; ring
  have k1 : Continuous fun p : Point => -p.2.1 * S p.2.1 * gradient u p (0, 0) := (ca.comp hy).mul (continuous_grad_cpt hu 0 0)
  have k2 : Continuous fun p : Point => S p.2.1 / 2 * u p 1 := (cb.comp hy).mul (continuous_cpt hu 1)
  rw [e, meanBox_sub k1 k2, meanBox_stream h₁ h₂ hu ca 0, meanBox_normal h₁ h₂ hu cb, sub_zero, mul_zero]

theorem skew_roll (hF : (couette P₁ P₂ 0).Admissible) (hper : (couette P₁ P₂ 0).domain.IsPeriodic) (H : Profile S S₁ S₂) {w φ : Pair (.channel P₁ P₂)}
    (hu : IsTestField (.channel P₁ P₂) u) (hw₁ : w.fst =ᵐ[(Domain.channel P₁ P₂).boxMeasure] u) (hw₂ : w.snd =ᵐ[(Domain.channel P₁ P₂).boxMeasure] gradient u) {t : ℝ}
    (hφ : φ.fst =ᵐ[(Domain.channel P₁ P₂).boxMeasure] rollAt (2 * Real.pi / P₂) S S₁ t) :
    (couette P₁ P₂ 0).skewForm w φ = (couette P₁ P₂ 0).prodForm hF hper w.fst φ.fst := by
  have c0 := H.smooth.continuous
  have c1 := H.smooth₁.continuous
  have ca : Continuous fun y : ℝ => y * S y := continuous_id.mul c0
  have cb : Continuous fun y : ℝ => y * (S₁ y / (2 * Real.pi / P₂)) := continuous_id.mul (c1.div_const _)
  have a1 := continuous_waveC ca cb (continuous_dField hu 0 1) (continuous_dField hu 0 2) (2 * Real.pi / P₂)
  have a2 := continuous_waveS ca cb (continuous_dField hu 0 1) (continuous_dField hu 0 2) (2 * Real.pi / P₂)
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have cw : Continuous fun p : Point => Real.cos (2 * Real.pi / P₂ * p.2.2 - t) := by fun_prop
  have k3 : Continuous fun p : Point => u p 0 * (S p.2.1 * Real.cos (2 * Real.pi / P₂ * p.2.2 - t)) / 2 :=
    ((continuous_cpt hu 0).mul ((c0.comp hy).mul cw)).div_const 2
  obtain ⟨z1, z2⟩ := proj_stream h₁ h₂ hu ca cb
  have hzero := meanBox_combo (P₁ := P₁) (P₂ := P₂) (Real.cos t) (Real.sin t) a1 a2
  change Real.cos t * projC P₁ P₂ (fun y => y * S y) (fun y => y * (S₁ y / (2 * Real.pi / P₂))) (dField 0 u) +
    Real.sin t * projS P₁ P₂ (fun y => y * S y) (fun y => y * (S₁ y / (2 * Real.pi / P₂))) (dField 0 u) = _ at hzero
  rw [z1, z2, mul_zero, mul_zero, add_zero] at hzero
  rw [skewForm_couette hw₁ hw₂ hφ, prodForm_couette hF hper hw₁ hφ, integral_box_eq h₁ h₂, integral_box_eq h₁ h₂]
  congr 1
  have e1 : (fun p : Point => -p.2.1 * (gradient u p (0, 0) * rollAt (2 * Real.pi / P₂) S S₁ t p 0 + gradient u p (0, 1) * rollAt (2 * Real.pi / P₂) S S₁ t p 1 +
      gradient u p (0, 2) * rollAt (2 * Real.pi / P₂) S S₁ t p 2) - (u p 1 * rollAt (2 * Real.pi / P₂) S S₁ t p 0 - u p 0 * rollAt (2 * Real.pi / P₂) S S₁ t p 1) / 2) =
      fun p => u p 0 * (S p.2.1 * Real.cos (2 * Real.pi / P₂ * p.2.2 - t)) / 2 -
        (Real.cos t * (p.2.1 * S p.2.1 * dField 0 u p 1 * Real.cos (2 * Real.pi / P₂ * p.2.2) - p.2.1 * (S₁ p.2.1 / (2 * Real.pi / P₂)) * dField 0 u p 2 * Real.sin (2 * Real.pi / P₂ * p.2.2)) +
        Real.sin t * (p.2.1 * S p.2.1 * dField 0 u p 1 * Real.sin (2 * Real.pi / P₂ * p.2.2) + p.2.1 * (S₁ p.2.1 / (2 * Real.pi / P₂)) * dField 0 u p 2 * Real.cos (2 * Real.pi / P₂ * p.2.2))) := by
    funext p
    rw [← cos_combination]
    simp only [rollAt, dField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e2 : (fun p : Point => (u p 0 * rollAt (2 * Real.pi / P₂) S S₁ t p 1 + rollAt (2 * Real.pi / P₂) S S₁ t p 0 * u p 1) / 2) =
      fun p => u p 0 * (S p.2.1 * Real.cos (2 * Real.pi / P₂ * p.2.2 - t)) / 2 := by
    funext p
    simp only [rollAt, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have k4 := (continuous_const (y := Real.cos t)).mul a1 |>.add ((continuous_const (y := Real.sin t)).mul a2)
  rw [e1, e2]
  refine (meanBox_sub k3 k4).trans ?_
  refine (congrArg₂ (fun x y : ℝ => x - y) rfl (?_ : _ = (0 : ℝ))).trans (sub_zero _)
  exact hzero.symm

end Forms

end ShearStability.Cert
