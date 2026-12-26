-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.FieldModes
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The decrease of the modified energy for a test field

`RollCert.sum_nonneg` for the modes of a test field, with the phase of the roll as a free parameter, and with the exact gradient term of the modified energy in place of its
lower bound.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval ComplexConjugate ContDiff

namespace ShearStability.Cert

open Fourier

/-! ## Two facts on integrals -/

/-- The inequality of Cauchy and Schwarz for real functions. -/
theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) : (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h : ∀ t : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (t * t) + (2 * ∫ x, f x * g x ∂μ) * t + ∫ x, g x ^ 2 ∂μ := by
    intro t
    have h1 : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have h2 : ∫ x, (t * f x + g x) ^ 2 ∂μ = ∫ x, (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2) ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have i1 := hf.const_mul (t ^ 2)
    have i2 := hfg.const_mul (2 * t)
    have i12 : Integrable (fun x => t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) μ := i1.add i2
    rw [h2, integral_add i12 hg, integral_add i1 i2, integral_const_mul, integral_const_mul] at h1
    linarith
  have h3 := discrim_le_zero h
  rw [discrim] at h3
  nlinarith

theorem sq_interval_mul_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ y in (-1 : ℝ)..1, f y * g y) ^ 2 ≤ (∫ y in (-1 : ℝ)..1, f y ^ 2) * ∫ y in (-1 : ℝ)..1, g y ^ 2 := by
  simp only [intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
  exact sq_integral_mul_le ((hf.pow 2).intervalIntegrable (μ := volume) (-1) 1).1 ((hg.pow 2).intervalIntegrable (μ := volume) (-1) 1).1
    ((hf.mul hg).intervalIntegrable (μ := volume) (-1) 1).1

theorem integral_re_eq {f : ℝ → ℂ} (hf : Continuous f) : ∫ y in (-1 : ℝ)..1, (f y).re = (∫ y in (-1 : ℝ)..1, f y).re := by
  have h := Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) (-1) 1)
  simpa only [Complex.reCLM_apply] using h

theorem integral_im_eq {f : ℝ → ℂ} (hf : Continuous f) : ∫ y in (-1 : ℝ)..1, (f y).im = (∫ y in (-1 : ℝ)..1, f y).im := by
  have h := Complex.imCLM.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) (-1) 1)
  simpa only [Complex.imCLM_apply] using h

/-! ## A phase for the spanwise direction -/

theorem norm_zpow_phase {ζ : ℂ} (hζ : ‖ζ‖ = 1) (k : ℤ) : ‖ζ ^ k‖ = 1 := by rw [norm_zpow, hζ, one_zpow]

variable {a₀ β : ℝ} {U V O : ℤ × ℤ → ℝ → ℂ}

/-- The modes of the field moved in the spanwise direction. -/
theorem ModeFamily.phase (X : ModeFamily a₀ β U V O) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ModeFamily a₀ β (fun n y => ζ ^ n.2 * U n y) (fun n y => ζ ^ n.2 * V n y) (fun n y => ζ ^ n.2 * O n y) := by
  have h0 : ∀ n : ℤ × ℤ, ζ ^ (-n).2 = conj (ζ ^ n.2) := fun n => by
    rw [Prod.snd_neg, map_zpow₀, ← Complex.inv_eq_conj hζ, inv_zpow']
  exact {
    mode := fun n => (X.mode n).smul _
    real_u := fun n y => by rw [h0, X.real_u, map_mul]
    real_v := fun n y => by rw [h0, X.real_v, map_mul]
    real_o := fun n y => by rw [h0, X.real_o, map_mul]; ring
    summable := X.summable.congr fun n => by simp only [norm_mul, norm_zpow_phase hζ, one_mul]
    summable_grad := X.summable_grad.congr fun n => by simp only [deriv_const_mul_field, norm_mul, norm_zpow_phase hζ, one_mul] }

theorem modeEnergy_phase {ζ : ℂ} (hζ : ‖ζ‖ = 1) (ν r : ℝ) (W s : ℝ → ℝ) (n : ℤ × ℤ) :
    modeEnergy ν r W s a₀ β (fun n y => ζ ^ n.2 * U n y) (fun n y => ζ ^ n.2 * V n y) (fun n y => ζ ^ n.2 * O n y) n = modeEnergy ν r W s a₀ β U V O n :=
  intervalIntegral.integral_congr fun y _ => dens_smul (norm_zpow_phase hζ _) ν r W s _ _ _ _ _ y

theorem ModeFamily.modeLink_phase (X : ModeFamily a₀ β U V O) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {T B : ℝ → ℝ} (hT : Continuous T) (hB : Continuous B) (n : ℤ × ℤ) :
    modeLink T B (fun n y => ζ ^ n.2 * V n y) (fun n y => ζ ^ n.2 * O n y) n =
      (ζ * ∫ y in (-1 : ℝ)..1, linkC T B (V n) (O n) (V (n + (0, 1))) (O (n + (0, 1))) y).re := by
  have hc := continuous_linkC hT hB (X.mode n).smooth_v.continuous (X.mode n).smooth_o.continuous (X.mode (n + (0, 1))).smooth_v.continuous (X.mode (n + (0, 1))).smooth_o.continuous
  have hc' : Continuous fun y => ζ * linkC T B (V n) (O n) (V (n + (0, 1))) (O (n + (0, 1))) y := continuous_const.mul hc
  rw [← intervalIntegral.integral_const_mul, ← integral_re_eq hc']
  refine intervalIntegral.integral_congr fun y _ => ?_
  have h1 : ζ ^ (n + (0, 1)).2 * conj (ζ ^ n.2) = ζ := by
    have h0 : ζ ≠ 0 := by rw [← norm_ne_zero_iff, hζ]; exact one_ne_zero
    rw [map_zpow₀, ← Complex.inv_eq_conj hζ, inv_zpow, Prod.snd_add, zpow_add₀ h0, zpow_one]
    field_simp
  have h2 := linkC_smul (ζ ^ n.2) (ζ ^ (n + (0, 1)).2) T B (V n) (O n) (V (n + (0, 1))) (O (n + (0, 1))) y
  rw [h1] at h2
  change link T B (fun y => ζ ^ n.2 * V n y) (fun y => ζ ^ n.2 * O n y) (fun y => ζ ^ (n + (0, 1)).2 * V (n + (0, 1)) y) (fun y => ζ ^ (n + (0, 1)).2 * O (n + (0, 1)) y) y = _
  rw [← linkC_re, h2]

/-! ## The gradient term for one mode -/

/-- The profile of the roll and its derivatives. -/
structure RollProfile (V V₁ V₂ V₃ V₄ : ℝ → ℝ) : Prop where
  d₁ : ∀ y, HasDerivAt V (V₁ y) y
  d₂ : ∀ y, HasDerivAt V₁ (V₂ y) y
  d₃ : ∀ y, HasDerivAt V₂ (V₃ y) y
  d₄ : ∀ y, HasDerivAt V₃ (V₄ y) y
  cont : Continuous V₄

/-- The remainder of the gradient term, `Λ` is a guess for the eigenvalue. -/
noncomputable def rollRest (β Λ : ℝ) (V V₂ V₄ : ℝ → ℝ) (y : ℝ) : ℝ := (V₄ y - 2 * β ^ 2 * V₂ y + β ^ 4 * V y + Λ * (V₂ y - β ^ 2 * V y)) / β ^ 2

namespace RollProfile

variable {R R₁ R₂ R₃ R₄ : ℝ → ℝ} (H : RollProfile R R₁ R₂ R₃ R₄)

include H

theorem cont₀ : Continuous R := continuous_iff_continuousAt.2 fun y => (H.d₁ y).continuousAt
theorem cont₁ : Continuous R₁ := continuous_iff_continuousAt.2 fun y => (H.d₂ y).continuousAt
theorem cont₂ : Continuous R₂ := continuous_iff_continuousAt.2 fun y => (H.d₃ y).continuousAt
theorem cont₃ : Continuous R₃ := continuous_iff_continuousAt.2 fun y => (H.d₄ y).continuousAt

theorem continuous_rest (β Λ : ℝ) : Continuous (rollRest β Λ R R₂ R₄) := by
  have h0 := H.cont₀
  have h2 := H.cont₂
  have h4 := H.cont
  unfold rollRest
  fun_prop

/-- Integration by parts: the gradient term is `Λ` times the projection, up to a small remainder. -/
theorem gradient_identity {β : ℝ} (hβ : β ≠ 0) (Λ : ℝ) {u v o : ℝ → ℂ} (h : IsMode 0 β u v o) :
    ∫ y in (-1 : ℝ)..1, ((R₁ y : ℂ) * deriv v y + ((R₂ y / β : ℝ) : ℂ) * deriv o y + (β : ℂ) ^ 2 * ((R y : ℂ) * v y + ((R₁ y / β : ℝ) : ℂ) * o y)) =
      (Λ : ℂ) * (∫ y in (-1 : ℝ)..1, ((R y : ℂ) * v y + ((R₁ y / β : ℝ) : ℂ) * o y)) + ∫ y in (-1 : ℝ)..1, (rollRest β Λ R R₂ R₄ y : ℂ) * v y := by
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  have cv := h.smooth_v.continuous
  have co := h.smooth_o.continuous
  have cv' := h.smooth_v.continuous_deriv le_rfl
  have co' := h.smooth_o.continuous_deriv le_rfl
  have c0 : Continuous fun y => (R y : ℂ) := Complex.continuous_ofReal.comp H.cont₀
  have c1 : Continuous fun y => (R₁ y : ℂ) := Complex.continuous_ofReal.comp H.cont₁
  have c1' : Continuous fun y => ((R₁ y / β : ℝ) : ℂ) := Complex.continuous_ofReal.comp (H.cont₁.div_const β)
  have c2' : Continuous fun y => ((R₂ y / β : ℝ) : ℂ) := Complex.continuous_ofReal.comp (H.cont₂.div_const β)
  have cρ : Continuous fun y => (rollRest β Λ R R₂ R₄ y : ℂ) := Complex.continuous_ofReal.comp (H.continuous_rest β Λ)
  have k1 : Continuous fun y => (R₁ y : ℂ) * deriv v y + ((R₂ y / β : ℝ) : ℂ) * deriv o y + (β : ℂ) ^ 2 * ((R y : ℂ) * v y + ((R₁ y / β : ℝ) : ℂ) * o y) := by fun_prop
  have k2 : Continuous fun y => (Λ : ℂ) * ((R y : ℂ) * v y + ((R₁ y / β : ℝ) : ℂ) * o y) := by fun_prop
  have k3 : Continuous fun y => (rollRest β Λ R R₂ R₄ y : ℂ) * v y := by fun_prop
  have k23 : Continuous fun y => (Λ : ℂ) * ((R y : ℂ) * v y + ((R₁ y / β : ℝ) : ℂ) * o y) + (rollRest β Λ R R₂ R₄ y : ℂ) * v y := k2.add k3
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (k2.intervalIntegrable _ _) (k3.intervalIntegrable _ _), ← sub_eq_zero,
    ← intervalIntegral.integral_sub (k1.intervalIntegrable _ _) (k23.intervalIntegrable _ _)]
  let F : ℝ → ℂ := fun y => (R₂ y : ℂ) / β * o y - (R₃ y : ℂ) / β ^ 2 * v y + 2 * (R₁ y : ℂ) * v y - Λ * (R₁ y : ℂ) / β ^ 2 * v y
  have hF : ∀ y, HasDerivAt F ((R₁ y : ℂ) * deriv v y + ((R₂ y / β : ℝ) : ℂ) * deriv o y + (β : ℂ) ^ 2 * ((R y : ℂ) * v y + ((R₁ y / β : ℝ) : ℂ) * o y) -
      ((Λ : ℂ) * ((R y : ℂ) * v y + ((R₁ y / β : ℝ) : ℂ) * o y) + (rollRest β Λ R R₂ R₄ y : ℂ) * v y)) y := by
    intro y
    have dv := (h.smooth_v.differentiable one_ne_zero y).hasDerivAt
    have do' := (h.smooth_o.differentiable one_ne_zero y).hasDerivAt
    have hd := h.div y
    have r1 := (H.d₂ y).ofReal_comp
    have r2 := (H.d₃ y).ofReal_comp
    have r3 := (H.d₄ y).ofReal_comp
    have total := (((r2.div_const (β : ℂ)).mul do').sub ((r3.div_const ((β : ℂ) ^ 2)).mul dv)).add ((r1.const_mul (2 : ℂ)).mul dv) |>.sub
      (((r1.const_mul (Λ : ℂ)).div_const ((β : ℂ) ^ 2)).mul dv)
    refine total.congr_deriv ?_
    rw [hd]
    simp only [rollRest]
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y) ((k1.sub k23).intervalIntegrable _ _)]
  simp only [F, h.zero_v.at_wall.1, h.zero_v.at_wall.2, h.zero_o.at_wall.1, h.zero_o.at_wall.2]
  ring

end RollProfile

/-! ## The gradient term of a test field -/

variable {P₁ P₂ : ℝ} {u : Point → Vec}

/-- The derivative of a field in the direction `j`. -/
noncomputable def dField (j : Fin 3) (u : Point → Vec) (p : Point) : Vec := WithLp.toLp 2 fun i => gradient u p (j, i)

/-- The mean values of `∇u : ∇φ` for the roll `φ = (0, V cos βz, -Z sin βz)` and the roll moved by a quarter of its period. Here `V₁`, `Z₁` are the derivatives of `V`, `Z`. -/
noncomputable def gradC (P₁ P₂ : ℝ) (V Z V₁ Z₁ : ℝ → ℝ) (u : Point → Vec) : ℝ :=
  projC P₁ P₂ V₁ Z₁ (dField 1 u) - 2 * Real.pi / P₂ * projS P₁ P₂ V Z (dField 2 u)
noncomputable def gradS (P₁ P₂ : ℝ) (V Z V₁ Z₁ : ℝ → ℝ) (u : Point → Vec) : ℝ :=
  projS P₁ P₂ V₁ Z₁ (dField 1 u) + 2 * Real.pi / P₂ * projC P₁ P₂ V Z (dField 2 u)

theorem continuous_dField (hu : IsTestField (.channel P₁ P₂) u) (j i : Fin 3) : Continuous fun p => dField j u p i := continuous_grad_cpt hu j i

theorem cpt_dField (hu : IsTestField (.channel P₁ P₂) u) (j i : Fin 3) : cpt (dField j u) i = fun p => fderiv ℝ (cpt u i) p (axis j) :=
  funext fun p => (fderiv_cpt hu i j p).symm

theorem integral_grad (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) {V Z V₁ Z₁ : ℝ → ℝ} (hV : Continuous V) (hZ : Continuous Z)
    (hV₁ : Continuous V₁) (hZ₁ : Continuous Z₁) :
    ∫ y in (-1 : ℝ)..1, ((V₁ y : ℂ) * deriv (coefV P₁ P₂ u (0, 1)) y + (Z₁ y : ℂ) * deriv (coefO P₁ P₂ u (0, 1)) y +
      ((2 * Real.pi / P₂ : ℝ) : ℂ) ^ 2 * ((V y : ℂ) * coefV P₁ P₂ u (0, 1) y + (Z y : ℂ) * coefO P₁ P₂ u (0, 1) y)) =
      (gradC P₁ P₂ V Z V₁ Z₁ u : ℂ) - Complex.I * (gradS P₁ P₂ V Z V₁ Z₁ u : ℂ) := by
  have b := isBoxField_cpt hu
  have a1 := integral_proj_of_continuous h₂ (P₁ := P₁) (continuous_dField hu 1 1) (continuous_dField hu 1 2) hV₁ hZ₁
  have a2 := integral_proj_of_continuous h₂ (P₁ := P₁) (continuous_dField hu 2 1) (continuous_dField hu 2 2) hV hZ
  have e1 : ∀ y, coefV P₁ P₂ (dField 1 u) (0, 1) y = deriv (coefV P₁ P₂ u (0, 1)) y := fun y => by
    change coeff P₁ P₂ (cpt (dField 1 u) 1) (0, 1) y = deriv (coeff P₁ P₂ (cpt u 1) (0, 1)) y
    rw [cpt_dField hu, deriv_coeff (b 1)]
  have e2 : ∀ y, coefO P₁ P₂ (dField 1 u) (0, 1) y = deriv (coefO P₁ P₂ u (0, 1)) y := fun y => by
    change -Complex.I * coeff P₁ P₂ (cpt (dField 1 u) 2) (0, 1) y = deriv (fun y => -Complex.I * coeff P₁ P₂ (cpt u 2) (0, 1) y) y
    rw [cpt_dField hu, deriv_const_mul_field, deriv_coeff (b 2)]
  have e3 : ∀ y, coefV P₁ P₂ (dField 2 u) (0, 1) y = Complex.I * ((2 * Real.pi / P₂ : ℝ) : ℂ) * coefV P₁ P₂ u (0, 1) y := fun y => by
    change coeff P₁ P₂ (cpt (dField 2 u) 1) (0, 1) y = _ * coeff P₁ P₂ (cpt u 1) (0, 1) y
    rw [cpt_dField hu, coeff_deriv_span h₁ h₂ (b 1)]
    push_cast
    ring
  have e4 : ∀ y, coefO P₁ P₂ (dField 2 u) (0, 1) y = Complex.I * ((2 * Real.pi / P₂ : ℝ) : ℂ) * coefO P₁ P₂ u (0, 1) y := fun y => by
    change -Complex.I * coeff P₁ P₂ (cpt (dField 2 u) 2) (0, 1) y = _ * (-Complex.I * coeff P₁ P₂ (cpt u 2) (0, 1) y)
    rw [cpt_dField hu, coeff_deriv_span h₁ h₂ (b 2)]
    push_cast
    ring
  simp only [e1, e2] at a1
  simp only [e3, e4] at a2
  have m := isMode_coef h₁ h₂ hu (0, 1)
  have cv := m.smooth_v.continuous
  have co := m.smooth_o.continuous
  have cv' := m.smooth_v.continuous_deriv le_rfl
  have co' := m.smooth_o.continuous_deriv le_rfl
  have t0 := Complex.continuous_ofReal.comp hV
  have t1 := Complex.continuous_ofReal.comp hZ
  have t2 := Complex.continuous_ofReal.comp hV₁
  have t3 := Complex.continuous_ofReal.comp hZ₁
  have k1 : Continuous fun y => (V₁ y : ℂ) * deriv (coefV P₁ P₂ u (0, 1)) y + (Z₁ y : ℂ) * deriv (coefO P₁ P₂ u (0, 1)) y := (t2.mul cv').add (t3.mul co')
  have k2 : Continuous fun y => (V y : ℂ) * coefV P₁ P₂ u (0, 1) y + (Z y : ℂ) * coefO P₁ P₂ u (0, 1) y := (t0.mul cv).add (t1.mul co)
  have k3 : Continuous fun y => ((2 * Real.pi / P₂ : ℝ) : ℂ) ^ 2 * ((V y : ℂ) * coefV P₁ P₂ u (0, 1) y + (Z y : ℂ) * coefO P₁ P₂ u (0, 1) y) := continuous_const.mul k2
  rw [intervalIntegral.integral_add (k1.intervalIntegrable _ _) (k3.intervalIntegrable _ _), a1, intervalIntegral.integral_const_mul]
  have a3 : ∫ y in (-1 : ℝ)..1, ((V y : ℂ) * (Complex.I * ((2 * Real.pi / P₂ : ℝ) : ℂ) * coefV P₁ P₂ u (0, 1) y) +
      (Z y : ℂ) * (Complex.I * ((2 * Real.pi / P₂ : ℝ) : ℂ) * coefO P₁ P₂ u (0, 1) y)) =
      Complex.I * ((2 * Real.pi / P₂ : ℝ) : ℂ) * ∫ y in (-1 : ℝ)..1, ((V y : ℂ) * coefV P₁ P₂ u (0, 1) y + (Z y : ℂ) * coefO P₁ P₂ u (0, 1) y) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ => by ring
  rw [a3] at a2
  rw [gradC, gradS]
  set J := ∫ y in (-1 : ℝ)..1, ((V y : ℂ) * coefV P₁ P₂ u (0, 1) y + (Z y : ℂ) * coefO P₁ P₂ u (0, 1) y)
  push_cast
  push_cast at a2
  linear_combination (-Complex.I * (2 * Real.pi / P₂ : ℂ)) * a2 + ((2 * Real.pi / P₂ : ℂ) ^ 2 * J + (2 * Real.pi / P₂ : ℂ) * (projS P₁ P₂ V Z (dField 2 u) : ℂ)) * Complex.I_sq

/-! ## The inequality -/

/-- The number `c + i s` on the unit circle. -/
theorem norm_phase {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : ‖(⟨c, s⟩ : ℂ)‖ = 1 := by
  have : ‖(⟨c, s⟩ : ℂ)‖ ^ 2 = 1 := by rw [norm_sq_eq]; exact h
  nlinarith [norm_nonneg (⟨c, s⟩ : ℂ)]

theorem phase_mul_re (c s x y : ℝ) : ((⟨c, s⟩ : ℂ) * ((x : ℂ) - Complex.I * (y : ℂ))).re = c * x + s * y := by simp
theorem phase_mul_im (c s x y : ℝ) : ((⟨c, s⟩ : ℂ) * ((x : ℂ) - Complex.I * (y : ℂ))).im = s * x - c * y := by simp; ring

variable {R R₁ R₂ R₃ R₄ : ℝ → ℝ}

/-- The product of the projection and the gradient term, from below. -/
theorem RollProfile.product_ge (H : RollProfile R R₁ R₂ R₃ R₄) (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) {c s : ℝ} (_hcs : c ^ 2 + s ^ 2 = 1)
    {Λ η : ℝ} (hΛ : 0 < Λ) (hη : 0 < η) :
    Λ * (1 - η) * (c * projC P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u + s * projS P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u) ^ 2 -
        (∫ y in (-1 : ℝ)..1, rollRest (2 * Real.pi / P₂) Λ R R₂ R₄ y ^ 2) / (4 * Λ * η) * (∫ y in (-1 : ℝ)..1, ((⟨c, s⟩ : ℂ) * coefV P₁ P₂ u (0, 1) y).re ^ 2) ≤
      (c * projC P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u + s * projS P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u) *
        (c * gradC P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) R₁ (fun y => R₂ y / (2 * Real.pi / P₂)) u +
          s * gradS P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) R₁ (fun y => R₂ y / (2 * Real.pi / P₂)) u) := by
  have hβ : 2 * Real.pi / P₂ ≠ 0 := by positivity
  have m0 := isMode_coef h₁ h₂ hu (0, 1)
  have m : IsMode 0 (2 * Real.pi / P₂) (coefU P₁ P₂ u (0, 1)) (coefV P₁ P₂ u (0, 1)) (coefO P₁ P₂ u (0, 1)) := by simpa using m0
  have cZ := H.cont₁.div_const (2 * Real.pi / P₂)
  have cZ₁ := H.cont₂.div_const (2 * Real.pi / P₂)
  have a1 := integral_proj h₂ hu H.cont₀ cZ
  have a2 := integral_grad h₁ h₂ hu H.cont₀ cZ H.cont₁ cZ₁
  have a3 := H.gradient_identity hβ Λ m
  rw [a1] at a3
  rw [a3] at a2
  set ζ : ℂ := ⟨c, s⟩ with hζ
  set x := c * projC P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u + s * projS P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u with hx
  have cρ := H.continuous_rest (2 * Real.pi / P₂) Λ
  have cv := m.smooth_v.continuous
  have k : Continuous fun y => ζ * ((rollRest (2 * Real.pi / P₂) Λ R R₂ R₄ y : ℂ) * coefV P₁ P₂ u (0, 1) y) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp cρ).mul cv)
  have kr : Continuous fun y => (ζ * coefV P₁ P₂ u (0, 1) y).re := Complex.continuous_re.comp (continuous_const.mul cv)
  set e := ∫ y in (-1 : ℝ)..1, rollRest (2 * Real.pi / P₂) Λ R R₂ R₄ y * (ζ * coefV P₁ P₂ u (0, 1) y).re with he
  have b1 : c * gradC P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) R₁ (fun y => R₂ y / (2 * Real.pi / P₂)) u +
      s * gradS P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) R₁ (fun y => R₂ y / (2 * Real.pi / P₂)) u = Λ * x + e := by
    rw [← phase_mul_re, ← a2, ← hζ, mul_add, Complex.add_re, ← intervalIntegral.integral_const_mul, ← integral_re_eq k]
    congr 1
    · rw [show ζ * ((Λ : ℂ) * ((projC P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u : ℂ) - Complex.I * (projS P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u : ℂ))) =
        (Λ : ℂ) * (ζ * ((projC P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u : ℂ) - Complex.I * (projS P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u : ℂ))) by ring,
        Complex.re_ofReal_mul, hζ, phase_mul_re]
    · refine intervalIntegral.integral_congr fun y _ => ?_
      change (ζ * ((rollRest (2 * Real.pi / P₂) Λ R R₂ R₄ y : ℂ) * coefV P₁ P₂ u (0, 1) y)).re = _
      rw [show ζ * ((rollRest (2 * Real.pi / P₂) Λ R R₂ R₄ y : ℂ) * coefV P₁ P₂ u (0, 1) y) = (rollRest (2 * Real.pi / P₂) Λ R R₂ R₄ y : ℂ) * (ζ * coefV P₁ P₂ u (0, 1) y) by ring,
        Complex.re_ofReal_mul]
  have b2 := sq_interval_mul_le cρ kr
  rw [← he] at b2
  rw [b1]
  have hpos : 0 < 4 * Λ * η := by positivity
  have b3 : e ^ 2 / (4 * Λ * η) ≤ (∫ y in (-1 : ℝ)..1, rollRest (2 * Real.pi / P₂) Λ R R₂ R₄ y ^ 2) / (4 * Λ * η) * ∫ y in (-1 : ℝ)..1, (ζ * coefV P₁ P₂ u (0, 1) y).re ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right b2 hpos.le
  have b4 : 0 ≤ Λ * η * x ^ 2 + x * e + e ^ 2 / (4 * Λ * η) := by
    have : Λ * η * x ^ 2 + x * e + e ^ 2 / (4 * Λ * η) = (2 * Λ * η * x + e) ^ 2 / (4 * Λ * η) := by field_simp; ring
    rw [this]
    positivity
  linarith

/-- The square of one coefficient is at most the mean square of the field. -/
theorem integral_coefV_sq_le (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∫ y in (-1 : ℝ)..1, ((⟨c, s⟩ : ℂ) * coefV P₁ P₂ u (0, 1) y).re ^ 2 ≤ meanBox P₁ P₂ fun p => ‖u p‖ ^ 2 := by
  have h := hasSum_energy h₁ h₂ hu 0 (-1) (W := fun _ => 0) (s := fun _ => 0) continuous_const continuous_const
  have h1 := h.summable.le_tsum (0, 1) fun n _ => intervalIntegral.integral_nonneg (by norm_num) fun y _ => by
    simp only [dens]; norm_num; positivity
  rw [h.tsum_eq] at h1
  have m := isMode_coef h₁ h₂ hu (0, 1)
  have cu := m.smooth_u.continuous
  have cv := m.smooth_v.continuous
  have co := m.smooth_o.continuous
  have kr : Continuous fun y => ((⟨c, s⟩ : ℂ) * coefV P₁ P₂ u (0, 1) y).re := Complex.continuous_re.comp (continuous_const.mul cv)
  refine le_trans ?_ (h1.trans (le_of_eq ?_))
  · refine intervalIntegral.integral_mono_on (by norm_num) ((kr.pow 2).intervalIntegrable _ _) ((m.continuous_dens continuous_const continuous_const 0 (-1)).intervalIntegrable _ _)
      fun y _ => ?_
    have h2 : ((⟨c, s⟩ : ℂ) * coefV P₁ P₂ u (0, 1) y).re ^ 2 ≤ ‖coefV P₁ P₂ u (0, 1) y‖ ^ 2 := by
      have h3 := Complex.abs_re_le_norm ((⟨c, s⟩ : ℂ) * coefV P₁ P₂ u (0, 1) y)
      rw [norm_mul, norm_phase hcs, one_mul] at h3
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have h4 : 0 ≤ ‖coefU P₁ P₂ u (0, 1) y‖ ^ 2 := by positivity
    have h5 : 0 ≤ ‖coefO P₁ P₂ u (0, 1) y‖ ^ 2 := by positivity
    have h6 : dens 0 (-1) (fun _ => 0) (fun _ => 0) (2 * Real.pi / P₁ * ((0, 1) : ℤ × ℤ).1) (2 * Real.pi / P₂ * ((0, 1) : ℤ × ℤ).2) (coefU P₁ P₂ u (0, 1)) (coefV P₁ P₂ u (0, 1))
        (coefO P₁ P₂ u (0, 1)) y = ‖coefU P₁ P₂ u (0, 1) y‖ ^ 2 + ‖coefV P₁ P₂ u (0, 1) y‖ ^ 2 + ‖coefO P₁ P₂ u (0, 1) y‖ ^ 2 := by
      simp only [dens]
      ring
    rw [h6]
    linarith
  · congr 1
    funext p
    ring

/-- **The decrease of the modified energy for a test field**, with a free phase `(c, s)` of the roll and a free amplitude `A'`. -/
theorem RollCert.field_nonneg {ν r A K κ q κ₁ Λ η : ℝ} {T B σ : ℝ → ℝ} (H : RollProfile R R₁ R₂ R₃ R₄) (h₁ : 0 < P₁) (h₂ : 0 < P₂)
    (C : RollCert (2 * Real.pi / P₁) (2 * Real.pi / P₂) ν r A K κ q R (fun y => R₁ y / (2 * Real.pi / P₂)) T B σ) (hu : IsTestField (.channel P₁ P₂) u)
    (hΛ : 0 < Λ) (hη : 0 < η) (hκ₁ : 0 ≤ κ₁) (hK : 2 * K ≤ κ₁ * ν * (Λ * (1 - η)))
    (hq : κ₁ * ν * ((∫ y in (-1 : ℝ)..1, rollRest (2 * Real.pi / P₂) Λ R R₂ R₄ y ^ 2) / (4 * Λ * η)) ≤ 2 * q)
    {c s A' : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (h0 : 0 ≤ A') (h1 : A' ≤ A) :
    0 ≤ (meanBox P₁ P₂ fun p => ν * ‖gradient u p‖ ^ 2 + u p 0 * u p 1 - r * ‖u p‖ ^ 2) +
      κ₁ * ν * ((c * projC P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u + s * projS P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u) *
        (c * gradC P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) R₁ (fun y => R₂ y / (2 * Real.pi / P₂)) u +
          s * gradS P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) R₁ (fun y => R₂ y / (2 * Real.pi / P₂)) u)) +
      2 * κ * (s * projC P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u - c * projS P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u) ^ 2 -
      A' * (c * couplingC P₁ P₂ T B u + s * couplingS P₁ P₂ T B u) := by
  have hζ := norm_phase hcs
  have X := modeFamily h₁ h₂ hu
  have key := C.sum_nonneg (X.phase hζ) h0 h1
  have m := isMode_coef h₁ h₂ hu (0, 1)
  have cv := m.smooth_v.continuous
  have co := m.smooth_o.continuous
  -- the energy
  have e1 : ∑' n, modeEnergy ν r (fun _ => 1) (fun _ => 0) (2 * Real.pi / P₁) (2 * Real.pi / P₂) (fun n y => (⟨c, s⟩ : ℂ) ^ n.2 * coefU P₁ P₂ u n y)
      (fun n y => (⟨c, s⟩ : ℂ) ^ n.2 * coefV P₁ P₂ u n y) (fun n y => (⟨c, s⟩ : ℂ) ^ n.2 * coefO P₁ P₂ u n y) n =
      meanBox P₁ P₂ fun p => ν * ‖gradient u p‖ ^ 2 + u p 0 * u p 1 - r * ‖u p‖ ^ 2 := by
    simp only [modeEnergy_phase hζ]
    rw [(hasSum_energy h₁ h₂ hu ν r (W := fun _ => 1) (s := fun _ => 0) continuous_const continuous_const).tsum_eq]
    congr 1
    funext p
    ring
  -- the coupling
  have e2 : ∑' n, modeLink T B (fun n y => (⟨c, s⟩ : ℂ) ^ n.2 * coefV P₁ P₂ u n y) (fun n y => (⟨c, s⟩ : ℂ) ^ n.2 * coefO P₁ P₂ u n y) n =
      c * couplingC P₁ P₂ T B u + s * couplingS P₁ P₂ T B u := by
    simp only [X.modeLink_phase hζ C.cont_T C.cont_B]
    have h2 := Complex.hasSum_re ((hasSum_link h₁ h₂ hu C.cont_T C.cont_B).mul_left (⟨c, s⟩ : ℂ))
    rw [h2.tsum_eq, phase_mul_re]
  -- the projections
  have a1 := integral_proj h₂ hu C.cont_P C.cont_Z
  have k : Continuous fun y => (R y : ℂ) * coefV P₁ P₂ u (0, 1) y + ((R₁ y / (2 * Real.pi / P₂) : ℝ) : ℂ) * coefO P₁ P₂ u (0, 1) y :=
    ((Complex.continuous_ofReal.comp C.cont_P).mul cv).add ((Complex.continuous_ofReal.comp C.cont_Z).mul co)
  have k' : Continuous fun y => (⟨c, s⟩ : ℂ) * ((R y : ℂ) * coefV P₁ P₂ u (0, 1) y + ((R₁ y / (2 * Real.pi / P₂) : ℝ) : ℂ) * coefO P₁ P₂ u (0, 1) y) := continuous_const.mul k
  have e3 : ∫ y in (-1 : ℝ)..1, (R y * ((⟨c, s⟩ : ℂ) ^ ((0, 1) : ℤ × ℤ).2 * coefV P₁ P₂ u (0, 1) y).re +
      R₁ y / (2 * Real.pi / P₂) * ((⟨c, s⟩ : ℂ) ^ ((0, 1) : ℤ × ℤ).2 * coefO P₁ P₂ u (0, 1) y).re) =
      c * projC P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u + s * projS P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u := by
    rw [← phase_mul_re, ← a1, ← intervalIntegral.integral_const_mul, ← integral_re_eq k']
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [zpow_one, mul_add, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have e4 : ∫ y in (-1 : ℝ)..1, (R y * ((⟨c, s⟩ : ℂ) ^ ((0, 1) : ℤ × ℤ).2 * coefV P₁ P₂ u (0, 1) y).im +
      R₁ y / (2 * Real.pi / P₂) * ((⟨c, s⟩ : ℂ) ^ ((0, 1) : ℤ × ℤ).2 * coefO P₁ P₂ u (0, 1) y).im) =
      s * projC P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u - c * projS P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u := by
    rw [← phase_mul_im, ← a1, ← intervalIntegral.integral_const_mul, ← integral_im_eq k']
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [zpow_one, mul_add, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [e1, e2, e3, e4] at key
  simp only [zpow_one] at key
  have b1 := mul_le_mul_of_nonneg_left (H.product_ge h₁ h₂ hu hcs hΛ hη) (mul_nonneg hκ₁ C.nonneg_ν)
  set x := c * projC P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u + s * projS P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u
  have hI : 0 ≤ ∫ y in (-1 : ℝ)..1, ((⟨c, s⟩ : ℂ) * coefV P₁ P₂ u (0, 1) y).re ^ 2 := intervalIntegral.integral_nonneg (by norm_num) fun y _ => sq_nonneg _
  have b2 := mul_le_mul_of_nonneg_right hq hI
  have b3 := mul_le_mul_of_nonneg_right hK (sq_nonneg x)
  linarith

end ShearStability.Cert
