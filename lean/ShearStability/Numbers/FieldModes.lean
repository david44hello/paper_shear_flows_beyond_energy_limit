-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Fourier
public import ShearStability.Numbers.RollSum
public import ShearStability.Concrete.TestPairs
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The modes of a test field

The Fourier coefficients of a test field form a family of modes. Mean values over the box are sums over the modes.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval ComplexConjugate ContDiff

namespace ShearStability.Cert

open Fourier

/-- A component of a field as a complex function. -/
noncomputable def cpt (u : Point → Vec) (i : Fin 3) (p : Point) : ℂ := ((u p i : ℝ) : ℂ)

/-- The coefficients of the three components; the third one is multiplied by `-i`. -/
noncomputable def coefU (P₁ P₂ : ℝ) (u : Point → Vec) (n : ℤ × ℤ) (y : ℝ) : ℂ := coeff P₁ P₂ (cpt u 0) n y
noncomputable def coefV (P₁ P₂ : ℝ) (u : Point → Vec) (n : ℤ × ℤ) (y : ℝ) : ℂ := coeff P₁ P₂ (cpt u 1) n y
noncomputable def coefO (P₁ P₂ : ℝ) (u : Point → Vec) (n : ℤ × ℤ) (y : ℝ) : ℂ := -Complex.I * coeff P₁ P₂ (cpt u 2) n y

/-- The mean value over the periods, integrated over the height. -/
noncomputable def meanBox (P₁ P₂ : ℝ) (f : Point → ℝ) : ℝ := (P₁ * P₂)⁻¹ * ∫ p in (Domain.channel P₁ P₂).cell, f p

variable {P₁ P₂ : ℝ} {u : Point → Vec}

theorem isBoxField_cpt (hu : IsTestField (.channel P₁ P₂) u) (i : Fin 3) : IsBoxField P₁ P₂ (cpt u i) where
  smooth := Complex.ofRealCLM.contDiff.comp ((contDiff_piLp 2).1 hu.smooth i)
  period₁ p := by simp only [cpt, hu.repeats.1 p]
  period₂ p := by simp only [cpt, hu.repeats.2 p]
  zero_near_walls := by
    obtain ⟨ρ, hρ, h⟩ := hu.zero_near_walls
    exact ⟨ρ, hρ, fun p hp => by simp [cpt, h p hp]⟩

theorem fderiv_cpt (hu : IsTestField (.channel P₁ P₂) u) (i j : Fin 3) (p : Point) : fderiv ℝ (cpt u i) p (axis j) = ((gradient u p (j, i) : ℝ) : ℂ) := by
  have h1 : DifferentiableAt ℝ (fun x => u x i) p := (((contDiff_piLp 2).1 hu.smooth i).differentiable (by simp)) p
  have h2 : HasFDerivAt (cpt u i) (Complex.ofRealCLM.comp (fderiv ℝ (fun x => u x i) p)) p := Complex.ofRealCLM.hasFDerivAt.comp p h1.hasFDerivAt
  rw [h2.fderiv]
  rfl

private theorem contDiff_one_coeff {f : Point → ℂ} (hf : IsBoxField P₁ P₂ f) (n : ℤ × ℤ) : ContDiff ℝ 1 (coeff P₁ P₂ f n) := (contDiff_coeff hf n).of_le (by simp)

private theorem zero_coeff {f : Point → ℂ} (hf : IsBoxField P₁ P₂ f) (n : ℤ × ℤ) : ZeroNearWalls (coeff P₁ P₂ f n) := by
  obtain ⟨ρ, hρ, h⟩ := hf.zero_near_walls
  exact ⟨ρ, hρ, fun y hy => coeff_eq_zero (fun p hp => h p (by rw [hp]; exact hy)) n⟩

theorem isMode_coef (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) (n : ℤ × ℤ) :
    IsMode (2 * Real.pi / P₁ * n.1) (2 * Real.pi / P₂ * n.2) (coefU P₁ P₂ u n) (coefV P₁ P₂ u n) (coefO P₁ P₂ u n) where
  smooth_u := contDiff_one_coeff (isBoxField_cpt hu 0) n
  smooth_v := contDiff_one_coeff (isBoxField_cpt hu 1) n
  smooth_o := contDiff_const.mul (contDiff_one_coeff (isBoxField_cpt hu 2) n)
  zero_u := zero_coeff (isBoxField_cpt hu 0) n
  zero_v := zero_coeff (isBoxField_cpt hu 1) n
  zero_o := (zero_coeff (isBoxField_cpt hu 2) n).map (mul_zero _)
  div y := by
    have c0 := ((isBoxField_cpt hu 0).deriv 0).smooth.continuous
    have c2 := ((isBoxField_cpt hu 2).deriv 2).smooth.continuous
    have e : (fun p => fderiv ℝ (cpt u 1) p (axis 1)) = fun p => -1 * (fderiv ℝ (cpt u 0) p (axis 0) + fderiv ℝ (cpt u 2) p (axis 2)) := by
      funext p
      have h := hu.divergence_eq_zero p
      rw [divergence_eq_sum_gradient, Fin.sum_univ_three] at h
      rw [fderiv_cpt hu, fderiv_cpt hu, fderiv_cpt hu]
      have h' := congrArg (fun x : ℝ => (x : ℂ)) h
      push_cast at h'
      linear_combination h'
    change deriv (coeff P₁ P₂ (cpt u 1) n) y = _
    rw [deriv_coeff (isBoxField_cpt hu 1), e, coeff_const_mul, coeff_add c0 c2, coeff_deriv_stream h₁ h₂ (isBoxField_cpt hu 0),
      coeff_deriv_span h₁ h₂ (isBoxField_cpt hu 2), coefU, coefO]
    push_cast
    linear_combination (-(2 * Real.pi / P₂ * n.2 * coeff P₁ P₂ (cpt u 2) n y : ℂ) * 0)

/-! ## Sums over the modes -/

/-- The real part of a weighted product of two coefficients. -/
private theorem hasSum_re (h₁ : 0 < P₁) (h₂ : 0 < P₂) {f g : Point → ℝ} (hf : IsBoxField P₁ P₂ fun p => (f p : ℂ)) (hg : IsBoxField P₁ P₂ fun p => (g p : ℂ))
    {w : ℝ → ℝ} (hw : Continuous w) : HasSum (fun n => ∫ y in (-1 : ℝ)..1, w y * (coeff P₁ P₂ (fun p => (f p : ℂ)) n y * conj (coeff P₁ P₂ (fun p => (g p : ℂ)) n y)).re)
      (meanBox P₁ P₂ fun p => w p.2.1 * (f p * g p)) := by
  have h := Complex.hasSum_re (hasSum_coeff h₁ h₂ hf hg hw)
  have e1 : (((P₁ * P₂)⁻¹ : ℝ) * ∫ p in (Domain.channel P₁ P₂).cell, (w p.2.1 : ℂ) * ((f p : ℂ) * conj (g p : ℂ)) : ℂ).re = meanBox P₁ P₂ fun p => w p.2.1 * (f p * g p) := by
    have e2 : ∀ p : Point, (w p.2.1 : ℂ) * ((f p : ℂ) * conj (g p : ℂ)) = ((w p.2.1 * (f p * g p) : ℝ) : ℂ) := fun p => by rw [Complex.conj_ofReal]; push_cast; ring
    simp only [e2, integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, meanBox]
  rw [e1] at h
  refine h.congr_fun fun n => ?_
  have hc := (contDiff_one_coeff hf n).continuous
  have hc' := (contDiff_one_coeff hg n).continuous
  have hcont : Continuous fun y => (w y : ℂ) * (coeff P₁ P₂ (fun p => (f p : ℂ)) n y * conj (coeff P₁ P₂ (fun p => (g p : ℂ)) n y)) :=
    (Complex.continuous_ofReal.comp hw).mul (hc.mul (Complex.continuous_conj.comp hc'))
  have e3 := Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) (-1) 1)
  simp only [Complex.reCLM_apply] at e3
  rw [← e3]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [Complex.re_ofReal_mul]

/-! ### Mean values of continuous functions -/

private theorem integrableOn_cell {E : Type*} [NormedAddCommGroup E] {f : Point → E} (hf : Continuous f) : IntegrableOn f (Domain.channel P₁ P₂).cell := by
  obtain ⟨K, hK, hsub⟩ := (Domain.channel P₁ P₂).exists_isCompact_cell_subset trivial
  exact (hf.continuousOn.integrableOn_compact hK).mono_set hsub

theorem meanBox_add {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) :
    meanBox P₁ P₂ (fun p => f p + g p) = meanBox P₁ P₂ f + meanBox P₁ P₂ g := by
  rw [meanBox, integral_add (integrableOn_cell hf) (integrableOn_cell hg), mul_add]; rfl

theorem meanBox_sub {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) :
    meanBox P₁ P₂ (fun p => f p - g p) = meanBox P₁ P₂ f - meanBox P₁ P₂ g := by
  rw [meanBox, integral_sub (integrableOn_cell hf) (integrableOn_cell hg), mul_sub]; rfl

theorem meanBox_const_mul (c : ℝ) (f : Point → ℝ) : meanBox P₁ P₂ (fun p => c * f p) = c * meanBox P₁ P₂ f := by
  rw [meanBox, integral_const_mul, meanBox]; ring

theorem meanBox_nonneg (h₁ : 0 < P₁) (h₂ : 0 < P₂) {f : Point → ℝ} (hf : ∀ p, 0 ≤ f p) : 0 ≤ meanBox P₁ P₂ f :=
  mul_nonneg (by positivity) (integral_nonneg hf)

/-! ### The energy -/

private theorem re_mul_conj (z : ℂ) : (z * conj z).re = ‖z‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem hasSum_sq_cpt (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) (i : Fin 3) {w : ℝ → ℝ} (hw : Continuous w) :
    HasSum (fun n => ∫ y in (-1 : ℝ)..1, w y * ‖coeff P₁ P₂ (cpt u i) n y‖ ^ 2) (meanBox P₁ P₂ fun p => w p.2.1 * (u p i * u p i)) := by
  have h := hasSum_re h₁ h₂ (f := fun p => u p i) (g := fun p => u p i) (isBoxField_cpt hu i) (isBoxField_cpt hu i) hw
  simp only [re_mul_conj] at h
  exact h

private theorem hasSum_sq_grad (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) (j i : Fin 3) :
    HasSum (fun n => ∫ y in (-1 : ℝ)..1, ‖coeff P₁ P₂ (fun p => fderiv ℝ (cpt u i) p (axis j)) n y‖ ^ 2) (meanBox P₁ P₂ fun p => gradient u p (j, i) ^ 2) := by
  have e : (fun p => fderiv ℝ (cpt u i) p (axis j)) = fun p => ((gradient u p (j, i) : ℝ) : ℂ) := funext (fderiv_cpt hu i j)
  have hb : IsBoxField P₁ P₂ fun p => ((gradient u p (j, i) : ℝ) : ℂ) := e ▸ (isBoxField_cpt hu i).deriv j
  have h := hasSum_re h₁ h₂ hb hb (w := fun _ => 1) continuous_const
  simp only [re_mul_conj, one_mul, ← pow_two] at h
  rw [e]
  exact h

theorem continuous_cpt (hu : IsTestField (.channel P₁ P₂) u) (i : Fin 3) : Continuous fun p => u p i := ((contDiff_piLp 2).1 hu.smooth i).continuous

theorem continuous_grad_cpt (hu : IsTestField (.channel P₁ P₂) u) (j i : Fin 3) : Continuous fun p => gradient u p (j, i) :=
  (((contDiff_piLp 2).1 hu.smooth i).continuous_fderiv (by simp)).clm_apply continuous_const

theorem norm_sq_field (u : Point → Vec) (p : Point) : ‖u p‖ ^ 2 = u p 0 ^ 2 + u p 1 ^ 2 + u p 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem norm_sq_grad (u : Point → Vec) (p : Point) : ‖gradient u p‖ ^ 2 = ∑ j, ∑ i, gradient u p (j, i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]

theorem continuous_field (hu : IsTestField (.channel P₁ P₂) u) : Continuous u := hu.smooth.continuous

theorem continuous_norm_grad (hu : IsTestField (.channel P₁ P₂) u) : Continuous fun p => ‖gradient u p‖ ^ 2 := by
  simp only [norm_sq_grad]
  exact continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun i _ => (continuous_grad_cpt hu j i).pow 2

theorem meanBox_sum {ι : Type*} (t : Finset ι) {f : ι → Point → ℝ} (hf : ∀ i, Continuous (f i)) :
    meanBox P₁ P₂ (fun p => ∑ i ∈ t, f i p) = ∑ i ∈ t, meanBox P₁ P₂ (f i) := by
  rw [meanBox, integral_finset_sum _ fun i _ => integrableOn_cell (hf i), Finset.mul_sum]
  rfl

private theorem energy_mean (hu : IsTestField (.channel P₁ P₂) u) (ν r : ℝ) {W s : ℝ → ℝ} (hW : Continuous W) (hs : Continuous s) :
    (meanBox P₁ P₂ fun p => ν * ‖gradient u p‖ ^ 2 + W p.2.1 * (u p 0 * u p 1) - r * ‖u p‖ ^ 2 - s p.2.1 * (u p 1 ^ 2 + u p 2 ^ 2)) =
      ν * (∑ ji : Fin 3 × Fin 3, meanBox P₁ P₂ fun p => gradient u p (ji.1, ji.2) ^ 2) + (meanBox P₁ P₂ fun p => W p.2.1 * (u p 0 * u p 1)) -
        r * (∑ i : Fin 3, meanBox P₁ P₂ fun p => 1 * (u p i * u p i)) -
        ((meanBox P₁ P₂ fun p => s p.2.1 * (u p 1 * u p 1)) + meanBox P₁ P₂ fun p => s p.2.1 * (u p 2 * u p 2)) := by
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have hW' : Continuous fun p : Point => W p.2.1 := hW.comp hy
  have hs' : Continuous fun p : Point => s p.2.1 := hs.comp hy
  have k := fun i => continuous_cpt hu i
  have a1 : Continuous fun p => ν * ‖gradient u p‖ ^ 2 := continuous_const.mul (continuous_norm_grad hu)
  have a2 : Continuous fun p : Point => W p.2.1 * (u p 0 * u p 1) := hW'.mul ((k 0).mul (k 1))
  have a3 : Continuous fun p => r * ‖u p‖ ^ 2 := continuous_const.mul ((continuous_field hu).norm.pow 2)
  have b1 : Continuous fun p : Point => s p.2.1 * (u p 1 * u p 1) := hs'.mul ((k 1).mul (k 1))
  have b2 : Continuous fun p : Point => s p.2.1 * (u p 2 * u p 2) := hs'.mul ((k 2).mul (k 2))
  have a4 : Continuous fun p : Point => s p.2.1 * (u p 1 ^ 2 + u p 2 ^ 2) := hs'.mul (((k 1).pow 2).add ((k 2).pow 2))
  have d1 : ∀ ji : Fin 3 × Fin 3, Continuous fun p => gradient u p (ji.1, ji.2) ^ 2 := fun ji => (continuous_grad_cpt hu ji.1 ji.2).pow 2
  have d2 : ∀ i : Fin 3, Continuous fun p => 1 * (u p i * u p i) := fun i => continuous_const.mul ((k i).mul (k i))
  have a12 : Continuous fun p => ν * ‖gradient u p‖ ^ 2 + W p.2.1 * (u p 0 * u p 1) := a1.add a2
  have a123 : Continuous fun p => ν * ‖gradient u p‖ ^ 2 + W p.2.1 * (u p 0 * u p 1) - r * ‖u p‖ ^ 2 := a12.sub a3
  rw [meanBox_sub a123 a4, meanBox_sub a12 a3, meanBox_add a1 a2, meanBox_const_mul, meanBox_const_mul, ← meanBox_add b1 b2,
    ← meanBox_sum _ d1, ← meanBox_sum _ d2]
  have e1 : (fun p => ‖gradient u p‖ ^ 2) = fun p => ∑ ji : Fin 3 × Fin 3, gradient u p (ji.1, ji.2) ^ 2 := funext fun p => EuclideanSpace.real_norm_sq_eq _
  have e2 : (fun p => ‖u p‖ ^ 2) = fun p => ∑ i : Fin 3, 1 * (u p i * u p i) := funext fun p => by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : (fun p : Point => s p.2.1 * (u p 1 ^ 2 + u p 2 ^ 2)) = fun p => s p.2.1 * (u p 1 * u p 1) + s p.2.1 * (u p 2 * u p 2) := funext fun p => by ring
  rw [e1, e2, e3]

private theorem energy_mode (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) (ν r : ℝ) {W s : ℝ → ℝ} (hW : Continuous W) (hs : Continuous s)
    (n : ℤ × ℤ) : modeEnergy ν r W s (2 * Real.pi / P₁) (2 * Real.pi / P₂) (coefU P₁ P₂ u) (coefV P₁ P₂ u) (coefO P₁ P₂ u) n =
      ν * (∑ ji : Fin 3 × Fin 3, ∫ y in (-1 : ℝ)..1, ‖coeff P₁ P₂ (fun p => fderiv ℝ (cpt u ji.2) p (axis ji.1)) n y‖ ^ 2) +
        (∫ y in (-1 : ℝ)..1, W y * (coeff P₁ P₂ (fun p => ((u p 0 : ℝ) : ℂ)) n y * conj (coeff P₁ P₂ (fun p => ((u p 1 : ℝ) : ℂ)) n y)).re) -
        r * (∑ i : Fin 3, ∫ y in (-1 : ℝ)..1, 1 * ‖coeff P₁ P₂ (cpt u i) n y‖ ^ 2) -
        ((∫ y in (-1 : ℝ)..1, s y * ‖coeff P₁ P₂ (cpt u 1) n y‖ ^ 2) + ∫ y in (-1 : ℝ)..1, s y * ‖coeff P₁ P₂ (cpt u 2) n y‖ ^ 2) := by
  have d := fun i => contDiff_one_coeff (isBoxField_cpt hu i) n
  have cc := fun i => (d i).continuous
  have cd := fun i => (d i).continuous_deriv le_rfl
  have g0 : ∀ i y, ‖coeff P₁ P₂ (fun p => fderiv ℝ (cpt u i) p (axis 0)) n y‖ ^ 2 = (2 * Real.pi / P₁ * n.1) ^ 2 * ‖coeff P₁ P₂ (cpt u i) n y‖ ^ 2 := fun i y => by
    rw [coeff_deriv_stream h₁ h₂ (isBoxField_cpt hu i), norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have g1 : ∀ i y, ‖coeff P₁ P₂ (fun p => fderiv ℝ (cpt u i) p (axis 1)) n y‖ ^ 2 = ‖deriv (coeff P₁ P₂ (cpt u i) n) y‖ ^ 2 := fun i y => by
    rw [deriv_coeff (isBoxField_cpt hu i)]
  have g2 : ∀ i y, ‖coeff P₁ P₂ (fun p => fderiv ℝ (cpt u i) p (axis 2)) n y‖ ^ 2 = (2 * Real.pi / P₂ * n.2) ^ 2 * ‖coeff P₁ P₂ (cpt u i) n y‖ ^ 2 := fun i y => by
    rw [coeff_deriv_span h₁ h₂ (isBoxField_cpt hu i), norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have o1 : ∀ y, ‖coefO P₁ P₂ u n y‖ ^ 2 = ‖coeff P₁ P₂ (cpt u 2) n y‖ ^ 2 := fun y => by
    rw [coefO, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have o2 : ∀ y, ‖deriv (coefO P₁ P₂ u n) y‖ ^ 2 = ‖deriv (coeff P₁ P₂ (cpt u 2) n) y‖ ^ 2 := fun y => by
    change ‖deriv (fun y => -Complex.I * coeff P₁ P₂ (cpt u 2) n y) y‖ ^ 2 = _
    rw [deriv_const_mul_field, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have c0 := cc 0; have c1 := cc 1; have c2 := cc 2
  have d0 := cd 0; have d1 := cd 1; have d2 := cd 2
  have hre : Continuous fun y => (coeff P₁ P₂ (cpt u 0) n y * conj (coeff P₁ P₂ (cpt u 1) n y)).re := Complex.continuous_re.comp (c0.mul (Complex.continuous_conj.comp c1))
  have II : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume (-1) 1 := fun hf => hf.intervalIntegrable _ _
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, g0, g1, g2, one_mul, intervalIntegral.integral_const_mul]
  have e : ∀ y, dens ν r W s (2 * Real.pi / P₁ * n.1) (2 * Real.pi / P₂ * n.2) (coefU P₁ P₂ u n) (coefV P₁ P₂ u n) (coefO P₁ P₂ u n) y =
      ν * ‖deriv (coeff P₁ P₂ (cpt u 0) n) y‖ ^ 2 + ν * ‖deriv (coeff P₁ P₂ (cpt u 1) n) y‖ ^ 2 + ν * ‖deriv (coeff P₁ P₂ (cpt u 2) n) y‖ ^ 2 +
      (ν * ((2 * Real.pi / P₁ * n.1) ^ 2 + (2 * Real.pi / P₂ * n.2) ^ 2) - r) * ‖coeff P₁ P₂ (cpt u 0) n y‖ ^ 2 +
      (ν * ((2 * Real.pi / P₁ * n.1) ^ 2 + (2 * Real.pi / P₂ * n.2) ^ 2) - r) * ‖coeff P₁ P₂ (cpt u 1) n y‖ ^ 2 +
      (ν * ((2 * Real.pi / P₁ * n.1) ^ 2 + (2 * Real.pi / P₂ * n.2) ^ 2) - r) * ‖coeff P₁ P₂ (cpt u 2) n y‖ ^ 2 +
      W y * (coeff P₁ P₂ (cpt u 0) n y * conj (coeff P₁ P₂ (cpt u 1) n y)).re - s y * ‖coeff P₁ P₂ (cpt u 1) n y‖ ^ 2 - s y * ‖coeff P₁ P₂ (cpt u 2) n y‖ ^ 2 := by
    intro y
    rw [dens, o1, o2]
    change ν * (‖deriv (coeff P₁ P₂ (cpt u 0) n) y‖ ^ 2 + ‖deriv (coeff P₁ P₂ (cpt u 1) n) y‖ ^ 2 + _ + _ * (‖coeff P₁ P₂ (cpt u 0) n y‖ ^ 2 +
      ‖coeff P₁ P₂ (cpt u 1) n y‖ ^ 2 + _)) + W y * (coeff P₁ P₂ (cpt u 0) n y * conj (coeff P₁ P₂ (cpt u 1) n y)).re -
      r * (‖coeff P₁ P₂ (cpt u 0) n y‖ ^ 2 + ‖coeff P₁ P₂ (cpt u 1) n y‖ ^ 2 + _) - s y * (‖coeff P₁ P₂ (cpt u 1) n y‖ ^ 2 + _) = _
    ring
  rw [modeEnergy]
  simp only [e]
  rw [intervalIntegral.integral_sub (II (by fun_prop)) (II (by fun_prop)), intervalIntegral.integral_sub (II (by fun_prop)) (II (by fun_prop)),
    intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)), intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)),
    intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)), intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)),
    intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)), intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop))]
  simp only [intervalIntegral.integral_const_mul]
  change _ = _ + (∫ y in (-1 : ℝ)..1, W y * (coeff P₁ P₂ (cpt u 0) n y * conj (coeff P₁ P₂ (cpt u 1) n y)).re) - _ - _
  ring

/-- **The energy of a test field is the sum of the energies of its modes.** -/
theorem hasSum_energy (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) (ν r : ℝ) {W s : ℝ → ℝ} (hW : Continuous W) (hs : Continuous s) :
    HasSum (modeEnergy ν r W s (2 * Real.pi / P₁) (2 * Real.pi / P₂) (coefU P₁ P₂ u) (coefV P₁ P₂ u) (coefO P₁ P₂ u))
      (meanBox P₁ P₂ fun p => ν * ‖gradient u p‖ ^ 2 + W p.2.1 * (u p 0 * u p 1) - r * ‖u p‖ ^ 2 - s p.2.1 * (u p 1 ^ 2 + u p 2 ^ 2)) := by
  have G := hasSum_sum (s := Finset.univ) fun (ji : Fin 3 × Fin 3) _ => hasSum_sq_grad h₁ h₂ hu ji.1 ji.2
  have H := hasSum_re h₁ h₂ (f := fun p => u p 0) (g := fun p => u p 1) (isBoxField_cpt hu 0) (isBoxField_cpt hu 1) hW
  have R := hasSum_sum (s := Finset.univ) fun (i : Fin 3) _ => hasSum_sq_cpt h₁ h₂ hu i (w := fun _ => 1) continuous_const
  have S := (hasSum_sq_cpt h₁ h₂ hu 1 hs).add (hasSum_sq_cpt h₁ h₂ hu 2 hs)
  have total := (((G.mul_left ν).add H).sub (R.mul_left r)).sub S
  convert total using 1
  · exact funext fun n => energy_mode h₁ h₂ hu ν r hW hs n
  · exact energy_mean hu ν r hW hs

/-- **The coefficients of a test field are a family of modes.** -/
theorem modeFamily (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) :
    ModeFamily (2 * Real.pi / P₁) (2 * Real.pi / P₂) (coefU P₁ P₂ u) (coefV P₁ P₂ u) (coefO P₁ P₂ u) where
  mode := isMode_coef h₁ h₂ hu
  real_u n y := coeff_neg (fun p => Complex.conj_ofReal _) n y
  real_v n y := coeff_neg (fun p => Complex.conj_ofReal _) n y
  real_o n y := by
    rw [coefO, coeff_neg (f := cpt u 2) (fun p => Complex.conj_ofReal _), coefO, map_mul, map_neg, Complex.conj_I]
    ring
  summable := by
    refine (hasSum_energy h₁ h₂ hu 0 (-1) (W := fun _ => 0) (s := fun _ => 0) continuous_const continuous_const).summable.congr fun n => ?_
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [dens]
    ring
  summable_grad := by
    refine (hasSum_energy h₁ h₂ hu 1 0 (W := fun _ => 0) (s := fun _ => 0) continuous_const continuous_const).summable.congr fun n => ?_
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [dens]
    ring

/-! ### The coupling by the roll -/

/-- Multiplication by a wave in the spanwise direction. -/
private theorem isBoxField_wave (h₂ : 0 < P₂) {f : Point → ℂ} (hf : IsBoxField P₁ P₂ f) :
    IsBoxField P₁ P₂ fun p => Complex.exp (Complex.I * (2 * Real.pi / P₂ * p.2.2 : ℝ)) * f p where
  smooth := by
    have h0 : ContDiff ℝ ∞ fun p : Point => 2 * Real.pi / P₂ * p.2.2 := by fun_prop
    have h : ContDiff ℝ ∞ fun p : Point => ((2 * Real.pi / P₂ * p.2.2 : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp h0
    exact ((contDiff_const.mul h).cexp).mul hf.smooth
  period₁ p := by rw [hf.period₁]; simp
  period₂ p := by
    rw [hf.period₂]
    congr 1
    have hP : (P₂ : ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
    have e : Complex.I * ((2 * Real.pi / P₂ * (p + (0, 0, P₂)).2.2 : ℝ) : ℂ) = Complex.I * ((2 * Real.pi / P₂ * p.2.2 : ℝ) : ℂ) + 2 * Real.pi * Complex.I := by
      simp only [Prod.snd_add]
      push_cast
      field_simp
    rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  zero_near_walls := by
    obtain ⟨ρ, hρ, h⟩ := hf.zero_near_walls
    exact ⟨ρ, hρ, fun p hp => by rw [h p hp, mul_zero]⟩

private theorem hasSum_shifted (h₁ : 0 < P₁) (h₂ : 0 < P₂) {f g : Point → ℝ} (hf : IsBoxField P₁ P₂ fun p => (f p : ℂ)) (hg : IsBoxField P₁ P₂ fun p => (g p : ℂ))
    {w : ℝ → ℝ} (hw : Continuous w) : HasSum (fun n : ℤ × ℤ => ∫ y in (-1 : ℝ)..1, (w y : ℂ) *
        (coeff P₁ P₂ (fun p => (f p : ℂ)) (n + (0, 1)) y * conj (coeff P₁ P₂ (fun p => (g p : ℂ)) n y)))
      (((P₁ * P₂)⁻¹ : ℝ) * ∫ p in (Domain.channel P₁ P₂).cell, Complex.exp (-(Complex.I * (2 * Real.pi / P₂ * p.2.2 : ℝ))) * ((w p.2.1 * (f p * g p) : ℝ) : ℂ)) := by
  have h := hasSum_coeff h₁ h₂ hf (isBoxField_wave h₂ hg) hw
  have h' := (Equiv.addRight ((0, 1) : ℤ × ℤ)).hasSum_iff.2 h
  convert h' using 1
  · funext n
    simp only [Function.comp, Equiv.coe_addRight]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [coeff_shift]
    simp
  · congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    push_cast
    ring_nf

/-- The two mean values of the coupling, for the roll and for the roll moved by a quarter of its period. -/
noncomputable def couplingC (P₁ P₂ : ℝ) (T B : ℝ → ℝ) (u : Point → Vec) : ℝ :=
  meanBox P₁ P₂ fun p => T p.2.1 * (u p 1 ^ 2 - u p 2 ^ 2) * Real.cos (2 * Real.pi / P₂ * p.2.2) - 2 * B p.2.1 * (u p 1 * u p 2) * Real.sin (2 * Real.pi / P₂ * p.2.2)
noncomputable def couplingS (P₁ P₂ : ℝ) (T B : ℝ → ℝ) (u : Point → Vec) : ℝ :=
  meanBox P₁ P₂ fun p => T p.2.1 * (u p 1 ^ 2 - u p 2 ^ 2) * Real.sin (2 * Real.pi / P₂ * p.2.2) + 2 * B p.2.1 * (u p 1 * u p 2) * Real.cos (2 * Real.pi / P₂ * p.2.2)

/-- The integral of a wave times a real function. -/
private theorem integral_wave {f : Point → ℂ} {a b : Point → ℝ} (ha : Continuous a) (hb : Continuous b) (h : ∀ p, f p = (a p : ℂ) - Complex.I * b p) :
    (((P₁ * P₂)⁻¹ : ℝ) : ℂ) * ∫ p in (Domain.channel P₁ P₂).cell, f p = (meanBox P₁ P₂ a : ℂ) - Complex.I * (meanBox P₁ P₂ b : ℂ) := by
  have i1 : IntegrableOn (fun p => (a p : ℂ)) (Domain.channel P₁ P₂).cell := integrableOn_cell (Complex.continuous_ofReal.comp ha)
  have i2 : IntegrableOn (fun p => Complex.I * (b p : ℂ)) (Domain.channel P₁ P₂).cell := integrableOn_cell (continuous_const.mul (Complex.continuous_ofReal.comp hb))
  simp only [h]
  rw [integral_sub i1 i2, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, meanBox, meanBox]
  push_cast
  ring

private theorem exp_neg_wave (t : ℝ) : Complex.exp (-(Complex.I * (t : ℂ))) = (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) := by
  have e : -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- **The coupling, summed over all modes.** -/
theorem hasSum_link (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) {T B : ℝ → ℝ} (hT : Continuous T) (hB : Continuous B) :
    HasSum (fun n : ℤ × ℤ => ∫ y in (-1 : ℝ)..1, linkC T B (coefV P₁ P₂ u n) (coefO P₁ P₂ u n) (coefV P₁ P₂ u (n + (0, 1))) (coefO P₁ P₂ u (n + (0, 1))) y)
      ((couplingC P₁ P₂ T B u : ℂ) - Complex.I * (couplingS P₁ P₂ T B u : ℂ)) := by
  have b1 := isBoxField_cpt hu 1
  have b2 := isBoxField_cpt hu 2
  have H := ((hasSum_shifted h₁ h₂ (f := fun p => u p 1) (g := fun p => u p 1) b1 b1 hT).sub (hasSum_shifted h₁ h₂ (f := fun p => u p 2) (g := fun p => u p 2) b2 b2 hT)).sub
    (((hasSum_shifted h₁ h₂ (f := fun p => u p 1) (g := fun p => u p 2) b1 b2 hB).add
      (hasSum_shifted h₁ h₂ (f := fun p => u p 2) (g := fun p => u p 1) b2 b1 hB)).mul_left Complex.I)
  have k1 := continuous_cpt hu 1
  have k2 := continuous_cpt hu 2
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have hT' : Continuous fun p : Point => T p.2.1 := hT.comp hy
  have hB' : Continuous fun p : Point => B p.2.1 := hB.comp hy
  convert H using 1
  · funext n
    have c1 := fun m => (contDiff_one_coeff b1 m).continuous
    have c2 := fun m => (contDiff_one_coeff b2 m).continuous
    have j1 := fun m => Complex.continuous_conj.comp (c1 m)
    have j2 := fun m => Complex.continuous_conj.comp (c2 m)
    have t := Complex.continuous_ofReal.comp hT
    have t' := Complex.continuous_ofReal.comp hB
    have II : ∀ {f : ℝ → ℂ}, Continuous f → IntervalIntegrable f volume (-1) 1 := fun hf => hf.intervalIntegrable _ _
    have d1 : Continuous fun y => (T y : ℂ) * (coeff P₁ P₂ (cpt u 1) (n + (0, 1)) y * conj (coeff P₁ P₂ (cpt u 1) n y)) := t.mul ((c1 _).mul (j1 _))
    have d2 : Continuous fun y => (T y : ℂ) * (coeff P₁ P₂ (cpt u 2) (n + (0, 1)) y * conj (coeff P₁ P₂ (cpt u 2) n y)) := t.mul ((c2 _).mul (j2 _))
    have d3 : Continuous fun y => (B y : ℂ) * (coeff P₁ P₂ (cpt u 1) (n + (0, 1)) y * conj (coeff P₁ P₂ (cpt u 2) n y)) := t'.mul ((c1 _).mul (j2 _))
    have d4 : Continuous fun y => (B y : ℂ) * (coeff P₁ P₂ (cpt u 2) (n + (0, 1)) y * conj (coeff P₁ P₂ (cpt u 1) n y)) := t'.mul ((c2 _).mul (j1 _))
    have d12 : Continuous fun y => (T y : ℂ) * (coeff P₁ P₂ (cpt u 1) (n + (0, 1)) y * conj (coeff P₁ P₂ (cpt u 1) n y)) -
      (T y : ℂ) * (coeff P₁ P₂ (cpt u 2) (n + (0, 1)) y * conj (coeff P₁ P₂ (cpt u 2) n y)) := d1.sub d2
    have d34 : Continuous fun y => Complex.I * ((B y : ℂ) * (coeff P₁ P₂ (cpt u 1) (n + (0, 1)) y * conj (coeff P₁ P₂ (cpt u 2) n y)) +
      (B y : ℂ) * (coeff P₁ P₂ (cpt u 2) (n + (0, 1)) y * conj (coeff P₁ P₂ (cpt u 1) n y))) := continuous_const.mul (d3.add d4)
    change _ = (∫ y in (-1 : ℝ)..1, (T y : ℂ) * (coeff P₁ P₂ (cpt u 1) (n + (0, 1)) y * conj (coeff P₁ P₂ (cpt u 1) n y))) -
      (∫ y in (-1 : ℝ)..1, (T y : ℂ) * (coeff P₁ P₂ (cpt u 2) (n + (0, 1)) y * conj (coeff P₁ P₂ (cpt u 2) n y))) -
      Complex.I * ((∫ y in (-1 : ℝ)..1, (B y : ℂ) * (coeff P₁ P₂ (cpt u 1) (n + (0, 1)) y * conj (coeff P₁ P₂ (cpt u 2) n y))) +
        ∫ y in (-1 : ℝ)..1, (B y : ℂ) * (coeff P₁ P₂ (cpt u 2) (n + (0, 1)) y * conj (coeff P₁ P₂ (cpt u 1) n y)))
    rw [← intervalIntegral.integral_add (II d3) (II d4), ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (II d1) (II d2),
      ← intervalIntegral.integral_sub (II d12) (II d34)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [linkC, coefV, coefO, map_mul, map_neg, Complex.conj_I]
    linear_combination ((T y : ℂ) * coeff P₁ P₂ (cpt u 2) (n + (0, 1)) y * conj (coeff P₁ P₂ (cpt u 2) n y)) * Complex.I_sq
  · have cs : Continuous fun p : Point => Real.cos (2 * Real.pi / P₂ * p.2.2) := by fun_prop
    have sn : Continuous fun p : Point => Real.sin (2 * Real.pi / P₂ * p.2.2) := by fun_prop
    have F := fun {w : Point → ℝ} (hw : Continuous w) => integral_wave (P₁ := P₁) (P₂ := P₂) (f := fun p => Complex.exp (-(Complex.I * (2 * Real.pi / P₂ * p.2.2 : ℝ))) * (w p : ℂ))
      (a := fun p => w p * Real.cos (2 * Real.pi / P₂ * p.2.2)) (b := fun p => w p * Real.sin (2 * Real.pi / P₂ * p.2.2)) (hw.mul cs) (hw.mul sn)
      (fun p => by rw [exp_neg_wave]; push_cast; ring)
    have w1 : Continuous fun p : Point => T p.2.1 * (u p 1 * u p 1) := hT'.mul (k1.mul k1)
    have w2 : Continuous fun p : Point => T p.2.1 * (u p 2 * u p 2) := hT'.mul (k2.mul k2)
    have w3 : Continuous fun p : Point => B p.2.1 * (u p 1 * u p 2) := hB'.mul (k1.mul k2)
    have w4 : Continuous fun p : Point => B p.2.1 * (u p 2 * u p 1) := hB'.mul (k2.mul k1)
    rw [F w1, F w2, F w3, F w4]
    have M := fun {f g h k : Point → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k) => (show
        (meanBox P₁ P₂ fun p => f p - g p - (h p + k p)) = meanBox P₁ P₂ f - meanBox P₁ P₂ g - (meanBox P₁ P₂ h + meanBox P₁ P₂ k) from by
      have a : Continuous fun p => f p - g p := hf.sub hg
      have b : Continuous fun p => h p + k p := hh.add hk
      rw [meanBox_sub a b, meanBox_sub hf hg, meanBox_add hh hk])
    have M' := fun {f g h k : Point → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k) => (show
        (meanBox P₁ P₂ fun p => f p - g p + (h p + k p)) = meanBox P₁ P₂ f - meanBox P₁ P₂ g + (meanBox P₁ P₂ h + meanBox P₁ P₂ k) from by
      have a : Continuous fun p => f p - g p := hf.sub hg
      have b : Continuous fun p => h p + k p := hh.add hk
      rw [meanBox_add a b, meanBox_sub hf hg, meanBox_add hh hk])
    have e1 : couplingC P₁ P₂ T B u = (meanBox P₁ P₂ fun p => T p.2.1 * (u p 1 * u p 1) * Real.cos (2 * Real.pi / P₂ * p.2.2)) -
        (meanBox P₁ P₂ fun p => T p.2.1 * (u p 2 * u p 2) * Real.cos (2 * Real.pi / P₂ * p.2.2)) -
        ((meanBox P₁ P₂ fun p => B p.2.1 * (u p 1 * u p 2) * Real.sin (2 * Real.pi / P₂ * p.2.2)) + meanBox P₁ P₂ fun p => B p.2.1 * (u p 2 * u p 1) * Real.sin (2 * Real.pi / P₂ * p.2.2)) := by
      refine Eq.trans ?_ (M (w1.mul cs) (w2.mul cs) (w3.mul sn) (w4.mul sn))
      rw [couplingC]
      congr 1
      funext p
      simp only [Pi.mul_apply]
      ring
    have e2 : couplingS P₁ P₂ T B u = (meanBox P₁ P₂ fun p => T p.2.1 * (u p 1 * u p 1) * Real.sin (2 * Real.pi / P₂ * p.2.2)) -
        (meanBox P₁ P₂ fun p => T p.2.1 * (u p 2 * u p 2) * Real.sin (2 * Real.pi / P₂ * p.2.2)) +
        ((meanBox P₁ P₂ fun p => B p.2.1 * (u p 1 * u p 2) * Real.cos (2 * Real.pi / P₂ * p.2.2)) + meanBox P₁ P₂ fun p => B p.2.1 * (u p 2 * u p 1) * Real.cos (2 * Real.pi / P₂ * p.2.2)) := by
      refine Eq.trans ?_ (M' (w1.mul sn) (w2.mul sn) (w3.mul cs) (w4.mul cs))
      rw [couplingS]
      congr 1
      funext p
      simp only [Pi.mul_apply]
      ring
    rw [e1, e2]
    push_cast
    linear_combination (-((meanBox P₁ P₂ fun p => B p.2.1 * (u p 1 * u p 2) * Real.sin (2 * Real.pi / P₂ * p.2.2) : ℝ) : ℂ) -
      ((meanBox P₁ P₂ fun p => B p.2.1 * (u p 2 * u p 1) * Real.sin (2 * Real.pi / P₂ * p.2.2) : ℝ) : ℂ)) * Complex.I_sq

/-! ### Mean values with a wave -/

/-- The mean values of `P v + Z w` against the roll and the moved roll. -/
noncomputable def projC (P₁ P₂ : ℝ) (P Z : ℝ → ℝ) (u : Point → Vec) : ℝ :=
  meanBox P₁ P₂ fun p => P p.2.1 * u p 1 * Real.cos (2 * Real.pi / P₂ * p.2.2) - Z p.2.1 * u p 2 * Real.sin (2 * Real.pi / P₂ * p.2.2)
noncomputable def projS (P₁ P₂ : ℝ) (P Z : ℝ → ℝ) (u : Point → Vec) : ℝ :=
  meanBox P₁ P₂ fun p => P p.2.1 * u p 1 * Real.sin (2 * Real.pi / P₂ * p.2.2) + Z p.2.1 * u p 2 * Real.cos (2 * Real.pi / P₂ * p.2.2)

theorem integral_proj_of_continuous (h₂ : 0 < P₂) (k1 : Continuous fun p => u p 1) (k2 : Continuous fun p => u p 2) {P Z : ℝ → ℝ} (hP : Continuous P) (hZ : Continuous Z) :
    ∫ y in (-1 : ℝ)..1, ((P y : ℂ) * coefV P₁ P₂ u (0, 1) y + (Z y : ℂ) * coefO P₁ P₂ u (0, 1) y) = (projC P₁ P₂ P Z u : ℂ) - Complex.I * (projS P₁ P₂ P Z u : ℂ) := by
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have hP' : Continuous fun p : Point => P p.2.1 := hP.comp hy
  have hZ' : Continuous fun p : Point => Z p.2.1 := hZ.comp hy
  have cs : Continuous fun p : Point => Real.cos (2 * Real.pi / P₂ * p.2.2) := by fun_prop
  have sn : Continuous fun p : Point => Real.sin (2 * Real.pi / P₂ * p.2.2) := by fun_prop
  let Φ : Point → ℂ := fun p => Complex.exp (-(Complex.I * (2 * Real.pi / P₂ * p.2.2 : ℝ))) * ((P p.2.1 : ℂ) * cpt u 1 p + (Z p.2.1 : ℂ) * (-Complex.I * cpt u 2 p))
  have hw : Continuous fun p : Point => Complex.exp (-(Complex.I * (2 * Real.pi / P₂ * p.2.2 : ℝ))) := by fun_prop
  have c1 : Continuous (cpt u 1) := Complex.continuous_ofReal.comp k1
  have c2 : Continuous (cpt u 2) := Complex.continuous_ofReal.comp k2
  have hΦ : Continuous Φ := hw.mul (((Complex.continuous_ofReal.comp hP').mul c1).add ((Complex.continuous_ofReal.comp hZ').mul (continuous_const.mul c2)))
  have key := integral_wave (P₁ := P₁) (P₂ := P₂) (f := Φ) (a := fun p => P p.2.1 * u p 1 * Real.cos (2 * Real.pi / P₂ * p.2.2) - Z p.2.1 * u p 2 * Real.sin (2 * Real.pi / P₂ * p.2.2))
    (b := fun p => P p.2.1 * u p 1 * Real.sin (2 * Real.pi / P₂ * p.2.2) + Z p.2.1 * u p 2 * Real.cos (2 * Real.pi / P₂ * p.2.2))
    (((hP'.mul k1).mul cs).sub ((hZ'.mul k2).mul sn)) (((hP'.mul k1).mul sn).add ((hZ'.mul k2).mul cs)) (fun p => by
      simp only [Φ, exp_neg_wave, cpt]
      push_cast
      linear_combination ((Z p.2.1 : ℂ) * (u p 2 : ℂ) * Complex.sin (2 * Real.pi / P₂ * p.2.2)) * Complex.I_sq)
  rw [integral_cell hΦ, ← intervalIntegral.integral_const_mul] at key
  change _ = (meanBox P₁ P₂ _ : ℂ) - Complex.I * (meanBox P₁ P₂ _ : ℂ)
  rw [← key]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have e : ∀ i, coeff P₁ P₂ (cpt u i) (0, 1) y = (((P₁ * P₂)⁻¹ : ℝ) : ℂ) * ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, Complex.exp (-(Complex.I * (2 * Real.pi / P₂ * h.2 : ℝ))) * cpt u i (h.1, y, h.2) := by
    intro i
    rw [coeff, Periods.boxCoeff, Complex.real_smul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp
  have hslice : ∀ {g : Point → ℂ}, Continuous g → IntegrableOn (fun h : ℝ × ℝ => g (h.1, y, h.2)) (Ioc 0 P₁ ×ˢ Ioc 0 P₂) := fun hg =>
    ((hg.comp (by fun_prop : Continuous fun h : ℝ × ℝ => ((h.1, y, h.2) : Point))).continuousOn.integrableOn_compact ((isCompact_Icc (a := 0) (b := P₁)).prod (isCompact_Icc (a := 0) (b := P₂)))).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have i1 := (hslice (hw.mul c1)).const_mul (P y : ℂ)
  have i2 := (hslice (hw.mul c2)).const_mul (-Complex.I * (Z y : ℂ))
  simp only [coefV, coefO, e]
  have e3 : ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, Φ (h.1, y, h.2) = (P y : ℂ) * (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, Complex.exp (-(Complex.I * (2 * Real.pi / P₂ * h.2 : ℝ))) * cpt u 1 (h.1, y, h.2)) +
      (-Complex.I * (Z y : ℂ)) * ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, Complex.exp (-(Complex.I * (2 * Real.pi / P₂ * h.2 : ℝ))) * cpt u 2 (h.1, y, h.2) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine Eq.trans ?_ (integral_add i1 i2)
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp only [Φ, Pi.mul_apply]
    ring
  rw [e3]
  ring

theorem integral_proj (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) {P Z : ℝ → ℝ} (hP : Continuous P) (hZ : Continuous Z) :
    ∫ y in (-1 : ℝ)..1, ((P y : ℂ) * coefV P₁ P₂ u (0, 1) y + (Z y : ℂ) * coefO P₁ P₂ u (0, 1) y) = (projC P₁ P₂ P Z u : ℂ) - Complex.I * (projS P₁ P₂ P Z u : ℂ) :=
  integral_proj_of_continuous h₂ (continuous_cpt hu 1) (continuous_cpt hu 2) hP hZ

end ShearStability.Cert
