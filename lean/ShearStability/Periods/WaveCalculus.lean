-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.WaveBasics
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Derivatives of the fields with one wavevector

A shift along the stream, and a shift along `z` or a rotation, multiply a field with one wavevector by a phase factor. So its derivatives in these
directions are multiples of the field itself.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C : Domain} {k : ℝ × ℝ} {ψ : Point → CVec}

/-- The derivative of the field in the direction of an axis: a row of the gradient. -/
theorem gradientC_row (hψ : Differentiable ℝ ψ) (p : Point) (j i : Fin 3) : gradientC ψ p (j, i) = fderiv ℝ ψ p (axis j) i :=
  gradientC_apply (hψ p) j i

theorem norm_sq_gradientC (hψ : Differentiable ℝ ψ) (p : Point) : ‖gradientC ψ p‖ ^ 2 = ∑ j, ‖fderiv ℝ ψ p (axis j)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, gradientC_row hψ]

theorem norm_fderiv_axis_le (hψ : Differentiable ℝ ψ) (p : Point) (j : Fin 3) : ‖fderiv ℝ ψ p (axis j)‖ ≤ ‖gradientC ψ p‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_gradientC hψ]
  exact Finset.single_le_sum (f := fun j => ‖fderiv ℝ ψ p (axis j)‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)

theorem hasDerivAt_phase (a : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (a * t : ℝ))) (Complex.I * a) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((a * t : ℝ) : ℂ)) (Complex.I * a) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul a).ofReal_comp).const_mul Complex.I
    simpa using h
  have h2 := h1.cexp
  simpa using h2

theorem hasDerivAt_shift (hψ : Differentiable ℝ ψ) (p v : Point) : HasDerivAt (fun t : ℝ => ψ (p + t • v)) (fderiv ℝ ψ p v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 : HasFDerivAt ψ (fderiv ℝ ψ p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (hψ p).hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

/-- The derivative along the stream. -/
theorem IsWaveField.fderiv_stream (hψ : IsWaveField C k ψ) (p : Point) : fderiv ℝ ψ p (axis 0) = (Complex.I * k.1) • ψ p := by
  have h1 := hasDerivAt_shift hψ.differentiable p (axis 0)
  have h2 : (fun t : ℝ => ψ (p + t • axis 0)) = fun t : ℝ => Complex.exp (Complex.I * (k.1 * t : ℝ)) • ψ p := by
    funext t
    rw [← hψ.wavevector.1 t p]
    congr 2
    simp [axis]
  rw [h2] at h1
  exact h1.unique ((hasDerivAt_phase k.1).smul_const (ψ p))

/-- The derivative along `z` in the channel. -/
theorem IsWaveField.fderiv_span (hψ : IsWaveField C k ψ) (hC : ¬ C.IsPipe) (p : Point) : fderiv ℝ ψ p (axis 2) = (Complex.I * k.2) • ψ p := by
  have h1 := hasDerivAt_shift hψ.differentiable p (axis 2)
  have h2 : (fun t : ℝ => ψ (p + t • axis 2)) = fun t : ℝ => Complex.exp (Complex.I * (k.2 * t : ℝ)) • ψ p := by
    funext t
    rw [← hψ.wavevector.2.1 hC t p]
    congr 2
    simp [axis]
  rw [h2] at h1
  exact h1.unique ((hasDerivAt_phase k.2).smul_const (ψ p))

/-- The generator of the rotations of velocities. -/
noncomputable def spin (f : CVec) : CVec := WithLp.toLp 2 ![0, -f 2, f 1]

theorem norm_spin_le (f : CVec) : ‖spin f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  simp only [EuclideanSpace.norm_sq_eq, spin, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_zero, norm_neg]
  nlinarith [sq_nonneg ‖f 0‖]

/-- The angular derivative in the pipe. -/
theorem IsWaveField.fderiv_angle (hψ : IsWaveField C k ψ) (hC : C.IsPipe) (p : Point) :
    -p.2.2 • fderiv ℝ ψ p (axis 1) + p.2.1 • fderiv ℝ ψ p (axis 2) = (Complex.I * k.2) • ψ p + spin (ψ p) := by
  have hc := Real.hasDerivAt_cos 0
  have hs := Real.hasDerivAt_sin 0
  simp only [Real.sin_zero, neg_zero, Real.cos_zero] at hc hs
  have hcurve : HasDerivAt (fun ϑ : ℝ => rotatePoint ϑ p) (-p.2.2 • axis 1 + p.2.1 • axis 2 : Point) 0 := by
    have h1 : HasDerivAt (fun ϑ : ℝ => Real.cos ϑ * p.2.1 - Real.sin ϑ * p.2.2) (-p.2.2) 0 := by
      simpa using (hc.mul_const p.2.1).fun_sub (hs.mul_const p.2.2)
    have h2 : HasDerivAt (fun ϑ : ℝ => Real.sin ϑ * p.2.1 + Real.cos ϑ * p.2.2) p.2.1 0 := by
      simpa using (hs.mul_const p.2.1).fun_add (hc.mul_const p.2.2)
    have h := (hasDerivAt_const (0 : ℝ) p.1).prodMk (h1.prodMk h2)
    refine h.congr_deriv ?_
    ext <;> simp [axis]
  have h0 : rotatePoint 0 p = p := by simp [rotatePoint]
  have h1 : HasDerivAt (fun ϑ : ℝ => ψ (rotatePoint ϑ p)) (fderiv ℝ ψ p (-p.2.2 • axis 1 + p.2.1 • axis 2)) 0 := by
    have hd : HasFDerivAt ψ (fderiv ℝ ψ p) (rotatePoint 0 p) := by
      rw [h0]
      exact (hψ.differentiable p).hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) hcurve
  have h2 : (fun ϑ : ℝ => ψ (rotatePoint ϑ p)) = fun ϑ : ℝ => Complex.exp (Complex.I * (k.2 * ϑ : ℝ)) • rotateVec ϑ (ψ p) :=
    funext fun ϑ => hψ.wavevector.2.2 hC ϑ p
  have hrot : HasDerivAt (fun ϑ : ℝ => rotateVec ϑ (ψ p)) (spin (ψ p)) 0 := by
    have hc' : HasDerivAt (fun ϑ : ℝ => (Real.cos ϑ : ℂ)) 0 0 := by simpa using hc.ofReal_comp
    have hs' : HasDerivAt (fun ϑ : ℝ => (Real.sin ϑ : ℂ)) 1 0 := by simpa using hs.ofReal_comp
    have hpi : HasDerivAt (fun ϑ : ℝ => (![ψ p 0, Real.cos ϑ * ψ p 1 - Real.sin ϑ * ψ p 2, Real.sin ϑ * ψ p 1 + Real.cos ϑ * ψ p 2] : Fin 3 → ℂ))
        (![0, -ψ p 2, ψ p 1] : Fin 3 → ℂ) 0 := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hasDerivAt_const (0 : ℝ) (ψ p 0)
      · simpa using (hc'.mul_const (ψ p 1)).fun_sub (hs'.mul_const (ψ p 2))
      · simpa using (hs'.mul_const (ψ p 1)).fun_add (hc'.mul_const (ψ p 2))
    exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt (0 : ℝ) hpi
  rw [h2] at h1
  have h3 := (hasDerivAt_phase k.2).smul hrot
  have h4 : rotateVec 0 (ψ p) = ψ p := by
    ext i
    fin_cases i <;> simp [rotateVec]
  have h5 := h1.unique h3
  rw [map_add, map_smul, map_smul, h4] at h5
  rw [h5, add_comm]
  simp

/-- The divergence condition. -/
theorem IsWaveField.divergence_row (hψ : IsWaveField C k ψ) (p : Point) : ∑ j, fderiv ℝ ψ p (axis j) j = 0 := by
  have h := hψ.divergence_eq_zero p
  simpa only [gradientC_row hψ.differentiable] using h

/-- **A lower bound for the gradient at every point.** -/
theorem IsWaveField.norm_le_gradient (hψ : IsWaveField C k ψ) {p : Point} (hp : p ∈ C.region) :
    (‖k‖ - 1) * ‖ψ p‖ ≤ ‖gradientC ψ p‖ := by
  have hstream : |k.1| * ‖ψ p‖ ≤ ‖gradientC ψ p‖ := by
    have h := norm_fderiv_axis_le hψ.differentiable p 0
    rwa [hψ.fderiv_stream, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
  have hcross : (|k.2| - 1) * ‖ψ p‖ ≤ ‖gradientC ψ p‖ := by
    by_cases hC : C.IsPipe
    · have h1 := hψ.fderiv_angle hC p
      have h2 : |k.2| * ‖ψ p‖ ≤ ‖-p.2.2 • fderiv ℝ ψ p (axis 1) + p.2.1 • fderiv ℝ ψ p (axis 2)‖ + ‖ψ p‖ := by
        have h3 : (Complex.I * k.2) • ψ p = (-p.2.2 • fderiv ℝ ψ p (axis 1) + p.2.1 • fderiv ℝ ψ p (axis 2)) - spin (ψ p) := by
          rw [h1]; abel
        have h4 := congrArg norm h3
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h4
        rw [h4]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_spin_le _))
      have hr : p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 := by
        have hh : C.height p < 1 := hp
        have hh' : √(p.2.1 ^ 2 + p.2.2 ^ 2) < 1 := by cases C <;> first | exact hC.elim | exact hh
        exact (sqrt_lt_one_iff.1 hh').le
      have h5 : ‖-p.2.2 • fderiv ℝ ψ p (axis 1) + p.2.1 • fderiv ℝ ψ p (axis 2)‖ ≤ ‖gradientC ψ p‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        have h6 := norm_add_le (-p.2.2 • fderiv ℝ ψ p (axis 1)) (p.2.1 • fderiv ℝ ψ p (axis 2))
        rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs] at h6
        have h7 := norm_sq_gradientC hψ.differentiable p
        rw [Fin.sum_univ_three] at h7
        have h8 := pow_le_pow_left₀ (norm_nonneg _) h6 2
        set u := ‖fderiv ℝ ψ p (axis 1)‖
        set v := ‖fderiv ℝ ψ p (axis 2)‖
        have h9 : (|p.2.2| * u + |p.2.1| * v) ^ 2 ≤ (p.2.1 ^ 2 + p.2.2 ^ 2) * (u ^ 2 + v ^ 2) := by
          rw [← sq_abs p.2.1, ← sq_abs p.2.2]
          nlinarith [sq_nonneg (|p.2.2| * v - |p.2.1| * u)]
        have h10 : (p.2.1 ^ 2 + p.2.2 ^ 2) * (u ^ 2 + v ^ 2) ≤ 1 * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_right hr (by positivity)
        nlinarith [sq_nonneg ‖fderiv ℝ ψ p (axis 0)‖]
      nlinarith [norm_nonneg (ψ p)]
    · have h := norm_fderiv_axis_le hψ.differentiable p 2
      rw [hψ.fderiv_span hC, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
      nlinarith [norm_nonneg (ψ p)]
  have hk : ‖k‖ = max |k.1| |k.2| := rfl
  rcases le_total |k.1| |k.2| with h | h
  · rwa [hk, max_eq_right h]
  · rw [hk, max_eq_left h]
    nlinarith [norm_nonneg (ψ p)]

end ShearStability
