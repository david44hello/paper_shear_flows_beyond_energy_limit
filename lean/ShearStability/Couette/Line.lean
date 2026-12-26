-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic

/-!
# Three inequalities for functions on an interval
-/

noncomputable section

@[expose] public section

namespace ShearStability.Couette

open MeasureTheory Set
open scoped ContDiff

private lemma wirtinger_real_inner (a b : ℝ) :
    inner ℝ a b = a * b := by
  calc
    inner ℝ a b =
        inner ℝ (a • (1 : ℝ)) (b • (1 : ℝ)) := by
      simp only [smul_eq_mul, mul_one]
    _ = a * b := by
      rw [real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      norm_num

private lemma wirtinger_square_nonneg (a : ℝ) (z w : ℂ) :
    0 ≤ ‖w‖ ^ 2 - 2 * a * inner ℝ z w + a ^ 2 * ‖z‖ ^ 2 := by
  have hs : 0 ≤ inner ℝ (w - a • z) (w - a • z) := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at hs
  simp only [real_inner_smul_left, real_inner_smul_right] at hs
  simp only [real_inner_self_eq_norm_sq] at hs
  have hcomm : inner ℝ w z = inner ℝ z w := real_inner_comm _ _
  rw [hcomm] at hs
  nlinarith only [hs]

/-- The inequality of Wirtinger, with every constant below the best one. -/
theorem wirtinger {l r θ : ℝ} (hlr : l < r) (hθ : 0 < θ) (h : θ * (r - l) < Real.pi) {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u)
    (hl : u l = 0) (hr : u r = 0) : θ ^ 2 * ∫ y in l..r, ‖u y‖ ^ 2 ≤ ∫ y in l..r, ‖deriv u y‖ ^ 2 := by
  let δ : ℝ := (Real.pi - θ * (r - l)) / 2
  let φ : ℝ → ℝ := fun y => θ * (y - l) + δ
  let q : ℝ → ℝ := fun y => θ * Real.cos (φ y) / Real.sin (φ y)
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith
  have hend : θ * (r - l) + δ < Real.pi := by
    dsimp only [δ]
    linarith
  have hsin (y : ℝ) (hy : y ∈ uIcc l r) : 0 < Real.sin (φ y) := by
    rw [uIcc_of_le hlr.le] at hy
    have hlow : 0 ≤ θ * (y - l) :=
      mul_nonneg hθ.le (sub_nonneg.mpr hy.1)
    have hupp : θ * (y - l) ≤ θ * (r - l) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 l) hθ.le
    apply Real.sin_pos_of_pos_of_lt_pi
    · dsimp only [φ]
      linarith
    · dsimp only [φ]
      linarith
  have hφ (y : ℝ) : HasDerivAt φ θ y := by
    simpa [φ] using
      ((((hasDerivAt_id y).sub_const l).const_mul θ).add_const δ)
  have hq (y : ℝ) (hy : y ∈ uIcc l r) :
      HasDerivAt q (-θ ^ 2 - q y ^ 2) y := by
    have hd :=
      ((hφ y).cos.const_mul θ).div (hφ y).sin (ne_of_gt (hsin y hy))
    convert hd using 1 <;>
      dsimp only [q] <;>
      field_simp [ne_of_gt (hsin y hy)] <;>
      ring
  have hqcont : ContinuousOn q (uIcc l r) := by
    intro y hy
    exact (hq y hy).continuousAt.continuousWithinAt
  have hducont : Continuous (deriv u) :=
    hu.continuous_deriv (by norm_num)
  have hdu (y : ℝ) : HasDerivAt u (deriv u y) y :=
    (hu.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hN (y : ℝ) :
      HasDerivAt (fun x : ℝ => ‖u x‖ ^ 2)
        (2 * inner ℝ (u y) (deriv u y)) y := by
    have hcomm :
        inner ℝ (deriv u y) (u y) = inner ℝ (u y) (deriv u y) :=
      real_inner_comm _ _
    simpa only [real_inner_self_eq_norm_sq, hcomm, two_mul] using
      (HasDerivAt.inner ℝ (hdu y) (hdu y))
  let D : ℝ → ℝ := fun y =>
    (-θ ^ 2 - q y ^ 2) * ‖u y‖ ^ 2 +
      q y * (2 * inner ℝ (u y) (deriv u y))
  have hDcont : ContinuousOn D (uIcc l r) := by
    exact
      ((continuousOn_const.sub (hqcont.pow 2)).mul
        (hu.continuous.norm.pow 2).continuousOn).add
        (hqcont.mul
          (continuousOn_const.mul (hu.continuous.inner hducont).continuousOn))
  have hDint : IntervalIntegrable D volume l r :=
    hDcont.intervalIntegrable
  have hF (y : ℝ) (hy : y ∈ uIcc l r) :
      HasDerivAt (fun x : ℝ => q x * ‖u x‖ ^ 2) (D y) y := by
    simpa only [D, wirtinger_real_inner, mul_comm, add_comm] using
      (HasDerivAt.inner ℝ (hq y hy) (hN y))
  have hzero : (∫ y in l..r, D y) = 0 := by
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF hDint
    simpa [hl, hr] using hftc
  have hEint :
      IntervalIntegrable (fun y : ℝ => ‖deriv u y‖ ^ 2) volume l r :=
    (hducont.norm.pow 2).intervalIntegrable l r
  have hTint :
      IntervalIntegrable (fun y : ℝ => θ ^ 2 * ‖u y‖ ^ 2) volume l r :=
    (continuous_const.mul (hu.continuous.norm.pow 2)).intervalIntegrable l r
  have hcomp :
      (∫ y in l..r, θ ^ 2 * ‖u y‖ ^ 2) ≤
        ∫ y in l..r, ‖deriv u y‖ ^ 2 - D y := by
    apply intervalIntegral.integral_mono_on hlr.le hTint (hEint.sub hDint)
    intro y _
    have hs := wirtinger_square_nonneg (q y) (u y) (deriv u y)
    dsimp only [D]
    nlinarith only [hs]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hEint hDint, hzero, sub_zero] at hcomp
  exact hcomp

private lemma beam_norm_sq_hasDerivAt
    {f : ℝ → ℂ} {f' : ℂ} {y : ℝ} (hf : HasDerivAt f f' y) :
    HasDerivAt (fun x : ℝ => ‖f x‖ ^ 2)
      (2 * inner ℝ (f y) f') y := by
  have hcomm : inner ℝ f' (f y) = inner ℝ (f y) f' :=
    real_inner_comm _ _
  simpa only [real_inner_self_eq_norm_sq, hcomm, two_mul] using
    (HasDerivAt.inner ℝ hf hf)

private lemma beam_square_nonneg (p q : ℝ) (z w a : ℂ) :
    0 ≤ ‖a‖ ^ 2 + p ^ 2 * ‖w‖ ^ 2 + q ^ 2 * ‖z‖ ^ 2 +
      2 * p * inner ℝ w a + 2 * q * inner ℝ z a +
      2 * p * q * inner ℝ z w := by
  have hs :
      0 ≤ inner ℝ (a + p • w + q • z) (a + p • w + q • z) := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at hs
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hs
  have h₁ : inner ℝ a w = inner ℝ w a := real_inner_comm _ _
  have h₂ : inner ℝ a z = inner ℝ z a := real_inner_comm _ _
  have h₃ : inner ℝ w z = inner ℝ z w := real_inner_comm _ _
  rw [h₁, h₂, h₃] at hs
  nlinarith only [hs]

/-- Integrating a second-order square gives the clamped-beam estimate. -/
private lemma beam_factorization_bound
    {κ : ℝ} {p q m : ℝ → ℝ} {v : ℝ → ℂ}
    (hv : ContDiff ℝ 2 v)
    (h₁ : v (-1) = 0) (h₂ : v 1 = 0)
    (h₃ : deriv v (-1) = 0) (h₄ : deriv v 1 = 0)
    (hp : ∀ y, y ∈ uIcc (-1 : ℝ) 1 →
      HasDerivAt p (p y ^ 2 - 2 * q y) y)
    (hq : ∀ y, y ∈ uIcc (-1 : ℝ) 1 →
      HasDerivAt q (p y * q y - m y) y)
    (hm : ∀ y, y ∈ uIcc (-1 : ℝ) 1 →
      HasDerivAt m (q y ^ 2 + κ) y) :
    κ * ∫ y in (-1 : ℝ)..1, ‖v y‖ ^ 2 ≤
      ∫ y in (-1 : ℝ)..1, ‖deriv (deriv v) y‖ ^ 2 := by
  have hv' : ContDiff ℝ 1 (deriv v) :=
    (contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ ((1 : ℕ∞ω) + 1) v by
        convert hv using 1 <;> norm_num)).2.2
  have hv₂ : Continuous (deriv (deriv v)) :=
    hv'.continuous_deriv (by norm_num)
  have hdv (y : ℝ) : HasDerivAt v (deriv v y) y :=
    (hv.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hdv' (y : ℝ) :
      HasDerivAt (deriv v) (deriv (deriv v) y) y :=
    (hv'.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hpc : ContinuousOn p (uIcc (-1 : ℝ) 1) := by
    intro y hy
    exact (hp y hy).continuousAt.continuousWithinAt
  have hqc : ContinuousOn q (uIcc (-1 : ℝ) 1) := by
    intro y hy
    exact (hq y hy).continuousAt.continuousWithinAt
  have hNcont : Continuous (fun y : ℝ => ‖v y‖ ^ 2) :=
    hv.continuous.norm.pow 2
  have hVcont : Continuous (fun y : ℝ => ‖deriv v y‖ ^ 2) :=
    hv'.continuous.norm.pow 2
  have hI₁ :
      Continuous (fun y : ℝ =>
        inner ℝ (deriv v y) (deriv (deriv v) y)) :=
    hv'.continuous.inner hv₂
  have hI₂ :
      Continuous (fun y : ℝ =>
        inner ℝ (v y) (deriv (deriv v) y)) :=
    hv.continuous.inner hv₂
  have hI₃ :
      Continuous (fun y : ℝ => inner ℝ (v y) (deriv v y)) :=
    hv.continuous.inner hv'.continuous
  let D : ℝ → ℝ := fun y =>
    p y ^ 2 * ‖deriv v y‖ ^ 2 +
      (2 * p y) * inner ℝ (deriv v y) (deriv (deriv v) y) +
      (2 * q y) * inner ℝ (v y) (deriv (deriv v) y) +
      (2 * p y * q y) * inner ℝ (v y) (deriv v y) +
      (q y ^ 2 + κ) * ‖v y‖ ^ 2
  have hDcont : ContinuousOn D (uIcc (-1 : ℝ) 1) := by
    exact
      (((((hpc.pow 2).mul hVcont.continuousOn).add
        ((continuousOn_const.mul hpc).mul hI₁.continuousOn)).add
        ((continuousOn_const.mul hqc).mul hI₂.continuousOn)).add
        (((continuousOn_const.mul hpc).mul hqc).mul hI₃.continuousOn)).add
        (((hqc.pow 2).add continuousOn_const).mul hNcont.continuousOn)
  have hDint : IntervalIntegrable D volume (-1) 1 :=
    hDcont.intervalIntegrable
  have hF (y : ℝ) (hy : y ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt
        (fun x : ℝ =>
          p x * ‖deriv v x‖ ^ 2 +
            2 * q x * inner ℝ (v x) (deriv v x) +
            m x * ‖v x‖ ^ 2)
        (D y) y := by
    have hI :
        HasDerivAt (fun x : ℝ => inner ℝ (v x) (deriv v x))
          (‖deriv v y‖ ^ 2 +
            inner ℝ (v y) (deriv (deriv v) y)) y := by
      simpa only [real_inner_self_eq_norm_sq, add_comm] using
        (HasDerivAt.inner ℝ (hdv y) (hdv' y))
    have hd :=
      (((hp y hy).mul (beam_norm_sq_hasDerivAt (hdv' y))).add
        (((hq y hy).const_mul 2).mul hI)).add
        ((hm y hy).mul (beam_norm_sq_hasDerivAt (hdv y)))
    convert hd using 1 <;> dsimp only [D] <;> ring
  have hzero : (∫ y in (-1 : ℝ)..1, D y) = 0 := by
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF hDint
    simpa [h₁, h₂, h₃, h₄] using hftc
  have hEint :
      IntervalIntegrable
        (fun y : ℝ => ‖deriv (deriv v) y‖ ^ 2) volume (-1) 1 :=
    (hv₂.norm.pow 2).intervalIntegrable (-1) 1
  have hTint :
      IntervalIntegrable (fun y : ℝ => κ * ‖v y‖ ^ 2) volume (-1) 1 :=
    (continuous_const.mul hNcont).intervalIntegrable (-1) 1
  have hcomp :
      (∫ y in (-1 : ℝ)..1, κ * ‖v y‖ ^ 2) ≤
        ∫ y in (-1 : ℝ)..1, ‖deriv (deriv v) y‖ ^ 2 + D y := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      hTint (hEint.add hDint)
    intro y _
    have hs :=
      beam_square_nonneg (p y) (q y) (v y)
        (deriv v y) (deriv (deriv v) y)
    dsimp only [D]
    nlinarith only [hs]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hEint hDint, hzero, add_zero] at hcomp
  exact hcomp

private def beamWeight (μ y : ℝ) : ℝ :=
  Real.cos (μ * y) * Real.cosh (μ * y) +
    Real.sin (μ * y) * Real.sinh (μ * y)

private def beamR (μ y : ℝ) : ℝ :=
  Real.cos (μ * y) * Real.cosh (μ * y) -
    Real.sin (μ * y) * Real.sinh (μ * y)

private def beamT (μ y : ℝ) : ℝ :=
  Real.cos (μ * y) * Real.sinh (μ * y)

private def beamU (μ y : ℝ) : ℝ :=
  Real.sin (μ * y) * Real.cosh (μ * y)

private lemma beam_basis_deriv (μ y : ℝ) :
    HasDerivAt (beamWeight μ) (2 * μ * beamT μ y) y ∧
    HasDerivAt (beamR μ) (-2 * μ * beamU μ y) y ∧
    HasDerivAt (beamT μ) (μ * beamR μ y) y ∧
    HasDerivAt (beamU μ) (μ * beamWeight μ y) y := by
  have hx : HasDerivAt (fun x : ℝ => μ * x) μ y := by
    simpa using (hasDerivAt_id y).const_mul μ
  have hc := hx.cos
  have hs := hx.sin
  have he := hx.exp
  have hn :
      HasDerivAt (fun x : ℝ => Real.exp (-(μ * x)))
        (Real.exp (-(μ * y)) * (-μ)) y := by
    simpa only [Pi.neg_apply] using hx.neg.exp
  have hC :
      HasDerivAt (fun x : ℝ => Real.cosh (μ * x))
        (Real.sinh (μ * y) * μ) y := by
    convert (he.add hn).div_const 2 using 1 <;>
      (try funext x) <;>
      simp only [Real.cosh_eq, Real.sinh_eq, Pi.add_apply, Pi.neg_apply] <;>
      ring
  have hS :
      HasDerivAt (fun x : ℝ => Real.sinh (μ * x))
        (Real.cosh (μ * y) * μ) y := by
    convert (he.sub hn).div_const 2 using 1 <;>
      (try funext x) <;>
      simp only [Real.cosh_eq, Real.sinh_eq, Pi.sub_apply, Pi.neg_apply] <;>
      ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert (hc.mul hC).add (hs.mul hS) using 1 <;>
      (try funext x) <;>
      simp only [beamWeight, beamT, Pi.add_apply, Pi.mul_apply] <;>
      ring
  · convert (hc.mul hC).sub (hs.mul hS) using 1 <;>
      (try funext x) <;>
      simp only [beamR, beamU, Pi.sub_apply, Pi.mul_apply] <;>
      ring
  · convert hc.mul hS using 1 <;>
      (try funext x) <;>
      simp only [beamT, beamR, Pi.mul_apply] <;>
      ring
  · convert hs.mul hC using 1 <;>
      (try funext x) <;>
      simp only [beamU, beamWeight, Pi.mul_apply] <;>
      ring

private def beamP (μ y : ℝ) : ℝ :=
  (-2 * μ) * beamT μ y / beamWeight μ y

private def beamQ (μ y : ℝ) : ℝ :=
  μ ^ 2 * beamR μ y / beamWeight μ y

private def beamM (μ y : ℝ) : ℝ :=
  (2 * μ ^ 3) * beamU μ y / beamWeight μ y

private lemma beam_coeff_deriv (μ y : ℝ) (hw : beamWeight μ y ≠ 0) :
    HasDerivAt (beamP μ)
      (beamP μ y ^ 2 - 2 * beamQ μ y) y ∧
    HasDerivAt (beamQ μ)
      (beamP μ y * beamQ μ y - beamM μ y) y ∧
    HasDerivAt (beamM μ)
      (beamQ μ y ^ 2 + μ ^ 4) y := by
  have hb := beam_basis_deriv μ y
  refine ⟨?_, ?_, ?_⟩
  · have hd := ((hb.2.2.1).const_mul (-2 * μ)).div hb.1 hw
    convert hd using 1 <;>
      (try rfl) <;>
      simp only [beamP, beamQ] <;>
      field_simp [hw] <;> ring
  · have hd := ((hb.2.1).const_mul (μ ^ 2)).div hb.1 hw
    convert hd using 1 <;>
      (try rfl) <;>
      simp only [beamP, beamQ, beamM] <;>
      field_simp [hw] <;> ring
  · have hid :
        μ ^ 4 *
          (beamWeight μ y ^ 2 - beamR μ y ^ 2 -
            4 * beamT μ y * beamU μ y) = 0 := by
      dsimp only [beamWeight, beamR, beamT, beamU]
      ring
    have hd := ((hb.2.2.2).const_mul (2 * μ ^ 3)).div hb.1 hw
    convert hd using 1 <;>
      (try rfl) <;>
      simp only [beamM, beamQ] <;>
      field_simp [hw] <;> nlinarith only [hid]

private lemma beam_weight_initial_pos (x : ℝ)
    (hx₀ : 0 ≤ x) (hxπ : x ≤ Real.pi / 2) :
    0 < beamWeight 1 x := by
  by_cases hxlt : x < Real.pi / 2
  · have hc : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hxlt⟩
    have hC : 0 < Real.cosh x := Real.cosh_pos x
    have hs : 0 ≤ Real.sin x :=
      Real.sin_nonneg_of_nonneg_of_le_pi hx₀ (by linarith [Real.pi_pos])
    have hS : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx₀
    simpa only [beamWeight, one_mul] using
      add_pos_of_pos_of_nonneg (mul_pos hc hC) (mul_nonneg hs hS)
  · have heq : x = Real.pi / 2 := by linarith
    subst x
    simp only [beamWeight, one_mul, Real.cos_pi_div_two,
      Real.sin_pi_div_two, zero_mul, zero_add]
    exact Real.sinh_pos_iff.mpr Real.pi_div_two_pos

private lemma beam_weight_terminal_antitone :
    AntitoneOn (beamWeight 1)
      (Icc (Real.pi / 2) (233 / 100 : ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro x _
    exact (beam_basis_deriv 1 x).1.continuousAt.continuousWithinAt
  · intro x _
    exact (beam_basis_deriv 1 x).1.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(beam_basis_deriv 1 x).1.deriv]
    have hc : Real.cos x ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hx.1.le
        (by linarith [hx.2, Real.pi_gt_three])
    have hS : 0 ≤ Real.sinh x :=
      Real.sinh_nonneg_iff.mpr (by linarith [hx.1, Real.pi_pos])
    simpa only [beamT, one_mul, mul_one] using
      mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2)
        (mul_nonpos_of_nonpos_of_nonneg hc hS)

private lemma beam_endpoint_trig_bounds :
    (713 / 1000 : ℝ) ≤ Real.sin (233 / 100 : ℝ) ∧
      (-69 / 100 : ℝ) ≤ Real.cos (233 / 100 : ℝ) := by
  have hs := abs_le.mp
    (Real.sin_bound (x := (233 / 400 : ℝ)) (by norm_num))
  have hc := abs_le.mp
    (Real.cos_bound (x := (233 / 400 : ℝ)) (by norm_num))
  norm_num at hs hc
  have hsL : (5488 / 10000 : ℝ) ≤ Real.sin (233 / 400 : ℝ) := by
    linarith [hs.1]
  have hsU : Real.sin (233 / 400 : ℝ) ≤ (5503 / 10000 : ℝ) := by
    linarith [hs.2]
  have hcL : (8243 / 10000 : ℝ) ≤ Real.cos (233 / 400 : ℝ) := by
    linarith [hc.1]
  have hs₀ : 0 ≤ Real.sin (233 / 400 : ℝ) :=
    le_trans (by norm_num) hsL
  have hss :
      Real.sin (233 / 400 : ℝ) * Real.sin (233 / 400 : ℝ) ≤
        (5503 / 10000 : ℝ) * (5503 / 10000 : ℝ) :=
    mul_le_mul hsU hsU hs₀ (by norm_num)
  have hc₂ :
      (3943 / 10000 : ℝ) ≤ Real.cos (2 * (233 / 400 : ℝ)) := by
    rw [Real.cos_two_mul]
    nlinarith only [hss, Real.sin_sq_add_cos_sq (233 / 400 : ℝ)]
  have hsc :
      (5488 / 10000 : ℝ) * (8243 / 10000 : ℝ) ≤
        Real.sin (233 / 400 : ℝ) * Real.cos (233 / 400 : ℝ) :=
    mul_le_mul hsL hcL (by norm_num) hs₀
  have hs₂ :
      (9047 / 10000 : ℝ) ≤ Real.sin (2 * (233 / 400 : ℝ)) := by
    rw [Real.sin_two_mul]
    nlinarith only [hsc]
  have hs₂₀ : 0 ≤ Real.sin (2 * (233 / 400 : ℝ)) :=
    le_trans (by norm_num) hs₂
  have hc₂₀ : 0 ≤ Real.cos (2 * (233 / 400 : ℝ)) :=
    le_trans (by norm_num) hc₂
  have hsc₂ :
      (9047 / 10000 : ℝ) * (3943 / 10000 : ℝ) ≤
        Real.sin (2 * (233 / 400 : ℝ)) *
          Real.cos (2 * (233 / 400 : ℝ)) :=
    mul_le_mul hs₂ hc₂ (by norm_num) hs₂₀
  have hcc₂ :
      (3943 / 10000 : ℝ) * (3943 / 10000 : ℝ) ≤
        Real.cos (2 * (233 / 400 : ℝ)) *
          Real.cos (2 * (233 / 400 : ℝ)) :=
    mul_le_mul hc₂ hc₂ (by norm_num) hc₂₀
  constructor
  · rw [show (233 / 100 : ℝ) = 2 * (2 * (233 / 400 : ℝ)) by norm_num,
      Real.sin_two_mul]
    nlinarith only [hsc₂]
  · rw [show (233 / 100 : ℝ) = 2 * (2 * (233 / 400 : ℝ)) by norm_num,
      Real.cos_two_mul]
    nlinarith only [hcc₂]

private lemma beam_endpoint_exp_lower :
    (9 : ℝ) ≤ Real.exp (233 / 100 : ℝ) := by
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hp : (27 / 10 : ℝ) ^ 9 ≤ Real.exp 1 ^ 9 :=
    pow_le_pow_left₀ (by norm_num) he 9
  have h9 : Real.exp (9 : ℝ) = Real.exp 1 ^ 9 := by
    calc
      Real.exp (9 : ℝ) =
          Real.exp (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℝ) := by
        norm_num
      _ = Real.exp 1 ^ 9 := by
        simp only [Real.exp_add]
        ring
  have h4 :
      Real.exp (233 / 25 : ℝ) = Real.exp (233 / 100 : ℝ) ^ 4 := by
    calc
      Real.exp (233 / 25 : ℝ) =
          Real.exp
            ((233 / 100 : ℝ) + 233 / 100 + 233 / 100 + 233 / 100) := by
        norm_num
      _ = Real.exp (233 / 100 : ℝ) ^ 4 := by
        simp only [Real.exp_add]
        ring
  have hcomparison :
      Real.exp 1 ^ 9 ≤ Real.exp (233 / 100 : ℝ) ^ 4 := by
    rw [← h9, ← h4]
    exact Real.exp_le_exp.mpr (by norm_num)
  have hlarge : (9 : ℝ) ^ 4 < Real.exp (233 / 100 : ℝ) ^ 4 :=
    (show (9 : ℝ) ^ 4 < (27 / 10 : ℝ) ^ 9 by norm_num).trans_le
      (hp.trans hcomparison)
  by_contra hn
  have hsmall : Real.exp (233 / 100 : ℝ) ≤ 9 :=
    (lt_of_not_ge hn).le
  have hpow :=
    pow_le_pow_left₀ (Real.exp_pos (233 / 100 : ℝ)).le hsmall 4
  exact (not_lt_of_ge hpow) hlarge

/-- The single numerical endpoint certificate still needed. -/
private lemma beam_weight_endpoint_pos :
    0 < beamWeight 1 (233 / 100 : ℝ) := by
  have htrig := beam_endpoint_trig_bounds
  have hexp := beam_endpoint_exp_lower
  have hcancel :
      Real.exp (233 / 100 : ℝ) * Real.exp (-(233 / 100 : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsmall : Real.exp (-(233 / 100 : ℝ)) ≤ (1 / 9 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hexp
      (Real.exp_pos (-(233 / 100 : ℝ))).le
    rw [hcancel] at hh
    linarith
  have hcos := mul_le_mul_of_nonneg_right htrig.2
    (Real.cosh_pos (233 / 100 : ℝ)).le
  have hsin := mul_le_mul_of_nonneg_right htrig.1
    (Real.sinh_nonneg_iff.mpr (by norm_num : (0 : ℝ) ≤ 233 / 100))
  simp only [Real.cosh_eq, Real.sinh_eq] at hcos hsin
  simp only [beamWeight, one_mul, Real.cosh_eq, Real.sinh_eq]
  nlinarith only [hcos, hsin, hexp, hsmall]

/-- The remaining numerical and trigonometric positivity certificate. -/
private lemma beam_weight_pos (y : ℝ) (hy : y ∈ uIcc (-1 : ℝ) 1) :
    0 < beamWeight (233 / 100 : ℝ) y := by
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
  have habs : |y| ≤ (1 : ℝ) := abs_le.mpr ⟨hy.1, hy.2⟩
  let x : ℝ := (233 / 100 : ℝ) * |y|
  have hx₀ : 0 ≤ x := by
    dsimp only [x]
    exact mul_nonneg (by norm_num) (abs_nonneg y)
  have hx₁ : x ≤ (233 / 100 : ℝ) := by
    dsimp only [x]
    nlinarith only [habs]
  have heq : beamWeight (233 / 100 : ℝ) y = beamWeight 1 x := by
    dsimp only [x]
    by_cases hy₀ : 0 ≤ y
    · simp only [beamWeight, abs_of_nonneg hy₀, one_mul]
    · simp only [beamWeight, abs_of_neg (lt_of_not_ge hy₀),
        one_mul, mul_neg, Real.cos_neg, Real.cosh_neg,
        Real.sin_neg, Real.sinh_neg, neg_mul_neg, neg_mul, neg_neg]
  rw [heq]
  by_cases hxπ : x ≤ Real.pi / 2
  · exact beam_weight_initial_pos x hx₀ hxπ
  · have hxlow : Real.pi / 2 ≤ x := by linarith
    have hend : Real.pi / 2 ≤ (233 / 100 : ℝ) := by
      linarith [Real.pi_lt_four]
    exact lt_of_lt_of_le beam_weight_endpoint_pos
      (beam_weight_terminal_antitone
        ⟨hxlow, hx₁⟩ ⟨hend, le_rfl⟩ hx₁)

/-- The inequality of the clamped beam. The best constant is `31.285…`. -/
theorem beam {v : ℝ → ℂ} (hv : ContDiff ℝ 2 v) (h₁ : v (-1) = 0) (h₂ : v 1 = 0) (h₃ : deriv v (-1) = 0) (h₄ : deriv v 1 = 0) :
    29.4 * ∫ y in (-1 : ℝ)..1, ‖v y‖ ^ 2 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv (deriv v) y‖ ^ 2 := by
  have hd (y : ℝ) (hy : y ∈ uIcc (-1 : ℝ) 1) :=
    beam_coeff_deriv (233 / 100 : ℝ) y
      (ne_of_gt (beam_weight_pos y hy))
  have hstrong :=
    beam_factorization_bound
      (κ := (233 / 100 : ℝ) ^ 4)
      (p := beamP (233 / 100 : ℝ))
      (q := beamQ (233 / 100 : ℝ))
      (m := beamM (233 / 100 : ℝ))
      hv h₁ h₂ h₃ h₄
      (fun y hy => (hd y hy).1)
      (fun y hy => (hd y hy).2.1)
      (fun y hy => (hd y hy).2.2)
  have hnonneg : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖v y‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num)
      (fun y _ => sq_nonneg _)
  have hconstant : (29.4 : ℝ) ≤ (233 / 100 : ℝ) ^ 4 := by
    norm_num
  exact (mul_le_mul_of_nonneg_right hconstant hnonneg).trans hstrong

private lemma interpolation_quadratic_bound {A B C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C) :
    B ^ 2 ≤ A * C := by
  by_cases hA0 : A = 0
  · by_cases hB0 : B = 0
    · simp [hA0, hB0]
    · have ht := h (-(C + 1) / B)
      have hcancel :
          2 * B * (-(C + 1) / B) = -2 * (C + 1) := by
        field_simp [hB0] <;> ring
      simp only [hA0, zero_mul, zero_add] at ht
      rw [hcancel] at ht
      linarith
  · have ht := mul_nonneg hA (h (-B / A))
    have hcancel :
        A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) =
          A * C - B ^ 2 := by
      field_simp [hA0] <;> ring
    rw [hcancel] at ht
    linarith

private lemma interpolation_integral_cauchy_schwarz
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, f x ^ 2) * ∫ x in a..b, g x ^ 2 := by
  apply interpolation_quadratic_bound
  · exact intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg (f x))
  · exact intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg (g x))
  · intro t
    have ht₁ :
        IntervalIntegrable (fun x : ℝ => t ^ 2 * f x ^ 2) volume a b :=
      (continuous_const.mul (hf.pow 2)).intervalIntegrable a b
    have ht₂ :
        IntervalIntegrable (fun x : ℝ => (2 * t) * (f x * g x)) volume a b :=
      (continuous_const.mul (hf.mul hg)).intervalIntegrable a b
    have hg₂ :
        IntervalIntegrable (fun x : ℝ => g x ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable a b
    calc
      0 ≤ ∫ x in a..b, (t * f x + g x) ^ 2 :=
        intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
      _ = ∫ x in a..b,
          t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x) + g x ^ 2 := by
        congr 1
        funext x
        ring
      _ = (∫ x in a..b, f x ^ 2) * t ^ 2 +
          2 * (∫ x in a..b, f x * g x) * t +
          ∫ x in a..b, g x ^ 2 := by
        rw [intervalIntegral.integral_add (ht₁.add ht₂) hg₂,
          intervalIntegral.integral_add ht₁ ht₂,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
        ring

/-- The integration-by-parts step needed for interpolation. -/
private lemma interpolation_energy_bound {v : ℝ → ℂ}
    (hv : ContDiff ℝ 2 v) (h₁ : v (-1) = 0) (h₂ : v 1 = 0) :
    (∫ y in (-1 : ℝ)..1, ‖deriv v y‖ ^ 2) ≤
      ∫ y in (-1 : ℝ)..1, ‖v y‖ * ‖deriv (deriv v) y‖ := by
  have hv' : ContDiff ℝ 1 (deriv v) :=
    (contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ ((1 : ℕ∞ω) + 1) v by
        convert hv using 1 <;> norm_num)).2.2
  have hv₂ : Continuous (deriv (deriv v)) :=
    hv'.continuous_deriv (by norm_num)
  have hdv (y : ℝ) : HasDerivAt v (deriv v y) y :=
    (hv.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hdv' (y : ℝ) :
      HasDerivAt (deriv v) (deriv (deriv v) y) y :=
    (hv'.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hsq : Continuous (fun y : ℝ => ‖deriv v y‖ ^ 2) :=
    hv'.continuous.norm.pow 2
  have hcross :
      Continuous (fun y : ℝ => inner ℝ (v y) (deriv (deriv v) y)) :=
    hv.continuous.inner hv₂
  have hder (y : ℝ) :
      HasDerivAt (fun x : ℝ => inner ℝ (v x) (deriv v x))
        (‖deriv v y‖ ^ 2 + inner ℝ (v y) (deriv (deriv v) y)) y := by
    simpa only [real_inner_self_eq_norm_sq, add_comm] using
      (HasDerivAt.inner ℝ (hdv y) (hdv' y))
  have hid :
      (∫ y in (-1 : ℝ)..1,
        ‖deriv v y‖ ^ 2 + inner ℝ (v y) (deriv (deriv v) y)) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (-1 : ℝ)) (b := 1)
      (fun y _ => hder y)
      ((hsq.add hcross).intervalIntegrable (-1) 1)
    simpa only [h₁, h₂, inner_zero_left, sub_self] using hftc
  rw [intervalIntegral.integral_add
    (hsq.intervalIntegrable (-1) 1)
    (hcross.intervalIntegrable (-1) 1)] at hid
  have hmajor :
      (∫ y in (-1 : ℝ)..1,
        -inner ℝ (v y) (deriv (deriv v) y)) ≤
      ∫ y in (-1 : ℝ)..1, ‖v y‖ * ‖deriv (deriv v) y‖ := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hcross.neg.intervalIntegrable (-1) 1)
      ((hv.continuous.norm.mul hv₂.norm).intervalIntegrable (-1) 1)
    intro y _
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  rw [intervalIntegral.integral_neg] at hmajor
  linarith

/-- The norm of the first derivative is at most the geometric mean of the norms of the function and of its second derivative. -/
theorem interpolation {v : ℝ → ℂ} (hv : ContDiff ℝ 2 v) (h₁ : v (-1) = 0) (h₂ : v 1 = 0) :
    (∫ y in (-1 : ℝ)..1, ‖deriv v y‖ ^ 2) ^ 2 ≤
      (∫ y in (-1 : ℝ)..1, ‖v y‖ ^ 2) * ∫ y in (-1 : ℝ)..1, ‖deriv (deriv v) y‖ ^ 2 := by
  have hv' : ContDiff ℝ 1 (deriv v) :=
    (contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ ((1 : ℕ∞ω) + 1) v by
        convert hv using 1 <;> norm_num)).2.2
  have hv₂ : Continuous (deriv (deriv v)) :=
    hv'.continuous_deriv (by norm_num)
  have hnonneg : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv v y‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun y _ => sq_nonneg _)
  have hbound := interpolation_energy_bound hv h₁ h₂
  have hsquare :
      (∫ y in (-1 : ℝ)..1, ‖deriv v y‖ ^ 2) ^ 2 ≤
        (∫ y in (-1 : ℝ)..1, ‖v y‖ * ‖deriv (deriv v) y‖) ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hbound)
      (add_nonneg hnonneg (le_trans hnonneg hbound))
    nlinarith only [hprod]
  exact hsquare.trans
    (interpolation_integral_cauchy_schwarz
      (a := (-1 : ℝ)) (b := 1) (by norm_num)
      hv.continuous.norm hv₂.norm)

end ShearStability.Couette
