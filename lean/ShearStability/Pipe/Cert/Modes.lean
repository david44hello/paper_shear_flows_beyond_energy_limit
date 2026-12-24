-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Radial
public import ShearStability.Numbers.Cert.Modes

/-!
# The energy of one wavevector in the pipe

A field with the factor `exp (i (a x + m ϑ))` has the components `U` (stream), `V` (radius) and `W = i w` (angle), functions of the radius. The kernel computes the form of
such a field from the numbers `a = A / d` and `m`. The variables are quotients by powers of `1 - r²`. For `m = 1` they are `r V`, `U` and `V + W`, for `m = 0` they
are `V`, `r U` and `W`, else `V`, `U` and `W`. All of them vanish on the axis. The form is affine in `A` and `A²`, so two checks with one certificate cover an interval of `a`.
-/

@[expose] public section

open MeasureTheory Set Complex
open scoped ComplexConjugate

namespace ShearStability.Cert

open Row

/-- The radial part of a divergence free field with the wave numbers `a` and `m`, zero near the wall. -/
structure IsPipeMode (a : ℝ) (m : ℤ) (U V W : ℝ → ℂ) : Prop where
  smooth_U : ContDiff ℝ 1 U
  smooth_V : ContDiff ℝ 1 V
  smooth_W : ContDiff ℝ 1 W
  zero_U : ZeroNearWalls U
  zero_V : ZeroNearWalls V
  zero_W : ZeroNearWalls W
  div : ∀ r : ℝ, r * deriv V r = -V r - m * W r - I * a * r * U r
  axis_U : m ≠ 0 → U 0 = 0
  axis_V : m ≠ 1 → m ≠ -1 → V 0 = 0
  axis_W : m ≠ 1 → m ≠ -1 → W 0 = 0
  axis_one : m = 1 → V 0 + W 0 = 0

/-- `r` times the density of the energy: dissipation, production with the weight `T`, minus `r (Sx |U|² + Sp (|V|² + |W|²))`. -/
noncomputable def radForm (ν : ℝ) (T Sx Sp : ℝ → ℝ) (a : ℝ) (m : ℤ) (U V W : ℝ → ℂ) (r : ℝ) : ℝ :=
  ν * (‖r * deriv U r‖ ^ 2 + ‖r * deriv V r‖ ^ 2 + ‖r * deriv W r‖ ^ 2 + m ^ 2 * ‖U r‖ ^ 2 + ‖m * V r + W r‖ ^ 2 + ‖m * W r + V r‖ ^ 2 +
    a ^ 2 * r ^ 2 * (‖U r‖ ^ 2 + ‖V r‖ ^ 2 + ‖W r‖ ^ 2)) + r ^ 2 * (T r * (U r * conj (V r)).re - Sx r * ‖U r‖ ^ 2 - Sp r * (‖V r‖ ^ 2 + ‖W r‖ ^ 2))

/-- The energy of every field with the wave numbers `a` and `m` is nonnegative. -/
def ModePos (ν : ℝ) (T Sx Sp : ℝ → ℝ) (a : ℝ) (m : ℤ) : Prop :=
  ∀ (U V W : ℝ → ℂ) (D : ℝ → ℝ), IsPipeMode a m U V W → ContinuousOn D (Icc 0 1) → (∀ r ∈ Ioo (0 : ℝ) 1, r * D r = radForm ν T Sx Sp a m U V W r) →
    0 ≤ ∫ r in (0 : ℝ)..1, D r

/-! ## The computed forms -/

/-- `1 - r²`, `r²`, and the powers -/
noncomputable def om1 : Row := cons 1 0 (cons 0 0 (cons 0 1 nil))
noncomputable def om2 : Row := cons 1 0 (cons 0 0 (cons 0 2 (cons 0 0 (cons 1 0 nil))))
noncomputable def om3 : Row := cons 1 0 (cons 0 0 (cons 0 3 (cons 0 0 (cons 3 0 (cons 0 0 (cons 0 1 nil))))))
noncomputable def om4 : Row := cons 1 0 (cons 0 0 (cons 0 4 (cons 0 0 (cons 6 0 (cons 0 0 (cons 0 4 (cons 0 0 (cons 1 0 nil))))))))
noncomputable def r1 (p : Row) : Row := cons 0 0 p
noncomputable def r2 (p : Row) : Row := cons 0 0 (cons 0 0 p)
noncomputable def cst (p n : ℕ) : Row := cons p n nil

@[simp] theorem ev_om1 (r : ℝ) : ev om1 r = 1 - r ^ 2 := by simp [om1]; ring
@[simp] theorem ev_om2 (r : ℝ) : ev om2 r = (1 - r ^ 2) ^ 2 := by simp [om2]; ring
@[simp] theorem ev_om3 (r : ℝ) : ev om3 r = (1 - r ^ 2) ^ 3 := by simp [om3]; ring
@[simp] theorem ev_om4 (r : ℝ) : ev om4 r = (1 - r ^ 2) ^ 4 := by simp [om4]; ring
@[simp] theorem ev_r1 (p : Row) (r : ℝ) : ev (r1 p) r = r * ev p r := by simp [r1]
@[simp] theorem ev_r2 (p : Row) (r : ℝ) : ev (r2 p) r = r ^ 2 * ev p r := by simp [r2]; ring
@[simp] theorem ev_cst (p n : ℕ) (r : ℝ) : ev (cst p n) r = p - n := by simp [cst]

/-- The sum over the real and the imaginary part of `V` (0, 1), `U` (2, 3), `W` (4, 5), and the product `U_r V_i - U_i V_r`. -/
noncomputable def sixForm (vv uu ww vu vw uw pr : Row) : Form :=
  .cons 0 0 vv <| .cons 1 1 vv <| .cons 2 2 uu <| .cons 3 3 uu <| .cons 4 4 ww <| .cons 5 5 ww <| .cons 0 2 vu <| .cons 1 3 vu <|
    .cons 0 4 vw <| .cons 1 5 vw <| .cons 2 4 uw <| .cons 3 5 uw <| .cons 1 2 pr <| .cons 0 3 (scale 0 1 pr) .nil

noncomputable def sixVal (vv uu ww vu vw uw pr : ℝ) (x : ℕ → ℝ) : ℝ :=
  vv * (x 0 ^ 2 + x 1 ^ 2) + uu * (x 2 ^ 2 + x 3 ^ 2) + ww * (x 4 ^ 2 + x 5 ^ 2) + vu * (x 0 * x 2 + x 1 * x 3) + vw * (x 0 * x 4 + x 1 * x 5) +
    uw * (x 2 * x 4 + x 3 * x 5) + pr * (x 1 * x 2 - x 0 * x 3)

theorem val_sixForm (r : ℝ) (x : ℕ → ℝ) (vv uu ww vu vw uw pr : Row) :
    Form.val r x (sixForm vv uu ww vu vw uw pr) = sixVal (ev vv r) (ev uu r) (ev ww r) (ev vu r) (ev vw r) (ev uw r) (ev pr r) x := by
  simp only [sixForm, Form.val, ev_scale, sixVal]; push_cast; ring

/-- The numbers of a form: `κ`, `d`, `m`, `A`, a constant row for `A²`, and the rows of the weight, `Sx`, `Sp`, scaled. `t = κ A² - Sp`. -/
noncomputable def tRow (κ : ℕ) (B sp : Row) : Row := add (scale κ 0 B) (scale 0 1 sp)

/-- `m ≥ 2` -/
noncomputable def formHigh (κ d m A : ℕ) (B wt sx sp : Row) : Form :=
  sixForm (add (scale (κ * d ^ 2 * (m ^ 2 + 2)) 0 om4) (mul om4 (r2 (tRow κ B sp))))
    (mul om2 (add (cst (κ * d ^ 4 * m ^ 2) 0) (r2 (add (scale (2 * κ * d ^ 2) 0 B) (scale 0 1 sx)))))
    (add (scale (κ * d ^ 2 * (2 * m ^ 2 + 1)) 0 om2) (mul om2 (r2 (tRow κ B sp))))
    (r1 (scale 0 (2 * κ * d ^ 2 * A) om3)) (scale (6 * κ * d ^ 2 * m) 0 om3) (r1 (scale 0 (2 * κ * d ^ 2 * m * A) om2)) (mul om3 (r2 wt))

/-- `m = 1` -/
noncomputable def formOne (κ d A : ℕ) (B wt sx sp : Row) : Form :=
  sixForm (scale 2 0 (mul om4 (tRow κ B sp)))
    (mul om2 (add (cst (κ * d ^ 4) 0) (r2 (add (scale (2 * κ * d ^ 2) 0 B) (scale 0 1 sx)))))
    (add (scale (3 * κ * d ^ 2) 0 om2) (mul om2 (r2 (tRow κ B sp))))
    nil (r1 (scale 0 2 (mul om3 (tRow κ B sp)))) (r1 (scale 0 (2 * κ * d ^ 2 * A) om2)) (mul om3 (r1 wt))

/-- `m = 0` -/
noncomputable def formZero (κ d A : ℕ) (B wt sx sp : Row) : Form :=
  sixForm (add (scale (2 * κ * d ^ 2) 0 om4) (mul om4 (r2 (tRow κ B sp)))) (mul om2 (add (scale (2 * κ * d ^ 2) 0 B) (scale 0 1 sx)))
    (add (scale (κ * d ^ 2) 0 om2) (mul om2 (r2 (tRow κ B sp)))) (scale 0 (2 * κ * d ^ 2 * A) om3) nil nil (mul om3 (r1 wt))

noncomputable def lin1 (a : ℕ) (p : Row) : Lin := .cons a p .nil
noncomputable def lin2 (a : ℕ) (p : Row) (b : ℕ) (q : Row) : Lin := .cons a p (.cons b q .nil)
noncomputable def lin3 (a : ℕ) (p : Row) (b : ℕ) (q : Row) (c : ℕ) (s : Row) : Lin := .cons a p (.cons b q (.cons c s .nil))

/-- `2 r²`, `5 r² - 1`, `3 r² - 1`, `3 r² + 1`, `r² + 1` -/
noncomputable def k2 : Row := cons 0 0 (cons 0 0 (cons 2 0 nil))
noncomputable def k51 : Row := cons 0 1 (cons 0 0 (cons 5 0 nil))
noncomputable def k31 : Row := cons 0 1 (cons 0 0 (cons 3 0 nil))
noncomputable def k13 : Row := cons 1 0 (cons 0 0 (cons 3 0 nil))
noncomputable def k11 : Row := cons 1 0 (cons 0 0 (cons 1 0 nil))

noncomputable def rowsHigh (m A : ℕ) : List Lin :=
  [lin3 0 k51 2 (r1 (cst A 0)) 4 (cst 0 m), lin3 1 k51 3 (r1 (cst A 0)) 5 (cst 0 m), lin1 2 k2, lin1 3 k2, lin1 4 k2, lin1 5 k2]
noncomputable def rowsOne (A : ℕ) : List Lin :=
  [lin3 0 k13 2 (r2 (cst A 0)) 4 (r1 (cst 0 1)), lin3 1 k13 3 (r2 (cst A 0)) 5 (r1 (cst 0 1)), lin1 2 k2, lin1 3 k2,
    lin2 4 k31 2 (r1 (scale A 0 om1)), lin2 5 k31 3 (r1 (scale A 0 om1))]
noncomputable def rowsZero (A : ℕ) : List Lin :=
  [lin2 0 k51 2 (cst A 0), lin2 1 k51 3 (cst A 0), lin1 2 k11, lin1 3 k11, lin1 4 k2, lin1 5 k2]

/-- The multipliers of the controls. -/
noncomputable def ctlNums (d : ℕ) : List ℕ := [0, 0, 1, 1, d ^ 2, d ^ 2]

noncomputable def checkHigh (κ d m A : ℕ) (B : Row) (G e : ℕ) (hs : List ℕ) (wt sx sp : Row) (C : Form) : Bool :=
  checkR 6 G e (4 * κ * d ^ 4) hs (ctlNums d) [] (rowsHigh m A) (formHigh κ d m A B wt sx sp) C
noncomputable def checkOne (κ d A : ℕ) (B : Row) (G e : ℕ) (hs : List ℕ) (wt sx sp : Row) (C : Form) : Bool :=
  checkR 6 G e (4 * κ * d ^ 4) hs (ctlNums d) [] (rowsOne A) (formOne κ d A B wt sx sp) C
noncomputable def checkZero (κ d A : ℕ) (B : Row) (G e : ℕ) (hs : List ℕ) (wt sx sp : Row) (C : Form) : Bool :=
  checkR 6 G e (4 * κ * d ^ 4) hs (ctlNums d) [false, false, true, true, false, false] (rowsZero A) (formZero κ d A B wt sx sp) C

/-! ## Soundness -/

/-- The scaled rows of the weights. -/
structure PipeNums (κ d : ℕ) (ν : ℝ) (T Sx Sp : ℝ → ℝ) (wt sx sp : Row) : Prop where
  hκ : 0 < κ
  hd : 0 < d
  hν : 0 < ν
  wt : ∀ r, ev wt r * ν = κ * d ^ 3 * T r
  sx : ∀ r, ev sx r * ν = κ * d ^ 4 * Sx r
  sp : ∀ r, ev sp r * ν = κ * d ^ 2 * Sp r

theorem order_cases (a : ℕ) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ 6 ≤ a := by omega

theorem wall_ne {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]

/-- The quotient of the function number `a`. -/
noncomputable def quo (f : ℕ → ℝ → ℝ) (r : ℝ) (a : ℕ) : ℝ := f a r / (1 - r ^ 2) ^ order a

/-- The function is zero near `1`. -/
def ZeroNearOne (f : ℝ → ℝ) : Prop := ∃ ρ < 1, ∀ y, ρ ≤ y → f y = 0

theorem ZeroNearWalls.one {f : ℝ → ℝ} (h : ZeroNearWalls f) : ZeroNearOne f := by
  obtain ⟨ρ, h1, h2⟩ := h
  exact ⟨ρ, h1, fun y hy => h2 y (hy.trans (le_abs_self y))⟩

theorem continuousOn_div_one {f : ℝ → ℝ} (hf : Continuous f) (h0 : ZeroNearOne f) (m : ℕ) : ContinuousOn (fun y => f y / (1 - y ^ 2) ^ m) (Icc 0 1) := by
  obtain ⟨ρ, h1, h2⟩ := h0
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  rcases hy.2.lt_or_eq with h | h
  · refine hf.continuousAt.div (by fun_prop) (pow_ne_zero _ ?_)
    nlinarith [hy.1]
  · subst h
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [lt_mem_nhds h1] with y hy
    rw [h2 y (le_of_lt hy), zero_div]

/-- The check for functions with zeros at the wall. -/
theorem nonneg_of_family {mult : ℕ} {ms : List ℕ} {fl : List Bool} {rows₁ rows₂ : List Lin} {F₁ F₂ C : Form}
    (h₁ : Pointwise mult ms fl rows₁ F₁ C) (h₂ : Pointwise mult ms fl rows₂ F₂ C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    {f c : ℕ → ℝ → ℝ} {D : ℝ → ℝ} {N : ℝ} (hN : 0 < N) (hf : ∀ a, ContDiff ℝ 1 (f a)) (hz : ∀ a, ZeroNearOne (f a)) (h0 : ∀ a, f a 0 = 0)
    (hfree : ∀ r, Free ms fun a => c a r) (hD : ContinuousOn D (Icc 0 1))
    (hrow : ∀ a, ∀ r ∈ Ioo (0 : ℝ) 1, s * Lin.val r (quo f r) (rowAt rows₁ a) + t * Lin.val r (quo f r) (rowAt rows₂ a) + fac fl r a * c a r =
      r * ((1 - r ^ 2) * deriv (f a) r / (1 - r ^ 2) ^ order a + 2 * order a * r * quo f r a))
    (hF : ∀ r ∈ Ioo (0 : ℝ) 1, s * Form.val r (quo f r) F₁ + t * Form.val r (quo f r) F₂ + ctl mult ms (fun a => c a r) ≤ N * (r * D r)) :
    0 ≤ ∫ r in (0 : ℝ)..1, D r := by
  have key : 0 ≤ ∫ r in (0 : ℝ)..1, N * D r := by
    refine integral_nonneg_of_two h₁ h₂ hs ht hst (x := fun a r => quo f r a) (c := c) (fun a => ?_) (fun a => ?_) hfree (continuousOn_const.mul hD) (fun a r hr => ?_)
      fun r hr => ?_
    · exact continuousOn_div_one (hf a).continuous (hz a) _
    · simp only [quo, h0 a, zero_div]
    · have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
      refine (hasDerivAt_div_wall (((hf a).differentiable (by norm_num)) r).hasDerivAt (order a) hr').congr_deriv ?_
      have e := hrow a r hr
      change _ = (s * Lin.val r (quo f r) (rowAt rows₁ a) + t * Lin.val r (quo f r) (rowAt rows₂ a) + fac fl r a * c a r) / _
      rw [e]
      have h1 := hr.1.ne'
      have h2 := wall_ne hr
      change _ = r * ((1 - r ^ 2) * deriv (f a) r / (1 - r ^ 2) ^ order a + 2 * order a * r * (f a r / (1 - r ^ 2) ^ order a)) / _
      rw [mul_div_mul_left _ _ h1]
    · have := hF r hr
      calc _ ≤ N * (r * D r) := this
        _ = r * (N * D r) := by ring
  rw [intervalIntegral.integral_const_mul] at key
  exact (mul_nonneg_iff_of_pos_left hN).1 key

variable {a : ℝ} {m : ℤ} {U V W : ℝ → ℂ}

theorem IsPipeMode.div_re (h : IsPipeMode a m U V W) (r : ℝ) : r * deriv (fun r => (V r).re) r = -(V r).re - m * (W r).re + a * r * (U r).im := by
  have e := congrArg Complex.re (h.div r)
  rw [deriv_re h.smooth_V]
  simpa using e

theorem IsPipeMode.div_im (h : IsPipeMode a m U V W) (r : ℝ) : r * deriv (fun r => (V r).im) r = -(V r).im - m * (W r).im - a * r * (U r).re := by
  have e := congrArg Complex.im (h.div r)
  have h1 : deriv (fun r => (V r).im) r = (deriv V r).im :=
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (h.smooth_V.differentiable (by norm_num) r).hasDerivAt)).deriv
  rw [h1]
  simpa using e

theorem ZeroNearWalls.mul_left {f g : ℝ → ℝ} (hf : ZeroNearWalls f) : ZeroNearWalls fun y => g y * f y := by
  obtain ⟨ρ, h1, h2⟩ := hf
  exact ⟨ρ, h1, fun y hy => by simp [h2 y hy]⟩

theorem ZeroNearWalls.add' {f g : ℝ → ℝ} (hf : ZeroNearWalls f) (hg : ZeroNearWalls g) : ZeroNearWalls fun y => f y + g y := by
  obtain ⟨ρ, h1, h2⟩ := hf
  obtain ⟨ρ', h1', h2'⟩ := hg
  exact ⟨max ρ ρ', max_lt h1 h1', fun y hy => by simp [h2 y ((le_max_left _ _).trans hy), h2' y ((le_max_right _ _).trans hy)]⟩

/-- `radForm` in real terms. -/
theorem radForm_real (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W) (ν : ℝ) (T Sx Sp : ℝ → ℝ) (r : ℝ) :
    radForm ν T Sx Sp a m U V W r = ν * ((r * (deriv U r).re) ^ 2 + (r * (deriv U r).im) ^ 2 + (r * (deriv V r).re) ^ 2 + (r * (deriv V r).im) ^ 2 +
      (r * (deriv W r).re) ^ 2 + (r * (deriv W r).im) ^ 2 + m ^ 2 * ((U r).re ^ 2 + (U r).im ^ 2) + (m * (V r).re + (W r).re) ^ 2 + (m * (V r).im + (W r).im) ^ 2 +
      (m * (W r).re + (V r).re) ^ 2 + (m * (W r).im + (V r).im) ^ 2 + a ^ 2 * r ^ 2 * ((U r).re ^ 2 + (U r).im ^ 2 + ((V r).re ^ 2 + (V r).im ^ 2) +
        ((W r).re ^ 2 + (W r).im ^ 2))) + r ^ 2 * (T r * ((U r).re * (V r).re + (U r).im * (V r).im) - Sx r * ((U r).re ^ 2 + (U r).im ^ 2) -
        Sp r * ((V r).re ^ 2 + (V r).im ^ 2 + ((W r).re ^ 2 + (W r).im ^ 2))) := by
  simp only [radForm, norm_sq_eq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
    Complex.intCast_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The real functions of a mode with `m ≥ 2`. -/
noncomputable def funHigh (d : ℝ) (U V W : ℝ → ℂ) : ℕ → ℝ → ℝ
  | 0 => fun r => d * (V r).re
  | 1 => fun r => d * (V r).im
  | 2 => fun r => (U r).im
  | 3 => fun r => -(U r).re
  | 4 => fun r => d * (W r).re
  | 5 => fun r => d * (W r).im
  | _ => fun _ => 0

/-- The free derivatives. -/
noncomputable def ctlFun (d : ℝ) (U W : ℝ → ℂ) : ℕ → ℝ → ℝ
  | 2 => fun r => r * (deriv U r).im
  | 3 => fun r => -(r * (deriv U r).re)
  | 4 => fun r => d * (r * (deriv W r).re)
  | 5 => fun r => d * (r * (deriv W r).im)
  | _ => fun _ => 0

theorem free_ctlNums {d : ℕ} (hd : 0 < d) (U W : ℝ → ℂ) (r : ℝ) : Free (ctlNums d) fun a => ctlFun d U W a r := by
  have : d ^ 2 ≠ 0 := by positivity
  exact ⟨fun _ => rfl, fun _ => rfl, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num), fun h => absurd h this, fun h => absurd h this, trivial⟩

theorem ctl_ctlNums {κ d : ℕ} (hd : 0 < d) (U W : ℝ → ℂ) (r : ℝ) : ctl (4 * κ * d ^ 4) (ctlNums d) (fun a => ctlFun d U W a r) =
    κ * d ^ 4 * ((r * (deriv U r).re) ^ 2 + (r * (deriv U r).im) ^ 2 + (r * (deriv W r).re) ^ 2 + (r * (deriv W r).im) ^ 2) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  simp only [ctl, ctlNums, tl, ctlFun]
  push_cast
  field_simp
  ring

theorem deriv_im' {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (y : ℝ) : deriv (fun y => (f y).im) y = (deriv f y).im :=
  ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hf.differentiable (by norm_num) y).hasDerivAt)).deriv

theorem contDiff_funHigh (h : IsPipeMode a m U V W) (d : ℝ) : ∀ i, ContDiff ℝ 1 (funHigh d U V W i)
  | 0 => contDiff_const.mul (contDiff_re h.smooth_V)
  | 1 => contDiff_const.mul (contDiff_im h.smooth_V)
  | 2 => contDiff_im h.smooth_U
  | 3 => (contDiff_re h.smooth_U).neg
  | 4 => contDiff_const.mul (contDiff_re h.smooth_W)
  | 5 => contDiff_const.mul (contDiff_im h.smooth_W)
  | _ + 6 => contDiff_const

theorem ZeroNearWalls.neg' {f : ℝ → ℝ} (hf : ZeroNearWalls f) : ZeroNearWalls fun y => -f y := by
  obtain ⟨ρ, h1, h2⟩ := hf
  exact ⟨ρ, h1, fun y hy => by simp [h2 y hy]⟩

theorem zero_funHigh (h : IsPipeMode a m U V W) (d : ℝ) : ∀ i, ZeroNearWalls (funHigh d U V W i)
  | 0 => h.zero_V.re.const_mul d
  | 1 => h.zero_V.im.const_mul d
  | 2 => h.zero_U.im
  | 3 => h.zero_U.re.neg'
  | 4 => h.zero_W.re.const_mul d
  | 5 => h.zero_W.im.const_mul d
  | _ + 6 => ⟨0, one_pos, fun _ _ => rfl⟩

theorem rowAt_ge : ∀ (rows : List Lin) (i : ℕ), rows.length ≤ i → rowAt rows i = .nil
  | [], _, _ => rfl
  | _ :: rows, 0, h => by simp at h
  | _ :: rows, i + 1, h => rowAt_ge rows i (by simpa using h)

theorem val_k2 (r : ℝ) (x : ℕ → ℝ) (i : ℕ) : Lin.val r x (lin1 i k2) = 2 * r ^ 2 * x i := by
  rw [lin1, Lin.val, Lin.val, k2]; simp only [ev_cons, ev_nil]; push_cast; ring

theorem val_rowsHigh (m A : ℕ) (r : ℝ) (x : ℕ → ℝ) :
    Lin.val r x (rowAt (rowsHigh m A) 0) = (5 * r ^ 2 - 1) * x 0 + r * A * x 2 - m * x 4 ∧
    Lin.val r x (rowAt (rowsHigh m A) 1) = (5 * r ^ 2 - 1) * x 1 + r * A * x 3 - m * x 5 ∧
    ∀ i ∈ Finset.Ico 2 6, Lin.val r x (rowAt (rowsHigh m A) i) = 2 * r ^ 2 * x i := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · simp [rowAt, rowsHigh, lin3, Lin.val, k51]; ring
  · simp [rowAt, rowsHigh, lin3, Lin.val, k51]; ring
  · have hi' : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp only [Finset.mem_Ico] at hi; omega
    rcases hi' with rfl | rfl | rfl | rfl <;> exact val_k2 _ _ _

theorem deriv_funHigh (h : IsPipeMode a m U V W) (d r : ℝ) :
    deriv (funHigh d U V W 0) r = d * deriv (fun r => (V r).re) r ∧ deriv (funHigh d U V W 1) r = d * deriv (fun r => (V r).im) r ∧
    deriv (funHigh d U V W 2) r = (deriv U r).im ∧ deriv (funHigh d U V W 3) r = -(deriv U r).re ∧
    deriv (funHigh d U V W 4) r = d * (deriv W r).re ∧ deriv (funHigh d U V W 5) r = d * (deriv W r).im := by
  have dd : ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → DifferentiableAt ℝ f r := fun hf => (hf.differentiable (by norm_num)) r
  refine ⟨deriv_const_mul _ (dd (contDiff_re h.smooth_V)), deriv_const_mul _ (dd (contDiff_im h.smooth_V)), deriv_im' h.smooth_U r, ?_, ?_, ?_⟩
  · rw [← deriv_re h.smooth_U]; exact deriv.fun_neg
  · rw [← deriv_re h.smooth_W]; exact deriv_const_mul _ (dd (contDiff_re h.smooth_W))
  · rw [← deriv_im' h.smooth_W]; exact deriv_const_mul _ (dd (contDiff_im h.smooth_W))

/-- **An interval of wave numbers with `m ≥ 2`.** -/
theorem modePos_high {κ d m A₁ A₂ : ℕ} {B₁ B₂ : Row} {G₁ e₁ G₂ e₂ : ℕ} {hs₁ hs₂ : List ℕ} {wt sx sp : Row} {C : Form} {ν : ℝ} {T Sx Sp : ℝ → ℝ}
    (hn : PipeNums κ d ν T Sx Sp wt sx sp) (hm : 2 ≤ m) (h₁ : checkHigh κ d m A₁ B₁ G₁ e₁ hs₁ wt sx sp C = true) (h₂ : checkHigh κ d m A₂ B₂ G₂ e₂ hs₂ wt sx sp C = true)
    {s t a : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (ha : d * a = s * A₁ + t * A₂) (hB : ∀ r, s * ev B₁ r + t * ev B₂ r ≤ (d * a) ^ 2) : ModePos ν T Sx Sp a m := by
  intro U V W D h hD hr
  have hd : (0 : ℝ) < d := by exact_mod_cast hn.hd
  have hκ : (0 : ℝ) < κ := by exact_mod_cast hn.hκ
  have hν := hn.hν
  refine nonneg_of_family (pointwise_of_checkR h₁) (pointwise_of_checkR h₂) hs ht hst (f := funHigh d U V W) (c := ctlFun d U W) (N := κ * d ^ 4 / ν) (by positivity) (contDiff_funHigh h d) (fun i => (zero_funHigh h d i).one)
    (fun i => ?_) (free_ctlNums hn.hd U W) hD (fun i r hr => ?_) fun r hr' => ?_
  · have hU := h.axis_U (by exact_mod_cast (by omega : m ≠ 0))
    have hV := h.axis_V (by exact_mod_cast (by omega : m ≠ 1)) (by omega)
    have hW := h.axis_W (by exact_mod_cast (by omega : m ≠ 1)) (by omega)
    rcases order_cases i with rfl | rfl | rfl | rfl | rfl | rfl | hi
    all_goals first
      | (simp [funHigh, hU, hV, hW]; done)
      | (obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩; rfl)
  · have h2 := wall_ne hr
    have hre := h.div_re r
    have him := h.div_im r
    obtain ⟨d0, d1, d2, d3, d4, d5⟩ := deriv_funHigh h (d : ℝ) r
    obtain ⟨p0, p1, p2⟩ := val_rowsHigh m A₁ r (quo (funHigh d U V W) r)
    obtain ⟨q0, q1, q2⟩ := val_rowsHigh m A₂ r (quo (funHigh d U V W) r)
    have two : ∀ X : ℝ, s * X + t * X = X := fun X => by rw [← add_mul, hst, one_mul]
    rcases order_cases i with rfl | rfl | rfl | rfl | rfl | rfl | hi
    · rw [p0, q0, d0]
      simp only [Int.cast_natCast] at hre
      have e : s * ((5 * r ^ 2 - 1) * quo (funHigh d U V W) r 0 + r * A₁ * quo (funHigh d U V W) r 2 - m * quo (funHigh d U V W) r 4) +
          t * ((5 * r ^ 2 - 1) * quo (funHigh d U V W) r 0 + r * A₂ * quo (funHigh d U V W) r 2 - m * quo (funHigh d U V W) r 4) =
          (5 * r ^ 2 - 1) * quo (funHigh d U V W) r 0 + r * (d * a) * quo (funHigh d U V W) r 2 - m * quo (funHigh d U V W) r 4 := by
        linear_combination ((5 * r ^ 2 - 1) * quo (funHigh d U V W) r 0 - m * quo (funHigh d U V W) r 4) * hst - r * quo (funHigh d U V W) r 2 * ha
      rw [e]
      simp only [quo, order, funHigh, ctlFun, mul_zero, add_zero]
      field_simp
      push_cast
      linear_combination (-(1 - r ^ 2)) * hre
    · rw [p1, q1, d1]
      simp only [Int.cast_natCast] at hre
      have e : s * ((5 * r ^ 2 - 1) * quo (funHigh d U V W) r 1 + r * A₁ * quo (funHigh d U V W) r 3 - m * quo (funHigh d U V W) r 5) +
          t * ((5 * r ^ 2 - 1) * quo (funHigh d U V W) r 1 + r * A₂ * quo (funHigh d U V W) r 3 - m * quo (funHigh d U V W) r 5) =
          (5 * r ^ 2 - 1) * quo (funHigh d U V W) r 1 + r * (d * a) * quo (funHigh d U V W) r 3 - m * quo (funHigh d U V W) r 5 := by
        linear_combination ((5 * r ^ 2 - 1) * quo (funHigh d U V W) r 1 - m * quo (funHigh d U V W) r 5) * hst - r * quo (funHigh d U V W) r 3 * ha
      rw [e]
      simp only [quo, order, funHigh, ctlFun, mul_zero, add_zero]
      field_simp
      push_cast
      linear_combination (-(1 - r ^ 2)) * him
    · rw [p2 2 (by simp), q2 2 (by simp), two, d2]
      simp only [order, ctlFun]
      change _ + 1 * _ = _
      field_simp
      ring
    · rw [p2 3 (by simp), q2 3 (by simp), two, d3]
      simp only [order, ctlFun]
      change _ + 1 * _ = _
      field_simp
      ring
    · rw [p2 4 (by simp), q2 4 (by simp), two, d4]
      simp only [order, ctlFun]
      change _ + 1 * _ = _
      field_simp
      ring
    · rw [p2 5 (by simp), q2 5 (by simp), two, d5]
      simp only [order, ctlFun]
      change _ + 1 * _ = _
      field_simp
      ring
    · have e0 : ∀ r, funHigh (d : ℝ) U V W i r = 0 := fun r => by obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩; rfl
      have e1 : ctlFun (d : ℝ) U W i r = 0 := by obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩; rfl
      have e2 : deriv (funHigh (d : ℝ) U V W i) r = 0 := by rw [show funHigh (d : ℝ) U V W i = fun _ => 0 from funext e0]; exact deriv_const _ _
      rw [rowAt_ge _ i (by simpa [rowsHigh] using hi), rowAt_ge _ i (by simpa [rowsHigh] using hi), e1, e2, quo, e0]
      simp [Lin.val]
  · have h2 := wall_ne hr'
    have hre := h.div_re r
    have him := h.div_im r
    rw [deriv_re h.smooth_V] at hre
    rw [deriv_im' h.smooth_V] at him
    rw [hr r hr', radForm_real h.smooth_U h.smooth_V h.smooth_W, ctl_ctlNums hn.hd, formHigh, formHigh, val_sixForm, val_sixForm, hre, him]
    have e0 : (V r).re = (1 - r ^ 2) ^ 2 * quo (funHigh d U V W) r 0 / d := by simp only [quo, funHigh, order]; field_simp
    have e1 : (V r).im = (1 - r ^ 2) ^ 2 * quo (funHigh d U V W) r 1 / d := by simp only [quo, funHigh, order]; field_simp
    have e2 : (U r).im = (1 - r ^ 2) * quo (funHigh d U V W) r 2 := by simp only [quo, funHigh, order]; field_simp
    have e3 : (U r).re = -((1 - r ^ 2) * quo (funHigh d U V W) r 3) := by simp only [quo, funHigh, order]; field_simp
    have e4 : (W r).re = (1 - r ^ 2) * quo (funHigh d U V W) r 4 / d := by simp only [quo, funHigh, order]; field_simp
    have e5 : (W r).im = (1 - r ^ 2) * quo (funHigh d U V W) r 5 / d := by simp only [quo, funHigh, order]; field_simp
    have ea : a = (s * A₁ + t * A₂) / d := by rw [← ha]; field_simp
    have nT : T r = ev wt r * ν / (κ * d ^ 3) := by rw [hn.wt]; field_simp
    have nx : Sx r = ev sx r * ν / (κ * d ^ 4) := by rw [hn.sx]; field_simp
    have np : Sp r = ev sp r * ν / (κ * d ^ 2) := by rw [hn.sp]; field_simp
    have hB' := hB r
    rw [ha] at hB'
    rw [e0, e1, e2, e3, e4, e5, ea, nT, nx, np]
    generalize quo (funHigh d U V W) r = x at *
    have hs' : s = 1 - t := by linarith
    have hp : 0 ≤ κ * r ^ 2 * (1 - r ^ 2) ^ 2 * ((1 - r ^ 2) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + 2 * d ^ 2 * (x 2 ^ 2 + x 3 ^ 2) + (x 4 ^ 2 + x 5 ^ 2)) := by positivity
    refine sub_nonneg.1 (le_of_le_of_eq (mul_nonneg hp (sub_nonneg.2 hB')) ?_)
    simp only [sixVal, tRow, ev_add, ev_scale, ev_mul, ev_om1, ev_om2, ev_om3, ev_om4, ev_r1, ev_r2, ev_cst]
    push_cast
    subst hs'
    field_simp
    ring

/-- The real functions of a mode with `m = 1`. -/
noncomputable def funOne (d : ℝ) (U V W : ℝ → ℂ) : ℕ → ℝ → ℝ
  | 0 => fun r => d * (r * (V r).re)
  | 1 => fun r => d * (r * (V r).im)
  | 2 => fun r => (U r).im
  | 3 => fun r => -(U r).re
  | 4 => fun r => d * ((V r).re + (W r).re)
  | 5 => fun r => d * ((V r).im + (W r).im)
  | _ => fun _ => 0

theorem contDiff_funOne (h : IsPipeMode a m U V W) (d : ℝ) : ∀ i, ContDiff ℝ 1 (funOne d U V W i)
  | 0 => contDiff_const.mul (contDiff_id.mul (contDiff_re h.smooth_V))
  | 1 => contDiff_const.mul (contDiff_id.mul (contDiff_im h.smooth_V))
  | 2 => contDiff_im h.smooth_U
  | 3 => (contDiff_re h.smooth_U).neg
  | 4 => contDiff_const.mul ((contDiff_re h.smooth_V).add (contDiff_re h.smooth_W))
  | 5 => contDiff_const.mul ((contDiff_im h.smooth_V).add (contDiff_im h.smooth_W))
  | _ + 6 => contDiff_const

theorem zero_funOne (h : IsPipeMode a m U V W) (d : ℝ) : ∀ i, ZeroNearWalls (funOne d U V W i)
  | 0 => h.zero_V.re.mul_left.const_mul d
  | 1 => h.zero_V.im.mul_left.const_mul d
  | 2 => h.zero_U.im
  | 3 => h.zero_U.re.neg'
  | 4 => (h.zero_V.re.add' h.zero_W.re).const_mul d
  | 5 => (h.zero_V.im.add' h.zero_W.im).const_mul d
  | _ + 6 => ⟨0, one_pos, fun _ _ => rfl⟩

theorem val_rowsOne (A : ℕ) (r : ℝ) (x : ℕ → ℝ) :
    Lin.val r x (rowAt (rowsOne A) 0) = (3 * r ^ 2 + 1) * x 0 + r ^ 2 * A * x 2 - r * x 4 ∧
    Lin.val r x (rowAt (rowsOne A) 1) = (3 * r ^ 2 + 1) * x 1 + r ^ 2 * A * x 3 - r * x 5 ∧
    Lin.val r x (rowAt (rowsOne A) 4) = (3 * r ^ 2 - 1) * x 4 + r * A * (1 - r ^ 2) * x 2 ∧
    Lin.val r x (rowAt (rowsOne A) 5) = (3 * r ^ 2 - 1) * x 5 + r * A * (1 - r ^ 2) * x 3 ∧
    Lin.val r x (rowAt (rowsOne A) 2) = 2 * r ^ 2 * x 2 ∧ Lin.val r x (rowAt (rowsOne A) 3) = 2 * r ^ 2 * x 3 := by
  refine ⟨?_, ?_, ?_, ?_, val_k2 _ _ _, val_k2 _ _ _⟩
  · simp [rowAt, rowsOne, lin3, Lin.val, k13]; ring
  · simp [rowAt, rowsOne, lin3, Lin.val, k13]; ring
  · simp [rowAt, rowsOne, lin2, Lin.val, k31, ev_scale]; ring
  · simp [rowAt, rowsOne, lin2, Lin.val, k31, ev_scale]; ring

theorem deriv_funOne (h : IsPipeMode a m U V W) (d r : ℝ) :
    deriv (funOne d U V W 0) r = d * ((V r).re + r * (deriv V r).re) ∧ deriv (funOne d U V W 1) r = d * ((V r).im + r * (deriv V r).im) ∧
    deriv (funOne d U V W 2) r = (deriv U r).im ∧ deriv (funOne d U V W 3) r = -(deriv U r).re ∧
    deriv (funOne d U V W 4) r = d * ((deriv V r).re + (deriv W r).re) ∧ deriv (funOne d U V W 5) r = d * ((deriv V r).im + (deriv W r).im) := by
  have re : ∀ {f : ℝ → ℂ}, ContDiff ℝ 1 f → HasDerivAt (fun r => (f r).re) (deriv f r).re r := fun hf => by
    rw [← deriv_re hf]; exact (((contDiff_re hf).differentiable (by norm_num)) r).hasDerivAt
  have im : ∀ {f : ℝ → ℂ}, ContDiff ℝ 1 f → HasDerivAt (fun r => (f r).im) (deriv f r).im r := fun hf => by
    rw [← deriv_im' hf]; exact (((contDiff_im hf).differentiable (by norm_num)) r).hasDerivAt
  refine ⟨?_, ?_, (im h.smooth_U).deriv, (re h.smooth_U).neg.deriv, (((re h.smooth_V).add (re h.smooth_W)).const_mul d).deriv,
    (((im h.smooth_V).add (im h.smooth_W)).const_mul d).deriv⟩
  · exact ((((hasDerivAt_id r).mul (re h.smooth_V)).const_mul d).congr_deriv (by simp)).deriv
  · exact ((((hasDerivAt_id r).mul (im h.smooth_V)).const_mul d).congr_deriv (by simp)).deriv

theorem rowOne_eq {A₁ A₂ d : ℕ} (hd : 0 < (d : ℝ)) {a s t : ℝ} {U V W : ℝ → ℂ} (h : IsPipeMode a 1 U V W) (hst : s + t = 1) (ha : d * a = s * A₁ + t * A₂) (i : ℕ) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : s * Lin.val r (quo (funOne d U V W) r) (rowAt (rowsOne A₁) i) + t * Lin.val r (quo (funOne d U V W) r) (rowAt (rowsOne A₂) i) +
      fac [] r i * ctlFun d U W i r =
      r * ((1 - r ^ 2) * deriv (funOne d U V W i) r / (1 - r ^ 2) ^ order i + 2 * order i * r * quo (funOne d U V W) r i) := by
  have h2 := wall_ne hr
  have h3 := hr.1.ne'
  have hre := h.div_re r
  have him := h.div_im r
  rw [deriv_re h.smooth_V] at hre
  rw [deriv_im' h.smooth_V] at him
  simp only [Int.cast_one, one_mul] at hre him
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := deriv_funOne h (d : ℝ) r
  obtain ⟨p0, p1, p4, p5, p2, p3⟩ := val_rowsOne A₁ r (quo (funOne d U V W) r)
  obtain ⟨q0, q1, q4, q5, q2, q3⟩ := val_rowsOne A₂ r (quo (funOne d U V W) r)
  rcases order_cases i with rfl | rfl | rfl | rfl | rfl | rfl | hi
  · rw [p0, q0, d0]
    have e : s * ((3 * r ^ 2 + 1) * quo (funOne d U V W) r 0 + r ^ 2 * A₁ * quo (funOne d U V W) r 2 - r * quo (funOne d U V W) r 4) + t * ((3 * r ^ 2 + 1) * quo (funOne d U V W) r 0 + r ^ 2 * A₂ * quo (funOne d U V W) r 2 - r * quo (funOne d U V W) r 4) = (3 * r ^ 2 + 1) * quo (funOne d U V W) r 0 + r ^ 2 * (d * a) * quo (funOne d U V W) r 2 - r * quo (funOne d U V W) r 4 := by linear_combination ((3 * r ^ 2 + 1) * quo (funOne d U V W) r 0 - r * quo (funOne d U V W) r 4) * hst - r ^ 2 * quo (funOne d U V W) r 2 * ha
    rw [e]
    simp only [quo, order, funOne, ctlFun, mul_zero, add_zero]
    field_simp
    push_cast
    linear_combination (-(1 - r ^ 2)) * hre
  · rw [p1, q1, d1]
    have e : s * ((3 * r ^ 2 + 1) * quo (funOne d U V W) r 1 + r ^ 2 * A₁ * quo (funOne d U V W) r 3 - r * quo (funOne d U V W) r 5) + t * ((3 * r ^ 2 + 1) * quo (funOne d U V W) r 1 + r ^ 2 * A₂ * quo (funOne d U V W) r 3 - r * quo (funOne d U V W) r 5) = (3 * r ^ 2 + 1) * quo (funOne d U V W) r 1 + r ^ 2 * (d * a) * quo (funOne d U V W) r 3 - r * quo (funOne d U V W) r 5 := by linear_combination ((3 * r ^ 2 + 1) * quo (funOne d U V W) r 1 - r * quo (funOne d U V W) r 5) * hst - r ^ 2 * quo (funOne d U V W) r 3 * ha
    rw [e]
    simp only [quo, order, funOne, ctlFun, mul_zero, add_zero]
    field_simp
    push_cast
    linear_combination (-(1 - r ^ 2)) * him
  · rw [p2, q2, d2]
    have e : s * (2 * r ^ 2 * quo (funOne d U V W) r 2) + t * (2 * r ^ 2 * quo (funOne d U V W) r 2) = 2 * r ^ 2 * quo (funOne d U V W) r 2 := by linear_combination (2 * r ^ 2 * quo (funOne d U V W) r 2) * hst
    rw [e]
    simp only [quo, order, funOne, ctlFun, mul_zero, add_zero]
    change _ + 1 * _ = _
    field_simp
    push_cast
    linear_combination 0 * hst
  · rw [p3, q3, d3]
    have e : s * (2 * r ^ 2 * quo (funOne d U V W) r 3) + t * (2 * r ^ 2 * quo (funOne d U V W) r 3) = 2 * r ^ 2 * quo (funOne d U V W) r 3 := by linear_combination (2 * r ^ 2 * quo (funOne d U V W) r 3) * hst
    rw [e]
    simp only [quo, order, funOne, ctlFun, mul_zero, add_zero]
    change _ + 1 * _ = _
    field_simp
    push_cast
    linear_combination 0 * hst
  · rw [p4, q4, d4]
    have e : s * ((3 * r ^ 2 - 1) * quo (funOne d U V W) r 4 + r * A₁ * (1 - r ^ 2) * quo (funOne d U V W) r 2) + t * ((3 * r ^ 2 - 1) * quo (funOne d U V W) r 4 + r * A₂ * (1 - r ^ 2) * quo (funOne d U V W) r 2) = (3 * r ^ 2 - 1) * quo (funOne d U V W) r 4 + r * (d * a) * (1 - r ^ 2) * quo (funOne d U V W) r 2 := by linear_combination ((3 * r ^ 2 - 1) * quo (funOne d U V W) r 4) * hst - r * (1 - r ^ 2) * quo (funOne d U V W) r 2 * ha
    rw [e]
    simp only [quo, order, funOne, ctlFun, mul_zero, add_zero]
    change _ + 1 * _ = _
    field_simp
    push_cast
    linear_combination (-(1 - r ^ 2)) * hre
  · rw [p5, q5, d5]
    have e : s * ((3 * r ^ 2 - 1) * quo (funOne d U V W) r 5 + r * A₁ * (1 - r ^ 2) * quo (funOne d U V W) r 3) + t * ((3 * r ^ 2 - 1) * quo (funOne d U V W) r 5 + r * A₂ * (1 - r ^ 2) * quo (funOne d U V W) r 3) = (3 * r ^ 2 - 1) * quo (funOne d U V W) r 5 + r * (d * a) * (1 - r ^ 2) * quo (funOne d U V W) r 3 := by linear_combination ((3 * r ^ 2 - 1) * quo (funOne d U V W) r 5) * hst - r * (1 - r ^ 2) * quo (funOne d U V W) r 3 * ha
    rw [e]
    simp only [quo, order, funOne, ctlFun, mul_zero, add_zero]
    change _ + 1 * _ = _
    field_simp
    push_cast
    linear_combination (-(1 - r ^ 2)) * him
  · have e0 : ∀ r, funOne (d : ℝ) U V W i r = 0 := fun r => by obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩; rfl
    have e1 : ctlFun (d : ℝ) U W i r = 0 := by obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩; rfl
    have e2 : deriv (funOne (d : ℝ) U V W i) r = 0 := by rw [show funOne (d : ℝ) U V W i = fun _ => 0 from funext e0]; exact deriv_const _ _
    rw [rowAt_ge _ i (by simpa [rowsOne] using hi), rowAt_ge _ i (by simpa [rowsOne] using hi), e1, e2, quo, e0]
    simp [Lin.val]

theorem formOne_le {κ d A₁ A₂ : ℕ} {B₁ B₂ : Row} {wt sx sp : Row} {ν : ℝ} {T Sx Sp : ℝ → ℝ} (hn : PipeNums κ d ν T Sx Sp wt sx sp) {a s t : ℝ} {U V W : ℝ → ℂ}
    (h : IsPipeMode a 1 U V W) (hst : s + t = 1) (ha : d * a = s * A₁ + t * A₂) (hB : ∀ r, s * ev B₁ r + t * ev B₂ r ≤ (d * a) ^ 2) {r : ℝ} (hr' : r ∈ Ioo (0 : ℝ) 1) :
    s * Form.val r (quo (funOne d U V W) r) (formOne κ d A₁ B₁ wt sx sp) + t * Form.val r (quo (funOne d U V W) r) (formOne κ d A₂ B₂ wt sx sp) +
      ctl (4 * κ * d ^ 4) (ctlNums d) (fun a => ctlFun d U W a r) ≤ κ * d ^ 4 / ν * radForm ν T Sx Sp a 1 U V W r := by
  have hd : (0 : ℝ) < d := by exact_mod_cast hn.hd
  have hκ : (0 : ℝ) < κ := by exact_mod_cast hn.hκ
  have hν := hn.hν
  have h2 := wall_ne hr'
  have h3 := hr'.1.ne'
  have hre := h.div_re r
  have him := h.div_im r
  rw [deriv_re h.smooth_V] at hre
  rw [deriv_im' h.smooth_V] at him
  rw [radForm_real h.smooth_U h.smooth_V h.smooth_W, ctl_ctlNums hn.hd, formOne, formOne, val_sixForm, val_sixForm, hre, him]
  have e0 : (V r).re = (1 - r ^ 2) ^ 2 * quo (funOne d U V W) r 0 / (d * r) := by simp only [quo, funOne, order]; field_simp
  have e1 : (V r).im = (1 - r ^ 2) ^ 2 * quo (funOne d U V W) r 1 / (d * r) := by simp only [quo, funOne, order]; field_simp
  have e2 : (U r).im = (1 - r ^ 2) * quo (funOne d U V W) r 2 := by simp only [quo, funOne, order]; field_simp
  have e3 : (U r).re = -((1 - r ^ 2) * quo (funOne d U V W) r 3) := by simp only [quo, funOne, order]; field_simp
  have e4 : (W r).re = (1 - r ^ 2) * quo (funOne d U V W) r 4 / d - (1 - r ^ 2) ^ 2 * quo (funOne d U V W) r 0 / (d * r) := by simp only [quo, funOne, order]; field_simp; ring
  have e5 : (W r).im = (1 - r ^ 2) * quo (funOne d U V W) r 5 / d - (1 - r ^ 2) ^ 2 * quo (funOne d U V W) r 1 / (d * r) := by simp only [quo, funOne, order]; field_simp; ring
  have ea : a = (s * A₁ + t * A₂) / d := by rw [← ha]; field_simp
  have nT : T r = ev wt r * ν / (κ * d ^ 3) := by rw [hn.wt]; field_simp
  have nx : Sx r = ev sx r * ν / (κ * d ^ 4) := by rw [hn.sx]; field_simp
  have np : Sp r = ev sp r * ν / (κ * d ^ 2) := by rw [hn.sp]; field_simp
  have hB' := hB r
  rw [ha] at hB'
  rw [e0, e1, e2, e3, e4, e5, ea, nT, nx, np]
  generalize quo (funOne d U V W) r = x at *
  have hs' : s = 1 - t := by linarith
  have hp : 0 ≤ κ * (1 - r ^ 2) ^ 2 * (2 * d ^ 2 * r ^ 2 * (x 2 ^ 2 + x 3 ^ 2) + (1 - r ^ 2) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + (((1 - r ^ 2) * x 0 - r * x 4) ^ 2 + ((1 - r ^ 2) * x 1 - r * x 5) ^ 2)) := by positivity
  refine sub_nonneg.1 (le_of_le_of_eq (mul_nonneg hp (sub_nonneg.2 hB')) ?_)
  simp only [sixVal, tRow, ev_add, ev_scale, ev_mul, ev_om1, ev_om2, ev_om3, ev_om4, ev_r1, ev_r2, ev_cst, ev_nil]
  push_cast
  subst hs'
  field_simp
  ring

/-- **An interval of wave numbers with `m = 1`.** -/
theorem modePos_one {κ d A₁ A₂ : ℕ} {B₁ B₂ : Row} {G₁ e₁ G₂ e₂ : ℕ} {hs₁ hs₂ : List ℕ} {wt sx sp : Row} {C : Form} {ν : ℝ} {T Sx Sp : ℝ → ℝ}
    (hn : PipeNums κ d ν T Sx Sp wt sx sp) (h₁ : checkOne κ d A₁ B₁ G₁ e₁ hs₁ wt sx sp C = true) (h₂ : checkOne κ d A₂ B₂ G₂ e₂ hs₂ wt sx sp C = true)
    {s t a : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (ha : d * a = s * A₁ + t * A₂) (hB : ∀ r, s * ev B₁ r + t * ev B₂ r ≤ (d * a) ^ 2) : ModePos ν T Sx Sp a 1 := by
  intro U V W D h hD hr
  have hd : (0 : ℝ) < d := by exact_mod_cast hn.hd
  have hκ : (0 : ℝ) < κ := by exact_mod_cast hn.hκ
  have hν := hn.hν
  refine nonneg_of_family (pointwise_of_checkR h₁) (pointwise_of_checkR h₂) hs ht hst (f := funOne d U V W) (c := ctlFun d U W) (N := κ * d ^ 4 / ν) (by positivity) (contDiff_funOne h d) (fun i => (zero_funOne h d i).one)
    (fun i => ?_) (free_ctlNums hn.hd U W) hD (fun i r hr => ?_) fun r hr' => ?_
  · have hU := h.axis_U one_ne_zero
    have hVW := h.axis_one rfl
    have hr1 : (V 0).re + (W 0).re = 0 := by simpa using congrArg Complex.re hVW
    have hr2 : (V 0).im + (W 0).im = 0 := by simpa using congrArg Complex.im hVW
    rcases order_cases i with rfl | rfl | rfl | rfl | rfl | rfl | hi
    all_goals first
      | (simp [funOne, hU, hr1, hr2]; done)
      | (obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩; rfl)
  · exact rowOne_eq hd h hst ha i hr
  · rw [hr r hr']; exact formOne_le hn h hst ha hB hr'

/-- The real functions of a mode with `m = 0`. -/
noncomputable def funZero (d : ℝ) (U V W : ℝ → ℂ) : ℕ → ℝ → ℝ
  | 0 => fun r => d * (V r).re
  | 1 => fun r => d * (V r).im
  | 2 => fun r => r * (U r).im
  | 3 => fun r => -(r * (U r).re)
  | 4 => fun r => d * (W r).re
  | 5 => fun r => d * (W r).im
  | _ => fun _ => 0

theorem contDiff_funZero (h : IsPipeMode a m U V W) (d : ℝ) : ∀ i, ContDiff ℝ 1 (funZero d U V W i)
  | 0 => contDiff_const.mul (contDiff_re h.smooth_V)
  | 1 => contDiff_const.mul (contDiff_im h.smooth_V)
  | 2 => contDiff_id.mul (contDiff_im h.smooth_U)
  | 3 => (contDiff_id.mul (contDiff_re h.smooth_U)).neg
  | 4 => contDiff_const.mul (contDiff_re h.smooth_W)
  | 5 => contDiff_const.mul (contDiff_im h.smooth_W)
  | _ + 6 => contDiff_const

theorem zero_funZero (h : IsPipeMode a m U V W) (d : ℝ) : ∀ i, ZeroNearWalls (funZero d U V W i)
  | 0 => h.zero_V.re.const_mul d
  | 1 => h.zero_V.im.const_mul d
  | 2 => h.zero_U.im.mul_left
  | 3 => h.zero_U.re.mul_left.neg'
  | 4 => h.zero_W.re.const_mul d
  | 5 => h.zero_W.im.const_mul d
  | _ + 6 => ⟨0, one_pos, fun _ _ => rfl⟩

theorem val_rowsZero (A : ℕ) (r : ℝ) (x : ℕ → ℝ) :
    Lin.val r x (rowAt (rowsZero A) 0) = (5 * r ^ 2 - 1) * x 0 + A * x 2 ∧ Lin.val r x (rowAt (rowsZero A) 1) = (5 * r ^ 2 - 1) * x 1 + A * x 3 ∧
    Lin.val r x (rowAt (rowsZero A) 4) = 2 * r ^ 2 * x 4 ∧ Lin.val r x (rowAt (rowsZero A) 5) = 2 * r ^ 2 * x 5 ∧
    Lin.val r x (rowAt (rowsZero A) 2) = (r ^ 2 + 1) * x 2 ∧ Lin.val r x (rowAt (rowsZero A) 3) = (r ^ 2 + 1) * x 3 := by
  refine ⟨?_, ?_, val_k2 _ _ _, val_k2 _ _ _, ?_, ?_⟩
  · change Lin.val r x (lin2 _ k51 _ (cst A 0)) = _; simp only [lin2, Lin.val, k51, ev_cons, ev_nil, ev_cst]; push_cast; ring
  · change Lin.val r x (lin2 _ k51 _ (cst A 0)) = _; simp only [lin2, Lin.val, k51, ev_cons, ev_nil, ev_cst]; push_cast; ring
  · change Lin.val r x (lin1 _ k11) = _; simp only [lin1, Lin.val, k11, ev_cons, ev_nil]; push_cast; ring
  · change Lin.val r x (lin1 _ k11) = _; simp only [lin1, Lin.val, k11, ev_cons, ev_nil]; push_cast; ring

theorem deriv_funZero (h : IsPipeMode a m U V W) (d r : ℝ) :
    deriv (funZero d U V W 0) r = d * (deriv V r).re ∧ deriv (funZero d U V W 1) r = d * (deriv V r).im ∧
    deriv (funZero d U V W 2) r = (U r).im + r * (deriv U r).im ∧ deriv (funZero d U V W 3) r = -((U r).re + r * (deriv U r).re) ∧
    deriv (funZero d U V W 4) r = d * (deriv W r).re ∧ deriv (funZero d U V W 5) r = d * (deriv W r).im := by
  have re : ∀ {f : ℝ → ℂ}, ContDiff ℝ 1 f → HasDerivAt (fun r => (f r).re) (deriv f r).re r := fun hf => by
    rw [← deriv_re hf]; exact (((contDiff_re hf).differentiable (by norm_num)) r).hasDerivAt
  have im : ∀ {f : ℝ → ℂ}, ContDiff ℝ 1 f → HasDerivAt (fun r => (f r).im) (deriv f r).im r := fun hf => by
    rw [← deriv_im' hf]; exact (((contDiff_im hf).differentiable (by norm_num)) r).hasDerivAt
  refine ⟨((re h.smooth_V).const_mul d).deriv, ((im h.smooth_V).const_mul d).deriv, ?_, ?_, ((re h.smooth_W).const_mul d).deriv, ((im h.smooth_W).const_mul d).deriv⟩
  · exact (((hasDerivAt_id r).mul (im h.smooth_U)).congr_deriv (by simp)).deriv
  · exact (((hasDerivAt_id r).mul (re h.smooth_U)).neg.congr_deriv (by simp)).deriv

/-- **An interval of wave numbers with `m = 0`.** -/
theorem modePos_zero {κ d A₁ A₂ : ℕ} {B₁ B₂ : Row} {G₁ e₁ G₂ e₂ : ℕ} {hs₁ hs₂ : List ℕ} {wt sx sp : Row} {C : Form} {ν : ℝ} {T Sx Sp : ℝ → ℝ}
    (hn : PipeNums κ d ν T Sx Sp wt sx sp) (h₁ : checkZero κ d A₁ B₁ G₁ e₁ hs₁ wt sx sp C = true) (h₂ : checkZero κ d A₂ B₂ G₂ e₂ hs₂ wt sx sp C = true)
    {s t a : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (ha : d * a = s * A₁ + t * A₂) (hB : ∀ r, s * ev B₁ r + t * ev B₂ r ≤ (d * a) ^ 2) : ModePos ν T Sx Sp a 0 := by
  intro U V W D h hD hr
  have hd : (0 : ℝ) < d := by exact_mod_cast hn.hd
  have hκ : (0 : ℝ) < κ := by exact_mod_cast hn.hκ
  have hν := hn.hν
  refine nonneg_of_family (pointwise_of_checkR h₁) (pointwise_of_checkR h₂) hs ht hst (f := funZero d U V W) (c := ctlFun d U W) (N := κ * d ^ 4 / ν) (by positivity) (contDiff_funZero h d) (fun i => (zero_funZero h d i).one)
    (fun i => ?_) (free_ctlNums hn.hd U W) hD (fun i r hr => ?_) fun r hr' => ?_
  · have hV := h.axis_V (by norm_num) (by norm_num)
    have hW := h.axis_W (by norm_num) (by norm_num)
    rcases order_cases i with rfl | rfl | rfl | rfl | rfl | rfl | hi
    all_goals first
      | (simp [funZero, hV, hW]; done)
      | (obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩; rfl)
  · have h2 := wall_ne hr
    have h3 := hr.1.ne'
    have hre := h.div_re r
    have him := h.div_im r
    rw [deriv_re h.smooth_V] at hre
    rw [deriv_im' h.smooth_V] at him
    simp only [Int.cast_zero, zero_mul, sub_zero] at hre him
    obtain ⟨d0, d1, d2, d3, d4, d5⟩ := deriv_funZero h (d : ℝ) r
    obtain ⟨p0, p1, p4, p5, p2, p3⟩ := val_rowsZero A₁ r (quo (funZero d U V W) r)
    obtain ⟨q0, q1, q4, q5, q2, q3⟩ := val_rowsZero A₂ r (quo (funZero d U V W) r)
    rcases order_cases i with rfl | rfl | rfl | rfl | rfl | rfl | hi
    · rw [p0, q0, d0]
      have e : s * ((5 * r ^ 2 - 1) * quo (funZero d U V W) r 0 + A₁ * quo (funZero d U V W) r 2) + t * ((5 * r ^ 2 - 1) * quo (funZero d U V W) r 0 + A₂ * quo (funZero d U V W) r 2) = (5 * r ^ 2 - 1) * quo (funZero d U V W) r 0 + (d * a) * quo (funZero d U V W) r 2 := by linear_combination ((5 * r ^ 2 - 1) * quo (funZero d U V W) r 0) * hst - quo (funZero d U V W) r 2 * ha
      rw [e]
      simp only [quo, order, funZero, ctlFun, mul_zero, add_zero]
      field_simp
      push_cast
      linear_combination (-(1 - r ^ 2)) * hre
    · rw [p1, q1, d1]
      have e : s * ((5 * r ^ 2 - 1) * quo (funZero d U V W) r 1 + A₁ * quo (funZero d U V W) r 3) + t * ((5 * r ^ 2 - 1) * quo (funZero d U V W) r 1 + A₂ * quo (funZero d U V W) r 3) = (5 * r ^ 2 - 1) * quo (funZero d U V W) r 1 + (d * a) * quo (funZero d U V W) r 3 := by linear_combination ((5 * r ^ 2 - 1) * quo (funZero d U V W) r 1) * hst - quo (funZero d U V W) r 3 * ha
      rw [e]
      simp only [quo, order, funZero, ctlFun, mul_zero, add_zero]
      field_simp
      push_cast
      linear_combination (-(1 - r ^ 2)) * him
    · rw [p2, q2, d2]
      have e : s * ((r ^ 2 + 1) * quo (funZero d U V W) r 2) + t * ((r ^ 2 + 1) * quo (funZero d U V W) r 2) = (r ^ 2 + 1) * quo (funZero d U V W) r 2 := by linear_combination ((r ^ 2 + 1) * quo (funZero d U V W) r 2) * hst
      rw [e]
      simp only [quo, order, funZero, ctlFun, mul_zero, add_zero]
      change _ + r * _ = _
      field_simp
      push_cast
      linear_combination 0 * hst
    · rw [p3, q3, d3]
      have e : s * ((r ^ 2 + 1) * quo (funZero d U V W) r 3) + t * ((r ^ 2 + 1) * quo (funZero d U V W) r 3) = (r ^ 2 + 1) * quo (funZero d U V W) r 3 := by linear_combination ((r ^ 2 + 1) * quo (funZero d U V W) r 3) * hst
      rw [e]
      simp only [quo, order, funZero, ctlFun, mul_zero, add_zero]
      change _ + r * _ = _
      field_simp
      push_cast
      linear_combination 0 * hst
    · rw [p4, q4, d4]
      have e : s * (2 * r ^ 2 * quo (funZero d U V W) r 4) + t * (2 * r ^ 2 * quo (funZero d U V W) r 4) = 2 * r ^ 2 * quo (funZero d U V W) r 4 := by linear_combination (2 * r ^ 2 * quo (funZero d U V W) r 4) * hst
      rw [e]
      simp only [quo, order, funZero, ctlFun, mul_zero, add_zero]
      change _ + 1 * _ = _
      field_simp
      push_cast
      linear_combination 0 * hst
    · rw [p5, q5, d5]
      have e : s * (2 * r ^ 2 * quo (funZero d U V W) r 5) + t * (2 * r ^ 2 * quo (funZero d U V W) r 5) = 2 * r ^ 2 * quo (funZero d U V W) r 5 := by linear_combination (2 * r ^ 2 * quo (funZero d U V W) r 5) * hst
      rw [e]
      simp only [quo, order, funZero, ctlFun, mul_zero, add_zero]
      change _ + 1 * _ = _
      field_simp
      push_cast
      linear_combination 0 * hst
    · have e0 : ∀ r, funZero (d : ℝ) U V W i r = 0 := fun r => by obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩; rfl
      have e1 : ctlFun (d : ℝ) U W i r = 0 := by obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩; rfl
      have e2 : deriv (funZero (d : ℝ) U V W i) r = 0 := by rw [show funZero (d : ℝ) U V W i = fun _ => 0 from funext e0]; exact deriv_const _ _
      rw [rowAt_ge _ i (by simpa [rowsZero] using hi), rowAt_ge _ i (by simpa [rowsZero] using hi), e1, e2, quo, e0]
      simp [Lin.val]
  · have h2 := wall_ne hr'
    have h3 := hr'.1.ne'
    have hre := h.div_re r
    have him := h.div_im r
    rw [deriv_re h.smooth_V] at hre
    rw [deriv_im' h.smooth_V] at him
    rw [hr r hr', radForm_real h.smooth_U h.smooth_V h.smooth_W, ctl_ctlNums hn.hd, formZero, formZero, val_sixForm, val_sixForm, hre, him]
    have e0 : (V r).re = (1 - r ^ 2) ^ 2 * quo (funZero d U V W) r 0 / d := by simp only [quo, funZero, order]; field_simp
    have e1 : (V r).im = (1 - r ^ 2) ^ 2 * quo (funZero d U V W) r 1 / d := by simp only [quo, funZero, order]; field_simp
    have e2 : (U r).im = (1 - r ^ 2) * quo (funZero d U V W) r 2 / r := by simp only [quo, funZero, order]; field_simp
    have e3 : (U r).re = -((1 - r ^ 2) * quo (funZero d U V W) r 3 / r) := by simp only [quo, funZero, order]; field_simp
    have e4 : (W r).re = (1 - r ^ 2) * quo (funZero d U V W) r 4 / d := by simp only [quo, funZero, order]; field_simp
    have e5 : (W r).im = (1 - r ^ 2) * quo (funZero d U V W) r 5 / d := by simp only [quo, funZero, order]; field_simp
    have ea : a = (s * A₁ + t * A₂) / d := by rw [← ha]; field_simp
    have nT : T r = ev wt r * ν / (κ * d ^ 3) := by rw [hn.wt]; field_simp
    have nx : Sx r = ev sx r * ν / (κ * d ^ 4) := by rw [hn.sx]; field_simp
    have np : Sp r = ev sp r * ν / (κ * d ^ 2) := by rw [hn.sp]; field_simp
    have hB' := hB r
    rw [ha] at hB'
    rw [e0, e1, e2, e3, e4, e5, ea, nT, nx, np]
    generalize quo (funZero d U V W) r = x at *
    have hs' : s = 1 - t := by linarith
    have hp : 0 ≤ κ * (1 - r ^ 2) ^ 2 * (r ^ 2 * (1 - r ^ 2) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + 2 * d ^ 2 * (x 2 ^ 2 + x 3 ^ 2) + r ^ 2 * (x 4 ^ 2 + x 5 ^ 2)) := by positivity
    refine sub_nonneg.1 (le_of_le_of_eq (mul_nonneg hp (sub_nonneg.2 hB')) ?_)
    simp only [sixVal, tRow, ev_add, ev_scale, ev_mul, ev_om1, ev_om2, ev_om3, ev_om4, ev_r1, ev_r2, ev_cst, ev_nil]
    push_cast
    subst hs'
    field_simp
    ring

end ShearStability.Cert
