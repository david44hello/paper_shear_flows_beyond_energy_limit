-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Cert.Problem
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic

/-!
# The inequalities for single modes and for three coupled modes

A mode has the form `X(y) exp(i (a x + b z))` with `X = (u, v, w)` and `w = i o`. It is divergence free if `v' = -i a u + b o`. The energy of a mode is a form in
six real functions: the real and imaginary parts of `v`, `u`, `o`. They vanish near the walls, so `v / (1 - y²)²`, `u / (1 - y²)`, `o / (1 - y²)` are continuous
functions, and a check of `ShearStability.Cert.check` proves that the energy is nonnegative.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval ComplexConjugate

namespace ShearStability.Cert

open Row

/-! ## Division by powers of `1 - y²` -/

/-- The function is zero near the walls. -/
def ZeroNearWalls {E : Type*} [Zero E] (f : ℝ → E) : Prop := ∃ ρ < 1, ∀ y, ρ ≤ |y| → f y = 0

theorem one_sub_sq_pos {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]

theorem continuous_div_wall {f : ℝ → ℝ} (hf : Continuous f) {m : ℕ} (h0 : m = 0 ∨ ZeroNearWalls f) : Continuous fun y => f y / (1 - y ^ 2) ^ m := by
  rcases h0 with rfl | ⟨ρ, hρ, h0⟩
  · simpa using hf
  · refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : |y| < 1
    · have h1 : (1 - y ^ 2) ^ m ≠ 0 := pow_ne_zero _ (one_sub_sq_pos (abs_lt.1 hy)).ne'
      exact hf.continuousAt.div (by fun_prop) h1
    · have h1 : ∀ᶠ t in nhds y, ρ < |t| := continuous_abs.continuousAt.eventually (lt_mem_nhds (hρ.trans_le (not_lt.1 hy)))
      refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [h1] with t ht
      rw [h0 t ht.le, zero_div]

theorem eq_mul_div_wall {f : ℝ → ℝ} {m : ℕ} (h0 : m = 0 ∨ ZeroNearWalls f) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    f y = (1 - y ^ 2) ^ m * (f y / (1 - y ^ 2) ^ m) := by
  rcases h0 with rfl | ⟨ρ, hρ, h0⟩
  · simp
  · by_cases h1 : |y| < 1
    · have h2 : (1 - y ^ 2) ^ m ≠ 0 := pow_ne_zero _ (one_sub_sq_pos (abs_lt.1 h1)).ne'
      field_simp
    · rw [h0 y (hρ.le.trans (not_lt.1 h1))]; simp

theorem hasDerivAt_div_wall {f : ℝ → ℝ} {f' y : ℝ} (hf : HasDerivAt f f' y) (m : ℕ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y => f y / (1 - y ^ 2) ^ m) (((1 - y ^ 2) * f' / (1 - y ^ 2) ^ m + 2 * m * y * (f y / (1 - y ^ 2) ^ m)) / (1 - y ^ 2)) y := by
  have hw := (one_sub_sq_pos hy).ne'
  have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * y)) y := by
    have := (hasDerivAt_pow 2 y).const_sub 1
    simpa using this
  refine (hf.div (h2.pow m) (pow_ne_zero _ hw)).congr_deriv ?_
  cases m with
  | zero => simp; rw [mul_div_cancel_left₀ _ hw]
  | succ k =>
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    have hk : (1 - y ^ 2) ^ k ≠ 0 := pow_ne_zero _ hw
    push_cast
    field_simp
    ring

/-- The check for functions `f_a` with zeros of the order `m_a` at the walls. -/
theorem integral_nonneg_of_states {n G e mult : ℕ} {hs : List ℕ} {sg : List Bool} {ms : List ℕ} {rows : List Lin} {F C : Form}
    (h : check n G e mult hs sg ms rows F C = true) (m : ℕ → ℕ) {f c : ℕ → ℝ → ℝ} (hf : ∀ a, ContDiff ℝ 1 (f a)) (h0 : ∀ a, m a = 0 ∨ ZeroNearWalls (f a))
    (hc : ∀ a, Continuous (c a)) (hfree : ∀ y, Free ms fun a => c a y)
    (hrow : ∀ a, ∀ y ∈ Ioo (-1 : ℝ) 1, Lin.val y (fun b => f b y / (1 - y ^ 2) ^ m b) (rowAt rows a) + c a y =
      (1 - y ^ 2) * deriv (f a) y / (1 - y ^ 2) ^ m a + 2 * m a * y * (f a y / (1 - y ^ 2) ^ m a)) :
    0 ≤ ∫ y in (-1 : ℝ)..1, (Form.val y (fun a => f a y / (1 - y ^ 2) ^ m a) F + ctl mult ms fun a => c a y) :=
  integral_nonneg_of_check h (x := fun a y => f a y / (1 - y ^ 2) ^ m a) (fun a => (continuous_div_wall (hf a).continuous (h0 a)).continuousOn)
    (fun a => (hc a).continuousOn) hfree fun a y hy =>
      (hasDerivAt_div_wall ((hf a).differentiable one_ne_zero y).hasDerivAt (m a) hy).congr_deriv (by rw [hrow a y hy])

/-! ## Modes -/

/-- The `y`-dependent part of a divergence free field with the wave numbers `a` and `b`, zero near the walls. -/
structure IsMode (a b : ℝ) (u v o : ℝ → ℂ) : Prop where
  smooth_u : ContDiff ℝ 1 u
  smooth_v : ContDiff ℝ 1 v
  smooth_o : ContDiff ℝ 1 o
  zero_u : ZeroNearWalls u
  zero_v : ZeroNearWalls v
  zero_o : ZeroNearWalls o
  div : ∀ y, deriv v y = -(Complex.I * a * u y) + b * o y

/-- The density of the energy of a mode: dissipation, production with the weight `W`, minus `r |X|²`, minus `s (|v|² + |o|²)`. -/
noncomputable def dens (ν r : ℝ) (W s : ℝ → ℝ) (a b : ℝ) (u v o : ℝ → ℂ) (y : ℝ) : ℝ :=
  ν * (‖deriv u y‖ ^ 2 + ‖deriv v y‖ ^ 2 + ‖deriv o y‖ ^ 2 + (a ^ 2 + b ^ 2) * (‖u y‖ ^ 2 + ‖v y‖ ^ 2 + ‖o y‖ ^ 2)) + W y * (u y * conj (v y)).re
    - r * (‖u y‖ ^ 2 + ‖v y‖ ^ 2 + ‖o y‖ ^ 2) - s y * (‖v y‖ ^ 2 + ‖o y‖ ^ 2)

/-- The density of the coupling of two neighboring modes by the test roll, `T` is the derivative of its profile. -/
noncomputable def link (T B : ℝ → ℝ) (v o v' o' : ℝ → ℂ) (y : ℝ) : ℝ :=
  T y * ((v y * conj (v' y)).re - (o y * conj (o' y)).re) - B y * ((v' y * conj (o y)).re - (v y * conj (o' y)).re)

/-- The numbers of the form of one mode, multiplied by `N`. The function `v` is multiplied by `d`. -/
structure ModeData (N ν r : ℝ) (W s : ℝ → ℝ) (a b d : ℝ) (pvv puu poo puo puv : Row) : Prop where
  vv : ∀ y, ev pvv y = N * (ν * (a ^ 2 + b ^ 2) - r - s y) * (1 - y ^ 2) ^ 4 / d ^ 2
  uu : ∀ y, ev puu y = N * (ν * (2 * a ^ 2 + b ^ 2) - r) * (1 - y ^ 2) ^ 2
  oo : ∀ y, ev poo y = N * (ν * (a ^ 2 + 2 * b ^ 2) - r - s y) * (1 - y ^ 2) ^ 2
  uo : ∀ y, ev puo y = N * (2 * ν * a * b) * (1 - y ^ 2) ^ 2
  uv : ∀ y, ev puv y = N * W y * (1 - y ^ 2) ^ 3 / d

/-- The form of one mode; the variables are the real and imaginary parts of `v`, `u`, `o`. -/
noncomputable def modeForm (v v' u u' o o' : ℕ) (pvv puu poo puo puv : Row) (F : Form) : Form :=
  .cons v v pvv <| .cons v' v' pvv <| .cons u u puu <| .cons u' u' puu <| .cons o o poo <| .cons o' o' poo <|
    .cons u' o puo <| .cons u o' (scale 0 1 puo) <| .cons u v puv <| .cons u' v' puv F

/-- `4 y` and `2 y` -/
noncomputable def y4 : Row := cons 0 0 (cons 4 0 nil)
noncomputable def y2 : Row := cons 0 0 (cons 2 0 nil)

noncomputable def rowRe (v u' o α β : ℕ) : Lin := .cons v y4 <| .cons u' (cons α 0 nil) <| .cons o (cons β 0 nil) .nil
noncomputable def rowIm (v' u o' α β : ℕ) : Lin := .cons v' y4 <| .cons u (cons 0 α nil) <| .cons o' (cons β 0 nil) .nil
noncomputable def rowFree (u : ℕ) : Lin := .cons u y2 .nil

theorem val_modeForm (y : ℝ) (x : ℕ → ℝ) (v v' u u' o o' : ℕ) (pvv puu poo puo puv : Row) (F : Form) :
    Form.val y x (modeForm v v' u u' o o' pvv puu poo puo puv F) = ev pvv y * (x v ^ 2 + x v' ^ 2) + ev puu y * (x u ^ 2 + x u' ^ 2) +
      ev poo y * (x o ^ 2 + x o' ^ 2) + ev puo y * (x u' * x o - x u * x o') + ev puv y * (x u * x v + x u' * x v') + Form.val y x F := by
  simp only [modeForm, Form.val, ev_scale]
  push_cast
  ring

theorem val_rowRe (y : ℝ) (x : ℕ → ℝ) (v u' o α β : ℕ) : Lin.val y x (rowRe v u' o α β) = 4 * y * x v + α * x u' + β * x o := by
  simp only [rowRe, Lin.val, y4, ev_cons, ev_nil]; push_cast; ring

theorem val_rowIm (y : ℝ) (x : ℕ → ℝ) (v' u o' α β : ℕ) : Lin.val y x (rowIm v' u o' α β) = 4 * y * x v' - α * x u + β * x o' := by
  simp only [rowIm, Lin.val, y4, ev_cons, ev_nil]; push_cast; ring

theorem val_rowFree (y : ℝ) (x : ℕ → ℝ) (u : ℕ) : Lin.val y x (rowFree u) = 2 * y * x u := by
  simp only [rowFree, Lin.val, y2, ev_cons, ev_nil]; push_cast; ring

/-! ### Real and imaginary parts -/

theorem contDiff_re {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 fun y => (f y).re := Complex.reCLM.contDiff.comp hf
theorem contDiff_im {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 fun y => (f y).im := Complex.imCLM.contDiff.comp hf

theorem deriv_re {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (y : ℝ) : deriv (fun y => (f y).re) y = (deriv f y).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hf.differentiable one_ne_zero y).hasDerivAt).deriv
theorem deriv_im {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (y : ℝ) : deriv (fun y => (f y).im) y = (deriv f y).im :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hf.differentiable one_ne_zero y).hasDerivAt).deriv

theorem ZeroNearWalls.re {f : ℝ → ℂ} (hf : ZeroNearWalls f) : ZeroNearWalls fun y => (f y).re :=
  let ⟨ρ, h, h0⟩ := hf; ⟨ρ, h, fun y hy => by change (f y).re = 0; rw [h0 y hy]; rfl⟩
theorem ZeroNearWalls.im {f : ℝ → ℂ} (hf : ZeroNearWalls f) : ZeroNearWalls fun y => (f y).im :=
  let ⟨ρ, h, h0⟩ := hf; ⟨ρ, h, fun y hy => by change (f y).im = 0; rw [h0 y hy]; rfl⟩
theorem ZeroNearWalls.const_mul {f : ℝ → ℝ} (hf : ZeroNearWalls f) (d : ℝ) : ZeroNearWalls fun y => d * f y :=
  let ⟨ρ, h, h0⟩ := hf; ⟨ρ, h, fun y hy => by change d * f y = 0; rw [h0 y hy, mul_zero]⟩

theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- The six real functions of a mode. -/
noncomputable def parts (d : ℝ) (u v o : ℝ → ℂ) : ℕ → ℝ → ℝ
  | 0 => fun y => d * (v y).re
  | 1 => fun y => d * (v y).im
  | 2 => fun y => (u y).re
  | 3 => fun y => (u y).im
  | 4 => fun y => (o y).re
  | 5 => fun y => (o y).im
  | _ => fun _ => 0

/-- Their free derivatives. -/
noncomputable def frees (u o : ℝ → ℂ) : ℕ → ℝ → ℝ
  | 2 => fun y => (deriv u y).re
  | 3 => fun y => (deriv u y).im
  | 4 => fun y => (deriv o y).re
  | 5 => fun y => (deriv o y).im
  | _ => fun _ => 0

/-- The orders of the zeros at the walls. -/
def order : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | _ => 1

variable {a b d : ℝ} {u v o : ℝ → ℂ}

theorem IsMode.contDiff_parts (hX : IsMode a b u v o) (d : ℝ) : ∀ i, ContDiff ℝ 1 (parts d u v o i)
  | 0 => contDiff_const.mul (contDiff_re hX.smooth_v)
  | 1 => contDiff_const.mul (contDiff_im hX.smooth_v)
  | 2 => contDiff_re hX.smooth_u
  | 3 => contDiff_im hX.smooth_u
  | 4 => contDiff_re hX.smooth_o
  | 5 => contDiff_im hX.smooth_o
  | _ + 6 => contDiff_const

theorem IsMode.zero_parts (hX : IsMode a b u v o) (d : ℝ) : ∀ i, ZeroNearWalls (parts d u v o i)
  | 0 => hX.zero_v.re.const_mul d
  | 1 => hX.zero_v.im.const_mul d
  | 2 => hX.zero_u.re
  | 3 => hX.zero_u.im
  | 4 => hX.zero_o.re
  | 5 => hX.zero_o.im
  | _ + 6 => ⟨0, one_pos, fun _ _ => rfl⟩

theorem IsMode.continuous_frees (hX : IsMode a b u v o) : ∀ i, Continuous (frees u o i)
  | 0 => continuous_const
  | 1 => continuous_const
  | 2 => Complex.continuous_re.comp (hX.smooth_u.continuous_deriv le_rfl)
  | 3 => Complex.continuous_im.comp (hX.smooth_u.continuous_deriv le_rfl)
  | 4 => Complex.continuous_re.comp (hX.smooth_o.continuous_deriv le_rfl)
  | 5 => Complex.continuous_im.comp (hX.smooth_o.continuous_deriv le_rfl)
  | _ + 6 => continuous_const

/-- The six quotients. -/
noncomputable def quot (d : ℝ) (u v o : ℝ → ℂ) (y : ℝ) (i : ℕ) : ℝ := parts d u v o i y / (1 - y ^ 2) ^ order i

/-- The equations for the six quotients. -/
theorem IsMode.rows (hX : IsMode a b u v o) {α β : ℕ} (hα : (α : ℝ) = d * a) (hβ : (β : ℝ) = d * b) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    (4 * y * quot d u v o y 0 + α * quot d u v o y 3 + β * quot d u v o y 4 + frees u o 0 y =
      (1 - y ^ 2) * deriv (parts d u v o 0) y / (1 - y ^ 2) ^ order 0 + 2 * order 0 * y * quot d u v o y 0) ∧
    (4 * y * quot d u v o y 1 - α * quot d u v o y 2 + β * quot d u v o y 5 + frees u o 1 y =
      (1 - y ^ 2) * deriv (parts d u v o 1) y / (1 - y ^ 2) ^ order 1 + 2 * order 1 * y * quot d u v o y 1) ∧
    ∀ i ∈ Finset.Ico 2 6, 2 * y * quot d u v o y i + frees u o i y =
      (1 - y ^ 2) * deriv (parts d u v o i) y / (1 - y ^ 2) ^ order i + 2 * order i * y * quot d u v o y i := by
  have hw := (one_sub_sq_pos hy).ne'
  have e0 : deriv (parts d u v o 0) y = d * (a * (u y).im + b * (o y).re) := by
    change deriv (fun y => d * (v y).re) y = _
    rw [deriv_const_mul_field, deriv_re hX.smooth_v, hX.div]
    simp
  have e1 : deriv (parts d u v o 1) y = d * (-(a * (u y).re) + b * (o y).im) := by
    change deriv (fun y => d * (v y).im) y = _
    rw [deriv_const_mul_field, deriv_im hX.smooth_v, hX.div]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e0]
    simp only [quot, parts, frees, order, hα, hβ]
    push_cast
    field_simp
    ring
  · rw [e1]
    simp only [quot, parts, frees, order, hα, hβ]
    push_cast
    field_simp
    ring
  · intro i hi
    have key : ∀ f : ℝ → ℝ, 2 * y * (f y / (1 - y ^ 2) ^ 1) + deriv f y = (1 - y ^ 2) * deriv f y / (1 - y ^ 2) ^ 1 + 2 * ((1 : ℕ) : ℝ) * y * (f y / (1 - y ^ 2) ^ 1) := by
      intro f
      push_cast
      field_simp
      ring
    rw [Finset.mem_Ico] at hi
    obtain ⟨h1, h2⟩ := hi
    interval_cases i
    · have := key fun y => (u y).re
      rw [deriv_re hX.smooth_u] at this
      change _ = _ * deriv (fun y => (u y).re) y / _ + _
      rw [deriv_re hX.smooth_u]; exact this
    · have := key fun y => (u y).im
      rw [deriv_im hX.smooth_u] at this
      change _ = _ * deriv (fun y => (u y).im) y / _ + _
      rw [deriv_im hX.smooth_u]; exact this
    · have := key fun y => (o y).re
      rw [deriv_re hX.smooth_o] at this
      change _ = _ * deriv (fun y => (o y).re) y / _ + _
      rw [deriv_re hX.smooth_o]; exact this
    · have := key fun y => (o y).im
      rw [deriv_im hX.smooth_o] at this
      change _ = _ * deriv (fun y => (o y).im) y / _ + _
      rw [deriv_im hX.smooth_o]; exact this

/-- The values of the mode in terms of the quotients. -/
theorem IsMode.values (hX : IsMode a b u v o) (hd : d ≠ 0) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    (v y).re = (1 - y ^ 2) ^ 2 * quot d u v o y 0 / d ∧ (v y).im = (1 - y ^ 2) ^ 2 * quot d u v o y 1 / d ∧
    (u y).re = (1 - y ^ 2) * quot d u v o y 2 ∧ (u y).im = (1 - y ^ 2) * quot d u v o y 3 ∧
    (o y).re = (1 - y ^ 2) * quot d u v o y 4 ∧ (o y).im = (1 - y ^ 2) * quot d u v o y 5 := by
  have h (i : ℕ) := eq_mul_div_wall (m := order i) (Or.inr (hX.zero_parts d i)) hy
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff hd, mul_comm]; exact h0
  · rw [eq_div_iff hd, mul_comm]; exact h1
  · change (u y).re = (1 - y ^ 2) ^ 1 * quot d u v o y 2 at h2; rwa [pow_one] at h2
  · change (u y).im = (1 - y ^ 2) ^ 1 * quot d u v o y 3 at h3; rwa [pow_one] at h3
  · change (o y).re = (1 - y ^ 2) ^ 1 * quot d u v o y 4 at h4; rwa [pow_one] at h4
  · change (o y).im = (1 - y ^ 2) ^ 1 * quot d u v o y 5 at h5; rwa [pow_one] at h5

/-- The form of one mode is its energy density. -/
theorem IsMode.form_eq (hX : IsMode a b u v o) (hd : d ≠ 0) {N ν r : ℝ} {W s : ℝ → ℝ} {pvv puu poo puo puv : Row}
    (hp : ModeData N ν r W s a b d pvv puu poo puo puv) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    ev pvv y * (quot d u v o y 0 ^ 2 + quot d u v o y 1 ^ 2) + ev puu y * (quot d u v o y 2 ^ 2 + quot d u v o y 3 ^ 2) +
      ev poo y * (quot d u v o y 4 ^ 2 + quot d u v o y 5 ^ 2) + ev puo y * (quot d u v o y 3 * quot d u v o y 4 - quot d u v o y 2 * quot d u v o y 5) +
      ev puv y * (quot d u v o y 2 * quot d u v o y 0 + quot d u v o y 3 * quot d u v o y 1) +
      N * ν * (frees u o 2 y ^ 2 + frees u o 3 y ^ 2 + frees u o 4 y ^ 2 + frees u o 5 y ^ 2) = N * dens ν r W s a b u v o y := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hX.values hd hy
  have hdiv := hX.div y
  have d1 : (deriv v y).re = a * (u y).im + b * (o y).re := by rw [hdiv]; simp
  have d2 : (deriv v y).im = -(a * (u y).re) + b * (o y).im := by rw [hdiv]; simp
  rw [hp.vv, hp.uu, hp.oo, hp.uo, hp.uv, dens]
  simp only [norm_sq_eq, d1, d2, Complex.mul_re, Complex.conj_re, Complex.conj_im, h0, h1, h2, h3, h4, h5, frees]
  field_simp
  ring

/-! ## One mode -/

/-- The equations of one mode. -/
noncomputable def rows6 (α β : ℕ) : List Lin := [rowRe 0 3 4 α β, rowIm 1 2 5 α β, rowFree 2, rowFree 3, rowFree 4, rowFree 5]

/-- The check for one mode. `mult = 4 N ν m`. -/
noncomputable def check6 (G e mult m α β : ℕ) (hs : List ℕ) (pvv puu poo puo puv : Row) (C : Form) : Bool :=
  check 6 G e mult hs [true, false, true, false, false, true] [0, 0, m, m, m, m] (rows6 α β) (modeForm 0 1 2 3 4 5 pvv puu poo puo puv .nil) C

/-- **One mode.** A successful check proves that the energy is nonnegative. -/
theorem IsMode.energy_nonneg (hX : IsMode a b u v o) (hd : d ≠ 0) {G e mult m α β : ℕ} {hs : List ℕ} {pvv puu poo puo puv : Row} {C : Form}
    (h : check6 G e mult m α β hs pvv puu poo puo puv C = true) {N ν r : ℝ} {W s : ℝ → ℝ} (hN : 0 < N) (hm : 0 < m) (hmult : (mult : ℝ) = 4 * (N * ν) * m)
    (hα : (α : ℝ) = d * a) (hβ : (β : ℝ) = d * b) (hp : ModeData N ν r W s a b d pvv puu poo puo puv) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens ν r W s a b u v o y := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key := integral_nonneg_of_states h order (f := parts d u v o) (c := frees u o) (hX.contDiff_parts d) (fun i => Or.inr (hX.zero_parts d i))
    hX.continuous_frees (fun y => by simp [Free, frees, tl, hm.ne']) (fun i y hy => by
      obtain ⟨r1, r2, r3⟩ := hX.rows hα hβ hy
      match i with
      | 0 => exact (congrArg (· + _) (val_rowRe y _ 0 3 4 α β)).trans r1
      | 1 => exact (congrArg (· + _) (val_rowIm y _ 1 2 5 α β)).trans r2
      | 2 => exact (congrArg (· + _) (val_rowFree y _ 2)).trans (r3 2 (by decide))
      | 3 => exact (congrArg (· + _) (val_rowFree y _ 3)).trans (r3 3 (by decide))
      | 4 => exact (congrArg (· + _) (val_rowFree y _ 4)).trans (r3 4 (by decide))
      | 5 => exact (congrArg (· + _) (val_rowFree y _ 5)).trans (r3 5 (by decide))
      | i + 6 =>
        change (0 : ℝ) + 0 = (1 - y ^ 2) * deriv (fun _ => (0 : ℝ)) y / _ + _ * ((0 : ℝ) / _)
        simp)
  have e : ∀ y ∈ uIcc (-1 : ℝ) 1, Form.val y (fun i => parts d u v o i y / (1 - y ^ 2) ^ order i) (modeForm 0 1 2 3 4 5 pvv puu poo puo puv .nil) +
      ctl mult [0, 0, m, m, m, m] (fun i => frees u o i y) = N * dens ν r W s a b u v o y := by
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    rw [← hX.form_eq hd hp hy, val_modeForm]
    have h1 : (mult : ℝ) / (4 * m) = N * ν := by rw [hmult]; field_simp
    simp only [ctl, h1, tl, Form.val, quot, Nat.cast_zero, mul_zero, div_zero, zero_mul, zero_add, add_zero]
    ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul] at key
  exact (mul_nonneg_iff_of_pos_left hN).1 key

/-! ## Three modes -/

/-- The numbers of the coupling. -/
structure LinkData (N : ℝ) (T B : ℝ → ℝ) (d : ℝ) (p4 p2 p3 : Row) : Prop where
  vv : ∀ y, ev p4 y = N * T y * (1 - y ^ 2) ^ 4 / d ^ 2
  oo : ∀ y, ev p2 y = N * T y * (1 - y ^ 2) ^ 2
  vo : ∀ y, ev p3 y = N * B y * (1 - y ^ 2) ^ 3 / d

/-- Minus the coupling of two modes. -/
noncomputable def linkForm (v v' o o' V V' O O' : ℕ) (p4 p2 p3 : Row) (F : Form) : Form :=
  .cons v V (scale 0 1 p4) <| .cons v' V' (scale 0 1 p4) <| .cons o O p2 <| .cons o' O' p2 <| .cons V o p3 <| .cons V' o' p3 <|
    .cons v O (scale 0 1 p3) <| .cons v' O' (scale 0 1 p3) F

theorem val_linkForm (y : ℝ) (x : ℕ → ℝ) (v v' o o' V V' O O' : ℕ) (p4 p2 p3 : Row) (F : Form) :
    Form.val y x (linkForm v v' o o' V V' O O' p4 p2 p3 F) = -(ev p4 y * (x v * x V + x v' * x V') - ev p2 y * (x o * x O + x o' * x O') -
      ev p3 y * (x V * x o + x V' * x o' - x v * x O - x v' * x O')) + Form.val y x F := by
  simp only [linkForm, Form.val, ev_scale]
  push_cast
  ring

theorem link_eq {a' b' : ℝ} {u' v' o' : ℝ → ℂ} (hX : IsMode a b u v o) (hY : IsMode a' b' u' v' o') (hd : d ≠ 0) {N : ℝ} {T B : ℝ → ℝ} {p4 p2 p3 : Row}
    (hp : LinkData N T B d p4 p2 p3) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    ev p4 y * (quot d u v o y 0 * quot d u' v' o' y 0 + quot d u v o y 1 * quot d u' v' o' y 1) -
      ev p2 y * (quot d u v o y 4 * quot d u' v' o' y 4 + quot d u v o y 5 * quot d u' v' o' y 5) -
      ev p3 y * (quot d u' v' o' y 0 * quot d u v o y 4 + quot d u' v' o' y 1 * quot d u v o y 5 - quot d u v o y 0 * quot d u' v' o' y 4 -
        quot d u v o y 1 * quot d u' v' o' y 5) = N * link T B v o v' o' y := by
  obtain ⟨h0, h1, -, -, h4, h5⟩ := hX.values hd hy
  obtain ⟨k0, k1, -, -, k4, k5⟩ := hY.values hd hy
  rw [hp.vv, hp.oo, hp.vo, link]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, h0, h1, h4, h5, k0, k1, k4, k5]
  field_simp
  ring

/-- The functions of three modes in one row. -/
def three {E : Type*} (f g h : ℕ → E) (i : ℕ) : E := if i < 6 then f i else if i < 12 then g (i - 6) else h (i - 12)

/-- The equations of three modes with the wave numbers `(α, β_l)`. -/
noncomputable def rows18 (α β₀ β₁ β₂ : ℕ) : List Lin :=
  [rowRe 0 3 4 α β₀, rowIm 1 2 5 α β₀, rowFree 2, rowFree 3, rowFree 4, rowFree 5,
   rowRe 6 9 10 α β₁, rowIm 7 8 11 α β₁, rowFree 8, rowFree 9, rowFree 10, rowFree 11,
   rowRe 12 15 16 α β₂, rowIm 13 14 17 α β₂, rowFree 14, rowFree 15, rowFree 16, rowFree 17]

/-- The five polynomials of a mode in one object. -/
structure ModeRows where
  (vv uu oo uo uv : Row)

noncomputable def form18 (p₀ p₁ p₂ : ModeRows) (p4 p2 p3 : Row) : Form :=
  modeForm 0 1 2 3 4 5 p₀.vv p₀.uu p₀.oo p₀.uo p₀.uv <| modeForm 6 7 8 9 10 11 p₁.vv p₁.uu p₁.oo p₁.uo p₁.uv <|
    modeForm 12 13 14 15 16 17 p₂.vv p₂.uu p₂.oo p₂.uo p₂.uv <| linkForm 0 1 4 5 6 7 10 11 p4 p2 p3 <| linkForm 6 7 10 11 12 13 16 17 p4 p2 p3 .nil

/-- The check for three modes. The first mode has half the weight. The parities change from mode to mode. -/
noncomputable def check18 (G e mult m α β₀ β₁ β₂ : ℕ) (hs : List ℕ) (sg : List Bool) (p₀ p₁ p₂ : ModeRows) (p4 p2 p3 : Row) (C : Form) : Bool :=
  check 18 G e mult hs sg [0, 0, Nat.mul 2 m, Nat.mul 2 m, Nat.mul 2 m, Nat.mul 2 m, 0, 0, m, m, m, m, 0, 0, m, m, m, m] (rows18 α β₀ β₁ β₂)
    (form18 p₀ p₁ p₂ p4 p2 p3) C

/-- **Three modes** with the numbers `b_l = l b` and the same `a`, coupled by the test roll. -/
theorem three_modes_nonneg {b₀ b₁ b₂ : ℝ} {u₀ v₀ o₀ u₁ v₁ o₁ u₂ v₂ o₂ : ℝ → ℂ} (h₀ : IsMode a b₀ u₀ v₀ o₀) (h₁ : IsMode a b₁ u₁ v₁ o₁)
    (h₂ : IsMode a b₂ u₂ v₂ o₂) (hd : d ≠ 0) {G e mult m α β₀ β₁ β₂ : ℕ} {hs : List ℕ} {sg : List Bool} {p₀ p₁ p₂ : ModeRows} {p4 p2 p3 : Row} {C : Form}
    (h : check18 G e mult m α β₀ β₁ β₂ hs sg p₀ p₁ p₂ p4 p2 p3 C = true) {N ν r : ℝ} {W s T B : ℝ → ℝ} (hN : 0 < N) (hm : 0 < m)
    (hmult : (mult : ℝ) = 4 * (N * ν) * m) (hα : (α : ℝ) = d * a) (hβ₀ : (β₀ : ℝ) = d * b₀) (hβ₁ : (β₁ : ℝ) = d * b₁) (hβ₂ : (β₂ : ℝ) = d * b₂)
    (hp₀ : ModeData (N / 2) ν r W (fun _ => 0) a b₀ d p₀.vv p₀.uu p₀.oo p₀.uo p₀.uv) (hp₁ : ModeData N ν r W (fun _ => 0) a b₁ d p₁.vv p₁.uu p₁.oo p₁.uo p₁.uv)
    (hp₂ : ModeData N ν r W s a b₂ d p₂.vv p₂.uu p₂.oo p₂.uo p₂.uv) (hp : LinkData N T B d p4 p2 p3) :
    0 ≤ ∫ y in (-1 : ℝ)..1, (dens ν r W (fun _ => 0) a b₀ u₀ v₀ o₀ y / 2 + dens ν r W (fun _ => 0) a b₁ u₁ v₁ o₁ y + dens ν r W s a b₂ u₂ v₂ o₂ y
      - link T B v₀ o₀ v₁ o₁ y - link T B v₁ o₁ v₂ o₂ y) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let f := three (parts d u₀ v₀ o₀) (parts d u₁ v₁ o₁) (parts d u₂ v₂ o₂)
  let c := three (frees u₀ o₀) (frees u₁ o₁) (frees u₂ o₂)
  let m' : ℕ → ℕ := three order order order
  have hthree : ∀ {E : Type} (P : E → Prop) (f g h : ℕ → E), (∀ i, P (f i)) → (∀ i, P (g i)) → (∀ i, P (h i)) → ∀ i, P (three f g h i) := by
    intro E P f g h hf hg hh i
    unfold three
    split_ifs
    exacts [hf _, hg _, hh _]
  have key := integral_nonneg_of_states h m' (f := f) (c := c)
    (hthree (ContDiff ℝ 1) _ _ _ (h₀.contDiff_parts d) (h₁.contDiff_parts d) (h₂.contDiff_parts d))
    (fun i => Or.inr (hthree ZeroNearWalls _ _ _ (h₀.zero_parts d) (h₁.zero_parts d) (h₂.zero_parts d) i))
    (hthree Continuous _ _ _ h₀.continuous_frees h₁.continuous_frees h₂.continuous_frees)
    (fun y => by simp [Free, c, three, frees, tl, hm.ne'])
    (fun i y hy => by
      obtain ⟨r1, r2, r3⟩ := h₀.rows hα hβ₀ hy
      obtain ⟨s1, s2, s3⟩ := h₁.rows hα hβ₁ hy
      obtain ⟨t1, t2, t3⟩ := h₂.rows hα hβ₂ hy
      match i with
      | 0 => exact (congrArg (· + _) (val_rowRe y _ 0 3 4 α β₀)).trans r1
      | 1 => exact (congrArg (· + _) (val_rowIm y _ 1 2 5 α β₀)).trans r2
      | 2 => exact (congrArg (· + _) (val_rowFree y _ 2)).trans (r3 2 (by decide))
      | 3 => exact (congrArg (· + _) (val_rowFree y _ 3)).trans (r3 3 (by decide))
      | 4 => exact (congrArg (· + _) (val_rowFree y _ 4)).trans (r3 4 (by decide))
      | 5 => exact (congrArg (· + _) (val_rowFree y _ 5)).trans (r3 5 (by decide))
      | 6 => exact (congrArg (· + _) (val_rowRe y _ 6 9 10 α β₁)).trans s1
      | 7 => exact (congrArg (· + _) (val_rowIm y _ 7 8 11 α β₁)).trans s2
      | 8 => exact (congrArg (· + _) (val_rowFree y _ 8)).trans (s3 2 (by decide))
      | 9 => exact (congrArg (· + _) (val_rowFree y _ 9)).trans (s3 3 (by decide))
      | 10 => exact (congrArg (· + _) (val_rowFree y _ 10)).trans (s3 4 (by decide))
      | 11 => exact (congrArg (· + _) (val_rowFree y _ 11)).trans (s3 5 (by decide))
      | 12 => exact (congrArg (· + _) (val_rowRe y _ 12 15 16 α β₂)).trans t1
      | 13 => exact (congrArg (· + _) (val_rowIm y _ 13 14 17 α β₂)).trans t2
      | 14 => exact (congrArg (· + _) (val_rowFree y _ 14)).trans (t3 2 (by decide))
      | 15 => exact (congrArg (· + _) (val_rowFree y _ 15)).trans (t3 3 (by decide))
      | 16 => exact (congrArg (· + _) (val_rowFree y _ 16)).trans (t3 4 (by decide))
      | 17 => exact (congrArg (· + _) (val_rowFree y _ 17)).trans (t3 5 (by decide))
      | i + 18 =>
        have e1 : f (i + 18) = fun _ => 0 := by simp [f, three]; rfl
        have e2 : c (i + 18) = fun _ => 0 := by simp [c, three]; rfl
        rw [e1, e2]
        change (0 : ℝ) + 0 = _
        simp)
  have e : ∀ y ∈ uIcc (-1 : ℝ) 1, Form.val y (fun i => f i y / (1 - y ^ 2) ^ m' i) (form18 p₀ p₁ p₂ p4 p2 p3) +
      ctl mult [0, 0, Nat.mul 2 m, Nat.mul 2 m, Nat.mul 2 m, Nat.mul 2 m, 0, 0, m, m, m, m, 0, 0, m, m, m, m] (fun i => c i y) =
      N * (dens ν r W (fun _ => 0) a b₀ u₀ v₀ o₀ y / 2 + dens ν r W (fun _ => 0) a b₁ u₁ v₁ o₁ y + dens ν r W s a b₂ u₂ v₂ o₂ y
        - link T B v₀ o₀ v₁ o₁ y - link T B v₁ o₁ v₂ o₂ y) := by
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    have g0 := h₀.form_eq hd hp₀ hy
    have g1 := h₁.form_eq hd hp₁ hy
    have g2 := h₂.form_eq hd hp₂ hy
    have l0 := link_eq h₀ h₁ hd hp hy
    have l1 := link_eq h₁ h₂ hd hp hy
    have k1 : (mult : ℝ) / (4 * m) = N * ν := by rw [hmult]; field_simp
    have k2 : (mult : ℝ) / (4 * (Nat.mul 2 m : ℕ)) = N / 2 * ν := by
      rw [hmult, show (Nat.mul 2 m : ℕ) = 2 * m from rfl]; push_cast; field_simp
    rw [form18, val_modeForm, val_modeForm, val_modeForm, val_linkForm, val_linkForm]
    have hctl : ctl mult [0, 0, Nat.mul 2 m, Nat.mul 2 m, Nat.mul 2 m, Nat.mul 2 m, 0, 0, m, m, m, m, 0, 0, m, m, m, m] (fun i => c i y) =
        N / 2 * ν * (frees u₀ o₀ 2 y ^ 2 + frees u₀ o₀ 3 y ^ 2 + frees u₀ o₀ 4 y ^ 2 + frees u₀ o₀ 5 y ^ 2) +
        N * ν * (frees u₁ o₁ 2 y ^ 2 + frees u₁ o₁ 3 y ^ 2 + frees u₁ o₁ 4 y ^ 2 + frees u₁ o₁ 5 y ^ 2) +
        N * ν * (frees u₂ o₂ 2 y ^ 2 + frees u₂ o₂ 3 y ^ 2 + frees u₂ o₂ 4 y ^ 2 + frees u₂ o₂ 5 y ^ 2) := by
      simp only [ctl, k1, k2, tl, Nat.cast_zero, mul_zero, div_zero, zero_mul, zero_add, add_zero]
      change N / 2 * ν * frees u₀ o₀ 2 y ^ 2 + (N / 2 * ν * frees u₀ o₀ 3 y ^ 2 + (N / 2 * ν * frees u₀ o₀ 4 y ^ 2 + (N / 2 * ν * frees u₀ o₀ 5 y ^ 2 +
        (N * ν * frees u₁ o₁ 2 y ^ 2 + (N * ν * frees u₁ o₁ 3 y ^ 2 + (N * ν * frees u₁ o₁ 4 y ^ 2 + (N * ν * frees u₁ o₁ 5 y ^ 2 +
        (N * ν * frees u₂ o₂ 2 y ^ 2 + (N * ν * frees u₂ o₂ 3 y ^ 2 + (N * ν * frees u₂ o₂ 4 y ^ 2 + N * ν * frees u₂ o₂ 5 y ^ 2)))))))))) = _
      ring
    rw [hctl]
    have hx : ∀ i < 6, f i y / (1 - y ^ 2) ^ m' i = quot d u₀ v₀ o₀ y i ∧ f (i + 6) y / (1 - y ^ 2) ^ m' (i + 6) = quot d u₁ v₁ o₁ y i ∧
        f (i + 12) y / (1 - y ^ 2) ^ m' (i + 12) = quot d u₂ v₂ o₂ y i := by
      intro i hi
      interval_cases i <;> exact ⟨rfl, rfl, rfl⟩
    have x0 := hx 0 (by norm_num); have x1 := hx 1 (by norm_num); have x2 := hx 2 (by norm_num)
    have x3 := hx 3 (by norm_num); have x4 := hx 4 (by norm_num); have x5 := hx 5 (by norm_num)
    norm_num only at x0 x1 x2 x3 x4 x5
    rw [x0.1, x1.1, x2.1, x3.1, x4.1, x5.1, x0.2.1, x1.2.1, x2.2.1, x3.2.1, x4.2.1, x5.2.1, x0.2.2, x1.2.2, x2.2.2, x3.2.2, x4.2.2, x5.2.2]
    simp only [Form.val]
    linarith
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul] at key
  exact (mul_nonneg_iff_of_pos_left hN).1 key

end ShearStability.Cert
