-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Cert.Zero

/-!
# Two forms of plane Poiseuille flow with a kernel check

`pairDens` belongs to the real and the imaginary part of a field with a wavevector `(a, b)`, `a ≠ 0`. It is nonnegative if `∫ v₂ = 0`. `lineDens` belongs to `a = 0`. Both forms
are multiplied by `50 = 1 / ν`.
-/

@[expose] public section

namespace ShearStability.Cert

open MeasureTheory Set Row
open scoped Interval

/-- `(1 - y²)²`, `(1 - y²)³`, `(1 - y²)⁴` -/
noncomputable def pw2 : Row := cons 1 0 (cons 0 0 (cons 0 2 (cons 0 0 (cons 1 0 nil))))
noncomputable def pw3 : Row := cons 1 0 (cons 0 0 (cons 0 3 (cons 0 0 (cons 3 0 (cons 0 0 (cons 0 1 nil))))))
noncomputable def pw4 : Row := cons 1 0 (cons 0 0 (cons 0 4 (cons 0 0 (cons 6 0 (cons 0 0 (cons 0 4 (cons 0 0 (cons 1 0 nil))))))))

theorem ev_pw2 (y : ℝ) : ev pw2 y = (1 - y ^ 2) ^ 2 := by simp only [pw2, ev_cons, ev_nil]; push_cast; ring
theorem ev_pw3 (y : ℝ) : ev pw3 y = (1 - y ^ 2) ^ 3 := by simp only [pw3, ev_cons, ev_nil]; push_cast; ring
theorem ev_pw4 (y : ℝ) : ev pw4 y = (1 - y ^ 2) ^ 4 := by simp only [pw4, ev_cons, ev_nil]; push_cast; ring

/-- The form of six functions: `v₁`, `v₂`, their derivatives, `e` and the integral of `v₂`. `q = qp - qn` and `b = bp - bn` stand for `κ⁴` and `κ²`. -/
noncomputable def poiForm (qp qn bp bn k : ℕ) : Form :=
  .cons 0 0 (scale (Nat.mul 2 qp) (Nat.mul 2 qn) pw4) <| .cons 1 1 (scale qp qn pw4) <| .cons 2 2 (scale (Nat.mul 4 bp) (Nat.mul 4 bn) pw2) <|
    .cons 3 3 (scale (Nat.mul 2 bp) (Nat.mul 2 bn) pw2) <| .cons 4 4 (scale bp bn pw2) <| .cons 1 4 (scale 0 (Nat.mul 2 k) (cons 0 0 pw3)) <|
    .cons 1 2 (scale 0 (Nat.mul 4 k) (cons 0 0 pw3)) <| .cons 0 3 (scale (Nat.mul 4 k) 0 (cons 0 0 pw3)) .nil

noncomputable def poiRows : List Lin := [rowDiv 0 2 1, rowDiv 1 3 1, rowFree 2, rowFree 3, rowFree 4, .cons 5 y2 (.cons 1 pw2 .nil)]

noncomputable def checkPair (M qp qn bp bn k G e : ℕ) (hs : List ℕ) (C : Form) : Bool :=
  check 6 G e (8 * M) hs [true, true, false, false, false, false] [0, 0, 1, 2, 2, 0] poiRows (poiForm qp qn bp bn k) C

/-- The form of three functions: `v`, its derivative, `e`. -/
noncomputable def poiForm₃ (qp qn bp bn k : ℕ) : Form :=
  .cons 0 0 (scale qp qn pw4) <| .cons 1 1 (scale (Nat.mul 2 bp) (Nat.mul 2 bn) pw2) <| .cons 2 2 (scale bp bn pw2) <| .cons 0 2 (scale 0 (Nat.mul 2 k) (cons 0 0 pw3)) .nil

noncomputable def checkLine (M qp qn bp bn k G e : ℕ) (hs : List ℕ) (C : Form) : Bool :=
  check 3 G e (4 * M) hs [true, false, false] [0, 1, 1] [rowDiv 0 1 1, rowFree 1, rowFree 2] (poiForm₃ qp qn bp bn k) C

theorem cast_nat_mul (a b : ℕ) : ((Nat.mul a b : ℕ) : ℝ) = a * b := Nat.cast_mul a b

/-- Real functions for the forms. -/
structure IsReal2 (v : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 v
  smooth' : ContDiff ℝ 1 (deriv v)
  zero : ZeroNearWalls v
  zero' : ZeroNearWalls (deriv v)

structure IsReal1 (e : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 e
  zero : ZeroNearWalls e

noncomputable def pairDens (κ : ℝ) (v₁ v₂ e : ℝ → ℝ) (y : ℝ) : ℝ :=
  2 * (deriv (deriv v₁) y ^ 2 + 2 * κ ^ 2 * deriv v₁ y ^ 2 + κ ^ 4 * v₁ y ^ 2) + (deriv (deriv v₂) y ^ 2 + 2 * κ ^ 2 * deriv v₂ y ^ 2 + κ ^ 4 * v₂ y ^ 2 + deriv e y ^ 2 +
    κ ^ 2 * e y ^ 2) + 50 * κ * (-2 * y) * (e y * v₂ y + 2 * (deriv v₁ y * v₂ y - v₁ y * deriv v₂ y))

/-- The form for `a = 0`, multiplied by `r = 1 / ν`. -/
noncomputable def lineDensAt (r κ : ℝ) (v e : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (deriv v) y ^ 2 + 2 * κ ^ 2 * deriv v y ^ 2 + κ ^ 4 * v y ^ 2 + deriv e y ^ 2 + κ ^ 2 * e y ^ 2 + r * κ * (-2 * y) * (e y * v y)

noncomputable def lineDens (κ : ℝ) (v e : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (deriv v) y ^ 2 + 2 * κ ^ 2 * deriv v y ^ 2 + κ ^ 4 * v y ^ 2 + deriv e y ^ 2 + κ ^ 2 * e y ^ 2 + 50 * κ * (-2 * y) * (e y * v y)

theorem val_rowDiv (y : ℝ) (x : ℕ → ℝ) (v o β : ℕ) : Lin.val y x (rowDiv v o β) = 4 * y * x v + β * x o := by
  simp only [rowDiv, Lin.val, y4, ev_cons, ev_nil]; push_cast; ring

theorem row_free (g : ℝ → ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    2 * y * (g y / (1 - y ^ 2) ^ 1) + deriv g y = (1 - y ^ 2) * deriv g y / (1 - y ^ 2) ^ 1 + 2 * ((1 : ℕ) : ℝ) * y * (g y / (1 - y ^ 2) ^ 1) := by
  have hw := (one_sub_sq_pos hy).ne'
  push_cast; field_simp; ring

theorem row_der (g : ℝ → ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    4 * y * (g y / (1 - y ^ 2) ^ 2) + ((1 : ℕ) : ℝ) * (deriv g y / (1 - y ^ 2) ^ 1) + 0 = (1 - y ^ 2) * deriv g y / (1 - y ^ 2) ^ 2 + 2 * ((2 : ℕ) : ℝ) * y * (g y / (1 - y ^ 2) ^ 2) := by
  have hw := (one_sub_sq_pos hy).ne'
  push_cast; field_simp; ring

theorem IsReal1.eq_zero {e : ℝ → ℝ} (h : IsReal1 e) {y : ℝ} (hy : 1 ≤ |y|) : e y = 0 := by
  obtain ⟨ρ, h1, h2⟩ := h.zero; exact h2 y (h1.le.trans hy)

/-- The integral of `v` from the wall. -/
noncomputable def prim (v : ℝ → ℝ) (y : ℝ) : ℝ := ∫ t in (-1 : ℝ)..y, v t

theorem hasDerivAt_prim {v : ℝ → ℝ} (hv : Continuous v) (y : ℝ) : HasDerivAt (prim v) (v y) y := intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _) (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt

theorem isReal1_prim {v : ℝ → ℝ} (hv : Continuous v) (hz : ZeroNearWalls v) (h0 : ∫ y in (-1 : ℝ)..1, v y = 0) : IsReal1 (prim v) := by
  have hd : deriv (prim v) = v := funext fun y => (hasDerivAt_prim hv y).deriv
  refine ⟨contDiff_one_iff_deriv.2 ⟨fun y => (hasDerivAt_prim hv y).differentiableAt, by rwa [hd]⟩, ?_⟩
  obtain ⟨ρ, h1, h2⟩ := hz
  refine ⟨max ρ 0, max_lt h1 one_pos, fun y hy => ?_⟩
  have hρ := (le_max_left ρ 0).trans hy
  have h3 : 0 ≤ |y| := abs_nonneg y
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hρ hy
    have e : prim v y = (∫ t in (-1 : ℝ)..1, v t) - ∫ t in y..1, v t := by
      rw [prim, ← intervalIntegral.integral_add_adjacent_intervals (hv.intervalIntegrable (-1) y) (hv.intervalIntegrable y 1)]; ring
    rw [e, h0, zero_sub, neg_eq_zero]
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
    have h4 : min y 1 ≤ t := ht.1
    have h5 : 0 ≤ min y 1 := le_min h zero_le_one
    exact h2 t (by rw [abs_of_nonneg (h5.trans h4)]; exact (le_min hρ h1.le).trans h4)
  · rw [abs_of_nonpos h] at hρ hy
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
    have h4 : t ≤ max (-1) y := ht.2
    have h5 : max (-1) y ≤ 0 := max_le (by norm_num) h
    exact h2 t (by rw [abs_of_nonpos (h4.trans h5)]; linarith [max_le (show (-1 : ℝ) ≤ -ρ by linarith) (show y ≤ -ρ by linarith)])

variable {M : ℕ} {C : Form} {s t κ : ℝ}

/-- **The inequality for the real and the imaginary part.** -/
theorem pair_nonneg {qp₁ qn₁ bp₁ bn₁ k₁ G₁ e₁ qp₂ qn₂ bp₂ bn₂ k₂ G₂ e₂ : ℕ} {hs₁ hs₂ : List ℕ} (h₁ : checkPair M qp₁ qn₁ bp₁ bn₁ k₁ G₁ e₁ hs₁ C = true)
    (h₂ : checkPair M qp₂ qn₂ bp₂ bn₂ k₂ G₂ e₂ hs₂ C = true) (hM : 0 < M) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hq : s * ((qp₁ : ℝ) - qn₁) + t * ((qp₂ : ℝ) - qn₂) ≤ M * κ ^ 4)
    (hb : s * ((bp₁ : ℝ) - bn₁) + t * ((bp₂ : ℝ) - bn₂) ≤ M * κ ^ 2) (hk : s * k₁ + t * k₂ = 50 * M * κ) {v₁ v₂ e : ℝ → ℝ} (hv₁ : IsReal2 v₁) (hv₂ : IsReal2 v₂) (he : IsReal1 e)
    (h0 : ∫ y in (-1 : ℝ)..1, v₂ y = 0) : 0 ≤ ∫ y in (-1 : ℝ)..1, pairDens κ v₁ v₂ e y := by
  have hz := isReal1_prim hv₂.smooth.continuous hv₂.zero h0
  let f : ℕ → ℝ → ℝ := fun | 0 => v₁ | 1 => v₂ | 2 => deriv v₁ | 3 => deriv v₂ | 4 => e | 5 => prim v₂ | _ => fun _ => 0
  let c : ℕ → ℝ → ℝ := fun | 2 => deriv (deriv v₁) | 3 => deriv (deriv v₂) | 4 => deriv e | _ => fun _ => 0
  have hf : ∀ i, ContDiff ℝ 1 (f i) := fun i => match i with
    | 0 => hv₁.smooth
    | 1 => hv₂.smooth
    | 2 => hv₁.smooth'
    | 3 => hv₂.smooth'
    | 4 => he.smooth
    | 5 => hz.smooth
    | _ + 6 => contDiff_const
  have hf0 : ∀ i, ZeroNearWalls (f i) := fun i => match i with
    | 0 => hv₁.zero
    | 1 => hv₂.zero
    | 2 => hv₁.zero'
    | 3 => hv₂.zero'
    | 4 => he.zero
    | 5 => hz.zero
    | _ + 6 => ⟨0, one_pos, fun _ _ => rfl⟩
  have hc : ∀ i, Continuous (c i) := fun i => match i with
    | 0 => continuous_const
    | 1 => continuous_const
    | 2 => hv₁.smooth'.continuous_deriv le_rfl
    | 3 => hv₂.smooth'.continuous_deriv le_rfl
    | 4 => he.smooth.continuous_deriv le_rfl
    | _ + 5 => continuous_const
  have key : ∀ {qp qn bp bn k G e' : ℕ} {hs' : List ℕ}, checkPair M qp qn bp bn k G e' hs' C = true →
      0 ≤ ∫ y in (-1 : ℝ)..1, (Form.val y (fun a => f a y / (1 - y ^ 2) ^ order a) (poiForm qp qn bp bn k) + ctl (8 * M) [0, 0, 1, 2, 2, 0] fun a => c a y) := fun h => by
    refine integral_nonneg_of_states h order hf (fun i => Or.inr (hf0 i)) hc (fun y => ⟨fun _ => rfl, fun _ => rfl, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num),
      fun h => absurd h (by norm_num), fun _ => rfl, trivial⟩) fun i y hy => ?_
    match i with
    | 0 => exact (congrArg (· + _) (val_rowDiv y _ 0 2 1)).trans (row_der v₁ hy)
    | 1 => exact (congrArg (· + _) (val_rowDiv y _ 1 3 1)).trans (row_der v₂ hy)
    | 2 => exact (congrArg (· + _) (val_rowFree y _ 2)).trans (row_free (deriv v₁) hy)
    | 3 => exact (congrArg (· + _) (val_rowFree y _ 3)).trans (row_free (deriv v₂) hy)
    | 4 => exact (congrArg (· + _) (val_rowFree y _ 4)).trans (row_free e hy)
    | 5 =>
      have hw := (one_sub_sq_pos hy).ne'
      change ev y2 y * (prim v₂ y / (1 - y ^ 2) ^ 1) + (ev pw2 y * (v₂ y / (1 - y ^ 2) ^ 2) + 0) + 0 =
        (1 - y ^ 2) * deriv (prim v₂) y / (1 - y ^ 2) ^ 1 + 2 * ((1 : ℕ) : ℝ) * y * (prim v₂ y / (1 - y ^ 2) ^ 1)
      rw [(hasDerivAt_prim hv₂.smooth.continuous y).deriv, ev_pw2]
      simp only [y2, ev_cons, ev_nil]
      push_cast; field_simp; ring
    | i + 6 =>
      change (0 : ℝ) + 0 = (1 - y ^ 2) * deriv (fun _ => (0 : ℝ)) y / _ + _ * ((0 : ℝ) / _)
      simp
  have pos₁ := key h₁
  have pos₂ := key h₂
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have cF : ∀ F : Form, IntervalIntegrable (fun y => Form.val y (fun a => f a y / (1 - y ^ 2) ^ order a) F + ctl (8 * M) [0, 0, 1, 2, 2, 0] fun a => c a y) volume (-1) 1 := fun F =>
    ContinuousOn.intervalIntegrable ((continuousOn_form (fun i => (continuous_div_wall (hf i).continuous (Or.inr (hf0 i))).continuousOn) F).add
      (continuousOn_ctl (8 * M) [0, 0, 1, 2, 2, 0] (c := c) fun i => (hc i).continuousOn))
  have cD : IntervalIntegrable (fun y => M * pairDens κ v₁ v₂ e y) volume (-1) 1 := by
    have a1 := hv₁.smooth.continuous
    have a2 := hv₂.smooth.continuous
    have a3 := hv₁.smooth'.continuous
    have a4 := hv₂.smooth'.continuous
    have a5 := he.smooth.continuous
    have a6 := hv₁.smooth'.continuous_deriv le_rfl
    have a7 := hv₂.smooth'.continuous_deriv le_rfl
    have a8 := he.smooth.continuous_deriv le_rfl
    refine Continuous.intervalIntegrable ?_ _ _
    unfold pairDens
    fun_prop
  have hsum : 0 ≤ ∫ y in (-1 : ℝ)..1, (s * (Form.val y (fun a => f a y / (1 - y ^ 2) ^ order a) (poiForm qp₁ qn₁ bp₁ bn₁ k₁) + ctl (8 * M) [0, 0, 1, 2, 2, 0] fun a => c a y) +
      t * (Form.val y (fun a => f a y / (1 - y ^ 2) ^ order a) (poiForm qp₂ qn₂ bp₂ bn₂ k₂) + ctl (8 * M) [0, 0, 1, 2, 2, 0] fun a => c a y)) := by
    rw [intervalIntegral.integral_add ((cF _).const_mul s) ((cF _).const_mul t), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact add_nonneg (mul_nonneg hs pos₁) (mul_nonneg ht pos₂)
  have hle : ∫ y in (-1 : ℝ)..1, (s * (Form.val y (fun a => f a y / (1 - y ^ 2) ^ order a) (poiForm qp₁ qn₁ bp₁ bn₁ k₁) + ctl (8 * M) [0, 0, 1, 2, 2, 0] fun a => c a y) +
      t * (Form.val y (fun a => f a y / (1 - y ^ 2) ^ order a) (poiForm qp₂ qn₂ bp₂ bn₂ k₂) + ctl (8 * M) [0, 0, 1, 2, 2, 0] fun a => c a y)) ≤ ∫ y in (-1 : ℝ)..1, M * pairDens κ v₁ v₂ e y := by
    refine intervalIntegral.integral_mono_on (by norm_num) (((cF _).const_mul s).add ((cF _).const_mul t)) cD fun y hy => ?_
    have g := fun i => eq_mul_div_wall (m := order i) (Or.inr (hf0 i)) hy
    have g0 : v₁ y = _ := g 0
    have g1 : v₂ y = _ := g 1
    have g2 : deriv v₁ y = _ := g 2
    have g3 : deriv v₂ y = _ := g 3
    have g4 : e y = _ := g 4
    set x : ℕ → ℝ := fun i => f i y / (1 - y ^ 2) ^ order i with hx
    have g0' : v₁ y = (1 - y ^ 2) ^ 2 * x 0 := g0
    have g1' : v₂ y = (1 - y ^ 2) ^ 2 * x 1 := g1
    have g2' : deriv v₁ y = (1 - y ^ 2) ^ 1 * x 2 := g2
    have g3' : deriv v₂ y = (1 - y ^ 2) ^ 1 * x 3 := g3
    have g4' : e y = (1 - y ^ 2) ^ 1 * x 4 := g4
    have hctl : ctl (8 * M) [0, 0, 1, 2, 2, 0] (fun a => c a y) = M * (2 * deriv (deriv v₁) y ^ 2 + deriv (deriv v₂) y ^ 2 + deriv e y ^ 2) := by
      simp only [ctl, tl]
      change _ * (0 : ℝ) ^ 2 + (_ * (0 : ℝ) ^ 2 + (_ * deriv (deriv v₁) y ^ 2 + (_ * deriv (deriv v₂) y ^ 2 + (_ * deriv e y ^ 2 + (_ * (0 : ℝ) ^ 2 + 0))))) = _
      push_cast; ring
    have p1 : 0 ≤ (M * κ ^ 4 - (s * ((qp₁ : ℝ) - qn₁) + t * ((qp₂ : ℝ) - qn₂))) * ((1 - y ^ 2) ^ 4 * (2 * x 0 ^ 2 + x 1 ^ 2)) := mul_nonneg (sub_nonneg.2 hq) (by positivity)
    have p2 : 0 ≤ (M * κ ^ 2 - (s * ((bp₁ : ℝ) - bn₁) + t * ((bp₂ : ℝ) - bn₂))) * ((1 - y ^ 2) ^ 2 * (4 * x 2 ^ 2 + 2 * x 3 ^ 2 + x 4 ^ 2)) := mul_nonneg (sub_nonneg.2 hb) (by positivity)
    clear_value x
    refine sub_nonneg.1 (le_of_le_of_eq (add_nonneg p1 p2) ?_)
    rw [hctl, pairDens, g0', g1', g2', g3', g4']
    simp only [poiForm, Form.val, ev_scale, ev_pw2, ev_pw3, ev_pw4, ev_cons, cast_nat_mul]
    have hk' : κ * (50 * M) = s * k₁ + t * k₂ := by rw [hk]; ring
    push_cast
    linear_combination (2 * y * (1 - y ^ 2) ^ 3 * (x 4 * x 1 + 2 * (x 2 * x 1 - x 0 * x 3))) * hk' + (M * (2 * deriv (deriv v₁) y ^ 2 + deriv (deriv v₂) y ^ 2 + deriv e y ^ 2)) * hst
  have h3 := hsum.trans hle
  rw [intervalIntegral.integral_const_mul] at h3
  exact (mul_nonneg_iff_of_pos_left hM').1 h3

/-- The orders of the zeros of the three functions. -/
def order₃ : ℕ → ℕ
  | 0 => 2
  | _ => 1

/-- **The inequality for `a = 0`.** Each end of an interval of `κ` may have its own certificate. -/
theorem line_nonneg_at {r : ℝ} {C₁ C₂ : Form} {qp₁ qn₁ bp₁ bn₁ k₁ G₁ e₁ qp₂ qn₂ bp₂ bn₂ k₂ G₂ e₂ : ℕ} {hs₁ hs₂ : List ℕ} (h₁ : checkLine M qp₁ qn₁ bp₁ bn₁ k₁ G₁ e₁ hs₁ C₁ = true)
    (h₂ : checkLine M qp₂ qn₂ bp₂ bn₂ k₂ G₂ e₂ hs₂ C₂ = true) (hM : 0 < M) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hq : s * ((qp₁ : ℝ) - qn₁) + t * ((qp₂ : ℝ) - qn₂) ≤ M * κ ^ 4)
    (hb : s * ((bp₁ : ℝ) - bn₁) + t * ((bp₂ : ℝ) - bn₂) ≤ M * κ ^ 2) (hk : s * k₁ + t * k₂ = r * M * κ) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) :
    0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt r κ v e y := by
  let f : ℕ → ℝ → ℝ := fun | 0 => v | 1 => deriv v | 2 => e | _ => fun _ => 0
  let c : ℕ → ℝ → ℝ := fun | 1 => deriv (deriv v) | 2 => deriv e | _ => fun _ => 0
  have hf : ∀ i, ContDiff ℝ 1 (f i) := fun i => match i with
    | 0 => hv.smooth
    | 1 => hv.smooth'
    | 2 => he.smooth
    | _ + 3 => contDiff_const
  have hf0 : ∀ i, ZeroNearWalls (f i) := fun i => match i with
    | 0 => hv.zero
    | 1 => hv.zero'
    | 2 => he.zero
    | _ + 3 => ⟨0, one_pos, fun _ _ => rfl⟩
  have hc : ∀ i, Continuous (c i) := fun i => match i with
    | 0 => continuous_const
    | 1 => hv.smooth'.continuous_deriv le_rfl
    | 2 => he.smooth.continuous_deriv le_rfl
    | _ + 3 => continuous_const
  have key : ∀ {qp qn bp bn k G e' : ℕ} {hs' : List ℕ} {C' : Form}, checkLine M qp qn bp bn k G e' hs' C' = true →
      0 ≤ ∫ y in (-1 : ℝ)..1, (Form.val y (fun a => f a y / (1 - y ^ 2) ^ order₃ a) (poiForm₃ qp qn bp bn k) + ctl (4 * M) [0, 1, 1] fun a => c a y) := fun h => by
    refine integral_nonneg_of_states h order₃ hf (fun i => Or.inr (hf0 i)) hc (fun y => ⟨fun _ => rfl, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num), trivial⟩) fun i y hy => ?_
    match i with
    | 0 => exact (congrArg (· + _) (val_rowDiv y _ 0 1 1)).trans (row_der v hy)
    | 1 => exact (congrArg (· + _) (val_rowFree y _ 1)).trans (row_free (deriv v) hy)
    | 2 => exact (congrArg (· + _) (val_rowFree y _ 2)).trans (row_free e hy)
    | i + 3 =>
      change (0 : ℝ) + 0 = (1 - y ^ 2) * deriv (fun _ => (0 : ℝ)) y / _ + _ * ((0 : ℝ) / _)
      simp
  have pos₁ := key h₁
  have pos₂ := key h₂
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have cF : ∀ F : Form, IntervalIntegrable (fun y => Form.val y (fun a => f a y / (1 - y ^ 2) ^ order₃ a) F + ctl (4 * M) [0, 1, 1] fun a => c a y) volume (-1) 1 := fun F =>
    ContinuousOn.intervalIntegrable ((continuousOn_form (fun i => (continuous_div_wall (hf i).continuous (Or.inr (hf0 i))).continuousOn) F).add
      (continuousOn_ctl (4 * M) [0, 1, 1] (c := c) fun i => (hc i).continuousOn))
  have cD : IntervalIntegrable (fun y => M * lineDensAt r κ v e y) volume (-1) 1 := by
    have a1 := hv.smooth.continuous
    have a3 := hv.smooth'.continuous
    have a5 := he.smooth.continuous
    have a6 := hv.smooth'.continuous_deriv le_rfl
    have a8 := he.smooth.continuous_deriv le_rfl
    refine Continuous.intervalIntegrable ?_ _ _
    unfold lineDensAt
    fun_prop
  have hsum : 0 ≤ ∫ y in (-1 : ℝ)..1, (s * (Form.val y (fun a => f a y / (1 - y ^ 2) ^ order₃ a) (poiForm₃ qp₁ qn₁ bp₁ bn₁ k₁) + ctl (4 * M) [0, 1, 1] fun a => c a y) +
      t * (Form.val y (fun a => f a y / (1 - y ^ 2) ^ order₃ a) (poiForm₃ qp₂ qn₂ bp₂ bn₂ k₂) + ctl (4 * M) [0, 1, 1] fun a => c a y)) := by
    rw [intervalIntegral.integral_add ((cF _).const_mul s) ((cF _).const_mul t), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact add_nonneg (mul_nonneg hs pos₁) (mul_nonneg ht pos₂)
  have hle : ∫ y in (-1 : ℝ)..1, (s * (Form.val y (fun a => f a y / (1 - y ^ 2) ^ order₃ a) (poiForm₃ qp₁ qn₁ bp₁ bn₁ k₁) + ctl (4 * M) [0, 1, 1] fun a => c a y) +
      t * (Form.val y (fun a => f a y / (1 - y ^ 2) ^ order₃ a) (poiForm₃ qp₂ qn₂ bp₂ bn₂ k₂) + ctl (4 * M) [0, 1, 1] fun a => c a y)) ≤ ∫ y in (-1 : ℝ)..1, M * lineDensAt r κ v e y := by
    refine intervalIntegral.integral_mono_on (by norm_num) (((cF _).const_mul s).add ((cF _).const_mul t)) cD fun y hy => ?_
    have g := fun i => eq_mul_div_wall (m := order₃ i) (Or.inr (hf0 i)) hy
    have g0 : v y = _ := g 0
    have g1 : deriv v y = _ := g 1
    have g2 : e y = _ := g 2
    set x : ℕ → ℝ := fun i => f i y / (1 - y ^ 2) ^ order₃ i with hx
    have g0' : v y = (1 - y ^ 2) ^ 2 * x 0 := g0
    have g1' : deriv v y = (1 - y ^ 2) ^ 1 * x 1 := g1
    have g2' : e y = (1 - y ^ 2) ^ 1 * x 2 := g2
    have hctl : ctl (4 * M) [0, 1, 1] (fun a => c a y) = M * (deriv (deriv v) y ^ 2 + deriv e y ^ 2) := by
      simp only [ctl, tl]
      change _ * (0 : ℝ) ^ 2 + (_ * deriv (deriv v) y ^ 2 + (_ * deriv e y ^ 2 + 0)) = _
      push_cast; ring
    have p1 : 0 ≤ (M * κ ^ 4 - (s * ((qp₁ : ℝ) - qn₁) + t * ((qp₂ : ℝ) - qn₂))) * ((1 - y ^ 2) ^ 4 * x 0 ^ 2) := mul_nonneg (sub_nonneg.2 hq) (by positivity)
    have p2 : 0 ≤ (M * κ ^ 2 - (s * ((bp₁ : ℝ) - bn₁) + t * ((bp₂ : ℝ) - bn₂))) * ((1 - y ^ 2) ^ 2 * (2 * x 1 ^ 2 + x 2 ^ 2)) := mul_nonneg (sub_nonneg.2 hb) (by positivity)
    clear_value x
    refine sub_nonneg.1 (le_of_le_of_eq (add_nonneg p1 p2) ?_)
    rw [hctl, lineDensAt, g0', g1', g2']
    simp only [poiForm₃, Form.val, ev_scale, ev_pw2, ev_pw3, ev_pw4, ev_cons, cast_nat_mul]
    have hk' : κ * (r * M) = s * k₁ + t * k₂ := by rw [hk]; ring
    push_cast
    linear_combination (2 * y * (1 - y ^ 2) ^ 3 * (x 0 * x 2)) * hk' + (M * (deriv (deriv v) y ^ 2 + deriv e y ^ 2)) * hst
  have h3 := hsum.trans hle
  rw [intervalIntegral.integral_const_mul] at h3
  exact (mul_nonneg_iff_of_pos_left hM').1 h3

theorem line_nonneg {qp₁ qn₁ bp₁ bn₁ k₁ G₁ e₁ qp₂ qn₂ bp₂ bn₂ k₂ G₂ e₂ : ℕ} {hs₁ hs₂ : List ℕ} (h₁ : checkLine M qp₁ qn₁ bp₁ bn₁ k₁ G₁ e₁ hs₁ C = true)
    (h₂ : checkLine M qp₂ qn₂ bp₂ bn₂ k₂ G₂ e₂ hs₂ C = true) (hM : 0 < M) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hq : s * ((qp₁ : ℝ) - qn₁) + t * ((qp₂ : ℝ) - qn₂) ≤ M * κ ^ 4)
    (hb : s * ((bp₁ : ℝ) - bn₁) + t * ((bp₂ : ℝ) - bn₂) ≤ M * κ ^ 2) (hk : s * k₁ + t * k₂ = 50 * M * κ) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) :
    0 ≤ ∫ y in (-1 : ℝ)..1, lineDens κ v e y := line_nonneg_at h₁ h₂ hM hs ht hst hq hb hk hv he

/-- Lower bounds of `κ²` and `κ⁴` that are linear on an interval of `κ`. All numbers are multiples of `1 / d`. -/
theorem interval_bounds {A H d κ : ℝ} (hd : 0 < d) (hH : 0 < H) (lo : A ≤ d * κ) (hi : d * κ ≤ A + 2 * H) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ s * A + t * (A + 2 * H) = d * κ ∧ s * (A ^ 2 - H ^ 2) + t * ((A + 2 * H) ^ 2 - H ^ 2) ≤ d ^ 2 * κ ^ 2 ∧
      s * (2 * (A + H) ^ 2 * (A ^ 2 - H ^ 2) - (A + H) ^ 4) + t * (2 * (A + H) ^ 2 * ((A + 2 * H) ^ 2 - H ^ 2) - (A + H) ^ 4) ≤ d ^ 4 * κ ^ 4 := by
  have e1 : (A + 2 * H - d * κ) / (2 * H) + (d * κ - A) / (2 * H) = 1 := by field_simp; ring
  have e2 : (A + 2 * H - d * κ) / (2 * H) * (A ^ 2 - H ^ 2) + (d * κ - A) / (2 * H) * ((A + 2 * H) ^ 2 - H ^ 2) = (d * κ) ^ 2 - (d * κ - A - H) ^ 2 := by field_simp; ring
  refine ⟨(A + 2 * H - d * κ) / (2 * H), (d * κ - A) / (2 * H), by apply div_nonneg <;> linarith, by apply div_nonneg <;> linarith, e1, by field_simp; ring, ?_, ?_⟩
  · rw [e2]; nlinarith [sq_nonneg (d * κ - A - H)]
  · generalize (A + 2 * H - d * κ) / (2 * H) = s at *
    generalize (d * κ - A) / (2 * H) = t at *
    have e3 : s * (2 * (A + H) ^ 2 * (A ^ 2 - H ^ 2) - (A + H) ^ 4) + t * (2 * (A + H) ^ 2 * ((A + 2 * H) ^ 2 - H ^ 2) - (A + H) ^ 4) =
        2 * (A + H) ^ 2 * (s * (A ^ 2 - H ^ 2) + t * ((A + 2 * H) ^ 2 - H ^ 2)) - (s + t) * (A + H) ^ 4 := by ring
    rw [e3, e2, e1]
    nlinarith [sq_nonneg ((d * κ) ^ 2 - (A + H) ^ 2), mul_nonneg (sq_nonneg (A + H)) (sq_nonneg (d * κ - A - H))]

/-- The numbers of an interval from `A / d` to `(A + 2 H) / d`, with `M = d⁴ L`. -/
def numQ (A H L i : ℕ) : ℤ := (L : ℤ) * (2 * (A + H) ^ 2 * ((A + 2 * H * i) ^ 2 - H ^ 2) - (A + H) ^ 4)
def numB (A H d L i : ℕ) : ℤ := (L : ℤ) * d ^ 2 * ((A + 2 * H * i) ^ 2 - H ^ 2)
def numK (A H d L i : ℕ) : ℕ := 50 * L * d ^ 3 * (A + 2 * H * i)

/-- The two ends of an interval. -/
theorem ends_ok {A H d L qp₁ qn₁ bp₁ bn₁ k₁ qp₂ qn₂ bp₂ bn₂ k₂ : ℕ} (hd : 0 < d) (hH : 0 < H) (lo : (A : ℝ) ≤ d * κ) (hi : d * κ ≤ A + 2 * H)
    (q₁ : (qp₁ : ℤ) - qn₁ = numQ A H L 0) (b₁ : (bp₁ : ℤ) - bn₁ = numB A H d L 0) (l₁ : k₁ = numK A H d L 0)
    (q₂ : (qp₂ : ℤ) - qn₂ = numQ A H L 1) (b₂ : (bp₂ : ℤ) - bn₂ = numB A H d L 1) (l₂ : k₂ = numK A H d L 1) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ s * ((qp₁ : ℝ) - qn₁) + t * ((qp₂ : ℝ) - qn₂) ≤ (d ^ 4 * L : ℕ) * κ ^ 4 ∧
      s * ((bp₁ : ℝ) - bn₁) + t * ((bp₂ : ℝ) - bn₂) ≤ (d ^ 4 * L : ℕ) * κ ^ 2 ∧ s * k₁ + t * k₂ = 50 * (d ^ 4 * L : ℕ) * κ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨s, t, hs, ht, hst, a1, a2, a3⟩ := interval_bounds (A := A) (H := H) hd' (by exact_mod_cast hH) lo hi
  have q₁' : (qp₁ : ℝ) - qn₁ = L * (2 * (A + H) ^ 2 * (A ^ 2 - H ^ 2) - (A + H) ^ 4) := by
    have : ((qp₁ : ℤ) : ℝ) - ((qn₁ : ℤ) : ℝ) = ((numQ A H L 0 : ℤ) : ℝ) := by rw [← q₁]; push_cast; ring
    simp only [numQ] at this; push_cast at this; rw [this]; ring
  have q₂' : (qp₂ : ℝ) - qn₂ = L * (2 * (A + H) ^ 2 * ((A + 2 * H) ^ 2 - H ^ 2) - (A + H) ^ 4) := by
    have : ((qp₂ : ℤ) : ℝ) - ((qn₂ : ℤ) : ℝ) = ((numQ A H L 1 : ℤ) : ℝ) := by rw [← q₂]; push_cast; ring
    simp only [numQ] at this; push_cast at this; rw [this]; ring
  have b₁' : (bp₁ : ℝ) - bn₁ = L * d ^ 2 * (A ^ 2 - H ^ 2) := by
    have : ((bp₁ : ℤ) : ℝ) - ((bn₁ : ℤ) : ℝ) = ((numB A H d L 0 : ℤ) : ℝ) := by rw [← b₁]; push_cast; ring
    simp only [numB] at this; push_cast at this; rw [this]; ring
  have b₂' : (bp₂ : ℝ) - bn₂ = L * d ^ 2 * ((A + 2 * H) ^ 2 - H ^ 2) := by
    have : ((bp₂ : ℤ) : ℝ) - ((bn₂ : ℤ) : ℝ) = ((numB A H d L 1 : ℤ) : ℝ) := by rw [← b₂]; push_cast; ring
    simp only [numB] at this; push_cast at this; rw [this]; ring
  have hL : (0 : ℝ) ≤ L := by positivity
  refine ⟨s, t, hs, ht, hst, ?_, ?_, ?_⟩
  · rw [q₁', q₂']; push_cast
    have := mul_le_mul_of_nonneg_left a3 hL
    linarith
  · rw [b₁', b₂']; push_cast
    have := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ L * d ^ 2)
    linarith
  · rw [l₁, l₂]
    simp only [numK]
    push_cast
    linear_combination (50 * L * (d : ℝ) ^ 3) * a1

/-- The coefficient of the production at `r = rn / rd`. -/
theorem ends_speed {r : ℝ} {rn rd k₁ k₂ K₁ K₂ : ℕ} (hrd : (rd : ℝ) ≠ 0) (l₁ : 50 * rd * k₁ = rn * K₁) (l₂ : 50 * rd * k₂ = rn * K₂) (hr : r = rn / rd)
    (hk : s * (K₁ : ℝ) + t * K₂ = 50 * (M : ℝ) * κ) : s * (k₁ : ℝ) + t * k₂ = r * M * κ := by
  have e₁ : (50 : ℝ) * rd * k₁ = rn * K₁ := by exact_mod_cast l₁
  have e₂ : (50 : ℝ) * rd * k₂ = rn * K₂ := by exact_mod_cast l₂
  rw [hr]
  field_simp
  linear_combination (s / 50) * e₁ + (t / 50) * e₂ + (rn / 50) * hk

/-- **The inequality at `r = rn / rd` on an interval of `κ`.** -/
theorem line_near {C₁ C₂ : Form} {r : ℝ} {rn rd A H d L qp₁ qn₁ bp₁ bn₁ k₁ G₁ e₁ qp₂ qn₂ bp₂ bn₂ k₂ G₂ e₂ : ℕ} {hs₁ hs₂ : List ℕ} (h₁ : checkLine M qp₁ qn₁ bp₁ bn₁ k₁ G₁ e₁ hs₁ C₁ = true)
    (h₂ : checkLine M qp₂ qn₂ bp₂ bn₂ k₂ G₂ e₂ hs₂ C₂ = true) (hM : 0 < M) (hML : M = d ^ 4 * L) (hd : 0 < d) (hH : 0 < H) (hrd : (rd : ℝ) ≠ 0) (lo : (A : ℝ) ≤ d * κ) (hi : d * κ ≤ A + 2 * H)
    (q₁ : (qp₁ : ℤ) - qn₁ = numQ A H L 0) (b₁ : (bp₁ : ℤ) - bn₁ = numB A H d L 0) (l₁ : 50 * rd * k₁ = rn * numK A H d L 0)
    (q₂ : (qp₂ : ℤ) - qn₂ = numQ A H L 1) (b₂ : (bp₂ : ℤ) - bn₂ = numB A H d L 1) (l₂ : 50 * rd * k₂ = rn * numK A H d L 1) (hr : r = rn / rd) {v e : ℝ → ℝ} (hv : IsReal2 v)
    (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt r κ v e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok hd hH lo hi q₁ b₁ rfl q₂ b₂ rfl
  rw [← hML] at hq hb hk
  refine line_nonneg_at h₁ h₂ hM hs ht hst hq hb (ends_speed hrd l₁ l₂ hr hk) hv he

end ShearStability.Cert
