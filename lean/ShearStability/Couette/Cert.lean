-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# A form of plane Couette flow with a kernel check

`flatDens` belongs to the wavevectors with `a = 0`. It is multiplied by `r = 1 / ν`. The functions are `v`, its derivative and `e`, as for plane Poiseuille flow.
-/

@[expose] public section

namespace ShearStability.Cert

open MeasureTheory Set Row
open scoped Interval

/-- The form of three functions: `v`, its derivative, `e`. -/
noncomputable def couForm (qp qn bp bn k : ℕ) : Form :=
  .cons 0 0 (scale qp qn pw4) <| .cons 1 1 (scale (Nat.mul 2 bp) (Nat.mul 2 bn) pw2) <| .cons 2 2 (scale bp bn pw2) <| .cons 0 2 (scale k 0 pw3) .nil

noncomputable def checkFlat (M qp qn bp bn k G e : ℕ) (hs : List ℕ) (C : Form) : Bool :=
  check 3 G e (4 * M) hs [true, false, true] [0, 1, 1] [rowDiv 0 1 1, rowFree 1, rowFree 2] (couForm qp qn bp bn k) C

/-- The form for `a = 0`, multiplied by `r = 1 / ν`. -/
noncomputable def flatDens (r κ : ℝ) (v e : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (deriv v) y ^ 2 + 2 * κ ^ 2 * deriv v y ^ 2 + κ ^ 4 * v y ^ 2 + deriv e y ^ 2 + κ ^ 2 * e y ^ 2 + r * κ * (e y * v y)

variable {M : ℕ} {s t κ : ℝ}

/-- **The inequality for `a = 0`.** Each end of an interval of `κ` may have its own certificate. -/
theorem flat_nonneg_at {r : ℝ} {C₁ C₂ : Form} {qp₁ qn₁ bp₁ bn₁ k₁ G₁ e₁ qp₂ qn₂ bp₂ bn₂ k₂ G₂ e₂ : ℕ} {hs₁ hs₂ : List ℕ} (h₁ : checkFlat M qp₁ qn₁ bp₁ bn₁ k₁ G₁ e₁ hs₁ C₁ = true)
    (h₂ : checkFlat M qp₂ qn₂ bp₂ bn₂ k₂ G₂ e₂ hs₂ C₂ = true) (hM : 0 < M) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hq : s * ((qp₁ : ℝ) - qn₁) + t * ((qp₂ : ℝ) - qn₂) ≤ M * κ ^ 4)
    (hb : s * ((bp₁ : ℝ) - bn₁) + t * ((bp₂ : ℝ) - bn₂) ≤ M * κ ^ 2) (hk : s * k₁ + t * k₂ = r * M * κ) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) :
    0 ≤ ∫ y in (-1 : ℝ)..1, flatDens r κ v e y := by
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
  have key : ∀ {qp qn bp bn k G e' : ℕ} {hs' : List ℕ} {C' : Form}, checkFlat M qp qn bp bn k G e' hs' C' = true →
      0 ≤ ∫ y in (-1 : ℝ)..1, (Form.val y (fun a => f a y / (1 - y ^ 2) ^ order₃ a) (couForm qp qn bp bn k) + ctl (4 * M) [0, 1, 1] fun a => c a y) := fun h => by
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
  have cD : IntervalIntegrable (fun y => M * flatDens r κ v e y) volume (-1) 1 := by
    have a1 := hv.smooth.continuous
    have a3 := hv.smooth'.continuous
    have a5 := he.smooth.continuous
    have a6 := hv.smooth'.continuous_deriv le_rfl
    have a8 := he.smooth.continuous_deriv le_rfl
    refine Continuous.intervalIntegrable ?_ _ _
    unfold flatDens
    fun_prop
  have hsum : 0 ≤ ∫ y in (-1 : ℝ)..1, (s * (Form.val y (fun a => f a y / (1 - y ^ 2) ^ order₃ a) (couForm qp₁ qn₁ bp₁ bn₁ k₁) + ctl (4 * M) [0, 1, 1] fun a => c a y) +
      t * (Form.val y (fun a => f a y / (1 - y ^ 2) ^ order₃ a) (couForm qp₂ qn₂ bp₂ bn₂ k₂) + ctl (4 * M) [0, 1, 1] fun a => c a y)) := by
    rw [intervalIntegral.integral_add ((cF _).const_mul s) ((cF _).const_mul t), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact add_nonneg (mul_nonneg hs pos₁) (mul_nonneg ht pos₂)
  have hle : ∫ y in (-1 : ℝ)..1, (s * (Form.val y (fun a => f a y / (1 - y ^ 2) ^ order₃ a) (couForm qp₁ qn₁ bp₁ bn₁ k₁) + ctl (4 * M) [0, 1, 1] fun a => c a y) +
      t * (Form.val y (fun a => f a y / (1 - y ^ 2) ^ order₃ a) (couForm qp₂ qn₂ bp₂ bn₂ k₂) + ctl (4 * M) [0, 1, 1] fun a => c a y)) ≤ ∫ y in (-1 : ℝ)..1, M * flatDens r κ v e y := by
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
    rw [hctl, flatDens, g0', g1', g2']
    simp only [couForm, Form.val, ev_scale, ev_pw2, ev_pw3, ev_pw4, ev_cons, cast_nat_mul]
    have hk' : κ * (r * M) = s * k₁ + t * k₂ := by rw [hk]; ring
    push_cast
    linear_combination (-((1 - y ^ 2) ^ 3 * (x 0 * x 2))) * hk' + (M * (deriv (deriv v) y ^ 2 + deriv e y ^ 2)) * hst
  have h3 := hsum.trans hle
  rw [intervalIntegral.integral_const_mul] at h3
  exact (mul_nonneg_iff_of_pos_left hM').1 h3

/-- **The inequality at `r = rn / rd` on an interval of `κ`.** -/
theorem flat_near {C₁ C₂ : Form} {r : ℝ} {rn rd A H d L qp₁ qn₁ bp₁ bn₁ k₁ G₁ e₁ qp₂ qn₂ bp₂ bn₂ k₂ G₂ e₂ : ℕ} {hs₁ hs₂ : List ℕ} (h₁ : checkFlat M qp₁ qn₁ bp₁ bn₁ k₁ G₁ e₁ hs₁ C₁ = true)
    (h₂ : checkFlat M qp₂ qn₂ bp₂ bn₂ k₂ G₂ e₂ hs₂ C₂ = true) (hM : 0 < M) (hML : M = d ^ 4 * L) (hd : 0 < d) (hH : 0 < H) (hrd : (rd : ℝ) ≠ 0) (lo : (A : ℝ) ≤ d * κ) (hi : d * κ ≤ A + 2 * H)
    (q₁ : (qp₁ : ℤ) - qn₁ = numQ A H L 0) (b₁ : (bp₁ : ℤ) - bn₁ = numB A H d L 0) (l₁ : 50 * rd * k₁ = rn * numK A H d L 0)
    (q₂ : (qp₂ : ℤ) - qn₂ = numQ A H L 1) (b₂ : (bp₂ : ℤ) - bn₂ = numB A H d L 1) (l₂ : 50 * rd * k₂ = rn * numK A H d L 1) (hr : r = rn / rd) {v e : ℝ → ℝ} (hv : IsReal2 v)
    (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, flatDens r κ v e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok hd hH lo hi q₁ b₁ rfl q₂ b₂ rfl
  rw [← hML] at hq hb hk
  refine flat_nonneg_at h₁ h₂ hM hs ht hst hq hb (ends_speed hrd l₁ l₂ hr hk) hv he

end ShearStability.Cert
