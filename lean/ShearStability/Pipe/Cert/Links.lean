-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Profile

/-!
# The relations between a profile and the rows of its certificates

Checks for the rows of the two functionals and of the weights, and the certificates for an interval of wave numbers.
-/

@[expose] public section

namespace ShearStability.Cert

open MeasureTheory Set Complex Tube Row
open scoped ContDiff Interval ComplexConjugate

/-! ## The weights -/

/-- The production `T r = ev t r / c`, the weights `Sx r = ev x r / c`, `Sp r = ev p r / c`, the viscosity `vn / vd`. -/
noncomputable def numsOk (κ d vn vd c : ℕ) (t x p wt sx sp : Row) : Bool :=
  PD.both (Nat.blt 0 κ) <| PD.both (Nat.blt 0 d) <| PD.both (eqRow (Row.scale (Nat.mul vn c) 0 wt) (Row.scale (Nat.mul (Nat.mul κ (d ^ 3)) vd) 0 t)) <|
    PD.both (eqRow (Row.scale (Nat.mul vn c) 0 sx) (Row.scale (Nat.mul (Nat.mul κ (d ^ 4)) vd) 0 x)) (eqRow (Row.scale (Nat.mul vn c) 0 sp) (Row.scale (Nat.mul (Nat.mul κ (d ^ 2)) vd) 0 p))

theorem pos_of_blt {n : ℕ} (h : Nat.blt 0 n = true) : 0 < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_of_ble_eq_true h)

theorem pipeNums_of_ok {κ d vn vd c : ℕ} {t x p wt sx sp : Row} (h : numsOk κ d vn vd c t x p wt sx sp = true) (hn : 0 < vn) (hd : 0 < vd) (hc : 0 < c) :
    PipeNums κ d (vn / vd) (fun r => ev t r / c) (fun r => ev x r / c) (fun r => ev p r / c) wt sx sp := by
  obtain ⟨h1, h⟩ := PD.and_of_both h
  obtain ⟨h2, h⟩ := PD.and_of_both h
  obtain ⟨h3, h⟩ := PD.and_of_both h
  obtain ⟨h4, h5⟩ := PD.and_of_both h
  have hn' : (0 : ℝ) < vn := by exact_mod_cast hn
  have hd' : (0 : ℝ) < vd := by exact_mod_cast hd
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have key : ∀ {k : ℕ} {w u : Row}, eqRow (Row.scale (Nat.mul vn c) 0 w) (Row.scale (Nat.mul k vd) 0 u) = true → ∀ r, ev w r * (vn / vd : ℝ) = k * (ev u r / c) := fun {k w u} hh r => by
    have := ev_eqRow hh r
    rw [ev_scale, ev_scale] at this
    have e1 : ((Nat.mul vn c : ℕ) : ℝ) = vn * c := by exact_mod_cast rfl
    have e2 : ((Nat.mul k vd : ℕ) : ℝ) = k * vd := by exact_mod_cast rfl
    rw [e1, e2] at this
    push_cast at this
    field_simp; linarith
  refine ⟨pos_of_blt h1, pos_of_blt h2, by positivity, fun r => ?_, fun r => ?_, fun r => ?_⟩
  · rw [key h3 r]; have e : ((Nat.mul κ (d ^ 3) : ℕ) : ℝ) = κ * d ^ 3 := by exact_mod_cast rfl
    rw [e]
  · rw [key h4 r]; have e : ((Nat.mul κ (d ^ 4) : ℕ) : ℝ) = κ * d ^ 4 := by exact_mod_cast rfl
    rw [e]
  · rw [key h5 r]; have e : ((Nat.mul κ (d ^ 2) : ℕ) : ℝ) = κ * d ^ 2 := by exact_mod_cast rfl
    rw [e]

/-! ## Intervals of wave numbers -/

theorem interval_arith {A H d a p₁ n₁ p₂ n₂ : ℝ} (hH : 0 < H) (h1 : p₁ + H ^ 2 = n₁ + A ^ 2) (h2 : p₂ + H ^ 2 = n₂ + (A + 2 * H) ^ 2) (lo : A ≤ d * a) (hi : d * a ≤ A + 2 * H) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ d * a = s * A + t * (A + 2 * H) ∧ s * (p₁ - n₁) + t * (p₂ - n₂) ≤ (d * a) ^ 2 := by
  refine ⟨(A + 2 * H - d * a) / (2 * H), (d * a - A) / (2 * H), by apply div_nonneg <;> linarith, by apply div_nonneg <;> linarith, by field_simp; ring, by field_simp; ring, ?_⟩
  rw [show p₁ - n₁ = A ^ 2 - H ^ 2 by linarith, show p₂ - n₂ = (A + 2 * H) ^ 2 - H ^ 2 by linarith]
  have e : (A + 2 * H - d * a) / (2 * H) * (A ^ 2 - H ^ 2) + (d * a - A) / (2 * H) * ((A + 2 * H) ^ 2 - H ^ 2) = (d * a) ^ 2 - (d * a - A - H) ^ 2 := by field_simp; ring
  rw [e]; linarith [sq_nonneg (d * a - A - H)]

variable {κ d m A H p₁ n₁ p₂ n₂ G₁ e₁ G₂ e₂ : ℕ} {hs₁ hs₂ : List ℕ} {wt sx sp : Row} {C : Form} {ν : ℝ} {T Sx Sp : ℝ → ℝ} {a : ℝ}

theorem interval_exists (hH : 0 < H) (h1 : p₁ + H ^ 2 = n₁ + A ^ 2) (h2 : p₂ + H ^ 2 = n₂ + (A + 2 * H) ^ 2) (lo : (A : ℝ) ≤ d * a) (hi : d * a ≤ (A + 2 * H : ℕ)) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ d * a = s * A + t * (A + 2 * H : ℕ) ∧ ∀ r, s * ev (cst p₁ n₁) r + t * ev (cst p₂ n₂) r ≤ (d * a) ^ 2 := by
  obtain ⟨s, t, a1, a2, a3, a4, a5⟩ := interval_arith (A := A) (H := H) (d := d) (a := a) (p₁ := p₁) (n₁ := n₁) (p₂ := p₂) (n₂ := n₂) (by exact_mod_cast hH) (by exact_mod_cast h1)
    (by exact_mod_cast h2) lo (by push_cast at hi; exact hi)
  refine ⟨s, t, a1, a2, a3, by push_cast; exact a4, fun r => ?_⟩
  simp only [cst, ev_cons, ev_nil, mul_zero, add_zero]
  exact a5

theorem modePos_high_on (hn : PipeNums κ d ν T Sx Sp wt sx sp) (hm : 2 ≤ m) (h₁ : checkHigh κ d m A (cst p₁ n₁) G₁ e₁ hs₁ wt sx sp C = true)
    (h₂ : checkHigh κ d m (A + 2 * H) (cst p₂ n₂) G₂ e₂ hs₂ wt sx sp C = true) (hH : 0 < H) (h1 : p₁ + H ^ 2 = n₁ + A ^ 2) (h2 : p₂ + H ^ 2 = n₂ + (A + 2 * H) ^ 2)
    (lo : (A : ℝ) ≤ d * a) (hi : d * a ≤ (A + 2 * H : ℕ)) : ModePos ν T Sx Sp a m := by
  obtain ⟨s, t, a1, a2, a3, a4, a5⟩ := interval_exists hH h1 h2 lo hi
  exact modePos_high hn hm h₁ h₂ a1 a2 a3 a4 a5

theorem modePos_one_on (hn : PipeNums κ d ν T Sx Sp wt sx sp) (h₁ : checkOne κ d A (cst p₁ n₁) G₁ e₁ hs₁ wt sx sp C = true)
    (h₂ : checkOne κ d (A + 2 * H) (cst p₂ n₂) G₂ e₂ hs₂ wt sx sp C = true) (hH : 0 < H) (h1 : p₁ + H ^ 2 = n₁ + A ^ 2) (h2 : p₂ + H ^ 2 = n₂ + (A + 2 * H) ^ 2)
    (lo : (A : ℝ) ≤ d * a) (hi : d * a ≤ (A + 2 * H : ℕ)) : ModePos ν T Sx Sp a 1 := by
  obtain ⟨s, t, a1, a2, a3, a4, a5⟩ := interval_exists hH h1 h2 lo hi
  exact modePos_one hn h₁ h₂ a1 a2 a3 a4 a5

theorem modePos_zero_on (hn : PipeNums κ d ν T Sx Sp wt sx sp) (h₁ : checkZero κ d A (cst p₁ n₁) G₁ e₁ hs₁ wt sx sp C = true)
    (h₂ : checkZero κ d (A + 2 * H) (cst p₂ n₂) G₂ e₂ hs₂ wt sx sp C = true) (hH : 0 < H) (h1 : p₁ + H ^ 2 = n₁ + A ^ 2) (h2 : p₂ + H ^ 2 = n₂ + (A + 2 * H) ^ 2)
    (lo : (A : ℝ) ≤ d * a) (hi : d * a ≤ (A + 2 * H : ℕ)) : ModePos ν T Sx Sp a 0 := by
  obtain ⟨s, t, a1, a2, a3, a4, a5⟩ := interval_exists hH h1 h2 lo hi
  exact modePos_zero hn h₁ h₂ a1 a2 a3 a4 a5

/-- One wave number. -/
theorem modePos_one_at (hn : PipeNums κ d ν T Sx Sp wt sx sp) (h₁ : checkOne κ d A (cst p₁ 0) G₁ e₁ hs₁ wt sx sp C = true) (h1 : p₁ = A ^ 2) (ha : d * a = A) : ModePos ν T Sx Sp a 1 :=
  modePos_one hn h₁ h₁ zero_le_one le_rfl (add_zero 1) (by rw [ha]; ring) fun r => by
    simp only [cst, ev_cons, ev_nil, mul_zero, add_zero]; rw [ha, h1]; push_cast; exact le_of_eq (by ring)

theorem modePos_high_at (hn : PipeNums κ d ν T Sx Sp wt sx sp) (hm : 2 ≤ m) (h₁ : checkHigh κ d m A (cst p₁ 0) G₁ e₁ hs₁ wt sx sp C = true) (h1 : p₁ = A ^ 2) (ha : d * a = A) :
    ModePos ν T Sx Sp a m :=
  modePos_high hn hm h₁ h₁ zero_le_one le_rfl (add_zero 1) (by rw [ha]; ring) fun r => by
    simp only [cst, ev_cons, ev_nil, mul_zero, add_zero]; rw [ha, h1]; push_cast; exact le_of_eq (by ring)

/-! ## The functionals -/

namespace PD

variable (P : PD)

/-- The rows of the functional `Z`, times `D`. -/
noncomputable def zRow : Six :=
  ⟨up (up (Row.sq (Row.scale 2 0 P.xr))), up (up (Row.sq (Row.scale 2 0 P.xi))), Row.sq (Row.scale 2 0 P.mr), Row.sq (Row.scale 2 0 P.mi),
    up (Row.sq (Row.add (up P.pr) (Row.neg P.mr))), up (Row.sq (Row.add (up P.pi) (Row.neg P.mi)))⟩

/-- `- vn d² (4 s p'' + c p') + vn A² p` -/
noncomputable def diffRow (vn c : ℕ) (p : Row) : Row :=
  Row.add (Row.scale 0 (vn * P.d ^ 2) (Row.add (up (Row.scale 4 0 (Row.deriv (Row.deriv p)))) (Row.scale c 0 (Row.deriv p)))) (Row.scale (vn * P.A ^ 2) 0 p)
/-- `k vd A d (1 - s) q` -/
noncomputable def advRow (vd k : ℕ) (q : Row) : Row := Row.scale (k * vd * P.A * P.d) 0 (Row.add q (up (Row.neg q)))
/-- `2 k vd d² s q` -/
noncomputable def shRow (vd k : ℕ) (q : Row) : Row := up (Row.scale (2 * k * vd * P.d ^ 2) 0 q)

noncomputable def lUr (vn vd k : ℕ) : Row := Row.add (P.diffRow vn 8 P.xr) (P.advRow vd k P.xi)
noncomputable def lUi (vn vd k : ℕ) : Row := Row.add (P.diffRow vn 8 P.xi) (Row.neg (P.advRow vd k P.xr))
noncomputable def lMr (vn vd k : ℕ) : Row := Row.add (Row.add (P.diffRow vn 4 P.mr) (P.advRow vd k P.mi)) (P.shRow vd k P.xi)
noncomputable def lMi (vn vd k : ℕ) : Row := Row.add (Row.add (P.diffRow vn 4 P.mi) (Row.neg (P.advRow vd k P.mr))) (Row.neg (P.shRow vd k P.xr))
noncomputable def lQr (vn vd k : ℕ) : Row := Row.add (up (Row.add (P.diffRow vn 12 P.pr) (P.advRow vd k P.pi))) (P.shRow vd k P.xi)
noncomputable def lQi (vn vd k : ℕ) : Row := Row.add (up (Row.add (P.diffRow vn 12 P.pi) (Row.neg (P.advRow vd k P.pr)))) (Row.neg (P.shRow vd k P.xr))

/-- The rows of the functional of the linearized equation, times `D vd d²`. -/
noncomputable def lRow (vn vd k : ℕ) : Six :=
  ⟨up (up (Row.sq (Row.scale 2 0 (P.lUr vn vd k)))), up (up (Row.sq (Row.scale 2 0 (P.lUi vn vd k)))), Row.sq (Row.scale 2 0 (P.lMr vn vd k)), Row.sq (Row.scale 2 0 (P.lMi vn vd k)),
    up (Row.sq (Row.add (P.lQr vn vd k) (Row.neg (P.lMr vn vd k)))), up (Row.sq (Row.add (P.lQi vn vd k) (Row.neg (P.lMi vn vd k))))⟩

/-- The rows `z` are the rows `w`, multiplied by `M / E`, the first two also by `d`. -/
noncomputable def sixOk (d M E : ℕ) (w z : Six) : Bool :=
  both (eqRow (Row.scale E 0 z.ur) (Row.scale (M * d) 0 w.ur)) <| both (eqRow (Row.scale E 0 z.ui) (Row.scale (M * d) 0 w.ui)) <|
  both (eqRow (Row.scale E 0 z.vr) (Row.scale M 0 w.vr)) <| both (eqRow (Row.scale E 0 z.vi) (Row.scale M 0 w.vi)) <|
  both (eqRow (Row.scale E 0 z.pr) (Row.scale M 0 w.pr)) (eqRow (Row.scale E 0 z.pi) (Row.scale M 0 w.pi))

theorem sixNums_of_ok {d M E : ℕ} {w z : Six} (h : sixOk d M E w z = true) (hE : 0 < E) {Zu Zv Zp : ℝ → ℂ} (hu : ∀ r, Zu r = ((ev w.ur r / E : ℝ) : ℂ) + I * ((ev w.ui r / E : ℝ) : ℂ))
    (hv : ∀ r, Zv r = ((ev w.vr r / E : ℝ) : ℂ) + I * ((ev w.vi r / E : ℝ) : ℂ)) (hp : ∀ r, Zp r = ((ev w.pr r / E : ℝ) : ℂ) + I * ((ev w.pi r / E : ℝ) : ℂ)) :
    SixNums d M Zu Zv Zp z := by
  obtain ⟨h1, h⟩ := and_of_both h
  obtain ⟨h2, h⟩ := and_of_both h
  obtain ⟨h3, h⟩ := and_of_both h
  obtain ⟨h4, h⟩ := and_of_both h
  obtain ⟨h5, h6⟩ := and_of_both h
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have key : ∀ {k : ℕ} {p q : Row}, eqRow (Row.scale E 0 p) (Row.scale k 0 q) = true → ∀ r, ev p r = k * (ev q r / E) := fun {k p q} hh r => by
    have := ev_eqRow hh r
    rw [ev_scale, ev_scale] at this
    push_cast at this
    field_simp; linarith
  have re : ∀ x y : ℝ, ((x : ℂ) + I * (y : ℂ)).re = x ∧ ((x : ℂ) + I * (y : ℂ)).im = y := fun x y => by constructor <;> simp
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_⟩
  · rw [key h1 r, hu, (re _ _).1]; push_cast; ring
  · rw [key h2 r, hu, (re _ _).2]; push_cast; ring
  · rw [key h3 r, hv, (re _ _).1]
  · rw [key h4 r, hv, (re _ _).2]
  · rw [key h5 r, hp, (re _ _).1]
  · rw [key h6 r, hp, (re _ _).2]

variable {P}

theorem zRow_spec (hD : 0 < P.D) (r : ℝ) : zU P.gx r = ((ev P.zRow.ur r / P.D : ℝ) : ℂ) + I * ((ev P.zRow.ui r / P.D : ℝ) : ℂ) ∧
    zV P.gm r = ((ev P.zRow.vr r / P.D : ℝ) : ℂ) + I * ((ev P.zRow.vi r / P.D : ℝ) : ℂ) ∧
    zP P.gp P.gm r = ((ev P.zRow.pr r / P.D : ℝ) : ℂ) + I * ((ev P.zRow.pi r / P.D : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [zU, gx, cx, zRow, ev_up, ev_sq, ev_scale]; push_cast; ring
  · simp only [zV, gm, cx, zRow, ev_sq, ev_scale]; push_cast; ring
  · simp only [zP, gp, gm, cx, zRow, ev_up, ev_sq, ev_add, Row.ev_neg]; push_cast; ring

theorem lRow_spec {vn vd k : ℕ} (hD : 0 < P.D) (hd : 0 < P.d) (hv : 0 < vd) (r : ℝ) :
    lU (vn / vd) k P.a P.gx r = ((ev (P.lRow vn vd k).ur r / (P.D * vd * P.d ^ 2 : ℕ) : ℝ) : ℂ) + I * ((ev (P.lRow vn vd k).ui r / (P.D * vd * P.d ^ 2 : ℕ) : ℝ) : ℂ) ∧
    lV (vn / vd) k P.a P.gm P.gx r = ((ev (P.lRow vn vd k).vr r / (P.D * vd * P.d ^ 2 : ℕ) : ℝ) : ℂ) + I * ((ev (P.lRow vn vd k).vi r / (P.D * vd * P.d ^ 2 : ℕ) : ℝ) : ℂ) ∧
    lP (vn / vd) k P.a P.gp P.gm P.gx r = ((ev (P.lRow vn vd k).pr r / (P.D * vd * P.d ^ 2 : ℕ) : ℝ) : ℂ) + I * ((ev (P.lRow vn vd k).pi r / (P.D * vd * P.d ^ 2 : ℕ) : ℝ) : ℂ) := by
  have hD' : (P.D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hd' : (P.d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hv' : (vd : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have m1 : lM (vn / vd) k P.a P.gm P.gx r = ((ev (P.lMr vn vd k) (r ^ 2) / (P.D * vd * P.d ^ 2 : ℕ) : ℝ) : ℂ) + I * ((ev (P.lMi vn vd k) (r ^ 2) / (P.D * vd * P.d ^ 2 : ℕ) : ℝ) : ℂ) := by
    simp only [lM, gm, gx, deriv_cx, a, lMr, lMi, diffRow, advRow, shRow, ev_add, ev_scale, ev_up, Row.ev_neg, cx]
    push_cast; field_simp
    ring_nf; simp only [I_sq]; ring
  have m2 : lQ (vn / vd) k P.a P.gp P.gx r = ((ev (P.lQr vn vd k) (r ^ 2) / (P.D * vd * P.d ^ 2 : ℕ) : ℝ) : ℂ) + I * ((ev (P.lQi vn vd k) (r ^ 2) / (P.D * vd * P.d ^ 2 : ℕ) : ℝ) : ℂ) := by
    simp only [lQ, gp, gx, deriv_cx, a, lQr, lQi, diffRow, advRow, shRow, ev_add, ev_scale, ev_up, Row.ev_neg, cx]
    push_cast; field_simp
    ring_nf; simp only [I_sq]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [lU, gx, deriv_cx, a, lRow, lUr, lUi, diffRow, advRow, ev_sq, ev_add, ev_scale, ev_up, Row.ev_neg, cx]
    push_cast; field_simp
    ring_nf; simp only [I_sq]; ring
  · rw [lV, m1]; simp only [lRow, ev_sq, ev_scale]; push_cast; ring
  · rw [lP, m1, m2]; simp only [lRow, ev_up, ev_sq, ev_add, Row.ev_neg]; push_cast; ring

/-- **A profile with a weight from the kernel checks.** -/
theorem modePosW_of_ok {κ n₀ G e : ℕ} {ss hs : List ℕ} {wt sx sp : Row} {z l : Six} {C : Form} {vn vd k M M' Bn : ℕ} {T Sx Sp : ℝ → ℝ} (hP : P.ok = true)
    (hn : PipeNums κ P.d (vn / vd) T Sx Sp wt sx sp) (hvd : 0 < vd) (hz : sixOk P.d M P.D P.zRow z = true) (hl : sixOk P.d M' (P.D * vd * P.d ^ 2) (P.lRow vn vd k) l = true)
    (h : checkTen κ P.d P.A n₀ (cst Bn 0) G e ss hs wt sx sp z l C = true) (hB : Bn = P.A ^ 2) (hM : 0 < M) (hM' : 0 < M') (hn₀ : 2 * n₀ * M * M' * vn = κ * P.d ^ 2 * vd) :
    ModePosW (vn / vd) T Sx Sp P.a (zU P.gx) (zV P.gm) (zP P.gp P.gm) (lU (vn / vd) k P.a P.gx) (lV (vn / vd) k P.a P.gm P.gx) (lP (vn / vd) k P.a P.gp P.gm P.gx) := by
  obtain ⟨⟨hD, hd, -⟩, hp, -, -⟩ := ok_spec hP
  have hd' : (P.d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hv' : (vd : ℝ) ≠ 0 := by exact_mod_cast hvd.ne'
  obtain ⟨cZ, cL⟩ := hp.continuous_functionals (vn / vd) k
  refine modePosW_of_check hn (sixNums_of_ok hz hD (fun r => (zRow_spec hD r).1) (fun r => (zRow_spec hD r).2.1) fun r => (zRow_spec hD r).2.2)
    (sixNums_of_ok hl (by positivity) (fun r => (lRow_spec hD hd hvd r).1) (fun r => (lRow_spec hD hd hvd r).2.1) fun r => (lRow_spec hD hd hvd r).2.2)
    (by exact_mod_cast hM) (by exact_mod_cast hM') cZ cL h (by rw [a]; field_simp) (fun r => ?_) ?_
  · simp only [cst, ev_cons, ev_nil, mul_zero, add_zero, hB]; push_cast; exact le_of_eq (by ring)
  · have : (2 * n₀ * M * M' * vn : ℝ) = κ * P.d ^ 2 * vd := by exact_mod_cast hn₀
    field_simp; linarith

end PD

end ShearStability.Cert
