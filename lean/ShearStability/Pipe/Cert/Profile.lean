-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Project
public import ShearStability.Pipe.Strain
public import ShearStability.Pipe.Cert.Far
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Profiles with integer coefficients

The three functions of a profile are polynomials with rational coefficients, given by six rows of integers and a common denominator. All conditions on a profile, and the
relations between a profile and the rows of its certificates, are equalities and inequalities of integers that the kernel checks.
-/

@[expose] public section

namespace ShearStability.Cert

open MeasureTheory Set Complex Tube
open scoped ContDiff Interval ComplexConjugate

namespace Row

/-! ## Equal polynomials -/

noncomputable def zeroRow (r : Row) : Bool :=
  Row.rec (motive := fun _ => Bool) true (fun p n _ ih => Bool.casesOn (motive := fun _ => Bool) (Nat.beq p n) false ih) r

theorem ev_zeroRow (y : ℝ) : ∀ r : Row, zeroRow r = true → ev r y = 0
  | nil, _ => rfl
  | cons p n r, h => by
    obtain ⟨h1, h2⟩ := and_of_cases h
    rw [ev_cons, Nat.eq_of_beq_eq_true h1, ev_zeroRow y r h2]; ring

noncomputable def eqRow (r s : Row) : Bool := zeroRow (add r (scale 0 1 s))

theorem ev_eqRow {r s : Row} (h : eqRow r s = true) (y : ℝ) : ev r y = ev s y := by
  have := ev_zeroRow y _ h
  rw [ev_add, ev_scale] at this
  push_cast at this
  linarith

/-- The polynomial at the square of the variable. -/
noncomputable def sq (r : Row) : Row := Row.rec (motive := fun _ => Row) nil (fun p n _ ih => cons p n (cons 0 0 ih)) r

theorem ev_sq (y : ℝ) : ∀ r : Row, ev (sq r) y = ev r (y ^ 2)
  | nil => rfl
  | cons p n r => by
    change ev (cons p n (cons 0 0 (sq r))) y = _
    rw [ev_cons, ev_cons, ev_sq y r, ev_cons]; push_cast; ring

theorem contDiff_ev : ∀ r : Row, ContDiff ℝ ∞ fun y => ev r y
  | nil => contDiff_const
  | cons p n r => by
    have h : ContDiff ℝ ∞ fun y : ℝ => (p : ℝ) - n + y * ev r y := contDiff_const.add (contDiff_id.mul (contDiff_ev r))
    exact h

/-- A polynomial that is nonnegative on `[0, 1]`. -/
noncomputable def posRow (G e : ℕ) (hs : List ℕ) (p : Row) : Bool := Bool.casesOn (motive := fun _ => Bool) (zeroRow p) (testR 1 G e hs [ [p] ]) true

theorem ev_nonneg_of_posRow {G e : ℕ} (hG : 0 < G) {hs : List ℕ} {p : Row} (h : posRow G e hs p = true) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ ev p y := by
  cases hz : zeroRow p with
  | true => exact (ev_zeroRow y p hz).ge
  | false =>
  have h : testR 1 G e hs [ [p] ] = true := by unfold posRow at h; rw [hz] at h; exact h
  have key : ∀ y, 0 < y → y ≤ 1 → 0 ≤ ev p y := fun y h0 h1 => by
    have := quadV_nonneg_of_testR hG (M := [ [p] ]) (show TriV 1 [ [p] ] from ⟨rfl, trivial⟩) h h0 h1 fun _ => 1
    simpa [quadV, linV] using this
  rcases hy.1.eq_or_lt with h0 | h0
  · rw [← h0]
    refine ge_of_tendsto (x := nhdsWithin (0 : ℝ) (Ioi 0)) (((continuous_ev p).tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx using key x hx.1 hx.2.le
  · exact key y h0 hy.2

/-! ## Integrals -/

/-- `∫₀¹ s^k p(s) ds` -/
noncomputable def itg : ℕ → Row → ℝ
  | _, nil => 0
  | k, cons p n r => ((p : ℝ) - n) / (k + 1) + itg (k + 1) r

theorem integral_ev : ∀ (r : Row) (k : ℕ), ∫ x in (0 : ℝ)..1, x * (x ^ (2 * k) * ev r (x ^ 2)) = 1 / 2 * itg k r
  | nil, k => by simp [itg]
  | cons p n r, k => by
    have e : ∀ x : ℝ, x * (x ^ (2 * k) * ev (cons p n r) (x ^ 2)) = ((p : ℝ) - n) * x ^ (2 * k + 1) + x * (x ^ (2 * (k + 1)) * ev r (x ^ 2)) := fun x => by rw [ev_cons]; ring
    have c1 : Continuous fun x : ℝ => ((p : ℝ) - n) * x ^ (2 * k + 1) := by fun_prop
    have c2 : Continuous fun x : ℝ => x * (x ^ (2 * (k + 1)) * ev r (x ^ 2)) := continuous_id.mul ((continuous_pow _).mul ((continuous_ev r).comp (continuous_pow 2)))
    simp only [e]
    rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), integral_ev r (k + 1), intervalIntegral.integral_const_mul, integral_pow, itg]
    push_cast
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    have : (2 * (k : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp; ring

/-- Upper bounds with the denominator `w`. -/
noncomputable def itgUp (w : ℕ) (r : Row) : ℕ → ℕ :=
  Row.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun p _ _ ih k => Nat.add (Nat.succ (Nat.div (Nat.mul w p) (Nat.succ k))) (ih (Nat.succ k))) r
noncomputable def itgDn (w : ℕ) (r : Row) : ℕ → ℕ :=
  Row.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ n _ ih k => Nat.add (Nat.div (Nat.mul w n) (Nat.succ k)) (ih (Nat.succ k))) r

theorem itg_le (w : ℕ) : ∀ (r : Row) (k : ℕ), w * itg k r ≤ itgUp w r k - itgDn w r k
  | nil, k => by simp [itg, itgUp, itgDn]
  | cons p n r, k => by
    have h := itg_le w r (k + 1)
    have e1 : itgUp w (cons p n r) k = w * p / (k + 1) + 1 + itgUp w r (k + 1) := rfl
    have e2 : itgDn w (cons p n r) k = w * n / (k + 1) + itgDn w r (k + 1) := rfl
    have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have h1 : ((w * p : ℕ) : ℝ) / (k + 1 : ℕ) ≤ ((w * p / (k + 1) : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hk]
      exact_mod_cast (Nat.lt_mul_div_succ (w * p) (Nat.succ_pos k)).le.trans (by rw [mul_comm])
    have h2 : ((w * n / (k + 1) : ℕ) : ℝ) ≤ ((w * n : ℕ) : ℝ) / (k + 1 : ℕ) := Nat.cast_div_le
    rw [itg, e1, e2]
    push_cast at h1 h2 ⊢
    have e3 : (w : ℝ) * (((p : ℝ) - n) / (k + 1) + itg (k + 1) r) = (w : ℝ) * p / (k + 1) - (w : ℝ) * n / (k + 1) + w * itg (k + 1) r := by ring
    rw [e3]; linarith

/-- The value at `1`. -/
noncomputable def sumP (r : Row) : ℕ := Row.rec (motive := fun _ => ℕ) 0 (fun p _ _ ih => Nat.add p ih) r
noncomputable def sumN (r : Row) : ℕ := Row.rec (motive := fun _ => ℕ) 0 (fun _ n _ ih => Nat.add n ih) r

theorem ev_one : ∀ r : Row, ev r 1 = sumP r - sumN r
  | nil => by simp [sumP, sumN]
  | cons p n r => by
    have e1 : sumP (cons p n r) = p + sumP r := rfl
    have e2 : sumN (cons p n r) = n + sumN r := rfl
    rw [ev_cons, ev_one r, e1, e2]; push_cast; ring

noncomputable def neg (r : Row) : Row := scale 0 1 r
theorem ev_neg (r : Row) (y : ℝ) : ev (neg r) y = -ev r y := by rw [neg, ev_scale]; push_cast; ring

/-- The variable times the polynomial. -/
noncomputable def up (r : Row) : Row := cons 0 0 r
theorem ev_up (r : Row) (y : ℝ) : ev (up r) y = y * ev r y := by rw [up, ev_cons]; push_cast; ring

end Row

open Row

/-! ## The functions -/

/-- `(p + i q) / D` -/
noncomputable def cx (D : ℕ) (p q : Row) (s : ℝ) : ℂ := ((ev p s / D : ℝ) : ℂ) + I * ((ev q s / D : ℝ) : ℂ)

theorem cx_re (D : ℕ) (p q : Row) (s : ℝ) : (cx D p q s).re = ev p s / D := by simp [cx]
theorem cx_im (D : ℕ) (p q : Row) (s : ℝ) : (cx D p q s).im = ev q s / D := by simp [cx]

theorem contDiff_cx (D : ℕ) (p q : Row) : ContDiff ℝ ∞ (cx D p q) :=
  (ofRealCLM.contDiff.comp ((contDiff_ev p).div_const _)).add (contDiff_const.mul (ofRealCLM.contDiff.comp ((contDiff_ev q).div_const _)))

theorem deriv_cx (D : ℕ) (p q : Row) : _root_.deriv (cx D p q) = cx D (Row.deriv p) (Row.deriv q) := by
  funext s
  exact ((((hasDerivAt_ev s p).div_const _).ofReal_comp).add ((((hasDerivAt_ev s q).div_const _).ofReal_comp).const_mul I)).deriv

theorem normSq_cx (D : ℕ) (p q : Row) (s : ℝ) : ‖cx D p q s‖ ^ 2 = (ev p s ^ 2 + ev q s ^ 2) / D ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, cx_re, cx_im]; ring

/-- The data of a profile: the common denominator `D`, the wave number `A / d`, a bound `Nn / 2^40` for its norm, a weight, and the rows in powers of `s`. -/
structure PD : Type where
  D : ℕ
  A : ℕ
  d : ℕ
  Nn : ℕ
  g : ℕ
  pr : Row
  pi : Row
  mr : Row
  mi : Row
  xr : Row
  xi : Row

namespace PD

variable (P : PD)

noncomputable def gp : ℝ → ℂ := cx P.D P.pr P.pi
noncomputable def gm : ℝ → ℂ := cx P.D P.mr P.mi
noncomputable def gx : ℝ → ℂ := cx P.D P.xr P.xi
noncomputable def a : ℝ := P.A / P.d

/-- The row of the squares, for the norm. -/
noncomputable def normRow : Row :=
  Row.add (Row.scale 2 0 (up (Row.add (Row.mul P.xr P.xr) (Row.mul P.xi P.xi)))) (Row.add (up (up (Row.add (Row.mul P.pr P.pr) (Row.mul P.pi P.pi)))) (Row.add (Row.mul P.mr P.mr) (Row.mul P.mi P.mi)))

noncomputable def both (b c : Bool) : Bool := Bool.casesOn (motive := fun _ => Bool) b false c

/-- The conditions on a profile. -/
noncomputable def ok : Bool :=
  both (Nat.blt 0 P.D) <| both (Nat.blt 0 P.d) <| both (Nat.blt 0 P.Nn) <|
  both (eqRow (Row.scale P.A 0 P.xr) (Row.scale P.d 0 (Row.add (Row.add (Row.scale 2 0 P.pr) (up (Row.deriv P.pr))) (Row.deriv P.mr)))) <|
  both (eqRow (Row.scale P.A 0 P.xi) (Row.scale P.d 0 (Row.add (Row.add (Row.scale 2 0 P.pi) (up (Row.deriv P.pi))) (Row.deriv P.mi)))) <|
  both (Nat.beq (sumP P.pr) (sumN P.pr)) <| both (Nat.beq (sumP P.pi) (sumN P.pi)) <| both (Nat.beq (sumP P.mr) (sumN P.mr)) <| both (Nat.beq (sumP P.mi) (sumN P.mi)) <|
  both (Nat.beq (sumP P.xr) (sumN P.xr)) <| both (Nat.beq (sumP P.xi) (sumN P.xi)) <|
  Nat.ble (Nat.mul (2 ^ 40) (itgUp (2 ^ 60) P.normRow 0)) (Nat.add (Nat.mul (2 ^ 40) (itgDn (2 ^ 60) P.normRow 0)) (Nat.mul (2 ^ 60) (Nat.mul 2 (Nat.mul (P.D ^ 2) P.Nn))))

theorem and_of_both {b c : Bool} (h : both b c = true) : b = true ∧ c = true := and_of_cases h

variable {P}

theorem ok_spec (h : P.ok = true) : (0 < P.D ∧ 0 < P.d ∧ 0 < P.Nn) ∧ IsProfile P.a P.gp P.gm P.gx ∧ (P.gp 1 = 0 ∧ P.gm 1 = 0 ∧ P.gx 1 = 0) ∧
    2 * ∫ r in (0 : ℝ)..1, r * ∑ i, ‖wq 1 P.gp P.gm P.gx r i‖ ^ 2 ≤ P.Nn / 2 ^ 40 := by
  obtain ⟨h1, h⟩ := and_of_both h
  obtain ⟨h2, h⟩ := and_of_both h
  obtain ⟨h3, h⟩ := and_of_both h
  obtain ⟨h4, h⟩ := and_of_both h
  obtain ⟨h5, h⟩ := and_of_both h
  obtain ⟨w1, h⟩ := and_of_both h
  obtain ⟨w2, h⟩ := and_of_both h
  obtain ⟨w3, h⟩ := and_of_both h
  obtain ⟨w4, h⟩ := and_of_both h
  obtain ⟨w5, h⟩ := and_of_both h
  obtain ⟨w6, h⟩ := and_of_both h
  have hD : 0 < P.D := Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_of_ble_eq_true h1)
  have hd : 0 < P.d := Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_of_ble_eq_true h2)
  have hN : 0 < P.Nn := Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_of_ble_eq_true h3)
  have hD' : (0 : ℝ) < P.D := by exact_mod_cast hD
  have hd' : (0 : ℝ) < P.d := by exact_mod_cast hd
  have z : ∀ {p q : Row}, Nat.beq (sumP p) (sumN p) = true → Nat.beq (sumP q) (sumN q) = true → cx P.D p q 1 = 0 := fun hp hq => by
    rw [cx, ev_one, ev_one, Nat.eq_of_beq_eq_true hp, Nat.eq_of_beq_eq_true hq]; simp
  refine ⟨⟨hD, hd, hN⟩, ⟨contDiff_cx _ _ _, contDiff_cx _ _ _, contDiff_cx _ _ _, fun s => ?_⟩, ⟨z w1 w2, z w3 w4, z w5 w6⟩, ?_⟩
  · have e1 := ev_eqRow h4 s
    have e2 := ev_eqRow h5 s
    simp only [ev_scale, ev_add, ev_up] at e1 e2
    push_cast at e1 e2
    have dD : ((P.D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD'.ne'
    have dd : ((P.d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
    have c1 : ((P.A : ℝ) : ℂ) * (ev P.xr s : ℂ) = (P.d : ℝ) * (2 * (ev P.pr s : ℂ) + s * (ev (Row.deriv P.pr) s : ℂ) + (ev (Row.deriv P.mr) s : ℂ)) := by
      rw [← ofReal_mul, show (P.A : ℝ) * ev P.xr s = P.d * (2 * ev P.pr s + s * ev (Row.deriv P.pr) s + ev (Row.deriv P.mr) s) by linarith]; push_cast; ring
    have c2 : ((P.A : ℝ) : ℂ) * (ev P.xi s : ℂ) = (P.d : ℝ) * (2 * (ev P.pi s : ℂ) + s * (ev (Row.deriv P.pi) s : ℂ) + (ev (Row.deriv P.mi) s : ℂ)) := by
      rw [← ofReal_mul, show (P.A : ℝ) * ev P.xi s = P.d * (2 * ev P.pi s + s * ev (Row.deriv P.pi) s + ev (Row.deriv P.mi) s) by linarith]; push_cast; ring
    rw [gp, gm, gx, deriv_cx, deriv_cx, a]
    simp only [cx, ofReal_div]
    field_simp
    linear_combination c1 + I * c2
  · have hb : (2 : ℝ) ^ 40 * itgUp (2 ^ 60) P.normRow 0 ≤ 2 ^ 40 * itgDn (2 ^ 60) P.normRow 0 + 2 ^ 60 * (2 * (P.D ^ 2 * P.Nn)) := by exact_mod_cast Nat.le_of_ble_eq_true h
    have hi := itg_le (2 ^ 60) P.normRow 0
    have hI := integral_ev P.normRow 0
    have e : ∀ r : ℝ, r * ∑ i, ‖wq 1 P.gp P.gm P.gx r i‖ ^ 2 = 1 / (2 * P.D ^ 2) * (r * (r ^ (2 * 0) * ev P.normRow (r ^ 2))) := fun r => by
      have q0 : ‖wq 1 P.gp P.gm P.gx r 0‖ ^ 2 = r ^ 2 * ‖P.gx (r ^ 2)‖ ^ 2 := by
        change ‖I * r * P.gx (r ^ 2)‖ ^ 2 = _
        rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, mul_pow, Real.norm_eq_abs, _root_.sq_abs]
      have q1 : ‖wq 1 P.gp P.gm P.gx r 1‖ ^ 2 + ‖wq 1 P.gp P.gm P.gx r 2‖ ^ 2 = 1 / 2 * (r ^ 4 * ‖P.gp (r ^ 2)‖ ^ 2 + ‖P.gm (r ^ 2)‖ ^ 2) := by
        change ‖1 / 2 * ((r : ℂ) ^ 2 * P.gp (r ^ 2) + P.gm (r ^ 2))‖ ^ 2 + ‖-(I * (1 : ℝ) / 2) * ((r : ℂ) ^ 2 * P.gp (r ^ 2) - P.gm (r ^ 2))‖ ^ 2 = _
        rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, show (r : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) by push_cast; ring]
        rw [show -(I * ((1 : ℝ) : ℂ) / 2) = -(1 / 2 : ℂ) * I by push_cast; ring, normSq_mul, normSq_mul, normSq_mul, normSq_I, show normSq (-(1 / 2 : ℂ)) = 1 / 4 by norm_num [normSq_apply],
          show normSq (1 / 2 : ℂ) = 1 / 4 by norm_num [normSq_apply] ]
        simp only [normSq_apply, add_re, add_im, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul]; ring
      rw [Fin.sum_univ_three, add_assoc, q1, q0, gx, gp, gm, normSq_cx, normSq_cx, normSq_cx]
      simp only [normRow, ev_add, ev_scale, ev_up, ev_mul]
      push_cast; field_simp; ring
    rw [intervalIntegral.integral_congr fun r _ => e r, intervalIntegral.integral_const_mul, hI]
    have hi' : (2 : ℝ) ^ 60 * itg 0 P.normRow ≤ itgUp (2 ^ 60) P.normRow 0 - itgDn (2 ^ 60) P.normRow 0 := by exact_mod_cast hi
    have h6 : (2 : ℝ) ^ 40 * itg 0 P.normRow ≤ 2 * (P.D ^ 2 * P.Nn) := by
      generalize (itgUp (2 ^ 60) P.normRow 0 : ℝ) = x at hb hi'
      generalize (itgDn (2 ^ 60) P.normRow 0 : ℝ) = y at hb hi'
      generalize itg 0 P.normRow = z at hi' ⊢
      generalize ((P.D : ℝ) ^ 2 * P.Nn) = w at hb ⊢
      norm_num at hb hi' ⊢
      linarith
    rw [le_div_iff₀ (by positivity)]
    have h7 : 2 * (1 / (2 * (P.D : ℝ) ^ 2) * (1 / 2 * itg 0 P.normRow)) * 2 ^ 40 = 1 / (2 * P.D ^ 2) * (2 ^ 40 * itg 0 P.normRow) := by ring
    rw [h7]
    calc _ ≤ 1 / (2 * (P.D : ℝ) ^ 2) * (2 * (P.D ^ 2 * P.Nn)) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by field_simp

end PD

end ShearStability.Cert
