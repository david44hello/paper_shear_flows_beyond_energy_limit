-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Bundle

/-!
# Global stability for one length from its data

`stable_of_data`: the rows of one length, their kernel checks, and the inequalities for single modes with nonnegative wave numbers.
-/

@[expose] public section

namespace ShearStability.Cert

open MeasureTheory Set Complex Tube Row
open scoped ContDiff Interval ComplexConjugate

/-! ## Weights given by rows -/

/-- The function `t(r) / c`. -/
noncomputable def rf (t : Row) (c : ℕ) : ℝ → ℝ := fun r => ev t r / c

theorem continuous_rf (t : Row) (c : ℕ) : Continuous (rf t c) := (continuous_ev t).div_const _

/-- `2 c' x - 2 c x' ∓ (c t' - c' t)`; with it `|T' - T| / 2 + S' ≤ S`. -/
noncomputable def cmpRow (c c' : ℕ) (x x' t t' : Row) (b : Bool) : Row :=
  Row.add (Row.add (Row.scale (2 * c') 0 x) (Row.scale 0 (2 * c) x')) (Bool.casesOn (motive := fun _ => Row) b (Row.add (Row.scale c 0 t') (Row.scale 0 c' t)) (Row.add (Row.scale 0 c t') (Row.scale c' 0 t)))

noncomputable def cmpOk (G e : ℕ) (hs : List ℕ) (c c' : ℕ) (x x' t t' : Row) : Bool :=
  PD.both (posRow G e hs (cmpRow c c' x x' t t' false)) (posRow G e hs (cmpRow c c' x x' t t' true))

theorem cmp_spec {G e : ℕ} {hs : List ℕ} {c c' : ℕ} {x x' t t' : Row} (h : cmpOk G e hs c c' x x' t t' = true) (hG : 0 < G) (hc : 0 < c) (hc' : 0 < c') :
    ∀ r ∈ Ioo (0 : ℝ) 1, |rf t' c' r - rf t c r| / 2 + rf x' c' r ≤ rf x c r := by
  intro r hr
  obtain ⟨h1, h2⟩ := PD.and_of_both h
  have k1 := ev_nonneg_of_posRow hG h1 (Ioo_subset_Icc_self hr)
  have k2 := ev_nonneg_of_posRow hG h2 (Ioo_subset_Icc_self hr)
  have c0 : (0 : ℝ) < c := by exact_mod_cast hc
  have c1 : (0 : ℝ) < c' := by exact_mod_cast hc'
  simp only [cmpRow, ev_add, ev_scale] at k1 k2
  push_cast at k1 k2
  have e : rf t' c' r - rf t c r = (c * ev t' r - c' * ev t r) / (c * c') := by simp only [rf]; field_simp
  have b : |c * ev t' r - c' * ev t r| ≤ 2 * c' * ev x r - 2 * c * ev x' r := abs_le.2 ⟨by linarith, by linarith⟩
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < c * c')]
  have b2 := div_le_div_of_nonneg_right b (by positivity : (0 : ℝ) ≤ c * c' * 2)
  have e2 : |c * ev t' r - c' * ev t r| / (c * c') / 2 = |c * ev t' r - c' * ev t r| / (c * c' * 2) := by field_simp
  have e3 : (2 * c' * ev x r - 2 * c * ev x' r) / (c * c' * 2) = rf x c r - rf x' c' r := by simp only [rf]; field_simp
  rw [e2]; rw [e3] at b2; linarith

/-- A certificate with other weights. -/
theorem mono_rf {vn vd vn' vd' c c' m : ℕ} {x x' p p' t t' : Row} {a : ℝ} (h : ModePos (vn / vd) (rf t c) (rf x c) (rf p c) a m) {G e G₂ e₂ : ℕ} {hs hs₂ : List ℕ}
    (hx : cmpOk G e hs c c' x x' t t' = true) (hp : cmpOk G₂ e₂ hs₂ c c' p p' t t' = true) (hG : 0 < G) (hG₂ : 0 < G₂) (hc : 0 < c) (hc' : 0 < c')
    (h1 : vn * vd' ≤ vn' * vd) (h2 : 0 < vd) (h3 : 0 < vd') (h4 : 0 < vn') : ModePos (vn' / vd') (rf t' c') (rf x' c') (rf p' c') a m := by
  have d1 : (0 : ℝ) < vd := by exact_mod_cast h2
  have d2 : (0 : ℝ) < vd' := by exact_mod_cast h3
  have d3 : (0 : ℝ) < vn' := by exact_mod_cast h4
  exact h.mono (by rw [div_le_div_iff₀ d1 d2]; exact_mod_cast h1) (by positivity) (continuous_rf _ _) (continuous_rf _ _) (continuous_rf _ _) (continuous_rf _ _) (continuous_rf _ _)
    (continuous_rf _ _) (cmp_spec hx hG hc hc') (cmp_spec hp hG₂ hc hc')

/-- Large wave numbers, for weights that are at most `M / 8`. -/
theorem large_rf {vn vd c m : ℕ} {x p t : Row} {a : ℝ} {M : ℕ} {G e G₂ e₂ : ℕ} {hs hs₂ : List ℕ} (hx : cmpOk G e hs 8 c (cst M 0) x nil t = true)
    (hp : cmpOk G₂ e₂ hs₂ 8 c (cst M 0) p nil t = true) (hG : 0 < G) (hG₂ : 0 < G₂) (hc : 0 < c) (hd : 0 < vd) (h : 10 ≤ a ∨ 11 ≤ m) (hM : M * vd ≤ 800 * vn) :
    ModePos (vn / vd) (rf t c) (rf x c) (rf p c) a m := by
  have d1 : (0 : ℝ) < vd := by exact_mod_cast hd
  have hM' : (M / 8 : ℝ) ≤ vn / vd * 100 := by
    have : (M * vd : ℝ) ≤ 800 * vn := by exact_mod_cast hM
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) d1]; linarith
  have hν : (0 : ℝ) ≤ vn / vd := by positivity
  have e0 : ∀ r : ℝ, rf nil 8 r = 0 := fun r => by simp [rf]
  have e1 : ∀ r : ℝ, rf (cst M 0) 8 r = M / 8 := fun r => by simp [rf, cst]
  have k1 := cmp_spec hx hG (by norm_num) hc
  have k2 := cmp_spec hp hG₂ (by norm_num) hc
  simp only [e0, e1, sub_zero] at k1 k2
  have big : ∀ b : ℝ, 100 ≤ b → (M / 8 : ℝ) ≤ vn / vd * b := fun b hb => hM'.trans (mul_le_mul_of_nonneg_left hb hν)
  refine modePos_large hν k1 k2 (big _ ?_) fun hm => big _ ?_
  · rcases h with h | h
    · nlinarith [sq_nonneg (|((m : ℤ) : ℝ)| - 1)]
    · have : (11 : ℝ) ≤ |((m : ℤ) : ℝ)| := by rw [Int.cast_natCast, abs_of_nonneg (by positivity)]; exact_mod_cast h
      nlinarith [sq_nonneg a]
  · rcases h with h | h
    · nlinarith
    · rw [Int.cast_natCast, abs_of_nonneg (by positivity)] at hm
      have : m = 0 := by exact_mod_cast hm
      omega

/-- `- 2 r`, with the denominator `2^21`. -/
noncomputable def tB : Row := up (cst 0 (2 ^ 22))

theorem rf_tB : rf tB (2 ^ 21) = fun r => -2 * r := by funext r; simp only [rf, tB, ev_up, cst, ev_cons, ev_nil]; push_cast; ring

/-! ## The mean flow -/

/-- The mean flow `h` and the trial function `m`, with the denominator `2^24`, `ℓ / 2 = en / 2^18`, `C₁ = cn / 2^40`, and the number of the Poincaré inequality. -/
structure FD : Type where
  h : Row
  m : Row
  en : ℕ
  cn : ℕ
  cq : ℕ

namespace FD

variable (F : FD)

noncomputable def fl (s : ℝ) : ℝ := ev F.h s / 2 ^ 24

/-- `- 2 r - 2 r h'`, with the denominator `2^24`. -/
noncomputable def tA : Row := up (Row.add (cst 0 (2 ^ 25)) (Row.sq (Row.scale 0 2 (Row.deriv F.h))))
noncomputable def xA : Row := cst (F.en * 2 ^ 6) 0

/-- The integrand of the functional at the trial function, with the sign `-`. -/
noncomputable def nR (vn vd : ℕ) : Row :=
  Row.add (Row.scale 0 (vn * 2 ^ 18 * 4) (up (Row.mul (Row.deriv F.m) (Row.add (Row.deriv F.m) (Row.deriv F.h))))) (Row.scale (vd * F.en) 0 (Row.mul (Row.add F.m F.h) (Row.add F.m F.h)))
/-- The residual. -/
noncomputable def rR (vn vd : ℕ) : Row :=
  Row.add (Row.scale (vn * 2 ^ 18) 0 (Row.add (Row.scale 8 0 (Row.add (Row.deriv F.m) (up (Row.deriv (Row.deriv F.m))))) (Row.scale 4 0 (Row.add (Row.deriv F.h) (up (Row.deriv (Row.deriv F.h)))))))
    (Row.scale (2 * F.en * vd) 0 (Row.add F.m F.h))
noncomputable def hR : Row := up (Row.scale 4 0 (Row.mul (Row.deriv F.h) (Row.deriv F.h)))

/-- The conditions on the mean flow, for the viscosities `vn / vd` and `wn / wd`, and the size `ρn / 2^26` of the ball. -/
noncomputable def ok (vn vd wn wd ρn : ℕ) : Bool :=
  PD.both (Nat.beq (sumP F.h) (sumN F.h)) <| PD.both (Nat.beq (sumP F.m) (sumN F.m)) <| PD.both (Nat.blt 0 F.en) <| PD.both (Nat.blt 0 F.cq) <|
  PD.both (Nat.ble (F.en * vd) (vn * 2 ^ 18)) <| PD.both (Nat.ble (F.cq + F.en * vd) (2 * vn * 2 ^ 18)) <|
  PD.both (Nat.ble (2 ^ 40 * (4 * F.cq * itgUp (2 ^ 60) (F.nR vn vd) 0 + itgUp (2 ^ 60) (Row.mul (F.rR vn vd) (F.rR vn vd)) 0))
    (2 ^ 40 * (4 * F.cq * itgDn (2 ^ 60) (F.nR vn vd) 0 + itgDn (2 ^ 60) (Row.mul (F.rR vn vd) (F.rR vn vd)) 0) + 2 ^ 60 * (4 * F.cq * (2 * 2 ^ 48 * vd * 2 ^ 18 * F.cn)))) <|
  PD.both (Nat.ble (wn * 2 ^ 40 * itgUp (2 ^ 60) F.hR 0) (wn * 2 ^ 40 * itgDn (2 ^ 60) F.hR 0 + 2 ^ 60 * (wd * 2 * 2 ^ 48 * 8 * F.cn))) (Nat.blt (32 * F.cn) (ρn * F.en))

variable {F}

theorem hasDerivAt_sq (p : Row) (r : ℝ) : HasDerivAt (fun r : ℝ => ev p (r ^ 2)) (2 * r * ev (Row.deriv p) (r ^ 2)) r := by
  have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  exact (HasDerivAt.comp (h₂ := fun t => ev p t) r (hasDerivAt_ev (r ^ 2) p) h2).congr_deriv (by ring)

theorem hasDerivAt_even (p : Row) (c r : ℝ) : HasDerivAt (fun r : ℝ => ev p (r ^ 2) / c) (2 * r * ev (Row.deriv p) (r ^ 2) / c) r :=
  (hasDerivAt_sq p r).div_const c

theorem hasDerivAt_even' (p : Row) (c r : ℝ) : HasDerivAt (fun r : ℝ => 2 * r * ev (Row.deriv p) (r ^ 2) / c)
    ((2 * ev (Row.deriv p) (r ^ 2) + 4 * r ^ 2 * ev (Row.deriv (Row.deriv p)) (r ^ 2)) / c) r :=
  ((((hasDerivAt_id' r).const_mul 2).mul (hasDerivAt_sq (Row.deriv p) r)).div_const c).congr_deriv (by ring)

theorem deriv_fl : _root_.deriv F.fl = fun s => ev (Row.deriv F.h) s / 2 ^ 24 := by
  funext s; exact ((hasDerivAt_ev s F.h).div_const _).deriv

theorem flow_spec {L : ℝ} {vn vd wn wd ρn : ℕ} (h : F.ok vn vd wn wd ρn = true) (hn : 0 < vn) (hd : 0 < vd) (hw : 0 < wd)
    (single : ∀ n : ℤ × ℤ, n ≠ 0 → ModePos (vn / vd) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) (2 * Real.pi * n.1 / L) n.2) :
    FlowCert L (vn / vd) (2 * F.en / 2 ^ 18) (F.cn / 2 ^ 40) F.fl ∧ (wn / wd : ℝ) * (∫ r in (0 : ℝ)..1, r * (2 * r * _root_.deriv F.fl (r ^ 2)) ^ 2) ≤ 8 * (F.cn / 2 ^ 40) ∧
      4 * (F.cn / 2 ^ 40 : ℝ) / (2 * F.en / 2 ^ 18) < ρn / 2 ^ 26 := by
  obtain ⟨h1, h⟩ := PD.and_of_both h
  obtain ⟨h2, h⟩ := PD.and_of_both h
  obtain ⟨h3, h⟩ := PD.and_of_both h
  obtain ⟨h4, h⟩ := PD.and_of_both h
  obtain ⟨h5, h⟩ := PD.and_of_both h
  obtain ⟨h6, h⟩ := PD.and_of_both h
  obtain ⟨h7, h⟩ := PD.and_of_both h
  obtain ⟨h8, h9⟩ := PD.and_of_both h
  have vn0 : (0 : ℝ) < vn := by exact_mod_cast hn
  have vd0 : (0 : ℝ) < vd := by exact_mod_cast hd
  have wd0 : (0 : ℝ) < wd := by exact_mod_cast hw
  have en0 : (0 : ℝ) < F.en := by exact_mod_cast pos_of_blt h3
  have cq0 : (0 : ℝ) < F.cq := by exact_mod_cast pos_of_blt h4
  have h5' : (F.en * vd : ℝ) ≤ vn * 2 ^ 18 := by exact_mod_cast Nat.le_of_ble_eq_true h5
  have h6' : (F.cq + F.en * vd : ℝ) ≤ 2 * vn * 2 ^ 18 := by exact_mod_cast Nat.le_of_ble_eq_true h6
  have h9' : (32 * F.cn : ℝ) < ρn * F.en := by exact_mod_cast Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h9)
  have h7' : (2 : ℝ) ^ 40 * (4 * F.cq * itgUp (2 ^ 60) (F.nR vn vd) 0 + itgUp (2 ^ 60) (Row.mul (F.rR vn vd) (F.rR vn vd)) 0) ≤
      2 ^ 40 * (4 * F.cq * itgDn (2 ^ 60) (F.nR vn vd) 0 + itgDn (2 ^ 60) (Row.mul (F.rR vn vd) (F.rR vn vd)) 0) + 2 ^ 60 * (4 * F.cq * (2 * 2 ^ 48 * vd * 2 ^ 18 * F.cn)) := by
    exact_mod_cast Nat.le_of_ble_eq_true h7
  have h8' : (wn : ℝ) * 2 ^ 40 * itgUp (2 ^ 60) F.hR 0 ≤ wn * 2 ^ 40 * itgDn (2 ^ 60) F.hR 0 + 2 ^ 60 * (wd * 2 * 2 ^ 48 * 8 * F.cn) := by exact_mod_cast Nat.le_of_ble_eq_true h8
  have up : ∀ R : Row, (2 : ℝ) ^ 60 * itg 0 R ≤ itgUp (2 ^ 60) R 0 - itgDn (2 ^ 60) R 0 := fun R => by exact_mod_cast itg_le (2 ^ 60) R 0
  refine ⟨⟨(contDiff_ev F.h).div_const _, ?_, by positivity, by positivity, ?_, fun n hn0 => ?_, fun m hm hm1 => ?_⟩, ?_, ?_⟩
  · rw [fl, ev_one, Nat.eq_of_beq_eq_true h1, sub_self, zero_div]
  · rw [div_div, div_le_div_iff₀ (by positivity) vd0]; linarith
  · have e1 : rf F.tA (2 ^ 24) = fun r => -2 * r - 2 * r * _root_.deriv F.fl (r ^ 2) := by
      funext r; simp only [rf, tA, ev_up, ev_add, ev_sq, ev_scale, cst, ev_cons, ev_nil, deriv_fl]; push_cast; ring
    have e2 : rf F.xA (2 ^ 24) = fun _ => 2 * (F.en : ℝ) / 2 ^ 18 / 2 := by
      funext r; simp only [rf, xA, cst, ev_cons, ev_nil]; push_cast; ring
    have := single n hn0
    rwa [e1, e2] at this
  · -- the mean mode
    simp only [deriv_fl, fl]
    have cc := fun p : Row => (continuous_ev p).comp (continuous_pow 2 : Continuous fun r : ℝ => r ^ 2)
    simp only [Function.comp_def] at cc
    have c1 := cc F.h
    have c2 := cc (Row.deriv F.h)
    have c3 := cc (Row.deriv (Row.deriv F.h))
    have c4 := cc (Row.deriv (Row.deriv F.m))
    have c5 := cc (Row.deriv F.m)
    have key := mean_ge_disc (ν := (vn / vd : ℝ)) (ℓ := 2 * F.en / 2 ^ 18) (c₀ := F.cq / (vd * 2 ^ 18)) (h := fun r => ev F.h (r ^ 2) / 2 ^ 24)
      (h₁ := fun r => 2 * r * ev (Row.deriv F.h) (r ^ 2) / 2 ^ 24) (h₂ := fun r => (2 * ev (Row.deriv F.h) (r ^ 2) + 4 * r ^ 2 * ev (Row.deriv (Row.deriv F.h)) (r ^ 2)) / 2 ^ 24)
      (m₀ := fun r => ev F.m (r ^ 2) / 2 ^ 24) (m₁ := fun r => 2 * r * ev (Row.deriv F.m) (r ^ 2) / 2 ^ 24)
      (m₂ := fun r => (2 * ev (Row.deriv F.m) (r ^ 2) + 4 * r ^ 2 * ev (Row.deriv (Row.deriv F.m)) (r ^ 2)) / 2 ^ 24) (ρ := fun r => ev (F.rR vn vd) (r ^ 2) / (2 ^ 24 * vd * 2 ^ 18))
      (by positivity) (by positivity) (by
        have e : (F.cq / (vd * 2 ^ 18) + 2 * F.en / 2 ^ 18 / 2 : ℝ) = (F.cq + F.en * vd) / (vd * 2 ^ 18) := by field_simp
        rw [e, div_le_iff₀ (by positivity)]
        refine h6'.trans (le_of_eq ?_); field_simp)
      (fun r => hasDerivAt_even F.h _ r) (fun r => hasDerivAt_even' F.h _ r) (by fun_prop) (fun r => hasDerivAt_even F.m _ r) (fun r => hasDerivAt_even' F.m _ r) (by fun_prop)
      (by simp only [one_pow]; rw [ev_one, Nat.eq_of_beq_eq_true h2, sub_self, zero_div]) ((cc _).div_const _)
      (fun r => by simp only [rR, ev_add, ev_scale, ev_up]; push_cast; field_simp; ring) hm hm1
    have i1 : ∫ r in (0 : ℝ)..1, r * ((vn / vd : ℝ) * (2 * r * ev (Row.deriv F.m) (r ^ 2) / 2 ^ 24) ^ 2 + (vn / vd : ℝ) * (2 * r * ev (Row.deriv F.h) (r ^ 2) / 2 ^ 24) *
        (2 * r * ev (Row.deriv F.m) (r ^ 2) / 2 ^ 24) - 2 * F.en / 2 ^ 18 / 2 * (ev F.m (r ^ 2) / 2 ^ 24 + ev F.h (r ^ 2) / 2 ^ 24) ^ 2) = -(1 / (2 ^ 48 * vd * 2 ^ 18)) * (1 / 2 * itg 0 (F.nR vn vd)) := by
      rw [← integral_ev, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [nR, ev_add, ev_scale, ev_up, ev_mul]; push_cast; field_simp; ring
    have i2 : ∫ r in (0 : ℝ)..1, r * (ev (F.rR vn vd) (r ^ 2) / (2 ^ 24 * vd * 2 ^ 18)) ^ 2 = 1 / (2 ^ 48 * vd ^ 2 * 2 ^ 36) * (1 / 2 * itg 0 (Row.mul (F.rR vn vd) (F.rR vn vd))) := by
      rw [← integral_ev, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [ev_mul]; field_simp; ring
    rw [i1, i2] at key
    have e : ∀ r : ℝ, (vn / vd : ℝ) * (2 * r * (ev (Row.deriv F.h) (r ^ 2) / 2 ^ 24)) = (vn / vd : ℝ) * (2 * r * ev (Row.deriv F.h) (r ^ 2) / 2 ^ 24) := fun r => by ring
    simp only [e]
    refine le_trans ?_ key
    have u1 := up (F.nR vn vd)
    have u2 := up (Row.mul (F.rR vn vd) (F.rR vn vd))
    generalize itg 0 (F.nR vn vd) = a1 at u1 ⊢
    generalize itg 0 (Row.mul (F.rR vn vd) (F.rR vn vd)) = a2 at u2 ⊢
    have b1 : 4 * F.cq * a1 + a2 ≤ 4 * F.cq * (2 * 2 ^ 48 * vd * 2 ^ 18 * F.cn) / 2 ^ 40 := by
      have u1' := mul_le_mul_of_nonneg_left u1 (by positivity : (0 : ℝ) ≤ 4 * F.cq)
      rw [le_div_iff₀ (by positivity)]
      have : (2 : ℝ) ^ 60 * ((4 * F.cq * a1 + a2) * 2 ^ 40) ≤ 2 ^ 60 * (4 * F.cq * (2 * 2 ^ 48 * vd * 2 ^ 18 * F.cn)) := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have e1 : -(1 / (2 ^ 48 * (vd : ℝ) * 2 ^ 18)) * (1 / 2 * a1) - 1 / (2 ^ 48 * (vd : ℝ) ^ 2 * 2 ^ 36) * (1 / 2 * a2) / (4 * (F.cq / (vd * 2 ^ 18))) =
        -((4 * F.cq * a1 + a2) / (4 * F.cq * (2 * 2 ^ 48 * vd * 2 ^ 18))) := by field_simp; ring
    rw [e1, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    refine b1.trans (le_of_eq ?_); ring
  · have i3 : ∫ r in (0 : ℝ)..1, r * (2 * r * _root_.deriv F.fl (r ^ 2)) ^ 2 = 1 / 2 ^ 48 * (1 / 2 * itg 0 F.hR) := by
      rw [← integral_ev, ← intervalIntegral.integral_const_mul, deriv_fl]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [hR, ev_up, ev_scale, ev_mul]; push_cast; field_simp; ring
    rw [i3]
    have u3 := mul_le_mul_of_nonneg_left (up F.hR) (by positivity : (0 : ℝ) ≤ wn * 2 ^ 40)
    generalize itg 0 F.hR = a3 at u3 ⊢
    have : (2 : ℝ) ^ 60 * (wn * 2 ^ 40 * a3) ≤ 2 ^ 60 * (wd * 2 * 2 ^ 48 * 8 * F.cn) := by linarith
    have b3 := le_of_mul_le_mul_left this (by positivity)
    rw [show (wn / wd : ℝ) * (1 / 2 ^ 48 * (1 / 2 * a3)) = wn * 2 ^ 40 * a3 / (wd * 2 * 2 ^ 48 * 2 ^ 40) by field_simp, div_le_iff₀ (by positivity)]
    refine b3.trans (le_of_eq ?_); field_simp
  · rw [div_lt_iff₀ (by positivity)]
    have : (ρn / 2 ^ 26 : ℝ) * (2 * F.en / 2 ^ 18) = ρn * F.en / 2 ^ 43 := by ring
    rw [this, lt_div_iff₀ (by positivity)]
    calc 4 * (F.cn / 2 ^ 40 : ℝ) * 2 ^ 43 = 32 * F.cn := by ring
      _ < _ := h9'

end FD

/-! ## The theorem -/

/-- The five bounds `b` with the denominator `2^20`. -/
noncomputable def boundOk (i : ℕ) (b : Row) (p₀ : PD) (ps : List PD) (G e : ℕ) (hs : List ℕ) (G' e' : ℕ) (hs' : List ℕ) : Bool :=
  PD.both (Nat.blt 0 G) <| PD.both (Nat.blt 0 G') <| PD.both (posRow G e hs b) (posRow G' e' hs' (Row.add (Row.scale (2 ^ 20) 0 (Row.mul b b)) (Row.neg (strainRow i p₀ ps))))

/-- The weights `S_x` and `S_⊥`, with the denominator `2^21`. -/
noncomputable def rowX (b₀ b₁ b₂ : Row) : Row := Row.add (Row.add (Row.scale 2 0 b₀) (Row.add b₁ b₂)) (cst 8 0)
noncomputable def rowP (b₀ b₁ b₂ b₃ b₄ : Row) : Row := Row.add (Row.add (Row.add b₀ b₁) (Row.add (Row.add b₂ b₃) b₄)) (cst 8 0)

theorem bound_spec {i : Fin 5} {b : Row} {p₀ : PD} {ps : List PD} {G e G' e' α β ρn : ℕ} {hs hs' : List ℕ} (h : boundOk i b p₀ ps G e hs G' e' hs' = true)
    (hl : listOk α β ρn p₀ ps = true) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ ev b (r ^ 2) / 2 ^ 20 ∧
      (ρn / 2 ^ 26 : ℝ) * (2 * ∑ k : Fin (2 * ps.length + 1), (pick p₀ ps (wj k)).Nn / 2 ^ 40 *
        mod5 (pick p₀ ps (wj k)).a (pick p₀ ps (wj k)).gp (pick p₀ ps (wj k)).gm (pick p₀ ps (wj k)).gx r i ^ 2) ≤ (ev b (r ^ 2) / 2 ^ 20) ^ 2 := by
  obtain ⟨h1, h⟩ := PD.and_of_both h
  obtain ⟨h2, h⟩ := PD.and_of_both h
  obtain ⟨h3, h4⟩ := PD.and_of_both h
  obtain ⟨⟨o1, -, o3⟩, o4⟩ := list_spec hl
  have hr2 : r ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, pow_le_one₀ hr.1 hr.2⟩
  have k1 := ev_nonneg_of_posRow (pos_of_blt h1) h3 hr2
  have k2 := ev_nonneg_of_posRow (pos_of_blt h2) h4 hr2
  refine ⟨by positivity, ?_⟩
  rw [sum_wj (fun j => (pick p₀ ps j).Nn / 2 ^ 40 * mod5 (pick p₀ ps j).a (pick p₀ ps j).gp (pick p₀ ps j).gm (pick p₀ ps j).gx r i ^ 2)]
  have q0 := PD.weight_le o3 o1 r i
  have q1 : ∀ j ∈ Finset.range ps.length, (ρn / 2 ^ 26 : ℝ) * (2 * ((2 : ℕ) * ((pick p₀ ps (j + 1)).Nn / 2 ^ 40 *
      mod5 (pick p₀ ps (j + 1)).a (pick p₀ ps (j + 1)).gp (pick p₀ ps (j + 1)).gm (pick p₀ ps (j + 1)).gx r i ^ 2))) ≤
      (ps.getD j p₀).g * ev ((ps.getD j p₀).sRow i) (r ^ 2) / 2 ^ 60 := fun j hj => PD.weight_le (o4 j (Finset.mem_range.1 hj)).2.2 (o4 j (Finset.mem_range.1 hj)).1 r i
  have q2 := Finset.sum_le_sum q1
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div] at q2
  have e := ev_strainRow i p₀ ps (r ^ 2)
  rw [ev_add, ev_scale, ev_mul, Row.ev_neg, e] at k2
  push_cast at k2 q0 q2
  have q0' : (ρn / 2 ^ 26 : ℝ) * (2 * ((pick p₀ ps 0).Nn / 2 ^ 40 * mod5 (pick p₀ ps 0).a (pick p₀ ps 0).gp (pick p₀ ps 0).gm (pick p₀ ps 0).gx r i ^ 2)) ≤
      p₀.g * ev (p₀.sRow i) (r ^ 2) / 2 ^ 60 := by rw [one_mul] at q0; exact q0
  have e2 : (ev b (r ^ 2) / 2 ^ 20) ^ 2 = 2 ^ 20 * (ev b (r ^ 2) * ev b (r ^ 2)) / 2 ^ 60 := by ring
  have q3 : (p₀.g * ev (p₀.sRow i) (r ^ 2) + ∑ j ∈ Finset.range ps.length, (ps.getD j p₀).g * ev ((ps.getD j p₀).sRow i) (r ^ 2)) / 2 ^ 60 ≤
      2 ^ 20 * (ev b (r ^ 2) * ev b (r ^ 2)) / 2 ^ 60 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [e2, mul_add, mul_add]
  rw [add_div] at q3
  linarith

/-- **Global stability for one length.** `α / β` is the smallest wave number, the length is `2 π / (α / β)`. -/
theorem stable_of_data {α β ρn vn vd wn wd un ud : ℕ} (hα : 0 < α) (hβ : 0 < β) {p₀ : PD} {ps : List PD} {b₀ b₁ b₂ b₃ b₄ : Row} {F : FD} (hvn : 0 < vn) (hvd : 0 < vd) (hwd : 0 < wd) (hud : 0 < ud)
    (huw : un * wd < wn * ud) (hl : listOk α β ρn p₀ ps = true) {G e G' e' : Fin 5 → ℕ} {hs hs' : Fin 5 → List ℕ}
    (hb : ∀ i : Fin 5, boundOk i ((![b₀, b₁, b₂, b₃, b₄] : Fin 5 → Row) i) p₀ ps (G i) (e i) (hs i) (G' i) (e' i) (hs' i) = true) (hF : F.ok vn vd wn wd ρn = true)
    (rest : ∀ j m : ℕ, (m = 1 → ps.length < j) → ModePos (vn / vd) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) (α / β * j) m)
    (weight : ∀ j ≤ ps.length, ModePosW (vn / vd) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) (pick p₀ ps j).a
      (zU (pick p₀ ps j).gx) (zV (pick p₀ ps j).gm) (zP (pick p₀ ps j).gp (pick p₀ ps j).gm) (lU (vn / vd) (1 : ℕ) (pick p₀ ps j).a (pick p₀ ps j).gx)
      (lV (vn / vd) (1 : ℕ) (pick p₀ ps j).a (pick p₀ ps j).gm (pick p₀ ps j).gx) (lP (vn / vd) (1 : ℕ) (pick p₀ ps j).a (pick p₀ ps j).gp (pick p₀ ps j).gm (pick p₀ ps j).gx))
    (weight' : ∀ j ≤ ps.length, ModePosW ((1 : ℕ) / (1 : ℕ)) (rf nil 1) (rf nil 1) (rf nil 1) (pick p₀ ps j).a
      (zU (pick p₀ ps j).gx) (zV (pick p₀ ps j).gm) (zP (pick p₀ ps j).gp (pick p₀ ps j).gm) (lU ((1 : ℕ) / (1 : ℕ)) (0 : ℕ) (pick p₀ ps j).a (pick p₀ ps j).gx)
      (lV ((1 : ℕ) / (1 : ℕ)) (0 : ℕ) (pick p₀ ps j).a (pick p₀ ps j).gm (pick p₀ ps j).gx) (lP ((1 : ℕ) / (1 : ℕ)) (0 : ℕ) (pick p₀ ps j).a (pick p₀ ps j).gp (pick p₀ ps j).gm (pick p₀ ps j).gx))
    (single : ∀ j m : ℕ, ¬(j = 0 ∧ m = 0) → ModePos (vn / vd) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) (α / β * j) m)
    (energy : ∀ j m : ℕ, ModePos (un / ud) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) (α / β * j) m) {ν : ℝ} (hν : (vn / vd : ℝ) ≤ ν) :
    (pipeFlow (2 * Real.pi / (α / β))).GloballyStable ν := by
  have α0 : (0 : ℝ) < α := by exact_mod_cast hα
  have β0 : (0 : ℝ) < β := by exact_mod_cast hβ
  have ud0 : (0 : ℝ) < ud := by exact_mod_cast hud
  have wd0 : (0 : ℝ) < wd := by exact_mod_cast hwd
  have hL : 0 < 2 * Real.pi / (α / β : ℝ) := by positivity
  have wave_num : ∀ x : ℝ, 2 * Real.pi * x / (2 * Real.pi / (α / β : ℝ)) = α / β * x := fun x => by have := Real.pi_ne_zero; field_simp
  obtain ⟨⟨o1, o2, o3⟩, o4⟩ := list_spec hl
  have ok : ∀ j ≤ ps.length, (pick p₀ ps j).ok = true := fun j hj => by
    cases j with
    | zero => exact o1
    | succ j => exact (o4 j hj).1
  have ha : ∀ j ≤ ps.length, (pick p₀ ps j).a = 2 * Real.pi * (j : ℕ) / (2 * Real.pi / (α / β : ℝ)) := fun j hj => by
    rw [wave_num]
    cases j with
    | zero => change (p₀.A / p₀.d : ℝ) = _; rw [o2]; simp
    | succ j =>
      have hd := (PD.ok_spec (o4 j hj).1).1.2.1
      have hd' : ((ps.getD j p₀).d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have h : ((ps.getD j p₀).A * β : ℝ) = α * (j + 1) * (ps.getD j p₀).d := by exact_mod_cast (o4 j hj).2.1
      change ((ps.getD j p₀).A / (ps.getD j p₀).d : ℝ) = _
      push_cast; field_simp; linarith
  have nat : ∀ {ν : ℝ} {T Sx Sp : ℝ → ℝ} (n : ℤ × ℤ), ModePos ν T Sx Sp (α / β * n.1.natAbs) n.2.natAbs → ModePos ν T Sx Sp (2 * Real.pi * n.1 / (2 * Real.pi / (α / β : ℝ))) n.2 :=
    fun n h => modePos_of_nat hL n (by rw [wave_num]; exact h)
  obtain ⟨F1, F2, F3⟩ := F.flow_spec (L := 2 * Real.pi / (α / β : ℝ)) hF hvn hvd hwd fun n hn => nat n (single _ _ fun h => hn (by
    obtain ⟨n1, n2⟩ := n
    exact Prod.ext (Int.natAbs_eq_zero.1 h.1) (Int.natAbs_eq_zero.1 h.2)))
  have ez : rf nil (2 ^ 21) = fun _ => 0 := by funext r; simp [rf]
  have e1 : rf nil 1 = fun _ => 0 := by funext r; simp [rf]
  have ex : rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21) = fun r => (fun s => ev (rowX b₀ b₁ b₂) s / 2 ^ 21) (r ^ 2) := by funext r; simp only [rf, ev_sq]; norm_num
  have ep : rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21) = fun r => (fun s => ev (rowP b₀ b₁ b₂ b₃ b₄) s / 2 ^ 21) (r ^ 2) := by funext r; simp only [rf, ev_sq]; norm_num
  rw [ex, ep, rf_tB] at rest
  rw [ex, ep, rf_tB] at weight
  rw [e1] at weight'
  rw [ez, rf_tB] at energy
  have C : WaveCert (waves (2 * Real.pi / (α / β : ℝ)) ps.length (pick p₀ ps) ok ha) (vn / vd) (ρn / 2 ^ 26) (8 / 2 ^ 21) (fun s => ev (rowX b₀ b₁ b₂) s / 2 ^ 21)
      (fun s => ev (rowP b₀ b₁ b₂ b₃ b₄) s / 2 ^ 21) (fun i s => ev ((![b₀, b₁, b₂, b₃, b₄] : Fin 5 → Row) i) s / 2 ^ 20) := {
    contx := (continuous_ev _).div_const _
    contp := (continuous_ev _).div_const _
    pos := by norm_num
    bound := fun r hr i => by
      have h := bound_spec (hb i) hl hr
      refine ⟨h.1, (le_of_eq ?_).trans h.2⟩
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (waves (2 * Real.pi / (α / β : ℝ)) ps.length (pick p₀ ps) ok ha).a k = (pick p₀ ps (wj k)).a := (ha _ (wj_le k.2)).symm
      rw [hk]; rfl
    sumx := fun s => by
      change _ = ev b₀ s / 2 ^ 20 + 1 / 2 * (ev b₁ s / 2 ^ 20 + ev b₂ s / 2 ^ 20) + _
      simp only [rowX, ev_add, ev_scale, cst, ev_cons, ev_nil]; push_cast; ring
    sump := fun s => by
      change _ = 1 / 2 * (ev b₀ s / 2 ^ 20 + ev b₁ s / 2 ^ 20 + ev b₂ s / 2 ^ 20 + ev b₃ s / 2 ^ 20 + ev b₄ s / 2 ^ 20) + _
      simp only [rowP, ev_add, cst, ev_cons, ev_nil]; push_cast; ring
    rest := fun n hn => nat n (rest _ _ fun h1 => by
      by_contra h2
      obtain ⟨k, h3⟩ := exists_wave (pick p₀ ps) ok ha n h1 (not_lt.1 h2)
      rcases h3 with h3 | h3
      · exact (hn k).1 h3
      · exact (hn k).2 h3)
    weight := fun k => by
      have hk : (waves (2 * Real.pi / (α / β : ℝ)) ps.length (pick p₀ ps) ok ha).a k = (pick p₀ ps (wj k)).a := (ha _ (wj_le k.2)).symm
      have h := weight _ (wj_le k.2)
      rw [Nat.cast_one] at h
      rw [hk]; exact h
    weight' := fun k => by
      have hk : (waves (2 * Real.pi / (α / β : ℝ)) ps.length (pick p₀ ps) ok ha).a k = (pick p₀ ps (wj k)).a := (ha _ (wj_le k.2)).symm
      have h := weight' _ (wj_le k.2)
      rw [Nat.cast_one, Nat.cast_zero, div_one] at h
      rw [hk]; exact h }
  exact pipe_stable_of_certs hL _ C F1 (ν₂ := un / ud) (ν₃ := wn / wd) (fun n => nat n (energy _ _)) (by rw [div_lt_div_iff₀ ud0 wd0]; exact_mod_cast huw) F2 (by positivity) F3 hν

end ShearStability.Cert
