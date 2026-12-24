-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# From a loss in one unit of time to exponential decay
-/

@[expose] public section

namespace ShearStability.Periods

open Set

private lemma exists_good_sequence
    (good : ℝ → Prop) (hgood0 : good 0)
    (hdense :
      ∀ a b : ℝ, 0 ≤ a → a < b → ∃ u ∈ Ioo a b, good u) :
    ∃ s : ℕ → ℝ, s 0 = 0 ∧
      (∀ n, 0 ≤ s n) ∧
      (∀ n, good (s n)) ∧
      (∀ n, s n + 1 < s (n + 1) ∧
        s (n + 1) < s n + 3 / 2) := by
  classical
  have hchoice :
      ∀ x : ℝ, ∃ y : ℝ,
        y ∈ Ioo (max x 0 + 1) (max x 0 + 3 / 2) ∧ good y := by
    intro x
    apply hdense
    · have hmax : 0 ≤ max x 0 := le_max_right x 0
      linarith
    · linarith
  choose f hf using hchoice
  let s : ℕ → ℝ := fun n => Nat.rec 0 (fun _ x => f x) n
  have hs0 : s 0 = 0 := rfl
  have hsucc (n : ℕ) : s (n + 1) = f (s n) := rfl
  have hsnonneg : ∀ n, 0 ≤ s n := by
    intro n
    cases n with
    | zero =>
        simp [hs0]
    | succ n =>
        rw [hsucc]
        have hlt : max (s n) 0 + 1 < f (s n) := (hf (s n)).1.1
        have hmax : 0 ≤ max (s n) 0 := le_max_right (s n) 0
        linarith
  have hsgood : ∀ n, good (s n) := by
    intro n
    cases n with
    | zero =>
        simpa only [hs0] using hgood0
    | succ n =>
        rw [hsucc]
        exact (hf (s n)).2
  refine ⟨s, hs0, hsnonneg, hsgood, ?_⟩
  intro n
  have hmax : max (s n) 0 = s n := max_eq_left (hsnonneg n)
  simpa only [Set.mem_Ioo, hmax, hsucc] using (hf (s n)).1

private lemma good_sequence_bounds
    (s : ℕ → ℝ) (hs0 : s 0 = 0)
    (hstep :
      ∀ n, s n + 1 < s (n + 1) ∧
        s (n + 1) < s n + 3 / 2) :
    (∀ n : ℕ, (n : ℝ) ≤ s n) ∧
      (∀ n : ℕ, s n ≤ 3 * (n : ℝ) / 2) := by
  constructor
  · intro n
    induction n with
    | zero =>
        simp [hs0]
    | succ n ih =>
        have h := (hstep n).1
        rw [Nat.cast_succ]
        linarith
  · intro n
    induction n with
    | zero =>
        simp [hs0]
    | succ n ih =>
        have h := (hstep n).2
        rw [Nat.cast_succ]
        linarith

private lemma good_sequence_bracket
    (s : ℕ → ℝ) (hs0 : s 0 = 0)
    (hslower : ∀ n : ℕ, (n : ℝ) ≤ s n)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, s n ≤ t ∧ t < s (n + 1) := by
  classical
  have hex : ∃ m : ℕ, t < s m := by
    obtain ⟨m, hm⟩ := exists_nat_gt t
    exact ⟨m, lt_of_lt_of_le hm (hslower m)⟩
  have hminimal :
      ∃ m : ℕ, t < s m ∧
        ∀ k : ℕ, k < m → s k ≤ t := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    intro k hk
    exact le_of_not_gt (Nat.find_min hex hk)
  obtain ⟨m, hm, hmin⟩ := hminimal
  cases m with
  | zero =>
      rw [hs0] at hm
      exact (not_lt_of_ge ht hm).elim
  | succ n =>
      exact ⟨n, hmin n (Nat.lt_succ_self n), hm⟩

private lemma natural_power_as_exp
    {q : ℝ} (hq : 0 < q) (n : ℕ) :
    q ^ n = Real.exp ((n : ℝ) * Real.log q) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul,
        Real.exp_add, Real.exp_log hq]

private lemma power_decay_bound
    {q : ℝ} (hqhalf : (1 / 2 : ℝ) ≤ q) (hqlt : q < 1)
    {n : ℕ} {t : ℝ}
    (ht : (2 / 3 : ℝ) * t ≤ (n : ℝ) + 1) :
    q ^ n ≤ 2 * Real.exp ((2 / 3 : ℝ) * t * Real.log q) := by
  have hqpos : 0 < q := by linarith
  have hlogneg : Real.log q < 0 := Real.log_neg hqpos hqlt
  have hnnonneg : 0 ≤ q ^ n := pow_nonneg (le_of_lt hqpos) n
  have htwo : (1 : ℝ) ≤ 2 * q := by linarith
  have hpower : q ^ n ≤ 2 * q ^ (n + 1) := by
    calc
      q ^ n = q ^ n * 1 := by ring
      _ ≤ q ^ n * (2 * q) :=
        mul_le_mul_of_nonneg_left htwo hnnonneg
      _ = 2 * q ^ (n + 1) := by
        rw [pow_succ]
        ring
  have hlog :
      ((n : ℝ) + 1) * Real.log q ≤
        (2 / 3 : ℝ) * t * Real.log q :=
    mul_le_mul_of_nonpos_right ht (le_of_lt hlogneg)
  have hnext :
      q ^ (n + 1) ≤ Real.exp ((2 / 3 : ℝ) * t * Real.log q) := by
    rw [natural_power_as_exp hqpos (n + 1), Nat.cast_add, Nat.cast_one]
    exact Real.exp_le_exp.mpr hlog
  exact hpower.trans
    (mul_le_mul_of_nonneg_left hnext (by norm_num))

/-- If from every good time on the energy at most doubles within two units of time and is reduced by the factor `θ < 1` after one unit, it decays
exponentially, with a rate that depends on `θ` only. -/
theorem exists_rate {θ : ℝ} (hθ : θ < 1) :
    ∃ rate > 0, ∀ (E : ℝ → ℝ) (good : ℝ → Prop), (∀ t, 0 ≤ E t) → good 0 → (∀ a b, 0 ≤ a → a < b → ∃ s ∈ Ioo a b, good s) →
      (∀ s, 0 ≤ s → good s → ∀ t ∈ Icc s (s + 2), E t ≤ 2 * E s) →
      (∀ s, 0 ≤ s → good s → ∀ t ∈ Icc (s + 1) (s + 2), E t ≤ θ * E s) →
      ∀ t, 0 ≤ t → E t ≤ 4 * Real.exp (-2 * rate * t) * E 0 := by
  let q : ℝ := max θ (1 / 2)
  have hqhalf : (1 / 2 : ℝ) ≤ q := le_max_right _ _
  have hθq : θ ≤ q := le_max_left _ _
  have hqpos : 0 < q := by linarith
  have hqlt : q < 1 := by
    change max θ (1 / 2 : ℝ) < 1
    exact max_lt_iff.mpr ⟨hθ, by norm_num⟩
  have hlogneg : Real.log q < 0 := Real.log_neg hqpos hqlt
  refine ⟨-(Real.log q) / 3, by linarith, ?_⟩
  intro E good hE hgood0 hdense hdouble hdecay t ht
  obtain ⟨s, hs0, hsnonneg, hsgood, hstep⟩ :=
    exists_good_sequence good hgood0 hdense
  obtain ⟨hslower, hsupper⟩ := good_sequence_bounds s hs0 hstep
  have hsenergy : ∀ n : ℕ, E (s n) ≤ q ^ n * E 0 := by
    intro n
    induction n with
    | zero =>
        simpa only [hs0, pow_zero, one_mul] using (le_refl (E 0))
    | succ n ih =>
        have hinc := hstep n
        calc
          E (s (n + 1)) ≤ θ * E (s n) := by
            apply hdecay (s n) (hsnonneg n) (hsgood n) (s (n + 1))
            exact ⟨le_of_lt hinc.1, by linarith [hinc.2]⟩
          _ ≤ q * E (s n) :=
            mul_le_mul_of_nonneg_right hθq (hE (s n))
          _ ≤ q * (q ^ n * E 0) :=
            mul_le_mul_of_nonneg_left ih (le_of_lt hqpos)
          _ = q ^ (n + 1) * E 0 := by
            rw [pow_succ]
            ring
  obtain ⟨n, hnt, htnext⟩ :=
    good_sequence_bracket s hs0 hslower ht
  have htwindow : t ∈ Icc (s n) (s n + 2) := by
    refine ⟨hnt, ?_⟩
    have h := (hstep n).2
    linarith
  have htindex : (2 / 3 : ℝ) * t ≤ (n : ℝ) + 1 := by
    have hupper := hsupper (n + 1)
    rw [Nat.cast_add, Nat.cast_one] at hupper
    linarith
  have hqexp :
      q ^ n ≤ 2 * Real.exp ((2 / 3 : ℝ) * t * Real.log q) :=
    power_decay_bound hqhalf hqlt htindex
  calc
    E t ≤ 2 * E (s n) :=
      hdouble (s n) (hsnonneg n) (hsgood n) t htwindow
    _ ≤ 2 * (q ^ n * E 0) :=
      mul_le_mul_of_nonneg_left (hsenergy n) (by norm_num)
    _ = (2 * q ^ n) * E 0 := by ring
    _ ≤ (2 * (2 * Real.exp ((2 / 3 : ℝ) * t * Real.log q))) * E 0 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hqexp (by norm_num)) (hE 0)
    _ = 4 * Real.exp (-2 * (-(Real.log q) / 3) * t) * E 0 := by
      have hexp :
          (2 / 3 : ℝ) * t * Real.log q =
            -2 * (-(Real.log q) / 3) * t := by
        ring
      rw [hexp]
      ring

end ShearStability.Periods
