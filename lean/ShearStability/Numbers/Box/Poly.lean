-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.ShiftSum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tools for the data of one box

Polynomials with real coefficients as lists: derivative and integral over `[-1, 1]`. The reduction of all modes to finitely many, by symmetry and by the size of the wave numbers.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert

/-! ## Polynomials -/

/-- The value of the polynomial with the coefficients `L`, low degree first. -/
def pv : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: L, y => c + y * pv L y

/-- The coefficients of the derivative, for a list that starts at the degree `k`. -/
def pdFrom : ℕ → List ℝ → List ℝ
  | _, [] => []
  | k, c :: L => (k * c) :: pdFrom (k + 1) L

/-- The coefficients of the derivative. -/
def pd (L : List ℝ) : List ℝ := pdFrom 1 L.tail

/-- The integral of `y ^ k` times the polynomial over `[-1, 1]`. -/
noncomputable def pint : ℕ → List ℝ → ℝ
  | _, [] => 0
  | k, c :: L => c * ((1 - (-1) ^ (k + 1)) / (k + 1)) + pint (k + 1) L

theorem continuous_pv : ∀ L : List ℝ, Continuous (pv L)
  | [] => continuous_const
  | c :: L => continuous_const.add (continuous_id.mul (continuous_pv L))

theorem hasDerivAt_pow_pv (y : ℝ) : ∀ (k : ℕ) (L : List ℝ), HasDerivAt (fun y => y ^ (k + 1) * pv L y) (y ^ k * pv (pdFrom (k + 1) L) y) y
  | k, [] => by simpa only [pv, pdFrom, mul_zero] using hasDerivAt_const y (0 : ℝ)
  | k, c :: L => by
    have h1 := (hasDerivAt_pow (k + 1) y).mul_const c
    have h2 := (h1.add (hasDerivAt_pow_pv y (k + 1) L)).congr_deriv (g' := y ^ k * pv (pdFrom (k + 1) (c :: L)) y) (by
      simp only [pv, pdFrom, Nat.add_sub_cancel]
      push_cast
      ring)
    have e : (fun y => y ^ (k + 1) * pv (c :: L) y) = (fun y => y ^ (k + 1) * c) + fun y => y ^ (k + 1 + 1) * pv L y := by
      funext y
      simp only [pv, Pi.add_apply]
      ring
    rw [e]
    exact h2

theorem hasDerivAt_pv (L : List ℝ) (y : ℝ) : HasDerivAt (pv L) (pv (pd L) y) y := by
  cases L with
  | nil => exact hasDerivAt_const y (0 : ℝ)
  | cons c L =>
    have h := (hasDerivAt_pow_pv y 0 L).const_add c
    have e : pv (c :: L) = fun y => c + y ^ (0 + 1) * pv L y := by funext y; simp only [pv, zero_add, pow_one]
    rw [e]
    exact h.congr_deriv (by simp only [pd, List.tail, pow_zero, one_mul, zero_add])

/-- The derivative of a function that is a polynomial. -/
theorem hasDerivAt_of_pv {f f' : ℝ → ℝ} (L : List ℝ) (h : ∀ y, f y = pv L y) (h' : ∀ y, f' y = pv (pd L) y) (y : ℝ) : HasDerivAt f (f' y) y := by
  rw [funext h, h' y]
  exact hasDerivAt_pv L y

theorem integral_pow_pv : ∀ (k : ℕ) (L : List ℝ), ∫ y in (-1 : ℝ)..1, y ^ k * pv L y = pint k L
  | k, [] => by simp only [pv, pint, mul_zero, intervalIntegral.integral_zero]
  | k, c :: L => by
    have e : ∀ y : ℝ, y ^ k * pv (c :: L) y = c * y ^ k + y ^ (k + 1) * pv L y := fun y => by simp only [pv]; ring
    have h1 : Continuous fun y : ℝ => c * y ^ k := by fun_prop
    have h2 : Continuous fun y : ℝ => y ^ (k + 1) * pv L y := (continuous_id.pow _).mul (continuous_pv L)
    simp only [e]
    rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _), integral_pow_pv (k + 1) L, intervalIntegral.integral_const_mul, integral_pow, one_pow,
      pint]

/-- The integral of a function that is a polynomial. -/
theorem integral_of_pv {f : ℝ → ℝ} (L : List ℝ) (h : ∀ y, f y = pv L y) : ∫ y in (-1 : ℝ)..1, f y = pint 0 L := by
  rw [← integral_pow_pv 0 L]
  exact intervalIntegral.integral_congr fun y _ => by simp only [h, pow_zero, one_mul]

/-! ## All modes from finitely many -/

/-- By symmetry the modes with nonnegative wave numbers are enough, and large wave numbers need no certificate. -/
theorem single_of_finite {ν r a₀ β M : ℝ} {W s : ℝ → ℝ} (hν : 0 ≤ ν) (hs : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ s y) (hM : ∀ y ∈ Icc (-1 : ℝ) 1, |W y| / 2 + r + s y ≤ M)
    (Q : ℕ → ℕ → Prop) (h : ∀ j l : ℕ, Q j l → ν * ((a₀ * j) ^ 2 + (β * l) ^ 2) < M → ∀ u v o, IsMode (a₀ * j) (β * l) u v o →
      0 ≤ ∫ y in (-1 : ℝ)..1, dens ν r W s (a₀ * j) (β * l) u v o y)
    (n : ℤ × ℤ) (hn : Q n.1.natAbs n.2.natAbs) (u v o : ℝ → ℂ) (hX : IsMode (a₀ * n.1) (β * n.2) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens ν r W s (a₀ * n.1) (β * n.2) u v o y := by
  obtain ⟨j, l⟩ := n
  change Q j.natAbs l.natAbs at hn
  change IsMode (a₀ * j) (β * l) u v o at hX
  change 0 ≤ ∫ y in (-1 : ℝ)..1, dens ν r W s (a₀ * j) (β * l) u v o y
  rcases le_or_gt M (ν * ((a₀ * j) ^ 2 + (β * l) ^ 2)) with hlarge | hsmall
  · exact intervalIntegral.integral_nonneg (by norm_num) fun y hy => dens_nonneg_of_large hν (hs y hy) ((hM y hy).trans hlarge) u v o
  have hj : (j : ℝ) = j.natAbs ∨ (j : ℝ) = -(j.natAbs : ℝ) := by
    rcases Int.natAbs_eq j with e | e
    · exact Or.inl ((congrArg (fun x : ℤ => (x : ℝ)) e).trans (Int.cast_natCast _))
    · exact Or.inr ((congrArg (fun x : ℤ => (x : ℝ)) e).trans ((Int.cast_neg _).trans (congrArg Neg.neg (Int.cast_natCast _))))
  have hl : (l : ℝ) = l.natAbs ∨ (l : ℝ) = -(l.natAbs : ℝ) := by
    rcases Int.natAbs_eq l with e | e
    · exact Or.inl ((congrArg (fun x : ℤ => (x : ℝ)) e).trans (Int.cast_natCast _))
    · exact Or.inr ((congrArg (fun x : ℤ => (x : ℝ)) e).trans ((Int.cast_neg _).trans (congrArg Neg.neg (Int.cast_natCast _))))
  have key := h j.natAbs l.natAbs hn (lt_of_eq_of_lt (by rcases hj with e | e <;> rcases hl with e' | e' <;> rw [e, e'] <;> ring) hsmall)
  -- first the sign of `b`
  have step : ∀ u v o, IsMode (a₀ * j.natAbs) (β * l) u v o → 0 ≤ ∫ y in (-1 : ℝ)..1, dens ν r W s (a₀ * j.natAbs) (β * l) u v o y := by
    intro u v o hY
    rcases hl with e | e
    · rw [e] at hY ⊢
      exact key u v o hY
    · rw [e, mul_neg] at hY ⊢
      have h1 := hY.mirror
      rw [neg_neg] at h1
      have h2 := key _ _ _ h1
      refine h2.trans (le_of_eq (intervalIntegral.integral_congr fun y _ => ?_))
      have h3 := dens_mirror ν r W s (a₀ * j.natAbs) (-(β * l.natAbs)) u v o y
      rw [neg_neg] at h3
      exact h3
  rcases hj with e | e
  · rw [e] at hX ⊢
    exact step u v o hX
  · rw [e, mul_neg] at hX ⊢
    have h1 := hX.conj
    rw [neg_neg] at h1
    have h2 := step _ _ _ h1
    refine h2.trans (le_of_eq (intervalIntegral.integral_congr fun y _ => ?_))
    have h3 := dens_conj hX ν r W s y
    rw [neg_neg] at h3
    exact h3

end ShearStability.Cert
