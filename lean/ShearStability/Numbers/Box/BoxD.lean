-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Conclude
public import ShearStability.Numbers.Box.BoxD.Single1
public import ShearStability.Numbers.Box.BoxD.Single2
public import ShearStability.Numbers.Box.BoxD.Single3
public import ShearStability.Numbers.Box.BoxD.Single4
public import ShearStability.Numbers.Box.BoxD.Single5
public import ShearStability.Numbers.Box.BoxD.Single6
public import ShearStability.Numbers.Box.BoxD.Single7
public import ShearStability.Numbers.Box.BoxD.Triple
public import ShearStability.Numbers.Box.BoxD.ZeroRe
public import ShearStability.Numbers.Box.BoxD.ZeroIm

/-!
# Plane Couette flow with the periods 4 π and 1.2 π is globally stable for R ≤ 21.5
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval ContDiff

namespace ShearStability.Cert.BoxD

theorem shear_le : ∀ y ∈ Icc (-1 : ℝ) 1, 1 - h₁ y ≤ 283 / 250 := by
  intro y hy
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - y ^ 2 := ⟨_, rfl⟩
  have h0 : 0 ≤ s := by rw [hs]; nlinarith [hy.1, hy.2]
  have h1 : 0 ≤ 147 / 500 * ((y ^ 2) ^ 0 * s ^ 5) + 513 / 1000 * ((y ^ 2) ^ 1 * s ^ 4) + 101 / 500 * ((y ^ 2) ^ 2 * s ^ 3) + 41 / 1000 * ((y ^ 2) ^ 3 * s ^ 2) + 29 / 500 * ((y ^ 2) ^ 4 * s ^ 1) := by positivity
  rw [hs] at h1
  simp only [h₁]
  linarith

theorem neg_shear_le : ∀ y ∈ Icc (-1 : ℝ) 1, -(1 - h₁ y) ≤ 283 / 250 := by
  intro y hy
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - y ^ 2 := ⟨_, rfl⟩
  have h0 : 0 ≤ s := by rw [hs]; nlinarith [hy.1, hy.2]
  have h1 : 0 ≤ 197 / 100 * ((y ^ 2) ^ 0 * s ^ 3) + 6867 / 1000 * ((y ^ 2) ^ 1 * s ^ 2) + 3367 / 500 * ((y ^ 2) ^ 2 * s ^ 1) + 283 / 125 * ((y ^ 2) ^ 3 * s ^ 0) := by positivity
  rw [hs] at h1
  simp only [h₁]
  linarith

theorem abs_shear_le : ∀ y ∈ Icc (-1 : ℝ) 1, |1 - h₁ y| ≤ 283 / 250 := fun y hy => abs_le'.2 ⟨shear_le y hy, neg_shear_le y hy⟩

theorem finiteA : ∀ j l : ℕ, ¬ (j = 0 ∧ l = 0) → 100 / 2151 * ((1 / 2 * (j : ℝ)) ^ 2 + (5 / 3 * (l : ℝ)) ^ 2) < 57961 / 100000 → ∀ u v o, IsMode (1 / 2 * (j : ℝ)) (5 / 3 * (l : ℝ)) u v o →
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * (j : ℝ)) (5 / 3 * (l : ℝ)) u v o y := by
  intro j l hQ hlt u v o hX
  have hj : j < 8 := by
    by_contra hc
    have h1 : (8 : ℝ) ≤ j := by exact_mod_cast not_lt.1 hc
    nlinarith [sq_nonneg (l : ℝ)]
  have hl : l < 3 := by
    by_contra hc
    have h1 : (3 : ℝ) ≤ l := by exact_mod_cast not_lt.1 hc
    nlinarith [sq_nonneg (j : ℝ)]
  interval_cases j <;> interval_cases l
  · exact absurd ⟨rfl, rfl⟩ hQ
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA01 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA02 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA10 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA11 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA12 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA20 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA21 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA22 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA30 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA31 hX
  · exact absurd hlt (by norm_num)
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA40 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA41 hX
  · exact absurd hlt (by norm_num)
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA50 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA51 hX
  · exact absurd hlt (by norm_num)
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA60 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA61 hX
  · exact absurd hlt (by norm_num)
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeA70 hX
  · exact absurd hlt (by norm_num)
  · exact absurd hlt (by norm_num)

theorem finiteD : ∀ j l : ℕ, (2 ≤ j ∨ 3 ≤ l) → 100 / 2151 * ((1 / 2 * (j : ℝ)) ^ 2 + (5 / 3 * (l : ℝ)) ^ 2) < 532043 / 1000000 → ∀ u v o, IsMode (1 / 2 * (j : ℝ)) (5 / 3 * (l : ℝ)) u v o →
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1 / 20000) (fun _ => 1) (fun y => 2 * (1391 / 100000) * Roll.σ y) (1 / 2 * (j : ℝ)) (5 / 3 * (l : ℝ)) u v o y := by
  intro j l hQ hlt u v o hX
  have hj : j < 7 := by
    by_contra hc
    have h1 : (7 : ℝ) ≤ j := by exact_mod_cast not_lt.1 hc
    nlinarith [sq_nonneg (l : ℝ)]
  have hl : l < 3 := by
    by_contra hc
    have h1 : (3 : ℝ) ≤ l := by exact_mod_cast not_lt.1 hc
    nlinarith [sq_nonneg (j : ℝ)]
  interval_cases j <;> interval_cases l
  · exact absurd hQ (by norm_num)
  · exact absurd hQ (by norm_num)
  · exact absurd hQ (by norm_num)
  · exact absurd hQ (by norm_num)
  · exact absurd hQ (by norm_num)
  · exact absurd hQ (by norm_num)
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeD20 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeD21 hX
  · exact absurd hlt (by norm_num)
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeD30 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeD31 hX
  · exact absurd hlt (by norm_num)
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeD40 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeD41 hX
  · exact absurd hlt (by norm_num)
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeD50 hX
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeD51 hX
  · exact absurd hlt (by norm_num)
  · simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hX ⊢; exact modeD60 hX
  · exact absurd hlt (by norm_num)
  · exact absurd hlt (by norm_num)

theorem shift : ShiftCert (1 / 2) (5 / 3) (100 / 2151) (1361 / 50000) (10643 / 40000000) h h₁ where
  nonneg_ν := by norm_num
  rate := by norm_num
  der := hasDerivAt_h
  cont := continuous_h₁
  single n hn u v o hX := single_of_finite (by norm_num) (fun _ _ => le_rfl) (fun y hy => by have := abs_shear_le y hy; linarith) (fun j l => ¬ (j = 0 ∧ l = 0)) finiteA n
    (fun ⟨e1, e2⟩ => hn (Prod.ext (Int.natAbs_eq_zero.1 e1) (Int.natAbs_eq_zero.1 e2))) u v o hX
  mean := mean

theorem roll : RollCert (1 / 2) (5 / 3) (100 / 2151) (1 / 20000) (1391 / 100000) (1041931 / 47800000) (1 / 5) (1 / 114720) Roll.R (fun y => Roll.R₁ y / (5 / 3)) Roll.R₁ Roll.B Roll.σ where
  nonneg_ν := by norm_num
  rate := by norm_num
  pos_A := by norm_num
  cont_P := Roll.continuous_R
  cont_Z := Roll.continuous_R₁.div_const _
  cont_T := Roll.continuous_R₁
  cont_B := Roll.continuous_B
  cont_σ := Roll.continuous_σ
  bound := Roll.bound
  single n hn u v o hX := single_of_finite (by norm_num) (fun y hy => mul_nonneg (by norm_num) (Roll.σ_nonneg y hy)) (fun y hy => by have := Roll.σ_le y hy; rw [abs_one]; linarith)
    (fun j l => 2 ≤ j ∨ 3 ≤ l) finiteD n (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hn; omega) u v o hX
  triple := triple
  zeroRe := zeroRe
  zeroIm := zeroIm

/-- **Global stability in this box.** -/
theorem stable {ν : ℝ} (h₁' : 2 / 43 ≤ ν) (h₂' : ν < 257 / 5000) : (couette (4 * Real.pi) (6 / 5 * Real.pi) 0).GloballyStable ν := by
  have hπ := Real.pi_pos
  have e1 : 2 * Real.pi / (4 * Real.pi) = 1 / 2 := by rw [div_eq_iff (by positivity)]; ring
  have e2 : 2 * Real.pi / (6 / 5 * Real.pi) = 5 / 3 := by rw [div_eq_iff (by positivity)]; ring
  have hE := (Couette.criticalViscosity_couette_lt (Lx := 4 * Real.pi) (Lz := 6 / 5 * Real.pi) (by positivity) (by positivity)).le
  refine couette_stable_of_certs (ν₀ := 100 / 2151) (ν₁ := 2 / 43) (ν₂ := 257 / 5000) (ℓ := 1361 / 50000) (C₁ := 10643 / 40000000) (C₂ := 1331909 / 5000000000) (r := 1 / 20000) (A := 1391 / 100000) (K := 1041931 / 47800000) (κ := 1 / 5) (q := 1 / 114720)
    (κ₁ := 109 / 1000) (Λ := 9559 / 1000) (η := 1 / 10) (n := 165921 / 200000) (h := h) (hd := h₁) (Qh := fun y => 81 / 500 * y - 157 / 1000 * y ^ 3 + 61 / 1000 * y ^ 5) (R := Roll.R) (R₁ := Roll.R₁) (R₂ := Roll.R₂) (R₃ := Roll.R₃) (R₄ := Roll.R₄)
    (Qr := fun y => 1 - 247 / 1000 * y ^ 2 + 29 / 1000 * y ^ 4) (B := Roll.B) (σ := Roll.σ) (by positivity) (by positivity) (by rw [e2]; norm_num) (by rw [e1, e2]; exact shift) (by fun_prop)
    (fun y => by simp only [h]; ring) Roll.profile (by fun_prop) (fun y => by simp only [Roll.R]; ring) (by rw [e1, e2]; exact roll) (fun y => by rw [e2]; exact Roll.B_eq y) (by norm_num) h₁' h₂' (by norm_num at hE ⊢; exact hE)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ (by norm_num)
  · rw [e2, Roll.integral_rest]; norm_num
  · rw [e2, Roll.integral_rest]; norm_num
  · rw [e2, Roll.integral_norm]; norm_num
  · rw [integral_h₁_sq]; norm_num
  · rw [integral_h₁_sq]; norm_num

end ShearStability.Cert.BoxD
