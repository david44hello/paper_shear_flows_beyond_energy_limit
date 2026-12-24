-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.Long.All
public import ShearStability.Pipe.Data.One.All
public import ShearStability.Pipe.Data.L314.B0
public import ShearStability.Pipe.Data.L314.A0
public import ShearStability.Pipe.Data.L314.C0
public import ShearStability.Pipe.Data.L314.E0
public import ShearStability.Pipe.Data.L314.B1
public import ShearStability.Pipe.Data.L314.A1
public import ShearStability.Pipe.Data.L314.C1
public import ShearStability.Pipe.Data.L314.E1
public import ShearStability.Pipe.Data.L314.B2
public import ShearStability.Pipe.Data.L314.A2
public import ShearStability.Pipe.Data.L314.C2
public import ShearStability.Pipe.Data.L314.E2

/-!
# Global stability of the pipe with the length `2 π / (1)`
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L314

open ShearStability.Tube Row

set_option maxHeartbeats 0 in
theorem monoLB_x : cmpOk 256 16 [64, 64, 64, 64] (2 ^ 21) (2 ^ 21) (cst 65536 0) (Row.sq (rowX b₀ b₁ b₂)) tB tB = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem monoLB_p : cmpOk 256 16 [64, 64, 32, 32, 32, 16, 16] (2 ^ 21) (2 ^ 21) (cst 65536 0) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) tB tB = true := by decide +kernel

theorem monoLB {a : ℝ} {m : ℕ} (h : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((m : ℕ) : ℤ)) :
    ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) a ((m : ℕ) : ℤ) :=
  mono_rf h monoLB_x monoLB_p (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 0 in
theorem monoLA_x : cmpOk 256 16 [64, 64, 64, 64] (2 ^ 21) (2 ^ 24) (cst 65536 0) F.xA tB F.tA = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem monoLA_p : cmpOk 256 16 [64, 64, 64, 64] (2 ^ 21) (2 ^ 24) (cst 65536 0) F.xA tB F.tA = true := by decide +kernel

theorem monoLA {a : ℝ} {m : ℕ} (h : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((m : ℕ) : ℤ)) :
    ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((m : ℕ) : ℤ) :=
  mono_rf h monoLA_x monoLA_p (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 0 in
theorem monoLE_x : cmpOk 256 16 [256] (2 ^ 21) (2 ^ 21) (cst 65536 0) nil tB tB = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem monoLE_p : cmpOk 256 16 [256] (2 ^ 21) (2 ^ 21) (cst 65536 0) nil tB tB = true := by decide +kernel

theorem monoLE {a : ℝ} {m : ℕ} (h : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((m : ℕ) : ℤ)) :
    ModePos ((5 : ℕ) / (407 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((m : ℕ) : ℤ) :=
  mono_rf h monoLE_x monoLE_p (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 0 in
theorem monoOB_x : cmpOk 256 16 [64, 64, 64, 64] (2 ^ 21) (2 ^ 21) (cst 53248 0) (Row.sq (rowX b₀ b₁ b₂)) tB tB = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem monoOB_p : cmpOk 256 16 [64, 64, 32, 32, 32, 16, 16] (2 ^ 21) (2 ^ 21) (cst 53248 0) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) tB tB = true := by decide +kernel

theorem monoOB {a : ℝ} {m : ℕ} (h : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) a ((m : ℕ) : ℤ)) :
    ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) a ((m : ℕ) : ℤ) :=
  mono_rf h monoOB_x monoOB_p (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 0 in
theorem monoOA_x : cmpOk 256 16 [64, 64, 64, 64] (2 ^ 21) (2 ^ 24) (cst 53248 0) F.xA tB F.tA = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem monoOA_p : cmpOk 256 16 [64, 64, 64, 64] (2 ^ 21) (2 ^ 24) (cst 53248 0) F.xA tB F.tA = true := by decide +kernel

theorem monoOA {a : ℝ} {m : ℕ} (h : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) a ((m : ℕ) : ℤ)) :
    ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((m : ℕ) : ℤ) :=
  mono_rf h monoOA_x monoOA_p (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 0 in
theorem monoOE_x : cmpOk 256 16 [256] (2 ^ 21) (2 ^ 21) (cst 53248 0) nil tB tB = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem monoOE_p : cmpOk 256 16 [256] (2 ^ 21) (2 ^ 21) (cst 53248 0) nil tB tB = true := by decide +kernel

theorem monoOE {a : ℝ} {m : ℕ} (h : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) a ((m : ℕ) : ℤ)) :
    ModePos ((5 : ℕ) / (407 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((m : ℕ) : ℤ) :=
  mono_rf h monoOE_x monoOE_p (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rest (j m : ℕ) (h : m = 1 → ps.length < j) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) ((((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * (j : ℝ)) ((m : ℕ) : ℤ) := by
  have h0 : (0 : ℝ) ≤ ((((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * (j : ℝ)) := by positivity
  by_cases h1 : m = 1
  · subst h1
    have h2 : 2 < j := h rfl
    have h5 : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
    exact monoOB (One.all1 (by push_cast; linarith))
  · exact monoLB (Long.all h0 h1)

theorem single (j m : ℕ) (_ : ¬(j = 0 ∧ m = 0)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) ((((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * (j : ℝ)) ((m : ℕ) : ℤ) := by
  have h0 : (0 : ℝ) ≤ ((((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * (j : ℝ)) := by positivity
  by_cases h1 : m = 1
  · subst h1
    rcases Nat.lt_or_ge 2 j with h2 | h2
    · skip
      have h5 : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
      exact monoOA (One.all1 (by push_cast; linarith))
    · interval_cases j
      · exact A0_pos (by norm_num)
      · exact A1_pos (by norm_num)
      · exact A2_pos (by norm_num)
  · exact monoLA (Long.all h0 h1)

theorem energy (j m : ℕ) : ModePos ((5 : ℕ) / (407 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) ((((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * (j : ℝ)) ((m : ℕ) : ℤ) := by
  have h0 : (0 : ℝ) ≤ ((((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * (j : ℝ)) := by positivity
  by_cases h1 : m = 1
  · subst h1
    rcases Nat.lt_or_ge 2 j with h2 | h2
    · skip
      have h5 : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
      exact monoOE (One.all1 (by push_cast; linarith))
    · interval_cases j
      · exact E0_pos (by norm_num)
      · exact E1_pos (by norm_num)
      · exact E2_pos (by norm_num)
  · exact monoLE (Long.all h0 h1)

/-- **Global stability of the pipe with the length `2 π / (1)`.** -/
theorem stable {ν : ℝ} (hν : ((10 : ℕ) / (827 : ℕ) : ℝ) ≤ ν) : (pipeFlow (2 * Real.pi / (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)))).GloballyStable ν := by
  refine stable_of_data (α := 1) (β := 1) (ρn := 20459) (vn := 10) (vd := 827) (wn := 1) (wd := 80) (un := 5) (ud := 407) (p₀ := P0) (ps := ps) (b₀ := b₀) (b₁ := b₁) (b₂ := b₂) (b₃ := b₃) (b₄ := b₄) (F := F)
    (G := ![256, 256, 256, 256, 256]) (e := ![7, 7, 7, 7, 7]) (hs := ![[18, 20, 30, 45, 67, 57, 14, 5], [9, 18, 36, 54, 60, 79], [33, 27, 40, 45, 37, 41, 33], [4, 8, 16, 32, 64, 96, 36], [18, 27, 40, 45, 37, 41, 48]]) (G' := ![256, 256, 256, 1024, 1024]) (e' := ![16, 16, 16, 16, 16]) (hs' := ![[4, 3, 2, 1, 2, 4, 6, 9, 13, 14, 11, 6, 6, 12, 18, 27, 16, 13, 10, 11, 16, 18, 13, 6, 6, 4, 5], [1, 2, 2, 3, 4, 8, 12, 13, 7, 7, 10, 15, 22, 18, 11, 9, 13, 19, 21, 12, 9, 9, 13, 12, 4], [6, 3, 3, 6, 12, 18, 11, 6, 6, 4, 8, 16, 24, 15, 9, 6, 4, 6, 9, 13, 10, 8, 6, 9, 9, 13, 6, 5, 5], [1, 2, 4, 8, 16, 32, 36, 30, 33, 49, 73, 109, 68, 57, 63, 94, 105, 65, 72, 80, 27], [12, 9, 4, 3, 6, 12, 24, 48, 40, 33, 27, 16, 32, 48, 72, 81, 37, 30, 18, 27, 40, 80, 67, 42, 26, 21, 31, 34, 51, 21, 13, 14, 5]])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) listOk_ps ?_ flowOk rest ?_ ?_ single energy hν
  · intro i
    match i with
    | 0 => exact bound0
    | 1 => exact bound1
    | 2 => exact bound2
    | 3 => exact bound3
    | 4 => exact bound4
  · exact fun j hj => by
      have hj : j ≤ 2 := hj
      interval_cases j
      · exact B0_pos
      · exact B1_pos
      · exact B2_pos
  · exact fun j hj => by
      have hj : j ≤ 2 := hj
      interval_cases j
      · exact C0_pos
      · exact C1_pos
      · exact C2_pos

end ShearStability.Cert.PipeData.L314
