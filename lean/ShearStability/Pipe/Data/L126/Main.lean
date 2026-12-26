-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.ShortA.All
public import ShearStability.Pipe.Data.ShortB.All
public import ShearStability.Pipe.Data.L126.B0
public import ShearStability.Pipe.Data.L126.A0
public import ShearStability.Pipe.Data.L126.C0
public import ShearStability.Pipe.Data.L126.E0

/-!
# Global stability of the pipe with the length `2 π / (5/2)`
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L126

open ShearStability.Tube Row

set_option maxHeartbeats 0 in
theorem monoE_x : cmpOk 256 16 [64, 64, 32, 32, 32, 32] (2 ^ 21) (2 ^ 21) (Row.sq (rowX b₀ b₁ b₂)) nil tB tB = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem monoE_p : cmpOk 256 16 [32, 32, 64, 64, 32, 32] (2 ^ 21) (2 ^ 21) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) nil tB tB = true := by decide +kernel

theorem monoE {a : ℝ} {m : ℕ} (h : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) a ((m : ℕ) : ℤ)) :
    ModePos ((2 : ℕ) / (165 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((m : ℕ) : ℤ) :=
  mono_rf h monoE_x monoE_p (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rest (j m : ℕ) (h : m = 1 → ps.length < j) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) ((((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * (j : ℝ)) ((m : ℕ) : ℤ) := ShortB.all fun e => lt_of_le_of_lt (Nat.zero_le _) (h e)

theorem single (j m : ℕ) (_ : ¬(j = 0 ∧ m = 0)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) ((((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * (j : ℝ)) ((m : ℕ) : ℤ) := by
  by_cases h : m = 1 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h; exact A0_pos (by norm_num)
  · exact ShortA.all fun e => Nat.pos_of_ne_zero fun h0 => h ⟨e, h0⟩

theorem energy (j m : ℕ) : ModePos ((2 : ℕ) / (165 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) ((((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * (j : ℝ)) ((m : ℕ) : ℤ) := by
  by_cases h : m = 1 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h; exact E0_pos (by norm_num)
  · exact monoE (ShortB.all fun e => Nat.pos_of_ne_zero fun h0 => h ⟨e, h0⟩)

/-- **Global stability of the pipe with the length `2 π / (5/2)`.** -/
theorem stable {ν : ℝ} (hν : ((10 : ℕ) / (873 : ℕ) : ℝ) ≤ ν) : (pipeFlow (2 * Real.pi / (((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)))).GloballyStable ν := by
  refine stable_of_data (α := 5) (β := 2) (ρn := 81319) (vn := 10) (vd := 873) (wn := 1) (wd := 80) (un := 2) (ud := 165) (p₀ := P0) (ps := ps) (b₀ := b₀) (b₁ := b₁) (b₂ := b₂) (b₃ := b₃) (b₄ := b₄) (F := F)
    (G := ![1, 256, 256, 256, 256]) (e := ![0, 4, 7, 7, 7]) (hs := ![[1], [13, 26, 52, 104, 61], [33, 36, 40, 45, 50, 52], [4, 8, 16, 32, 64, 128, 4], [18, 27, 40, 45, 37, 41, 48]]) (G' := ![1, 256, 256, 1024, 256]) (e' := ![0, 16, 16, 16, 16]) (hs' := ![[1], [6, 12, 24, 48, 96, 70], [4, 3, 3, 4, 8, 12, 13, 10, 8, 6, 9, 13, 19, 21, 12, 9, 6, 9, 13, 19, 15, 12, 13, 11, 4], [2, 4, 8, 16, 32, 36, 40, 60, 67, 100, 84, 94, 141, 118, 93, 96, 33], [4, 2, 1, 1, 2, 4, 8, 12, 9, 6, 6, 6, 12, 18, 11, 9, 6, 4, 8, 12, 18, 20, 6, 4, 4, 4, 8, 12, 18, 8, 3, 3, 3, 4]])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) listOk_ps ?_ flowOk rest ?_ ?_ single energy hν
  · intro i
    match i with
    | 0 => exact bound0
    | 1 => exact bound1
    | 2 => exact bound2
    | 3 => exact bound3
    | 4 => exact bound4
  · exact fun j hj => by
      have hj : j ≤ 0 := hj
      interval_cases j
      · exact B0_pos
  · exact fun j hj => by
      have hj : j ≤ 0 := hj
      interval_cases j
      · exact C0_pos

end ShearStability.Cert.PipeData.L126
