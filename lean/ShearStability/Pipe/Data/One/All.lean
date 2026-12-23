-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.One.M1I0
public import ShearStability.Pipe.Data.One.M1I1
public import ShearStability.Pipe.Data.One.M1I2
public import ShearStability.Pipe.Data.One.M1I3
public import ShearStability.Pipe.Data.One.M1I4
public import ShearStability.Pipe.Data.One.M1I5
public import ShearStability.Pipe.Data.One.M1I6

/-!
# All wavevectors of the family One
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.One

open ShearStability.Tube Row

set_option maxHeartbeats 0 in
theorem large_x : cmpOk 256 16 [256] 8 (2 ^ 21) (cst 9 0) (cst 53248 0) nil tB = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem large_p : cmpOk 256 16 [256] 8 (2 ^ 21) (cst 9 0) (cst 53248 0) nil tB = true := by decide +kernel

theorem large {a : ℝ} {m : ℕ} (h : 10 ≤ a ∨ 11 ≤ m) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) a ((m : ℕ) : ℤ) :=
  large_rf large_x large_p (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by norm_num)

theorem all1 {a : ℝ} (h0 : (5 / 2 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (21 / 8 : ℝ) with h | h
    · exact m1i0_pos (by linarith) h
    rcases le_total a (11 / 4 : ℝ) with h | h
    · exact m1i1_pos (by linarith) h
    rcases le_total a (3 : ℝ) with h | h
    · exact m1i2_pos (by linarith) h
    rcases le_total a (7 / 2 : ℝ) with h | h
    · exact m1i3_pos (by linarith) h
    rcases le_total a (9 / 2 : ℝ) with h | h
    · exact m1i4_pos (by linarith) h
    rcases le_total a (13 / 2 : ℝ) with h | h
    · exact m1i5_pos (by linarith) h
    exact m1i6_pos (by linarith) (by linarith)


end ShearStability.Cert.PipeData.One
