-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.Long.M0I0
public import ShearStability.Pipe.Data.Long.M0I1
public import ShearStability.Pipe.Data.Long.M0I2
public import ShearStability.Pipe.Data.Long.M2I0
public import ShearStability.Pipe.Data.Long.M2I1
public import ShearStability.Pipe.Data.Long.M2I2
public import ShearStability.Pipe.Data.Long.M2I3
public import ShearStability.Pipe.Data.Long.M2I4
public import ShearStability.Pipe.Data.Long.M2I5
public import ShearStability.Pipe.Data.Long.M2I6
public import ShearStability.Pipe.Data.Long.M3I0
public import ShearStability.Pipe.Data.Long.M3I1
public import ShearStability.Pipe.Data.Long.M4I0
public import ShearStability.Pipe.Data.Long.M4I1
public import ShearStability.Pipe.Data.Long.M5I0
public import ShearStability.Pipe.Data.Long.M5I1
public import ShearStability.Pipe.Data.Long.M6I0
public import ShearStability.Pipe.Data.Long.M6I1
public import ShearStability.Pipe.Data.Long.M7I0
public import ShearStability.Pipe.Data.Long.M7I1
public import ShearStability.Pipe.Data.Long.M8I0
public import ShearStability.Pipe.Data.Long.M8I1
public import ShearStability.Pipe.Data.Long.M9I0
public import ShearStability.Pipe.Data.Long.M9I1
public import ShearStability.Pipe.Data.Long.M10I0
public import ShearStability.Pipe.Data.Long.M10I1

/-!
# All wavevectors of the family Long
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

set_option maxHeartbeats 0 in
theorem large_x : cmpOk 256 16 [256] 8 (2 ^ 21) (cst 9 0) (cst 65536 0) nil tB = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem large_p : cmpOk 256 16 [256] 8 (2 ^ 21) (cst 9 0) (cst 65536 0) nil tB = true := by decide +kernel

theorem large {a : ℝ} {m : ℕ} (h : 10 ≤ a ∨ 11 ≤ m) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((m : ℕ) : ℤ) :=
  large_rf large_x large_p (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by norm_num)

theorem all0 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((0 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (2 : ℝ) with h | h
    · exact m0i0_pos (by linarith) h
    rcases le_total a (6 : ℝ) with h | h
    · exact m0i1_pos (by linarith) h
    exact m0i2_pos (by linarith) (by linarith)

theorem all2 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((2 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (1 / 2 : ℝ) with h | h
    · exact m2i0_pos (by linarith) h
    rcases le_total a (1 : ℝ) with h | h
    · exact m2i1_pos (by linarith) h
    rcases le_total a (3 / 2 : ℝ) with h | h
    · exact m2i2_pos (by linarith) h
    rcases le_total a (5 / 2 : ℝ) with h | h
    · exact m2i3_pos (by linarith) h
    rcases le_total a (9 / 2 : ℝ) with h | h
    · exact m2i4_pos (by linarith) h
    rcases le_total a (17 / 2 : ℝ) with h | h
    · exact m2i5_pos (by linarith) h
    exact m2i6_pos (by linarith) (by linarith)

theorem all3 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((3 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m3i0_pos (by linarith) h
    exact m3i1_pos (by linarith) (by linarith)

theorem all4 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((4 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m4i0_pos (by linarith) h
    exact m4i1_pos (by linarith) (by linarith)

theorem all5 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((5 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m5i0_pos (by linarith) h
    exact m5i1_pos (by linarith) (by linarith)

theorem all6 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((6 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m6i0_pos (by linarith) h
    exact m6i1_pos (by linarith) (by linarith)

theorem all7 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((7 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m7i0_pos (by linarith) h
    exact m7i1_pos (by linarith) (by linarith)

theorem all8 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((8 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m8i0_pos (by linarith) h
    exact m8i1_pos (by linarith) (by linarith)

theorem all9 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((9 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m9i0_pos (by linarith) h
    exact m9i1_pos (by linarith) (by linarith)

theorem all10 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((10 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m10i0_pos (by linarith) h
    exact m10i1_pos (by linarith) (by linarith)

theorem all {a : ℝ} {m : ℕ} (h0 : 0 ≤ a) (hm : m ≠ 1) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((m : ℕ) : ℤ) := by
  rcases Nat.lt_or_ge m 11 with h | h
  · interval_cases m
    · exact all0 h0
    · exact absurd rfl hm
    · exact all2 h0
    · exact all3 h0
    · exact all4 h0
    · exact all5 h0
    · exact all6 h0
    · exact all7 h0
    · exact all8 h0
    · exact all9 h0
    · exact all10 h0
  · exact large (Or.inr h)

end ShearStability.Cert.PipeData.Long
