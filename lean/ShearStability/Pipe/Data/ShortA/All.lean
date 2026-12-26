-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.ShortA.M1I0
public import ShearStability.Pipe.Data.ShortA.M1I1
public import ShearStability.Pipe.Data.ShortA.M1I2
public import ShearStability.Pipe.Data.ShortA.M1I3
public import ShearStability.Pipe.Data.ShortA.M0I0
public import ShearStability.Pipe.Data.ShortA.M0I1
public import ShearStability.Pipe.Data.ShortA.M0I2
public import ShearStability.Pipe.Data.ShortA.M2I0
public import ShearStability.Pipe.Data.ShortA.M2I1
public import ShearStability.Pipe.Data.ShortA.M2I2
public import ShearStability.Pipe.Data.ShortA.M2I3
public import ShearStability.Pipe.Data.ShortA.M2I4
public import ShearStability.Pipe.Data.ShortA.M3I0
public import ShearStability.Pipe.Data.ShortA.M3I1
public import ShearStability.Pipe.Data.ShortA.M4I0
public import ShearStability.Pipe.Data.ShortA.M4I1
public import ShearStability.Pipe.Data.ShortA.M5I0
public import ShearStability.Pipe.Data.ShortA.M5I1
public import ShearStability.Pipe.Data.ShortA.M6I0
public import ShearStability.Pipe.Data.ShortA.M6I1
public import ShearStability.Pipe.Data.ShortA.M7I0
public import ShearStability.Pipe.Data.ShortA.M7I1
public import ShearStability.Pipe.Data.ShortA.M8I0
public import ShearStability.Pipe.Data.ShortA.M8I1
public import ShearStability.Pipe.Data.ShortA.M9I0
public import ShearStability.Pipe.Data.ShortA.M9I1
public import ShearStability.Pipe.Data.ShortA.M10I0
public import ShearStability.Pipe.Data.ShortA.M10I1

/-!
# All wavevectors of the family ShortA
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

set_option maxHeartbeats 0 in
theorem large_x : cmpOk 256 16 [128, 64, 64] 8 (2 ^ 24) (cst 9 0) L126.F.xA nil L126.F.tA = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem large_p : cmpOk 256 16 [128, 64, 64] 8 (2 ^ 24) (cst 9 0) L126.F.xA nil L126.F.tA = true := by decide +kernel

theorem large {a : ℝ} {m : ℕ} (h : 10 ≤ a ∨ 11 ≤ m) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((m : ℕ) : ℤ) :=
  large_rf large_x large_p (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by norm_num)

theorem all1 {a : ℝ} (h0 : (5 / 2 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (7 / 2 : ℝ) with h | h
    · exact m1i0_pos (by linarith) h
    rcases le_total a (11 / 2 : ℝ) with h | h
    · exact m1i1_pos (by linarith) h
    rcases le_total a (19 / 2 : ℝ) with h | h
    · exact m1i2_pos (by linarith) h
    exact m1i3_pos (by linarith) (by linarith)

theorem all0 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((0 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (2 : ℝ) with h | h
    · exact m0i0_pos (by linarith) h
    rcases le_total a (6 : ℝ) with h | h
    · exact m0i1_pos (by linarith) h
    exact m0i2_pos (by linarith) (by linarith)

theorem all2 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((2 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (1 : ℝ) with h | h
    · exact m2i0_pos (by linarith) h
    rcases le_total a (2 : ℝ) with h | h
    · exact m2i1_pos (by linarith) h
    rcases le_total a (4 : ℝ) with h | h
    · exact m2i2_pos (by linarith) h
    rcases le_total a (8 : ℝ) with h | h
    · exact m2i3_pos (by linarith) h
    exact m2i4_pos (by linarith) (by linarith)

theorem all3 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((3 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m3i0_pos (by linarith) h
    exact m3i1_pos (by linarith) (by linarith)

theorem all4 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((4 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m4i0_pos (by linarith) h
    exact m4i1_pos (by linarith) (by linarith)

theorem all5 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((5 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m5i0_pos (by linarith) h
    exact m5i1_pos (by linarith) (by linarith)

theorem all6 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((6 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m6i0_pos (by linarith) h
    exact m6i1_pos (by linarith) (by linarith)

theorem all7 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((7 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m7i0_pos (by linarith) h
    exact m7i1_pos (by linarith) (by linarith)

theorem all8 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((8 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m8i0_pos (by linarith) h
    exact m8i1_pos (by linarith) (by linarith)

theorem all9 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((9 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m9i0_pos (by linarith) h
    exact m9i1_pos (by linarith) (by linarith)

theorem all10 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((10 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m10i0_pos (by linarith) h
    exact m10i1_pos (by linarith) (by linarith)

theorem all {j m : ℕ} (hm : m = 1 → 0 < j) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (j : ℝ)) ((m : ℕ) : ℤ) := by
  have h0 : (0 : ℝ) ≤ ((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (j : ℝ) := by positivity
  rcases Nat.lt_or_ge m 11 with h | h
  · interval_cases m
    · exact all0 (by linarith)
    · have hj : (1 : ℝ) ≤ j := by exact_mod_cast hm rfl
      exact all1 (by push_cast; linarith)
    · exact all2 (by linarith)
    · exact all3 (by linarith)
    · exact all4 (by linarith)
    · exact all5 (by linarith)
    · exact all6 (by linarith)
    · exact all7 (by linarith)
    · exact all8 (by linarith)
    · exact all9 (by linarith)
    · exact all10 (by linarith)
  · exact large (Or.inr h)

end ShearStability.Cert.PipeData.ShortA
