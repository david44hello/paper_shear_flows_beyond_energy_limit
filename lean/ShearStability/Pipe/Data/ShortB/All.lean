-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.ShortB.M1I0
public import ShearStability.Pipe.Data.ShortB.M1I1
public import ShearStability.Pipe.Data.ShortB.M1I2
public import ShearStability.Pipe.Data.ShortB.M2I0
public import ShearStability.Pipe.Data.ShortB.M2I1
public import ShearStability.Pipe.Data.ShortB.M2I2
public import ShearStability.Pipe.Data.ShortB.M2I3
public import ShearStability.Pipe.Data.ShortB.M0I0
public import ShearStability.Pipe.Data.ShortB.M0I1
public import ShearStability.Pipe.Data.ShortB.M0I2
public import ShearStability.Pipe.Data.ShortB.M3I0
public import ShearStability.Pipe.Data.ShortB.M3I1
public import ShearStability.Pipe.Data.ShortB.M4I0
public import ShearStability.Pipe.Data.ShortB.M4I1
public import ShearStability.Pipe.Data.ShortB.M5I0
public import ShearStability.Pipe.Data.ShortB.M5I1
public import ShearStability.Pipe.Data.ShortB.M6I0
public import ShearStability.Pipe.Data.ShortB.M6I1
public import ShearStability.Pipe.Data.ShortB.M7I0
public import ShearStability.Pipe.Data.ShortB.M7I1
public import ShearStability.Pipe.Data.ShortB.M8I0
public import ShearStability.Pipe.Data.ShortB.M8I1
public import ShearStability.Pipe.Data.ShortB.M9I0
public import ShearStability.Pipe.Data.ShortB.M9I1
public import ShearStability.Pipe.Data.ShortB.M10I0
public import ShearStability.Pipe.Data.ShortB.M10I1

/-!
# All wavevectors of the family ShortB
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

set_option maxHeartbeats 0 in
theorem large_x : cmpOk 256 16 [128, 128] 8 (2 ^ 21) (cst 9 0) (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) nil tB = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem large_p : cmpOk 256 16 [128, 64, 32, 32] 8 (2 ^ 21) (cst 9 0) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) nil tB = true := by decide +kernel

theorem large {a : ℝ} {m : ℕ} (h : 10 ≤ a ∨ 11 ≤ m) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((m : ℕ) : ℤ) :=
  large_rf large_x large_p (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (by norm_num)

theorem all0 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((0 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (2 : ℝ) with h | h
    · exact m0i0_pos (by linarith) h
    rcases le_total a (6 : ℝ) with h | h
    · exact m0i1_pos (by linarith) h
    exact m0i2_pos (by linarith) (by linarith)

theorem all3 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((3 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m3i0_pos (by linarith) h
    exact m3i1_pos (by linarith) (by linarith)

theorem all4 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((4 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m4i0_pos (by linarith) h
    exact m4i1_pos (by linarith) (by linarith)

theorem all5 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((5 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m5i0_pos (by linarith) h
    exact m5i1_pos (by linarith) (by linarith)

theorem all6 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((6 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m6i0_pos (by linarith) h
    exact m6i1_pos (by linarith) (by linarith)

theorem all7 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((7 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m7i0_pos (by linarith) h
    exact m7i1_pos (by linarith) (by linarith)

theorem all8 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((8 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m8i0_pos (by linarith) h
    exact m8i1_pos (by linarith) (by linarith)

theorem all9 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((9 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m9i0_pos (by linarith) h
    exact m9i1_pos (by linarith) (by linarith)

theorem all10 {a : ℝ} (h0 : (0 : ℝ) ≤ a) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((10 : ℕ) : ℤ) := by
  rcases le_total 10 a with h9 | h9
  · exact large (Or.inl h9)
  · skip
    rcases le_total a (4 : ℝ) with h | h
    · exact m10i0_pos (by linarith) h
    exact m10i1_pos (by linarith) (by linarith)

theorem all {j m : ℕ} (hm : m = 1 → 0 < j) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) (((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (j : ℝ)) ((m : ℕ) : ℤ) := by
  have h0 : (0 : ℝ) ≤ ((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (j : ℝ) := by positivity
  rcases Nat.lt_or_ge m 11 with h | h
  · interval_cases m
    · exact all0 (by linarith)
    · have hj : (1 : ℝ) ≤ j := by exact_mod_cast hm rfl
      rcases Nat.lt_or_ge j 2 with h1 | h1
      · have : j = 1 := by have := hm rfl; omega
        subst this
        exact m1i0_pos (by norm_num)
      · have h2 : (2 : ℝ) ≤ j := by exact_mod_cast h1
        rcases le_total 10 (((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (j : ℝ)) with h9 | h9
        · exact large (Or.inl h9)
        rcases le_total (((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (j : ℝ)) (9 : ℝ) with h3 | h3
        · exact m1i1_pos (by push_cast; linarith) h3
        · exact m1i2_pos h3 (by linarith)
    · rcases Nat.eq_zero_or_pos j with h1 | h1
      · subst h1
        exact m2i0_pos (by norm_num)
      · have h2 : (1 : ℝ) ≤ j := by exact_mod_cast h1
        rcases le_total 10 (((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (j : ℝ)) with h9 | h9
        · exact large (Or.inl h9)
        rcases le_total (((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (j : ℝ)) (9 / 2 : ℝ) with h3 | h3
        · exact m2i1_pos (by push_cast; linarith) h3
        rcases le_total (((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (j : ℝ)) (17 / 2 : ℝ) with h4 | h4
        · exact m2i2_pos h3 h4
        · exact m2i3_pos h4 (by linarith)
    · exact all3 (by linarith)
    · exact all4 (by linarith)
    · exact all5 (by linarith)
    · exact all6 (by linarith)
    · exact all7 (by linarith)
    · exact all8 (by linarith)
    · exact all9 (by linarith)
    · exact all10 (by linarith)
  · exact large (Or.inr h)

end ShearStability.Cert.PipeData.ShortB
