-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 1, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.One

open ShearStability.Tube Row

noncomputable def m1i1 : Form :=
  .cons 0 0 (cons 13593 0 (cons 0 0 (cons 59376 0 (cons 0 0 (cons 0 65830 (cons 0 0 (cons 7372 0 nil))))))) <|
  .cons 0 2 (cons 85803 0 (cons 0 0 (cons 826426 0 (cons 0 0 (cons 0 551270 (cons 0 0 (cons 0 45619 nil))))))) <|
  .cons 0 3 (cons 421818 0 (cons 0 0 (cons 0 3113395 (cons 0 0 (cons 5148971 0 (cons 0 0 (cons 0 2470181 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 20105 (cons 0 0 (cons 0 2057 (cons 0 0 (cons 32278 0 (cons 0 0 (cons 0 18562 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 14917 0 (cons 0 0 (cons 0 152254 (cons 0 0 (cons 295460 0 (cons 0 0 (cons 0 158532 nil)))))))) <|
  .cons 1 1 (cons 13593 0 (cons 0 0 (cons 59376 0 (cons 0 0 (cons 0 65830 (cons 0 0 (cons 7372 0 nil))))))) <|
  .cons 1 2 (cons 0 421818 (cons 0 0 (cons 3113395 0 (cons 0 0 (cons 0 5148971 (cons 0 0 (cons 2470181 0 nil))))))) <|
  .cons 1 3 (cons 85803 0 (cons 0 0 (cons 826426 0 (cons 0 0 (cons 0 551270 (cons 0 0 (cons 0 45619 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 14917 (cons 0 0 (cons 152254 0 (cons 0 0 (cons 0 295460 (cons 0 0 (cons 158532 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 20105 (cons 0 0 (cons 0 2057 (cons 0 0 (cons 32278 0 (cons 0 0 (cons 0 18562 nil)))))))) <|
  .cons 2 2 (cons 0 52388 (cons 0 0 (cons 1824908 0 (cons 0 0 (cons 3223517 0 (cons 0 0 (cons 0 883077 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 149591 0 (cons 0 0 (cons 0 711023 (cons 0 0 (cons 547642 0 (cons 0 0 (cons 0 100958 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 131333 (cons 0 0 (cons 24876 0 (cons 0 0 (cons 1155178 0 (cons 0 0 (cons 0 1036181 nil)))))))) <|
  .cons 3 3 (cons 0 52388 (cons 0 0 (cons 1824908 0 (cons 0 0 (cons 3223517 0 (cons 0 0 (cons 0 883077 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 131333 0 (cons 0 0 (cons 0 24876 (cons 0 0 (cons 0 1155178 (cons 0 0 (cons 1036181 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 149591 0 (cons 0 0 (cons 0 711023 (cons 0 0 (cons 547642 0 (cons 0 0 (cons 0 100958 nil)))))))) <|
  .cons 4 4 (cons 0 4398 (cons 0 0 (cons 19858 0 (cons 0 0 (cons 0 31415 (cons 0 0 (cons 25429 0 nil))))))) <|
  .cons 5 5 (cons 0 4398 (cons 0 0 (cons 19858 0 (cons 0 0 (cons 0 31415 (cons 0 0 (cons 25429 0 nil))))))) <|
  .nil

noncomputable def m1i1_t : Row := (cons 0 0 (cons 0 13549568 nil))
noncomputable def m1i1_x : Row := (cons 2752256 0 nil)
noncomputable def m1i1_p : Row := (cons 10751 0 nil)

theorem m1i1_n : numsOk 20 16 10 827 (2 ^ 21) tB (cst 53248 0) (cst 53248 0) m1i1_t m1i1_x m1i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i1_1 : checkOne 20 16 42 (cst 1763 0) 256 14 [24, 15, 16, 13, 14, 11, 12, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 4, 4, 3, 4] m1i1_t m1i1_x m1i1_p m1i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i1_2 : checkOne 20 16 44 (cst 1935 0) 256 14 [33, 20, 22, 18, 20, 16, 18, 11, 12, 9, 9, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 3, 3, 1] m1i1_t m1i1_x m1i1_p m1i1 = true := by decide +kernel

theorem m1i1_pos {a : ℝ} (h1 : (21 / 8 : ℝ) ≤ a) (h2 : a ≤ (11 / 4 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 42) (H := 1) (pipeNums_of_ok m1i1_n (by norm_num) (by norm_num) (by norm_num)) m1i1_1 m1i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.One
