-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# One wavevector, E1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def E1 : Form :=
  .cons 0 0 (cons 4135050 0 (cons 0 0 (cons 18322364 0 (cons 0 0 (cons 0 17632629 (cons 0 0 (cons 9140623 0 nil))))))) <|
  .cons 0 2 (cons 538360 0 (cons 0 0 (cons 5049315 0 (cons 0 0 (cons 3133210 0 (cons 0 0 (cons 0 1449037 nil))))))) <|
  .cons 0 3 (cons 3659817 0 (cons 0 0 (cons 0 20929705 (cons 0 0 (cons 24518301 0 (cons 0 0 (cons 0 7567335 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 6285917 (cons 0 0 (cons 0 1126035 (cons 0 0 (cons 2101951 0 (cons 0 0 (cons 0 1746995 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 745365 0 (cons 0 0 (cons 0 3347414 (cons 0 0 (cons 3044445 0 (cons 0 0 (cons 0 581960 nil)))))))) <|
  .cons 1 1 (cons 4135050 0 (cons 0 0 (cons 18322364 0 (cons 0 0 (cons 0 17632629 (cons 0 0 (cons 9140623 0 nil))))))) <|
  .cons 1 2 (cons 0 3659817 (cons 0 0 (cons 20929705 0 (cons 0 0 (cons 0 24518301 (cons 0 0 (cons 7567335 0 nil))))))) <|
  .cons 1 3 (cons 538360 0 (cons 0 0 (cons 5049315 0 (cons 0 0 (cons 3133210 0 (cons 0 0 (cons 0 1449037 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 745365 (cons 0 0 (cons 3347414 0 (cons 0 0 (cons 0 3044445 (cons 0 0 (cons 581960 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 6285917 (cons 0 0 (cons 0 1126035 (cons 0 0 (cons 2101951 0 (cons 0 0 (cons 0 1746995 nil)))))))) <|
  .cons 2 2 (cons 0 486763 (cons 0 0 (cons 2609006 0 (cons 0 0 (cons 1652785 0 (cons 0 0 (cons 0 728098 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 132533 0 (cons 0 0 (cons 0 3498652 (cons 0 0 (cons 1658520 0 (cons 0 0 (cons 0 269893 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 704878 0 (cons 0 0 (cons 0 1620546 (cons 0 0 (cons 1212460 0 (cons 0 0 (cons 0 123383 nil)))))))) <|
  .cons 3 3 (cons 0 486763 (cons 0 0 (cons 2609006 0 (cons 0 0 (cons 1652785 0 (cons 0 0 (cons 0 728098 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 704878 (cons 0 0 (cons 1620546 0 (cons 0 0 (cons 0 1212460 (cons 0 0 (cons 123383 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 132533 0 (cons 0 0 (cons 0 3498652 (cons 0 0 (cons 1658520 0 (cons 0 0 (cons 0 269893 nil)))))))) <|
  .cons 4 4 (cons 0 469633 (cons 0 0 (cons 2886288 0 (cons 0 0 (cons 0 1510864 (cons 0 0 (cons 584594 0 nil))))))) <|
  .cons 5 5 (cons 0 469633 (cons 0 0 (cons 2886288 0 (cons 0 0 (cons 0 1510864 (cons 0 0 (cons 584594 0 nil))))))) <|
  .nil

noncomputable def E1_t : Row := (cons 0 0 (cons 0 106692608 nil))
noncomputable def E1_x : Row := nil
noncomputable def E1_p : Row := nil

theorem E1_n : numsOk 81920 2 5 407 (2 ^ 21) tB nil nil E1_t E1_x E1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem E1_1 : checkOne 81920 2 1 (cst 1 0) 256 14 [18, 15, 12, 13, 14, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 7, 3] E1_t E1_x E1_p E1 = true := by decide +kernel

theorem E1_pos {a : ℝ} (h : a = (1 / 2 : ℝ)) : ModePos ((5 : ℕ) / (407 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 1) (pipeNums_of_ok E1_n (by norm_num) (by norm_num) (by norm_num)) E1_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L628
