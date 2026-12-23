-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# One wavevector, A2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def A2 : Form :=
  .cons 0 0 (cons 17293735 0 (cons 0 0 (cons 1292563 0 (cons 0 0 (cons 57477368 0 (cons 0 0 (cons 0 41239041 nil))))))) <|
  .cons 0 2 (cons 2216743 0 (cons 0 0 (cons 8867345 0 (cons 0 0 (cons 21946651 0 (cons 0 0 (cons 0 15300180 nil))))))) <|
  .cons 0 3 (cons 8864549 0 (cons 0 0 (cons 0 52657115 (cons 0 0 (cons 70029157 0 (cons 0 0 (cons 0 26766798 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 8577889 (cons 0 0 (cons 0 24248386 (cons 0 0 (cons 10314631 0 (cons 0 0 (cons 4854626 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 644774 0 (cons 0 0 (cons 0 19684475 (cons 0 0 (cons 34455301 0 (cons 0 0 (cons 0 15956283 nil)))))))) <|
  .cons 1 1 (cons 17293735 0 (cons 0 0 (cons 1292563 0 (cons 0 0 (cons 57477368 0 (cons 0 0 (cons 0 41239041 nil))))))) <|
  .cons 1 2 (cons 0 8864549 (cons 0 0 (cons 52657115 0 (cons 0 0 (cons 0 70029157 (cons 0 0 (cons 26766798 0 nil))))))) <|
  .cons 1 3 (cons 2216743 0 (cons 0 0 (cons 8867345 0 (cons 0 0 (cons 21946651 0 (cons 0 0 (cons 0 15300180 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 644774 (cons 0 0 (cons 19684475 0 (cons 0 0 (cons 0 34455301 (cons 0 0 (cons 15956283 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 8577889 (cons 0 0 (cons 0 24248386 (cons 0 0 (cons 10314631 0 (cons 0 0 (cons 4854626 0 nil)))))))) <|
  .cons 2 2 (cons 0 176300 (cons 0 0 (cons 2862020 0 (cons 0 0 (cons 2844368 0 (cons 0 0 (cons 0 1100335 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 723864 0 (cons 0 0 (cons 0 10561340 (cons 0 0 (cons 3517577 0 (cons 0 0 (cons 1343758 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 1521170 (cons 0 0 (cons 2994872 0 (cons 0 0 (cons 166630 0 (cons 0 0 (cons 0 1320633 nil)))))))) <|
  .cons 3 3 (cons 0 176300 (cons 0 0 (cons 2862020 0 (cons 0 0 (cons 2844368 0 (cons 0 0 (cons 0 1100335 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 1521170 0 (cons 0 0 (cons 0 2994872 (cons 0 0 (cons 0 166630 (cons 0 0 (cons 1320633 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 723864 0 (cons 0 0 (cons 0 10561340 (cons 0 0 (cons 3517577 0 (cons 0 0 (cons 1343758 0 nil)))))))) <|
  .cons 4 4 (cons 0 2039419 (cons 0 0 (cons 9145344 0 (cons 0 0 (cons 0 2281462 (cons 0 0 (cons 0 288906 nil))))))) <|
  .cons 5 5 (cons 0 2039419 (cons 0 0 (cons 9145344 0 (cons 0 0 (cons 0 2281462 (cons 0 0 (cons 0 288906 nil))))))) <|
  .nil

noncomputable def A2_t : Row := (cons 0 0 (cons 0 207531984 (cons 0 0 (cons 0 21201024 (cons 0 0 (cons 13701096 0 nil))))))
noncomputable def A2_x : Row := (cons 196869 0 nil)
noncomputable def A2_p : Row := (cons 196869 0 nil)

theorem A2_n : numsOk 1310720 1 5 411 (2 ^ 24) F.tA F.xA F.xA A2_t A2_x A2_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A2_1 : checkOne 1310720 1 1 (cst 1 0) 256 14 [4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1] A2_t A2_x A2_p A2 = true := by decide +kernel

theorem A2_pos {a : ℝ} (h : a = (1 : ℝ)) : ModePos ((5 : ℕ) / (411 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 1) (pipeNums_of_ok A2_n (by norm_num) (by norm_num) (by norm_num)) A2_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L628
