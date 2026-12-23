-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, A5
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def A5 : Form :=
  .cons 0 0 (cons 472666 0 (cons 0 0 (cons 1072013 0 (cons 0 0 (cons 0 233220 (cons 0 0 (cons 0 343751 nil))))))) <|
  .cons 0 2 (cons 1542369 0 (cons 0 0 (cons 13033727 0 (cons 0 0 (cons 0 92869 (cons 0 0 (cons 0 2004793 nil))))))) <|
  .cons 0 3 (cons 5494631 0 (cons 0 0 (cons 0 33616481 (cons 0 0 (cons 48473037 0 (cons 0 0 (cons 0 20656929 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 409242 (cons 0 0 (cons 0 343808 (cons 0 0 (cons 0 44436 (cons 0 0 (cons 313430 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 109902 (cons 0 0 (cons 0 438671 (cons 0 0 (cons 1364511 0 (cons 0 0 (cons 0 849796 nil)))))))) <|
  .cons 1 1 (cons 472666 0 (cons 0 0 (cons 1072013 0 (cons 0 0 (cons 0 233220 (cons 0 0 (cons 0 343751 nil))))))) <|
  .cons 1 2 (cons 0 5494631 (cons 0 0 (cons 33616481 0 (cons 0 0 (cons 0 48473037 (cons 0 0 (cons 20656929 0 nil))))))) <|
  .cons 1 3 (cons 1542369 0 (cons 0 0 (cons 13033727 0 (cons 0 0 (cons 0 92869 (cons 0 0 (cons 0 2004793 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 109902 0 (cons 0 0 (cons 438671 0 (cons 0 0 (cons 0 1364511 (cons 0 0 (cons 849796 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 409242 (cons 0 0 (cons 0 343808 (cons 0 0 (cons 0 44436 (cons 0 0 (cons 313430 0 nil)))))))) <|
  .cons 2 2 (cons 0 3575505 (cons 0 0 (cons 55687080 0 (cons 0 0 (cons 11548265 0 (cons 0 0 (cons 5434950 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 205047 0 (cons 0 0 (cons 0 5400855 (cons 0 0 (cons 0 656962 (cons 0 0 (cons 2293490 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 1353194 (cons 0 0 (cons 4008078 0 (cons 0 0 (cons 0 405137 (cons 0 0 (cons 0 2120055 nil)))))))) <|
  .cons 3 3 (cons 0 3575505 (cons 0 0 (cons 55687080 0 (cons 0 0 (cons 11548265 0 (cons 0 0 (cons 5434950 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 1353194 0 (cons 0 0 (cons 0 4008078 (cons 0 0 (cons 405137 0 (cons 0 0 (cons 2120055 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 205047 0 (cons 0 0 (cons 0 5400855 (cons 0 0 (cons 0 656962 (cons 0 0 (cons 2293490 0 nil)))))))) <|
  .cons 4 4 (cons 0 88479 (cons 0 0 (cons 297164 0 (cons 0 0 (cons 26991 0 (cons 0 0 (cons 0 66601 nil))))))) <|
  .cons 5 5 (cons 0 88479 (cons 0 0 (cons 297164 0 (cons 0 0 (cons 26991 0 (cons 0 0 (cons 0 66601 nil))))))) <|
  .nil

noncomputable def A5_t : Row := (cons 0 0 (cons 0 167977984 (cons 0 0 (cons 0 10627200 (cons 0 0 (cons 6864384 0 nil))))))
noncomputable def A5_x : Row := (cons 1584896 0 nil)
noncomputable def A5_p : Row := (cons 6191 0 nil)

theorem A5_n : numsOk 256 16 1 82 (2 ^ 24) F.tA F.xA F.xA A5_t A5_x A5_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A5_1 : checkOne 256 16 25 (cst 625 0) 256 14 [24, 15, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4] A5_t A5_x A5_p A5 = true := by decide +kernel

theorem A5_pos {a : ℝ} (h : a = (25 / 16 : ℝ)) : ModePos ((1 : ℕ) / (82 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one (R := ℤ)]
  exact modePos_one_at (A := 25) (pipeNums_of_ok A5_n (by norm_num) (by norm_num) (by norm_num)) A5_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
