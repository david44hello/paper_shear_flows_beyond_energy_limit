-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L503.Profile

/-!
# One wavevector, A0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L503

open ShearStability.Tube Row

noncomputable def A0 : Form :=
  .cons 0 0 (cons 18760493 0 (cons 0 0 (cons 92513073 0 (cons 0 0 (cons 0 122589626 (cons 0 0 (cons 78908428 0 nil))))))) <|
  .cons 0 3 (cons 7761398 0 (cons 0 0 (cons 0 40027896 (cons 0 0 (cons 35041229 0 (cons 0 0 (cons 0 3028114 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 32339397 (cons 0 0 (cons 10410637 0 (cons 0 0 (cons 0 4510316 (cons 0 0 (cons 0 7574726 nil)))))))) <|
  .cons 1 1 (cons 18760493 0 (cons 0 0 (cons 92513073 0 (cons 0 0 (cons 0 122589626 (cons 0 0 (cons 78908428 0 nil))))))) <|
  .cons 1 2 (cons 0 7761398 (cons 0 0 (cons 40027896 0 (cons 0 0 (cons 0 35041229 (cons 0 0 (cons 3028114 0 nil))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 32339397 (cons 0 0 (cons 10410637 0 (cons 0 0 (cons 0 4510316 (cons 0 0 (cons 0 7574726 nil)))))))) <|
  .cons 2 2 (cons 0 482844 (cons 0 0 (cons 2142513 0 (cons 0 0 (cons 667382 0 (cons 0 0 (cons 0 240391 nil))))))) <|
  .cons 2 5 (cons 0 0 (cons 2182148 0 (cons 0 0 (cons 0 5295098 (cons 0 0 (cons 2866362 0 (cons 0 0 (cons 747300 0 nil)))))))) <|
  .cons 3 3 (cons 0 482844 (cons 0 0 (cons 2142513 0 (cons 0 0 (cons 667382 0 (cons 0 0 (cons 0 240391 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 2182148 (cons 0 0 (cons 5295098 0 (cons 0 0 (cons 0 2866362 (cons 0 0 (cons 0 747300 nil)))))))) <|
  .cons 4 4 (cons 0 1682987 (cons 0 0 (cons 11098777 0 (cons 0 0 (cons 0 4776266 (cons 0 0 (cons 2079056 0 nil))))))) <|
  .cons 5 5 (cons 0 1682987 (cons 0 0 (cons 11098777 0 (cons 0 0 (cons 0 4776266 (cons 0 0 (cons 2079056 0 nil))))))) <|
  .nil

noncomputable def A0_t : Row := (cons 0 0 (cons 0 207675820 (cons 0 0 (cons 0 21575768 (cons 0 0 (cons 13984416 0 nil))))))
noncomputable def A0_x : Row := (cons 200812 0 nil)
noncomputable def A0_p : Row := (cons 200812 0 nil)

theorem A0_n : numsOk 1310720 1 10 823 (2 ^ 24) F.tA F.xA F.xA A0_t A0_x A0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A0_1 : checkOne 1310720 1 0 (cst 0 0) 256 14 [18, 15, 12, 13, 14, 11, 12, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 3] A0_t A0_x A0_p A0 = true := by decide +kernel

theorem A0_pos {a : ℝ} (h : a = (0 : ℝ)) : ModePos ((10 : ℕ) / (823 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 0) (pipeNums_of_ok A0_n (by norm_num) (by norm_num) (by norm_num)) A0_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L503
