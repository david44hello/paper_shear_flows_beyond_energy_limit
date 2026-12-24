-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, A1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def A1 : Form :=
  .cons 0 0 (cons 887800 0 (cons 0 0 (cons 4215531 0 (cons 0 0 (cons 0 4903748 (cons 0 0 (cons 2924273 0 nil))))))) <|
  .cons 0 2 (cons 581621 0 (cons 0 0 (cons 5114431 0 (cons 0 0 (cons 3648903 0 (cons 0 0 (cons 0 1201050 nil))))))) <|
  .cons 0 3 (cons 6030875 0 (cons 0 0 (cons 0 32784751 (cons 0 0 (cons 33260062 0 (cons 0 0 (cons 0 6844909 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1469317 (cons 0 0 (cons 175859 0 (cons 0 0 (cons 81353 0 (cons 0 0 (cons 0 361996 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 149514 0 (cons 0 0 (cons 0 558563 (cons 0 0 (cons 402614 0 (cons 0 0 (cons 0 10823 nil)))))))) <|
  .cons 1 1 (cons 887800 0 (cons 0 0 (cons 4215531 0 (cons 0 0 (cons 0 4903748 (cons 0 0 (cons 2924273 0 nil))))))) <|
  .cons 1 2 (cons 0 6030875 (cons 0 0 (cons 32784751 0 (cons 0 0 (cons 0 33260062 (cons 0 0 (cons 6844909 0 nil))))))) <|
  .cons 1 3 (cons 581621 0 (cons 0 0 (cons 5114431 0 (cons 0 0 (cons 3648903 0 (cons 0 0 (cons 0 1201050 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 149514 (cons 0 0 (cons 558563 0 (cons 0 0 (cons 0 402614 (cons 0 0 (cons 10823 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1469317 (cons 0 0 (cons 175859 0 (cons 0 0 (cons 81353 0 (cons 0 0 (cons 0 361996 nil)))))))) <|
  .cons 2 2 (cons 0 6260475 (cons 0 0 (cons 29170613 0 (cons 0 0 (cons 15432431 0 (cons 0 0 (cons 0 6167979 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 210153 0 (cons 0 0 (cons 0 3829574 (cons 0 0 (cons 1573235 0 (cons 0 0 (cons 0 146516 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 1536878 0 (cons 0 0 (cons 0 3663364 (cons 0 0 (cons 2210782 0 (cons 0 0 (cons 258631 0 nil)))))))) <|
  .cons 3 3 (cons 0 6260475 (cons 0 0 (cons 29170613 0 (cons 0 0 (cons 15432431 0 (cons 0 0 (cons 0 6167979 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 1536878 (cons 0 0 (cons 3663364 0 (cons 0 0 (cons 0 2210782 (cons 0 0 (cons 0 258631 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 210153 0 (cons 0 0 (cons 0 3829574 (cons 0 0 (cons 1573235 0 (cons 0 0 (cons 0 146516 nil)))))))) <|
  .cons 4 4 (cons 0 88846 (cons 0 0 (cons 572357 0 (cons 0 0 (cons 0 277265 (cons 0 0 (cons 113337 0 nil))))))) <|
  .cons 5 5 (cons 0 88846 (cons 0 0 (cons 572357 0 (cons 0 0 (cons 0 277265 (cons 0 0 (cons 113337 0 nil))))))) <|
  .nil

noncomputable def A1_t : Row := (cons 0 0 (cons 0 167977984 (cons 0 0 (cons 0 10627200 (cons 0 0 (cons 6864384 0 nil))))))
noncomputable def A1_x : Row := (cons 1584896 0 nil)
noncomputable def A1_p : Row := (cons 6191 0 nil)

theorem A1_n : numsOk 256 16 1 82 (2 ^ 24) F.tA F.xA F.xA A1_t A1_x A1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A1_1 : checkOne 256 16 5 (cst 25 0) 256 14 [18, 15, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 9, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 2] A1_t A1_x A1_p A1 = true := by decide +kernel

theorem A1_pos {a : ℝ} (h : a = (5 / 16 : ℝ)) : ModePos ((1 : ℕ) / (82 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one (R := ℤ)]
  exact modePos_one_at (A := 5) (pipeNums_of_ok A1_n (by norm_num) (by norm_num) (by norm_num)) A1_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
