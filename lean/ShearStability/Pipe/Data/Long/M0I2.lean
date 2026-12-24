-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 0, interval 2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m0i2 : Form :=
  .cons 0 0 (cons 0 65122 (cons 0 0 (cons 216309 0 (cons 0 0 (cons 0 204973 (cons 0 0 (cons 56590 0 nil))))))) <|
  .cons 0 2 (cons 2342680 0 (cons 0 0 (cons 0 8103444 (cons 0 0 (cons 10693776 0 (cons 0 0 (cons 0 4812972 nil))))))) <|
  .cons 0 3 (cons 434252 0 (cons 0 0 (cons 0 2455547 (cons 0 0 (cons 3629034 0 (cons 0 0 (cons 0 1607740 nil))))))) <|
  .cons 1 1 (cons 0 65122 (cons 0 0 (cons 216309 0 (cons 0 0 (cons 0 204973 (cons 0 0 (cons 56590 0 nil))))))) <|
  .cons 1 2 (cons 0 434252 (cons 0 0 (cons 2455547 0 (cons 0 0 (cons 0 3629034 (cons 0 0 (cons 1607740 0 nil))))))) <|
  .cons 1 3 (cons 2342680 0 (cons 0 0 (cons 0 8103444 (cons 0 0 (cons 10693776 0 (cons 0 0 (cons 0 4812972 nil))))))) <|
  .cons 2 2 (cons 0 9618977 (cons 0 0 (cons 18571142 0 (cons 0 0 (cons 5005098 0 (cons 0 0 (cons 0 11071719 nil))))))) <|
  .cons 3 3 (cons 0 9618977 (cons 0 0 (cons 18571142 0 (cons 0 0 (cons 5005098 0 (cons 0 0 (cons 0 11071719 nil))))))) <|
  .cons 4 4 (cons 0 2651 (cons 0 0 (cons 49248 0 (cons 0 0 (cons 0 124203 (cons 0 0 (cons 103286 0 nil))))))) <|
  .cons 5 5 (cons 0 2651 (cons 0 0 (cons 49248 0 (cons 0 0 (cons 0 124203 (cons 0 0 (cons 103286 0 nil))))))) <|
  .nil

noncomputable def m0i2_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m0i2_x : Row := (cons 3387392 0 nil)
noncomputable def m0i2_p : Row := (cons 52928 0 nil)

theorem m0i2_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m0i2_t m0i2_x m0i2_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i2_1 : checkZero 320 8 48 (cst 2048 0) 256 14 [33, 20, 22, 18, 20, 22, 24, 15, 16, 13, 10, 11, 9, 9, 7, 7] m0i2_t m0i2_x m0i2_p m0i2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i2_2 : checkZero 320 8 80 (cst 6144 0) 256 14 [33, 27, 22, 24, 36, 30, 18, 15, 12, 9, 9, 6, 6, 6, 3] m0i2_t m0i2_x m0i2_p m0i2 = true := by decide +kernel

theorem m0i2_pos {a : ℝ} (h1 : (6 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((0 : ℕ) : ℤ) := by
  rw [Nat.cast_zero]
  exact modePos_zero_on (A := 48) (H := 16) (pipeNums_of_ok m0i2_n (by norm_num) (by norm_num) (by norm_num)) m0i2_1 m0i2_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
