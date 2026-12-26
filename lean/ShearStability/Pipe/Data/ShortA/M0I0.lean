-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 0, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m0i0 : Form :=
  .cons 0 0 (cons 0 21341612 (cons 0 0 (cons 97151613 0 (cons 0 0 (cons 0 105892554 (cons 0 0 (cons 32594190 0 nil))))))) <|
  .cons 0 2 (cons 162781743 0 (cons 0 0 (cons 0 193757499 (cons 0 0 (cons 32469375 0 (cons 0 0 (cons 9829055 0 nil))))))) <|
  .cons 0 3 (cons 225270391 0 (cons 0 0 (cons 0 1009055446 (cons 0 0 (cons 1238980348 0 (cons 0 0 (cons 0 453743103 nil))))))) <|
  .cons 1 1 (cons 0 21341612 (cons 0 0 (cons 97151613 0 (cons 0 0 (cons 0 105892554 (cons 0 0 (cons 32594190 0 nil))))))) <|
  .cons 1 2 (cons 0 225270391 (cons 0 0 (cons 1009055446 0 (cons 0 0 (cons 0 1238980348 (cons 0 0 (cons 453743103 0 nil))))))) <|
  .cons 1 3 (cons 162781743 0 (cons 0 0 (cons 0 193757499 (cons 0 0 (cons 32469375 0 (cons 0 0 (cons 9829055 0 nil))))))) <|
  .cons 2 2 (cons 214188498 0 (cons 0 0 (cons 0 300465083 (cons 0 0 (cons 462433482 0 (cons 0 0 (cons 0 254377739 nil))))))) <|
  .cons 3 3 (cons 214188498 0 (cons 0 0 (cons 0 300465083 (cons 0 0 (cons 462433482 0 (cons 0 0 (cons 0 254377739 nil))))))) <|
  .cons 4 4 (cons 0 420234 (cons 0 0 (cons 2183641 0 (cons 0 0 (cons 0 231574 (cons 0 0 (cons 126259 0 nil))))))) <|
  .cons 5 5 (cons 0 420234 (cons 0 0 (cons 2183641 0 (cons 0 0 (cons 0 231574 (cons 0 0 (cons 126259 0 nil))))))) <|
  .nil

noncomputable def m0i0_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m0i0_x : Row := (cons 70789824 0 nil)
noncomputable def m0i0_p : Row := (cons 1106091 0 nil)

theorem m0i0_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m0i0_t m0i0_x m0i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i0_1 : checkZero 20480 8 0 (cst 0 64) 256 14 [60, 37, 30, 33, 36, 33, 27] m0i0_t m0i0_x m0i0_p m0i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i0_2 : checkZero 20480 8 16 (cst 192 0) 256 14 [33, 20, 22, 24, 27, 30, 24, 20, 16, 13, 14, 13] m0i0_t m0i0_x m0i0_p m0i0 = true := by decide +kernel

theorem m0i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (2 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((0 : ℕ) : ℤ) := by
  rw [Nat.cast_zero]
  exact modePos_zero_on (A := 0) (H := 8) (pipeNums_of_ok m0i0_n (by norm_num) (by norm_num) (by norm_num)) m0i0_1 m0i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
