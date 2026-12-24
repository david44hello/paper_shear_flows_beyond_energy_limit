-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 0, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m0i1 : Form :=
  .cons 0 0 (cons 0 7418723 (cons 0 0 (cons 32950347 0 (cons 0 0 (cons 0 40601997 (cons 0 0 (cons 15410627 0 nil))))))) <|
  .cons 0 2 (cons 110239868 0 (cons 0 0 (cons 0 244632268 (cons 0 0 (cons 220081085 0 (cons 0 0 (cons 0 79341397 nil))))))) <|
  .cons 0 3 (cons 147331742 0 (cons 0 0 (cons 0 680511554 (cons 0 0 (cons 900592258 0 (cons 0 0 (cons 0 367116474 nil))))))) <|
  .cons 1 1 (cons 0 7418723 (cons 0 0 (cons 32950347 0 (cons 0 0 (cons 0 40601997 (cons 0 0 (cons 15410627 0 nil))))))) <|
  .cons 1 2 (cons 0 147331742 (cons 0 0 (cons 680511554 0 (cons 0 0 (cons 0 900592258 (cons 0 0 (cons 367116474 0 nil))))))) <|
  .cons 1 3 (cons 110239868 0 (cons 0 0 (cons 0 244632268 (cons 0 0 (cons 220081085 0 (cons 0 0 (cons 0 79341397 nil))))))) <|
  .cons 2 2 (cons 0 63170987 (cons 0 0 (cons 239300666 0 (cons 0 0 (cons 349531401 0 (cons 0 0 (cons 0 375132824 nil))))))) <|
  .cons 3 3 (cons 0 63170987 (cons 0 0 (cons 239300666 0 (cons 0 0 (cons 349531401 0 (cons 0 0 (cons 0 375132824 nil))))))) <|
  .cons 4 4 (cons 0 353289 (cons 0 0 (cons 2047135 0 (cons 0 0 (cons 0 741608 (cons 0 0 (cons 677860 0 nil))))))) <|
  .cons 5 5 (cons 0 353289 (cons 0 0 (cons 2047135 0 (cons 0 0 (cons 0 741608 (cons 0 0 (cons 677860 0 nil))))))) <|
  .nil

noncomputable def m0i1_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m0i1_x : Row := (cons 70789824 0 nil)
noncomputable def m0i1_p : Row := (cons 1106091 0 nil)

theorem m0i1_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m0i1_t m0i1_x m0i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i1_1 : checkZero 20480 8 16 (cst 0 0) 256 14 [33, 20, 16, 13, 14, 11, 12, 13, 19, 15, 16, 13, 14, 15, 16, 12, 4] m0i1_t m0i1_x m0i1_p m0i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i1_2 : checkZero 20480 8 48 (cst 2048 0) 256 14 [24, 15, 12, 13, 14, 15, 22, 24, 27, 22, 18, 11, 9, 6, 6, 6, 6, 6] m0i1_t m0i1_x m0i1_p m0i1 = true := by decide +kernel

theorem m0i1_pos {a : ℝ} (h1 : (2 : ℝ) ≤ a) (h2 : a ≤ (6 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((0 : ℕ) : ℤ) := by
  rw [Nat.cast_zero]
  exact modePos_zero_on (A := 16) (H := 16) (pipeNums_of_ok m0i1_n (by norm_num) (by norm_num) (by norm_num)) m0i1_1 m0i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
