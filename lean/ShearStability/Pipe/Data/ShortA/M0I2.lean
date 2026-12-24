-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 0, interval 2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m0i2 : Form :=
  .cons 0 0 (cons 0 4242925 (cons 0 0 (cons 13790051 0 (cons 0 0 (cons 0 12703337 (cons 0 0 (cons 3335409 0 nil))))))) <|
  .cons 0 2 (cons 154574365 0 (cons 0 0 (cons 0 540329987 (cons 0 0 (cons 717475421 0 (cons 0 0 (cons 0 324054578 nil))))))) <|
  .cons 0 3 (cons 26200969 0 (cons 0 0 (cons 0 144743412 (cons 0 0 (cons 210599252 0 (cons 0 0 (cons 0 92056852 nil))))))) <|
  .cons 1 1 (cons 0 4242925 (cons 0 0 (cons 13790051 0 (cons 0 0 (cons 0 12703337 (cons 0 0 (cons 3335409 0 nil))))))) <|
  .cons 1 2 (cons 0 26200969 (cons 0 0 (cons 144743412 0 (cons 0 0 (cons 0 210599252 (cons 0 0 (cons 92056852 0 nil))))))) <|
  .cons 1 3 (cons 154574365 0 (cons 0 0 (cons 0 540329987 (cons 0 0 (cons 717475421 0 (cons 0 0 (cons 0 324054578 nil))))))) <|
  .cons 2 2 (cons 0 638645496 (cons 0 0 (cons 1213127667 0 (cons 0 0 (cons 371479222 0 (cons 0 0 (cons 0 761432470 nil))))))) <|
  .cons 3 3 (cons 0 638645496 (cons 0 0 (cons 1213127667 0 (cons 0 0 (cons 371479222 0 (cons 0 0 (cons 0 761432470 nil))))))) <|
  .cons 4 4 (cons 0 166734 (cons 0 0 (cons 3220688 0 (cons 0 0 (cons 0 8235652 (cons 0 0 (cons 6826318 0 nil))))))) <|
  .cons 5 5 (cons 0 166734 (cons 0 0 (cons 3220688 0 (cons 0 0 (cons 0 8235652 (cons 0 0 (cons 6826318 0 nil))))))) <|
  .nil

noncomputable def m0i2_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m0i2_x : Row := (cons 70789824 0 nil)
noncomputable def m0i2_p : Row := (cons 1106091 0 nil)

theorem m0i2_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m0i2_t m0i2_x m0i2_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i2_1 : checkZero 20480 8 48 (cst 2048 0) 256 14 [33, 20, 22, 18, 20, 22, 24, 20, 12, 13, 10, 11, 9, 9, 6, 7] m0i2_t m0i2_x m0i2_p m0i2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i2_2 : checkZero 20480 8 80 (cst 6144 0) 256 14 [33, 27, 22, 24, 36, 30, 18, 15, 12, 9, 9, 6, 6, 6, 3] m0i2_t m0i2_x m0i2_p m0i2 = true := by decide +kernel

theorem m0i2_pos {a : ℝ} (h1 : (6 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((0 : ℕ) : ℤ) := by
  rw [Nat.cast_zero]
  exact modePos_zero_on (A := 48) (H := 16) (pipeNums_of_ok m0i2_n (by norm_num) (by norm_num) (by norm_num)) m0i2_1 m0i2_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
