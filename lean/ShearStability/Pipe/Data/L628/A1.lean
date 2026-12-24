-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# One wavevector, A1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def A1 : Form :=
  .cons 0 0 (cons 16563236 0 (cons 0 0 (cons 70700623 0 (cons 0 0 (cons 0 59233627 (cons 0 0 (cons 28107418 0 nil))))))) <|
  .cons 0 2 (cons 2173666 0 (cons 0 0 (cons 20225811 0 (cons 0 0 (cons 15085872 0 (cons 0 0 (cons 0 8211545 nil))))))) <|
  .cons 0 3 (cons 14548198 0 (cons 0 0 (cons 0 79689385 (cons 0 0 (cons 86232278 0 (cons 0 0 (cons 0 22327359 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 23606928 (cons 0 0 (cons 0 10811175 (cons 0 0 (cons 12002852 0 (cons 0 0 (cons 0 5930892 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2440915 0 (cons 0 0 (cons 0 11797730 (cons 0 0 (cons 10257191 0 (cons 0 0 (cons 0 1480029 nil)))))))) <|
  .cons 1 1 (cons 16563236 0 (cons 0 0 (cons 70700623 0 (cons 0 0 (cons 0 59233627 (cons 0 0 (cons 28107418 0 nil))))))) <|
  .cons 1 2 (cons 0 14548198 (cons 0 0 (cons 79689385 0 (cons 0 0 (cons 0 86232278 (cons 0 0 (cons 22327359 0 nil))))))) <|
  .cons 1 3 (cons 2173666 0 (cons 0 0 (cons 20225811 0 (cons 0 0 (cons 15085872 0 (cons 0 0 (cons 0 8211545 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2440915 (cons 0 0 (cons 11797730 0 (cons 0 0 (cons 0 10257191 (cons 0 0 (cons 1480029 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 23606928 (cons 0 0 (cons 0 10811175 (cons 0 0 (cons 12002852 0 (cons 0 0 (cons 0 5930892 nil)))))))) <|
  .cons 2 2 (cons 0 1959472 (cons 0 0 (cons 11082839 0 (cons 0 0 (cons 6066342 0 (cons 0 0 (cons 0 2971662 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 462274 0 (cons 0 0 (cons 0 14203204 (cons 0 0 (cons 6374143 0 (cons 0 0 (cons 0 586098 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 2531028 0 (cons 0 0 (cons 0 5919117 (cons 0 0 (cons 3303608 0 (cons 0 0 (cons 794543 0 nil)))))))) <|
  .cons 3 3 (cons 0 1959472 (cons 0 0 (cons 11082839 0 (cons 0 0 (cons 6066342 0 (cons 0 0 (cons 0 2971662 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 2531028 (cons 0 0 (cons 5919117 0 (cons 0 0 (cons 0 3303608 (cons 0 0 (cons 0 794543 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 462274 0 (cons 0 0 (cons 0 14203204 (cons 0 0 (cons 6374143 0 (cons 0 0 (cons 0 586098 nil)))))))) <|
  .cons 4 4 (cons 0 1981848 (cons 0 0 (cons 12031886 0 (cons 0 0 (cons 0 5968122 (cons 0 0 (cons 1892769 0 nil))))))) <|
  .cons 5 5 (cons 0 1981848 (cons 0 0 (cons 12031886 0 (cons 0 0 (cons 0 5968122 (cons 0 0 (cons 1892769 0 nil))))))) <|
  .nil

noncomputable def A1_t : Row := (cons 0 0 (cons 0 415063968 (cons 0 0 (cons 0 42402048 (cons 0 0 (cons 27402192 0 nil))))))
noncomputable def A1_x : Row := (cons 787476 0 nil)
noncomputable def A1_p : Row := (cons 196869 0 nil)

theorem A1_n : numsOk 327680 2 5 411 (2 ^ 24) F.tA F.xA F.xA A1_t A1_x A1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A1_1 : checkOne 327680 2 1 (cst 1 0) 256 14 [18, 15, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6] A1_t A1_x A1_p A1 = true := by decide +kernel

theorem A1_pos {a : ℝ} (h : a = (1 / 2 : ℝ)) : ModePos ((5 : ℕ) / (411 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 1) (pipeNums_of_ok A1_n (by norm_num) (by norm_num) (by norm_num)) A1_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L628
