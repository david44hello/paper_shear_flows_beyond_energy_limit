-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L503.Profile

/-!
# One wavevector, A1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L503

open ShearStability.Tube Row

noncomputable def A1 : Form :=
  .cons 0 0 (cons 4181070 0 (cons 0 0 (cons 12604849 0 (cons 0 0 (cons 0 3982821 (cons 0 0 (cons 7939 0 nil))))))) <|
  .cons 0 2 (cons 2739871 0 (cons 0 0 (cons 22031043 0 (cons 0 0 (cons 24110357 0 (cons 0 0 (cons 0 15669557 nil))))))) <|
  .cons 0 3 (cons 15194598 0 (cons 0 0 (cons 0 84659759 (cons 0 0 (cons 99331768 0 (cons 0 0 (cons 0 31337636 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 4512477 (cons 0 0 (cons 0 5257250 (cons 0 0 (cons 4134015 0 (cons 0 0 (cons 0 849310 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 356634 0 (cons 0 0 (cons 0 3023376 (cons 0 0 (cons 3635778 0 (cons 0 0 (cons 0 1137089 nil)))))))) <|
  .cons 1 1 (cons 4181070 0 (cons 0 0 (cons 12604849 0 (cons 0 0 (cons 0 3982821 (cons 0 0 (cons 7939 0 nil))))))) <|
  .cons 1 2 (cons 0 15194598 (cons 0 0 (cons 84659759 0 (cons 0 0 (cons 0 99331768 (cons 0 0 (cons 31337636 0 nil))))))) <|
  .cons 1 3 (cons 2739871 0 (cons 0 0 (cons 22031043 0 (cons 0 0 (cons 24110357 0 (cons 0 0 (cons 0 15669557 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 356634 (cons 0 0 (cons 3023376 0 (cons 0 0 (cons 0 3635778 (cons 0 0 (cons 1137089 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 4512477 (cons 0 0 (cons 0 5257250 (cons 0 0 (cons 4134015 0 (cons 0 0 (cons 0 849310 nil)))))))) <|
  .cons 2 2 (cons 0 6876887 (cons 0 0 (cons 48490627 0 (cons 0 0 (cons 28090110 0 (cons 0 0 (cons 0 14507789 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 510584 0 (cons 0 0 (cons 0 16836544 (cons 0 0 (cons 7490665 0 (cons 0 0 (cons 0 271060 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 735993 0 (cons 0 0 (cons 0 1752495 (cons 0 0 (cons 1266853 0 (cons 0 0 (cons 373379 0 nil)))))))) <|
  .cons 3 3 (cons 0 6876887 (cons 0 0 (cons 48490627 0 (cons 0 0 (cons 28090110 0 (cons 0 0 (cons 0 14507789 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 735993 (cons 0 0 (cons 1752495 0 (cons 0 0 (cons 0 1266853 (cons 0 0 (cons 0 373379 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 510584 0 (cons 0 0 (cons 0 16836544 (cons 0 0 (cons 7490665 0 (cons 0 0 (cons 0 271060 nil)))))))) <|
  .cons 4 4 (cons 0 524182 (cons 0 0 (cons 2950817 0 (cons 0 0 (cons 0 1319761 (cons 0 0 (cons 306722 0 nil))))))) <|
  .cons 5 5 (cons 0 524182 (cons 0 0 (cons 2950817 0 (cons 0 0 (cons 0 1319761 (cons 0 0 (cons 306722 0 nil))))))) <|
  .nil

noncomputable def A1_t : Row := (cons 0 0 (cons 0 415351640 (cons 0 0 (cons 0 43151536 (cons 0 0 (cons 27968832 0 nil))))))
noncomputable def A1_x : Row := (cons 3212992 0 nil)
noncomputable def A1_p : Row := (cons 50203 0 nil)

theorem A1_n : numsOk 5120 8 10 823 (2 ^ 24) F.tA F.xA F.xA A1_t A1_x A1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A1_1 : checkOne 5120 8 5 (cst 25 0) 256 14 [13, 14, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 3, 2] A1_t A1_x A1_p A1 = true := by decide +kernel

theorem A1_pos {a : ℝ} (h : a = (5 / 8 : ℝ)) : ModePos ((10 : ℕ) / (823 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 5) (pipeNums_of_ok A1_n (by norm_num) (by norm_num) (by norm_num)) A1_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L503
