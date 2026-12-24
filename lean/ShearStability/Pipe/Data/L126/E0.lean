-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# One wavevector, E0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L126

open ShearStability.Tube Row

noncomputable def E0 : Form :=
  .cons 0 0 (cons 15276510 0 (cons 0 0 (cons 70142847 0 (cons 0 0 (cons 0 89562418 (cons 0 0 (cons 58783119 0 nil))))))) <|
  .cons 0 3 (cons 6405328 0 (cons 0 0 (cons 0 35390820 (cons 0 0 (cons 36620522 0 (cons 0 0 (cons 0 7922370 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 25719676 (cons 0 0 (cons 9760441 0 (cons 0 0 (cons 0 6217968 (cons 0 0 (cons 0 5316155 nil)))))))) <|
  .cons 1 1 (cons 15276510 0 (cons 0 0 (cons 70142847 0 (cons 0 0 (cons 0 89562418 (cons 0 0 (cons 58783119 0 nil))))))) <|
  .cons 1 2 (cons 0 6405328 (cons 0 0 (cons 35390820 0 (cons 0 0 (cons 0 36620522 (cons 0 0 (cons 7922370 0 nil))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 25719676 (cons 0 0 (cons 9760441 0 (cons 0 0 (cons 0 6217968 (cons 0 0 (cons 0 5316155 nil)))))))) <|
  .cons 2 2 (cons 0 372936 (cons 0 0 (cons 1569331 0 (cons 0 0 (cons 740758 0 (cons 0 0 (cons 0 260410 nil))))))) <|
  .cons 2 5 (cons 0 0 (cons 1612504 0 (cons 0 0 (cons 0 3831024 (cons 0 0 (cons 2550354 0 (cons 0 0 (cons 50061 0 nil)))))))) <|
  .cons 3 3 (cons 0 372936 (cons 0 0 (cons 1569331 0 (cons 0 0 (cons 740758 0 (cons 0 0 (cons 0 260410 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 1612504 (cons 0 0 (cons 3831024 0 (cons 0 0 (cons 0 2550354 (cons 0 0 (cons 0 50061 nil)))))))) <|
  .cons 4 4 (cons 0 1313138 (cons 0 0 (cons 8525880 0 (cons 0 0 (cons 0 3496002 (cons 0 0 (cons 1707940 0 nil))))))) <|
  .cons 5 5 (cons 0 1313138 (cons 0 0 (cons 8525880 0 (cons 0 0 (cons 0 3496002 (cons 0 0 (cons 1707940 0 nil))))))) <|
  .nil

noncomputable def E0_t : Row := (cons 0 0 (cons 0 173015040 nil))
noncomputable def E0_x : Row := nil
noncomputable def E0_p : Row := nil

theorem E0_n : numsOk 1048576 1 2 165 (2 ^ 21) tB nil nil E0_t E0_x E0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem E0_1 : checkOne 1048576 1 0 (cst 0 0) 256 14 [13, 10, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 6, 6, 6, 4, 4, 4, 4, 4, 4] E0_t E0_x E0_p E0 = true := by decide +kernel

theorem E0_pos {a : ℝ} (h : a = (0 : ℝ)) : ModePos ((2 : ℕ) / (165 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 0) (pipeNums_of_ok E0_n (by norm_num) (by norm_num) (by norm_num)) E0_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L126
