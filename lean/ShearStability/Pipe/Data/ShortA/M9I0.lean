-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 9, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m9i0 : Form :=
  .cons 0 0 (cons 0 1758186 (cons 0 0 (cons 2609076 0 (cons 0 0 (cons 1207873 0 (cons 0 0 (cons 0 1780028 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 23911635 0 (cons 0 0 (cons 0 86581612 (cons 0 0 (cons 113338378 0 (cons 0 0 (cons 0 47170820 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 19614835 0 (cons 0 0 (cons 0 60125879 (cons 0 0 (cons 50735625 0 (cons 0 0 (cons 0 10192342 nil)))))))) <|
  .cons 0 4 (cons 0 9027383 (cons 0 0 (cons 28019218 0 (cons 0 0 (cons 0 34510793 (cons 0 0 (cons 13972443 0 nil))))))) <|
  .cons 0 5 (cons 3444 0 (cons 0 0 (cons 5357 0 (cons 0 0 (cons 0 120419 (cons 0 0 (cons 113406 0 nil))))))) <|
  .cons 1 1 (cons 0 1758186 (cons 0 0 (cons 2609076 0 (cons 0 0 (cons 1207873 0 (cons 0 0 (cons 0 1780028 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 19614835 (cons 0 0 (cons 60125879 0 (cons 0 0 (cons 0 50735625 (cons 0 0 (cons 10192342 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 23911635 0 (cons 0 0 (cons 0 86581612 (cons 0 0 (cons 113338378 0 (cons 0 0 (cons 0 47170820 nil)))))))) <|
  .cons 1 4 (cons 0 3444 (cons 0 0 (cons 0 5357 (cons 0 0 (cons 120419 0 (cons 0 0 (cons 0 113406 nil))))))) <|
  .cons 1 5 (cons 0 9027383 (cons 0 0 (cons 28019218 0 (cons 0 0 (cons 0 34510793 (cons 0 0 (cons 13972443 0 nil))))))) <|
  .cons 2 2 (cons 0 34491308 (cons 0 0 (cons 5304797 0 (cons 0 0 (cons 0 217300445 (cons 0 0 (cons 356950562 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 15216903 0 (cons 0 0 (cons 0 67630184 (cons 0 0 (cons 84741273 0 (cons 0 0 (cons 0 41762733 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 7327487 (cons 0 0 (cons 107562838 0 (cons 0 0 (cons 0 193688474 (cons 0 0 (cons 93569027 0 nil)))))))) <|
  .cons 3 3 (cons 0 34491308 (cons 0 0 (cons 5304797 0 (cons 0 0 (cons 0 217300445 (cons 0 0 (cons 356950562 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 7327487 0 (cons 0 0 (cons 0 107562838 (cons 0 0 (cons 193688474 0 (cons 0 0 (cons 0 93569027 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 15216903 0 (cons 0 0 (cons 0 67630184 (cons 0 0 (cons 84741273 0 (cons 0 0 (cons 0 41762733 nil)))))))) <|
  .cons 4 4 (cons 0 2736706 (cons 0 0 (cons 1386822 0 (cons 0 0 (cons 4080901 0 (cons 0 0 (cons 1070500 0 nil))))))) <|
  .cons 5 5 (cons 0 2736706 (cons 0 0 (cons 1386822 0 (cons 0 0 (cons 4080901 0 (cons 0 0 (cons 1070500 0 nil))))))) <|
  .nil

noncomputable def m9i0_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m9i0_x : Row := (cons 70789824 0 nil)
noncomputable def m9i0_p : Row := (cons 1106091 0 nil)

theorem m9i0_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m9i0_t m9i0_x m9i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m9i0_1 : checkHigh 20480 8 9 0 (cst 0 256) 256 14 [81, 50, 31, 25, 20, 12, 13, 9, 8, 5, 2] m9i0_t m9i0_x m9i0_p m9i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m9i0_2 : checkHigh 20480 8 9 32 (cst 768 0) 256 14 [81, 50, 31, 25, 20, 12, 9, 9, 9, 7, 3] m9i0_t m9i0_x m9i0_p m9i0 = true := by decide +kernel

theorem m9i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((9 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m9i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m9i0_1 m9i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
