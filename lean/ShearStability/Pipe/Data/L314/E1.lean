-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L314.Profile

/-!
# One wavevector, E1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L314

open ShearStability.Tube Row

noncomputable def E1 : Form :=
  .cons 0 0 (cons 15427797 0 (cons 0 0 (cons 19465386 0 (cons 0 0 (cons 25020196 0 (cons 0 0 (cons 0 26110676 nil))))))) <|
  .cons 0 2 (cons 1973981 0 (cons 0 0 (cons 13109050 0 (cons 0 0 (cons 11784788 0 (cons 0 0 (cons 0 9508056 nil))))))) <|
  .cons 0 3 (cons 8017492 0 (cons 0 0 (cons 0 48445933 (cons 0 0 (cons 65684144 0 (cons 0 0 (cons 0 25730190 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 11592059 (cons 0 0 (cons 0 18419164 (cons 0 0 (cons 8899263 0 (cons 0 0 (cons 4091004 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 655161 (cons 0 0 (cons 0 12015968 (cons 0 0 (cons 24837557 0 (cons 0 0 (cons 0 12762681 nil)))))))) <|
  .cons 1 1 (cons 15427797 0 (cons 0 0 (cons 19465386 0 (cons 0 0 (cons 25020196 0 (cons 0 0 (cons 0 26110676 nil))))))) <|
  .cons 1 2 (cons 0 8017492 (cons 0 0 (cons 48445933 0 (cons 0 0 (cons 0 65684144 (cons 0 0 (cons 25730190 0 nil))))))) <|
  .cons 1 3 (cons 1973981 0 (cons 0 0 (cons 13109050 0 (cons 0 0 (cons 11784788 0 (cons 0 0 (cons 0 9508056 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 655161 0 (cons 0 0 (cons 12015968 0 (cons 0 0 (cons 0 24837557 (cons 0 0 (cons 12762681 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 11592059 (cons 0 0 (cons 0 18419164 (cons 0 0 (cons 8899263 0 (cons 0 0 (cons 4091004 0 nil)))))))) <|
  .cons 2 2 (cons 0 290136 (cons 0 0 (cons 3433915 0 (cons 0 0 (cons 1707333 0 (cons 0 0 (cons 0 452107 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 163401 0 (cons 0 0 (cons 0 8878857 (cons 0 0 (cons 2695125 0 (cons 0 0 (cons 1165648 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 1054718 (cons 0 0 (cons 2805503 0 (cons 0 0 (cons 0 220298 (cons 0 0 (cons 0 1215740 nil)))))))) <|
  .cons 3 3 (cons 0 290136 (cons 0 0 (cons 3433915 0 (cons 0 0 (cons 1707333 0 (cons 0 0 (cons 0 452107 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 1054718 0 (cons 0 0 (cons 0 2805503 (cons 0 0 (cons 220298 0 (cons 0 0 (cons 1215740 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 163401 0 (cons 0 0 (cons 0 8878857 (cons 0 0 (cons 2695125 0 (cons 0 0 (cons 1165648 0 nil)))))))) <|
  .cons 4 4 (cons 0 1947087 (cons 0 0 (cons 8972480 0 (cons 0 0 (cons 0 2213923 (cons 0 0 (cons 0 373001 nil))))))) <|
  .cons 5 5 (cons 0 1947087 (cons 0 0 (cons 8972480 0 (cons 0 0 (cons 0 2213923 (cons 0 0 (cons 0 373001 nil))))))) <|
  .nil

noncomputable def E1_t : Row := (cons 0 0 (cons 0 213385216 nil))
noncomputable def E1_x : Row := nil
noncomputable def E1_p : Row := nil

theorem E1_n : numsOk 1310720 1 5 407 (2 ^ 21) tB nil nil E1_t E1_x E1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem E1_1 : checkOne 1310720 1 1 (cst 1 0) 256 14 [9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] E1_t E1_x E1_p E1 = true := by decide +kernel

theorem E1_pos {a : ℝ} (h : a = (1 : ℝ)) : ModePos ((5 : ℕ) / (407 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 1) (pipeNums_of_ok E1_n (by norm_num) (by norm_num) (by norm_num)) E1_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L314
