-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# One wavevector, E3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def E3 : Form :=
  .cons 0 0 (cons 2343237 0 (cons 0 0 (cons 6835175 0 (cons 0 0 (cons 0 3112779 (cons 0 0 (cons 0 958695 nil))))))) <|
  .cons 0 2 (cons 922540 0 (cons 0 0 (cons 9162978 0 (cons 0 0 (cons 0 2215303 (cons 0 0 (cons 95828 0 nil))))))) <|
  .cons 0 3 (cons 3314381 0 (cons 0 0 (cons 0 20394182 (cons 0 0 (cons 29718244 0 (cons 0 0 (cons 0 12845588 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 2379042 (cons 0 0 (cons 0 1319302 (cons 0 0 (cons 0 638070 (cons 0 0 (cons 1803062 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 776339 (cons 0 0 (cons 0 1016914 (cons 0 0 (cons 5460830 0 (cons 0 0 (cons 0 3865231 nil)))))))) <|
  .cons 1 1 (cons 2343237 0 (cons 0 0 (cons 6835175 0 (cons 0 0 (cons 0 3112779 (cons 0 0 (cons 0 958695 nil))))))) <|
  .cons 1 2 (cons 0 3314381 (cons 0 0 (cons 20394182 0 (cons 0 0 (cons 0 29718244 (cons 0 0 (cons 12845588 0 nil))))))) <|
  .cons 1 3 (cons 922540 0 (cons 0 0 (cons 9162978 0 (cons 0 0 (cons 0 2215303 (cons 0 0 (cons 95828 0 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 776339 0 (cons 0 0 (cons 1016914 0 (cons 0 0 (cons 0 5460830 (cons 0 0 (cons 3865231 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 2379042 (cons 0 0 (cons 0 1319302 (cons 0 0 (cons 0 638070 (cons 0 0 (cons 1803062 0 nil)))))))) <|
  .cons 2 2 (cons 0 335871 (cons 0 0 (cons 4718934 0 (cons 0 0 (cons 0 90532 (cons 0 0 (cons 1059796 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 88959 (cons 0 0 (cons 0 2721445 (cons 0 0 (cons 0 993407 (cons 0 0 (cons 1553401 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 769318 (cons 0 0 (cons 2710141 0 (cons 0 0 (cons 0 691823 (cons 0 0 (cons 0 1185598 nil)))))))) <|
  .cons 3 3 (cons 0 335871 (cons 0 0 (cons 4718934 0 (cons 0 0 (cons 0 90532 (cons 0 0 (cons 1059796 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 769318 0 (cons 0 0 (cons 0 2710141 (cons 0 0 (cons 691823 0 (cons 0 0 (cons 1185598 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 88959 (cons 0 0 (cons 0 2721445 (cons 0 0 (cons 0 993407 (cons 0 0 (cons 1553401 0 nil)))))))) <|
  .cons 4 4 (cons 0 433508 (cons 0 0 (cons 1440154 0 (cons 0 0 (cons 332010 0 (cons 0 0 (cons 0 478763 nil))))))) <|
  .cons 5 5 (cons 0 433508 (cons 0 0 (cons 1440154 0 (cons 0 0 (cons 332010 0 (cons 0 0 (cons 0 478763 nil))))))) <|
  .nil

noncomputable def E3_t : Row := (cons 0 0 (cons 0 106692608 nil))
noncomputable def E3_x : Row := nil
noncomputable def E3_p : Row := nil

theorem E3_n : numsOk 81920 2 5 407 (2 ^ 21) tB nil nil E3_t E3_x E3_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem E3_1 : checkOne 81920 2 3 (cst 9 0) 256 14 [18, 15, 16, 13, 14, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6] E3_t E3_x E3_p E3 = true := by decide +kernel

theorem E3_pos {a : ℝ} (h : a = (3 / 2 : ℝ)) : ModePos ((5 : ℕ) / (407 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 3) (pipeNums_of_ok E3_n (by norm_num) (by norm_num) (by norm_num)) E3_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L628
