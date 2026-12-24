-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 4, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m4i0 : Form :=
  .cons 0 0 (cons 0 40145 (cons 0 0 (cons 116201 0 (cons 0 0 (cons 0 51984 (cons 0 0 (cons 0 16634 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 380588 0 (cons 0 0 (cons 0 1931817 (cons 0 0 (cons 3543964 0 (cons 0 0 (cons 0 1917540 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 1603962 0 (cons 0 0 (cons 0 6995803 (cons 0 0 (cons 8693812 0 (cons 0 0 (cons 0 3301228 nil)))))))) <|
  .cons 0 4 (cons 0 68078 (cons 0 0 (cons 189368 0 (cons 0 0 (cons 0 294182 (cons 0 0 (cons 156100 0 nil))))))) <|
  .cons 0 5 (cons 1430 0 (cons 0 0 (cons 0 3323 (cons 0 0 (cons 0 7882 (cons 0 0 (cons 9842 0 nil))))))) <|
  .cons 1 1 (cons 0 40145 (cons 0 0 (cons 116201 0 (cons 0 0 (cons 0 51984 (cons 0 0 (cons 0 16634 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 1603962 (cons 0 0 (cons 6995803 0 (cons 0 0 (cons 0 8693812 (cons 0 0 (cons 3301228 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 380588 0 (cons 0 0 (cons 0 1931817 (cons 0 0 (cons 3543964 0 (cons 0 0 (cons 0 1917540 nil)))))))) <|
  .cons 1 4 (cons 0 1430 (cons 0 0 (cons 3323 0 (cons 0 0 (cons 7882 0 (cons 0 0 (cons 0 9842 nil))))))) <|
  .cons 1 5 (cons 0 68078 (cons 0 0 (cons 189368 0 (cons 0 0 (cons 0 294182 (cons 0 0 (cons 156100 0 nil))))))) <|
  .cons 2 2 (cons 0 317788 (cons 0 0 (cons 0 5392673 (cons 0 0 (cons 13530625 0 (cons 0 0 (cons 0 5993909 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 110690 0 (cons 0 0 (cons 0 134382 (cons 0 0 (cons 0 889557 (cons 0 0 (cons 816063 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 355602 0 (cons 0 0 (cons 0 1630611 (cons 0 0 (cons 2299523 0 (cons 0 0 (cons 0 1008305 nil)))))))) <|
  .cons 3 3 (cons 0 317788 (cons 0 0 (cons 0 5392673 (cons 0 0 (cons 13530625 0 (cons 0 0 (cons 0 5993909 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 355602 (cons 0 0 (cons 1630611 0 (cons 0 0 (cons 0 2299523 (cons 0 0 (cons 1008305 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 110690 0 (cons 0 0 (cons 0 134382 (cons 0 0 (cons 0 889557 (cons 0 0 (cons 816063 0 nil)))))))) <|
  .cons 4 4 (cons 0 45331 (cons 0 0 (cons 32672 0 (cons 0 0 (cons 154105 0 (cons 0 0 (cons 0 104546 nil))))))) <|
  .cons 5 5 (cons 0 45331 (cons 0 0 (cons 32672 0 (cons 0 0 (cons 154105 0 (cons 0 0 (cons 0 104546 nil))))))) <|
  .nil

noncomputable def m4i0_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m4i0_x : Row := (cons 3387392 0 nil)
noncomputable def m4i0_p : Row := (cons 52928 0 nil)

theorem m4i0_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m4i0_t m4i0_x m4i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m4i0_1 : checkHigh 320 8 4 0 (cst 0 256) 256 14 [45, 37, 22, 18, 20, 22, 18, 15, 12, 13, 14, 11, 9] m4i0_t m4i0_x m4i0_p m4i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m4i0_2 : checkHigh 320 8 4 32 (cst 768 0) 256 14 [45, 37, 30, 33, 27, 16, 18, 15, 12, 12, 11] m4i0_t m4i0_x m4i0_p m4i0 = true := by decide +kernel

theorem m4i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((4 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m4i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m4i0_1 m4i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
