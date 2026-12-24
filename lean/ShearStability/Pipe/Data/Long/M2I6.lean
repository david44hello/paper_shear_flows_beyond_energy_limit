-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 2, interval 6
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m2i6 : Form :=
  .cons 0 0 (cons 0 14838 (cons 0 0 (cons 3735 0 (cons 0 0 (cons 59374 0 (cons 0 0 (cons 0 43599 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1314381 0 (cons 0 0 (cons 0 4234167 (cons 0 0 (cons 5479712 0 (cons 0 0 (cons 0 2339861 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 182532 0 (cons 0 0 (cons 0 699616 (cons 0 0 (cons 763576 0 (cons 0 0 (cons 0 246428 nil)))))))) <|
  .cons 0 4 (cons 0 46196 (cons 0 0 (cons 138437 0 (cons 0 0 (cons 0 158808 (cons 0 0 (cons 60728 0 nil))))))) <|
  .cons 0 5 (cons 117 0 (cons 0 0 (cons 0 8339 (cons 0 0 (cons 14594 0 (cons 0 0 (cons 0 6333 nil))))))) <|
  .cons 1 1 (cons 0 14838 (cons 0 0 (cons 3735 0 (cons 0 0 (cons 59374 0 (cons 0 0 (cons 0 43599 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 182532 (cons 0 0 (cons 699616 0 (cons 0 0 (cons 0 763576 (cons 0 0 (cons 246428 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1314381 0 (cons 0 0 (cons 0 4234167 (cons 0 0 (cons 5479712 0 (cons 0 0 (cons 0 2339861 nil)))))))) <|
  .cons 1 4 (cons 0 117 (cons 0 0 (cons 8339 0 (cons 0 0 (cons 0 14594 (cons 0 0 (cons 6333 0 nil))))))) <|
  .cons 1 5 (cons 0 46196 (cons 0 0 (cons 138437 0 (cons 0 0 (cons 0 158808 (cons 0 0 (cons 60728 0 nil))))))) <|
  .cons 2 2 (cons 0 206047 (cons 0 0 (cons 0 1288301 (cons 0 0 (cons 3501707 0 (cons 0 0 (cons 2219067 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 856080 0 (cons 0 0 (cons 0 2869107 (cons 0 0 (cons 2992199 0 (cons 0 0 (cons 0 1117643 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 37049 0 (cons 0 0 (cons 333925 0 (cons 0 0 (cons 0 777824 (cons 0 0 (cons 407940 0 nil)))))))) <|
  .cons 3 3 (cons 0 206047 (cons 0 0 (cons 0 1288301 (cons 0 0 (cons 3501707 0 (cons 0 0 (cons 2219067 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 37049 (cons 0 0 (cons 0 333925 (cons 0 0 (cons 777824 0 (cons 0 0 (cons 0 407940 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 856080 0 (cons 0 0 (cons 0 2869107 (cons 0 0 (cons 2992199 0 (cons 0 0 (cons 0 1117643 nil)))))))) <|
  .cons 4 4 (cons 0 28506 (cons 0 0 (cons 153158 0 (cons 0 0 (cons 0 287787 (cons 0 0 (cons 190555 0 nil))))))) <|
  .cons 5 5 (cons 0 28506 (cons 0 0 (cons 153158 0 (cons 0 0 (cons 0 287787 (cons 0 0 (cons 190555 0 nil))))))) <|
  .nil

noncomputable def m2i6_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m2i6_x : Row := (cons 3387392 0 nil)
noncomputable def m2i6_p : Row := (cons 52928 0 nil)

theorem m2i6_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m2i6_t m2i6_x m2i6_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i6_1 : checkHigh 320 8 2 68 (cst 4588 0) 256 14 [33, 36, 40, 33, 27, 22, 13, 10, 11, 9, 9, 9, 4] m2i6_t m2i6_x m2i6_p m2i6 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i6_2 : checkHigh 320 8 2 80 (cst 6364 0) 256 14 [24, 27, 40, 33, 27, 30, 18, 15, 12, 9, 9, 6, 6] m2i6_t m2i6_x m2i6_p m2i6 = true := by decide +kernel

theorem m2i6_pos {a : ℝ} (h1 : (17 / 2 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 68) (H := 6) (pipeNums_of_ok m2i6_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i6_1 m2i6_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
