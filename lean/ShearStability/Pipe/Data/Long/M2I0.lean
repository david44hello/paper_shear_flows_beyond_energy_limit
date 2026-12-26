-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 2, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m2i0 : Form :=
  .cons 0 0 (cons 0 56042 (cons 0 0 (cons 270615 0 (cons 0 0 (cons 0 342192 (cons 0 0 (cons 183909 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 21154 0 (cons 0 0 (cons 0 228100 (cons 0 0 (cons 704098 0 (cons 0 0 (cons 0 431582 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 912314 0 (cons 0 0 (cons 0 6140113 (cons 0 0 (cons 7257298 0 (cons 0 0 (cons 0 2005338 nil)))))))) <|
  .cons 0 4 (cons 0 72028 (cons 0 0 (cons 218986 0 (cons 0 0 (cons 0 222882 (cons 0 0 (cons 20353 0 nil))))))) <|
  .cons 0 5 (cons 0 433 (cons 0 0 (cons 10114 0 (cons 0 0 (cons 0 40398 (cons 0 0 (cons 30230 0 nil))))))) <|
  .cons 1 1 (cons 0 56042 (cons 0 0 (cons 270615 0 (cons 0 0 (cons 0 342192 (cons 0 0 (cons 183909 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 912314 (cons 0 0 (cons 6140113 0 (cons 0 0 (cons 0 7257298 (cons 0 0 (cons 2005338 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 21154 0 (cons 0 0 (cons 0 228100 (cons 0 0 (cons 704098 0 (cons 0 0 (cons 0 431582 nil)))))))) <|
  .cons 1 4 (cons 433 0 (cons 0 0 (cons 0 10114 (cons 0 0 (cons 40398 0 (cons 0 0 (cons 0 30230 nil))))))) <|
  .cons 1 5 (cons 0 72028 (cons 0 0 (cons 218986 0 (cons 0 0 (cons 0 222882 (cons 0 0 (cons 20353 0 nil))))))) <|
  .cons 2 2 (cons 0 1917722 (cons 0 0 (cons 3789188 0 (cons 0 0 (cons 1327323 0 (cons 0 0 (cons 0 903836 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 8483 (cons 0 0 (cons 66985 0 (cons 0 0 (cons 0 347388 (cons 0 0 (cons 246547 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 406828 (cons 0 0 (cons 145837 0 (cons 0 0 (cons 406194 0 (cons 0 0 (cons 0 90973 nil)))))))) <|
  .cons 3 3 (cons 0 1917722 (cons 0 0 (cons 3789188 0 (cons 0 0 (cons 1327323 0 (cons 0 0 (cons 0 903836 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 406828 0 (cons 0 0 (cons 0 145837 (cons 0 0 (cons 0 406194 (cons 0 0 (cons 90973 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 8483 (cons 0 0 (cons 66985 0 (cons 0 0 (cons 0 347388 (cons 0 0 (cons 246547 0 nil)))))))) <|
  .cons 4 4 (cons 0 56650 (cons 0 0 (cons 147045 0 (cons 0 0 (cons 0 56380 (cons 0 0 (cons 18845 0 nil))))))) <|
  .cons 5 5 (cons 0 56650 (cons 0 0 (cons 147045 0 (cons 0 0 (cons 0 56380 (cons 0 0 (cons 18845 0 nil))))))) <|
  .nil

noncomputable def m2i0_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m2i0_x : Row := (cons 3387392 0 nil)
noncomputable def m2i0_p : Row := (cons 52928 0 nil)

theorem m2i0_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m2i0_t m2i0_x m2i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i0_1 : checkHigh 320 8 2 0 (cst 0 4) 256 14 [9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 5, 2] m2i0_t m2i0_x m2i0_p m2i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i0_2 : checkHigh 320 8 2 4 (cst 12 0) 256 14 [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 13, 14, 11, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 3, 2] m2i0_t m2i0_x m2i0_p m2i0 = true := by decide +kernel

theorem m2i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (1 / 2 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 2) (pipeNums_of_ok m2i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i0_1 m2i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
