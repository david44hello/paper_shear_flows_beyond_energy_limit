-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 5, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m5i0 : Form :=
  .cons 0 0 (cons 0 31641 (cons 0 0 (cons 59708 0 (cons 0 0 (cons 32201 0 (cons 0 0 (cons 0 53253 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 419925 0 (cons 0 0 (cons 0 1934536 (cons 0 0 (cons 3339470 0 (cons 0 0 (cons 0 1749880 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 1012975 0 (cons 0 0 (cons 0 4061174 (cons 0 0 (cons 4726478 0 (cons 0 0 (cons 0 1677281 nil)))))))) <|
  .cons 0 4 (cons 0 81324 (cons 0 0 (cons 260670 0 (cons 0 0 (cons 0 428889 (cons 0 0 (cons 229255 0 nil))))))) <|
  .cons 0 5 (cons 697 0 (cons 0 0 (cons 416 0 (cons 0 0 (cons 0 9726 (cons 0 0 (cons 8690 0 nil))))))) <|
  .cons 1 1 (cons 0 31641 (cons 0 0 (cons 59708 0 (cons 0 0 (cons 32201 0 (cons 0 0 (cons 0 53253 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 1012975 (cons 0 0 (cons 4061174 0 (cons 0 0 (cons 0 4726478 (cons 0 0 (cons 1677281 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 419925 0 (cons 0 0 (cons 0 1934536 (cons 0 0 (cons 3339470 0 (cons 0 0 (cons 0 1749880 nil)))))))) <|
  .cons 1 4 (cons 0 697 (cons 0 0 (cons 0 416 (cons 0 0 (cons 9726 0 (cons 0 0 (cons 0 8690 nil))))))) <|
  .cons 1 5 (cons 0 81324 (cons 0 0 (cons 260670 0 (cons 0 0 (cons 0 428889 (cons 0 0 (cons 229255 0 nil))))))) <|
  .cons 2 2 (cons 0 411291 (cons 0 0 (cons 0 3803094 (cons 0 0 (cons 8924254 0 (cons 0 0 (cons 0 2920344 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 125010 0 (cons 0 0 (cons 0 124667 (cons 0 0 (cons 0 982756 (cons 0 0 (cons 866974 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 171212 0 (cons 0 0 (cons 110645 0 (cons 0 0 (cons 0 759235 (cons 0 0 (cons 485997 0 nil)))))))) <|
  .cons 3 3 (cons 0 411291 (cons 0 0 (cons 0 3803094 (cons 0 0 (cons 8924254 0 (cons 0 0 (cons 0 2920344 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 171212 (cons 0 0 (cons 0 110645 (cons 0 0 (cons 759235 0 (cons 0 0 (cons 0 485997 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 125010 0 (cons 0 0 (cons 0 124667 (cons 0 0 (cons 0 982756 (cons 0 0 (cons 866974 0 nil)))))))) <|
  .cons 4 4 (cons 0 40969 (cons 0 0 (cons 0 1867 (cons 0 0 (cons 217186 0 (cons 0 0 (cons 0 132587 nil))))))) <|
  .cons 5 5 (cons 0 40969 (cons 0 0 (cons 0 1867 (cons 0 0 (cons 217186 0 (cons 0 0 (cons 0 132587 nil))))))) <|
  .nil

noncomputable def m5i0_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m5i0_x : Row := (cons 3387392 0 nil)
noncomputable def m5i0_p : Row := (cons 52928 0 nil)

theorem m5i0_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m5i0_t m5i0_x m5i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m5i0_1 : checkHigh 320 8 5 0 (cst 0 256) 256 14 [60, 37, 30, 24, 20, 16, 13, 14, 15, 11, 9, 7] m5i0_t m5i0_x m5i0_p m5i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m5i0_2 : checkHigh 320 8 5 32 (cst 768 0) 256 14 [60, 37, 30, 24, 27, 16, 13, 14, 11, 12, 9, 3] m5i0_t m5i0_x m5i0_p m5i0 = true := by decide +kernel

theorem m5i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((5 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m5i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m5i0_1 m5i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
