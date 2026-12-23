-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 9, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m9i1 : Form :=
  .cons 0 0 (cons 0 22085 (cons 0 0 (cons 11732 0 (cons 0 0 (cons 66032 0 (cons 0 0 (cons 0 53896 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1379110 0 (cons 0 0 (cons 0 5315093 (cons 0 0 (cons 7305287 0 (cons 0 0 (cons 0 3299552 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 226910 0 (cons 0 0 (cons 0 736189 (cons 0 0 (cons 687284 0 (cons 0 0 (cons 0 177813 nil)))))))) <|
  .cons 0 4 (cons 0 140388 (cons 0 0 (cons 445066 0 (cons 0 0 (cons 0 564319 (cons 0 0 (cons 249720 0 nil))))))) <|
  .cons 0 5 (cons 656 0 (cons 0 0 (cons 0 4624 (cons 0 0 (cons 4977 0 (cons 0 0 (cons 0 983 nil))))))) <|
  .cons 1 1 (cons 0 22085 (cons 0 0 (cons 11732 0 (cons 0 0 (cons 66032 0 (cons 0 0 (cons 0 53896 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 226910 (cons 0 0 (cons 736189 0 (cons 0 0 (cons 0 687284 (cons 0 0 (cons 177813 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1379110 0 (cons 0 0 (cons 0 5315093 (cons 0 0 (cons 7305287 0 (cons 0 0 (cons 0 3299552 nil)))))))) <|
  .cons 1 4 (cons 0 656 (cons 0 0 (cons 4624 0 (cons 0 0 (cons 0 4977 (cons 0 0 (cons 983 0 nil))))))) <|
  .cons 1 5 (cons 0 140388 (cons 0 0 (cons 445066 0 (cons 0 0 (cons 0 564319 (cons 0 0 (cons 249720 0 nil))))))) <|
  .cons 2 2 (cons 0 462110 (cons 0 0 (cons 0 1112822 (cons 0 0 (cons 627732 0 (cons 0 0 (cons 3221862 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 361792 0 (cons 0 0 (cons 0 654960 (cons 0 0 (cons 0 621792 (cons 0 0 (cons 719257 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 65044 (cons 0 0 (cons 1255903 0 (cons 0 0 (cons 0 2268397 (cons 0 0 (cons 1078816 0 nil)))))))) <|
  .cons 3 3 (cons 0 462110 (cons 0 0 (cons 0 1112822 (cons 0 0 (cons 627732 0 (cons 0 0 (cons 3221862 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 65044 0 (cons 0 0 (cons 0 1255903 (cons 0 0 (cons 2268397 0 (cons 0 0 (cons 0 1078816 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 361792 0 (cons 0 0 (cons 0 654960 (cons 0 0 (cons 0 621792 (cons 0 0 (cons 719257 0 nil)))))))) <|
  .cons 4 4 (cons 0 40447 (cons 0 0 (cons 29172 0 (cons 0 0 (cons 27821 0 (cons 0 0 (cons 23361 0 nil))))))) <|
  .cons 5 5 (cons 0 40447 (cons 0 0 (cons 29172 0 (cons 0 0 (cons 27821 0 (cons 0 0 (cons 23361 0 nil))))))) <|
  .nil

noncomputable def m9i1_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m9i1_x : Row := (cons 3387392 0 nil)
noncomputable def m9i1_p : Row := (cons 52928 0 nil)

theorem m9i1_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m9i1_t m9i1_x m9i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m9i1_1 : checkHigh 320 8 9 32 (cst 448 0) 256 14 [81, 50, 31, 25, 15, 12, 9, 9, 9, 8, 5, 2] m9i1_t m9i1_x m9i1_p m9i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m9i1_2 : checkHigh 320 8 9 80 (cst 5824 0) 256 14 [81, 50, 31, 25, 20, 12, 9, 9, 6, 6, 5, 2] m9i1_t m9i1_x m9i1_p m9i1 = true := by decide +kernel

theorem m9i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((9 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m9i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m9i1_1 m9i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
