-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 2, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m2i1 : Form :=
  .cons 0 0 (cons 0 59936 (cons 0 0 (cons 392082 0 (cons 0 0 (cons 0 588491 (cons 0 0 (cons 334588 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 211264 0 (cons 0 0 (cons 0 545294 (cons 0 0 (cons 1045917 0 (cons 0 0 (cons 0 453109 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 1781249 0 (cons 0 0 (cons 0 8416113 (cons 0 0 (cons 9338454 0 (cons 0 0 (cons 0 2674797 nil)))))))) <|
  .cons 0 4 (cons 0 80045 (cons 0 0 (cons 127110 0 (cons 0 0 (cons 0 21377 (cons 0 0 (cons 0 103110 nil))))))) <|
  .cons 0 5 (cons 0 163 (cons 0 0 (cons 20051 0 (cons 0 0 (cons 0 87635 (cons 0 0 (cons 66283 0 nil))))))) <|
  .cons 1 1 (cons 0 59936 (cons 0 0 (cons 392082 0 (cons 0 0 (cons 0 588491 (cons 0 0 (cons 334588 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 1781249 (cons 0 0 (cons 8416113 0 (cons 0 0 (cons 0 9338454 (cons 0 0 (cons 2674797 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 211264 0 (cons 0 0 (cons 0 545294 (cons 0 0 (cons 1045917 0 (cons 0 0 (cons 0 453109 nil)))))))) <|
  .cons 1 4 (cons 163 0 (cons 0 0 (cons 0 20051 (cons 0 0 (cons 87635 0 (cons 0 0 (cons 0 66283 nil))))))) <|
  .cons 1 5 (cons 0 80045 (cons 0 0 (cons 127110 0 (cons 0 0 (cons 0 21377 (cons 0 0 (cons 0 103110 nil))))))) <|
  .cons 2 2 (cons 196066 0 (cons 0 0 (cons 0 3382128 (cons 0 0 (cons 9888404 0 (cons 0 0 (cons 0 4228367 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 53885 0 (cons 0 0 (cons 0 236618 (cons 0 0 (cons 0 226569 (cons 0 0 (cons 260418 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 236441 0 (cons 0 0 (cons 0 1549081 (cons 0 0 (cons 1909882 0 (cons 0 0 (cons 0 541088 nil)))))))) <|
  .cons 3 3 (cons 196066 0 (cons 0 0 (cons 0 3382128 (cons 0 0 (cons 9888404 0 (cons 0 0 (cons 0 4228367 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 236441 (cons 0 0 (cons 1549081 0 (cons 0 0 (cons 0 1909882 (cons 0 0 (cons 541088 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 53885 0 (cons 0 0 (cons 0 236618 (cons 0 0 (cons 0 226569 (cons 0 0 (cons 260418 0 nil)))))))) <|
  .cons 4 4 (cons 0 60788 (cons 0 0 (cons 202263 0 (cons 0 0 (cons 0 154919 (cons 0 0 (cons 71395 0 nil))))))) <|
  .cons 5 5 (cons 0 60788 (cons 0 0 (cons 202263 0 (cons 0 0 (cons 0 154919 (cons 0 0 (cons 71395 0 nil))))))) <|
  .nil

noncomputable def m2i1_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m2i1_x : Row := (cons 3387392 0 nil)
noncomputable def m2i1_p : Row := (cons 52928 0 nil)

theorem m2i1_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m2i1_t m2i1_x m2i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i1_1 : checkHigh 320 8 2 4 (cst 12 0) 256 14 [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 2] m2i1_t m2i1_x m2i1_p m2i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i1_2 : checkHigh 320 8 2 8 (cst 60 0) 256 14 [6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 9, 9, 13, 14, 15, 12, 9, 9, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 1] m2i1_t m2i1_x m2i1_p m2i1 = true := by decide +kernel

theorem m2i1_pos {a : ℝ} (h1 : (1 / 2 : ℝ) ≤ a) (h2 : a ≤ (1 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 4) (H := 2) (pipeNums_of_ok m2i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i1_1 m2i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
