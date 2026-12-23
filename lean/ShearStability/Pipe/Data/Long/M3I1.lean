-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 3, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m3i1 : Form :=
  .cons 0 0 (cons 0 49350 (cons 0 0 (cons 199541 0 (cons 0 0 (cons 0 228276 (cons 0 0 (cons 80082 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 984514 0 (cons 0 0 (cons 0 3140541 (cons 0 0 (cons 4280437 0 (cons 0 0 (cons 0 2046857 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 1371410 0 (cons 0 0 (cons 0 5841437 (cons 0 0 (cons 7273414 0 (cons 0 0 (cons 0 2802617 nil)))))))) <|
  .cons 0 4 (cons 0 65746 (cons 0 0 (cons 197527 0 (cons 0 0 (cons 0 232473 (cons 0 0 (cons 97042 0 nil))))))) <|
  .cons 0 5 (cons 8761 0 (cons 0 0 (cons 0 51428 (cons 0 0 (cons 56493 0 (cons 0 0 (cons 0 13508 nil))))))) <|
  .cons 1 1 (cons 0 49350 (cons 0 0 (cons 199541 0 (cons 0 0 (cons 0 228276 (cons 0 0 (cons 80082 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 1371410 (cons 0 0 (cons 5841437 0 (cons 0 0 (cons 0 7273414 (cons 0 0 (cons 2802617 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 984514 0 (cons 0 0 (cons 0 3140541 (cons 0 0 (cons 4280437 0 (cons 0 0 (cons 0 2046857 nil)))))))) <|
  .cons 1 4 (cons 0 8761 (cons 0 0 (cons 51428 0 (cons 0 0 (cons 0 56493 (cons 0 0 (cons 13508 0 nil))))))) <|
  .cons 1 5 (cons 0 65746 (cons 0 0 (cons 197527 0 (cons 0 0 (cons 0 232473 (cons 0 0 (cons 97042 0 nil))))))) <|
  .cons 2 2 (cons 0 129252 (cons 0 0 (cons 0 4765123 (cons 0 0 (cons 16229141 0 (cons 0 0 (cons 0 9009833 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 542435 0 (cons 0 0 (cons 0 1514125 (cons 0 0 (cons 919517 0 (cons 0 0 (cons 0 22589 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 317323 0 (cons 0 0 (cons 0 1791944 (cons 0 0 (cons 2880305 0 (cons 0 0 (cons 0 1396405 nil)))))))) <|
  .cons 3 3 (cons 0 129252 (cons 0 0 (cons 0 4765123 (cons 0 0 (cons 16229141 0 (cons 0 0 (cons 0 9009833 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 317323 (cons 0 0 (cons 1791944 0 (cons 0 0 (cons 0 2880305 (cons 0 0 (cons 1396405 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 542435 0 (cons 0 0 (cons 0 1514125 (cons 0 0 (cons 919517 0 (cons 0 0 (cons 0 22589 nil)))))))) <|
  .cons 4 4 (cons 0 47928 (cons 0 0 (cons 66511 0 (cons 0 0 (cons 55687 0 (cons 0 0 (cons 0 47627 nil))))))) <|
  .cons 5 5 (cons 0 47928 (cons 0 0 (cons 66511 0 (cons 0 0 (cons 55687 0 (cons 0 0 (cons 0 47627 nil))))))) <|
  .nil

noncomputable def m3i1_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m3i1_x : Row := (cons 3387392 0 nil)
noncomputable def m3i1_p : Row := (cons 52928 0 nil)

theorem m3i1_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m3i1_t m3i1_x m3i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m3i1_1 : checkHigh 320 8 3 32 (cst 448 0) 256 14 [33, 27, 22, 18, 15, 16, 18, 15, 12, 9, 9, 9, 9, 9, 9, 9, 9, 8] m3i1_t m3i1_x m3i1_p m3i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m3i1_2 : checkHigh 320 8 3 80 (cst 5824 0) 256 14 [24, 27, 40, 45, 27, 22, 18, 15, 12, 6, 6, 6, 6, 2] m3i1_t m3i1_x m3i1_p m3i1 = true := by decide +kernel

theorem m3i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((3 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m3i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m3i1_1 m3i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
