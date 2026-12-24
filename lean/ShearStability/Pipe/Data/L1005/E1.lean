-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, E1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def E1 : Form :=
  .cons 0 0 (cons 69511 0 (cons 0 0 (cons 322071 0 (cons 0 0 (cons 0 373527 (cons 0 0 (cons 225459 0 nil))))))) <|
  .cons 0 2 (cons 45327 0 (cons 0 0 (cons 383309 0 (cons 0 0 (cons 301538 0 (cons 0 0 (cons 0 96536 nil))))))) <|
  .cons 0 3 (cons 474304 0 (cons 0 0 (cons 0 2671941 (cons 0 0 (cons 2929663 0 (cons 0 0 (cons 0 762272 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 115005 (cons 0 0 (cons 21532 0 (cons 0 0 (cons 0 2162 (cons 0 0 (cons 0 27272 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 12448 0 (cons 0 0 (cons 0 47010 (cons 0 0 (cons 37307 0 (cons 0 0 (cons 0 4062 nil)))))))) <|
  .cons 1 1 (cons 69511 0 (cons 0 0 (cons 322071 0 (cons 0 0 (cons 0 373527 (cons 0 0 (cons 225459 0 nil))))))) <|
  .cons 1 2 (cons 0 474304 (cons 0 0 (cons 2671941 0 (cons 0 0 (cons 0 2929663 (cons 0 0 (cons 762272 0 nil))))))) <|
  .cons 1 3 (cons 45327 0 (cons 0 0 (cons 383309 0 (cons 0 0 (cons 301538 0 (cons 0 0 (cons 0 96536 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 12448 (cons 0 0 (cons 47010 0 (cons 0 0 (cons 0 37307 (cons 0 0 (cons 4062 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 115005 (cons 0 0 (cons 21532 0 (cons 0 0 (cons 0 2162 (cons 0 0 (cons 0 27272 nil)))))))) <|
  .cons 2 2 (cons 0 483315 (cons 0 0 (cons 2206397 0 (cons 0 0 (cons 1234674 0 (cons 0 0 (cons 0 450454 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 18429 0 (cons 0 0 (cons 0 298210 (cons 0 0 (cons 122644 0 (cons 0 0 (cons 0 13775 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 114495 0 (cons 0 0 (cons 0 263721 (cons 0 0 (cons 179512 0 (cons 0 0 (cons 0 4470 nil)))))))) <|
  .cons 3 3 (cons 0 483315 (cons 0 0 (cons 2206397 0 (cons 0 0 (cons 1234674 0 (cons 0 0 (cons 0 450454 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 114495 (cons 0 0 (cons 263721 0 (cons 0 0 (cons 0 179512 (cons 0 0 (cons 4470 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 18429 0 (cons 0 0 (cons 0 298210 (cons 0 0 (cons 122644 0 (cons 0 0 (cons 0 13775 nil)))))))) <|
  .cons 4 4 (cons 0 6740 (cons 0 0 (cons 43109 0 (cons 0 0 (cons 0 20462 (cons 0 0 (cons 9062 0 nil))))))) <|
  .cons 5 5 (cons 0 6740 (cons 0 0 (cons 43109 0 (cons 0 0 (cons 0 20462 (cons 0 0 (cons 9062 0 nil))))))) <|
  .nil

noncomputable def E1_t : Row := (cons 0 0 (cons 0 13336576 nil))
noncomputable def E1_x : Row := nil
noncomputable def E1_p : Row := nil

theorem E1_n : numsOk 20 16 5 407 (2 ^ 21) tB nil nil E1_t E1_x E1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem E1_1 : checkOne 20 16 5 (cst 25 0) 256 14 [24, 15, 12, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 9, 6, 6, 9, 9, 9, 9, 6, 6, 6, 6, 4, 4, 4, 4, 4] E1_t E1_x E1_p E1 = true := by decide +kernel

theorem E1_pos {a : ℝ} (h : a = (5 / 16 : ℝ)) : ModePos ((5 : ℕ) / (407 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 5) (pipeNums_of_ok E1_n (by norm_num) (by norm_num) (by norm_num)) E1_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
