-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, E3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def E3 : Form :=
  .cons 0 0 (cons 62613 0 (cons 0 0 (cons 81257 0 (cons 0 0 (cons 99004 0 (cons 0 0 (cons 0 100833 nil))))))) <|
  .cons 0 2 (cons 120426 0 (cons 0 0 (cons 793050 0 (cons 0 0 (cons 799152 0 (cons 0 0 (cons 0 619590 nil))))))) <|
  .cons 0 3 (cons 507344 0 (cons 0 0 (cons 0 3038197 (cons 0 0 (cons 4063563 0 (cons 0 0 (cons 0 1565282 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 47209 (cons 0 0 (cons 0 78167 (cons 0 0 (cons 42339 0 (cons 0 0 (cons 11340 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 1651 (cons 0 0 (cons 0 48291 (cons 0 0 (cons 93480 0 (cons 0 0 (cons 0 45853 nil)))))))) <|
  .cons 1 1 (cons 62613 0 (cons 0 0 (cons 81257 0 (cons 0 0 (cons 99004 0 (cons 0 0 (cons 0 100833 nil))))))) <|
  .cons 1 2 (cons 0 507344 (cons 0 0 (cons 3038197 0 (cons 0 0 (cons 0 4063563 (cons 0 0 (cons 1565282 0 nil))))))) <|
  .cons 1 3 (cons 120426 0 (cons 0 0 (cons 793050 0 (cons 0 0 (cons 799152 0 (cons 0 0 (cons 0 619590 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 1651 0 (cons 0 0 (cons 48291 0 (cons 0 0 (cons 0 93480 (cons 0 0 (cons 45853 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 47209 (cons 0 0 (cons 0 78167 (cons 0 0 (cons 42339 0 (cons 0 0 (cons 11340 0 nil)))))))) <|
  .cons 2 2 (cons 0 294892 (cons 0 0 (cons 3333434 0 (cons 0 0 (cons 1809379 0 (cons 0 0 (cons 0 589723 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 11182 0 (cons 0 0 (cons 0 566742 (cons 0 0 (cons 198191 0 (cons 0 0 (cons 52154 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 58500 (cons 0 0 (cons 146149 0 (cons 0 0 (cons 0 2381 (cons 0 0 (cons 0 65209 nil)))))))) <|
  .cons 3 3 (cons 0 294892 (cons 0 0 (cons 3333434 0 (cons 0 0 (cons 1809379 0 (cons 0 0 (cons 0 589723 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 58500 0 (cons 0 0 (cons 0 146149 (cons 0 0 (cons 2381 0 (cons 0 0 (cons 65209 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 11182 0 (cons 0 0 (cons 0 566742 (cons 0 0 (cons 198191 0 (cons 0 0 (cons 52154 0 nil)))))))) <|
  .cons 4 4 (cons 0 7732 (cons 0 0 (cons 36948 0 (cons 0 0 (cons 0 10858 (cons 0 0 (cons 0 300 nil))))))) <|
  .cons 5 5 (cons 0 7732 (cons 0 0 (cons 36948 0 (cons 0 0 (cons 0 10858 (cons 0 0 (cons 0 300 nil))))))) <|
  .nil

noncomputable def E3_t : Row := (cons 0 0 (cons 0 13336576 nil))
noncomputable def E3_x : Row := nil
noncomputable def E3_p : Row := nil

theorem E3_n : numsOk 20 16 5 407 (2 ^ 21) tB nil nil E3_t E3_x E3_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem E3_1 : checkOne 20 16 15 (cst 225 0) 256 14 [13, 10, 8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] E3_t E3_x E3_p E3 = true := by decide +kernel

theorem E3_pos {a : ℝ} (h : a = (15 / 16 : ℝ)) : ModePos ((5 : ℕ) / (407 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 15) (pipeNums_of_ok E3_n (by norm_num) (by norm_num) (by norm_num)) E3_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
