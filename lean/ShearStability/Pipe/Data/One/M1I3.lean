-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 1, interval 3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.One

open ShearStability.Tube Row

noncomputable def m1i3 : Form :=
  .cons 0 0 (cons 0 1688 (cons 0 0 (cons 478648 0 (cons 0 0 (cons 0 845405 (cons 0 0 (cons 432272 0 nil))))))) <|
  .cons 0 2 (cons 102566 0 (cons 0 0 (cons 2543092 0 (cons 0 0 (cons 0 4436209 (cons 0 0 (cons 2674398 0 nil))))))) <|
  .cons 0 3 (cons 755345 0 (cons 0 0 (cons 0 5020494 (cons 0 0 (cons 7667979 0 (cons 0 0 (cons 0 3411938 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 110699 (cons 0 0 (cons 166001 0 (cons 0 0 (cons 0 98825 (cons 0 0 (cons 12029 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 12491 (cons 0 0 (cons 0 116397 (cons 0 0 (cons 289142 0 (cons 0 0 (cons 0 163040 nil)))))))) <|
  .cons 1 1 (cons 0 1688 (cons 0 0 (cons 478648 0 (cons 0 0 (cons 0 845405 (cons 0 0 (cons 432272 0 nil))))))) <|
  .cons 1 2 (cons 0 755345 (cons 0 0 (cons 5020494 0 (cons 0 0 (cons 0 7667979 (cons 0 0 (cons 3411938 0 nil))))))) <|
  .cons 1 3 (cons 102566 0 (cons 0 0 (cons 2543092 0 (cons 0 0 (cons 0 4436209 (cons 0 0 (cons 2674398 0 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 12491 0 (cons 0 0 (cons 116397 0 (cons 0 0 (cons 0 289142 (cons 0 0 (cons 163040 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 110699 (cons 0 0 (cons 166001 0 (cons 0 0 (cons 0 98825 (cons 0 0 (cons 12029 0 nil)))))))) <|
  .cons 2 2 (cons 0 63711 (cons 0 0 (cons 1109360 0 (cons 0 0 (cons 3822968 0 (cons 0 0 (cons 309131 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 324885 0 (cons 0 0 (cons 0 1373852 (cons 0 0 (cons 1241332 0 (cons 0 0 (cons 0 456024 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 61250 (cons 0 0 (cons 160492 0 (cons 0 0 (cons 290906 0 (cons 0 0 (cons 0 374542 nil)))))))) <|
  .cons 3 3 (cons 0 63711 (cons 0 0 (cons 1109360 0 (cons 0 0 (cons 3822968 0 (cons 0 0 (cons 309131 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 61250 0 (cons 0 0 (cons 0 160492 (cons 0 0 (cons 0 290906 (cons 0 0 (cons 374542 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 324885 0 (cons 0 0 (cons 0 1373852 (cons 0 0 (cons 1241332 0 (cons 0 0 (cons 0 456024 nil)))))))) <|
  .cons 4 4 (cons 0 25940 (cons 0 0 (cons 100615 0 (cons 0 0 (cons 0 99349 (cons 0 0 (cons 57358 0 nil))))))) <|
  .cons 5 5 (cons 0 25940 (cons 0 0 (cons 100615 0 (cons 0 0 (cons 0 99349 (cons 0 0 (cons 57358 0 nil))))))) <|
  .nil

noncomputable def m1i3_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m1i3_x : Row := (cons 2752256 0 nil)
noncomputable def m1i3_p : Row := (cons 43004 0 nil)

theorem m1i3_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 53248 0) (cst 53248 0) m1i3_t m1i3_x m1i3_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i3_1 : checkOne 320 8 24 (cst 572 0) 256 14 [33, 20, 22, 18, 20, 16, 18, 15, 16, 13, 14, 15, 16, 11, 9] m1i3_t m1i3_x m1i3_p m1i3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i3_2 : checkOne 320 8 28 (cst 780 0) 256 14 [45, 37, 30, 24, 20, 22, 18, 15, 12, 9, 9, 8, 7] m1i3_t m1i3_x m1i3_p m1i3 = true := by decide +kernel

theorem m1i3_pos {a : ℝ} (h1 : (3 : ℝ) ≤ a) (h2 : a ≤ (7 / 2 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 24) (H := 2) (pipeNums_of_ok m1i3_n (by norm_num) (by norm_num) (by norm_num)) m1i3_1 m1i3_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.One
