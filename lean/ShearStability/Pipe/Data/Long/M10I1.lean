-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 10, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m10i1 : Form :=
  .cons 0 0 (cons 0 22188 (cons 0 0 (cons 11935 0 (cons 0 0 (cons 63075 0 (cons 0 0 (cons 0 51101 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1391581 0 (cons 0 0 (cons 0 5271206 (cons 0 0 (cons 7066785 0 (cons 0 0 (cons 0 3119889 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 189728 0 (cons 0 0 (cons 0 595944 (cons 0 0 (cons 531897 0 (cons 0 0 (cons 0 125532 nil)))))))) <|
  .cons 0 4 (cons 0 155456 (cons 0 0 (cons 486230 0 (cons 0 0 (cons 0 596529 (cons 0 0 (cons 255120 0 nil))))))) <|
  .cons 0 5 (cons 529 0 (cons 0 0 (cons 0 4019 (cons 0 0 (cons 4758 0 (cons 0 0 (cons 0 1249 nil))))))) <|
  .cons 1 1 (cons 0 22188 (cons 0 0 (cons 11935 0 (cons 0 0 (cons 63075 0 (cons 0 0 (cons 0 51101 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 189728 (cons 0 0 (cons 595944 0 (cons 0 0 (cons 0 531897 (cons 0 0 (cons 125532 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1391581 0 (cons 0 0 (cons 0 5271206 (cons 0 0 (cons 7066785 0 (cons 0 0 (cons 0 3119889 nil)))))))) <|
  .cons 1 4 (cons 0 529 (cons 0 0 (cons 4019 0 (cons 0 0 (cons 0 4758 (cons 0 0 (cons 1249 0 nil))))))) <|
  .cons 1 5 (cons 0 155456 (cons 0 0 (cons 486230 0 (cons 0 0 (cons 0 596529 (cons 0 0 (cons 255120 0 nil))))))) <|
  .cons 2 2 (cons 0 520419 (cons 0 0 (cons 186693 0 (cons 0 0 (cons 0 3329833 (cons 0 0 (cons 5914019 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 339753 0 (cons 0 0 (cons 0 632492 (cons 0 0 (cons 0 444400 (cons 0 0 (cons 527005 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 77982 (cons 0 0 (cons 1260228 0 (cons 0 0 (cons 0 2229383 (cons 0 0 (cons 1048124 0 nil)))))))) <|
  .cons 3 3 (cons 0 520419 (cons 0 0 (cons 186693 0 (cons 0 0 (cons 0 3329833 (cons 0 0 (cons 5914019 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 77982 0 (cons 0 0 (cons 0 1260228 (cons 0 0 (cons 2229383 0 (cons 0 0 (cons 0 1048124 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 339753 0 (cons 0 0 (cons 0 632492 (cons 0 0 (cons 0 444400 (cons 0 0 (cons 527005 0 nil)))))))) <|
  .cons 4 4 (cons 0 41039 (cons 0 0 (cons 35777 0 (cons 0 0 (cons 0 1204 (cons 0 0 (cons 49050 0 nil))))))) <|
  .cons 5 5 (cons 0 41039 (cons 0 0 (cons 35777 0 (cons 0 0 (cons 0 1204 (cons 0 0 (cons 49050 0 nil))))))) <|
  .nil

noncomputable def m10i1_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m10i1_x : Row := (cons 3387392 0 nil)
noncomputable def m10i1_p : Row := (cons 52928 0 nil)

theorem m10i1_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m10i1_t m10i1_x m10i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m10i1_1 : checkHigh 320 8 10 32 (cst 448 0) 256 14 [81, 50, 31, 25, 15, 12, 9, 9, 9, 6, 6, 3] m10i1_t m10i1_x m10i1_p m10i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m10i1_2 : checkHigh 320 8 10 80 (cst 5824 0) 256 14 [81, 50, 31, 25, 20, 12, 9, 9, 6, 6, 5, 2] m10i1_t m10i1_x m10i1_p m10i1 = true := by decide +kernel

theorem m10i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((10 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m10i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m10i1_1 m10i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
