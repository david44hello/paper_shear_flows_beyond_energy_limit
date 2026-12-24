-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 6, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m6i1 : Form :=
  .cons 0 0 (cons 0 25710 (cons 0 0 (cons 37104 0 (cons 0 0 (cons 34597 0 (cons 0 0 (cons 0 44065 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1265578 0 (cons 0 0 (cons 0 5014421 (cons 0 0 (cons 7411900 0 (cons 0 0 (cons 0 3587811 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 487082 0 (cons 0 0 (cons 0 1822266 (cons 0 0 (cons 2025955 0 (cons 0 0 (cons 0 690353 nil)))))))) <|
  .cons 0 4 (cons 0 95654 (cons 0 0 (cons 302010 0 (cons 0 0 (cons 0 411476 (cons 0 0 (cons 198019 0 nil))))))) <|
  .cons 0 5 (cons 1640 0 (cons 0 0 (cons 0 7658 (cons 0 0 (cons 3510 0 (cons 0 0 (cons 2594 0 nil))))))) <|
  .cons 1 1 (cons 0 25710 (cons 0 0 (cons 37104 0 (cons 0 0 (cons 34597 0 (cons 0 0 (cons 0 44065 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 487082 (cons 0 0 (cons 1822266 0 (cons 0 0 (cons 0 2025955 (cons 0 0 (cons 690353 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1265578 0 (cons 0 0 (cons 0 5014421 (cons 0 0 (cons 7411900 0 (cons 0 0 (cons 0 3587811 nil)))))))) <|
  .cons 1 4 (cons 0 1640 (cons 0 0 (cons 7658 0 (cons 0 0 (cons 0 3510 (cons 0 0 (cons 0 2594 nil))))))) <|
  .cons 1 5 (cons 0 95654 (cons 0 0 (cons 302010 0 (cons 0 0 (cons 0 411476 (cons 0 0 (cons 198019 0 nil))))))) <|
  .cons 2 2 (cons 0 299815 (cons 0 0 (cons 0 5054638 (cons 0 0 (cons 13698236 0 (cons 0 0 (cons 0 6022693 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 440233 0 (cons 0 0 (cons 0 992544 (cons 0 0 (cons 0 432111 (cons 0 0 (cons 844912 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 27360 0 (cons 0 0 (cons 968704 0 (cons 0 0 (cons 0 2001857 (cons 0 0 (cons 1008943 0 nil)))))))) <|
  .cons 3 3 (cons 0 299815 (cons 0 0 (cons 0 5054638 (cons 0 0 (cons 13698236 0 (cons 0 0 (cons 0 6022693 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 27360 (cons 0 0 (cons 0 968704 (cons 0 0 (cons 2001857 0 (cons 0 0 (cons 0 1008943 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 440233 0 (cons 0 0 (cons 0 992544 (cons 0 0 (cons 0 432111 (cons 0 0 (cons 844912 0 nil)))))))) <|
  .cons 4 4 (cons 0 39813 (cons 0 0 (cons 30722 0 (cons 0 0 (cons 60393 0 (cons 0 0 (cons 0 18830 nil))))))) <|
  .cons 5 5 (cons 0 39813 (cons 0 0 (cons 30722 0 (cons 0 0 (cons 60393 0 (cons 0 0 (cons 0 18830 nil))))))) <|
  .nil

noncomputable def m6i1_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m6i1_x : Row := (cons 3387392 0 nil)
noncomputable def m6i1_p : Row := (cons 52928 0 nil)

theorem m6i1_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m6i1_t m6i1_x m6i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m6i1_1 : checkHigh 320 8 6 32 (cst 448 0) 256 14 [60, 50, 31, 25, 20, 12, 13, 10, 11, 12, 6, 6] m6i1_t m6i1_x m6i1_p m6i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m6i1_2 : checkHigh 320 8 6 80 (cst 5824 0) 256 14 [60, 50, 42, 26, 21, 12, 13, 10, 8, 7, 5, 2] m6i1_t m6i1_x m6i1_p m6i1 = true := by decide +kernel

theorem m6i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((6 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m6i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m6i1_1 m6i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
