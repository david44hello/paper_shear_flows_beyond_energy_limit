-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 6, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m6i0 : Form :=
  .cons 0 0 (cons 0 28019 (cons 0 0 (cons 40320 0 (cons 0 0 (cons 48741 0 (cons 0 0 (cons 0 54261 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 402567 0 (cons 0 0 (cons 0 1723910 (cons 0 0 (cons 2790971 0 (cons 0 0 (cons 0 1397367 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 663695 0 (cons 0 0 (cons 0 2472259 (cons 0 0 (cons 2664263 0 (cons 0 0 (cons 0 854510 nil)))))))) <|
  .cons 0 4 (cons 0 95230 (cons 0 0 (cons 308422 0 (cons 0 0 (cons 0 473831 (cons 0 0 (cons 237058 0 nil))))))) <|
  .cons 0 5 (cons 426 0 (cons 0 0 (cons 514 0 (cons 0 0 (cons 0 6751 (cons 0 0 (cons 5869 0 nil))))))) <|
  .cons 1 1 (cons 0 28019 (cons 0 0 (cons 40320 0 (cons 0 0 (cons 48741 0 (cons 0 0 (cons 0 54261 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 663695 (cons 0 0 (cons 2472259 0 (cons 0 0 (cons 0 2664263 (cons 0 0 (cons 854510 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 402567 0 (cons 0 0 (cons 0 1723910 (cons 0 0 (cons 2790971 0 (cons 0 0 (cons 0 1397367 nil)))))))) <|
  .cons 1 4 (cons 0 426 (cons 0 0 (cons 0 514 (cons 0 0 (cons 6751 0 (cons 0 0 (cons 0 5869 nil))))))) <|
  .cons 1 5 (cons 0 95230 (cons 0 0 (cons 308422 0 (cons 0 0 (cons 0 473831 (cons 0 0 (cons 237058 0 nil))))))) <|
  .cons 2 2 (cons 0 446900 (cons 0 0 (cons 0 2593841 (cons 0 0 (cons 5060008 0 (cons 0 0 (cons 0 242915 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 116550 0 (cons 0 0 (cons 0 99824 (cons 0 0 (cons 0 874306 (cons 0 0 (cons 724669 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 41891 0 (cons 0 0 (cons 1001499 0 (cons 0 0 (cons 0 2203524 (cons 0 0 (cons 1166642 0 nil)))))))) <|
  .cons 3 3 (cons 0 446900 (cons 0 0 (cons 0 2593841 (cons 0 0 (cons 5060008 0 (cons 0 0 (cons 0 242915 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 41891 (cons 0 0 (cons 0 1001499 (cons 0 0 (cons 2203524 0 (cons 0 0 (cons 0 1166642 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 116550 0 (cons 0 0 (cons 0 99824 (cons 0 0 (cons 0 874306 (cons 0 0 (cons 724669 0 nil)))))))) <|
  .cons 4 4 (cons 0 39321 (cons 0 0 (cons 0 21893 (cons 0 0 (cons 240742 0 (cons 0 0 (cons 0 131598 nil))))))) <|
  .cons 5 5 (cons 0 39321 (cons 0 0 (cons 0 21893 (cons 0 0 (cons 240742 0 (cons 0 0 (cons 0 131598 nil))))))) <|
  .nil

noncomputable def m6i0_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m6i0_x : Row := (cons 3387392 0 nil)
noncomputable def m6i0_p : Row := (cons 52928 0 nil)

theorem m6i0_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m6i0_t m6i0_x m6i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m6i0_1 : checkHigh 320 8 6 0 (cst 0 256) 256 14 [60, 50, 31, 25, 20, 16, 13, 14, 11, 9, 7] m6i0_t m6i0_x m6i0_p m6i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m6i0_2 : checkHigh 320 8 6 32 (cst 768 0) 256 14 [60, 50, 31, 25, 20, 16, 13, 14, 11, 9, 7] m6i0_t m6i0_x m6i0_p m6i0 = true := by decide +kernel

theorem m6i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((6 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m6i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m6i0_1 m6i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
