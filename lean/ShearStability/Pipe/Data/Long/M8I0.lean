-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 8, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m8i0 : Form :=
  .cons 0 0 (cons 0 26496 (cons 0 0 (cons 34200 0 (cons 0 0 (cons 35416 0 (cons 0 0 (cons 0 38332 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 391641 0 (cons 0 0 (cons 0 1504686 (cons 0 0 (cons 2111587 0 (cons 0 0 (cons 0 938418 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 372115 0 (cons 0 0 (cons 0 1234544 (cons 0 0 (cons 1171057 0 (cons 0 0 (cons 0 308095 nil)))))))) <|
  .cons 0 4 (cons 0 126302 (cons 0 0 (cons 407513 0 (cons 0 0 (cons 0 542230 (cons 0 0 (cons 237358 0 nil))))))) <|
  .cons 0 5 (cons 206 0 (cons 0 0 (cons 0 1042 (cons 0 0 (cons 0 363 (cons 0 0 (cons 1233 0 nil))))))) <|
  .cons 1 1 (cons 0 26496 (cons 0 0 (cons 34200 0 (cons 0 0 (cons 35416 0 (cons 0 0 (cons 0 38332 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 372115 (cons 0 0 (cons 1234544 0 (cons 0 0 (cons 0 1171057 (cons 0 0 (cons 308095 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 391641 0 (cons 0 0 (cons 0 1504686 (cons 0 0 (cons 2111587 0 (cons 0 0 (cons 0 938418 nil)))))))) <|
  .cons 1 4 (cons 0 206 (cons 0 0 (cons 1042 0 (cons 0 0 (cons 363 0 (cons 0 0 (cons 0 1233 nil))))))) <|
  .cons 1 5 (cons 0 126302 (cons 0 0 (cons 407513 0 (cons 0 0 (cons 0 542230 (cons 0 0 (cons 237358 0 nil))))))) <|
  .cons 2 2 (cons 0 516049 (cons 0 0 (cons 0 643154 (cons 0 0 (cons 0 1057165 (cons 0 0 (cons 3954972 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 244536 0 (cons 0 0 (cons 0 1025747 (cons 0 0 (cons 1094412 0 (cons 0 0 (cons 0 456222 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 43313 (cons 0 0 (cons 1351420 0 (cons 0 0 (cons 0 2572078 (cons 0 0 (cons 1265751 0 nil)))))))) <|
  .cons 3 3 (cons 0 516049 (cons 0 0 (cons 0 643154 (cons 0 0 (cons 0 1057165 (cons 0 0 (cons 3954972 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 43313 0 (cons 0 0 (cons 0 1351420 (cons 0 0 (cons 2572078 0 (cons 0 0 (cons 0 1265751 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 244536 0 (cons 0 0 (cons 0 1025747 (cons 0 0 (cons 1094412 0 (cons 0 0 (cons 0 456222 nil)))))))) <|
  .cons 4 4 (cons 0 42031 (cons 0 0 (cons 11008 0 (cons 0 0 (cons 115551 0 (cons 0 0 (cons 0 29572 nil))))))) <|
  .cons 5 5 (cons 0 42031 (cons 0 0 (cons 11008 0 (cons 0 0 (cons 115551 0 (cons 0 0 (cons 0 29572 nil))))))) <|
  .nil

noncomputable def m8i0_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m8i0_x : Row := (cons 3387392 0 nil)
noncomputable def m8i0_p : Row := (cons 52928 0 nil)

theorem m8i0_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m8i0_t m8i0_x m8i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m8i0_1 : checkHigh 320 8 8 0 (cst 0 256) 256 14 [60, 50, 31, 34, 21, 17, 13, 10, 11, 6, 3] m8i0_t m8i0_x m8i0_p m8i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m8i0_2 : checkHigh 320 8 8 32 (cst 768 0) 256 14 [81, 50, 31, 25, 15, 12, 13, 10, 10, 6, 3] m8i0_t m8i0_x m8i0_p m8i0 = true := by decide +kernel

theorem m8i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((8 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m8i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m8i0_1 m8i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
