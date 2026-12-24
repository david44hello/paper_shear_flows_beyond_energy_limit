-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 0, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m0i0 : Form :=
  .cons 0 0 (cons 0 282132 (cons 0 0 (cons 1305556 0 (cons 0 0 (cons 0 1350631 (cons 0 0 (cons 362786 0 nil))))))) <|
  .cons 0 2 (cons 2127156 0 (cons 0 0 (cons 0 956027 (cons 0 0 (cons 0 2351214 (cons 0 0 (cons 1338152 0 nil))))))) <|
  .cons 0 3 (cons 3917769 0 (cons 0 0 (cons 0 16806518 (cons 0 0 (cons 19543861 0 (cons 0 0 (cons 0 6621123 nil))))))) <|
  .cons 1 1 (cons 0 282132 (cons 0 0 (cons 1305556 0 (cons 0 0 (cons 0 1350631 (cons 0 0 (cons 362786 0 nil))))))) <|
  .cons 1 2 (cons 0 3917769 (cons 0 0 (cons 16806518 0 (cons 0 0 (cons 0 19543861 (cons 0 0 (cons 6621123 0 nil))))))) <|
  .cons 1 3 (cons 2127156 0 (cons 0 0 (cons 0 956027 (cons 0 0 (cons 0 2351214 (cons 0 0 (cons 1338152 0 nil))))))) <|
  .cons 2 2 (cons 3424030 0 (cons 0 0 (cons 0 2128340 (cons 0 0 (cons 2331570 0 (cons 0 0 (cons 0 1650744 nil))))))) <|
  .cons 3 3 (cons 3424030 0 (cons 0 0 (cons 0 2128340 (cons 0 0 (cons 2331570 0 (cons 0 0 (cons 0 1650744 nil))))))) <|
  .cons 4 4 (cons 0 7298 (cons 0 0 (cons 35808 0 (cons 0 0 (cons 2434 0 (cons 0 0 (cons 0 4922 nil))))))) <|
  .cons 5 5 (cons 0 7298 (cons 0 0 (cons 35808 0 (cons 0 0 (cons 2434 0 (cons 0 0 (cons 0 4922 nil))))))) <|
  .nil

noncomputable def m0i0_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m0i0_x : Row := (cons 3387392 0 nil)
noncomputable def m0i0_p : Row := (cons 52928 0 nil)

theorem m0i0_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m0i0_t m0i0_x m0i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i0_1 : checkZero 320 8 0 (cst 0 64) 256 14 [60, 37, 41, 33, 36, 36, 13] m0i0_t m0i0_x m0i0_p m0i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i0_2 : checkZero 320 8 16 (cst 192 0) 256 14 [33, 20, 16, 18, 20, 22, 24, 27, 22, 13, 14, 15, 12] m0i0_t m0i0_x m0i0_p m0i0 = true := by decide +kernel

theorem m0i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (2 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((0 : ℕ) : ℤ) := by
  rw [Nat.cast_zero]
  exact modePos_zero_on (A := 0) (H := 8) (pipeNums_of_ok m0i0_n (by norm_num) (by norm_num) (by norm_num)) m0i0_1 m0i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
