-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 0, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m0i1 : Form :=
  .cons 0 0 (cons 0 97721 (cons 0 0 (cons 466812 0 (cons 0 0 (cons 0 577195 (cons 0 0 (cons 212969 0 nil))))))) <|
  .cons 0 2 (cons 1122718 0 (cons 0 0 (cons 0 1187110 (cons 0 0 (cons 247124 0 (cons 0 0 (cons 0 86492 nil))))))) <|
  .cons 0 3 (cons 2450161 0 (cons 0 0 (cons 0 10164260 (cons 0 0 (cons 12456557 0 (cons 0 0 (cons 0 4730668 nil))))))) <|
  .cons 1 1 (cons 0 97721 (cons 0 0 (cons 466812 0 (cons 0 0 (cons 0 577195 (cons 0 0 (cons 212969 0 nil))))))) <|
  .cons 1 2 (cons 0 2450161 (cons 0 0 (cons 10164260 0 (cons 0 0 (cons 0 12456557 (cons 0 0 (cons 4730668 0 nil))))))) <|
  .cons 1 3 (cons 1122718 0 (cons 0 0 (cons 0 1187110 (cons 0 0 (cons 247124 0 (cons 0 0 (cons 0 86492 nil))))))) <|
  .cons 2 2 (cons 1673001 0 (cons 0 0 (cons 5768353 0 (cons 0 0 (cons 0 3728120 (cons 0 0 (cons 0 1088390 nil))))))) <|
  .cons 3 3 (cons 1673001 0 (cons 0 0 (cons 5768353 0 (cons 0 0 (cons 0 3728120 (cons 0 0 (cons 0 1088390 nil))))))) <|
  .cons 4 4 (cons 0 6194 (cons 0 0 (cons 32929 0 (cons 0 0 (cons 0 2973 (cons 0 0 (cons 1928 0 nil))))))) <|
  .cons 5 5 (cons 0 6194 (cons 0 0 (cons 32929 0 (cons 0 0 (cons 0 2973 (cons 0 0 (cons 1928 0 nil))))))) <|
  .nil

noncomputable def m0i1_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m0i1_x : Row := (cons 3387392 0 nil)
noncomputable def m0i1_p : Row := (cons 52928 0 nil)

theorem m0i1_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m0i1_t m0i1_x m0i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i1_1 : checkZero 320 8 16 (cst 0 0) 256 14 [33, 20, 16, 13, 14, 11, 12, 13, 14, 15, 16, 18, 15, 16, 16, 10, 4] m0i1_t m0i1_x m0i1_p m0i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i1_2 : checkZero 320 8 48 (cst 2048 0) 256 14 [18, 11, 12, 13, 14, 15, 22, 24, 27, 22, 18, 15, 9, 6, 6, 6, 6, 6, 6] m0i1_t m0i1_x m0i1_p m0i1 = true := by decide +kernel

theorem m0i1_pos {a : ℝ} (h1 : (2 : ℝ) ≤ a) (h2 : a ≤ (6 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((0 : ℕ) : ℤ) := by
  rw [Nat.cast_zero]
  exact modePos_zero_on (A := 16) (H := 16) (pipeNums_of_ok m0i1_n (by norm_num) (by norm_num) (by norm_num)) m0i1_1 m0i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
