-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# One wavevector, A0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def A0 : Form :=
  .cons 0 0 (cons 18725155 0 (cons 0 0 (cons 92438633 0 (cons 0 0 (cons 0 122423402 (cons 0 0 (cons 78799564 0 nil))))))) <|
  .cons 0 3 (cons 7743838 0 (cons 0 0 (cons 0 39993780 (cons 0 0 (cons 35140561 0 (cons 0 0 (cons 0 3150286 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 32313344 (cons 0 0 (cons 10463335 0 (cons 0 0 (cons 0 4610436 (cons 0 0 (cons 0 7537764 nil)))))))) <|
  .cons 1 1 (cons 18725155 0 (cons 0 0 (cons 92438633 0 (cons 0 0 (cons 0 122423402 (cons 0 0 (cons 78799564 0 nil))))))) <|
  .cons 1 2 (cons 0 7743838 (cons 0 0 (cons 39993780 0 (cons 0 0 (cons 0 35140561 (cons 0 0 (cons 3150286 0 nil))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 32313344 (cons 0 0 (cons 10463335 0 (cons 0 0 (cons 0 4610436 (cons 0 0 (cons 0 7537764 nil)))))))) <|
  .cons 2 2 (cons 0 483869 (cons 0 0 (cons 2147978 0 (cons 0 0 (cons 649134 0 (cons 0 0 (cons 0 227820 nil))))))) <|
  .cons 2 5 (cons 0 0 (cons 2172628 0 (cons 0 0 (cons 0 5247114 (cons 0 0 (cons 2830644 0 (cons 0 0 (cons 742431 0 nil)))))))) <|
  .cons 3 3 (cons 0 483869 (cons 0 0 (cons 2147978 0 (cons 0 0 (cons 649134 0 (cons 0 0 (cons 0 227820 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 2172628 (cons 0 0 (cons 5247114 0 (cons 0 0 (cons 0 2830644 (cons 0 0 (cons 0 742431 nil)))))))) <|
  .cons 4 4 (cons 0 1679605 (cons 0 0 (cons 11065934 0 (cons 0 0 (cons 0 4740430 (cons 0 0 (cons 2070113 0 nil))))))) <|
  .cons 5 5 (cons 0 1679605 (cons 0 0 (cons 11065934 0 (cons 0 0 (cons 0 4740430 (cons 0 0 (cons 2070113 0 nil))))))) <|
  .nil

noncomputable def A0_t : Row := (cons 0 0 (cons 0 207531984 (cons 0 0 (cons 0 21201024 (cons 0 0 (cons 13701096 0 nil))))))
noncomputable def A0_x : Row := (cons 196869 0 nil)
noncomputable def A0_p : Row := (cons 196869 0 nil)

theorem A0_n : numsOk 1310720 1 5 411 (2 ^ 24) F.tA F.xA F.xA A0_t A0_x A0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A0_1 : checkOne 1310720 1 0 (cst 0 0) 256 14 [18, 15, 12, 13, 14, 15, 12, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 13, 10, 8, 6, 6, 7, 3] A0_t A0_x A0_p A0 = true := by decide +kernel

theorem A0_pos {a : ℝ} (h : a = (0 : ℝ)) : ModePos ((5 : ℕ) / (411 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 0) (pipeNums_of_ok A0_n (by norm_num) (by norm_num) (by norm_num)) A0_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L628
