-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, A3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def A3 : Form :=
  .cons 0 0 (cons 858375 0 (cons 0 0 (cons 472690 0 (cons 0 0 (cons 2318724 0 (cons 0 0 (cons 0 1794448 nil))))))) <|
  .cons 0 2 (cons 1654035 0 (cons 0 0 (cons 8155651 0 (cons 0 0 (cons 15205762 0 (cons 0 0 (cons 0 10804270 nil))))))) <|
  .cons 0 3 (cons 6904244 0 (cons 0 0 (cons 0 40847969 (cons 0 0 (cons 54007147 0 (cons 0 0 (cons 0 20518479 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 503005 (cons 0 0 (cons 0 1206107 (cons 0 0 (cons 592849 0 (cons 0 0 (cons 176431 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 13273 0 (cons 0 0 (cons 0 835460 (cons 0 0 (cons 1479367 0 (cons 0 0 (cons 0 686027 nil)))))))) <|
  .cons 1 1 (cons 858375 0 (cons 0 0 (cons 472690 0 (cons 0 0 (cons 2318724 0 (cons 0 0 (cons 0 1794448 nil))))))) <|
  .cons 1 2 (cons 0 6904244 (cons 0 0 (cons 40847969 0 (cons 0 0 (cons 0 54007147 (cons 0 0 (cons 20518479 0 nil))))))) <|
  .cons 1 3 (cons 1654035 0 (cons 0 0 (cons 8155651 0 (cons 0 0 (cons 15205762 0 (cons 0 0 (cons 0 10804270 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 13273 (cons 0 0 (cons 835460 0 (cons 0 0 (cons 0 1479367 (cons 0 0 (cons 686027 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 503005 (cons 0 0 (cons 0 1206107 (cons 0 0 (cons 592849 0 (cons 0 0 (cons 176431 0 nil)))))))) <|
  .cons 2 2 (cons 0 2921642 (cons 0 0 (cons 38854346 0 (cons 0 0 (cons 31060724 0 (cons 0 0 (cons 0 12157612 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 400113 0 (cons 0 0 (cons 0 8020649 (cons 0 0 (cons 2854986 0 (cons 0 0 (cons 790597 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 1005391 (cons 0 0 (cons 2075153 0 (cons 0 0 (cons 48348 0 (cons 0 0 (cons 0 864396 nil)))))))) <|
  .cons 3 3 (cons 0 2921642 (cons 0 0 (cons 38854346 0 (cons 0 0 (cons 31060724 0 (cons 0 0 (cons 0 12157612 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 1005391 0 (cons 0 0 (cons 0 2075153 (cons 0 0 (cons 0 48348 (cons 0 0 (cons 864396 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 400113 0 (cons 0 0 (cons 0 8020649 (cons 0 0 (cons 2854986 0 (cons 0 0 (cons 790597 0 nil)))))))) <|
  .cons 4 4 (cons 0 102138 (cons 0 0 (cons 477757 0 (cons 0 0 (cons 0 135320 (cons 0 0 (cons 0 5813 nil))))))) <|
  .cons 5 5 (cons 0 102138 (cons 0 0 (cons 477757 0 (cons 0 0 (cons 0 135320 (cons 0 0 (cons 0 5813 nil))))))) <|
  .nil

noncomputable def A3_t : Row := (cons 0 0 (cons 0 167977984 (cons 0 0 (cons 0 10627200 (cons 0 0 (cons 6864384 0 nil))))))
noncomputable def A3_x : Row := (cons 1584896 0 nil)
noncomputable def A3_p : Row := (cons 6191 0 nil)

theorem A3_n : numsOk 256 16 1 82 (2 ^ 24) F.tA F.xA F.xA A3_t A3_x A3_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A3_1 : checkOne 256 16 15 (cst 225 0) 2048 14 [35, 39, 32, 36, 30, 33, 27, 30, 24, 27, 22, 24, 20, 22, 18, 20, 16, 18, 15, 16, 18, 15, 16, 13, 14, 15, 12, 13, 14, 11, 12, 13, 14, 11, 12, 13, 14, 11, 12, 13, 14, 11, 12, 13, 14, 11, 12, 13, 14, 11, 12, 13, 10, 11, 12, 13, 10, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10] A3_t A3_x A3_p A3 = true := by decide +kernel

theorem A3_pos {a : ℝ} (h : a = (15 / 16 : ℝ)) : ModePos ((1 : ℕ) / (82 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one (R := ℤ)]
  exact modePos_one_at (A := 15) (pipeNums_of_ok A3_n (by norm_num) (by norm_num) (by norm_num)) A3_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
