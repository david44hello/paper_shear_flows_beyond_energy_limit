-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, A4
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def A4 : Form :=
  .cons 0 0 (cons 662185 0 (cons 0 0 (cons 730748 0 (cons 0 0 (cons 1059852 0 (cons 0 0 (cons 0 1147104 nil))))))) <|
  .cons 0 2 (cons 422516 0 (cons 0 0 (cons 2644658 0 (cons 0 0 (cons 2100769 0 (cons 0 0 (cons 0 1816490 nil))))))) <|
  .cons 0 3 (cons 1545597 0 (cons 0 0 (cons 0 9439390 (cons 0 0 (cons 13215471 0 (cons 0 0 (cons 0 5403154 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 465823 (cons 0 0 (cons 0 690705 (cons 0 0 (cons 200853 0 (cons 0 0 (cons 300592 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 34778 (cons 0 0 (cons 0 699008 (cons 0 0 (cons 1542362 0 (cons 0 0 (cons 0 839227 nil)))))))) <|
  .cons 1 1 (cons 662185 0 (cons 0 0 (cons 730748 0 (cons 0 0 (cons 1059852 0 (cons 0 0 (cons 0 1147104 nil))))))) <|
  .cons 1 2 (cons 0 1545597 (cons 0 0 (cons 9439390 0 (cons 0 0 (cons 0 13215471 (cons 0 0 (cons 5403154 0 nil))))))) <|
  .cons 1 3 (cons 422516 0 (cons 0 0 (cons 2644658 0 (cons 0 0 (cons 2100769 0 (cons 0 0 (cons 0 1816490 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 34778 0 (cons 0 0 (cons 699008 0 (cons 0 0 (cons 0 1542362 (cons 0 0 (cons 839227 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 465823 (cons 0 0 (cons 0 690705 (cons 0 0 (cons 200853 0 (cons 0 0 (cons 300592 0 nil)))))))) <|
  .cons 2 2 (cons 0 201347 (cons 0 0 (cons 2893818 0 (cons 0 0 (cons 1565552 0 (cons 0 0 (cons 0 329641 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 82622 0 (cons 0 0 (cons 0 1758514 (cons 0 0 (cons 314798 0 (cons 0 0 (cons 415119 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 290299 (cons 0 0 (cons 775877 0 (cons 0 0 (cons 0 29594 (cons 0 0 (cons 0 403049 nil)))))))) <|
  .cons 3 3 (cons 0 201347 (cons 0 0 (cons 2893818 0 (cons 0 0 (cons 1565552 0 (cons 0 0 (cons 0 329641 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 290299 0 (cons 0 0 (cons 0 775877 (cons 0 0 (cons 29594 0 (cons 0 0 (cons 403049 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 82622 0 (cons 0 0 (cons 0 1758514 (cons 0 0 (cons 314798 0 (cons 0 0 (cons 415119 0 nil)))))))) <|
  .cons 4 4 (cons 0 94000 (cons 0 0 (cons 377346 0 (cons 0 0 (cons 0 47259 (cons 0 0 (cons 0 41535 nil))))))) <|
  .cons 5 5 (cons 0 94000 (cons 0 0 (cons 377346 0 (cons 0 0 (cons 0 47259 (cons 0 0 (cons 0 41535 nil))))))) <|
  .nil

noncomputable def A4_t : Row := (cons 0 0 (cons 0 41994496 (cons 0 0 (cons 0 2656800 (cons 0 0 (cons 1716096 0 nil))))))
noncomputable def A4_x : Row := (cons 99056 0 nil)
noncomputable def A4_p : Row := (cons 6191 0 nil)

theorem A4_n : numsOk 4096 4 1 82 (2 ^ 24) F.tA F.xA F.xA A4_t A4_x A4_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A4_1 : checkOne 4096 4 5 (cst 25 0) 256 14 [9, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] A4_t A4_x A4_p A4 = true := by decide +kernel

theorem A4_pos {a : ℝ} (h : a = (5 / 4 : ℝ)) : ModePos ((1 : ℕ) / (82 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one (R := ℤ)]
  exact modePos_one_at (A := 5) (pipeNums_of_ok A4_n (by norm_num) (by norm_num) (by norm_num)) A4_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
