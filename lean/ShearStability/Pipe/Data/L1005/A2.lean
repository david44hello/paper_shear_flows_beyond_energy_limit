-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, A2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def A2 : Form :=
  .cons 0 0 (cons 826284 0 (cons 0 0 (cons 2697903 0 (cons 0 0 (cons 0 1281340 (cons 0 0 (cons 313904 0 nil))))))) <|
  .cons 0 2 (cons 539689 0 (cons 0 0 (cons 4568369 0 (cons 0 0 (cons 4181425 0 (cons 0 0 (cons 0 2660406 nil))))))) <|
  .cons 0 3 (cons 3011540 0 (cons 0 0 (cons 0 16978389 (cons 0 0 (cons 20266224 0 (cons 0 0 (cons 0 6592119 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 954534 (cons 0 0 (cons 0 892525 (cons 0 0 (cons 764949 0 (cons 0 0 (cons 0 211956 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 78745 0 (cons 0 0 (cons 0 607923 (cons 0 0 (cons 714681 0 (cons 0 0 (cons 0 218863 nil)))))))) <|
  .cons 1 1 (cons 826284 0 (cons 0 0 (cons 2697903 0 (cons 0 0 (cons 0 1281340 (cons 0 0 (cons 313904 0 nil))))))) <|
  .cons 1 2 (cons 0 3011540 (cons 0 0 (cons 16978389 0 (cons 0 0 (cons 0 20266224 (cons 0 0 (cons 6592119 0 nil))))))) <|
  .cons 1 3 (cons 539689 0 (cons 0 0 (cons 4568369 0 (cons 0 0 (cons 4181425 0 (cons 0 0 (cons 0 2660406 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 78745 (cons 0 0 (cons 607923 0 (cons 0 0 (cons 0 714681 (cons 0 0 (cons 218863 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 954534 (cons 0 0 (cons 0 892525 (cons 0 0 (cons 764949 0 (cons 0 0 (cons 0 211956 nil)))))))) <|
  .cons 2 2 (cons 0 1404681 (cons 0 0 (cons 9608195 0 (cons 0 0 (cons 5649587 0 (cons 0 0 (cons 0 2821217 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 90680 0 (cons 0 0 (cons 0 3312819 (cons 0 0 (cons 1528738 0 (cons 0 0 (cons 0 124185 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 208089 0 (cons 0 0 (cons 0 487135 (cons 0 0 (cons 411252 0 (cons 0 0 (cons 0 7942 nil)))))))) <|
  .cons 3 3 (cons 0 1404681 (cons 0 0 (cons 9608195 0 (cons 0 0 (cons 5649587 0 (cons 0 0 (cons 0 2821217 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 208089 (cons 0 0 (cons 487135 0 (cons 0 0 (cons 0 411252 (cons 0 0 (cons 7942 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 90680 0 (cons 0 0 (cons 0 3312819 (cons 0 0 (cons 1528738 0 (cons 0 0 (cons 0 124185 nil)))))))) <|
  .cons 4 4 (cons 0 102679 (cons 0 0 (cons 584548 0 (cons 0 0 (cons 0 274218 (cons 0 0 (cons 74676 0 nil))))))) <|
  .cons 5 5 (cons 0 102679 (cons 0 0 (cons 584548 0 (cons 0 0 (cons 0 274218 (cons 0 0 (cons 74676 0 nil))))))) <|
  .nil

noncomputable def A2_t : Row := (cons 0 0 (cons 0 83988992 (cons 0 0 (cons 0 5313600 (cons 0 0 (cons 3432192 0 nil))))))
noncomputable def A2_x : Row := (cons 396224 0 nil)
noncomputable def A2_p : Row := (cons 6191 0 nil)

theorem A2_n : numsOk 1024 8 1 82 (2 ^ 24) F.tA F.xA F.xA A2_t A2_x A2_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A2_1 : checkOne 1024 8 5 (cst 25 0) 256 14 [18, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 5, 2] A2_t A2_x A2_p A2 = true := by decide +kernel

theorem A2_pos {a : ℝ} (h : a = (5 / 8 : ℝ)) : ModePos ((1 : ℕ) / (82 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one (R := ℤ)]
  exact modePos_one_at (A := 5) (pipeNums_of_ok A2_n (by norm_num) (by norm_num) (by norm_num)) A2_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
