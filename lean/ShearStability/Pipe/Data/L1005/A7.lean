-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, A7
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def A7 : Form :=
  .cons 0 0 (cons 0 8353 (cons 0 0 (cons 1692260 0 (cons 0 0 (cons 0 1570651 (cons 0 0 (cons 445588 0 nil))))))) <|
  .cons 0 2 (cons 673356 0 (cons 0 0 (cons 15196615 0 (cons 0 0 (cons 0 10079891 (cons 0 0 (cons 4231675 0 nil))))))) <|
  .cons 0 3 (cons 2922983 0 (cons 0 0 (cons 0 26227587 (cons 0 0 (cons 42084130 0 (cons 0 0 (cons 0 18949751 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 173797 (cons 0 0 (cons 0 274341 (cons 0 0 (cons 0 121453 (cons 0 0 (cons 273496 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 317104 (cons 0 0 (cons 0 47639 (cons 0 0 (cons 1215976 0 (cons 0 0 (cons 0 864936 nil)))))))) <|
  .cons 1 1 (cons 0 8353 (cons 0 0 (cons 1692260 0 (cons 0 0 (cons 0 1570651 (cons 0 0 (cons 445588 0 nil))))))) <|
  .cons 1 2 (cons 0 2922983 (cons 0 0 (cons 26227587 0 (cons 0 0 (cons 0 42084130 (cons 0 0 (cons 18949751 0 nil))))))) <|
  .cons 1 3 (cons 673356 0 (cons 0 0 (cons 15196615 0 (cons 0 0 (cons 0 10079891 (cons 0 0 (cons 4231675 0 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 317104 0 (cons 0 0 (cons 47639 0 (cons 0 0 (cons 0 1215976 (cons 0 0 (cons 864936 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 173797 (cons 0 0 (cons 0 274341 (cons 0 0 (cons 0 121453 (cons 0 0 (cons 273496 0 nil)))))))) <|
  .cons 2 2 (cons 0 7892509 (cons 0 0 (cons 67482301 0 (cons 0 0 (cons 0 7221027 (cons 0 0 (cons 21507598 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 337611 (cons 0 0 (cons 0 2823907 (cons 0 0 (cons 0 2935485 (cons 0 0 (cons 3150298 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 2440690 (cons 0 0 (cons 5553576 0 (cons 0 0 (cons 477282 0 (cons 0 0 (cons 0 3501079 nil)))))))) <|
  .cons 3 3 (cons 0 7892509 (cons 0 0 (cons 67482301 0 (cons 0 0 (cons 0 7221027 (cons 0 0 (cons 21507598 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 2440690 0 (cons 0 0 (cons 0 5553576 (cons 0 0 (cons 0 477282 (cons 0 0 (cons 3501079 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 337611 (cons 0 0 (cons 0 2823907 (cons 0 0 (cons 0 2935485 (cons 0 0 (cons 3150298 0 nil)))))))) <|
  .cons 4 4 (cons 0 75242 (cons 0 0 (cons 160709 0 (cons 0 0 (cons 115937 0 (cons 0 0 (cons 0 57110 nil))))))) <|
  .cons 5 5 (cons 0 75242 (cons 0 0 (cons 160709 0 (cons 0 0 (cons 115937 0 (cons 0 0 (cons 0 57110 nil))))))) <|
  .nil

noncomputable def A7_t : Row := (cons 0 0 (cons 0 167977984 (cons 0 0 (cons 0 10627200 (cons 0 0 (cons 6864384 0 nil))))))
noncomputable def A7_x : Row := (cons 1584896 0 nil)
noncomputable def A7_p : Row := (cons 6191 0 nil)

theorem A7_n : numsOk 256 16 1 82 (2 ^ 24) F.tA F.xA F.xA A7_t A7_x A7_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A7_1 : checkOne 256 16 35 (cst 1225 0) 256 14 [33, 20, 22, 18, 20, 16, 18, 15, 12, 13, 10, 11, 9, 9, 9, 6, 6, 6, 3] A7_t A7_x A7_p A7 = true := by decide +kernel

theorem A7_pos {a : ℝ} (h : a = (35 / 16 : ℝ)) : ModePos ((1 : ℕ) / (82 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one (R := ℤ)]
  exact modePos_one_at (A := 35) (pipeNums_of_ok A7_n (by norm_num) (by norm_num) (by norm_num)) A7_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
