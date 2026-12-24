-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, A0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def A0 : Form :=
  .cons 0 0 (cons 15065027 0 (cons 0 0 (cons 72289816 0 (cons 0 0 (cons 0 94744916 (cons 0 0 (cons 61529046 0 nil))))))) <|
  .cons 0 3 (cons 6251735 0 (cons 0 0 (cons 0 33116224 (cons 0 0 (cons 31134852 0 (cons 0 0 (cons 0 4514185 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 25757060 (cons 0 0 (cons 9008173 0 (cons 0 0 (cons 0 4785492 (cons 0 0 (cons 0 5736202 nil)))))))) <|
  .cons 1 1 (cons 15065027 0 (cons 0 0 (cons 72289816 0 (cons 0 0 (cons 0 94744916 (cons 0 0 (cons 61529046 0 nil))))))) <|
  .cons 1 2 (cons 0 6251735 (cons 0 0 (cons 33116224 0 (cons 0 0 (cons 0 31134852 (cons 0 0 (cons 4514185 0 nil))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 25757060 (cons 0 0 (cons 9008173 0 (cons 0 0 (cons 0 4785492 (cons 0 0 (cons 0 5736202 nil)))))))) <|
  .cons 2 2 (cons 0 381948 (cons 0 0 (cons 1674587 0 (cons 0 0 (cons 553047 0 (cons 0 0 (cons 0 176890 nil))))))) <|
  .cons 2 5 (cons 0 0 (cons 1676743 0 (cons 0 0 (cons 0 3982559 (cons 0 0 (cons 2285785 0 (cons 0 0 (cons 409118 0 nil)))))))) <|
  .cons 3 3 (cons 0 381948 (cons 0 0 (cons 1674587 0 (cons 0 0 (cons 553047 0 (cons 0 0 (cons 0 176890 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 1676743 (cons 0 0 (cons 3982559 0 (cons 0 0 (cons 0 2285785 (cons 0 0 (cons 0 409118 nil)))))))) <|
  .cons 4 4 (cons 0 1325935 (cons 0 0 (cons 8672493 0 (cons 0 0 (cons 0 3620759 (cons 0 0 (cons 1659445 0 nil))))))) <|
  .cons 5 5 (cons 0 1325935 (cons 0 0 (cons 8672493 0 (cons 0 0 (cons 0 3620759 (cons 0 0 (cons 1659445 0 nil))))))) <|
  .nil

noncomputable def A0_t : Row := (cons 0 0 (cons 0 167977984 (cons 0 0 (cons 0 10627200 (cons 0 0 (cons 6864384 0 nil))))))
noncomputable def A0_x : Row := (cons 99056 0 nil)
noncomputable def A0_p : Row := (cons 99056 0 nil)

theorem A0_n : numsOk 1048576 1 1 82 (2 ^ 24) F.tA F.xA F.xA A0_t A0_x A0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A0_1 : checkOne 1048576 1 0 (cst 0 0) 256 14 [18, 15, 12, 13, 14, 11, 12, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 13, 10, 8, 9, 6, 6, 5] A0_t A0_x A0_p A0 = true := by decide +kernel

theorem A0_pos {a : ℝ} (h : a = (0 : ℝ)) : ModePos ((1 : ℕ) / (82 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one (R := ℤ)]
  exact modePos_one_at (A := 0) (pipeNums_of_ok A0_n (by norm_num) (by norm_num) (by norm_num)) A0_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
