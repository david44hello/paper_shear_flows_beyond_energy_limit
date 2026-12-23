-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, A6
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def A6 : Form :=
  .cons 0 0 (cons 260503 0 (cons 0 0 (cons 1279466 0 (cons 0 0 (cons 0 939029 (cons 0 0 (cons 136199 0 nil))))))) <|
  .cons 0 2 (cons 1201111 0 (cons 0 0 (cons 14038388 0 (cons 0 0 (cons 0 5831406 (cons 0 0 (cons 1974894 0 nil))))))) <|
  .cons 0 3 (cons 4534109 0 (cons 0 0 (cons 0 30430726 (cons 0 0 (cons 45581298 0 (cons 0 0 (cons 0 19944877 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 298349 (cons 0 0 (cons 0 207310 (cons 0 0 (cons 0 180350 (cons 0 0 (cons 311488 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 189131 (cons 0 0 (cons 0 280051 (cons 0 0 (cons 1309490 0 (cons 0 0 (cons 0 868473 nil)))))))) <|
  .cons 1 1 (cons 260503 0 (cons 0 0 (cons 1279466 0 (cons 0 0 (cons 0 939029 (cons 0 0 (cons 136199 0 nil))))))) <|
  .cons 1 2 (cons 0 4534109 (cons 0 0 (cons 30430726 0 (cons 0 0 (cons 0 45581298 (cons 0 0 (cons 19944877 0 nil))))))) <|
  .cons 1 3 (cons 1201111 0 (cons 0 0 (cons 14038388 0 (cons 0 0 (cons 0 5831406 (cons 0 0 (cons 1974894 0 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 189131 0 (cons 0 0 (cons 280051 0 (cons 0 0 (cons 0 1309490 (cons 0 0 (cons 868473 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 298349 (cons 0 0 (cons 0 207310 (cons 0 0 (cons 0 180350 (cons 0 0 (cons 311488 0 nil)))))))) <|
  .cons 2 2 (cons 0 4786141 (cons 0 0 (cons 61436793 0 (cons 0 0 (cons 167911 0 (cons 0 0 (cons 16157510 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 105394 0 (cons 0 0 (cons 0 3977996 (cons 0 0 (cons 0 2297503 (cons 0 0 (cons 2875043 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 1805154 (cons 0 0 (cons 4820886 0 (cons 0 0 (cons 0 189344 (cons 0 0 (cons 0 2742599 nil)))))))) <|
  .cons 3 3 (cons 0 4786141 (cons 0 0 (cons 61436793 0 (cons 0 0 (cons 167911 0 (cons 0 0 (cons 16157510 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 1805154 0 (cons 0 0 (cons 0 4820886 (cons 0 0 (cons 189344 0 (cons 0 0 (cons 2742599 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 105394 0 (cons 0 0 (cons 0 3977996 (cons 0 0 (cons 0 2297503 (cons 0 0 (cons 2875043 0 nil)))))))) <|
  .cons 4 4 (cons 0 82929 (cons 0 0 (cons 223224 0 (cons 0 0 (cons 86927 0 (cons 0 0 (cons 0 74210 nil))))))) <|
  .cons 5 5 (cons 0 82929 (cons 0 0 (cons 223224 0 (cons 0 0 (cons 86927 0 (cons 0 0 (cons 0 74210 nil))))))) <|
  .nil

noncomputable def A6_t : Row := (cons 0 0 (cons 0 167977984 (cons 0 0 (cons 0 10627200 (cons 0 0 (cons 6864384 0 nil))))))
noncomputable def A6_x : Row := (cons 1584896 0 nil)
noncomputable def A6_p : Row := (cons 6191 0 nil)

theorem A6_n : numsOk 256 16 1 82 (2 ^ 24) F.tA F.xA F.xA A6_t A6_x A6_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A6_1 : checkOne 256 16 30 (cst 900 0) 256 14 [33, 20, 16, 18, 15, 16, 13, 14, 11, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 5, 5] A6_t A6_x A6_p A6 = true := by decide +kernel

theorem A6_pos {a : ℝ} (h : a = (15 / 8 : ℝ)) : ModePos ((1 : ℕ) / (82 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one (R := ℤ)]
  exact modePos_one_at (A := 30) (pipeNums_of_ok A6_n (by norm_num) (by norm_num) (by norm_num)) A6_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
