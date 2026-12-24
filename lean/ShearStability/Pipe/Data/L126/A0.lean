-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# One wavevector, A0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L126

open ShearStability.Tube Row

noncomputable def A0 : Form :=
  .cons 0 0 (cons 16725966 0 (cons 0 0 (cons 96467485 0 (cons 0 0 (cons 0 61784015 (cons 0 0 (cons 8611417 0 nil))))))) <|
  .cons 0 3 (cons 6686049 0 (cons 0 0 (cons 0 21297851 (cons 0 0 (cons 0 13848176 (cons 0 0 (cons 29128349 0 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 22765329 (cons 0 0 (cons 0 44591985 (cons 0 0 (cons 40736214 0 (cons 0 0 (cons 0 2988136 nil)))))))) <|
  .cons 1 1 (cons 16725966 0 (cons 0 0 (cons 96467485 0 (cons 0 0 (cons 0 61784015 (cons 0 0 (cons 8611417 0 nil))))))) <|
  .cons 1 2 (cons 0 6686049 (cons 0 0 (cons 21297851 0 (cons 0 0 (cons 13848176 0 (cons 0 0 (cons 0 29128349 nil))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 22765329 (cons 0 0 (cons 0 44591985 (cons 0 0 (cons 40736214 0 (cons 0 0 (cons 0 2988136 nil)))))))) <|
  .cons 2 2 (cons 0 593966 (cons 0 0 (cons 3806811 0 (cons 0 0 (cons 0 1796960 (cons 0 0 (cons 601363 0 nil))))))) <|
  .cons 2 5 (cons 0 0 (cons 1354072 0 (cons 0 0 (cons 0 3537446 (cons 0 0 (cons 0 2022313 (cons 0 0 (cons 5061788 0 nil)))))))) <|
  .cons 3 3 (cons 0 593966 (cons 0 0 (cons 3806811 0 (cons 0 0 (cons 0 1796960 (cons 0 0 (cons 601363 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 1354072 (cons 0 0 (cons 3537446 0 (cons 0 0 (cons 2022313 0 (cons 0 0 (cons 0 5061788 nil)))))))) <|
  .cons 4 4 (cons 0 2246972 (cons 0 0 (cons 15455989 0 (cons 0 0 (cons 0 6043897 (cons 0 0 (cons 0 1091369 nil))))))) <|
  .cons 5 5 (cons 0 2246972 (cons 0 0 (cons 15455989 0 (cons 0 0 (cons 0 6043897 (cons 0 0 (cons 0 1091369 nil))))))) <|
  .nil

noncomputable def A0_t : Row := (cons 0 0 (cons 0 177819624 (cons 0 0 (cons 0 137263536 (cons 0 0 (cons 88773624 0 nil))))))
noncomputable def A0_x : Row := (cons 1106091 0 nil)
noncomputable def A0_p : Row := (cons 1106091 0 nil)

theorem A0_n : numsOk 1310720 1 10 873 (2 ^ 24) F.tA F.xA F.xA A0_t A0_x A0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A0_1 : checkOne 1310720 1 0 (cst 0 0) 256 14 [6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 2, 2, 1] A0_t A0_x A0_p A0 = true := by decide +kernel

theorem A0_pos {a : ℝ} (h : a = (0 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 0) (pipeNums_of_ok A0_n (by norm_num) (by norm_num) (by norm_num)) A0_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L126
