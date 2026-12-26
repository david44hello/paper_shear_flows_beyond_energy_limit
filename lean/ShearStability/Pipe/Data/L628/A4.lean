-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# One wavevector, A4
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def A4 : Form :=
  .cons 0 0 (cons 3214708 0 (cons 0 0 (cons 26099418 0 (cons 0 0 (cons 0 19141157 (cons 0 0 (cons 2977238 0 nil))))))) <|
  .cons 0 2 (cons 1259489 0 (cons 0 0 (cons 16646850 0 (cons 0 0 (cons 0 6104193 (cons 0 0 (cons 1660216 0 nil))))))) <|
  .cons 0 3 (cons 4942599 0 (cons 0 0 (cons 0 36703718 (cons 0 0 (cons 56153495 0 (cons 0 0 (cons 0 24658374 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 4332617 (cons 0 0 (cons 0 5978199 (cons 0 0 (cons 0 2029232 (cons 0 0 (cons 5528251 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 4077568 (cons 0 0 (cons 0 6741407 (cons 0 0 (cons 28581556 0 (cons 0 0 (cons 0 18159721 nil)))))))) <|
  .cons 1 1 (cons 3214708 0 (cons 0 0 (cons 26099418 0 (cons 0 0 (cons 0 19141157 (cons 0 0 (cons 2977238 0 nil))))))) <|
  .cons 1 2 (cons 0 4942599 (cons 0 0 (cons 36703718 0 (cons 0 0 (cons 0 56153495 (cons 0 0 (cons 24658374 0 nil))))))) <|
  .cons 1 3 (cons 1259489 0 (cons 0 0 (cons 16646850 0 (cons 0 0 (cons 0 6104193 (cons 0 0 (cons 1660216 0 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 4077568 0 (cons 0 0 (cons 6741407 0 (cons 0 0 (cons 0 28581556 (cons 0 0 (cons 18159721 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 4332617 (cons 0 0 (cons 0 5978199 (cons 0 0 (cons 0 2029232 (cons 0 0 (cons 5528251 0 nil)))))))) <|
  .cons 2 2 (cons 0 452182 (cons 0 0 (cons 4690801 0 (cons 0 0 (cons 514941 0 (cons 0 0 (cons 959243 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 261646 0 (cons 0 0 (cons 0 5366023 (cons 0 0 (cons 0 2372064 (cons 0 0 (cons 3531153 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 2633893 (cons 0 0 (cons 6076157 0 (cons 0 0 (cons 572882 0 (cons 0 0 (cons 0 3875453 nil)))))))) <|
  .cons 3 3 (cons 0 452182 (cons 0 0 (cons 4690801 0 (cons 0 0 (cons 514941 0 (cons 0 0 (cons 959243 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 2633893 0 (cons 0 0 (cons 0 6076157 (cons 0 0 (cons 0 572882 (cons 0 0 (cons 3875453 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 261646 0 (cons 0 0 (cons 0 5366023 (cons 0 0 (cons 0 2372064 (cons 0 0 (cons 3531153 0 nil)))))))) <|
  .cons 4 4 (cons 0 1643617 (cons 0 0 (cons 4245121 0 (cons 0 0 (cons 1427390 0 (cons 0 0 (cons 0 1049759 nil))))))) <|
  .cons 5 5 (cons 0 1643617 (cons 0 0 (cons 4245121 0 (cons 0 0 (cons 1427390 0 (cons 0 0 (cons 0 1049759 nil))))))) <|
  .nil

noncomputable def A4_t : Row := (cons 0 0 (cons 0 207531984 (cons 0 0 (cons 0 21201024 (cons 0 0 (cons 13701096 0 nil))))))
noncomputable def A4_x : Row := (cons 196869 0 nil)
noncomputable def A4_p : Row := (cons 196869 0 nil)

theorem A4_n : numsOk 1310720 1 5 411 (2 ^ 24) F.tA F.xA F.xA A4_t A4_x A4_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A4_1 : checkOne 1310720 1 2 (cst 4 0) 256 14 [33, 20, 22, 18, 20, 22, 18, 15, 16, 13, 14, 15, 12, 9, 9] A4_t A4_x A4_p A4 = true := by decide +kernel

theorem A4_pos {a : ℝ} (h : a = (2 : ℝ)) : ModePos ((5 : ℕ) / (411 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 2) (pipeNums_of_ok A4_n (by norm_num) (by norm_num) (by norm_num)) A4_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L628
