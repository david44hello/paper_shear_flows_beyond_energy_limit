-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# One wavevector, E4
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def E4 : Form :=
  .cons 0 0 (cons 2599384 0 (cons 0 0 (cons 32789187 0 (cons 0 0 (cons 0 31751109 (cons 0 0 (cons 9661604 0 nil))))))) <|
  .cons 0 2 (cons 1165324 0 (cons 0 0 (cons 20271636 0 (cons 0 0 (cons 0 15248301 (cons 0 0 (cons 7563681 0 nil))))))) <|
  .cons 0 3 (cons 4654876 0 (cons 0 0 (cons 0 34764081 (cons 0 0 (cons 54235863 0 (cons 0 0 (cons 0 24441718 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 5899866 (cons 0 0 (cons 0 1345915 (cons 0 0 (cons 0 6646019 (cons 0 0 (cons 7099442 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 5840831 (cons 0 0 (cons 537941 0 (cons 0 0 (cons 21254172 0 (cons 0 0 (cons 0 16513129 nil)))))))) <|
  .cons 1 1 (cons 2599384 0 (cons 0 0 (cons 32789187 0 (cons 0 0 (cons 0 31751109 (cons 0 0 (cons 9661604 0 nil))))))) <|
  .cons 1 2 (cons 0 4654876 (cons 0 0 (cons 34764081 0 (cons 0 0 (cons 0 54235863 (cons 0 0 (cons 24441718 0 nil))))))) <|
  .cons 1 3 (cons 1165324 0 (cons 0 0 (cons 20271636 0 (cons 0 0 (cons 0 15248301 (cons 0 0 (cons 7563681 0 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 5840831 0 (cons 0 0 (cons 0 537941 (cons 0 0 (cons 0 21254172 (cons 0 0 (cons 16513129 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 5899866 (cons 0 0 (cons 0 1345915 (cons 0 0 (cons 0 6646019 (cons 0 0 (cons 7099442 0 nil)))))))) <|
  .cons 2 2 (cons 0 503784 (cons 0 0 (cons 5454601 0 (cons 0 0 (cons 0 1584610 (cons 0 0 (cons 2456110 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 553110 (cons 0 0 (cons 0 2460044 (cons 0 0 (cons 0 5312605 (cons 0 0 (cons 4359905 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 2492875 (cons 0 0 (cons 7046901 0 (cons 0 0 (cons 0 749644 (cons 0 0 (cons 0 3770455 nil)))))))) <|
  .cons 3 3 (cons 0 503784 (cons 0 0 (cons 5454601 0 (cons 0 0 (cons 0 1584610 (cons 0 0 (cons 2456110 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 2492875 0 (cons 0 0 (cons 0 7046901 (cons 0 0 (cons 749644 0 (cons 0 0 (cons 3770455 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 553110 (cons 0 0 (cons 0 2460044 (cons 0 0 (cons 0 5312605 (cons 0 0 (cons 4359905 0 nil)))))))) <|
  .cons 4 4 (cons 0 1522491 (cons 0 0 (cons 3258260 0 (cons 0 0 (cons 3299094 0 (cons 0 0 (cons 0 2067671 nil))))))) <|
  .cons 5 5 (cons 0 1522491 (cons 0 0 (cons 3258260 0 (cons 0 0 (cons 3299094 0 (cons 0 0 (cons 0 2067671 nil))))))) <|
  .nil

noncomputable def E4_t : Row := (cons 0 0 (cons 0 213385216 nil))
noncomputable def E4_x : Row := nil
noncomputable def E4_p : Row := nil

theorem E4_n : numsOk 1310720 1 5 407 (2 ^ 21) tB nil nil E4_t E4_x E4_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem E4_1 : checkOne 1310720 1 2 (cst 4 0) 256 14 [33, 20, 22, 18, 20, 22, 18, 15, 16, 13, 14, 11, 12, 9, 9, 4] E4_t E4_x E4_p E4 = true := by decide +kernel

theorem E4_pos {a : ℝ} (h : a = (2 : ℝ)) : ModePos ((5 : ℕ) / (407 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 2) (pipeNums_of_ok E4_n (by norm_num) (by norm_num) (by norm_num)) E4_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L628
