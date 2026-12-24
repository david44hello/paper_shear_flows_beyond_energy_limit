-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 9, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m9i0 : Form :=
  .cons 0 0 (cons 0 28069653 (cons 0 0 (cons 41584799 0 (cons 0 0 (cons 19447109 0 (cons 0 0 (cons 0 28501582 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 382250305 0 (cons 0 0 (cons 0 1387311177 (cons 0 0 (cons 1817924631 0 (cons 0 0 (cons 0 756881776 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 313725302 0 (cons 0 0 (cons 0 986781528 (cons 0 0 (cons 867382056 0 (cons 0 0 (cons 0 193838433 nil)))))))) <|
  .cons 0 4 (cons 0 144331305 (cons 0 0 (cons 448183012 0 (cons 0 0 (cons 0 552286831 (cons 0 0 (cons 223685495 0 nil))))))) <|
  .cons 0 5 (cons 81084 0 (cons 0 0 (cons 0 271698 (cons 0 0 (cons 0 1198107 (cons 0 0 (cons 1415759 0 nil))))))) <|
  .cons 1 1 (cons 0 28069653 (cons 0 0 (cons 41584799 0 (cons 0 0 (cons 19447109 0 (cons 0 0 (cons 0 28501582 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 313725302 (cons 0 0 (cons 986781528 0 (cons 0 0 (cons 0 867382056 (cons 0 0 (cons 193838433 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 382250305 0 (cons 0 0 (cons 0 1387311177 (cons 0 0 (cons 1817924631 0 (cons 0 0 (cons 0 756881776 nil)))))))) <|
  .cons 1 4 (cons 0 81084 (cons 0 0 (cons 271698 0 (cons 0 0 (cons 1198107 0 (cons 0 0 (cons 0 1415759 nil))))))) <|
  .cons 1 5 (cons 0 144331305 (cons 0 0 (cons 448183012 0 (cons 0 0 (cons 0 552286831 (cons 0 0 (cons 223685495 0 nil))))))) <|
  .cons 2 2 (cons 0 554652715 (cons 0 0 (cons 156068166 0 (cons 0 0 (cons 0 3647546897 (cons 0 0 (cons 5813686789 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 243878407 0 (cons 0 0 (cons 0 1082446039 (cons 0 0 (cons 1354425156 0 (cons 0 0 (cons 0 666872276 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 85802013 (cons 0 0 (cons 1596882158 0 (cons 0 0 (cons 0 2935567946 (cons 0 0 (cons 1426240369 0 nil)))))))) <|
  .cons 3 3 (cons 0 554652715 (cons 0 0 (cons 156068166 0 (cons 0 0 (cons 0 3647546897 (cons 0 0 (cons 5813686789 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 85802013 0 (cons 0 0 (cons 0 1596882158 (cons 0 0 (cons 2935567946 0 (cons 0 0 (cons 0 1426240369 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 243878407 0 (cons 0 0 (cons 0 1082446039 (cons 0 0 (cons 1354425156 0 (cons 0 0 (cons 0 666872276 nil)))))))) <|
  .cons 4 4 (cons 0 43700339 (cons 0 0 (cons 20551632 0 (cons 0 0 (cons 69107275 0 (cons 0 0 (cons 14873782 0 nil))))))) <|
  .cons 5 5 (cons 0 43700339 (cons 0 0 (cons 20551632 0 (cons 0 0 (cons 69107275 0 (cons 0 0 (cons 14873782 0 nil))))))) <|
  .nil

noncomputable def m9i0_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m9i0_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m9i0_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m9i0_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m9i0_t m9i0_x m9i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m9i0_1 : checkHigh 327680 8 9 0 (cst 0 256) 256 24 [81, 50, 31, 25, 20, 12, 13, 9, 8, 5, 2] m9i0_t m9i0_x m9i0_p m9i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m9i0_2 : checkHigh 327680 8 9 32 (cst 768 0) 256 24 [81, 50, 31, 25, 20, 12, 9, 9, 9, 7, 3] m9i0_t m9i0_x m9i0_p m9i0 = true := by decide +kernel

theorem m9i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((9 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m9i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m9i0_1 m9i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
