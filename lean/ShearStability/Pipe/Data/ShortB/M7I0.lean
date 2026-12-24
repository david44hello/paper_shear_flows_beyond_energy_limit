-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 7, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m7i0 : Form :=
  .cons 0 0 (cons 0 27594891 (cons 0 0 (cons 33586540 0 (cons 0 0 (cons 49307419 0 (cons 0 0 (cons 0 49964121 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 429547139 0 (cons 0 0 (cons 0 1765138539 (cons 0 0 (cons 2658765420 0 (cons 0 0 (cons 0 1256178285 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 531906116 0 (cons 0 0 (cons 0 1867366294 (cons 0 0 (cons 1905340946 0 (cons 0 0 (cons 0 569204409 nil)))))))) <|
  .cons 0 4 (cons 0 114695811 (cons 0 0 (cons 384203555 0 (cons 0 0 (cons 0 554792219 (cons 0 0 (cons 262171231 0 nil))))))) <|
  .cons 0 5 (cons 441496 0 (cons 0 0 (cons 0 2331712 (cons 0 0 (cons 653785 0 (cons 0 0 (cons 1284728 0 nil))))))) <|
  .cons 1 1 (cons 0 27594891 (cons 0 0 (cons 33586540 0 (cons 0 0 (cons 49307419 0 (cons 0 0 (cons 0 49964121 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 531906116 (cons 0 0 (cons 1867366294 0 (cons 0 0 (cons 0 1905340946 (cons 0 0 (cons 569204409 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 429547139 0 (cons 0 0 (cons 0 1765138539 (cons 0 0 (cons 2658765420 0 (cons 0 0 (cons 0 1256178285 nil)))))))) <|
  .cons 1 4 (cons 0 441496 (cons 0 0 (cons 2331712 0 (cons 0 0 (cons 0 653785 (cons 0 0 (cons 0 1284728 nil))))))) <|
  .cons 1 5 (cons 0 114695811 (cons 0 0 (cons 384203555 0 (cons 0 0 (cons 0 554792219 (cons 0 0 (cons 262171231 0 nil))))))) <|
  .cons 2 2 (cons 0 505299595 (cons 0 0 (cons 0 1404934282 (cons 0 0 (cons 1391921207 0 (cons 0 0 (cons 2311593925 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 254689536 0 (cons 0 0 (cons 0 985450441 (cons 0 0 (cons 784423869 0 (cons 0 0 (cons 0 191402675 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 16228183 0 (cons 0 0 (cons 1164534455 0 (cons 0 0 (cons 0 2368807393 (cons 0 0 (cons 1190142325 0 nil)))))))) <|
  .cons 3 3 (cons 0 505299595 (cons 0 0 (cons 0 1404934282 (cons 0 0 (cons 1391921207 0 (cons 0 0 (cons 2311593925 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 16228183 (cons 0 0 (cons 0 1164534455 (cons 0 0 (cons 2368807393 0 (cons 0 0 (cons 0 1190142325 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 254689536 0 (cons 0 0 (cons 0 985450441 (cons 0 0 (cons 784423869 0 (cons 0 0 (cons 0 191402675 nil)))))))) <|
  .cons 4 4 (cons 0 43050996 (cons 0 0 (cons 7647426 0 (cons 0 0 (cons 157321914 0 (cons 0 0 (cons 0 70664280 nil))))))) <|
  .cons 5 5 (cons 0 43050996 (cons 0 0 (cons 7647426 0 (cons 0 0 (cons 157321914 0 (cons 0 0 (cons 0 70664280 nil))))))) <|
  .nil

noncomputable def m7i0_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m7i0_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m7i0_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m7i0_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m7i0_t m7i0_x m7i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m7i0_1 : checkHigh 327680 8 7 0 (cst 0 256) 256 24 [60, 50, 31, 25, 20, 16, 13, 14, 11, 9, 7] m7i0_t m7i0_x m7i0_p m7i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m7i0_2 : checkHigh 327680 8 7 32 (cst 768 0) 256 24 [60, 50, 31, 25, 20, 16, 13, 10, 11, 8, 6, 6] m7i0_t m7i0_x m7i0_p m7i0 = true := by decide +kernel

theorem m7i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((7 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m7i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m7i0_1 m7i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
