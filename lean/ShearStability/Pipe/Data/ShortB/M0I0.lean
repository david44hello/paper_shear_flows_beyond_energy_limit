-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 0, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m0i0 : Form :=
  .cons 0 0 (cons 0 347537398 (cons 0 0 (cons 1593825631 0 (cons 0 0 (cons 0 1776667426 (cons 0 0 (cons 570600667 0 nil))))))) <|
  .cons 0 2 (cons 2634667123 0 (cons 0 0 (cons 0 3313178864 (cons 0 0 (cons 672990202 0 (cons 0 0 (cons 189733773 0 nil))))))) <|
  .cons 0 3 (cons 3774043523 0 (cons 0 0 (cons 0 17655862017 (cons 0 0 (cons 22735838352 0 (cons 0 0 (cons 0 8838207084 nil))))))) <|
  .cons 1 1 (cons 0 347537398 (cons 0 0 (cons 1593825631 0 (cons 0 0 (cons 0 1776667426 (cons 0 0 (cons 570600667 0 nil))))))) <|
  .cons 1 2 (cons 0 3774043523 (cons 0 0 (cons 17655862017 0 (cons 0 0 (cons 0 22735838352 (cons 0 0 (cons 8838207084 0 nil))))))) <|
  .cons 1 3 (cons 2634667123 0 (cons 0 0 (cons 0 3313178864 (cons 0 0 (cons 672990202 0 (cons 0 0 (cons 189733773 0 nil))))))) <|
  .cons 2 2 (cons 3358209410 0 (cons 0 0 (cons 0 5268028590 (cons 0 0 (cons 8213255431 0 (cons 0 0 (cons 0 4363581183 nil))))))) <|
  .cons 3 3 (cons 3358209410 0 (cons 0 0 (cons 0 5268028590 (cons 0 0 (cons 8213255431 0 (cons 0 0 (cons 0 4363581183 nil))))))) <|
  .cons 4 4 (cons 0 7216106 (cons 0 0 (cons 36872775 0 (cons 0 0 (cons 0 2896981 (cons 0 0 (cons 0 212720 nil))))))) <|
  .cons 5 5 (cons 0 7216106 (cons 0 0 (cons 36872775 0 (cons 0 0 (cons 0 2896981 (cons 0 0 (cons 0 212720 nil))))))) <|
  .nil

noncomputable def m0i0_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m0i0_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m0i0_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m0i0_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m0i0_t m0i0_x m0i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i0_1 : checkZero 327680 8 0 (cst 0 64) 256 24 [60, 37, 30, 33, 36, 33, 20, 7] m0i0_t m0i0_x m0i0_p m0i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i0_2 : checkZero 327680 8 16 (cst 192 0) 256 24 [33, 20, 22, 18, 20, 30, 24, 20, 22, 18, 15, 14] m0i0_t m0i0_x m0i0_p m0i0 = true := by decide +kernel

theorem m0i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (2 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((0 : ℕ) : ℤ) := by
  rw [Nat.cast_zero]
  exact modePos_zero_on (A := 0) (H := 8) (pipeNums_of_ok m0i0_n (by norm_num) (by norm_num) (by norm_num)) m0i0_1 m0i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
