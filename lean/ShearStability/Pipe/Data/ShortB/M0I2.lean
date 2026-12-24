-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 0, interval 2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m0i2 : Form :=
  .cons 0 0 (cons 0 68299881 (cons 0 0 (cons 227358426 0 (cons 0 0 (cons 0 216599186 (cons 0 0 (cons 60413529 0 nil))))))) <|
  .cons 0 2 (cons 2407740091 0 (cons 0 0 (cons 0 8341432106 (cons 0 0 (cons 11017167473 0 (cons 0 0 (cons 0 4960527445 nil))))))) <|
  .cons 0 3 (cons 472648087 0 (cons 0 0 (cons 0 2659921459 (cons 0 0 (cons 3924432831 0 (cons 0 0 (cons 0 1737160625 nil))))))) <|
  .cons 1 1 (cons 0 68299881 (cons 0 0 (cons 227358426 0 (cons 0 0 (cons 0 216599186 (cons 0 0 (cons 60413529 0 nil))))))) <|
  .cons 1 2 (cons 0 472648087 (cons 0 0 (cons 2659921459 0 (cons 0 0 (cons 0 3924432831 (cons 0 0 (cons 1737160625 0 nil))))))) <|
  .cons 1 3 (cons 2407740091 0 (cons 0 0 (cons 0 8341432106 (cons 0 0 (cons 11017167473 0 (cons 0 0 (cons 0 4960527445 nil))))))) <|
  .cons 2 2 (cons 0 9814204059 (cons 0 0 (cons 18575153124 0 (cons 0 0 (cons 5978507730 0 (cons 0 0 (cons 0 11782936381 nil))))))) <|
  .cons 3 3 (cons 0 9814204059 (cons 0 0 (cons 18575153124 0 (cons 0 0 (cons 5978507730 0 (cons 0 0 (cons 0 11782936381 nil))))))) <|
  .cons 4 4 (cons 0 2695312 (cons 0 0 (cons 50890963 0 (cons 0 0 (cons 0 129466702 (cons 0 0 (cons 107608939 0 nil))))))) <|
  .cons 5 5 (cons 0 2695312 (cons 0 0 (cons 50890963 0 (cons 0 0 (cons 0 129466702 (cons 0 0 (cons 107608939 0 nil))))))) <|
  .nil

noncomputable def m0i2_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m0i2_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m0i2_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m0i2_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m0i2_t m0i2_x m0i2_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i2_1 : checkZero 327680 8 48 (cst 2048 0) 256 24 [33, 20, 22, 18, 20, 22, 24, 15, 16, 13, 10, 11, 9, 9, 7, 7] m0i2_t m0i2_x m0i2_p m0i2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i2_2 : checkZero 327680 8 80 (cst 6144 0) 256 24 [33, 27, 22, 24, 36, 30, 18, 15, 12, 9, 9, 6, 6, 6, 3] m0i2_t m0i2_x m0i2_p m0i2 = true := by decide +kernel

theorem m0i2_pos {a : ℝ} (h1 : (6 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((0 : ℕ) : ℤ) := by
  rw [Nat.cast_zero]
  exact modePos_zero_on (A := 48) (H := 16) (pipeNums_of_ok m0i2_n (by norm_num) (by norm_num) (by norm_num)) m0i2_1 m0i2_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
