-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 0, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m0i1 : Form :=
  .cons 0 0 (cons 0 102901891 (cons 0 0 (cons 470572314 0 (cons 0 0 (cons 0 561935086 (cons 0 0 (cons 196628749 0 nil))))))) <|
  .cons 0 2 (cons 1182686406 0 (cons 0 0 (cons 0 1498154492 (cons 0 0 (cons 654185754 0 (cons 0 0 (cons 0 305345065 nil))))))) <|
  .cons 0 3 (cons 2582598844 0 (cons 0 0 (cons 0 11162023698 (cons 0 0 (cons 14090121988 0 (cons 0 0 (cons 0 5503940240 nil))))))) <|
  .cons 1 1 (cons 0 102901891 (cons 0 0 (cons 470572314 0 (cons 0 0 (cons 0 561935086 (cons 0 0 (cons 196628749 0 nil))))))) <|
  .cons 1 2 (cons 0 2582598844 (cons 0 0 (cons 11162023698 0 (cons 0 0 (cons 0 14090121988 (cons 0 0 (cons 5503940240 0 nil))))))) <|
  .cons 1 3 (cons 1182686406 0 (cons 0 0 (cons 0 1498154492 (cons 0 0 (cons 654185754 0 (cons 0 0 (cons 0 305345065 nil))))))) <|
  .cons 2 2 (cons 1201319415 0 (cons 0 0 (cons 4239935826 0 (cons 0 0 (cons 0 1027801805 (cons 0 0 (cons 0 2167726635 nil))))))) <|
  .cons 3 3 (cons 1201319415 0 (cons 0 0 (cons 4239935826 0 (cons 0 0 (cons 0 1027801805 (cons 0 0 (cons 0 2167726635 nil))))))) <|
  .cons 4 4 (cons 0 6102895 (cons 0 0 (cons 34180916 0 (cons 0 0 (cons 0 9198908 (cons 0 0 (cons 7424826 0 nil))))))) <|
  .cons 5 5 (cons 0 6102895 (cons 0 0 (cons 34180916 0 (cons 0 0 (cons 0 9198908 (cons 0 0 (cons 7424826 0 nil))))))) <|
  .nil

noncomputable def m0i1_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m0i1_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m0i1_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m0i1_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m0i1_t m0i1_x m0i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i1_1 : checkZero 327680 8 16 (cst 0 0) 256 24 [33, 20, 16, 13, 14, 11, 12, 13, 14, 15, 16, 13, 14, 15, 16, 15, 6] m0i1_t m0i1_x m0i1_p m0i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m0i1_2 : checkZero 327680 8 48 (cst 2048 0) 256 24 [18, 11, 12, 9, 13, 14, 15, 22, 24, 27, 22, 18, 11, 9, 6, 6, 6, 6, 7] m0i1_t m0i1_x m0i1_p m0i1 = true := by decide +kernel

theorem m0i1_pos {a : ℝ} (h1 : (2 : ℝ) ≤ a) (h2 : a ≤ (6 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((0 : ℕ) : ℤ) := by
  rw [Nat.cast_zero]
  exact modePos_zero_on (A := 16) (H := 16) (pipeNums_of_ok m0i1_n (by norm_num) (by norm_num) (by norm_num)) m0i1_1 m0i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
