-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# A wavevector with a weight, C0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def C0 : Form :=
  .cons 0 0 (cons 21006062183 0 (cons 0 0 (cons 0 25242901494 (cons 0 0 (cons 5983041156 0 nil))))) <|
  .cons 0 3 (cons 0 133771772 (cons 0 0 (cons 194906556 0 (cons 0 0 (cons 0 57074179 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 3585520728 0 (cons 0 0 (cons 0 13849122130 (cons 0 0 (cons 9182145372 0 nil)))))) <|
  .cons 0 6 (cons 0 172790883 (cons 0 0 (cons 319527007 0 (cons 0 0 (cons 0 141454813 nil))))) <|
  .cons 0 8 (cons 0 545389973 (cons 0 0 (cons 98146248 0 (cons 0 0 (cons 393395436 0 nil))))) <|
  .cons 1 1 (cons 21006062183 0 (cons 0 0 (cons 0 25242901494 (cons 0 0 (cons 5983041156 0 nil))))) <|
  .cons 1 2 (cons 133771772 0 (cons 0 0 (cons 0 194906556 (cons 0 0 (cons 57074179 0 nil))))) <|
  .cons 1 5 (cons 0 0 (cons 3585520728 0 (cons 0 0 (cons 0 13849122130 (cons 0 0 (cons 9182145372 0 nil)))))) <|
  .cons 1 7 (cons 0 172790883 (cons 0 0 (cons 319527007 0 (cons 0 0 (cons 0 141454813 nil))))) <|
  .cons 1 9 (cons 0 545389973 (cons 0 0 (cons 98146248 0 (cons 0 0 (cons 393395436 0 nil))))) <|
  .cons 2 2 (cons 0 22062328 (cons 0 0 (cons 0 81410738 (cons 0 0 (cons 173351192 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 3056757 0 (cons 0 0 (cons 0 30144264 (cons 0 0 (cons 28358718 0 nil)))))) <|
  .cons 2 7 (cons 0 501077 (cons 0 0 (cons 0 6776739 (cons 0 0 (cons 7826412 0 nil))))) <|
  .cons 2 9 (cons 0 1190897 (cons 0 0 (cons 0 1511593 (cons 0 0 (cons 3371073 0 nil))))) <|
  .cons 3 3 (cons 0 22062328 (cons 0 0 (cons 0 81410738 (cons 0 0 (cons 173351192 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 3056757 (cons 0 0 (cons 30144264 0 (cons 0 0 (cons 0 28358718 nil)))))) <|
  .cons 3 6 (cons 501077 0 (cons 0 0 (cons 6776739 0 (cons 0 0 (cons 0 7826412 nil))))) <|
  .cons 3 8 (cons 1190897 0 (cons 0 0 (cons 1511593 0 (cons 0 0 (cons 0 3371073 nil))))) <|
  .cons 4 4 (cons 0 171756591 (cons 0 0 (cons 592190379 0 (cons 0 0 (cons 0 178206831 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 0 60540448 (cons 0 0 (cons 157834938 0 (cons 0 0 (cons 0 97876346 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 0 26574372 (cons 0 0 (cons 75872394 0 (cons 0 0 (cons 0 31499130 nil)))))) <|
  .cons 5 5 (cons 0 171756591 (cons 0 0 (cons 592190379 0 (cons 0 0 (cons 0 178206831 nil))))) <|
  .cons 5 7 (cons 0 0 (cons 0 60540448 (cons 0 0 (cons 157834938 0 (cons 0 0 (cons 0 97876346 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 0 26574372 (cons 0 0 (cons 75872394 0 (cons 0 0 (cons 0 31499130 nil)))))) <|
  .cons 6 6 (cons 13266140 0 (cons 0 0 (cons 0 1772217 (cons 0 0 (cons 5318852 0 nil))))) <|
  .cons 6 8 (cons 0 3748688 (cons 0 0 (cons 1305049 0 (cons 0 0 (cons 0 276870 nil))))) <|
  .cons 7 7 (cons 13266140 0 (cons 0 0 (cons 0 1772217 (cons 0 0 (cons 5318852 0 nil))))) <|
  .cons 7 9 (cons 0 3748688 (cons 0 0 (cons 1305049 0 (cons 0 0 (cons 0 276870 nil))))) <|
  .cons 8 8 (cons 5743995 0 (cons 0 0 (cons 0 504240 (cons 0 0 (cons 0 1309522 nil))))) <|
  .cons 9 9 (cons 5743995 0 (cons 0 0 (cons 0 504240 (cons 0 0 (cons 0 1309522 nil))))) <|
  .nil

noncomputable def C0_t : Row := nil
noncomputable def C0_x : Row := nil
noncomputable def C0_p : Row := nil
noncomputable def C0_z : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 0 16 (cons 0 0 (cons 24 0 (cons 0 0 (cons 0 10 (cons 0 0 (cons 4 0 (cons 0 0 (cons 0 2 nil))))))))))), (cons 100 0 (cons 0 0 (cons 0 484 (cons 0 0 (cons 582 0 (cons 0 0 (cons 0 248 (cons 0 0 (cons 50 0 nil))))))))), nil, (cons 0 0 (cons 0 50 (cons 0 0 (cons 363 0 (cons 0 0 (cons 0 485 (cons 0 0 (cons 217 0 (cons 0 0 (cons 0 45 nil)))))))))), nil⟩
noncomputable def C0_l : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 0 24 (cons 0 0 (cons 30 0 (cons 0 0 (cons 0 24 (cons 0 0 (cons 20 0 nil))))))))), (cons 242 0 (cons 0 0 (cons 0 1164 (cons 0 0 (cons 1116 0 (cons 0 0 (cons 0 400 nil))))))), nil, (cons 0 0 (cons 0 121 (cons 0 0 (cons 873 0 (cons 0 0 (cons 0 930 (cons 0 0 (cons 350 0 nil)))))))), nil⟩

theorem C0_n : numsOk 1073741824 1 1 1 (1) nil nil nil C0_t C0_x C0_p = true := by decide +kernel

theorem C0_zok : PD.sixOk 1 64 P0.D P0.zRow C0_z = true := by decide +kernel

theorem C0_lok : PD.sixOk 1 8 (P0.D * 1 * P0.d ^ 2) (P0.lRow 1 1 0) C0_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C0_1 : checkTen 1073741824 1 0 1048576 (cst 0 0) 512 19 [1, 1, 8, 8, 4, 4, 32, 32, 64, 64] [90, 75, 63, 52, 43, 36, 40, 33, 27, 21, 18, 14] C0_t C0_x C0_p C0_z C0_l C0 = true := by decide +kernel

theorem C0_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P0.a (zU P0.gx) (zV P0.gm) (zP P0.gp P0.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P0.a P0.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P0.a P0.gm P0.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P0.a P0.gp P0.gm P0.gx) :=
  PD.modePosW_of_ok (P := P0) (vn := 1) (vd := 1) (k := 0) (M := 64) (M' := 8) P0_ok (pipeNums_of_ok C0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C0_zok C0_lok C0_1 (by change 0 = 0 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 1048576 * 64 * 8 * 1 = 1073741824 * 1 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L628
