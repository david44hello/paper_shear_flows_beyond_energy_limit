-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L314.Profile

/-!
# A wavevector with a weight, C0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L314

open ShearStability.Tube Row

noncomputable def C0 : Form :=
  .cons 0 0 (cons 21451035694 0 (cons 0 0 (cons 0 26364800337 (cons 0 0 (cons 6651182181 0 nil))))) <|
  .cons 0 3 (cons 0 130829343 (cons 0 0 (cons 166150217 0 (cons 0 0 (cons 0 31483845 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 3545247461 0 (cons 0 0 (cons 0 13667260150 (cons 0 0 (cons 9042375585 0 nil)))))) <|
  .cons 0 6 (cons 167547378 0 (cons 0 0 (cons 0 323535065 (cons 0 0 (cons 150678492 0 nil))))) <|
  .cons 0 8 (cons 584284322 0 (cons 0 0 (cons 0 141999778 (cons 0 0 (cons 0 386063829 nil))))) <|
  .cons 1 1 (cons 21451035694 0 (cons 0 0 (cons 0 26364800337 (cons 0 0 (cons 6651182181 0 nil))))) <|
  .cons 1 2 (cons 130829343 0 (cons 0 0 (cons 0 166150217 (cons 0 0 (cons 31483845 0 nil))))) <|
  .cons 1 5 (cons 0 0 (cons 3545247461 0 (cons 0 0 (cons 0 13667260150 (cons 0 0 (cons 9042375585 0 nil)))))) <|
  .cons 1 7 (cons 167547378 0 (cons 0 0 (cons 0 323535065 (cons 0 0 (cons 150678492 0 nil))))) <|
  .cons 1 9 (cons 584284322 0 (cons 0 0 (cons 0 141999778 (cons 0 0 (cons 0 386063829 nil))))) <|
  .cons 2 2 (cons 0 21710767 (cons 0 0 (cons 0 82497386 (cons 0 0 (cons 173391821 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 5670157 0 (cons 0 0 (cons 0 40360976 (cons 0 0 (cons 35980240 0 nil)))))) <|
  .cons 2 7 (cons 511478 0 (cons 0 0 (cons 5935474 0 (cons 0 0 (cons 0 6955094 nil))))) <|
  .cons 2 9 (cons 1189990 0 (cons 0 0 (cons 2430597 0 (cons 0 0 (cons 0 4311937 nil))))) <|
  .cons 3 3 (cons 0 21710767 (cons 0 0 (cons 0 82497386 (cons 0 0 (cons 173391821 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 5670157 (cons 0 0 (cons 40360976 0 (cons 0 0 (cons 0 35980240 nil)))))) <|
  .cons 3 6 (cons 0 511478 (cons 0 0 (cons 0 5935474 (cons 0 0 (cons 6955094 0 nil))))) <|
  .cons 3 8 (cons 0 1189990 (cons 0 0 (cons 0 2430597 (cons 0 0 (cons 4311937 0 nil))))) <|
  .cons 4 4 (cons 0 170493074 (cons 0 0 (cons 582798893 0 (cons 0 0 (cons 0 171138277 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 56152589 0 (cons 0 0 (cons 0 144661606 (cons 0 0 (cons 89240671 0 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 28682556 0 (cons 0 0 (cons 0 81545012 (cons 0 0 (cons 34591399 0 nil)))))) <|
  .cons 5 5 (cons 0 170493074 (cons 0 0 (cons 582798893 0 (cons 0 0 (cons 0 171138277 nil))))) <|
  .cons 5 7 (cons 0 0 (cons 56152589 0 (cons 0 0 (cons 0 144661606 (cons 0 0 (cons 89240671 0 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 28682556 0 (cons 0 0 (cons 0 81545012 (cons 0 0 (cons 34591399 0 nil)))))) <|
  .cons 6 6 (cons 13243608 0 (cons 0 0 (cons 0 1866745 (cons 0 0 (cons 5464984 0 nil))))) <|
  .cons 6 8 (cons 0 3766852 (cons 0 0 (cons 949692 0 (cons 0 0 (cons 94491 0 nil))))) <|
  .cons 7 7 (cons 13243608 0 (cons 0 0 (cons 0 1866745 (cons 0 0 (cons 5464984 0 nil))))) <|
  .cons 7 9 (cons 0 3766852 (cons 0 0 (cons 949692 0 (cons 0 0 (cons 94491 0 nil))))) <|
  .cons 8 8 (cons 6400499 0 (cons 0 0 (cons 0 1041585 (cons 0 0 (cons 0 1125605 nil))))) <|
  .cons 9 9 (cons 6400499 0 (cons 0 0 (cons 0 1041585 (cons 0 0 (cons 0 1125605 nil))))) <|
  .nil

noncomputable def C0_t : Row := nil
noncomputable def C0_x : Row := nil
noncomputable def C0_p : Row := nil
noncomputable def C0_z : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 15 0 (cons 0 0 (cons 0 22 (cons 0 0 (cons 9 0 (cons 0 0 (cons 0 4 (cons 0 0 (cons 2 0 nil))))))))))), (cons 0 98 (cons 0 0 (cons 476 0 (cons 0 0 (cons 0 576 (cons 0 0 (cons 248 0 (cons 0 0 (cons 0 50 nil))))))))), nil, (cons 0 0 (cons 49 0 (cons 0 0 (cons 0 357 (cons 0 0 (cons 480 0 (cons 0 0 (cons 0 217 (cons 0 0 (cons 45 0 nil)))))))))), nil⟩
noncomputable def C0_l : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 22 0 (cons 0 0 (cons 0 27 (cons 0 0 (cons 24 0 (cons 0 0 (cons 0 20 nil))))))))), (cons 0 238 (cons 0 0 (cons 1152 0 (cons 0 0 (cons 0 1116 (cons 0 0 (cons 400 0 nil))))))), nil, (cons 0 0 (cons 119 0 (cons 0 0 (cons 0 864 (cons 0 0 (cons 930 0 (cons 0 0 (cons 0 350 nil)))))))), nil⟩

theorem C0_n : numsOk 1073741824 1 1 1 (1) nil nil nil C0_t C0_x C0_p = true := by decide +kernel

theorem C0_zok : PD.sixOk 1 64 P0.D P0.zRow C0_z = true := by decide +kernel

theorem C0_lok : PD.sixOk 1 8 (P0.D * 1 * P0.d ^ 2) (P0.lRow 1 1 0) C0_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C0_1 : checkTen 1073741824 1 0 1048576 (cst 0 0) 512 19 [1, 1, 8, 8, 4, 4, 32, 32, 64, 64] [90, 75, 63, 52, 43, 36, 40, 33, 27, 21, 18, 14] C0_t C0_x C0_p C0_z C0_l C0 = true := by decide +kernel

theorem C0_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P0.a (zU P0.gx) (zV P0.gm) (zP P0.gp P0.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P0.a P0.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P0.a P0.gm P0.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P0.a P0.gp P0.gm P0.gx) :=
  PD.modePosW_of_ok (P := P0) (vn := 1) (vd := 1) (k := 0) (M := 64) (M' := 8) P0_ok (pipeNums_of_ok C0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C0_zok C0_lok C0_1 (by change 0 = 0 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 1048576 * 64 * 8 * 1 = 1073741824 * 1 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L314
