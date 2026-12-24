-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L503.Profile

/-!
# A wavevector with a weight, C0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L503

open ShearStability.Tube Row

noncomputable def C0 : Form :=
  .cons 0 0 (cons 21551369137 0 (cons 0 0 (cons 0 26952043374 (cons 0 0 (cons 7106397077 0 nil))))) <|
  .cons 0 3 (cons 0 116390235 (cons 0 0 (cons 84745449 0 (cons 0 0 (cons 34382728 0 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 3262514760 0 (cons 0 0 (cons 0 12891468428 (cons 0 0 (cons 8558939816 0 nil)))))) <|
  .cons 0 6 (cons 137393005 0 (cons 0 0 (cons 0 263165344 (cons 0 0 (cons 120253902 0 nil))))) <|
  .cons 0 8 (cons 762713204 0 (cons 0 0 (cons 0 288113073 (cons 0 0 (cons 0 409514059 nil))))) <|
  .cons 1 1 (cons 21551369137 0 (cons 0 0 (cons 0 26952043374 (cons 0 0 (cons 7106397077 0 nil))))) <|
  .cons 1 2 (cons 116390235 0 (cons 0 0 (cons 0 84745449 (cons 0 0 (cons 0 34382728 nil))))) <|
  .cons 1 5 (cons 0 0 (cons 3262514760 0 (cons 0 0 (cons 0 12891468428 (cons 0 0 (cons 8558939816 0 nil)))))) <|
  .cons 1 7 (cons 137393005 0 (cons 0 0 (cons 0 263165344 (cons 0 0 (cons 120253902 0 nil))))) <|
  .cons 1 9 (cons 762713204 0 (cons 0 0 (cons 0 288113073 (cons 0 0 (cons 0 409514059 nil))))) <|
  .cons 2 2 (cons 0 20736036 (cons 0 0 (cons 0 85795693 (cons 0 0 (cons 174002743 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 11162524 0 (cons 0 0 (cons 0 64267416 (cons 0 0 (cons 54234844 0 nil)))))) <|
  .cons 2 7 (cons 527558 0 (cons 0 0 (cons 3480824 0 (cons 0 0 (cons 0 4367919 nil))))) <|
  .cons 2 9 (cons 1559182 0 (cons 0 0 (cons 4168780 0 (cons 0 0 (cons 0 6413625 nil))))) <|
  .cons 3 3 (cons 0 20736036 (cons 0 0 (cons 0 85795693 (cons 0 0 (cons 174002743 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 11162524 (cons 0 0 (cons 64267416 0 (cons 0 0 (cons 0 54234844 nil)))))) <|
  .cons 3 6 (cons 0 527558 (cons 0 0 (cons 0 3480824 (cons 0 0 (cons 4367919 0 nil))))) <|
  .cons 3 8 (cons 0 1559182 (cons 0 0 (cons 0 4168780 (cons 0 0 (cons 6413625 0 nil))))) <|
  .cons 4 4 (cons 0 163470401 (cons 0 0 (cons 551986238 0 (cons 0 0 (cons 0 150803949 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 42968905 0 (cons 0 0 (cons 0 110411929 (cons 0 0 (cons 68730351 0 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 39306899 0 (cons 0 0 (cons 0 118939847 (cons 0 0 (cons 59773139 0 nil)))))) <|
  .cons 5 5 (cons 0 163470401 (cons 0 0 (cons 551986238 0 (cons 0 0 (cons 0 150803949 nil))))) <|
  .cons 5 7 (cons 0 0 (cons 42968905 0 (cons 0 0 (cons 0 110411929 (cons 0 0 (cons 68730351 0 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 39306899 0 (cons 0 0 (cons 0 118939847 (cons 0 0 (cons 59773139 0 nil)))))) <|
  .cons 6 6 (cons 13222611 0 (cons 0 0 (cons 0 2350622 (cons 0 0 (cons 6143405 0 nil))))) <|
  .cons 6 8 (cons 0 3525802 (cons 0 0 (cons 0 10416 (cons 0 0 (cons 1201607 0 nil))))) <|
  .cons 7 7 (cons 13222611 0 (cons 0 0 (cons 0 2350622 (cons 0 0 (cons 6143405 0 nil))))) <|
  .cons 7 9 (cons 0 3525802 (cons 0 0 (cons 0 10416 (cons 0 0 (cons 1201607 0 nil))))) <|
  .cons 8 8 (cons 10680326 0 (cons 0 0 (cons 0 4081810 (cons 0 0 (cons 0 687056 nil))))) <|
  .cons 9 9 (cons 10680326 0 (cons 0 0 (cons 0 4081810 (cons 0 0 (cons 0 687056 nil))))) <|
  .nil

noncomputable def C0_t : Row := nil
noncomputable def C0_x : Row := nil
noncomputable def C0_p : Row := nil
noncomputable def C0_z : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 12 0 (cons 0 0 (cons 0 18 (cons 0 0 (cons 8 0 (cons 0 0 (cons 0 3 (cons 0 0 (cons 1 0 nil))))))))))), (cons 0 78 (cons 0 0 (cons 376 0 (cons 0 0 (cons 0 450 (cons 0 0 (cons 192 0 (cons 0 0 (cons 0 40 nil))))))))), nil, (cons 0 0 (cons 39 0 (cons 0 0 (cons 0 282 (cons 0 0 (cons 375 0 (cons 0 0 (cons 0 168 (cons 0 0 (cons 36 0 nil)))))))))), nil⟩
noncomputable def C0_l : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 18 0 (cons 0 0 (cons 0 24 (cons 0 0 (cons 18 0 (cons 0 0 (cons 0 10 nil))))))))), (cons 0 188 (cons 0 0 (cons 900 0 (cons 0 0 (cons 0 864 (cons 0 0 (cons 320 0 nil))))))), nil, (cons 0 0 (cons 94 0 (cons 0 0 (cons 0 675 (cons 0 0 (cons 720 0 (cons 0 0 (cons 0 280 nil)))))))), nil⟩

theorem C0_n : numsOk 1073741824 1 1 1 (1) nil nil nil C0_t C0_x C0_p = true := by decide +kernel

theorem C0_zok : PD.sixOk 1 64 P0.D P0.zRow C0_z = true := by decide +kernel

theorem C0_lok : PD.sixOk 1 8 (P0.D * 1 * P0.d ^ 2) (P0.lRow 1 1 0) C0_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C0_1 : checkTen 1073741824 1 0 1048576 (cst 0 0) 512 19 [1, 1, 8, 8, 4, 4, 32, 32, 32, 32] [90, 75, 63, 52, 43, 36, 40, 33, 27, 21, 18, 14] C0_t C0_x C0_p C0_z C0_l C0 = true := by decide +kernel

theorem C0_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P0.a (zU P0.gx) (zV P0.gm) (zP P0.gp P0.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P0.a P0.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P0.a P0.gm P0.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P0.a P0.gp P0.gm P0.gx) :=
  PD.modePosW_of_ok (P := P0) (vn := 1) (vd := 1) (k := 0) (M := 64) (M' := 8) P0_ok (pipeNums_of_ok C0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C0_zok C0_lok C0_1 (by change 0 = 0 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 1048576 * 64 * 8 * 1 = 1073741824 * 1 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L503
