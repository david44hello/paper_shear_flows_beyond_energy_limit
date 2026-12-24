-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# A wavevector with a weight, C0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def C0 : Form :=
  .cons 0 0 (cons 22638477196 0 (cons 0 0 (cons 0 29709570663 (cons 0 0 (cons 8760374277 0 nil))))) <|
  .cons 0 3 (cons 0 118297605 (cons 0 0 (cons 123908601 0 (cons 0 0 (cons 0 2827477 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 3228172963 0 (cons 0 0 (cons 0 12622132098 (cons 0 0 (cons 8326868540 0 nil)))))) <|
  .cons 0 6 (cons 0 106064393 (cons 0 0 (cons 221201783 0 (cons 0 0 (cons 0 110792825 nil))))) <|
  .cons 0 8 (cons 0 1089556263 (cons 0 0 (cons 572365569 0 (cons 0 0 (cons 430946594 0 nil))))) <|
  .cons 1 1 (cons 22638477196 0 (cons 0 0 (cons 0 29709570663 (cons 0 0 (cons 8760374277 0 nil))))) <|
  .cons 1 2 (cons 118297605 0 (cons 0 0 (cons 0 123908601 (cons 0 0 (cons 2827477 0 nil))))) <|
  .cons 1 5 (cons 0 0 (cons 3228172963 0 (cons 0 0 (cons 0 12622132098 (cons 0 0 (cons 8326868540 0 nil)))))) <|
  .cons 1 7 (cons 0 106064393 (cons 0 0 (cons 221201783 0 (cons 0 0 (cons 0 110792825 nil))))) <|
  .cons 1 9 (cons 0 1089556263 (cons 0 0 (cons 572365569 0 (cons 0 0 (cons 430946594 0 nil))))) <|
  .cons 2 2 (cons 0 20335021 (cons 0 0 (cons 0 87478553 (cons 0 0 (cons 174342219 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 3526525 0 (cons 0 0 (cons 0 37354907 (cons 0 0 (cons 34835714 0 nil)))))) <|
  .cons 2 7 (cons 0 290766 (cons 0 0 (cons 0 3384231 (cons 0 0 (cons 3928612 0 nil))))) <|
  .cons 2 9 (cons 0 2736674 (cons 0 0 (cons 0 1943347 (cons 0 0 (cons 5528337 0 nil))))) <|
  .cons 3 3 (cons 0 20335021 (cons 0 0 (cons 0 87478553 (cons 0 0 (cons 174342219 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 3526525 (cons 0 0 (cons 37354907 0 (cons 0 0 (cons 0 34835714 nil)))))) <|
  .cons 3 6 (cons 290766 0 (cons 0 0 (cons 3384231 0 (cons 0 0 (cons 0 3928612 nil))))) <|
  .cons 3 8 (cons 2736674 0 (cons 0 0 (cons 1943347 0 (cons 0 0 (cons 0 5528337 nil))))) <|
  .cons 4 4 (cons 0 162295358 (cons 0 0 (cons 536262376 0 (cons 0 0 (cons 0 137753625 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 0 29201873 (cons 0 0 (cons 72383999 0 (cons 0 0 (cons 0 44314039 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 0 59782009 (cons 0 0 (cons 174104059 0 (cons 0 0 (cons 0 88984767 nil)))))) <|
  .cons 5 5 (cons 0 162295358 (cons 0 0 (cons 536262376 0 (cons 0 0 (cons 0 137753625 nil))))) <|
  .cons 5 7 (cons 0 0 (cons 0 29201873 (cons 0 0 (cons 72383999 0 (cons 0 0 (cons 0 44314039 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 0 59782009 (cons 0 0 (cons 174104059 0 (cons 0 0 (cons 0 88984767 nil)))))) <|
  .cons 6 6 (cons 13169407 0 (cons 0 0 (cons 0 2556407 (cons 0 0 (cons 6439162 0 nil))))) <|
  .cons 6 8 (cons 0 3631083 (cons 0 0 (cons 0 846973 (cons 0 0 (cons 2146760 0 nil))))) <|
  .cons 7 7 (cons 13169407 0 (cons 0 0 (cons 0 2556407 (cons 0 0 (cons 6439162 0 nil))))) <|
  .cons 7 9 (cons 0 3631083 (cons 0 0 (cons 0 846973 (cons 0 0 (cons 2146760 0 nil))))) <|
  .cons 8 8 (cons 20382218 0 (cons 0 0 (cons 0 11835094 (cons 0 0 (cons 1821110 0 nil))))) <|
  .cons 9 9 (cons 20382218 0 (cons 0 0 (cons 0 11835094 (cons 0 0 (cons 1821110 0 nil))))) <|
  .nil

noncomputable def C0_t : Row := nil
noncomputable def C0_x : Row := nil
noncomputable def C0_p : Row := nil
noncomputable def C0_z : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 0 9 (cons 0 0 (cons 13 0 (cons 0 0 (cons 0 5 (cons 0 0 (cons 2 0 (cons 0 0 (cons 0 1 nil))))))))))), (cons 62 0 (cons 0 0 (cons 0 300 (cons 0 0 (cons 360 0 (cons 0 0 (cons 0 152 (cons 0 0 (cons 30 0 nil))))))))), nil, (cons 0 0 (cons 0 31 (cons 0 0 (cons 225 0 (cons 0 0 (cons 0 300 (cons 0 0 (cons 133 0 (cons 0 0 (cons 0 27 nil)))))))))), nil⟩
noncomputable def C0_l : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 0 13 (cons 0 0 (cons 15 0 (cons 0 0 (cons 0 12 (cons 0 0 (cons 10 0 nil))))))))), (cons 150 0 (cons 0 0 (cons 0 720 (cons 0 0 (cons 684 0 (cons 0 0 (cons 0 240 nil))))))), nil, (cons 0 0 (cons 0 75 (cons 0 0 (cons 540 0 (cons 0 0 (cons 0 570 (cons 0 0 (cons 210 0 nil)))))))), nil⟩

theorem C0_n : numsOk 1073741824 1 1 1 (1) nil nil nil C0_t C0_x C0_p = true := by decide +kernel

theorem C0_zok : PD.sixOk 1 64 P0.D P0.zRow C0_z = true := by decide +kernel

theorem C0_lok : PD.sixOk 1 8 (P0.D * 1 * P0.d ^ 2) (P0.lRow 1 1 0) C0_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C0_1 : checkTen 1073741824 1 0 1048576 (cst 0 0) 512 19 [1, 1, 8, 8, 4, 4, 32, 32, 32, 32] [90, 75, 63, 52, 43, 36, 40, 33, 27, 21, 18, 14] C0_t C0_x C0_p C0_z C0_l C0 = true := by decide +kernel

theorem C0_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P0.a (zU P0.gx) (zV P0.gm) (zP P0.gp P0.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P0.a P0.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P0.a P0.gm P0.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P0.a P0.gp P0.gm P0.gx) :=
  PD.modePosW_of_ok (P := P0) (vn := 1) (vd := 1) (k := 0) (M := 64) (M' := 8) P0_ok (pipeNums_of_ok C0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C0_zok C0_lok C0_1 (by change 0 = 0 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 1048576 * 64 * 8 * 1 = 1073741824 * 1 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L1005
