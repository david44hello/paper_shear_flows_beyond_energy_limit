-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# A wavevector with a weight, C4
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def C4 : Form :=
  .cons 0 0 (cons 202895452361644 0 (cons 0 0 (cons 0 379782285519488 (cons 0 0 (cons 198185848559775 0 nil))))) <|
  .cons 0 2 (cons 14587096340222 0 (cons 0 0 (cons 40631328800946 0 (cons 0 0 (cons 11937938296700 0 nil))))) <|
  .cons 0 3 (cons 0 5021778162321 (cons 0 0 (cons 0 2335215564673 (cons 0 0 (cons 7932859588349 0 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 18348460132375 0 (cons 0 0 (cons 0 55263047844772 (cons 0 0 (cons 23515668465386 0 nil)))))) <|
  .cons 0 5 (cons 0 0 (cons 0 13977693475316 (cons 0 0 (cons 36020821706713 0 (cons 0 0 (cons 0 21725587376941 nil)))))) <|
  .cons 0 6 (cons 417414077429 0 (cons 0 0 (cons 0 704244823787 (cons 0 0 (cons 288221758592 0 nil))))) <|
  .cons 0 7 (cons 0 389881583814 (cons 0 0 (cons 924401823347 0 (cons 0 0 (cons 0 529037423204 nil))))) <|
  .cons 0 8 (cons 3628922425 0 (cons 0 0 (cons 0 3346322648 (cons 0 0 (cons 37642712 0 nil))))) <|
  .cons 0 9 (cons 595989686 0 (cons 0 0 (cons 15691213 0 (cons 0 0 (cons 0 511023491 nil))))) <|
  .cons 1 1 (cons 202895452361644 0 (cons 0 0 (cons 0 379782285519488 (cons 0 0 (cons 198185848559775 0 nil))))) <|
  .cons 1 2 (cons 5021778162321 0 (cons 0 0 (cons 2335215564673 0 (cons 0 0 (cons 0 7932859588349 nil))))) <|
  .cons 1 3 (cons 14587096340222 0 (cons 0 0 (cons 40631328800946 0 (cons 0 0 (cons 11937938296700 0 nil))))) <|
  .cons 1 4 (cons 0 0 (cons 13977693475316 0 (cons 0 0 (cons 0 36020821706713 (cons 0 0 (cons 21725587376941 0 nil)))))) <|
  .cons 1 5 (cons 0 0 (cons 18348460132375 0 (cons 0 0 (cons 0 55263047844772 (cons 0 0 (cons 23515668465386 0 nil)))))) <|
  .cons 1 6 (cons 389881583814 0 (cons 0 0 (cons 0 924401823347 (cons 0 0 (cons 529037423204 0 nil))))) <|
  .cons 1 7 (cons 417414077429 0 (cons 0 0 (cons 0 704244823787 (cons 0 0 (cons 288221758592 0 nil))))) <|
  .cons 1 8 (cons 0 595989686 (cons 0 0 (cons 0 15691213 (cons 0 0 (cons 511023491 0 nil))))) <|
  .cons 1 9 (cons 3628922425 0 (cons 0 0 (cons 0 3346322648 (cons 0 0 (cons 37642712 0 nil))))) <|
  .cons 2 2 (cons 0 4610246542427 (cons 0 0 (cons 0 16803771027238 (cons 0 0 (cons 106223001503021 0 nil))))) <|
  .cons 2 4 (cons 0 0 (cons 1151095638301 0 (cons 0 0 (cons 0 15570582386468 (cons 0 0 (cons 0 6404013332165 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 12165238161456 0 (cons 0 0 (cons 0 26240529853037 (cons 0 0 (cons 14760536585929 0 nil)))))) <|
  .cons 2 6 (cons 0 3093821493 (cons 0 0 (cons 6727674107 0 (cons 0 0 (cons 0 6149617606 nil))))) <|
  .cons 2 7 (cons 17510650327 0 (cons 0 0 (cons 93813681872 0 (cons 0 0 (cons 0 96977691490 nil))))) <|
  .cons 2 8 (cons 284147462 0 (cons 0 0 (cons 0 101990664 (cons 0 0 (cons 244965722 0 nil))))) <|
  .cons 2 9 (cons 0 165048344 (cons 0 0 (cons 1900468964 0 (cons 0 0 (cons 0 1779656863 nil))))) <|
  .cons 3 3 (cons 0 4610246542427 (cons 0 0 (cons 0 16803771027238 (cons 0 0 (cons 106223001503021 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 12165238161456 (cons 0 0 (cons 26240529853037 0 (cons 0 0 (cons 0 14760536585929 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 1151095638301 0 (cons 0 0 (cons 0 15570582386468 (cons 0 0 (cons 0 6404013332165 nil)))))) <|
  .cons 3 6 (cons 0 17510650327 (cons 0 0 (cons 0 93813681872 (cons 0 0 (cons 96977691490 0 nil))))) <|
  .cons 3 7 (cons 0 3093821493 (cons 0 0 (cons 6727674107 0 (cons 0 0 (cons 0 6149617606 nil))))) <|
  .cons 3 8 (cons 165048344 0 (cons 0 0 (cons 0 1900468964 (cons 0 0 (cons 1779656863 0 nil))))) <|
  .cons 3 9 (cons 284147462 0 (cons 0 0 (cons 0 101990664 (cons 0 0 (cons 244965722 0 nil))))) <|
  .cons 4 4 (cons 0 2540136409064 (cons 0 0 (cons 3455430223743 0 (cons 0 0 (cons 3288960583186 0 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 126414114579 0 (cons 0 0 (cons 0 330894942218 (cons 0 0 (cons 202556581554 0 nil)))))) <|
  .cons 4 7 (cons 0 0 (cons 0 55232101206 (cons 0 0 (cons 149152533364 0 (cons 0 0 (cons 0 90737242981 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 0 631518990 (cons 0 0 (cons 2910848773 0 (cons 0 0 (cons 0 2416754765 nil)))))) <|
  .cons 4 9 (cons 0 0 (cons 0 128059065 (cons 0 0 (cons 1095565221 0 (cons 0 0 (cons 0 1117552436 nil)))))) <|
  .cons 5 5 (cons 0 2540136409064 (cons 0 0 (cons 3455430223743 0 (cons 0 0 (cons 3288960583186 0 nil))))) <|
  .cons 5 6 (cons 0 0 (cons 55232101206 0 (cons 0 0 (cons 0 149152533364 (cons 0 0 (cons 90737242981 0 nil)))))) <|
  .cons 5 7 (cons 0 0 (cons 126414114579 0 (cons 0 0 (cons 0 330894942218 (cons 0 0 (cons 202556581554 0 nil)))))) <|
  .cons 5 8 (cons 0 0 (cons 128059065 0 (cons 0 0 (cons 0 1095565221 (cons 0 0 (cons 1117552436 0 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 0 631518990 (cons 0 0 (cons 2910848773 0 (cons 0 0 (cons 0 2416754765 nil)))))) <|
  .cons 6 6 (cons 3464302818 0 (cons 0 0 (cons 0 546585654 (cons 0 0 (cons 1523433408 0 nil))))) <|
  .cons 6 8 (cons 0 6089104 (cons 0 0 (cons 5934586 0 (cons 0 0 (cons 0 4283547 nil))))) <|
  .cons 6 9 (cons 0 1435790 (cons 0 0 (cons 3847720 0 (cons 0 0 (cons 0 5112196 nil))))) <|
  .cons 7 7 (cons 3464302818 0 (cons 0 0 (cons 0 546585654 (cons 0 0 (cons 1523433408 0 nil))))) <|
  .cons 7 8 (cons 1435790 0 (cons 0 0 (cons 0 3847720 (cons 0 0 (cons 5112196 0 nil))))) <|
  .cons 7 9 (cons 0 6089104 (cons 0 0 (cons 5934586 0 (cons 0 0 (cons 0 4283547 nil))))) <|
  .cons 8 8 (cons 54431 0 (cons 0 0 (cons 0 82073 (cons 0 0 (cons 80298 0 nil))))) <|
  .cons 9 9 (cons 54431 0 (cons 0 0 (cons 0 82073 (cons 0 0 (cons 80298 0 nil))))) <|
  .nil

noncomputable def C4_t : Row := nil
noncomputable def C4_x : Row := nil
noncomputable def C4_p : Row := nil
noncomputable def C4_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 2752 (cons 0 0 (cons 15872 0 (cons 0 0 (cons 0 24256 (cons 0 0 (cons 14016 0 (cons 0 0 (cons 0 2880 nil))))))))))), (cons 0 0 (cons 0 0 (cons 256 0 (cons 0 0 (cons 5088 0 (cons 0 0 (cons 0 15968 (cons 0 0 (cons 16192 0 (cons 0 0 (cons 0 5568 nil))))))))))), (cons 0 730 (cons 0 0 (cons 2400 0 (cons 0 0 (cons 0 880 (cons 0 0 (cons 0 1460 (cons 0 0 (cons 670 0 nil))))))))), (cons 0 810 (cons 0 0 (cons 6680 0 (cons 0 0 (cons 0 16590 (cons 0 0 (cons 16230 0 (cons 0 0 (cons 0 5510 nil))))))))), (cons 0 0 (cons 365 0 (cons 0 0 (cons 0 2015 (cons 0 0 (cons 1560 0 (cons 0 0 (cons 330 0 (cons 0 0 (cons 0 165 (cons 0 0 (cons 0 75 nil)))))))))))), (cons 0 0 (cons 405 0 (cons 0 0 (cons 0 4990 (cons 0 0 (cons 14090 0 (cons 0 0 (cons 0 14825 (cons 0 0 (cons 5465 0 (cons 0 0 (cons 0 145 nil))))))))))))⟩
noncomputable def C4_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 2100416 (cons 0 0 (cons 9711104 0 (cons 0 0 (cons 0 11370688 (cons 0 0 (cons 4036800 0 (cons 0 0 (cons 0 72000 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 644864 (cons 0 0 (cons 6258912 0 (cons 0 0 (cons 0 12834656 (cons 0 0 (cons 7531840 0 (cons 0 0 (cons 0 139200 nil))))))))))), (cons 0 171850 (cons 0 0 (cons 285280 0 (cons 0 0 (cons 818960 0 (cons 0 0 (cons 0 722580 (cons 0 0 (cons 16750 0 nil))))))))), (cons 0 447770 (cons 0 0 (cons 4414040 0 (cons 0 0 (cons 0 9763230 (cons 0 0 (cons 6047990 0 (cons 0 0 (cons 0 137750 nil))))))))), (cons 0 0 (cons 85925 0 (cons 0 0 (cons 0 378055 (cons 0 0 (cons 0 176680 (cons 0 0 (cons 188090 0 (cons 0 0 (cons 111075 0 (cons 0 0 (cons 0 1875 nil)))))))))))), (cons 0 0 (cons 223885 0 (cons 0 0 (cons 0 3360910 (cons 0 0 (cons 8462010 0 (cons 0 0 (cons 0 5793345 (cons 0 0 (cons 359345 0 (cons 0 0 (cons 0 3625 nil))))))))))))⟩

theorem C4_n : numsOk 1717986918400 4 1 1 (1) nil nil nil C4_t C4_x C4_p = true := by decide +kernel

theorem C4_zok : PD.sixOk 4 640 P4.D P4.zRow C4_z = true := by decide +kernel

theorem C4_lok : PD.sixOk 4 10240 (P4.D * 1 * P4.d ^ 2) (P4.lRow 1 1 0) C4_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C4_1 : checkTen 1717986918400 4 5 2097152 (cst 25 0) 512 20 [2, 2, 1, 1, 4, 4, 256, 256, 65536, 65536] [90, 75, 63, 39, 43, 48, 40, 33, 20, 16, 18, 15, 12] C4_t C4_x C4_p C4_z C4_l C4 = true := by decide +kernel

theorem C4_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P4.a (zU P4.gx) (zV P4.gm) (zP P4.gp P4.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P4.a P4.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P4.a P4.gm P4.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P4.a P4.gp P4.gm P4.gx) :=
  PD.modePosW_of_ok (P := P4) (vn := 1) (vd := 1) (k := 0) (M := 640) (M' := 10240) P4_ok (pipeNums_of_ok C4_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C4_zok C4_lok C4_1 (by change 25 = 5 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 2097152 * 640 * 10240 * 1 = 1717986918400 * 4 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L1005
