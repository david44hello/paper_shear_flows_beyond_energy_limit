-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# A wavevector with a weight, C2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def C2 : Form :=
  .cons 0 0 (cons 5696432082758682 0 (cons 0 0 (cons 0 8892082915099019 (cons 0 0 (cons 3734621857751870 0 nil))))) <|
  .cons 0 2 (cons 683100203983286 0 (cons 0 0 (cons 3992390920948662 0 (cons 0 0 (cons 0 2972774388207224 nil))))) <|
  .cons 0 3 (cons 0 368435341189005 (cons 0 0 (cons 778812748466387 0 (cons 0 0 (cons 0 393194781122091 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 787506049497994 0 (cons 0 0 (cons 0 2704287349679884 (cons 0 0 (cons 1578809941966089 0 nil)))))) <|
  .cons 0 5 (cons 0 0 (cons 0 41675340577346 (cons 0 0 (cons 233832828272213 0 (cons 0 0 (cons 0 189528683247537 nil)))))) <|
  .cons 0 6 (cons 1682768133383 0 (cons 0 0 (cons 0 3561206247987 (cons 0 0 (cons 1705931433008 0 nil))))) <|
  .cons 0 7 (cons 7397832310075 0 (cons 0 0 (cons 0 15281610492007 (cons 0 0 (cons 7852527778773 0 nil))))) <|
  .cons 0 8 (cons 0 8658956143 (cons 0 0 (cons 0 1090665949 (cons 0 0 (cons 8985791754 0 nil))))) <|
  .cons 0 9 (cons 33935677199 0 (cons 0 0 (cons 0 24652438360 (cons 0 0 (cons 0 6509662487 nil))))) <|
  .cons 1 1 (cons 5696432082758682 0 (cons 0 0 (cons 0 8892082915099019 (cons 0 0 (cons 3734621857751870 0 nil))))) <|
  .cons 1 2 (cons 368435341189005 0 (cons 0 0 (cons 0 778812748466387 (cons 0 0 (cons 393194781122091 0 nil))))) <|
  .cons 1 3 (cons 683100203983286 0 (cons 0 0 (cons 3992390920948662 0 (cons 0 0 (cons 0 2972774388207224 nil))))) <|
  .cons 1 4 (cons 0 0 (cons 41675340577346 0 (cons 0 0 (cons 0 233832828272213 (cons 0 0 (cons 189528683247537 0 nil)))))) <|
  .cons 1 5 (cons 0 0 (cons 787506049497994 0 (cons 0 0 (cons 0 2704287349679884 (cons 0 0 (cons 1578809941966089 0 nil)))))) <|
  .cons 1 6 (cons 0 7397832310075 (cons 0 0 (cons 15281610492007 0 (cons 0 0 (cons 0 7852527778773 nil))))) <|
  .cons 1 7 (cons 1682768133383 0 (cons 0 0 (cons 0 3561206247987 (cons 0 0 (cons 1705931433008 0 nil))))) <|
  .cons 1 8 (cons 0 33935677199 (cons 0 0 (cons 24652438360 0 (cons 0 0 (cons 6509662487 0 nil))))) <|
  .cons 1 9 (cons 0 8658956143 (cons 0 0 (cons 0 1090665949 (cons 0 0 (cons 8985791754 0 nil))))) <|
  .cons 2 2 (cons 0 612643988176959 (cons 0 0 (cons 1433084947699746 0 (cons 0 0 (cons 2381463642265573 0 nil))))) <|
  .cons 2 4 (cons 0 0 (cons 154934664746239 0 (cons 0 0 (cons 0 1333110376836659 (cons 0 0 (cons 651530371928952 0 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 182736981259603 0 (cons 0 0 (cons 0 321960780328534 (cons 0 0 (cons 146732363277205 0 nil)))))) <|
  .cons 2 6 (cons 0 202227280496 (cons 0 0 (cons 0 3376536246273 (cons 0 0 (cons 3366942294107 0 nil))))) <|
  .cons 2 7 (cons 0 108771487074 (cons 0 0 (cons 0 2528009974060 (cons 0 0 (cons 2590062478065 0 nil))))) <|
  .cons 2 8 (cons 0 1009065862 (cons 0 0 (cons 0 10800187289 (cons 0 0 (cons 11788495138 0 nil))))) <|
  .cons 2 9 (cons 941766420 0 (cons 0 0 (cons 24429637100 0 (cons 0 0 (cons 0 22351080227 nil))))) <|
  .cons 3 3 (cons 0 612643988176959 (cons 0 0 (cons 1433084947699746 0 (cons 0 0 (cons 2381463642265573 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 182736981259603 (cons 0 0 (cons 321960780328534 0 (cons 0 0 (cons 0 146732363277205 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 154934664746239 0 (cons 0 0 (cons 0 1333110376836659 (cons 0 0 (cons 651530371928952 0 nil)))))) <|
  .cons 3 6 (cons 108771487074 0 (cons 0 0 (cons 2528009974060 0 (cons 0 0 (cons 0 2590062478065 nil))))) <|
  .cons 3 7 (cons 0 202227280496 (cons 0 0 (cons 0 3376536246273 (cons 0 0 (cons 3366942294107 0 nil))))) <|
  .cons 3 8 (cons 0 941766420 (cons 0 0 (cons 0 24429637100 (cons 0 0 (cons 22351080227 0 nil))))) <|
  .cons 3 9 (cons 0 1009065862 (cons 0 0 (cons 0 10800187289 (cons 0 0 (cons 11788495138 0 nil))))) <|
  .cons 4 4 (cons 0 45475188754674 (cons 0 0 (cons 97734403058006 0 (cons 0 0 (cons 30457520099646 0 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 409316903625 0 (cons 0 0 (cons 0 1558089137948 (cons 0 0 (cons 1187269017184 0 nil)))))) <|
  .cons 4 7 (cons 0 0 (cons 2060287024209 0 (cons 0 0 (cons 0 5290014435772 (cons 0 0 (cons 3222355823102 0 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 0 634154131 (cons 0 0 (cons 1347570119 0 (cons 0 0 (cons 0 298539261 nil)))))) <|
  .cons 4 9 (cons 0 0 (cons 0 166752713 (cons 0 0 (cons 4051117177 0 (cons 0 0 (cons 0 4799176073 nil)))))) <|
  .cons 5 5 (cons 0 45475188754674 (cons 0 0 (cons 97734403058006 0 (cons 0 0 (cons 30457520099646 0 nil))))) <|
  .cons 5 6 (cons 0 0 (cons 0 2060287024209 (cons 0 0 (cons 5290014435772 0 (cons 0 0 (cons 0 3222355823102 nil)))))) <|
  .cons 5 7 (cons 0 0 (cons 409316903625 0 (cons 0 0 (cons 0 1558089137948 (cons 0 0 (cons 1187269017184 0 nil)))))) <|
  .cons 5 8 (cons 0 0 (cons 166752713 0 (cons 0 0 (cons 0 4051117177 (cons 0 0 (cons 4799176073 0 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 0 634154131 (cons 0 0 (cons 1347570119 0 (cons 0 0 (cons 0 298539261 nil)))))) <|
  .cons 6 6 (cons 55028363022 0 (cons 0 0 (cons 0 9372051854 (cons 0 0 (cons 25120904038 0 nil))))) <|
  .cons 6 8 (cons 0 26460570 (cons 0 0 (cons 0 1720147 (cons 0 0 (cons 9384497 0 nil))))) <|
  .cons 6 9 (cons 1641980 0 (cons 0 0 (cons 0 4540305 (cons 0 0 (cons 0 3254421 nil))))) <|
  .cons 7 7 (cons 55028363022 0 (cons 0 0 (cons 0 9372051854 (cons 0 0 (cons 25120904038 0 nil))))) <|
  .cons 7 8 (cons 0 1641980 (cons 0 0 (cons 4540305 0 (cons 0 0 (cons 3254421 0 nil))))) <|
  .cons 7 9 (cons 0 26460570 (cons 0 0 (cons 0 1720147 (cons 0 0 (cons 9384497 0 nil))))) <|
  .cons 8 8 (cons 108933 0 (cons 0 0 (cons 0 98152 (cons 0 0 (cons 61168 0 nil))))) <|
  .cons 9 9 (cons 108933 0 (cons 0 0 (cons 0 98152 (cons 0 0 (cons 61168 0 nil))))) <|
  .nil

noncomputable def C2_t : Row := nil
noncomputable def C2_x : Row := nil
noncomputable def C2_p : Row := nil
noncomputable def C2_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 1408 0 (cons 0 0 (cons 0 1920 (cons 0 0 (cons 0 1024 (cons 0 0 (cons 2304 0 (cons 0 0 (cons 0 768 nil))))))))))), (cons 0 0 (cons 0 0 (cons 896 0 (cons 0 0 (cons 0 8832 (cons 0 0 (cons 15488 0 (cons 0 0 (cons 0 9856 (cons 0 0 (cons 2304 0 nil))))))))))), (cons 0 120 (cons 0 0 (cons 1650 0 (cons 0 0 (cons 0 5190 (cons 0 0 (cons 5640 0 (cons 0 0 (cons 0 1980 nil))))))))), (cons 880 0 (cons 0 0 (cons 0 4290 (cons 0 0 (cons 5580 0 (cons 0 0 (cons 0 2890 (cons 0 0 (cons 720 0 nil))))))))), (cons 0 0 (cons 60 0 (cons 0 0 (cons 0 1210 (cons 0 0 (cons 4300 0 (cons 0 0 (cons 0 4945 (cons 0 0 (cons 1800 0 (cons 0 0 (cons 0 5 nil)))))))))))), (cons 0 0 (cons 0 440 (cons 0 0 (cons 3235 0 (cons 0 0 (cons 0 4765 (cons 0 0 (cons 2680 0 (cons 0 0 (cons 0 725 (cons 0 0 (cons 15 0 nil))))))))))))⟩
noncomputable def C2_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 1018240 0 (cons 0 0 (cons 1524864 0 (cons 0 0 (cons 0 7103488 (cons 0 0 (cons 3989760 0 (cons 0 0 (cons 0 19200 nil))))))))))), (cons 0 0 (cons 0 0 (cons 4544384 0 (cons 0 0 (cons 0 24010368 (cons 0 0 (cons 30664832 0 (cons 0 0 (cons 0 12042880 (cons 0 0 (cons 57600 0 nil))))))))))), (cons 0 425400 (cons 0 0 (cons 5355810 0 (cons 0 0 (cons 0 13124310 (cons 0 0 (cons 8251080 0 (cons 0 0 (cons 0 49500 nil))))))))), (cons 1120240 0 (cons 0 0 (cons 0 5821170 (cons 0 0 (cons 6798060 0 (cons 0 0 (cons 0 3021370 (cons 0 0 (cons 18000 0 nil))))))))), (cons 0 0 (cons 212700 0 (cons 0 0 (cons 0 3996970 (cons 0 0 (cons 10956780 0 (cons 0 0 (cons 0 7289065 (cons 0 0 (cons 75720 0 (cons 0 0 (cons 0 125 nil)))))))))))), (cons 0 0 (cons 0 560120 (cons 0 0 (cons 4454635 0 (cons 0 0 (cons 0 5977685 (cons 0 0 (cons 2943160 0 (cons 0 0 (cons 0 110285 (cons 0 0 (cons 375 0 nil))))))))))))⟩

theorem C2_n : numsOk 6871947673600 8 1 1 (1) nil nil nil C2_t C2_x C2_p = true := by decide +kernel

theorem C2_zok : PD.sixOk 8 640 P2.D P2.zRow C2_z = true := by decide +kernel

theorem C2_lok : PD.sixOk 8 40960 (P2.D * 1 * P2.d ^ 2) (P2.lRow 1 1 0) C2_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C2_1 : checkTen 6871947673600 8 5 8388608 (cst 25 0) 512 20 [2, 2, 1, 1, 4, 4, 512, 512, 262144, 262144] [90, 75, 63, 39, 43, 36, 40, 33, 27, 22, 18, 14, 12] C2_t C2_x C2_p C2_z C2_l C2 = true := by decide +kernel

theorem C2_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P2.a (zU P2.gx) (zV P2.gm) (zP P2.gp P2.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P2.a P2.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P2.a P2.gm P2.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P2.a P2.gp P2.gm P2.gx) :=
  PD.modePosW_of_ok (P := P2) (vn := 1) (vd := 1) (k := 0) (M := 640) (M' := 40960) P2_ok (pipeNums_of_ok C2_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C2_zok C2_lok C2_1 (by change 25 = 5 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 8388608 * 640 * 40960 * 1 = 6871947673600 * 8 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L1005
