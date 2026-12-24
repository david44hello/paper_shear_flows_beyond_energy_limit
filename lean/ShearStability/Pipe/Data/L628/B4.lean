-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# A wavevector with a weight, B4
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def B4 : Form :=
  .cons 0 0 (cons 47185978692752 0 (cons 0 0 (cons 0 94825615234662 (cons 0 0 (cons 151809112275337 0 (cons 0 0 (cons 0 79056307724610 nil))))))) <|
  .cons 0 2 (cons 9647038024342 0 (cons 0 0 (cons 0 6697578373946 (cons 0 0 (cons 60897860900397 0 (cons 0 0 (cons 0 38441675749292 nil))))))) <|
  .cons 0 3 (cons 16963684756301 0 (cons 0 0 (cons 0 101017934458632 (cons 0 0 (cons 136349563724566 0 (cons 0 0 (cons 0 52472625056024 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 46622485278789 (cons 0 0 (cons 116283818512001 0 (cons 0 0 (cons 0 160981651912272 (cons 0 0 (cons 78892395509773 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 6942523282938 (cons 0 0 (cons 5083442285620 0 (cons 0 0 (cons 5664240250748 0 (cons 0 0 (cons 0 4161944361200 nil)))))))) <|
  .cons 0 6 (cons 7294959196378 0 (cons 0 0 (cons 0 27366176961241 (cons 0 0 (cons 33270037026815 0 (cons 0 0 (cons 0 13650545190548 nil))))))) <|
  .cons 0 7 (cons 0 10181620269687 (cons 0 0 (cons 41432325399213 0 (cons 0 0 (cons 0 57049086735421 (cons 0 0 (cons 27764010321286 0 nil))))))) <|
  .cons 0 8 (cons 0 18416600914 (cons 0 0 (cons 90660822843 0 (cons 0 0 (cons 0 144089211774 (cons 0 0 (cons 75862929926 0 nil))))))) <|
  .cons 0 9 (cons 0 8181582146 (cons 0 0 (cons 30222000626 0 (cons 0 0 (cons 0 29634047901 (cons 0 0 (cons 6513967201 0 nil))))))) <|
  .cons 1 1 (cons 47185978692752 0 (cons 0 0 (cons 0 94825615234662 (cons 0 0 (cons 151809112275337 0 (cons 0 0 (cons 0 79056307724610 nil))))))) <|
  .cons 1 2 (cons 0 16963684756301 (cons 0 0 (cons 101017934458632 0 (cons 0 0 (cons 0 136349563724566 (cons 0 0 (cons 52472625056024 0 nil))))))) <|
  .cons 1 3 (cons 9647038024342 0 (cons 0 0 (cons 0 6697578373946 (cons 0 0 (cons 60897860900397 0 (cons 0 0 (cons 0 38441675749292 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 6942523282938 0 (cons 0 0 (cons 0 5083442285620 (cons 0 0 (cons 0 5664240250748 (cons 0 0 (cons 4161944361200 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 46622485278789 (cons 0 0 (cons 116283818512001 0 (cons 0 0 (cons 0 160981651912272 (cons 0 0 (cons 78892395509773 0 nil)))))))) <|
  .cons 1 6 (cons 10181620269687 0 (cons 0 0 (cons 0 41432325399213 (cons 0 0 (cons 57049086735421 0 (cons 0 0 (cons 0 27764010321286 nil))))))) <|
  .cons 1 7 (cons 7294959196378 0 (cons 0 0 (cons 0 27366176961241 (cons 0 0 (cons 33270037026815 0 (cons 0 0 (cons 0 13650545190548 nil))))))) <|
  .cons 1 8 (cons 8181582146 0 (cons 0 0 (cons 0 30222000626 (cons 0 0 (cons 29634047901 0 (cons 0 0 (cons 0 6513967201 nil))))))) <|
  .cons 1 9 (cons 0 18416600914 (cons 0 0 (cons 90660822843 0 (cons 0 0 (cons 0 144089211774 (cons 0 0 (cons 75862929926 0 nil))))))) <|
  .cons 2 2 (cons 0 115105316778 (cons 0 0 (cons 5616910002452 0 (cons 0 0 (cons 11113511883251 0 (cons 0 0 (cons 0 5263604785173 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 1835296523793 (cons 0 0 (cons 7855419900139 0 (cons 0 0 (cons 0 39976384376192 (cons 0 0 (cons 26550695041676 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 282944818484 0 (cons 0 0 (cons 39267724922 0 (cons 0 0 (cons 460900788270 0 (cons 0 0 (cons 0 41560612829 nil)))))))) <|
  .cons 2 6 (cons 412393509841 0 (cons 0 0 (cons 0 1881073092752 (cons 0 0 (cons 0 878813097772 (cons 0 0 (cons 2051168216405 0 nil))))))) <|
  .cons 2 7 (cons 0 1410713930936 (cons 0 0 (cons 12092157893787 0 (cons 0 0 (cons 0 19834681776891 (cons 0 0 (cons 9625293827628 0 nil))))))) <|
  .cons 2 8 (cons 0 2854433545 (cons 0 0 (cons 26226262974 0 (cons 0 0 (cons 0 41692182487 (cons 0 0 (cons 19319688875 0 nil))))))) <|
  .cons 2 9 (cons 0 572891690 (cons 0 0 (cons 0 6150787131 (cons 0 0 (cons 25167427598 0 (cons 0 0 (cons 0 18543879123 nil))))))) <|
  .cons 3 3 (cons 0 115105316778 (cons 0 0 (cons 5616910002452 0 (cons 0 0 (cons 11113511883251 0 (cons 0 0 (cons 0 5263604785173 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 282944818484 (cons 0 0 (cons 0 39267724922 (cons 0 0 (cons 0 460900788270 (cons 0 0 (cons 41560612829 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 1835296523793 (cons 0 0 (cons 7855419900139 0 (cons 0 0 (cons 0 39976384376192 (cons 0 0 (cons 26550695041676 0 nil)))))))) <|
  .cons 3 6 (cons 1410713930936 0 (cons 0 0 (cons 0 12092157893787 (cons 0 0 (cons 19834681776891 0 (cons 0 0 (cons 0 9625293827628 nil))))))) <|
  .cons 3 7 (cons 412393509841 0 (cons 0 0 (cons 0 1881073092752 (cons 0 0 (cons 0 878813097772 (cons 0 0 (cons 2051168216405 0 nil))))))) <|
  .cons 3 8 (cons 572891690 0 (cons 0 0 (cons 6150787131 0 (cons 0 0 (cons 0 25167427598 (cons 0 0 (cons 18543879123 0 nil))))))) <|
  .cons 3 9 (cons 0 2854433545 (cons 0 0 (cons 26226262974 0 (cons 0 0 (cons 0 41692182487 (cons 0 0 (cons 19319688875 0 nil))))))) <|
  .cons 4 4 (cons 0 3350947612757 (cons 0 0 (cons 15919365057933 0 (cons 0 0 (cons 0 8263475113436 (cons 0 0 (cons 1747773160219 0 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 0 1300831099128 (cons 0 0 (cons 9507312148344 0 (cons 0 0 (cons 0 21827215916124 (cons 0 0 (cons 14164119937937 0 nil)))))))) <|
  .cons 4 7 (cons 0 0 (cons 2634046514299 0 (cons 0 0 (cons 0 2396368102134 (cons 0 0 (cons 0 51623726300 (cons 0 0 (cons 0 1205812920386 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 2847026522 0 (cons 0 0 (cons 604142747 0 (cons 0 0 (cons 8083890744 0 (cons 0 0 (cons 0 13881630451 nil)))))))) <|
  .cons 4 9 (cons 0 0 (cons 402856778 0 (cons 0 0 (cons 0 22692426793 (cons 0 0 (cons 58934173801 0 (cons 0 0 (cons 0 36947105950 nil)))))))) <|
  .cons 5 5 (cons 0 3350947612757 (cons 0 0 (cons 15919365057933 0 (cons 0 0 (cons 0 8263475113436 (cons 0 0 (cons 1747773160219 0 nil))))))) <|
  .cons 5 6 (cons 0 0 (cons 0 2634046514299 (cons 0 0 (cons 2396368102134 0 (cons 0 0 (cons 51623726300 0 (cons 0 0 (cons 1205812920386 0 nil)))))))) <|
  .cons 5 7 (cons 0 0 (cons 0 1300831099128 (cons 0 0 (cons 9507312148344 0 (cons 0 0 (cons 0 21827215916124 (cons 0 0 (cons 14164119937937 0 nil)))))))) <|
  .cons 5 8 (cons 0 0 (cons 0 402856778 (cons 0 0 (cons 22692426793 0 (cons 0 0 (cons 0 58934173801 (cons 0 0 (cons 36947105950 0 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 2847026522 0 (cons 0 0 (cons 604142747 0 (cons 0 0 (cons 8083890744 0 (cons 0 0 (cons 0 13881630451 nil)))))))) <|
  .cons 6 6 (cons 1324064396016 0 (cons 0 0 (cons 0 2034966542830 (cons 0 0 (cons 469750057177 0 (cons 0 0 (cons 1284274462389 0 nil))))))) <|
  .cons 6 8 (cons 0 1561940561 (cons 0 0 (cons 3522729142 0 (cons 0 0 (cons 0 2512424098 (cons 0 0 (cons 0 2768461606 nil))))))) <|
  .cons 6 9 (cons 0 4769754124 (cons 0 0 (cons 6154613069 0 (cons 0 0 (cons 0 2415047660 (cons 0 0 (cons 0 3944954708 nil))))))) <|
  .cons 7 7 (cons 1324064396016 0 (cons 0 0 (cons 0 2034966542830 (cons 0 0 (cons 469750057177 0 (cons 0 0 (cons 1284274462389 0 nil))))))) <|
  .cons 7 8 (cons 4769754124 0 (cons 0 0 (cons 0 6154613069 (cons 0 0 (cons 2415047660 0 (cons 0 0 (cons 3944954708 0 nil))))))) <|
  .cons 7 9 (cons 0 1561940561 (cons 0 0 (cons 3522729142 0 (cons 0 0 (cons 0 2512424098 (cons 0 0 (cons 0 2768461606 nil))))))) <|
  .cons 8 8 (cons 5150919 0 (cons 0 0 (cons 0 4729045 (cons 0 0 (cons 4427413 0 (cons 0 0 (cons 4315873 0 nil))))))) <|
  .cons 9 9 (cons 5150919 0 (cons 0 0 (cons 0 4729045 (cons 0 0 (cons 4427413 0 (cons 0 0 (cons 4315873 0 nil))))))) <|
  .nil

noncomputable def B4_t : Row := (cons 0 0 (cons 0 451899279015936 nil))
noncomputable def B4_x : Row := (cons 1932445876224 0 (cons 0 0 (cons 0 4667994537984 (cons 0 0 (cons 0 29660393766912 (cons 0 0 (cons 341425132142592 0 (cons 0 0 (cons 0 1100644825694208 (cons 0 0 (cons 1627558796328960 0 (cons 0 0 (cons 0 1145743884681216 (cons 0 0 (cons 311379024936960 0 nil)))))))))))))))
noncomputable def B4_p : Row := (cons 2541830012928 0 (cons 0 0 (cons 31408063512576 0 (cons 0 0 (cons 0 303496787656704 (cons 0 0 (cons 1462751847776256 0 (cons 0 0 (cons 0 3695808879525888 (cons 0 0 (cons 4908593746280448 0 (cons 0 0 (cons 0 3238719061229568 (cons 0 0 (cons 838048315342848 0 nil)))))))))))))))
noncomputable def B4_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 102 (cons 0 0 (cons 487 0 (cons 0 0 (cons 0 625 (cons 0 0 (cons 258 0 (cons 0 0 (cons 0 18 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 23 (cons 0 0 (cons 378 0 (cons 0 0 (cons 0 985 (cons 0 0 (cons 954 0 (cons 0 0 (cons 0 324 nil))))))))))), (cons 2 0 (cons 0 0 (cons 0 232 (cons 0 0 (cons 754 0 (cons 0 0 (cons 0 798 (cons 0 0 (cons 274 0 nil))))))))), (cons 0 86 (cons 0 0 (cons 634 0 (cons 0 0 (cons 0 1548 (cons 0 0 (cons 1498 0 (cons 0 0 (cons 0 498 nil))))))))), (cons 0 0 (cons 0 1 (cons 0 0 (cons 123 0 (cons 0 0 (cons 0 466 (cons 0 0 (cons 542 0 (cons 0 0 (cons 0 195 (cons 0 0 (cons 0 3 nil)))))))))))), (cons 0 0 (cons 43 0 (cons 0 0 (cons 0 487 (cons 0 0 (cons 1416 0 (cons 0 0 (cons 0 1557 (cons 0 0 (cons 639 0 (cons 0 0 (cons 0 54 nil))))))))))))⟩
noncomputable def B4_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 20213 (cons 0 0 (cons 207181 0 (cons 0 0 (cons 0 597403 (cons 0 0 (cons 803109 0 (cons 0 0 (cons 0 525438 (cons 0 0 (cons 133164 0 nil))))))))))))), (cons 0 0 (cons 0 0 (cons 34132 0 (cons 0 0 (cons 0 179199 (cons 0 0 (cons 332702 0 (cons 0 0 (cons 0 288573 (cons 0 0 (cons 110196 0 (cons 0 0 (cons 0 7398 nil))))))))))))), (cons 0 33006 (cons 0 0 (cons 253987 0 (cons 0 0 (cons 0 662084 (cons 0 0 (cons 795251 0 (cons 0 0 (cons 0 425522 (cons 0 0 (cons 71514 0 nil))))))))))), (cons 0 8022 (cons 0 0 (cons 206356 0 (cons 0 0 (cons 0 755703 (cons 0 0 (cons 989407 0 (cons 0 0 (cons 0 551610 (cons 0 0 (cons 120012 0 nil))))))))))), (cons 0 0 (cons 16503 0 (cons 0 0 (cons 0 198850 (cons 0 0 (cons 730123 0 (cons 0 0 (cons 0 1185863 (cons 0 0 (cons 901326 0 (cons 0 0 (cons 0 284853 (cons 0 0 (cons 22194 0 nil)))))))))))))), (cons 0 0 (cons 4011 0 (cons 0 0 (cons 0 106054 (cons 0 0 (cons 388289 0 (cons 0 0 (cons 0 528198 (cons 0 0 (cons 322257 0 (cons 0 0 (cons 0 79452 (cons 0 0 (cons 0 1233 nil))))))))))))))⟩

theorem B4_n : numsOk 2748779069440 1 5 411 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B4_t B4_x B4_p = true := by decide +kernel

theorem B4_zok : PD.sixOk 1 128 P4.D P4.zRow B4_z = true := by decide +kernel

theorem B4_lok : PD.sixOk 1 26304 (P4.D * 411 * P4.d ^ 2) (P4.lRow 5 411 1) B4_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B4_1 : checkTen 2748779069440 1 2 33554432 (cst 4 0) 512 24 [1, 1, 2, 2, 2, 2, 8, 8, 2048, 2048] [15, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 1] B4_t B4_x B4_p B4_z B4_l B4 = true := by decide +kernel

theorem B4_pos : ModePosW ((5 : ℕ) / (411 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P4.a (zU P4.gx) (zV P4.gm) (zP P4.gp P4.gm)
    (lU ((5 : ℕ) / (411 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P4.a P4.gx) (lV ((5 : ℕ) / (411 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P4.a P4.gm P4.gx) (lP ((5 : ℕ) / (411 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P4.a P4.gp P4.gm P4.gx) :=
  PD.modePosW_of_ok (P := P4) (vn := 5) (vd := 411) (k := 1) (M := 128) (M' := 26304) P4_ok (pipeNums_of_ok B4_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B4_zok B4_lok B4_1 (by change 4 = 2 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 33554432 * 128 * 26304 * 5 = 2748779069440 * 1 ^ 2 * 411; norm_num)

end ShearStability.Cert.PipeData.L628
