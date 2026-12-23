-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# A wavevector with a weight, C5
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def C5 : Form :=
  .cons 0 0 (cons 1132387217883240576 0 (cons 0 0 (cons 0 2216480574576843776 (cons 0 0 (cons 1192897494995684352 0 nil))))) <|
  .cons 0 2 (cons 251335625450132576 0 (cons 0 0 (cons 744340073199948928 0 (cons 0 0 (cons 728643271103261696 0 nil))))) <|
  .cons 0 3 (cons 0 155410285359200640 (cons 0 0 (cons 0 254129945413421600 (cons 0 0 (cons 422717385924536704 0 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 16931856808137114 0 (cons 0 0 (cons 0 74637513944744128 (cons 0 0 (cons 0 11997361402139770 nil)))))) <|
  .cons 0 5 (cons 0 0 (cons 0 103978199691163648 (cons 0 0 (cons 203398306281038112 0 (cons 0 0 (cons 0 97413663586374512 nil)))))) <|
  .cons 0 6 (cons 183602493544647 0 (cons 0 0 (cons 0 190664039623022 (cons 0 0 (cons 425719646935 0 nil))))) <|
  .cons 0 7 (cons 0 530067330727530 (cons 0 0 (cons 1094779664591074 0 (cons 0 0 (cons 0 561897635064611 nil))))) <|
  .cons 0 8 (cons 324641411679 0 (cons 0 0 (cons 0 301382925442 (cons 0 0 (cons 7067386272 0 nil))))) <|
  .cons 0 9 (cons 0 37875178275 (cons 0 0 (cons 84122994355 0 (cons 0 0 (cons 0 41811572197 nil))))) <|
  .cons 1 1 (cons 1132387217883240576 0 (cons 0 0 (cons 0 2216480574576843776 (cons 0 0 (cons 1192897494995684352 0 nil))))) <|
  .cons 1 2 (cons 155410285359200640 0 (cons 0 0 (cons 254129945413421600 0 (cons 0 0 (cons 0 422717385924536704 nil))))) <|
  .cons 1 3 (cons 251335625450132576 0 (cons 0 0 (cons 744340073199948928 0 (cons 0 0 (cons 728643271103261696 0 nil))))) <|
  .cons 1 4 (cons 0 0 (cons 103978199691163648 0 (cons 0 0 (cons 0 203398306281038112 (cons 0 0 (cons 97413663586374512 0 nil)))))) <|
  .cons 1 5 (cons 0 0 (cons 16931856808137114 0 (cons 0 0 (cons 0 74637513944744128 (cons 0 0 (cons 0 11997361402139770 nil)))))) <|
  .cons 1 6 (cons 530067330727530 0 (cons 0 0 (cons 0 1094779664591074 (cons 0 0 (cons 561897635064611 0 nil))))) <|
  .cons 1 7 (cons 183602493544647 0 (cons 0 0 (cons 0 190664039623022 (cons 0 0 (cons 425719646935 0 nil))))) <|
  .cons 1 8 (cons 37875178275 0 (cons 0 0 (cons 0 84122994355 (cons 0 0 (cons 41811572197 0 nil))))) <|
  .cons 1 9 (cons 324641411679 0 (cons 0 0 (cons 0 301382925442 (cons 0 0 (cons 7067386272 0 nil))))) <|
  .cons 2 2 (cons 0 210041344589673760 (cons 0 0 (cons 0 3910091574833833984 (cons 0 0 (cons 14366079048014854144 0 nil))))) <|
  .cons 2 4 (cons 0 0 (cons 0 35279069814629404 (cons 0 0 (cons 36845256612797184 0 (cons 0 0 (cons 0 545608111562266176 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 373321129072149376 0 (cons 0 0 (cons 0 951302798709830656 (cons 0 0 (cons 599225839498405760 0 nil)))))) <|
  .cons 2 6 (cons 3719211816551 0 (cons 0 0 (cons 90584151893252 0 (cons 0 0 (cons 0 143535402429830 nil))))) <|
  .cons 2 7 (cons 95935302767833 0 (cons 0 0 (cons 87478786278865 0 (cons 0 0 (cons 0 131683731957631 nil))))) <|
  .cons 2 8 (cons 144646629766 0 (cons 0 0 (cons 0 390459535173 (cons 0 0 (cons 462611977033 0 nil))))) <|
  .cons 2 9 (cons 0 133220158828 (cons 0 0 (cons 1147269816680 0 (cons 0 0 (cons 0 1059366215718 nil))))) <|
  .cons 3 3 (cons 0 210041344589673760 (cons 0 0 (cons 0 3910091574833833984 (cons 0 0 (cons 14366079048014854144 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 373321129072149376 (cons 0 0 (cons 951302798709830656 0 (cons 0 0 (cons 0 599225839498405760 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 0 35279069814629404 (cons 0 0 (cons 36845256612797184 0 (cons 0 0 (cons 0 545608111562266176 nil)))))) <|
  .cons 3 6 (cons 0 95935302767833 (cons 0 0 (cons 0 87478786278865 (cons 0 0 (cons 131683731957631 0 nil))))) <|
  .cons 3 7 (cons 3719211816551 0 (cons 0 0 (cons 90584151893252 0 (cons 0 0 (cons 0 143535402429830 nil))))) <|
  .cons 3 8 (cons 133220158828 0 (cons 0 0 (cons 0 1147269816680 (cons 0 0 (cons 1059366215718 0 nil))))) <|
  .cons 3 9 (cons 144646629766 0 (cons 0 0 (cons 0 390459535173 (cons 0 0 (cons 462611977033 0 nil))))) <|
  .cons 4 4 (cons 0 17421095862286882 (cons 0 0 (cons 27322005374558040 0 (cons 0 0 (cons 15074885337004106 0 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 91560048199341 0 (cons 0 0 (cons 0 280199355452233 (cons 0 0 (cons 191896019874086 0 nil)))))) <|
  .cons 4 7 (cons 0 0 (cons 0 39774389584000 (cons 0 0 (cons 73492393437146 0 (cons 0 0 (cons 0 29268073663335 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 0 74734524233 (cons 0 0 (cons 336076466759 0 (cons 0 0 (cons 0 274705738678 nil)))))) <|
  .cons 4 9 (cons 0 0 (cons 0 35277879985 (cons 0 0 (cons 210850437795 0 (cons 0 0 (cons 0 190626254938 nil)))))) <|
  .cons 5 5 (cons 0 17421095862286882 (cons 0 0 (cons 27322005374558040 0 (cons 0 0 (cons 15074885337004106 0 nil))))) <|
  .cons 5 6 (cons 0 0 (cons 39774389584000 0 (cons 0 0 (cons 0 73492393437146 (cons 0 0 (cons 29268073663335 0 nil)))))) <|
  .cons 5 7 (cons 0 0 (cons 91560048199341 0 (cons 0 0 (cons 0 280199355452233 (cons 0 0 (cons 191896019874086 0 nil)))))) <|
  .cons 5 8 (cons 0 0 (cons 35277879985 0 (cons 0 0 (cons 0 210850437795 (cons 0 0 (cons 190626254938 0 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 0 74734524233 (cons 0 0 (cons 336076466759 0 (cons 0 0 (cons 0 274705738678 nil)))))) <|
  .cons 6 6 (cons 887675056075 0 (cons 0 0 (cons 0 172927683554 (cons 0 0 (cons 434214364250 0 nil))))) <|
  .cons 6 8 (cons 0 86552957 (cons 0 0 (cons 72569971 0 (cons 0 0 (cons 0 57552524 nil))))) <|
  .cons 6 9 (cons 0 36052254 (cons 0 0 (cons 141311651 0 (cons 0 0 (cons 0 140540913 nil))))) <|
  .cons 7 7 (cons 887675056075 0 (cons 0 0 (cons 0 172927683554 (cons 0 0 (cons 434214364250 0 nil))))) <|
  .cons 7 8 (cons 36052254 0 (cons 0 0 (cons 0 141311651 (cons 0 0 (cons 140540913 0 nil))))) <|
  .cons 7 9 (cons 0 86552957 (cons 0 0 (cons 72569971 0 (cons 0 0 (cons 0 57552524 nil))))) <|
  .cons 8 8 (cons 98940 0 (cons 0 0 (cons 0 186458 (cons 0 0 (cons 187643 0 nil))))) <|
  .cons 9 9 (cons 98940 0 (cons 0 0 (cons 0 186458 (cons 0 0 (cons 187643 0 nil))))) <|
  .nil

noncomputable def C5_t : Row := nil
noncomputable def C5_x : Row := nil
noncomputable def C5_p : Row := nil
noncomputable def C5_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 59392 (cons 0 0 (cons 283648 0 (cons 0 0 (cons 0 357376 (cons 0 0 (cons 139264 0 (cons 0 0 (cons 0 6144 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 19456 (cons 0 0 (cons 246272 0 (cons 0 0 (cons 0 574976 (cons 0 0 (cons 514048 0 (cons 0 0 (cons 0 165888 nil))))))))))), (cons 0 700 (cons 0 0 (cons 0 6800 (cons 0 0 (cons 31700 0 (cons 0 0 (cons 0 37100 (cons 0 0 (cons 12900 0 nil))))))))), (cons 0 4200 (cons 0 0 (cons 30200 0 (cons 0 0 (cons 0 70850 (cons 0 0 (cons 67550 0 (cons 0 0 (cons 0 22700 nil))))))))), (cons 0 0 (cons 350 0 (cons 0 0 (cons 3650 0 (cons 0 0 (cons 0 21800 (cons 0 0 (cons 28100 0 (cons 0 0 (cons 0 10250 (cons 0 0 (cons 0 50 nil)))))))))))), (cons 0 0 (cons 2100 0 (cons 0 0 (cons 0 23125 (cons 0 0 (cons 63050 0 (cons 0 0 (cons 0 66125 (cons 0 0 (cons 25450 0 (cons 0 0 (cons 0 1350 nil))))))))))))⟩
noncomputable def C5_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 618031104 (cons 0 0 (cons 2372998144 0 (cons 0 0 (cons 0 1934636032 (cons 0 0 (cons 212869120 0 (cons 0 0 (cons 0 3840000 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 516525056 (cons 0 0 (cons 3686572544 0 (cons 0 0 (cons 0 6675981824 (cons 0 0 (cons 3718666240 0 (cons 0 0 (cons 0 103680000 nil))))))))))), (cons 6525700 0 (cons 0 0 (cons 0 134093200 (cons 0 0 (cons 361726100 0 (cons 0 0 (cons 0 234541100 (cons 0 0 (cons 8062500 0 nil))))))))), (cons 0 33549800 (cons 0 0 (cons 309076600 0 (cons 0 0 (cons 0 666822050 (cons 0 0 (cons 414135550 0 (cons 0 0 (cons 0 14187500 nil))))))))), (cons 0 0 (cons 0 3262850 (cons 0 0 (cons 85481250 0 (cons 0 0 (cons 0 262815400 (cons 0 0 (cons 181607300 0 (cons 0 0 (cons 0 5177450 (cons 0 0 (cons 0 31250 nil)))))))))))), (cons 0 0 (cons 16774900 0 (cons 0 0 (cons 0 244417925 (cons 0 0 (cons 615687850 0 (cons 0 0 (cons 0 443862525 (cons 0 0 (cons 49083850 0 (cons 0 0 (cons 0 843750 nil))))))))))))⟩

theorem C5_n : numsOk 687194767360000 16 1 1 (1) nil nil nil C5_t C5_x C5_p = true := by decide +kernel

theorem C5_zok : PD.sixOk 16 3200 P5.D P5.zRow C5_z = true := by decide +kernel

theorem C5_lok : PD.sixOk 16 819200 (P5.D * 1 * P5.d ^ 2) (P5.lRow 1 1 0) C5_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C5_1 : checkTen 687194767360000 16 25 33554432 (cst 625 0) 512 20 [8, 8, 1, 1, 16, 16, 4096, 4096, 16777216, 16777216] [90, 75, 47, 39, 43, 36, 40, 33, 27, 22, 18, 15, 11, 12, 4] C5_t C5_x C5_p C5_z C5_l C5 = true := by decide +kernel

theorem C5_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P5.a (zU P5.gx) (zV P5.gm) (zP P5.gp P5.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P5.a P5.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P5.a P5.gm P5.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P5.a P5.gp P5.gm P5.gx) :=
  PD.modePosW_of_ok (P := P5) (vn := 1) (vd := 1) (k := 0) (M := 3200) (M' := 819200) P5_ok (pipeNums_of_ok C5_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C5_zok C5_lok C5_1 (by change 625 = 25 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 33554432 * 3200 * 819200 * 1 = 687194767360000 * 16 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L1005
