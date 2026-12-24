-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# A wavevector with a weight, B1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def B1 : Form :=
  .cons 0 0 (cons 3106673969878815 0 (cons 0 0 (cons 4999293508058435 0 (cons 0 0 (cons 1841014789443832 0 (cons 0 0 (cons 0 3319367975513226 nil))))))) <|
  .cons 0 2 (cons 556050846209813 0 (cons 0 0 (cons 2631201975501664 0 (cons 0 0 (cons 480040999193408 0 (cons 0 0 (cons 0 264147388624649 nil))))))) <|
  .cons 0 3 (cons 2120260939319845 0 (cons 0 0 (cons 0 16952670004983824 (cons 0 0 (cons 29157652592121892 0 (cons 0 0 (cons 0 14656279601247780 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 3794254326682994 (cons 0 0 (cons 6241624976983172 0 (cons 0 0 (cons 0 12297081690613058 (cons 0 0 (cons 6449007126593258 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 671590906059246 0 (cons 0 0 (cons 0 2004601508537835 (cons 0 0 (cons 2393140826261859 0 (cons 0 0 (cons 0 1135419230778922 nil)))))))) <|
  .cons 0 6 (cons 82332202114079 0 (cons 0 0 (cons 341597573357523 0 (cons 0 0 (cons 0 509479571314297 (cons 0 0 (cons 78547217694700 0 nil))))))) <|
  .cons 0 7 (cons 0 94000618137052 (cons 0 0 (cons 75181727101800 0 (cons 0 0 (cons 183974825761660 0 (cons 0 0 (cons 0 155458241362521 nil))))))) <|
  .cons 0 8 (cons 0 102195692613 (cons 0 0 (cons 0 212365680404 (cons 0 0 (cons 743584312729 0 (cons 0 0 (cons 0 442384500411 nil))))))) <|
  .cons 0 9 (cons 0 26198821535 (cons 0 0 (cons 0 348844038107 (cons 0 0 (cons 514311898567 0 (cons 0 0 (cons 0 124127139822 nil))))))) <|
  .cons 1 1 (cons 3106673969878815 0 (cons 0 0 (cons 4999293508058435 0 (cons 0 0 (cons 1841014789443832 0 (cons 0 0 (cons 0 3319367975513226 nil))))))) <|
  .cons 1 2 (cons 0 2120260939319845 (cons 0 0 (cons 16952670004983824 0 (cons 0 0 (cons 0 29157652592121892 (cons 0 0 (cons 14656279601247780 0 nil))))))) <|
  .cons 1 3 (cons 556050846209813 0 (cons 0 0 (cons 2631201975501664 0 (cons 0 0 (cons 480040999193408 0 (cons 0 0 (cons 0 264147388624649 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 671590906059246 (cons 0 0 (cons 2004601508537835 0 (cons 0 0 (cons 0 2393140826261859 (cons 0 0 (cons 1135419230778922 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 3794254326682994 (cons 0 0 (cons 6241624976983172 0 (cons 0 0 (cons 0 12297081690613058 (cons 0 0 (cons 6449007126593258 0 nil)))))))) <|
  .cons 1 6 (cons 94000618137052 0 (cons 0 0 (cons 0 75181727101800 (cons 0 0 (cons 0 183974825761660 (cons 0 0 (cons 155458241362521 0 nil))))))) <|
  .cons 1 7 (cons 82332202114079 0 (cons 0 0 (cons 341597573357523 0 (cons 0 0 (cons 0 509479571314297 (cons 0 0 (cons 78547217694700 0 nil))))))) <|
  .cons 1 8 (cons 26198821535 0 (cons 0 0 (cons 348844038107 0 (cons 0 0 (cons 0 514311898567 (cons 0 0 (cons 124127139822 0 nil))))))) <|
  .cons 1 9 (cons 0 102195692613 (cons 0 0 (cons 0 212365680404 (cons 0 0 (cons 743584312729 0 (cons 0 0 (cons 0 442384500411 nil))))))) <|
  .cons 2 2 (cons 0 166621085745638 (cons 0 0 (cons 527007847853082 0 (cons 0 0 (cons 2568116092321242 0 (cons 0 0 (cons 0 1383117907822864 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 223549624235241 (cons 0 0 (cons 0 677551553832339 (cons 0 0 (cons 0 103745297430305 (cons 0 0 (cons 46864756860995 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 155749550926898 0 (cons 0 0 (cons 0 226219913721936 (cons 0 0 (cons 1347564463775359 0 (cons 0 0 (cons 0 1196388112811228 nil)))))))) <|
  .cons 2 6 (cons 32836474056320 0 (cons 0 0 (cons 0 19769855944422 (cons 0 0 (cons 0 8104050462044 (cons 0 0 (cons 0 12709401951562 nil))))))) <|
  .cons 2 7 (cons 0 9810114383319 (cons 0 0 (cons 57042938116261 0 (cons 0 0 (cons 0 80007987593230 (cons 0 0 (cons 44774480005069 0 nil))))))) <|
  .cons 2 8 (cons 0 25147875740 (cons 0 0 (cons 40632143933 0 (cons 0 0 (cons 0 14705381538 (cons 0 0 (cons 5351931232 0 nil))))))) <|
  .cons 2 9 (cons 0 20491639683 (cons 0 0 (cons 0 33396052088 (cons 0 0 (cons 105483523134 0 (cons 0 0 (cons 0 41881907102 nil))))))) <|
  .cons 3 3 (cons 0 166621085745638 (cons 0 0 (cons 527007847853082 0 (cons 0 0 (cons 2568116092321242 0 (cons 0 0 (cons 0 1383117907822864 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 155749550926898 (cons 0 0 (cons 226219913721936 0 (cons 0 0 (cons 0 1347564463775359 (cons 0 0 (cons 1196388112811228 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 223549624235241 (cons 0 0 (cons 0 677551553832339 (cons 0 0 (cons 0 103745297430305 (cons 0 0 (cons 46864756860995 0 nil)))))))) <|
  .cons 3 6 (cons 9810114383319 0 (cons 0 0 (cons 0 57042938116261 (cons 0 0 (cons 80007987593230 0 (cons 0 0 (cons 0 44774480005069 nil))))))) <|
  .cons 3 7 (cons 32836474056320 0 (cons 0 0 (cons 0 19769855944422 (cons 0 0 (cons 0 8104050462044 (cons 0 0 (cons 0 12709401951562 nil))))))) <|
  .cons 3 8 (cons 20491639683 0 (cons 0 0 (cons 33396052088 0 (cons 0 0 (cons 0 105483523134 (cons 0 0 (cons 41881907102 0 nil))))))) <|
  .cons 3 9 (cons 0 25147875740 (cons 0 0 (cons 40632143933 0 (cons 0 0 (cons 0 14705381538 (cons 0 0 (cons 5351931232 0 nil))))))) <|
  .cons 4 4 (cons 0 130736251535000 (cons 0 0 (cons 654330339022323 0 (cons 0 0 (cons 727381942175702 0 (cons 0 0 (cons 0 497909576585403 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 0 51865422213110 (cons 0 0 (cons 174349155659739 0 (cons 0 0 (cons 0 112422481004017 (cons 0 0 (cons 0 9344416496225 nil)))))))) <|
  .cons 4 7 (cons 0 0 (cons 0 38729840682078 (cons 0 0 (cons 0 68567570646370 (cons 0 0 (cons 249599260628730 0 (cons 0 0 (cons 0 145800137456566 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 0 8312079044 (cons 0 0 (cons 0 133147425818 (cons 0 0 (cons 288112910339 0 (cons 0 0 (cons 0 142867560908 nil)))))))) <|
  .cons 4 9 (cons 0 0 (cons 71928890691 0 (cons 0 0 (cons 0 181112340244 (cons 0 0 (cons 54134124957 0 (cons 0 0 (cons 50894160995 0 nil)))))))) <|
  .cons 5 5 (cons 0 130736251535000 (cons 0 0 (cons 654330339022323 0 (cons 0 0 (cons 727381942175702 0 (cons 0 0 (cons 0 497909576585403 nil))))))) <|
  .cons 5 6 (cons 0 0 (cons 38729840682078 0 (cons 0 0 (cons 68567570646370 0 (cons 0 0 (cons 0 249599260628730 (cons 0 0 (cons 145800137456566 0 nil)))))))) <|
  .cons 5 7 (cons 0 0 (cons 0 51865422213110 (cons 0 0 (cons 174349155659739 0 (cons 0 0 (cons 0 112422481004017 (cons 0 0 (cons 0 9344416496225 nil)))))))) <|
  .cons 5 8 (cons 0 0 (cons 0 71928890691 (cons 0 0 (cons 181112340244 0 (cons 0 0 (cons 0 54134124957 (cons 0 0 (cons 0 50894160995 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 0 8312079044 (cons 0 0 (cons 0 133147425818 (cons 0 0 (cons 288112910339 0 (cons 0 0 (cons 0 142867560908 nil)))))))) <|
  .cons 6 6 (cons 7674699564094 0 (cons 0 0 (cons 1176015765738 0 (cons 0 0 (cons 0 4353899784175 (cons 0 0 (cons 3929218517118 0 nil))))))) <|
  .cons 6 8 (cons 0 9275250706 (cons 0 0 (cons 224715034 0 (cons 0 0 (cons 9484129622 0 (cons 0 0 (cons 0 1872194771 nil))))))) <|
  .cons 6 9 (cons 0 12763732077 (cons 0 0 (cons 0 4321503153 (cons 0 0 (cons 24383296104 0 (cons 0 0 (cons 0 19480065750 nil))))))) <|
  .cons 7 7 (cons 7674699564094 0 (cons 0 0 (cons 1176015765738 0 (cons 0 0 (cons 0 4353899784175 (cons 0 0 (cons 3929218517118 0 nil))))))) <|
  .cons 7 8 (cons 12763732077 0 (cons 0 0 (cons 4321503153 0 (cons 0 0 (cons 0 24383296104 (cons 0 0 (cons 19480065750 0 nil))))))) <|
  .cons 7 9 (cons 0 9275250706 (cons 0 0 (cons 224715034 0 (cons 0 0 (cons 9484129622 0 (cons 0 0 (cons 0 1872194771 nil))))))) <|
  .cons 8 8 (cons 8219497 0 (cons 0 0 (cons 2642256 0 (cons 0 0 (cons 0 22759241 (cons 0 0 (cons 16966839 0 nil))))))) <|
  .cons 9 9 (cons 8219497 0 (cons 0 0 (cons 2642256 0 (cons 0 0 (cons 0 22759241 (cons 0 0 (cons 16966839 0 nil))))))) <|
  .nil

noncomputable def B1_t : Row := (cons 0 0 (cons 0 57843107714039808 nil))
noncomputable def B1_x : Row := (cons 494706144313344 0 (cons 0 0 (cons 0 1195006601723904 (cons 0 0 (cons 0 7593060804329472 (cons 0 0 (cons 87404833828503552 0 (cons 0 0 (cons 0 281765075377717248 (cons 0 0 (cons 416655051860213760 0 (cons 0 0 (cons 0 293310434478391296 (cons 0 0 (cons 79713030383861760 0 nil)))))))))))))))
noncomputable def B1_p : Row := (cons 162677120827392 0 (cons 0 0 (cons 2010116064804864 0 (cons 0 0 (cons 0 19423794410029056 (cons 0 0 (cons 93616118257680384 0 (cons 0 0 (cons 0 236531768289656832 (cons 0 0 (cons 314149999761948672 0 (cons 0 0 (cons 0 207278019918692352 (cons 0 0 (cons 53635092181942272 0 nil)))))))))))))))
noncomputable def B1_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 80 (cons 0 0 (cons 176 0 (cons 0 0 (cons 0 96 (cons 0 0 (cons 0 48 (cons 0 0 (cons 48 0 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 40 (cons 0 0 (cons 448 0 (cons 0 0 (cons 0 816 (cons 0 0 (cons 504 0 (cons 0 0 (cons 0 96 nil))))))))))), (cons 0 2 (cons 0 0 (cons 0 212 (cons 0 0 (cons 910 0 (cons 0 0 (cons 0 1088 (cons 0 0 (cons 392 0 nil))))))))), (cons 0 230 (cons 0 0 (cons 1146 0 (cons 0 0 (cons 0 1522 (cons 0 0 (cons 812 0 (cons 0 0 (cons 0 206 nil))))))))), (cons 0 0 (cons 1 0 (cons 0 0 (cons 154 0 (cons 0 0 (cons 0 751 (cons 0 0 (cons 949 0 (cons 0 0 (cons 0 354 (cons 0 0 (cons 1 0 nil)))))))))))), (cons 0 0 (cons 115 0 (cons 0 0 (cons 0 862 (cons 0 0 (cons 1287 0 (cons 0 0 (cons 0 736 (cons 0 0 (cons 198 0 (cons 0 0 (cons 0 2 nil))))))))))))⟩
noncomputable def B1_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 61440 (cons 0 0 (cons 448096 0 (cons 0 0 (cons 0 993408 (cons 0 0 (cons 1008000 0 (cons 0 0 (cons 0 492960 (cons 0 0 (cons 78912 0 nil))))))))))))), (cons 0 0 (cons 0 0 (cons 0 6120 (cons 0 0 (cons 183488 0 (cons 0 0 (cons 0 264336 (cons 0 0 (cons 116664 0 (cons 0 0 (cons 0 79392 (cons 0 0 (cons 39456 0 nil))))))))))))), (cons 0 172110 (cons 0 0 (cons 773052 0 (cons 0 0 (cons 0 668674 (cons 0 0 (cons 69844 0 (cons 0 0 (cons 0 6260 (cons 0 0 (cons 11508 0 nil))))))))))), (cons 0 91186 (cons 0 0 (cons 796910 0 (cons 0 0 (cons 0 1803878 (cons 0 0 (cons 2067920 0 (cons 0 0 (cons 0 1138678 (cons 0 0 (cons 243312 0 nil))))))))))), (cons 0 0 (cons 86055 0 (cons 0 0 (cons 0 585684 (cons 0 0 (cons 1111843 0 (cons 0 0 (cons 0 1217681 (cons 0 0 (cons 764058 0 (cons 0 0 (cons 0 164395 (cons 0 0 (cons 1644 0 nil)))))))))))))), (cons 0 0 (cons 45593 0 (cons 0 0 (cons 0 499836 (cons 0 0 (cons 1253865 0 (cons 0 0 (cons 0 1646920 (cons 0 0 (cons 1075896 0 (cons 0 0 (cons 0 291820 (cons 0 0 (cons 822 0 nil))))))))))))))⟩

theorem B1_n : numsOk 43980465111040 2 5 411 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B1_t B1_x B1_p = true := by decide +kernel

theorem B1_zok : PD.sixOk 2 128 P1.D P1.zRow B1_z = true := by decide +kernel

theorem B1_lok : PD.sixOk 2 210432 (P1.D * 411 * P1.d ^ 2) (P1.lRow 5 411 1) B1_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B1_1 : checkTen 43980465111040 2 1 268435456 (cst 1 0) 512 24 [1, 1, 4, 4, 4, 4, 32, 32, 32768, 32768] [15, 16, 13, 14, 11, 12, 13, 10, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4] B1_t B1_x B1_p B1_z B1_l B1 = true := by decide +kernel

theorem B1_pos : ModePosW ((5 : ℕ) / (411 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P1.a (zU P1.gx) (zV P1.gm) (zP P1.gp P1.gm)
    (lU ((5 : ℕ) / (411 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P1.a P1.gx) (lV ((5 : ℕ) / (411 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P1.a P1.gm P1.gx) (lP ((5 : ℕ) / (411 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P1.a P1.gp P1.gm P1.gx) :=
  PD.modePosW_of_ok (P := P1) (vn := 5) (vd := 411) (k := 1) (M := 128) (M' := 210432) P1_ok (pipeNums_of_ok B1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B1_zok B1_lok B1_1 (by change 1 = 1 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 268435456 * 128 * 210432 * 5 = 43980465111040 * 2 ^ 2 * 411; norm_num)

end ShearStability.Cert.PipeData.L628
