-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# A wavevector with a weight, B3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def B3 : Form :=
  .cons 0 0 (cons 208117885100120145920 0 (cons 0 0 (cons 207994165871418998784 0 (cons 0 0 (cons 0 94175057029607374848 (cons 0 0 (cons 0 136220081573588910080 nil))))))) <|
  .cons 0 2 (cons 315412233891580805120 0 (cons 0 0 (cons 2265484198030333181952 0 (cons 0 0 (cons 0 478678496998382632960 (cons 0 0 (cons 0 699066272223192678400 nil))))))) <|
  .cons 0 3 (cons 630031804057880887296 0 (cons 0 0 (cons 0 5294877883995158216704 (cons 0 0 (cons 8803398276816352313344 0 (cons 0 0 (cons 0 4155813885304459755520 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 168825091566935834624 (cons 0 0 (cons 295678234140650635264 0 (cons 0 0 (cons 0 623193092401902387200 (cons 0 0 (cons 403132541555094126592 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 3486210477403007488 (cons 0 0 (cons 0 70487973467393277952 (cons 0 0 (cons 229124185385560375296 0 (cons 0 0 (cons 0 156263083657568485376 nil)))))))) <|
  .cons 0 6 (cons 1008788232128453504 0 (cons 0 0 (cons 0 3723189955404070400 (cons 0 0 (cons 1265061606745105920 0 (cons 0 0 (cons 1389600685192057344 0 nil))))))) <|
  .cons 0 7 (cons 1696841286775621632 0 (cons 0 0 (cons 100944286065369008 0 (cons 0 0 (cons 0 2822010370665743872 (cons 0 0 (cons 764332016688933248 0 nil))))))) <|
  .cons 0 8 (cons 59719509759043 0 (cons 0 0 (cons 78021685737055 0 (cons 0 0 (cons 0 205289521104027 (cons 0 0 (cons 55367621233885 0 nil))))))) <|
  .cons 0 9 (cons 0 72440879837842 (cons 0 0 (cons 184731350343502 0 (cons 0 0 (cons 0 49136391262272 (cons 0 0 (cons 0 67533367714432 nil))))))) <|
  .cons 1 1 (cons 208117885100120145920 0 (cons 0 0 (cons 207994165871418998784 0 (cons 0 0 (cons 0 94175057029607374848 (cons 0 0 (cons 0 136220081573588910080 nil))))))) <|
  .cons 1 2 (cons 0 630031804057880887296 (cons 0 0 (cons 5294877883995158216704 0 (cons 0 0 (cons 0 8803398276816352313344 (cons 0 0 (cons 4155813885304459755520 0 nil))))))) <|
  .cons 1 3 (cons 315412233891580805120 0 (cons 0 0 (cons 2265484198030333181952 0 (cons 0 0 (cons 0 478678496998382632960 (cons 0 0 (cons 0 699066272223192678400 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 3486210477403007488 0 (cons 0 0 (cons 70487973467393277952 0 (cons 0 0 (cons 0 229124185385560375296 (cons 0 0 (cons 156263083657568485376 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 168825091566935834624 (cons 0 0 (cons 295678234140650635264 0 (cons 0 0 (cons 0 623193092401902387200 (cons 0 0 (cons 403132541555094126592 0 nil)))))))) <|
  .cons 1 6 (cons 0 1696841286775621632 (cons 0 0 (cons 0 100944286065369008 (cons 0 0 (cons 2822010370665743872 0 (cons 0 0 (cons 0 764332016688933248 nil))))))) <|
  .cons 1 7 (cons 1008788232128453504 0 (cons 0 0 (cons 0 3723189955404070400 (cons 0 0 (cons 1265061606745105920 0 (cons 0 0 (cons 1389600685192057344 0 nil))))))) <|
  .cons 1 8 (cons 72440879837842 0 (cons 0 0 (cons 0 184731350343502 (cons 0 0 (cons 49136391262272 0 (cons 0 0 (cons 67533367714432 0 nil))))))) <|
  .cons 1 9 (cons 59719509759043 0 (cons 0 0 (cons 78021685737055 0 (cons 0 0 (cons 0 205289521104027 (cons 0 0 (cons 55367621233885 0 nil))))))) <|
  .cons 2 2 (cons 0 528979924518833029120 (cons 0 0 (cons 5820821784585093251072 0 (cons 0 0 (cons 4144678465508865998848 0 (cons 0 0 (cons 0 3300433937351615447040 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 179047983566301822976 (cons 0 0 (cons 0 251560875872076529664 (cons 0 0 (cons 0 503775622999781212160 (cons 0 0 (cons 538966361894101516288 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 90653614412302630912 0 (cons 0 0 (cons 35296950197413351424 0 (cons 0 0 (cons 223158139732053393408 0 (cons 0 0 (cons 0 301816207043946872832 nil)))))))) <|
  .cons 2 6 (cons 0 403125263499684160 (cons 0 0 (cons 0 7318256090424416256 (cons 0 0 (cons 8525318159889841152 0 (cons 0 0 (cons 0 418016610835780160 nil))))))) <|
  .cons 2 7 (cons 1620889635546447872 0 (cons 0 0 (cons 2129707122459432448 0 (cons 0 0 (cons 0 9496003535750729728 (cons 0 0 (cons 4049701555861286400 0 nil))))))) <|
  .cons 2 8 (cons 87192330814706 0 (cons 0 0 (cons 214432756106497 0 (cons 0 0 (cons 0 650449569774972 (cons 0 0 (cons 264949020997336 0 nil))))))) <|
  .cons 2 9 (cons 0 7721153684589 (cons 0 0 (cons 338106698696525 0 (cons 0 0 (cons 0 424186523876725 (cons 0 0 (cons 60910124470549 0 nil))))))) <|
  .cons 3 3 (cons 0 528979924518833029120 (cons 0 0 (cons 5820821784585093251072 0 (cons 0 0 (cons 4144678465508865998848 0 (cons 0 0 (cons 0 3300433937351615447040 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 90653614412302630912 (cons 0 0 (cons 0 35296950197413351424 (cons 0 0 (cons 0 223158139732053393408 (cons 0 0 (cons 301816207043946872832 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 179047983566301822976 (cons 0 0 (cons 0 251560875872076529664 (cons 0 0 (cons 0 503775622999781212160 (cons 0 0 (cons 538966361894101516288 0 nil)))))))) <|
  .cons 3 6 (cons 0 1620889635546447872 (cons 0 0 (cons 0 2129707122459432448 (cons 0 0 (cons 9496003535750729728 0 (cons 0 0 (cons 0 4049701555861286400 nil))))))) <|
  .cons 3 7 (cons 0 403125263499684160 (cons 0 0 (cons 0 7318256090424416256 (cons 0 0 (cons 8525318159889841152 0 (cons 0 0 (cons 0 418016610835780160 nil))))))) <|
  .cons 3 8 (cons 7721153684589 0 (cons 0 0 (cons 0 338106698696525 (cons 0 0 (cons 424186523876725 0 (cons 0 0 (cons 0 60910124470549 nil))))))) <|
  .cons 3 9 (cons 87192330814706 0 (cons 0 0 (cons 214432756106497 0 (cons 0 0 (cons 0 650449569774972 (cons 0 0 (cons 264949020997336 0 nil))))))) <|
  .cons 4 4 (cons 0 7815868723539881984 (cons 0 0 (cons 35522542258990702592 0 (cons 0 0 (cons 41683304911298314240 0 (cons 0 0 (cons 0 43432161101604462592 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 40571534661184784 0 (cons 0 0 (cons 247193883685559168 0 (cons 0 0 (cons 0 1163288835550018048 (cons 0 0 (cons 931213058070366848 0 nil)))))))) <|
  .cons 4 7 (cons 0 0 (cons 0 92555747439140784 (cons 0 0 (cons 1155831248662739200 0 (cons 0 0 (cons 0 1867739371208529920 (cons 0 0 (cons 887276652046194688 0 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 0 3699333546991 (cons 0 0 (cons 50192184032698 0 (cons 0 0 (cons 0 82235623634659 (cons 0 0 (cons 38903722843606 0 nil)))))))) <|
  .cons 4 9 (cons 0 0 (cons 0 1680506314224 (cons 0 0 (cons 0 14658829658219 (cons 0 0 (cons 64398164383080 0 (cons 0 0 (cons 0 48391380439716 nil)))))))) <|
  .cons 5 5 (cons 0 7815868723539881984 (cons 0 0 (cons 35522542258990702592 0 (cons 0 0 (cons 41683304911298314240 0 (cons 0 0 (cons 0 43432161101604462592 nil))))))) <|
  .cons 5 6 (cons 0 0 (cons 92555747439140784 0 (cons 0 0 (cons 0 1155831248662739200 (cons 0 0 (cons 1867739371208529920 0 (cons 0 0 (cons 0 887276652046194688 nil)))))))) <|
  .cons 5 7 (cons 0 0 (cons 40571534661184784 0 (cons 0 0 (cons 247193883685559168 0 (cons 0 0 (cons 0 1163288835550018048 (cons 0 0 (cons 931213058070366848 0 nil)))))))) <|
  .cons 5 8 (cons 0 0 (cons 1680506314224 0 (cons 0 0 (cons 14658829658219 0 (cons 0 0 (cons 0 64398164383080 (cons 0 0 (cons 48391380439716 0 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 0 3699333546991 (cons 0 0 (cons 50192184032698 0 (cons 0 0 (cons 0 82235623634659 (cons 0 0 (cons 38903722843606 0 nil)))))))) <|
  .cons 6 6 (cons 8678732405457628 0 (cons 0 0 (cons 0 8132471767943450 (cons 0 0 (cons 3175285962045294 0 (cons 0 0 (cons 5039605781312932 0 nil))))))) <|
  .cons 6 8 (cons 0 312310001564 (cons 0 0 (cons 501977684109 0 (cons 0 0 (cons 0 492272586017 (cons 0 0 (cons 217042005449 0 nil))))))) <|
  .cons 6 9 (cons 0 815023052434 (cons 0 0 (cons 812336588121 0 (cons 0 0 (cons 0 186457024408 (cons 0 0 (cons 0 541896546901 nil))))))) <|
  .cons 7 7 (cons 8678732405457628 0 (cons 0 0 (cons 0 8132471767943450 (cons 0 0 (cons 3175285962045294 0 (cons 0 0 (cons 5039605781312932 0 nil))))))) <|
  .cons 7 8 (cons 815023052434 0 (cons 0 0 (cons 0 812336588121 (cons 0 0 (cons 186457024408 0 (cons 0 0 (cons 541896546901 0 nil))))))) <|
  .cons 7 9 (cons 0 312310001564 (cons 0 0 (cons 501977684109 0 (cons 0 0 (cons 0 492272586017 (cons 0 0 (cons 217042005449 0 nil))))))) <|
  .cons 8 8 (cons 21959733 0 (cons 0 0 (cons 0 25924162 (cons 0 0 (cons 8431610 0 (cons 0 0 (cons 11425002 0 nil))))))) <|
  .cons 9 9 (cons 21959733 0 (cons 0 0 (cons 0 25924162 (cons 0 0 (cons 8431610 0 (cons 0 0 (cons 11425002 0 nil))))))) <|
  .nil

noncomputable def B3_t : Row := (cons 0 0 (cons 0 21271401759996326707200 nil))
noncomputable def B3_x : Row := (cons 721856651523312844800 0 (cons 0 0 (cons 0 2113718965324952371200 (cons 0 0 (cons 0 9136160533758187929600 (cons 0 0 (cons 122574602559733471641600 0 (cons 0 0 (cons 0 400786319139006106828800 (cons 0 0 (cons 591988667718950505676800 0 (cons 0 0 (cons 0 414804830489480370585600 (cons 0 0 (cons 112150606266496135987200 0 nil)))))))))))))))
noncomputable def B3_p : Row := (cons 3790627325293363200 0 (cons 0 0 (cons 48900011705185075200 0 (cons 0 0 (cons 0 471227688409890816000 (cons 0 0 (cons 2259024338660150476800 0 (cons 0 0 (cons 0 5670609851350882713600 (cons 0 0 (cons 7486174534616639078400 0 (cons 0 0 (cons 0 4913866052360522956800 (cons 0 0 (cons 1265943373150578278400 0 nil)))))))))))))))
noncomputable def B3_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 512 (cons 0 0 (cons 51712 0 (cons 0 0 (cons 0 126976 (cons 0 0 (cons 109568 0 (cons 0 0 (cons 0 33792 nil))))))))))), (cons 0 0 (cons 0 0 (cons 17408 0 (cons 0 0 (cons 0 103936 (cons 0 0 (cons 156160 0 (cons 0 0 (cons 0 84992 (cons 0 0 (cons 15360 0 nil))))))))))), (cons 0 2340 (cons 0 0 (cons 16710 0 (cons 0 0 (cons 0 36960 (cons 0 0 (cons 33960 0 (cons 0 0 (cons 0 11370 nil))))))))), (cons 2160 0 (cons 0 0 (cons 0 7200 (cons 0 0 (cons 1230 0 (cons 0 0 (cons 6930 0 (cons 0 0 (cons 0 3120 nil))))))))), (cons 0 0 (cons 1170 0 (cons 0 0 (cons 0 12540 (cons 0 0 (cons 31305 0 (cons 0 0 (cons 0 30645 (cons 0 0 (cons 10875 0 (cons 0 0 (cons 0 165 nil)))))))))))), (cons 0 0 (cons 0 1080 (cons 0 0 (cons 5655 0 (cons 0 0 (cons 0 2040 (cons 0 0 (cons 0 4920 (cons 0 0 (cons 2310 0 (cons 0 0 (cons 75 0 nil))))))))))))⟩
noncomputable def B3_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 236568064 0 (cons 0 0 (cons 0 1596274176 (cons 0 0 (cons 3743748096 0 (cons 0 0 (cons 0 4029158400 (cons 0 0 (cons 1967324160 0 (cons 0 0 (cons 0 302284800 nil))))))))))))), (cons 0 0 (cons 0 0 (cons 226853888 0 (cons 0 0 (cons 0 2010600960 (cons 0 0 (cons 4596097536 0 (cons 0 0 (cons 0 4988881920 (cons 0 0 (cons 2824780800 0 (cons 0 0 (cons 0 665026560 nil))))))))))))), (cons 24871260 0 (cons 0 0 (cons 16621702 0 (cons 0 0 (cons 0 428117024 (cons 0 0 (cons 715866920 0 (cons 0 0 (cons 0 423361258 (cons 0 0 (cons 101706240 0 nil))))))))))), (cons 53910000 0 (cons 0 0 (cons 0 380218592 (cons 0 0 (cons 856943182 0 (cons 0 0 (cons 0 1009843246 (cons 0 0 (cons 603885968 0 (cons 0 0 (cons 0 135091392 nil))))))))))), (cons 0 0 (cons 0 12435630 (cons 0 0 (cons 14630820 0 (cons 0 0 (cons 124037385 0 (cons 0 0 (cons 0 236434965 (cons 0 0 (cons 148788315 0 (cons 0 0 (cons 0 44021925 (cons 0 0 (cons 0 1476000 nil)))))))))))))), (cons 0 0 (cons 0 26955000 (cons 0 0 (cons 277981815 0 (cons 0 0 (cons 0 819475800 (cons 0 0 (cons 1180989960 0 (cons 0 0 (cons 0 818437050 (cons 0 0 (cons 217284075 0 (cons 0 0 (cons 0 3247200 nil))))))))))))))⟩

theorem B3_n : numsOk 31665934879948800 16 1 82 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B3_t B3_x B3_p = true := by decide +kernel

theorem B3_zok : PD.sixOk 16 1920 P3.D P3.zRow B3_z = true := by decide +kernel

theorem B3_lok : PD.sixOk 16 40304640 (P3.D * 82 * P3.d ^ 2) (P3.lRow 1 82 1) B3_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B3_1 : checkTen 31665934879948800 16 15 4294967296 (cst 225 0) 512 24 [4, 4, 1, 1, 16, 16, 1024, 1024, 16777216, 16777216] [15, 12, 13, 10, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4] B3_t B3_x B3_p B3_z B3_l B3 = true := by decide +kernel

theorem B3_pos : ModePosW ((1 : ℕ) / (82 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P3.a (zU P3.gx) (zV P3.gm) (zP P3.gp P3.gm)
    (lU ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P3.a P3.gx) (lV ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P3.a P3.gm P3.gx) (lP ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P3.a P3.gp P3.gm P3.gx) :=
  PD.modePosW_of_ok (P := P3) (vn := 1) (vd := 82) (k := 1) (M := 1920) (M' := 40304640) P3_ok (pipeNums_of_ok B3_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B3_zok B3_lok B3_1 (by change 225 = 15 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 4294967296 * 1920 * 40304640 * 1 = 31665934879948800 * 16 ^ 2 * 82; norm_num)

end ShearStability.Cert.PipeData.L1005
