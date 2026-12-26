-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# A wavevector with a weight, B2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def B2 : Form :=
  .cons 0 0 (cons 1023666154003898240 0 (cons 0 0 (cons 1807632310951321344 0 (cons 0 0 (cons 0 41440737687668992 (cons 0 0 (cons 0 939292009637370752 nil))))))) <|
  .cons 0 2 (cons 729989100079479936 0 (cons 0 0 (cons 4974119937336312832 0 (cons 0 0 (cons 239920361781008704 0 (cons 0 0 (cons 0 1206287406753389312 nil))))))) <|
  .cons 0 3 (cons 2574030728427606016 0 (cons 0 0 (cons 0 20929968179067355136 (cons 0 0 (cons 36105430206825111552 0 (cons 0 0 (cons 0 18095201060606038016 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1194025463864835584 (cons 0 0 (cons 1955135498355449344 0 (cons 0 0 (cons 0 3818586314954950656 (cons 0 0 (cons 2110071157219729664 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 139693315935162368 0 (cons 0 0 (cons 0 844715453367640064 (cons 0 0 (cons 1466779539001222656 0 (cons 0 0 (cons 0 785570558270890496 nil)))))))) <|
  .cons 0 6 (cons 0 3571865660038317 (cons 0 0 (cons 0 33810430411272460 (cons 0 0 (cons 35473131808924904 0 (cons 0 0 (cons 2080178613871695 0 nil))))))) <|
  .cons 0 7 (cons 13194580122501556 0 (cons 0 0 (cons 4294124329877468 0 (cons 0 0 (cons 0 49583202664959424 (cons 0 0 (cons 31293828469193852 0 nil))))))) <|
  .cons 0 8 (cons 3192213796572 0 (cons 0 0 (cons 6392426204403 0 (cons 0 0 (cons 0 22147845229379 (cons 0 0 (cons 12805793670872 0 nil))))))) <|
  .cons 0 9 (cons 0 702496435403 (cons 0 0 (cons 8594614500619 0 (cons 0 0 (cons 0 4908206589052 (cons 0 0 (cons 0 3568445034021 nil))))))) <|
  .cons 1 1 (cons 1023666154003898240 0 (cons 0 0 (cons 1807632310951321344 0 (cons 0 0 (cons 0 41440737687668992 (cons 0 0 (cons 0 939292009637370752 nil))))))) <|
  .cons 1 2 (cons 0 2574030728427606016 (cons 0 0 (cons 20929968179067355136 0 (cons 0 0 (cons 0 36105430206825111552 (cons 0 0 (cons 18095201060606038016 0 nil))))))) <|
  .cons 1 3 (cons 729989100079479936 0 (cons 0 0 (cons 4974119937336312832 0 (cons 0 0 (cons 239920361781008704 0 (cons 0 0 (cons 0 1206287406753389312 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 139693315935162368 (cons 0 0 (cons 844715453367640064 0 (cons 0 0 (cons 0 1466779539001222656 (cons 0 0 (cons 785570558270890496 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1194025463864835584 (cons 0 0 (cons 1955135498355449344 0 (cons 0 0 (cons 0 3818586314954950656 (cons 0 0 (cons 2110071157219729664 0 nil)))))))) <|
  .cons 1 6 (cons 0 13194580122501556 (cons 0 0 (cons 0 4294124329877468 (cons 0 0 (cons 49583202664959424 0 (cons 0 0 (cons 0 31293828469193852 nil))))))) <|
  .cons 1 7 (cons 0 3571865660038317 (cons 0 0 (cons 0 33810430411272460 (cons 0 0 (cons 35473131808924904 0 (cons 0 0 (cons 2080178613871695 0 nil))))))) <|
  .cons 1 8 (cons 702496435403 0 (cons 0 0 (cons 0 8594614500619 (cons 0 0 (cons 4908206589052 0 (cons 0 0 (cons 3568445034021 0 nil))))))) <|
  .cons 1 9 (cons 3192213796572 0 (cons 0 0 (cons 6392426204403 0 (cons 0 0 (cons 0 22147845229379 (cons 0 0 (cons 12805793670872 0 nil))))))) <|
  .cons 2 2 (cons 0 871190447743654784 (cons 0 0 (cons 3786565565469007872 0 (cons 0 0 (cons 14032715171445084160 0 (cons 0 0 (cons 0 8237129645208030208 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 304966875362878848 (cons 0 0 (cons 0 1489390293889852160 (cons 0 0 (cons 458164280643051840 0 (cons 0 0 (cons 0 8188488876525898 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 299646572152997504 0 (cons 0 0 (cons 0 662504581444538240 (cons 0 0 (cons 2072871742615160064 0 (cons 0 0 (cons 0 1594246200363578624 nil)))))))) <|
  .cons 2 6 (cons 0 10426846699643100 (cons 0 0 (cons 0 5944551834401890 (cons 0 0 (cons 17817458897738692 0 (cons 0 0 (cons 879557444658452 0 nil))))))) <|
  .cons 2 7 (cons 3745234464620364 0 (cons 0 0 (cons 0 8445434812628115 (cons 0 0 (cons 0 3276936477862588 (cons 0 0 (cons 5357693602790942 0 nil))))))) <|
  .cons 2 8 (cons 2196712871534 0 (cons 0 0 (cons 0 1360931405540 (cons 0 0 (cons 0 3776697651018 (cons 0 0 (cons 2789961186775 0 nil))))))) <|
  .cons 2 9 (cons 2131583199395 0 (cons 0 0 (cons 3721074867154 0 (cons 0 0 (cons 0 8745990957685 (cons 0 0 (cons 1455190290148 0 nil))))))) <|
  .cons 3 3 (cons 0 871190447743654784 (cons 0 0 (cons 3786565565469007872 0 (cons 0 0 (cons 14032715171445084160 0 (cons 0 0 (cons 0 8237129645208030208 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 299646572152997504 (cons 0 0 (cons 662504581444538240 0 (cons 0 0 (cons 0 2072871742615160064 (cons 0 0 (cons 1594246200363578624 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 304966875362878848 (cons 0 0 (cons 0 1489390293889852160 (cons 0 0 (cons 458164280643051840 0 (cons 0 0 (cons 0 8188488876525898 nil)))))))) <|
  .cons 3 6 (cons 0 3745234464620364 (cons 0 0 (cons 8445434812628115 0 (cons 0 0 (cons 3276936477862588 0 (cons 0 0 (cons 0 5357693602790942 nil))))))) <|
  .cons 3 7 (cons 0 10426846699643100 (cons 0 0 (cons 0 5944551834401890 (cons 0 0 (cons 17817458897738692 0 (cons 0 0 (cons 879557444658452 0 nil))))))) <|
  .cons 3 8 (cons 0 2131583199395 (cons 0 0 (cons 0 3721074867154 (cons 0 0 (cons 8745990957685 0 (cons 0 0 (cons 0 1455190290148 nil))))))) <|
  .cons 3 9 (cons 2196712871534 0 (cons 0 0 (cons 0 1360931405540 (cons 0 0 (cons 0 3776697651018 (cons 0 0 (cons 2789961186775 0 nil))))))) <|
  .cons 4 4 (cons 0 51315604169604032 (cons 0 0 (cons 263092289442268832 0 (cons 0 0 (cons 157057998688707776 0 (cons 0 0 (cons 0 147261578832037760 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 2827705056726459 0 (cons 0 0 (cons 0 11424323410577388 (cons 0 0 (cons 5703009885844777 0 (cons 0 0 (cons 2903463846740940 0 nil)))))))) <|
  .cons 4 7 (cons 0 0 (cons 940854879652564 0 (cons 0 0 (cons 12119184264411308 0 (cons 0 0 (cons 0 26941241038113388 (cons 0 0 (cons 14220568702271324 0 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 2401856201 0 (cons 0 0 (cons 4094430094616 0 (cons 0 0 (cons 0 8460292079514 (cons 0 0 (cons 4330876302922 0 nil)))))))) <|
  .cons 4 9 (cons 0 0 (cons 0 892187157620 (cons 0 0 (cons 2664609832226 0 (cons 0 0 (cons 0 44051512997 (cons 0 0 (cons 0 1579099011800 nil)))))))) <|
  .cons 5 5 (cons 0 51315604169604032 (cons 0 0 (cons 263092289442268832 0 (cons 0 0 (cons 157057998688707776 0 (cons 0 0 (cons 0 147261578832037760 nil))))))) <|
  .cons 5 6 (cons 0 0 (cons 0 940854879652564 (cons 0 0 (cons 0 12119184264411308 (cons 0 0 (cons 26941241038113388 0 (cons 0 0 (cons 0 14220568702271324 nil)))))))) <|
  .cons 5 7 (cons 0 0 (cons 2827705056726459 0 (cons 0 0 (cons 0 11424323410577388 (cons 0 0 (cons 5703009885844777 0 (cons 0 0 (cons 2903463846740940 0 nil)))))))) <|
  .cons 5 8 (cons 0 0 (cons 892187157620 0 (cons 0 0 (cons 0 2664609832226 (cons 0 0 (cons 44051512997 0 (cons 0 0 (cons 1579099011800 0 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 2401856201 0 (cons 0 0 (cons 4094430094616 0 (cons 0 0 (cons 0 8460292079514 (cons 0 0 (cons 4330876302922 0 nil)))))))) <|
  .cons 6 6 (cons 210356690894205 0 (cons 0 0 (cons 0 13612079255013 (cons 0 0 (cons 0 134915874360116 (cons 0 0 (cons 183070814604523 0 nil))))))) <|
  .cons 6 8 (cons 0 57528644899 (cons 0 0 (cons 38559761865 0 (cons 0 0 (cons 19758104223 0 (cons 0 0 (cons 682140223 0 nil))))))) <|
  .cons 6 9 (cons 0 100367096814 (cons 0 0 (cons 0 9592256439 (cons 0 0 (cons 163290751128 0 (cons 0 0 (cons 0 170132100273 nil))))))) <|
  .cons 7 7 (cons 210356690894205 0 (cons 0 0 (cons 0 13612079255013 (cons 0 0 (cons 0 134915874360116 (cons 0 0 (cons 183070814604523 0 nil))))))) <|
  .cons 7 8 (cons 100367096814 0 (cons 0 0 (cons 9592256439 0 (cons 0 0 (cons 0 163290751128 (cons 0 0 (cons 170132100273 0 nil))))))) <|
  .cons 7 9 (cons 0 57528644899 (cons 0 0 (cons 38559761865 0 (cons 0 0 (cons 19758104223 0 (cons 0 0 (cons 682140223 0 nil))))))) <|
  .cons 8 8 (cons 16021737 0 (cons 0 0 (cons 0 698656 (cons 0 0 (cons 0 34551457 (cons 0 0 (cons 34087415 0 nil))))))) <|
  .cons 9 9 (cons 16021737 0 (cons 0 0 (cons 0 698656 (cons 0 0 (cons 0 34551457 (cons 0 0 (cons 34087415 0 nil))))))) <|
  .nil

noncomputable def B2_t : Row := (cons 0 0 (cons 0 73859033888876134400 nil))
noncomputable def B2_x : Row := (cons 1253223353339084800 0 (cons 0 0 (cons 0 3669650981466931200 (cons 0 0 (cons 0 15861389815552409600 (cons 0 0 (cons 212803129443981721600 0 (cons 0 0 (cons 0 695809581838552268800 (cons 0 0 (cons 1027758103678733516800 0 (cons 0 0 (cons 0 720147275155347865600 (cons 0 0 (cons 194705913657111347200 0 nil)))))))))))))))
noncomputable def B2_p : Row := (cons 26323800870092800 0 (cons 0 0 (cons 339583414619340800 0 (cons 0 0 (cons 0 3272414502846464000 (cons 0 0 (cons 15687669018473267200 0 (cons 0 0 (cons 0 39379235078825574400 (cons 0 0 (cons 51987323157059993600 0 (cons 0 0 (cons 0 34124069808059187200 (cons 0 0 (cons 8791273424656793600 0 nil)))))))))))))))
noncomputable def B2_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 1408 0 (cons 0 0 (cons 0 1920 (cons 0 0 (cons 0 1024 (cons 0 0 (cons 2304 0 (cons 0 0 (cons 0 768 nil))))))))))), (cons 0 0 (cons 0 0 (cons 896 0 (cons 0 0 (cons 0 8832 (cons 0 0 (cons 15488 0 (cons 0 0 (cons 0 9856 (cons 0 0 (cons 2304 0 nil))))))))))), (cons 0 120 (cons 0 0 (cons 1650 0 (cons 0 0 (cons 0 5190 (cons 0 0 (cons 5640 0 (cons 0 0 (cons 0 1980 nil))))))))), (cons 880 0 (cons 0 0 (cons 0 4290 (cons 0 0 (cons 5580 0 (cons 0 0 (cons 0 2890 (cons 0 0 (cons 720 0 nil))))))))), (cons 0 0 (cons 60 0 (cons 0 0 (cons 0 1210 (cons 0 0 (cons 4300 0 (cons 0 0 (cons 0 4945 (cons 0 0 (cons 1800 0 (cons 0 0 (cons 0 5 nil)))))))))))), (cons 0 0 (cons 0 440 (cons 0 0 (cons 3235 0 (cons 0 0 (cons 0 4765 (cons 0 0 (cons 2680 0 (cons 0 0 (cons 0 725 (cons 0 0 (cons 15 0 nil))))))))))))⟩
noncomputable def B2_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 3957120 0 (cons 0 0 (cons 0 30382976 (cons 0 0 (cons 72666112 0 (cons 0 0 (cons 0 79138560 (cons 0 0 (cons 39865600 0 (cons 0 0 (cons 0 7557120 nil))))))))))))), (cons 0 0 (cons 0 0 (cons 0 73856 (cons 0 0 (cons 0 13094528 (cons 0 0 (cons 27725952 0 (cons 0 0 (cons 0 22958720 (cons 0 0 (cons 10133760 0 (cons 0 0 (cons 0 2519040 nil))))))))))))), (cons 2461000 0 (cons 0 0 (cons 0 10426238 (cons 0 0 (cons 7661706 0 (cons 0 0 (cons 789736 0 (cons 0 0 (cons 0 1139772 (cons 0 0 (cons 661248 0 nil))))))))))), (cons 1513840 0 (cons 0 0 (cons 0 13474066 (cons 0 0 (cons 31752300 0 (cons 0 0 (cons 0 37200282 (cons 0 0 (cons 21988752 0 (cons 0 0 (cons 0 5486784 nil))))))))))), (cons 0 0 (cons 0 1230500 (cons 0 0 (cons 8057030 0 (cons 0 0 (cons 0 15283220 (cons 0 0 (cons 17130535 0 (cons 0 0 (cons 0 11092680 (cons 0 0 (cons 2427075 0 (cons 0 0 (cons 0 49200 nil)))))))))))))), (cons 0 0 (cons 0 756920 (cons 0 0 (cons 8620235 0 (cons 0 0 (cons 0 24050485 (cons 0 0 (cons 33266760 0 (cons 0 0 (cons 0 22233885 (cons 0 0 (cons 5920775 0 (cons 0 0 (cons 0 16400 nil))))))))))))))⟩

theorem B2_n : numsOk 879609302220800 8 1 82 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B2_t B2_x B2_p = true := by decide +kernel

theorem B2_zok : PD.sixOk 8 640 P2.D P2.zRow B2_z = true := by decide +kernel

theorem B2_lok : PD.sixOk 8 3358720 (P2.D * 82 * P2.d ^ 2) (P2.lRow 1 82 1) B2_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B2_1 : checkTen 879609302220800 8 5 1073741824 (cst 25 0) 512 24 [2, 2, 1, 1, 4, 4, 128, 128, 1048576, 1048576] [20, 16, 18, 15, 16, 13, 14, 15, 16, 13, 14, 15, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4] B2_t B2_x B2_p B2_z B2_l B2 = true := by decide +kernel

theorem B2_pos : ModePosW ((1 : ℕ) / (82 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P2.a (zU P2.gx) (zV P2.gm) (zP P2.gp P2.gm)
    (lU ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P2.a P2.gx) (lV ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P2.a P2.gm P2.gx) (lP ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P2.a P2.gp P2.gm P2.gx) :=
  PD.modePosW_of_ok (P := P2) (vn := 1) (vd := 82) (k := 1) (M := 640) (M' := 3358720) P2_ok (pipeNums_of_ok B2_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B2_zok B2_lok B2_1 (by change 25 = 5 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 1073741824 * 640 * 3358720 * 1 = 879609302220800 * 8 ^ 2 * 82; norm_num)

end ShearStability.Cert.PipeData.L1005
