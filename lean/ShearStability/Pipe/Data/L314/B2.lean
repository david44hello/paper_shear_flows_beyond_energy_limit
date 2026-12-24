-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L314.Profile

/-!
# A wavevector with a weight, B2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L314

open ShearStability.Tube Row

noncomputable def B2 : Form :=
  .cons 0 0 (cons 195998707075172 0 (cons 0 0 (cons 0 413473083776912 (cons 0 0 (cons 656947993717813 0 (cons 0 0 (cons 0 339337318508642 nil))))))) <|
  .cons 0 2 (cons 38742774127460 0 (cons 0 0 (cons 0 31762809343282 (cons 0 0 (cons 255968078013867 0 (cons 0 0 (cons 0 161585250725333 nil))))))) <|
  .cons 0 3 (cons 67865800782595 0 (cons 0 0 (cons 0 400565747022632 (cons 0 0 (cons 535669456135818 0 (cons 0 0 (cons 0 203482474731050 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 193709869179533 (cons 0 0 (cons 500972025684648 0 (cons 0 0 (cons 0 698553673236227 (cons 0 0 (cons 341894833156461 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 29347201933978 (cons 0 0 (cons 33239519981356 0 (cons 0 0 (cons 0 1718667318511 (cons 0 0 (cons 0 3400877053241 nil)))))))) <|
  .cons 0 6 (cons 52831124603018 0 (cons 0 0 (cons 0 204376155769340 (cons 0 0 (cons 260299580952498 0 (cons 0 0 (cons 0 114903822386903 nil))))))) <|
  .cons 0 7 (cons 0 25732495267039 (cons 0 0 (cons 109275782954959 0 (cons 0 0 (cons 0 160167180131588 (cons 0 0 (cons 83323488698287 0 nil))))))) <|
  .cons 0 8 (cons 0 29405598094 (cons 0 0 (cons 150656264599 0 (cons 0 0 (cons 0 255203346505 (cons 0 0 (cons 142827274736 0 nil))))))) <|
  .cons 0 9 (cons 0 36666158376 (cons 0 0 (cons 161884837412 0 (cons 0 0 (cons 0 220103857778 (cons 0 0 (cons 96951308163 0 nil))))))) <|
  .cons 1 1 (cons 195998707075172 0 (cons 0 0 (cons 0 413473083776912 (cons 0 0 (cons 656947993717813 0 (cons 0 0 (cons 0 339337318508642 nil))))))) <|
  .cons 1 2 (cons 0 67865800782595 (cons 0 0 (cons 400565747022632 0 (cons 0 0 (cons 0 535669456135818 (cons 0 0 (cons 203482474731050 0 nil))))))) <|
  .cons 1 3 (cons 38742774127460 0 (cons 0 0 (cons 0 31762809343282 (cons 0 0 (cons 255968078013867 0 (cons 0 0 (cons 0 161585250725333 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 29347201933978 0 (cons 0 0 (cons 0 33239519981356 (cons 0 0 (cons 1718667318511 0 (cons 0 0 (cons 3400877053241 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 193709869179533 (cons 0 0 (cons 500972025684648 0 (cons 0 0 (cons 0 698553673236227 (cons 0 0 (cons 341894833156461 0 nil)))))))) <|
  .cons 1 6 (cons 25732495267039 0 (cons 0 0 (cons 0 109275782954959 (cons 0 0 (cons 160167180131588 0 (cons 0 0 (cons 0 83323488698287 nil))))))) <|
  .cons 1 7 (cons 52831124603018 0 (cons 0 0 (cons 0 204376155769340 (cons 0 0 (cons 260299580952498 0 (cons 0 0 (cons 0 114903822386903 nil))))))) <|
  .cons 1 8 (cons 36666158376 0 (cons 0 0 (cons 0 161884837412 (cons 0 0 (cons 220103857778 0 (cons 0 0 (cons 0 96951308163 nil))))))) <|
  .cons 1 9 (cons 0 29405598094 (cons 0 0 (cons 150656264599 0 (cons 0 0 (cons 0 255203346505 (cons 0 0 (cons 142827274736 0 nil))))))) <|
  .cons 2 2 (cons 0 646483076658 (cons 0 0 (cons 23873530985534 0 (cons 0 0 (cons 41836676424247 0 (cons 0 0 (cons 0 19732270341837 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 8496278079906 (cons 0 0 (cons 40641970037393 0 (cons 0 0 (cons 0 178684318531820 (cons 0 0 (cons 117073942461873 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 1734705304406 0 (cons 0 0 (cons 0 1771424206583 (cons 0 0 (cons 2976387647689 0 (cons 0 0 (cons 145619007807 0 nil)))))))) <|
  .cons 2 6 (cons 4446609115477 0 (cons 0 0 (cons 0 33907257143008 (cons 0 0 (cons 40270806091505 0 (cons 0 0 (cons 0 12922832758447 nil))))))) <|
  .cons 2 7 (cons 0 4727015586153 (cons 0 0 (cons 43773281168712 0 (cons 0 0 (cons 0 81071159856642 (cons 0 0 (cons 43320945030901 0 nil))))))) <|
  .cons 2 8 (cons 0 4874868531 (cons 0 0 (cons 57522402884 0 (cons 0 0 (cons 0 107918581428 (cons 0 0 (cons 57338924401 0 nil))))))) <|
  .cons 2 9 (cons 0 3819911245 (cons 0 0 (cons 16995692296 0 (cons 0 0 (cons 1312673421 0 (cons 0 0 (cons 0 13844890599 nil))))))) <|
  .cons 3 3 (cons 0 646483076658 (cons 0 0 (cons 23873530985534 0 (cons 0 0 (cons 41836676424247 0 (cons 0 0 (cons 0 19732270341837 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 1734705304406 (cons 0 0 (cons 1771424206583 0 (cons 0 0 (cons 0 2976387647689 (cons 0 0 (cons 0 145619007807 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 8496278079906 (cons 0 0 (cons 40641970037393 0 (cons 0 0 (cons 0 178684318531820 (cons 0 0 (cons 117073942461873 0 nil)))))))) <|
  .cons 3 6 (cons 4727015586153 0 (cons 0 0 (cons 0 43773281168712 (cons 0 0 (cons 81071159856642 0 (cons 0 0 (cons 0 43320945030901 nil))))))) <|
  .cons 3 7 (cons 4446609115477 0 (cons 0 0 (cons 0 33907257143008 (cons 0 0 (cons 40270806091505 0 (cons 0 0 (cons 0 12922832758447 nil))))))) <|
  .cons 3 8 (cons 3819911245 0 (cons 0 0 (cons 0 16995692296 (cons 0 0 (cons 0 1312673421 (cons 0 0 (cons 13844890599 0 nil))))))) <|
  .cons 3 9 (cons 0 4874868531 (cons 0 0 (cons 57522402884 0 (cons 0 0 (cons 0 107918581428 (cons 0 0 (cons 57338924401 0 nil))))))) <|
  .cons 4 4 (cons 0 13285379504924 (cons 0 0 (cons 63206281653473 0 (cons 0 0 (cons 0 32773715201784 (cons 0 0 (cons 6991485112360 0 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 0 11514647323962 (cons 0 0 (cons 43208082367447 0 (cons 0 0 (cons 0 83095164886847 (cons 0 0 (cons 55819612015371 0 nil)))))))) <|
  .cons 4 7 (cons 0 0 (cons 7509003018942 0 (cons 0 0 (cons 10531010638787 0 (cons 0 0 (cons 0 47398316517356 (cons 0 0 (cons 26715934570088 0 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 5477518117 0 (cons 0 0 (cons 23705927576 0 (cons 0 0 (cons 0 46671937070 (cons 0 0 (cons 13417291002 0 nil)))))))) <|
  .cons 4 9 (cons 0 0 (cons 4296325476 0 (cons 0 0 (cons 0 43254080078 (cons 0 0 (cons 120868596633 0 (cons 0 0 (cons 0 85110394264 nil)))))))) <|
  .cons 5 5 (cons 0 13285379504924 (cons 0 0 (cons 63206281653473 0 (cons 0 0 (cons 0 32773715201784 (cons 0 0 (cons 6991485112360 0 nil))))))) <|
  .cons 5 6 (cons 0 0 (cons 0 7509003018942 (cons 0 0 (cons 0 10531010638787 (cons 0 0 (cons 47398316517356 0 (cons 0 0 (cons 0 26715934570088 nil)))))))) <|
  .cons 5 7 (cons 0 0 (cons 0 11514647323962 (cons 0 0 (cons 43208082367447 0 (cons 0 0 (cons 0 83095164886847 (cons 0 0 (cons 55819612015371 0 nil)))))))) <|
  .cons 5 8 (cons 0 0 (cons 0 4296325476 (cons 0 0 (cons 43254080078 0 (cons 0 0 (cons 0 120868596633 (cons 0 0 (cons 85110394264 0 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 5477518117 0 (cons 0 0 (cons 23705927576 0 (cons 0 0 (cons 0 46671937070 (cons 0 0 (cons 13417291002 0 nil)))))))) <|
  .cons 6 6 (cons 6731808685551 0 (cons 0 0 (cons 0 10400745721806 (cons 0 0 (cons 2446067292204 0 (cons 0 0 (cons 6370537515248 0 nil))))))) <|
  .cons 6 8 (cons 0 3843008954 (cons 0 0 (cons 8478500031 0 (cons 0 0 (cons 0 5824481471 (cons 0 0 (cons 0 7097543173 nil))))))) <|
  .cons 6 9 (cons 0 11947295202 (cons 0 0 (cons 15851177446 0 (cons 0 0 (cons 0 6762882322 (cons 0 0 (cons 0 9066300897 nil))))))) <|
  .cons 7 7 (cons 6731808685551 0 (cons 0 0 (cons 0 10400745721806 (cons 0 0 (cons 2446067292204 0 (cons 0 0 (cons 6370537515248 0 nil))))))) <|
  .cons 7 8 (cons 11947295202 0 (cons 0 0 (cons 0 15851177446 (cons 0 0 (cons 6762882322 0 (cons 0 0 (cons 9066300897 0 nil))))))) <|
  .cons 7 9 (cons 0 3843008954 (cons 0 0 (cons 8478500031 0 (cons 0 0 (cons 0 5824481471 (cons 0 0 (cons 0 7097543173 nil))))))) <|
  .cons 8 8 (cons 6320412 0 (cons 0 0 (cons 0 6093153 (cons 0 0 (cons 5990781 0 (cons 0 0 (cons 4774112 0 nil))))))) <|
  .cons 9 9 (cons 6320412 0 (cons 0 0 (cons 0 6093153 (cons 0 0 (cons 5990781 0 (cons 0 0 (cons 4774112 0 nil))))))) <|
  .nil

noncomputable def B2_t : Row := (cons 0 0 (cons 0 1818592232341504 nil))
noncomputable def B2_x : Row := (cons 5694720835584 0 (cons 0 0 (cons 0 20792191483904 (cons 0 0 (cons 0 68451116777472 (cons 0 0 (cons 1058741130625024 0 (cons 0 0 (cons 0 3499733311029248 (cons 0 0 (cons 5156375470014464 0 (cons 0 0 (cons 0 3590725705924608 (cons 0 0 (cons 963746735325184 0 nil)))))))))))))))
noncomputable def B2_p : Row := (cons 8040422047744 0 (cons 0 0 (cons 112486128812032 0 (cons 0 0 (cons 0 1076286628823040 (cons 0 0 (cons 5215768971575296 0 (cons 0 0 (cons 0 13246825557917696 (cons 0 0 (cons 17675448744411136 0 (cons 0 0 (cons 0 11714430119182336 (cons 0 0 (cons 3045293374308352 0 nil)))))))))))))))
noncomputable def B2_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 88 (cons 0 0 (cons 546 0 (cons 0 0 (cons 0 934 (cons 0 0 (cons 638 0 (cons 0 0 (cons 0 162 nil))))))))))), (cons 0 0 (cons 0 0 (cons 31 0 (cons 0 0 (cons 67 0 (cons 0 0 (cons 0 482 (cons 0 0 (cons 630 0 (cons 0 0 (cons 0 246 nil))))))))))), (cons 0 38 (cons 0 0 (cons 112 0 (cons 0 0 (cons 0 126 (cons 0 0 (cons 68 0 (cons 0 0 (cons 0 16 nil))))))))), (cons 0 68 (cons 0 0 (cons 598 0 (cons 0 0 (cons 0 1544 (cons 0 0 (cons 1524 0 (cons 0 0 (cons 0 510 nil))))))))), (cons 0 0 (cons 19 0 (cons 0 0 (cons 0 128 (cons 0 0 (cons 287 0 (cons 0 0 (cons 0 293 (cons 0 0 (cons 142 0 (cons 0 0 (cons 0 27 nil)))))))))))), (cons 0 0 (cons 34 0 (cons 0 0 (cons 0 433 (cons 0 0 (cons 1309 0 (cons 0 0 (cons 0 1454 (cons 0 0 (cons 585 0 (cons 0 0 (cons 0 41 nil))))))))))))⟩
noncomputable def B2_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 2037 0 (cons 0 0 (cons 152772 0 (cons 0 0 (cons 0 625823 (cons 0 0 (cons 997184 0 (cons 0 0 (cons 0 727692 (cons 0 0 (cons 203442 0 nil))))))))))))), (cons 0 0 (cons 0 0 (cons 70716 0 (cons 0 0 (cons 0 465138 (cons 0 0 (cons 1063120 0 (cons 0 0 (cons 0 1189044 (cons 0 0 (cons 656680 0 (cons 0 0 (cons 0 133974 nil))))))))))))), (cons 0 59236 (cons 0 0 (cons 588739 0 (cons 0 0 (cons 0 1730785 (cons 0 0 (cons 2145102 0 (cons 0 0 (cons 0 1161428 (cons 0 0 (cons 218328 0 nil))))))))))), (cons 18106 0 (cons 0 0 (cons 84206 0 (cons 0 0 (cons 0 559916 (cons 0 0 (cons 805660 0 (cons 0 0 (cons 0 468358 (cons 0 0 (cons 120742 0 nil))))))))))), (cons 0 0 (cons 29618 0 (cons 0 0 (cons 0 407249 (cons 0 0 (cons 1493934 0 (cons 0 0 (cons 0 2333621 (cons 0 0 (cons 1702053 0 (cons 0 0 (cons 0 518242 (cons 0 0 (cons 33907 0 nil)))))))))))))), (cons 0 0 (cons 0 9053 (cons 0 0 (cons 18929 0 (cons 0 0 (cons 0 69145 (cons 0 0 (cons 269980 0 (cons 0 0 (cons 0 328365 (cons 0 0 (cons 138943 0 (cons 0 0 (cons 0 22329 nil))))))))))))))⟩

theorem B2_n : numsOk 10995116277760 1 10 827 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B2_t B2_x B2_p = true := by decide +kernel

theorem B2_zok : PD.sixOk 1 128 P2.D P2.zRow B2_z = true := by decide +kernel

theorem B2_lok : PD.sixOk 1 52928 (P2.D * 827 * P2.d ^ 2) (P2.lRow 10 827 1) B2_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B2_1 : checkTen 10995116277760 1 2 67108864 (cst 4 0) 512 24 [1, 1, 2, 2, 2, 2, 8, 8, 4096, 4096] [15, 16, 13, 14, 11, 12, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 2] B2_t B2_x B2_p B2_z B2_l B2 = true := by decide +kernel

theorem B2_pos : ModePosW ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P2.a (zU P2.gx) (zV P2.gm) (zP P2.gp P2.gm)
    (lU ((10 : ℕ) / (827 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P2.a P2.gx) (lV ((10 : ℕ) / (827 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P2.a P2.gm P2.gx) (lP ((10 : ℕ) / (827 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P2.a P2.gp P2.gm P2.gx) :=
  PD.modePosW_of_ok (P := P2) (vn := 10) (vd := 827) (k := 1) (M := 128) (M' := 52928) P2_ok (pipeNums_of_ok B2_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B2_zok B2_lok B2_1 (by change 4 = 2 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 67108864 * 128 * 52928 * 10 = 10995116277760 * 1 ^ 2 * 827; norm_num)

end ShearStability.Cert.PipeData.L314
