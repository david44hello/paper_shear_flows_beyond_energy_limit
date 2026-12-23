-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L314.Profile

/-!
# A wavevector with a weight, B1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L314

open ShearStability.Tube Row

noncomputable def B1 : Form :=
  .cons 0 0 (cons 1326251565895394 0 (cons 0 0 (cons 538993627658004 0 (cons 0 0 (cons 0 100494235596967 (cons 0 0 (cons 0 825273557501866 nil))))))) <|
  .cons 0 2 (cons 124658631419920 0 (cons 0 0 (cons 694605685364476 0 (cons 0 0 (cons 0 129008891685808 (cons 0 0 (cons 0 220904411560322 nil))))))) <|
  .cons 0 3 (cons 174214680033898 0 (cons 0 0 (cons 0 1866277370695950 (cons 0 0 (cons 3165622076673120 0 (cons 0 0 (cons 0 1476211500624082 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 941284639933649 (cons 0 0 (cons 2167032463958768 0 (cons 0 0 (cons 0 4502166908482939 (cons 0 0 (cons 2804881807010514 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 65712810809204 (cons 0 0 (cons 0 631250962134467 (cons 0 0 (cons 1965158691825884 0 (cons 0 0 (cons 0 1271072966983618 nil)))))))) <|
  .cons 0 6 (cons 0 97199684497308 (cons 0 0 (cons 0 111628605298242 (cons 0 0 (cons 231286504940319 0 (cons 0 0 (cons 0 3674206520129 nil))))))) <|
  .cons 0 7 (cons 132717491040458 0 (cons 0 0 (cons 0 283064253499337 (cons 0 0 (cons 4909126969617 0 (cons 0 0 (cons 134350570793435 0 nil))))))) <|
  .cons 0 8 (cons 174728923734 0 (cons 0 0 (cons 0 265756045233 (cons 0 0 (cons 0 83904604461 (cons 0 0 (cons 175682083696 0 nil))))))) <|
  .cons 0 9 (cons 49301827102 0 (cons 0 0 (cons 268376658125 0 (cons 0 0 (cons 0 369987531494 (cons 0 0 (cons 27543782739 0 nil))))))) <|
  .cons 1 1 (cons 1326251565895394 0 (cons 0 0 (cons 538993627658004 0 (cons 0 0 (cons 0 100494235596967 (cons 0 0 (cons 0 825273557501866 nil))))))) <|
  .cons 1 2 (cons 0 174214680033898 (cons 0 0 (cons 1866277370695950 0 (cons 0 0 (cons 0 3165622076673120 (cons 0 0 (cons 1476211500624082 0 nil))))))) <|
  .cons 1 3 (cons 124658631419920 0 (cons 0 0 (cons 694605685364476 0 (cons 0 0 (cons 0 129008891685808 (cons 0 0 (cons 0 220904411560322 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 65712810809204 0 (cons 0 0 (cons 631250962134467 0 (cons 0 0 (cons 0 1965158691825884 (cons 0 0 (cons 1271072966983618 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 941284639933649 (cons 0 0 (cons 2167032463958768 0 (cons 0 0 (cons 0 4502166908482939 (cons 0 0 (cons 2804881807010514 0 nil)))))))) <|
  .cons 1 6 (cons 0 132717491040458 (cons 0 0 (cons 283064253499337 0 (cons 0 0 (cons 0 4909126969617 (cons 0 0 (cons 0 134350570793435 nil))))))) <|
  .cons 1 7 (cons 0 97199684497308 (cons 0 0 (cons 0 111628605298242 (cons 0 0 (cons 231286504940319 0 (cons 0 0 (cons 0 3674206520129 nil))))))) <|
  .cons 1 8 (cons 0 49301827102 (cons 0 0 (cons 0 268376658125 (cons 0 0 (cons 369987531494 0 (cons 0 0 (cons 0 27543782739 nil))))))) <|
  .cons 1 9 (cons 174728923734 0 (cons 0 0 (cons 0 265756045233 (cons 0 0 (cons 0 83904604461 (cons 0 0 (cons 175682083696 0 nil))))))) <|
  .cons 2 2 (cons 0 8805104289813 (cons 0 0 (cons 128968015303952 0 (cons 0 0 (cons 68357649612626 0 (cons 0 0 (cons 0 55069018016793 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 68771468737687 (cons 0 0 (cons 26435592738751 0 (cons 0 0 (cons 0 414811465007538 (cons 0 0 (cons 324501848145331 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 15406704670674 0 (cons 0 0 (cons 48413674945512 0 (cons 0 0 (cons 38935765483645 0 (cons 0 0 (cons 0 85655951436514 nil)))))))) <|
  .cons 2 6 (cons 0 10846544420696 (cons 0 0 (cons 0 15815177738584 (cons 0 0 (cons 59113992837225 0 (cons 0 0 (cons 0 22354284474256 nil))))))) <|
  .cons 2 7 (cons 0 132465225028 (cons 0 0 (cons 0 34675842275093 (cons 0 0 (cons 31300933986875 0 (cons 0 0 (cons 5017284131756 0 nil))))))) <|
  .cons 2 8 (cons 4405417821 0 (cons 0 0 (cons 0 35280767940 (cons 0 0 (cons 29652514837 0 (cons 0 0 (cons 3970215675 0 nil))))))) <|
  .cons 2 9 (cons 12397110533 0 (cons 0 0 (cons 30519966407 0 (cons 0 0 (cons 0 90148979473 (cons 0 0 (cons 34660180974 0 nil))))))) <|
  .cons 3 3 (cons 0 8805104289813 (cons 0 0 (cons 128968015303952 0 (cons 0 0 (cons 68357649612626 0 (cons 0 0 (cons 0 55069018016793 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 15406704670674 (cons 0 0 (cons 0 48413674945512 (cons 0 0 (cons 0 38935765483645 (cons 0 0 (cons 85655951436514 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 68771468737687 (cons 0 0 (cons 26435592738751 0 (cons 0 0 (cons 0 414811465007538 (cons 0 0 (cons 324501848145331 0 nil)))))))) <|
  .cons 3 6 (cons 132465225028 0 (cons 0 0 (cons 34675842275093 0 (cons 0 0 (cons 0 31300933986875 (cons 0 0 (cons 0 5017284131756 nil))))))) <|
  .cons 3 7 (cons 0 10846544420696 (cons 0 0 (cons 0 15815177738584 (cons 0 0 (cons 59113992837225 0 (cons 0 0 (cons 0 22354284474256 nil))))))) <|
  .cons 3 8 (cons 0 12397110533 (cons 0 0 (cons 0 30519966407 (cons 0 0 (cons 90148979473 0 (cons 0 0 (cons 0 34660180974 nil))))))) <|
  .cons 3 9 (cons 4405417821 0 (cons 0 0 (cons 0 35280767940 (cons 0 0 (cons 29652514837 0 (cons 0 0 (cons 3970215675 0 nil))))))) <|
  .cons 4 4 (cons 0 40280579394026 (cons 0 0 (cons 131378252119115 0 (cons 0 0 (cons 378010775530735 0 (cons 0 0 (cons 0 333183632824876 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 7159954567946 0 (cons 0 0 (cons 0 87847612544105 (cons 0 0 (cons 149518239994254 0 (cons 0 0 (cons 0 75301201964887 nil)))))))) <|
  .cons 4 7 (cons 0 0 (cons 0 6966514400228 (cons 0 0 (cons 49823004990568 0 (cons 0 0 (cons 0 128592031114005 (cons 0 0 (cons 93878970870255 0 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 0 6904578885 (cons 0 0 (cons 58167195051 0 (cons 0 0 (cons 0 163943266222 (cons 0 0 (cons 116714446170 0 nil)))))))) <|
  .cons 4 9 (cons 0 0 (cons 0 2905946030 (cons 0 0 (cons 79449727123 0 (cons 0 0 (cons 0 138445459092 (cons 0 0 (cons 68472620508 0 nil)))))))) <|
  .cons 5 5 (cons 0 40280579394026 (cons 0 0 (cons 131378252119115 0 (cons 0 0 (cons 378010775530735 0 (cons 0 0 (cons 0 333183632824876 nil))))))) <|
  .cons 5 6 (cons 0 0 (cons 6966514400228 0 (cons 0 0 (cons 0 49823004990568 (cons 0 0 (cons 128592031114005 0 (cons 0 0 (cons 0 93878970870255 nil)))))))) <|
  .cons 5 7 (cons 0 0 (cons 7159954567946 0 (cons 0 0 (cons 0 87847612544105 (cons 0 0 (cons 149518239994254 0 (cons 0 0 (cons 0 75301201964887 nil)))))))) <|
  .cons 5 8 (cons 0 0 (cons 2905946030 0 (cons 0 0 (cons 0 79449727123 (cons 0 0 (cons 138445459092 0 (cons 0 0 (cons 0 68472620508 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 0 6904578885 (cons 0 0 (cons 58167195051 0 (cons 0 0 (cons 0 163943266222 (cons 0 0 (cons 116714446170 0 nil)))))))) <|
  .cons 6 6 (cons 8314616072360 0 (cons 0 0 (cons 0 7414100409028 (cons 0 0 (cons 1756043018922 0 (cons 0 0 (cons 5711041907054 0 nil))))))) <|
  .cons 6 8 (cons 0 7252554618 (cons 0 0 (cons 11207649526 0 (cons 0 0 (cons 0 9994103687 (cons 0 0 (cons 3831968113 0 nil))))))) <|
  .cons 6 9 (cons 0 18331660507 (cons 0 0 (cons 17805111632 0 (cons 0 0 (cons 0 2052690027 (cons 0 0 (cons 0 14332189378 nil))))))) <|
  .cons 7 7 (cons 8314616072360 0 (cons 0 0 (cons 0 7414100409028 (cons 0 0 (cons 1756043018922 0 (cons 0 0 (cons 5711041907054 0 nil))))))) <|
  .cons 7 8 (cons 18331660507 0 (cons 0 0 (cons 0 17805111632 (cons 0 0 (cons 2052690027 0 (cons 0 0 (cons 14332189378 0 nil))))))) <|
  .cons 7 9 (cons 0 7252554618 (cons 0 0 (cons 11207649526 0 (cons 0 0 (cons 0 9994103687 (cons 0 0 (cons 3831968113 0 nil))))))) <|
  .cons 8 8 (cons 11691239 0 (cons 0 0 (cons 0 13670269 (cons 0 0 (cons 3623612 0 (cons 0 0 (cons 7352192 0 nil))))))) <|
  .cons 9 9 (cons 11691239 0 (cons 0 0 (cons 0 13670269 (cons 0 0 (cons 3623612 0 (cons 0 0 (cons 7352192 0 nil))))))) <|
  .nil

noncomputable def B1_t : Row := (cons 0 0 (cons 0 7274368929366016 nil))
noncomputable def B1_x : Row := (cons 22778883342336 0 (cons 0 0 (cons 0 83168765935616 (cons 0 0 (cons 0 273804467109888 (cons 0 0 (cons 4234964522500096 0 (cons 0 0 (cons 0 13998933244116992 (cons 0 0 (cons 20625501880057856 0 (cons 0 0 (cons 0 14362902823698432 (cons 0 0 (cons 3854986941300736 0 nil)))))))))))))))
noncomputable def B1_p : Row := (cons 32161688190976 0 (cons 0 0 (cons 449944515248128 0 (cons 0 0 (cons 0 4305146515292160 (cons 0 0 (cons 20863075886301184 0 (cons 0 0 (cons 0 52987302231670784 (cons 0 0 (cons 70701794977644544 0 (cons 0 0 (cons 0 46857720476729344 (cons 0 0 (cons 12181173497233408 0 nil)))))))))))))))
noncomputable def B1_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 118 0 (cons 0 0 (cons 0 566 (cons 0 0 (cons 730 0 (cons 0 0 (cons 0 306 (cons 0 0 (cons 24 0 nil))))))))))), (cons 0 0 (cons 0 0 (cons 38 0 (cons 0 0 (cons 0 516 (cons 0 0 (cons 1084 0 (cons 0 0 (cons 0 858 (cons 0 0 (cons 252 0 nil))))))))))), (cons 114 0 (cons 0 0 (cons 0 106 (cons 0 0 (cons 0 1018 (cons 0 0 (cons 1614 0 (cons 0 0 (cons 0 604 nil))))))))), (cons 256 0 (cons 0 0 (cons 0 1638 (cons 0 0 (cons 3318 0 (cons 0 0 (cons 0 2884 (cons 0 0 (cons 948 0 nil))))))))), (cons 0 0 (cons 0 57 (cons 0 0 (cons 109 0 (cons 0 0 (cons 754 0 (cons 0 0 (cons 0 1321 (cons 0 0 (cons 513 0 (cons 0 0 (cons 2 0 nil)))))))))))), (cons 0 0 (cons 0 128 (cons 0 0 (cons 1238 0 (cons 0 0 (cons 0 2851 (cons 0 0 (cons 2659 0 (cons 0 0 (cons 0 939 (cons 0 0 (cons 21 0 nil))))))))))))⟩
noncomputable def B1_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 77886 0 (cons 0 0 (cons 0 639018 (cons 0 0 (cons 1477380 0 (cons 0 0 (cons 0 1628294 (cons 0 0 (cons 918210 0 (cons 0 0 (cons 0 208404 nil))))))))))))), (cons 0 0 (cons 0 0 (cons 0 55926 (cons 0 0 (cons 300348 0 (cons 0 0 (cons 0 649112 (cons 0 0 (cons 646592 0 (cons 0 0 (cons 0 270390 (cons 0 0 (cons 19848 0 nil))))))))))))), (cons 217092 0 (cons 0 0 (cons 0 1341666 (cons 0 0 (cons 2653928 0 (cons 0 0 (cons 0 2933418 (cons 0 0 (cons 1743892 0 (cons 0 0 (cons 0 367188 nil))))))))))), (cons 0 26198 (cons 0 0 (cons 0 560492 (cons 0 0 (cons 2761808 0 (cons 0 0 (cons 0 4019644 (cons 0 0 (cons 2349890 0 (cons 0 0 (cons 0 539204 nil))))))))))), (cons 0 0 (cons 0 108546 (cons 0 0 (cons 1019932 0 (cons 0 0 (cons 0 2919063 (cons 0 0 (cons 4223680 0 (cons 0 0 (cons 0 2972336 (cons 0 0 (cons 793940 0 (cons 0 0 (cons 0 17367 nil)))))))))))))), (cons 0 0 (cons 13099 0 (cons 0 0 (cons 283578 0 (cons 0 0 (cons 0 1470485 (cons 0 0 (cons 2324975 0 (cons 0 0 (cons 0 1546268 (cons 0 0 (cons 422807 0 (cons 0 0 (cons 1654 0 nil))))))))))))))⟩

theorem B1_n : numsOk 43980465111040 1 10 827 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B1_t B1_x B1_p = true := by decide +kernel

theorem B1_zok : PD.sixOk 1 128 P1.D P1.zRow B1_z = true := by decide +kernel

theorem B1_lok : PD.sixOk 1 105856 (P1.D * 827 * P1.d ^ 2) (P1.lRow 10 827 1) B1_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B1_1 : checkTen 43980465111040 1 1 134217728 (cst 1 0) 512 24 [1, 1, 4, 4, 4, 4, 16, 16, 16384, 16384] [15, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 3, 4] B1_t B1_x B1_p B1_z B1_l B1 = true := by decide +kernel

theorem B1_pos : ModePosW ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P1.a (zU P1.gx) (zV P1.gm) (zP P1.gp P1.gm)
    (lU ((10 : ℕ) / (827 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P1.a P1.gx) (lV ((10 : ℕ) / (827 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P1.a P1.gm P1.gx) (lP ((10 : ℕ) / (827 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P1.a P1.gp P1.gm P1.gx) :=
  PD.modePosW_of_ok (P := P1) (vn := 10) (vd := 827) (k := 1) (M := 128) (M' := 105856) P1_ok (pipeNums_of_ok B1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B1_zok B1_lok B1_1 (by change 1 = 1 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 134217728 * 128 * 105856 * 10 = 43980465111040 * 1 ^ 2 * 827; norm_num)

end ShearStability.Cert.PipeData.L314
