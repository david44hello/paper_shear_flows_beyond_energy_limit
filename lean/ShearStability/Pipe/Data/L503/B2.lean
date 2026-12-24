-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L503.Profile

/-!
# A wavevector with a weight, B2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L503

open ShearStability.Tube Row

noncomputable def B2 : Form :=
  .cons 0 0 (cons 1742394856835830272 0 (cons 0 0 (cons 108232142751062224 0 (cons 0 0 (cons 1363687580729890816 0 (cons 0 0 (cons 0 2029651778826791424 nil))))))) <|
  .cons 0 2 (cons 696857570029434752 0 (cons 0 0 (cons 3882901676933357056 0 (cons 0 0 (cons 1404743867409127936 0 (cons 0 0 (cons 0 3018648117357336064 nil))))))) <|
  .cons 0 3 (cons 1252934737165552640 0 (cons 0 0 (cons 0 10881352533866143744 (cons 0 0 (cons 17560279371650766848 0 (cons 0 0 (cons 0 7902074669431196672 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1429076398712717568 (cons 0 0 (cons 2639891198363768320 0 (cons 0 0 (cons 0 5075924903011599360 (cons 0 0 (cons 3278215782480157184 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 193135230374379680 (cons 0 0 (cons 0 1207903068185283584 (cons 0 0 (cons 3972564184318965248 0 (cons 0 0 (cons 0 2569332039196080640 nil)))))))) <|
  .cons 0 6 (cons 14046418730730928 0 (cons 0 0 (cons 53931947541336288 0 (cons 0 0 (cons 0 41019693960087552 (cons 0 0 (cons 0 31570523873847304 nil))))))) <|
  .cons 0 7 (cons 0 47295010719563840 (cons 0 0 (cons 80809342823328592 0 (cons 0 0 (cons 10030422550735090 0 (cons 0 0 (cons 0 33644545556897024 nil))))))) <|
  .cons 0 8 (cons 0 5466058357736 (cons 0 0 (cons 6150322519263 0 (cons 0 0 (cons 2146964920667 0 (cons 0 0 (cons 0 2067538518497 nil))))))) <|
  .cons 0 9 (cons 301948583839 0 (cons 0 0 (cons 0 9874270389004 (cons 0 0 (cons 5852313942311 0 (cons 0 0 (cons 4449525523167 0 nil))))))) <|
  .cons 1 1 (cons 1742394856835830272 0 (cons 0 0 (cons 108232142751062224 0 (cons 0 0 (cons 1363687580729890816 0 (cons 0 0 (cons 0 2029651778826791424 nil))))))) <|
  .cons 1 2 (cons 0 1252934737165552640 (cons 0 0 (cons 10881352533866143744 0 (cons 0 0 (cons 0 17560279371650766848 (cons 0 0 (cons 7902074669431196672 0 nil))))))) <|
  .cons 1 3 (cons 696857570029434752 0 (cons 0 0 (cons 3882901676933357056 0 (cons 0 0 (cons 1404743867409127936 0 (cons 0 0 (cons 0 3018648117357336064 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 193135230374379680 0 (cons 0 0 (cons 1207903068185283584 0 (cons 0 0 (cons 0 3972564184318965248 (cons 0 0 (cons 2569332039196080640 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1429076398712717568 (cons 0 0 (cons 2639891198363768320 0 (cons 0 0 (cons 0 5075924903011599360 (cons 0 0 (cons 3278215782480157184 0 nil)))))))) <|
  .cons 1 6 (cons 47295010719563840 0 (cons 0 0 (cons 0 80809342823328592 (cons 0 0 (cons 0 10030422550735090 (cons 0 0 (cons 33644545556897024 0 nil))))))) <|
  .cons 1 7 (cons 14046418730730928 0 (cons 0 0 (cons 53931947541336288 0 (cons 0 0 (cons 0 41019693960087552 (cons 0 0 (cons 0 31570523873847304 nil))))))) <|
  .cons 1 8 (cons 0 301948583839 (cons 0 0 (cons 9874270389004 0 (cons 0 0 (cons 0 5852313942311 (cons 0 0 (cons 0 4449525523167 nil))))))) <|
  .cons 1 9 (cons 0 5466058357736 (cons 0 0 (cons 6150322519263 0 (cons 0 0 (cons 2146964920667 0 (cons 0 0 (cons 0 2067538518497 nil))))))) <|
  .cons 2 2 (cons 0 222213441210703680 (cons 0 0 (cons 3944762459412527104 0 (cons 0 0 (cons 1455047715856279552 0 (cons 0 0 (cons 0 1348436685112104192 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 421175024614999616 (cons 0 0 (cons 370653145074553600 0 (cons 0 0 (cons 0 3388795061848737280 (cons 0 0 (cons 2609490626341893120 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 53809903268104288 (cons 0 0 (cons 470558429378912704 0 (cons 0 0 (cons 618804590948467200 0 (cons 0 0 (cons 0 923936567734262528 nil)))))))) <|
  .cons 2 6 (cons 10703744247992770 0 (cons 0 0 (cons 34123934967027688 0 (cons 0 0 (cons 0 73324701316088384 (cons 0 0 (cons 13300289061056276 0 nil))))))) <|
  .cons 2 7 (cons 0 3408323413801060 (cons 0 0 (cons 47318702609812584 0 (cons 0 0 (cons 0 34267124997184668 (cons 0 0 (cons 0 8511653937162508 nil))))))) <|
  .cons 2 8 (cons 0 824528324852 (cons 0 0 (cons 4301399652483 0 (cons 0 0 (cons 0 4617714169021 (cons 0 0 (cons 1383674819773 0 nil))))))) <|
  .cons 2 9 (cons 0 1159004276840 (cons 0 0 (cons 0 5569323589844 (cons 0 0 (cons 11077079701637 0 (cons 0 0 (cons 0 2094111265135 nil))))))) <|
  .cons 3 3 (cons 0 222213441210703680 (cons 0 0 (cons 3944762459412527104 0 (cons 0 0 (cons 1455047715856279552 0 (cons 0 0 (cons 0 1348436685112104192 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 53809903268104288 0 (cons 0 0 (cons 0 470558429378912704 (cons 0 0 (cons 0 618804590948467200 (cons 0 0 (cons 923936567734262528 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 421175024614999616 (cons 0 0 (cons 370653145074553600 0 (cons 0 0 (cons 0 3388795061848737280 (cons 0 0 (cons 2609490626341893120 0 nil)))))))) <|
  .cons 3 6 (cons 3408323413801060 0 (cons 0 0 (cons 0 47318702609812584 (cons 0 0 (cons 34267124997184668 0 (cons 0 0 (cons 8511653937162508 0 nil))))))) <|
  .cons 3 7 (cons 10703744247992770 0 (cons 0 0 (cons 34123934967027688 0 (cons 0 0 (cons 0 73324701316088384 (cons 0 0 (cons 13300289061056276 0 nil))))))) <|
  .cons 3 8 (cons 1159004276840 0 (cons 0 0 (cons 5569323589844 0 (cons 0 0 (cons 0 11077079701637 (cons 0 0 (cons 2094111265135 0 nil))))))) <|
  .cons 3 9 (cons 0 824528324852 (cons 0 0 (cons 4301399652483 0 (cons 0 0 (cons 0 4617714169021 (cons 0 0 (cons 1383674819773 0 nil))))))) <|
  .cons 4 4 (cons 0 68832918450725272 (cons 0 0 (cons 225950789841818752 0 (cons 0 0 (cons 475320132764091072 0 (cons 0 0 (cons 0 437295982100060608 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 0 1025394288699555 (cons 0 0 (cons 21953849210813636 0 (cons 0 0 (cons 0 55801761888165456 (cons 0 0 (cons 37240379247230560 0 nil)))))))) <|
  .cons 4 7 (cons 0 0 (cons 7810622103365776 0 (cons 0 0 (cons 0 17644106094235262 (cons 0 0 (cons 31072176003928220 0 (cons 0 0 (cons 0 27218206353622884 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 775909746615 0 (cons 0 0 (cons 0 1700897080816 (cons 0 0 (cons 4235853472889 0 (cons 0 0 (cons 0 3841629595491 nil)))))))) <|
  .cons 4 9 (cons 0 0 (cons 0 289833843450 (cons 0 0 (cons 0 1772019637917 (cons 0 0 (cons 5589017912675 0 (cons 0 0 (cons 0 3705280870123 nil)))))))) <|
  .cons 5 5 (cons 0 68832918450725272 (cons 0 0 (cons 225950789841818752 0 (cons 0 0 (cons 475320132764091072 0 (cons 0 0 (cons 0 437295982100060608 nil))))))) <|
  .cons 5 6 (cons 0 0 (cons 0 7810622103365776 (cons 0 0 (cons 17644106094235262 0 (cons 0 0 (cons 0 31072176003928220 (cons 0 0 (cons 27218206353622884 0 nil)))))))) <|
  .cons 5 7 (cons 0 0 (cons 0 1025394288699555 (cons 0 0 (cons 21953849210813636 0 (cons 0 0 (cons 0 55801761888165456 (cons 0 0 (cons 37240379247230560 0 nil)))))))) <|
  .cons 5 8 (cons 0 0 (cons 289833843450 0 (cons 0 0 (cons 1772019637917 0 (cons 0 0 (cons 0 5589017912675 (cons 0 0 (cons 3705280870123 0 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 775909746615 0 (cons 0 0 (cons 0 1700897080816 (cons 0 0 (cons 4235853472889 0 (cons 0 0 (cons 0 3841629595491 nil)))))))) <|
  .cons 6 6 (cons 594537839736850 0 (cons 0 0 (cons 0 412049393777515 (cons 0 0 (cons 0 88619113604794 (cons 0 0 (cons 630470898043927 0 nil))))))) <|
  .cons 6 8 (cons 0 50754703761 (cons 0 0 (cons 64206465129 0 (cons 0 0 (cons 0 63486380678 (cons 0 0 (cons 9997101078 0 nil))))))) <|
  .cons 6 9 (cons 0 134303428476 (cons 0 0 (cons 97272116687 0 (cons 0 0 (cons 26544639684 0 (cons 0 0 (cons 0 144680205424 nil))))))) <|
  .cons 7 7 (cons 594537839736850 0 (cons 0 0 (cons 0 412049393777515 (cons 0 0 (cons 0 88619113604794 (cons 0 0 (cons 630470898043927 0 nil))))))) <|
  .cons 7 8 (cons 134303428476 0 (cons 0 0 (cons 0 97272116687 (cons 0 0 (cons 0 26544639684 (cons 0 0 (cons 144680205424 0 nil))))))) <|
  .cons 7 9 (cons 0 50754703761 (cons 0 0 (cons 64206465129 0 (cons 0 0 (cons 0 63486380678 (cons 0 0 (cons 9997101078 0 nil))))))) <|
  .cons 8 8 (cons 8673326 0 (cons 0 0 (cons 0 7273525 (cons 0 0 (cons 641168 0 (cons 0 0 (cons 7163606 0 nil))))))) <|
  .cons 9 9 (cons 8673326 0 (cons 0 0 (cons 0 7273525 (cons 0 0 (cons 641168 0 (cons 0 0 (cons 7163606 0 nil))))))) <|
  .nil

noncomputable def B2_t : Row := (cons 0 0 (cons 0 46330781166573977600 nil))
noncomputable def B2_x : Row := (cons 452625772734054400 0 (cons 0 0 (cons 0 1378909128805580800 (cons 0 0 (cons 0 6308836229408358400 (cons 0 0 (cons 81627019651475046400 0 (cons 0 0 (cons 0 264119068198856294400 (cons 0 0 (cons 387364727198790451200 0 (cons 0 0 (cons 0 269869898680133222400 (cons 0 0 (cons 72615330652671180800 0 nil)))))))))))))))
noncomputable def B2_p : Row := (cons 38183671903027200 0 (cons 0 0 (cons 492099079032012800 0 (cons 0 0 (cons 0 4794335989701017600 (cons 0 0 (cons 23089589353080422400 0 (cons 0 0 (cons 0 58017185708113920000 (cons 0 0 (cons 76572724296889139200 0 (cons 0 0 (cons 0 50229031128059084800 (cons 0 0 (cons 12931280062224793600 0 nil)))))))))))))))
noncomputable def B2_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 2624 (cons 0 0 (cons 11168 0 (cons 0 0 (cons 0 11872 (cons 0 0 (cons 2368 0 (cons 0 0 (cons 960 0 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 1632 (cons 0 0 (cons 15360 0 (cons 0 0 (cons 0 30944 (cons 0 0 (cons 24320 0 (cons 0 0 (cons 0 7104 nil))))))))))), (cons 0 140 (cons 0 0 (cons 0 2180 (cons 0 0 (cons 10040 0 (cons 0 0 (cons 0 11930 (cons 0 0 (cons 4210 0 nil))))))))), (cons 0 1210 (cons 0 0 (cons 7610 0 (cons 0 0 (cons 0 15600 (cons 0 0 (cons 13750 0 (cons 0 0 (cons 0 4550 nil))))))))), (cons 0 0 (cons 70 0 (cons 0 0 (cons 1430 0 (cons 0 0 (cons 0 7785 (cons 0 0 (cons 9975 0 (cons 0 0 (cons 0 3715 (cons 0 0 (cons 25 0 nil)))))))))))), (cons 0 0 (cons 605 0 (cons 0 0 (cons 0 5835 (cons 0 0 (cons 13800 0 (cons 0 0 (cons 0 13240 (cons 0 0 (cons 4855 0 (cons 0 0 (cons 0 185 nil))))))))))))⟩
noncomputable def B2_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 20906880 (cons 0 0 (cons 164034400 0 (cons 0 0 (cons 0 391659040 (cons 0 0 (cons 448974720 0 (cons 0 0 (cons 0 258499520 (cons 0 0 (cons 58465920 0 nil))))))))))))), (cons 0 0 (cons 0 0 (cons 11561120 0 (cons 0 0 (cons 0 52175680 (cons 0 0 (cons 92362400 0 (cons 0 0 (cons 0 68689600 (cons 0 0 (cons 10699840 0 (cons 0 0 (cons 7900800 0 nil))))))))))))), (cons 0 9278200 (cons 0 0 (cons 54092356 0 (cons 0 0 (cons 0 104839780 (cons 0 0 (cons 116636402 0 (cons 0 0 (cons 0 70021310 (cons 0 0 (cons 14060132 0 nil))))))))))), (cons 0 1434250 (cons 0 0 (cons 46346658 0 (cons 0 0 (cons 0 178885656 (cons 0 0 (cons 244910474 0 (cons 0 0 (cons 0 141196406 (cons 0 0 (cons 31487980 0 nil))))))))))), (cons 0 0 (cons 4639100 0 (cons 0 0 (cons 0 43742450 (cons 0 0 (cons 133178125 0 (cons 0 0 (cons 0 202786725 (cons 0 0 (cons 148265475 0 (cons 0 0 (cons 0 41476075 (cons 0 0 (cons 1522550 0 nil)))))))))))))), (cons 0 0 (cons 717125 0 (cons 0 0 (cons 0 27666175 (cons 0 0 (cons 113658850 0 (cons 0 0 (cons 0 171851800 (cons 0 0 (cons 114696375 0 (cons 0 0 (cons 0 30803325 (cons 0 0 (cons 205750 0 nil))))))))))))))⟩

theorem B2_n : numsOk 4398046511104000 4 10 823 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B2_t B2_x B2_p = true := by decide +kernel

theorem B2_zok : PD.sixOk 4 640 P2.D P2.zRow B2_z = true := by decide +kernel

theorem B2_lok : PD.sixOk 4 4213760 (P2.D * 823 * P2.d ^ 2) (P2.lRow 10 823 1) B2_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B2_1 : checkTen 4398046511104000 4 5 1073741824 (cst 25 0) 512 24 [1, 1, 1, 1, 4, 4, 64, 64, 1048576, 1048576] [15, 12, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 3, 2] B2_t B2_x B2_p B2_z B2_l B2 = true := by decide +kernel

theorem B2_pos : ModePosW ((10 : ℕ) / (823 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P2.a (zU P2.gx) (zV P2.gm) (zP P2.gp P2.gm)
    (lU ((10 : ℕ) / (823 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P2.a P2.gx) (lV ((10 : ℕ) / (823 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P2.a P2.gm P2.gx) (lP ((10 : ℕ) / (823 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P2.a P2.gp P2.gm P2.gx) :=
  PD.modePosW_of_ok (P := P2) (vn := 10) (vd := 823) (k := 1) (M := 640) (M' := 4213760) P2_ok (pipeNums_of_ok B2_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B2_zok B2_lok B2_1 (by change 25 = 5 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 1073741824 * 640 * 4213760 * 10 = 4398046511104000 * 4 ^ 2 * 823; norm_num)

end ShearStability.Cert.PipeData.L503
