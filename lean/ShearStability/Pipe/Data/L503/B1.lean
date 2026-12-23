-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L503.Profile

/-!
# A wavevector with a weight, B1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L503

open ShearStability.Tube Row

noncomputable def B1 : Form :=
  .cons 0 0 (cons 18283820309121533952 0 (cons 0 0 (cons 40490540064930889728 0 (cons 0 0 (cons 0 4602086094477419520 (cons 0 0 (cons 0 17614371640719138816 nil))))))) <|
  .cons 0 2 (cons 14503814038016282624 0 (cons 0 0 (cons 103648725194944053248 0 (cons 0 0 (cons 0 5674147983002160128 (cons 0 0 (cons 0 19394476695688708096 nil))))))) <|
  .cons 0 3 (cons 52210569436958056448 0 (cons 0 0 (cons 0 387941861477825839104 (cons 0 0 (cons 645613871780306223104 0 (cons 0 0 (cons 0 315769684870220152832 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 24270589808376078336 (cons 0 0 (cons 33306379575479980032 0 (cons 0 0 (cons 0 64635523760278478848 (cons 0 0 (cons 36933148718698848256 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2182040160567169536 0 (cons 0 0 (cons 0 12755520358382981120 (cons 0 0 (cons 20553654026079305728 0 (cons 0 0 (cons 0 10372403954293837824 nil)))))))) <|
  .cons 0 6 (cons 62292033021176632 0 (cons 0 0 (cons 396468386830981504 0 (cons 0 0 (cons 0 505724407593289344 (cons 0 0 (cons 33708007820101612 0 nil))))))) <|
  .cons 0 7 (cons 0 153676205777380160 (cons 0 0 (cons 44122432909991520 0 (cons 0 0 (cons 351338524323389056 0 (cons 0 0 (cons 0 244261656124990656 nil))))))) <|
  .cons 0 8 (cons 0 7266729134048 (cons 0 0 (cons 0 12020332383650 (cons 0 0 (cons 43740386975326 0 (cons 0 0 (cons 0 26619073245268 nil))))))) <|
  .cons 0 9 (cons 333931661622 0 (cons 0 0 (cons 0 20543580556718 (cons 0 0 (cons 21101546883993 0 (cons 0 0 (cons 1609278687622 0 nil))))))) <|
  .cons 1 1 (cons 18283820309121533952 0 (cons 0 0 (cons 40490540064930889728 0 (cons 0 0 (cons 0 4602086094477419520 (cons 0 0 (cons 0 17614371640719138816 nil))))))) <|
  .cons 1 2 (cons 0 52210569436958056448 (cons 0 0 (cons 387941861477825839104 0 (cons 0 0 (cons 0 645613871780306223104 (cons 0 0 (cons 315769684870220152832 0 nil))))))) <|
  .cons 1 3 (cons 14503814038016282624 0 (cons 0 0 (cons 103648725194944053248 0 (cons 0 0 (cons 0 5674147983002160128 (cons 0 0 (cons 0 19394476695688708096 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2182040160567169536 (cons 0 0 (cons 12755520358382981120 0 (cons 0 0 (cons 0 20553654026079305728 (cons 0 0 (cons 10372403954293837824 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 24270589808376078336 (cons 0 0 (cons 33306379575479980032 0 (cons 0 0 (cons 0 64635523760278478848 (cons 0 0 (cons 36933148718698848256 0 nil)))))))) <|
  .cons 1 6 (cons 153676205777380160 0 (cons 0 0 (cons 0 44122432909991520 (cons 0 0 (cons 0 351338524323389056 (cons 0 0 (cons 244261656124990656 0 nil))))))) <|
  .cons 1 7 (cons 62292033021176632 0 (cons 0 0 (cons 396468386830981504 0 (cons 0 0 (cons 0 505724407593289344 (cons 0 0 (cons 33708007820101612 0 nil))))))) <|
  .cons 1 8 (cons 0 333931661622 (cons 0 0 (cons 20543580556718 0 (cons 0 0 (cons 0 21101546883993 (cons 0 0 (cons 0 1609278687622 nil))))))) <|
  .cons 1 9 (cons 0 7266729134048 (cons 0 0 (cons 0 12020332383650 (cons 0 0 (cons 43740386975326 0 (cons 0 0 (cons 0 26619073245268 nil))))))) <|
  .cons 2 2 (cons 0 19363486455528972288 (cons 0 0 (cons 99678718308070359040 0 (cons 0 0 (cons 233308628013080477696 0 (cons 0 0 (cons 0 140115803842071216128 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 7906743116832288768 (cons 0 0 (cons 0 25226849828615446528 (cons 0 0 (cons 2034322049805202176 0 (cons 0 0 (cons 4741096173337574400 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 6761611417822305280 0 (cons 0 0 (cons 0 11761286684159113216 (cons 0 0 (cons 31635160377490989056 0 (cons 0 0 (cons 0 24023769895238438912 nil)))))))) <|
  .cons 2 6 (cons 135222572411377440 0 (cons 0 0 (cons 162299609898540704 0 (cons 0 0 (cons 0 471386460761010176 (cons 0 0 (cons 98641545742166544 0 nil))))))) <|
  .cons 2 7 (cons 0 96193914445667312 (cons 0 0 (cons 337736977924756672 0 (cons 0 0 (cons 0 302458670116868992 (cons 0 0 (cons 90913965695534768 0 nil))))))) <|
  .cons 2 8 (cons 0 8265099463967 (cons 0 0 (cons 11653065470569 0 (cons 0 0 (cons 154930204469 0 (cons 0 0 (cons 0 4633920383359 nil))))))) <|
  .cons 2 9 (cons 0 3967701338977 (cons 0 0 (cons 0 22498183843829 (cons 0 0 (cons 50252508305426 0 (cons 0 0 (cons 0 17440751205502 nil))))))) <|
  .cons 3 3 (cons 0 19363486455528972288 (cons 0 0 (cons 99678718308070359040 0 (cons 0 0 (cons 233308628013080477696 0 (cons 0 0 (cons 0 140115803842071216128 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 6761611417822305280 (cons 0 0 (cons 11761286684159113216 0 (cons 0 0 (cons 0 31635160377490989056 (cons 0 0 (cons 24023769895238438912 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 7906743116832288768 (cons 0 0 (cons 0 25226849828615446528 (cons 0 0 (cons 2034322049805202176 0 (cons 0 0 (cons 4741096173337574400 0 nil)))))))) <|
  .cons 3 6 (cons 96193914445667312 0 (cons 0 0 (cons 0 337736977924756672 (cons 0 0 (cons 302458670116868992 0 (cons 0 0 (cons 0 90913965695534768 nil))))))) <|
  .cons 3 7 (cons 135222572411377440 0 (cons 0 0 (cons 162299609898540704 0 (cons 0 0 (cons 0 471386460761010176 (cons 0 0 (cons 98641545742166544 0 nil))))))) <|
  .cons 3 8 (cons 3967701338977 0 (cons 0 0 (cons 22498183843829 0 (cons 0 0 (cons 0 50252508305426 (cons 0 0 (cons 17440751205502 0 nil))))))) <|
  .cons 3 9 (cons 0 8265099463967 (cons 0 0 (cons 11653065470569 0 (cons 0 0 (cons 154930204469 0 (cons 0 0 (cons 0 4633920383359 nil))))))) <|
  .cons 4 4 (cons 0 977898617443316352 (cons 0 0 (cons 5405416426114479104 0 (cons 0 0 (cons 3057782801931967488 0 (cons 0 0 (cons 0 3095428082009937408 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 0 59937541509806336 (cons 0 0 (cons 226455196083375552 0 (cons 0 0 (cons 0 146778128125090176 (cons 0 0 (cons 0 17756942084725748 nil)))))))) <|
  .cons 4 7 (cons 0 0 (cons 0 27124061639102180 (cons 0 0 (cons 0 160349234168204736 (cons 0 0 (cons 417186135833259648 0 (cons 0 0 (cons 0 232678072852144416 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 0 233475524865 (cons 0 0 (cons 0 12211244245009 (cons 0 0 (cons 27415138405581 0 (cons 0 0 (cons 0 14544442330627 nil)))))))) <|
  .cons 4 9 (cons 0 0 (cons 3924922584850 0 (cons 0 0 (cons 0 11716550977086 (cons 0 0 (cons 3279490918298 0 (cons 0 0 (cons 3838684870041 0 nil)))))))) <|
  .cons 5 5 (cons 0 977898617443316352 (cons 0 0 (cons 5405416426114479104 0 (cons 0 0 (cons 3057782801931967488 0 (cons 0 0 (cons 0 3095428082009937408 nil))))))) <|
  .cons 5 6 (cons 0 0 (cons 27124061639102180 0 (cons 0 0 (cons 160349234168204736 0 (cons 0 0 (cons 0 417186135833259648 (cons 0 0 (cons 232678072852144416 0 nil)))))))) <|
  .cons 5 7 (cons 0 0 (cons 0 59937541509806336 (cons 0 0 (cons 226455196083375552 0 (cons 0 0 (cons 0 146778128125090176 (cons 0 0 (cons 0 17756942084725748 nil)))))))) <|
  .cons 5 8 (cons 0 0 (cons 0 3924922584850 (cons 0 0 (cons 11716550977086 0 (cons 0 0 (cons 0 3279490918298 (cons 0 0 (cons 0 3838684870041 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 0 233475524865 (cons 0 0 (cons 0 12211244245009 (cons 0 0 (cons 27415138405581 0 (cons 0 0 (cons 0 14544442330627 nil)))))))) <|
  .cons 6 6 (cons 2433690158279390 0 (cons 0 0 (cons 0 77577727302510 (cons 0 0 (cons 0 1717957022551817 (cons 0 0 (cons 1965539089338573 0 nil))))))) <|
  .cons 6 8 (cons 0 143605487898 (cons 0 0 (cons 84150076394 0 (cons 0 0 (cons 67126049076 0 (cons 0 0 (cons 4943517476 0 nil))))))) <|
  .cons 6 9 (cons 0 230099481738 (cons 0 0 (cons 0 29384488572 (cons 0 0 (cons 434033217001 0 (cons 0 0 (cons 0 411431199297 nil))))))) <|
  .cons 7 7 (cons 2433690158279390 0 (cons 0 0 (cons 0 77577727302510 (cons 0 0 (cons 0 1717957022551817 (cons 0 0 (cons 1965539089338573 0 nil))))))) <|
  .cons 7 8 (cons 230099481738 0 (cons 0 0 (cons 29384488572 0 (cons 0 0 (cons 0 434033217001 (cons 0 0 (cons 411431199297 0 nil))))))) <|
  .cons 7 9 (cons 0 143605487898 (cons 0 0 (cons 84150076394 0 (cons 0 0 (cons 67126049076 0 (cons 0 0 (cons 4943517476 0 nil))))))) <|
  .cons 8 8 (cons 7616064 0 (cons 0 0 (cons 0 184256 (cons 0 0 (cons 0 18877840 (cons 0 0 (cons 17473064 0 nil))))))) <|
  .cons 9 9 (cons 7616064 0 (cons 0 0 (cons 0 184256 (cons 0 0 (cons 0 18877840 (cons 0 0 (cons 17473064 0 nil))))))) <|
  .nil

noncomputable def B1_t : Row := (cons 0 0 (cons 0 1482584997330367283200 nil))
noncomputable def B1_x : Row := (cons 28968049454979481600 0 (cons 0 0 (cons 0 88250184243557171200 (cons 0 0 (cons 0 403765518682134937600 (cons 0 0 (cons 5224129257694402969600 0 (cons 0 0 (cons 0 16903620364726802841600 (cons 0 0 (cons 24791342540722588876800 0 (cons 0 0 (cons 0 17271673515528526233600 (cons 0 0 (cons 4647381161770955571200 0 nil)))))))))))))))
noncomputable def B1_p : Row := (cons 610938750448435200 0 (cons 0 0 (cons 7873585264512204800 0 (cons 0 0 (cons 0 76709375835216281600 (cons 0 0 (cons 369433429649286758400 0 (cons 0 0 (cons 0 928274971329822720000 (cons 0 0 (cons 1225163588750226227200 0 (cons 0 0 (cons 0 803664498048945356800 (cons 0 0 (cons 206900480995596697600 0 nil)))))))))))))))
noncomputable def B1_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 1536 (cons 0 0 (cons 2176 0 (cons 0 0 (cons 768 0 (cons 0 0 (cons 0 2176 (cons 0 0 (cons 768 0 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 1536 (cons 0 0 (cons 10624 0 (cons 0 0 (cons 0 17536 (cons 0 0 (cons 11520 0 (cons 0 0 (cons 0 3072 nil))))))))))), (cons 130 0 (cons 0 0 (cons 0 1860 (cons 0 0 (cons 5920 0 (cons 0 0 (cons 0 6460 (cons 0 0 (cons 2270 0 nil))))))))), (cons 0 1000 (cons 0 0 (cons 4920 0 (cons 0 0 (cons 0 6440 (cons 0 0 (cons 3370 0 (cons 0 0 (cons 0 850 nil))))))))), (cons 0 0 (cons 0 65 (cons 0 0 (cons 1365 0 (cons 0 0 (cons 0 4905 (cons 0 0 (cons 5660 0 (cons 0 0 (cons 0 2060 (cons 0 0 (cons 5 0 nil)))))))))))), (cons 0 0 (cons 500 0 (cons 0 0 (cons 0 3720 (cons 0 0 (cons 5505 0 (cons 0 0 (cons 0 3120 (cons 0 0 (cons 855 0 (cons 0 0 (cons 0 20 nil))))))))))))⟩
noncomputable def B1_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 31045120 (cons 0 0 (cons 194527360 0 (cons 0 0 (cons 0 429994240 (cons 0 0 (cons 458328960 0 (cons 0 0 (cons 0 240088320 (cons 0 0 (cons 50565120 0 nil))))))))))))), (cons 0 0 (cons 0 0 (cons 0 2106880 (cons 0 0 (cons 74904960 0 (cons 0 0 (cons 0 155963520 (cons 0 0 (cons 128541440 0 (cons 0 0 (cons 0 48842240 (cons 0 0 (cons 12641280 0 nil))))))))))))), (cons 0 14062950 (cons 0 0 (cons 56787276 0 (cons 0 0 (cons 0 41877984 (cons 0 0 (cons 0 1281524 (cons 0 0 (cons 6670230 0 (cons 0 0 (cons 0 6235048 nil))))))))))), (cons 0 8562400 (cons 0 0 (cons 76456224 0 (cons 0 0 (cons 0 182012984 (cons 0 0 (cons 216547538 0 (cons 0 0 (cons 0 129475266 (cons 0 0 (cons 32307688 0 nil))))))))))), (cons 0 0 (cons 7031475 0 (cons 0 0 (cons 0 46666575 (cons 0 0 (cons 89137575 0 (cons 0 0 (cons 0 100255200 (cons 0 0 (cons 65017400 0 (cons 0 0 (cons 0 14401875 (cons 0 0 (cons 329200 0 nil)))))))))))))), (cons 0 0 (cons 4281200 0 (cons 0 0 (cons 0 49263600 (cons 0 0 (cons 137997925 0 (cons 0 0 (cons 0 191249900 (cons 0 0 (cons 127792475 0 (cons 0 0 (cons 0 33992400 (cons 0 0 (cons 82300 0 nil))))))))))))))⟩

theorem B1_n : numsOk 17592186044416000 8 10 823 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B1_t B1_x B1_p = true := by decide +kernel

theorem B1_zok : PD.sixOk 8 640 P1.D P1.zRow B1_z = true := by decide +kernel

theorem B1_lok : PD.sixOk 8 16855040 (P1.D * 823 * P1.d ^ 2) (P1.lRow 10 823 1) B1_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B1_1 : checkTen 17592186044416000 8 5 4294967296 (cst 25 0) 512 24 [2, 2, 1, 1, 4, 4, 256, 256, 4194304, 4194304] [20, 22, 18, 20, 16, 18, 15, 16, 18, 15, 16, 13, 14, 15, 12, 13, 14, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6] B1_t B1_x B1_p B1_z B1_l B1 = true := by decide +kernel

theorem B1_pos : ModePosW ((10 : ℕ) / (823 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P1.a (zU P1.gx) (zV P1.gm) (zP P1.gp P1.gm)
    (lU ((10 : ℕ) / (823 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P1.a P1.gx) (lV ((10 : ℕ) / (823 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P1.a P1.gm P1.gx) (lP ((10 : ℕ) / (823 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P1.a P1.gp P1.gm P1.gx) :=
  PD.modePosW_of_ok (P := P1) (vn := 10) (vd := 823) (k := 1) (M := 640) (M' := 16855040) P1_ok (pipeNums_of_ok B1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B1_zok B1_lok B1_1 (by change 25 = 5 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 4294967296 * 640 * 16855040 * 10 = 17592186044416000 * 8 ^ 2 * 823; norm_num)

end ShearStability.Cert.PipeData.L503
