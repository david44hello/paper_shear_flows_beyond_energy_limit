-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Couette.Cert

/-!
# Plane Couette flow: kernel checks for `a = 0` at `r = 5289 / 256`
-/

@[expose] public section

namespace ShearStability.Cert.CouData

open Row MeasureTheory
open scoped Interval

noncomputable def near6_a : Form :=
  .cons 0 0 (cons 0 0 (cons 3256979162487 0 (cons 0 0 (cons 253816409054 0 (cons 0 0 (cons 0 4000267908990 (cons 0 0 (cons 7058878152565 0 (cons 0 0 (cons 0 3030017686338 nil)))))))))) <|
  .cons 0 1 (cons 645812148169 0 (cons 0 0 (cons 1217746485967 0 (cons 0 0 (cons 0 1816871699689 (cons 0 0 (cons 3232200191685 0 (cons 0 0 (cons 0 1487493343265 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 640919144928 (cons 0 0 (cons 1157400635308 0 (cons 0 0 (cons 0 786749669771 (cons 0 0 (cons 144941651071 0 (cons 0 0 (cons 81869492809 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 354101279626 0 (cons 0 0 (cons 0 198148926556 (cons 0 0 (cons 385329785548 0 (cons 0 0 (cons 0 185892303139 (cons 0 0 (cons 207159799 0 nil)))))))))) <|
  .cons 1 2 (cons 33684943537 0 (cons 0 0 (cons 25102415517 0 (cons 0 0 (cons 0 88372337896 (cons 0 0 (cons 31716651190 0 (cons 0 0 (cons 20909812921 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 71772147325 0 (cons 0 0 (cons 43948597339 0 (cons 0 0 (cons 0 8316812832 (cons 0 0 (cons 0 3301837030 (cons 0 0 (cons 0 644861719 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near6_1 : checkFlat 68719476736 417602115840 0 169437298688 0 2229459222528 256 18 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near6_a = true := by decide +kernel

noncomputable def near6_b : Form :=
  .cons 0 0 (cons 0 0 (cons 3287443887381 0 (cons 0 0 (cons 39142424174 0 (cons 0 0 (cons 0 3190330886917 (cons 0 0 (cons 5799775363309 0 (cons 0 0 (cons 0 2393437148508 nil)))))))))) <|
  .cons 0 1 (cons 647533679884 0 (cons 0 0 (cons 1153702816620 0 (cons 0 0 (cons 0 1478546767284 (cons 0 0 (cons 2643425691769 0 (cons 0 0 (cons 0 1172476151374 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 644522605247 (cons 0 0 (cons 1136498204932 0 (cons 0 0 (cons 0 724835600865 (cons 0 0 (cons 124587636314 0 (cons 0 0 (cons 63579003256 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 348779830161 0 (cons 0 0 (cons 0 163734785741 (cons 0 0 (cons 317841278267 0 (cons 0 0 (cons 0 147190794234 (cons 0 0 (cons 239457360 0 nil)))))))))) <|
  .cons 1 2 (cons 34721741664 0 (cons 0 0 (cons 16592326608 0 (cons 0 0 (cons 0 70765175689 (cons 0 0 (cons 25593425510 0 (cons 0 0 (cons 16453858290 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 70865142310 0 (cons 0 0 (cons 44417297231 0 (cons 0 0 (cons 0 8667789479 (cons 0 0 (cons 0 2773306343 (cons 0 0 (cons 0 533829933 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near6_2 : checkFlat 68719476736 451866904832 0 176248848384 0 2273826570240 128 18 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] near6_b = true := by decide +kernel

theorem near6_pos {κ : ℝ} (h₁ : (201/128 : ℝ) ≤ κ) (h₂ : κ ≤ (205/128 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, flatDens (5289 / 256) κ v e y :=
  flat_near (A := 201) (H := 2) (d := 128) (L := 256) (rn := 5289) (rd := 256) near6_1 near6_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near7_a : Form :=
  .cons 0 0 (cons 0 0 (cons 3287418140605 0 (cons 0 0 (cons 39564236620 0 (cons 0 0 (cons 0 3191452626257 (cons 0 0 (cons 5800862845744 0 (cons 0 0 (cons 0 2393793246586 nil)))))))))) <|
  .cons 0 1 (cons 647529061288 0 (cons 0 0 (cons 1153851193879 0 (cons 0 0 (cons 0 1479007565148 (cons 0 0 (cons 2643918902179 0 (cons 0 0 (cons 0 1172650091534 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 644536762242 (cons 0 0 (cons 1136581435884 0 (cons 0 0 (cons 0 724936033269 (cons 0 0 (cons 124600475621 0 (cons 0 0 (cons 63598211261 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 348792258350 0 (cons 0 0 (cons 0 163781017075 (cons 0 0 (cons 317896666076 0 (cons 0 0 (cons 0 147211984758 (cons 0 0 (cons 239449829 0 nil)))))))))) <|
  .cons 1 2 (cons 34720011199 0 (cons 0 0 (cons 16608799450 0 (cons 0 0 (cons 0 70788665101 (cons 0 0 (cons 25597696238 0 (cons 0 0 (cons 16458536659 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 70864069160 0 (cons 0 0 (cons 44419745685 0 (cons 0 0 (cons 0 8667711804 (cons 0 0 (cons 0 2774394743 (cons 0 0 (cons 0 534072024 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near7_1 : checkFlat 68719476736 451860187392 0 176248848384 0 2273826570240 128 18 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] near7_a = true := by decide +kernel

noncomputable def near7_b : Form :=
  .cons 0 0 (cons 0 0 (cons 3315558389594 0 (cons 0 0 (cons 0 200999201552 (cons 0 0 (cons 0 2273463885049 (cons 0 0 (cons 4401402413198 0 (cons 0 0 (cons 0 1700344222151 nil)))))))))) <|
  .cons 0 1 (cons 648599568972 0 (cons 0 0 (cons 1083174791690 0 (cons 0 0 (cons 0 1108061821223 (cons 0 0 (cons 2003563059966 0 (cons 0 0 (cons 0 832885932690 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 647717352960 (cons 0 0 (cons 1106071050298 0 (cons 0 0 (cons 0 636886931407 (cons 0 0 (cons 88770926909 0 (cons 0 0 (cons 43497540256 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 342934406883 0 (cons 0 0 (cons 0 127441850595 (cons 0 0 (cons 246160749055 0 (cons 0 0 (cons 0 105888945442 (cons 0 0 (cons 276793699 0 nil)))))))))) <|
  .cons 1 2 (cons 35677979549 0 (cons 0 0 (cons 6829083292 0 (cons 0 0 (cons 0 47754640019 (cons 0 0 (cons 15570983618 0 (cons 0 0 (cons 11612264845 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 69945098563 0 (cons 0 0 (cons 44177385387 0 (cons 0 0 (cons 0 8523262090 (cons 0 0 (cons 0 2003226778 (cons 0 0 (cons 0 416005747 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near7_2 : checkFlat 68719476736 488190654720 0 183194615808 0 2318193917952 64 18 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1] near7_b = true := by decide +kernel

theorem near7_pos {κ : ℝ} (h₁ : (205/128 : ℝ) ≤ κ) (h₂ : κ ≤ (209/128 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, flatDens (5289 / 256) κ v e y :=
  flat_near (A := 205) (H := 2) (d := 128) (L := 256) (rn := 5289) (rd := 256) near7_1 near7_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near8_a : Form :=
  .cons 0 0 (cons 0 0 (cons 3320540972480 0 (cons 0 0 (cons 0 187206906619 (cons 0 0 (cons 0 2349653266750 (cons 0 0 (cons 4523577309528 0 (cons 0 0 (cons 0 1758886745597 nil)))))))))) <|
  .cons 0 1 (cons 649260406743 0 (cons 0 0 (cons 1091499074313 0 (cons 0 0 (cons 0 1143262361530 (cons 0 0 (cons 2060953460302 0 (cons 0 0 (cons 0 861305640649 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 647645181747 (cons 0 0 (cons 1107044698058 0 (cons 0 0 (cons 0 641964190849 (cons 0 0 (cons 92379940762 0 (cons 0 0 (cons 43960565198 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 343981497319 0 (cons 0 0 (cons 0 131069899284 (cons 0 0 (cons 252638373882 0 (cons 0 0 (cons 0 109263462382 (cons 0 0 (cons 265638258 0 nil)))))))))) <|
  .cons 1 2 (cons 35614368345 0 (cons 0 0 (cons 7698400453 0 (cons 0 0 (cons 0 49552221683 (cons 0 0 (cons 16580292598 0 (cons 0 0 (cons 11699536872 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 70249130865 0 (cons 0 0 (cons 43789306914 0 (cons 0 0 (cons 0 8403042794 (cons 0 0 (cons 0 1939787163 (cons 0 0 (cons 0 389034594 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near8_1 : checkFlat 68719476736 483939303680 0 182942957568 0 2318193917952 128 18 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] near8_a = true := by decide +kernel

noncomputable def near8_b : Form :=
  .cons 0 0 (cons 0 0 (cons 3423997952958 0 (cons 0 0 (cons 0 1151931424349 (cons 0 0 (cons 804025682391 0 (cons 0 0 (cons 141293371143 0 (cons 0 0 (cons 290676480820 0 nil)))))))))) <|
  .cons 0 1 (cons 651296059160 0 (cons 0 0 (cons 821036562687 0 (cons 0 0 (cons 52583706946 0 (cons 0 0 (cons 134148729748 0 (cons 0 0 (cons 121100457495 0 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 651835546950 (cons 0 0 (cons 958046448285 0 (cons 0 0 (cons 0 256508443551 (cons 0 0 (cons 0 79325757125 (cons 0 0 (cons 0 17982729648 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 322342076075 0 (cons 0 0 (cons 0 25003820396 (cons 0 0 (cons 49002452901 0 (cons 0 0 (cons 6613268187 0 (cons 0 0 (cons 526298694 0 nil)))))))))) <|
  .cons 1 2 (cons 40089008383 0 (cons 0 0 (cons 0 35978759571 (cons 0 0 (cons 48813293904 0 (cons 0 0 (cons 0 30937724426 (cons 0 0 (cons 0 2645607952 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 66190893178 0 (cons 0 0 (cons 41706770345 0 (cons 0 0 (cons 0 6272071749 (cons 0 0 (cons 1438900795 0 (cons 0 0 (cons 0 76700188 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near8_2 : checkFlat 68719476736 651356143872 0 212068204544 0 2495663308800 32 18 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] near8_b = true := by decide +kernel

theorem near8_pos {κ : ℝ} (h₁ : (209/128 : ℝ) ≤ κ) (h₂ : κ ≤ (225/128 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, flatDens (5289 / 256) κ v e y :=
  flat_near (A := 209) (H := 8) (d := 128) (L := 256) (rn := 5289) (rd := 256) near8_1 near8_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

end ShearStability.Cert.CouData
