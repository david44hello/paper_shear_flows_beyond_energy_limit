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

noncomputable def near9_a : Form :=
  .cons 0 0 (cons 0 0 (cons 3424359162586 0 (cons 0 0 (cons 0 1151391421011 (cons 0 0 (cons 801316712602 0 (cons 0 0 (cons 144892490044 0 (cons 0 0 (cons 289183225629 0 nil)))))))))) <|
  .cons 0 1 (cons 651317520795 0 (cons 0 0 (cons 821509894828 0 (cons 0 0 (cons 51294406017 0 (cons 0 0 (cons 135797067798 0 (cons 0 0 (cons 120394528711 0 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 651841861602 (cons 0 0 (cons 958115552276 0 (cons 0 0 (cons 0 256788560018 (cons 0 0 (cons 0 79159536707 (cons 0 0 (cons 0 17969998893 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 322394624854 0 (cons 0 0 (cons 0 25117480177 (cons 0 0 (cons 49170301194 0 (cons 0 0 (cons 6535612022 0 (cons 0 0 (cons 525409071 0 nil)))))))))) <|
  .cons 1 2 (cons 40082392120 0 (cons 0 0 (cons 0 35917043491 (cons 0 0 (cons 48711059853 0 (cons 0 0 (cons 0 30887583258 (cons 0 0 (cons 0 2643690161 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 66204161332 0 (cons 0 0 (cons 41682438430 0 (cons 0 0 (cons 0 6268928841 (cons 0 0 (cons 1441602846 0 (cons 0 0 (cons 0 75495959 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near9_1 : checkFlat 68719476736 650884284672 0 212068204544 0 2495663308800 32 18 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1] near9_a = true := by decide +kernel

noncomputable def near9_b : Form :=
  .cons 0 0 (cons 0 0 (cons 3494341913885 0 (cons 0 0 (cons 0 2157949221408 (cons 0 0 (cons 3794146645007 0 (cons 0 0 (cons 0 3564739076107 (cons 0 0 (cons 1864952472210 0 nil)))))))))) <|
  .cons 0 1 (cons 647527189655 0 (cons 0 0 (cons 529592944186 0 (cons 0 0 (cons 1112891073918 0 (cons 0 0 (cons 0 1400830970380 (cons 0 0 (cons 847278412734 0 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 650339541668 (cons 0 0 (cons 788124416191 0 (cons 0 0 (cons 210117264729 0 (cons 0 0 (cons 0 303114450874 (cons 0 0 (cons 0 70241841409 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 298343869999 0 (cons 0 0 (cons 55999617852 0 (cons 0 0 (cons 0 96807990982 (cons 0 0 (cons 86947640546 0 (cons 0 0 (cons 1044824117 0 nil)))))))))) <|
  .cons 1 2 (cons 44891145784 0 (cons 0 0 (cons 0 86768384217 (cons 0 0 (cons 164015960998 0 (cons 0 0 (cons 0 91897312174 (cons 0 0 (cons 0 14191569897 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 60563904262 0 (cons 0 0 (cons 40709492200 0 (cons 0 0 (cons 907408262 0 (cons 0 0 (cons 5390154196 0 (cons 0 0 (cons 67049119 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near9_2 : checkFlat 68719476736 858131022080 0 243340935168 0 2673132699648 32 18 [3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 2, 1, 1, 1] near9_b = true := by decide +kernel

theorem near9_pos {κ : ℝ} (h₁ : (225/128 : ℝ) ≤ κ) (h₂ : κ ≤ (241/128 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, flatDens (5289 / 256) κ v e y :=
  flat_near (A := 225) (H := 8) (d := 128) (L := 256) (rn := 5289) (rd := 256) near9_1 near9_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near10_a : Form :=
  .cons 0 0 (cons 0 0 (cons 3494737971317 0 (cons 0 0 (cons 0 2157259752201 (cons 0 0 (cons 3790380353929 0 (cons 0 0 (cons 0 3560105194819 (cons 0 0 (cons 1863214954878 0 nil)))))))))) <|
  .cons 0 1 (cons 647558414277 0 (cons 0 0 (cons 530086198690 0 (cons 0 0 (cons 1111344571207 0 (cons 0 0 (cons 0 1398858024684 (cons 0 0 (cons 846468339060 0 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 650347353175 (cons 0 0 (cons 788282255930 0 (cons 0 0 (cons 209500980347 0 (cons 0 0 (cons 0 302851286725 (cons 0 0 (cons 0 70151886779 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 298395183805 0 (cons 0 0 (cons 55880883833 0 (cons 0 0 (cons 0 96623956492 (cons 0 0 (cons 86860017849 0 (cons 0 0 (cons 1043727730 0 nil)))))))))) <|
  .cons 1 2 (cons 44887212517 0 (cons 0 0 (cons 0 86696131232 (cons 0 0 (cons 163853484588 0 (cons 0 0 (cons 0 91819393355 (cons 0 0 (cons 0 14170443927 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 60576082373 0 (cons 0 0 (cons 40693208096 0 (cons 0 0 (cons 894725415 0 (cons 0 0 (cons 5384385728 0 (cons 0 0 (cons 66843084 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near10_1 : checkFlat 68719476736 857625608448 0 243340935168 0 2673132699648 32 18 [3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 2, 1, 1, 1] near10_a = true := by decide +kernel

noncomputable def near10_b : Form :=
  .cons 0 0 (cons 0 0 (cons 3531076863606 0 (cons 0 0 (cons 0 3288757925047 (cons 0 0 (cons 6971294915518 0 (cons 0 0 (cons 0 6979498706120 (cons 0 0 (cons 3119511461295 0 nil)))))))))) <|
  .cons 0 1 (cons 636740534197 0 (cons 0 0 (cons 205084269335 0 (cons 0 0 (cons 2156011608917 0 (cons 0 0 (cons 0 2723277422171 (cons 0 0 (cons 1402640605325 0 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 639755858299 (cons 0 0 (cons 557342553992 0 (cons 0 0 (cons 808718828514 0 (cons 0 0 (cons 0 538411999590 (cons 0 0 (cons 0 149323203366 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 267064773451 0 (cons 0 0 (cons 128762312076 0 (cons 0 0 (cons 0 209652664379 (cons 0 0 (cons 144473039637 0 (cons 0 0 (cons 1675707535 0 nil)))))))))) <|
  .cons 1 2 (cons 49666519822 0 (cons 0 0 (cons 0 136180274665 (cons 0 0 (cons 293816725643 0 (cons 0 0 (cons 0 155794750317 (cons 0 0 (cons 0 32120538622 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 53990101291 0 (cons 0 0 (cons 29265739481 0 (cons 0 0 (cons 16682096436 0 (cons 0 0 (cons 13952974054 0 (cons 0 0 (cons 890968990 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near10_2 : checkFlat 68719476736 1110565880064 0 276761149440 0 2850602090496 32 18 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1] near10_b = true := by decide +kernel

theorem near10_pos {κ : ℝ} (h₁ : (241/128 : ℝ) ≤ κ) (h₂ : κ ≤ (257/128 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, flatDens (5289 / 256) κ v e y :=
  flat_near (A := 241) (H := 8) (d := 128) (L := 256) (rn := 5289) (rd := 256) near10_1 near10_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near11_a : Form :=
  .cons 0 0 (cons 0 0 (cons 3527896779318 0 (cons 0 0 (cons 0 3306559907555 (cons 0 0 (cons 7032807461244 0 (cons 0 0 (cons 0 7044192855309 (cons 0 0 (cons 3141403441130 0 nil)))))))))) <|
  .cons 0 1 (cons 636174298735 0 (cons 0 0 (cons 198485907593 0 (cons 0 0 (cons 2177450887815 0 (cons 0 0 (cons 0 2749244914119 (cons 0 0 (cons 1412630905224 0 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 639008782976 (cons 0 0 (cons 551943560233 0 (cons 0 0 (cons 820424473947 0 (cons 0 0 (cons 0 541912631560 (cons 0 0 (cons 0 151024014816 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 266253636776 0 (cons 0 0 (cons 130491748830 0 (cons 0 0 (cons 0 212116394848 (cons 0 0 (cons 145589117136 0 (cons 0 0 (cons 1680544868 0 nil)))))))))) <|
  .cons 1 2 (cons 49700816113 0 (cons 0 0 (cons 0 136911661715 (cons 0 0 (cons 296065448013 0 (cons 0 0 (cons 0 156698964136 (cons 0 0 (cons 0 32537195116 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 53883065247 0 (cons 0 0 (cons 28886392301 0 (cons 0 0 (cons 17037985148 0 (cons 0 0 (cons 14128608218 0 (cons 0 0 (cons 912531353 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near11_1 : checkFlat 68719476736 1114689757264 0 276944650240 0 2850602090496 32 18 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1] near11_a = true := by decide +kernel

noncomputable def near11_b : Form :=
  .cons 0 0 (cons 0 0 (cons 3533991137857 0 (cons 0 0 (cons 0 4038654043741 (cons 0 0 (cons 9163719348512 0 (cons 0 0 (cons 0 9227315260432 (cons 0 0 (cons 3887124892265 0 nil)))))))))) <|
  .cons 0 1 (cons 620515031116 0 (cons 0 0 (cons 0 10336619690 (cons 0 0 (cons 2918408231663 0 (cons 0 0 (cons 0 3627781957457 (cons 0 0 (cons 1748360269826 0 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 620284060500 (cons 0 0 (cons 387491830660 0 (cons 0 0 (cons 1183157617761 0 (cons 0 0 (cons 0 676545485328 (cons 0 0 (cons 0 195294684489 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 237520623216 0 (cons 0 0 (cons 201307686688 0 (cons 0 0 (cons 0 300699955551 (cons 0 0 (cons 183859519139 0 (cons 0 0 (cons 1646501767 0 nil)))))))))) <|
  .cons 1 2 (cons 50302038292 0 (cons 0 0 (cons 0 150264038901 (cons 0 0 (cons 356114062158 0 (cons 0 0 (cons 0 187218678961 (cons 0 0 (cons 0 43241685806 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 52336267784 0 (cons 0 0 (cons 10075131215 0 (cons 0 0 (cons 30676578524 0 (cons 0 0 (cons 19611061645 0 (cons 0 0 (cons 1551939790 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near11_2 : checkFlat 68719476736 1279489885648 0 296687239168 0 2950428622848 32 18 [4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1] near11_b = true := by decide +kernel

theorem near11_pos {κ : ℝ} (h₁ : (257/128 : ℝ) ≤ κ) (h₂ : κ ≤ (133/64 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, flatDens (5289 / 256) κ v e y :=
  flat_near (A := 514) (H := 9) (d := 256) (L := 16) (rn := 5289) (rd := 256) near11_1 near11_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

end ShearStability.Cert.CouData
