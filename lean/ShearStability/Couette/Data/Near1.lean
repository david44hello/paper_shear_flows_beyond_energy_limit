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

noncomputable def near3_a : Form :=
  .cons 0 0 (cons 0 0 (cons 3128750493842 0 (cons 0 0 (cons 984599345871 0 (cons 0 0 (cons 0 7144015591505 (cons 0 0 (cons 12377541942820 0 (cons 0 0 (cons 0 5857868523551 nil)))))))))) <|
  .cons 0 1 (cons 636601722168 0 (cons 0 0 (cons 1456953976921 0 (cons 0 0 (cons 0 3255383256996 (cons 0 0 (cons 5847416491941 0 (cons 0 0 (cons 0 2920067701314 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 617546546362 (cons 0 0 (cons 1170557378024 0 (cons 0 0 (cons 0 874906616524 (cons 0 0 (cons 117483677100 0 (cons 0 0 (cons 165122853360 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 376548353564 0 (cons 0 0 (cons 0 361479640164 (cons 0 0 (cons 702826732297 0 (cons 0 0 (cons 0 366572805806 (cons 0 0 (cons 139729293 0 nil)))))))))) <|
  .cons 1 2 (cons 30058893599 0 (cons 0 0 (cons 46446067192 0 (cons 0 0 (cons 0 122565673391 (cons 0 0 (cons 28060351523 0 (cons 0 0 (cons 41840525154 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 75292839126 0 (cons 0 0 (cons 39255058614 0 (cons 0 0 (cons 0 5319218135 (cons 0 0 (cons 0 4180756271 (cons 0 0 (cons 0 1248059107 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near3_1 : checkFlat 68719476736 299000201472 0 143482945536 0 2051989831680 64 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near3_a = true := by decide +kernel

noncomputable def near3_b : Form :=
  .cons 0 0 (cons 0 0 (cons 3195687978085 0 (cons 0 0 (cons 662131766615 0 (cons 0 0 (cons 0 5709401676957 (cons 0 0 (cons 9862199017647 0 (cons 0 0 (cons 0 4488748521507 nil)))))))))) <|
  .cons 0 1 (cons 641843372189 0 (cons 0 0 (cons 1348022631983 0 (cons 0 0 (cons 0 2568875685399 (cons 0 0 (cons 4579612286796 0 (cons 0 0 (cons 0 2218909067104 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 630430030179 (cons 0 0 (cons 1180468789155 0 (cons 0 0 (cons 0 874604393579 (cons 0 0 (cons 159581036993 0 (cons 0 0 (cons 124137212240 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 365771427657 0 (cons 0 0 (cons 0 279699219908 (cons 0 0 (cons 544950137008 0 (cons 0 0 (cons 0 277138151471 (cons 0 0 (cons 161803627 0 nil)))))))))) <|
  .cons 1 2 (cons 31791449922 0 (cons 0 0 (cons 39068791069 0 (cons 0 0 (cons 0 115753507575 (cons 0 0 (cons 37292457178 0 (cons 0 0 (cons 31407440234 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 73665397884 0 (cons 0 0 (cons 42094422732 0 (cons 0 0 (cons 0 7120591878 (cons 0 0 (cons 0 4085836267 (cons 0 0 (cons 0 923100539 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near3_2 : checkFlat 68719476736 354306597120 0 156166520832 0 2140724527104 128 18 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near3_b = true := by decide +kernel

theorem near3_pos {κ : ℝ} (h₁ : (185/128 : ℝ) ≤ κ) (h₂ : κ ≤ (193/128 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, flatDens (5289 / 256) κ v e y :=
  flat_near (A := 185) (H := 4) (d := 128) (L := 256) (rn := 5289) (rd := 256) near3_1 near3_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near4_a : Form :=
  .cons 0 0 (cons 0 0 (cons 3194748517523 0 (cons 0 0 (cons 660771170058 0 (cons 0 0 (cons 0 5698919459336 (cons 0 0 (cons 9843334005239 0 (cons 0 0 (cons 0 4479162856696 nil)))))))))) <|
  .cons 0 1 (cons 641716264987 0 (cons 0 0 (cons 1346717802119 0 (cons 0 0 (cons 0 2563192504228 (cons 0 0 (cons 4570100648146 0 (cons 0 0 (cons 0 2214136546085 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 630500405358 (cons 0 0 (cons 1180857857744 0 (cons 0 0 (cons 0 874925181869 (cons 0 0 (cons 159659526074 0 (cons 0 0 (cons 124056404166 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 365574324012 0 (cons 0 0 (cons 0 279022741526 (cons 0 0 (cons 543796222169 0 (cons 0 0 (cons 0 276556423020 (cons 0 0 (cons 163559655 0 nil)))))))))) <|
  .cons 1 2 (cons 31800689607 0 (cons 0 0 (cons 39000182428 0 (cons 0 0 (cons 0 115694770606 (cons 0 0 (cons 37292340866 0 (cons 0 0 (cons 31391730278 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 73601617661 0 (cons 0 0 (cons 42199746545 0 (cons 0 0 (cons 0 7163405104 (cons 0 0 (cons 0 4104269415 (cons 0 0 (cons 0 928109102 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near4_1 : checkFlat 68719476736 354964896000 0 156216852480 0 2140724527104 128 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near4_a = true := by decide +kernel

noncomputable def near4_b : Form :=
  .cons 0 0 (cons 0 0 (cons 3226273865535 0 (cons 0 0 (cons 467127772864 0 (cons 0 0 (cons 0 4870627753047 (cons 0 0 (cons 8460362225808 0 (cons 0 0 (cons 0 3751165590027 nil)))))))))) <|
  .cons 0 1 (cons 643959633480 0 (cons 0 0 (cons 1283840126348 0 (cons 0 0 (cons 0 2191238471496 (cons 0 0 (cons 3897879459650 0 (cons 0 0 (cons 0 1847310623943 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 636216862098 (cons 0 0 (cons 1173928186576 0 (cons 0 0 (cons 0 841818378769 (cons 0 0 (cons 158877955997 0 (cons 0 0 (cons 103150498649 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 359833868149 0 (cons 0 0 (cons 0 237738233042 (cons 0 0 (cons 463181321451 0 (cons 0 0 (cons 0 230548328396 (cons 0 0 (cons 182596358 0 nil)))))))))) <|
  .cons 1 2 (cons 32740674236 0 (cons 0 0 (cons 32815551937 0 (cons 0 0 (cons 0 104461002160 (cons 0 0 (cons 36220895693 0 (cons 0 0 (cons 26163818110 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 72668802076 0 (cons 0 0 (cons 43329879678 0 (cons 0 0 (cons 0 7856859473 (cons 0 0 (cons 0 3813651509 (cons 0 0 (cons 0 788081973 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near4_2 : checkFlat 68719476736 385336224000 0 162759966720 0 2185091874816 256 18 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near4_b = true := by decide +kernel

theorem near4_pos {κ : ℝ} (h₁ : (193/128 : ℝ) ≤ κ) (h₂ : κ ≤ (197/128 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, flatDens (5289 / 256) κ v e y :=
  flat_near (A := 193) (H := 2) (d := 128) (L := 256) (rn := 5289) (rd := 256) near4_1 near4_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near5_a : Form :=
  .cons 0 0 (cons 0 0 (cons 3226280020497 0 (cons 0 0 (cons 467017959902 0 (cons 0 0 (cons 0 4869922053174 (cons 0 0 (cons 8459159107396 0 (cons 0 0 (cons 0 3750539468430 nil)))))))))) <|
  .cons 0 1 (cons 643955474399 0 (cons 0 0 (cons 1283814443535 0 (cons 0 0 (cons 0 2190952700233 (cons 0 0 (cons 3897328141269 0 (cons 0 0 (cons 0 1847002161745 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 636210345666 (cons 0 0 (cons 1173896837890 0 (cons 0 0 (cons 0 841743840748 (cons 0 0 (cons 158843137932 0 (cons 0 0 (cons 103133981283 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 359830530742 0 (cons 0 0 (cons 0 237707094105 (cons 0 0 (cons 463117068493 0 (cons 0 0 (cons 0 230509952755 (cons 0 0 (cons 182545491 0 nil)))))))))) <|
  .cons 1 2 (cons 32739099235 0 (cons 0 0 (cons 32815763553 0 (cons 0 0 (cons 0 104447894984 (cons 0 0 (cons 36212982268 0 (cons 0 0 (cons 26159644661 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 72671052169 0 (cons 0 0 (cons 43325553011 0 (cons 0 0 (cons 0 7855388404 (cons 0 0 (cons 0 3813063437 (cons 0 0 (cons 0 787983299 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near5_1 : checkFlat 68719476736 385329768704 0 162759966720 0 2185091874816 256 18 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near5_a = true := by decide +kernel

noncomputable def near5_b : Form :=
  .cons 0 0 (cons 0 0 (cons 3256989820453 0 (cons 0 0 (cons 253883204643 0 (cons 0 0 (cons 0 4000682173355 (cons 0 0 (cons 7059693483042 0 (cons 0 0 (cons 0 3030531454107 nil)))))))))) <|
  .cons 0 1 (cons 645813793351 0 (cons 0 0 (cons 1217747608732 0 (cons 0 0 (cons 0 1816970313246 (cons 0 0 (cons 3232524760394 0 (cons 0 0 (cons 0 1487738394336 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 640911140368 (cons 0 0 (cons 1157442465857 0 (cons 0 0 (cons 0 786873336418 (cons 0 0 (cons 144991273962 0 (cons 0 0 (cons 81891658630 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 354097690792 0 (cons 0 0 (cons 0 198148216222 (cons 0 0 (cons 385359466209 0 (cons 0 0 (cons 0 185921169097 (cons 0 0 (cons 207113303 0 nil)))))))))) <|
  .cons 1 2 (cons 33685687104 0 (cons 0 0 (cons 25111865034 0 (cons 0 0 (cons 0 88402379991 (cons 0 0 (cons 31730901940 0 (cons 0 0 (cons 20915066904 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 71772850732 0 (cons 0 0 (cons 43949701617 0 (cons 0 0 (cons 0 8317167904 (cons 0 0 (cons 0 3303347597 (cons 0 0 (cons 0 645119797 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near5_2 : checkFlat 68719476736 417608702208 0 169437298688 0 2229459222528 256 18 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near5_b = true := by decide +kernel

theorem near5_pos {κ : ℝ} (h₁ : (197/128 : ℝ) ≤ κ) (h₂ : κ ≤ (201/128 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, flatDens (5289 / 256) κ v e y :=
  flat_near (A := 197) (H := 2) (d := 128) (L := 256) (rn := 5289) (rd := 256) near5_1 near5_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

end ShearStability.Cert.CouData
