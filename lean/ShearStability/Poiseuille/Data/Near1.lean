-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for `a = 0` at `r = 99 / 2`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def near4 : Form :=
  .cons 0 0 (cons 0 0 (cons 188351726162 0 (cons 0 0 (cons 0 95856602069 (cons 0 0 (cons 2185841916448 0 (cons 0 0 (cons 0 5323111522084 (cons 0 0 (cons 3305086346595 0 nil)))))))))) <|
  .cons 0 1 (cons 18574098251 0 (cons 0 0 (cons 123074011161 0 (cons 0 0 (cons 706568825182 0 (cons 0 0 (cons 0 2087038345018 (cons 0 0 (cons 1367841485094 0 nil))))))))) <|
  .cons 0 2 (cons 0 61586844905 (cons 0 0 (cons 279543444492 0 (cons 0 0 (cons 0 555661767172 (cons 0 0 (cons 655098812877 0 (cons 0 0 (cons 0 319368036961 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 20653818926 0 (cons 0 0 (cons 74413969238 0 (cons 0 0 (cons 0 215390257358 (cons 0 0 (cons 144624597465 0 (cons 0 0 (cons 0 320962770 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 8809620636 0 (cons 0 0 (cons 0 71931189997 (cons 0 0 (cons 134626272381 0 (cons 0 0 (cons 0 74705423407 (cons 0 0 (cons 480778020 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 6161443273 0 (cons 0 0 (cons 6742442531 0 (cons 0 0 (cons 0 20457260290 (cons 0 0 (cons 14945776416 0 (cons 0 0 (cons 0 1032136323 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near4_1 : checkLine 4294967296 53061795072 0 15098445824 0 398626652160 256 18 [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 3, 3, 3, 3, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near4 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near4_2 : checkLine 4294967296 56689952000 0 15605956608 0 405270429696 256 18 [18, 15, 12, 9, 9, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near4 = true := by decide +kernel

theorem near4_pos {κ : ℝ} (h₁ : (15/8 : ℝ) ≤ κ) (h₂ : κ ≤ (61/32 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 240) (H := 2) (d := 128) (L := 16) near4_1 near4_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near5 : Form :=
  .cons 0 0 (cons 0 0 (cons 188213733042 0 (cons 0 0 (cons 0 30555008828 (cons 0 0 (cons 1640583400623 0 (cons 0 0 (cons 0 4223880349045 (cons 0 0 (cons 2681915687666 0 nil)))))))))) <|
  .cons 0 1 (cons 18250321532 0 (cons 0 0 (cons 147584237544 0 (cons 0 0 (cons 495049085988 0 (cons 0 0 (cons 0 1641450159792 (cons 0 0 (cons 1107903320195 0 nil))))))))) <|
  .cons 0 2 (cons 0 62201747969 (cons 0 0 (cons 272504446264 0 (cons 0 0 (cons 0 480154753602 (cons 0 0 (cons 516646915226 0 (cons 0 0 (cons 0 248103432919 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 22388680851 0 (cons 0 0 (cons 55241507344 0 (cons 0 0 (cons 0 171083591819 (cons 0 0 (cons 117349627225 0 (cons 0 0 (cons 0 59710697 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 6848741193 0 (cons 0 0 (cons 0 57250098877 (cons 0 0 (cons 109191767207 0 (cons 0 0 (cons 0 62915621110 (cons 0 0 (cons 1584891151 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 6516859851 0 (cons 0 0 (cons 3688720234 0 (cons 0 0 (cons 0 15659320739 (cons 0 0 (cons 12943386431 0 (cons 0 0 (cons 0 1115249824 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near5_1 : checkLine 4294967296 56689452288 0 15605956608 0 405270429696 512 18 [11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 13, 14, 15, 16, 18, 20, 22, 24, 20, 16, 18, 15, 12, 13, 10, 11, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] near5 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near5_2 : checkLine 4294967296 60500507904 0 16121856000 0 411914207232 512 18 [37, 30, 24, 20, 16, 13, 10, 8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] near5 = true := by decide +kernel

theorem near5_pos {κ : ℝ} (h₁ : (61/32 : ℝ) ≤ κ) (h₂ : κ ≤ (31/16 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 244) (H := 2) (d := 128) (L := 16) near5_1 near5_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near6 : Form :=
  .cons 0 0 (cons 0 0 (cons 186939353752 0 (cons 0 0 (cons 37892993396 0 (cons 0 0 (cons 1228250491432 0 (cons 0 0 (cons 0 3531030673587 (cons 0 0 (cons 2333136300145 0 nil)))))))))) <|
  .cons 0 1 (cons 17931738557 0 (cons 0 0 (cons 196866686728 0 (cons 0 0 (cons 256672384470 0 (cons 0 0 (cons 0 1292676230225 (cons 0 0 (cons 948887639162 0 nil))))))))) <|
  .cons 0 2 (cons 0 62614718453 (cons 0 0 (cons 272097055658 0 (cons 0 0 (cons 0 420812490065 (cons 0 0 (cons 369505622045 0 (cons 0 0 (cons 0 157823037081 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 27465938603 0 (cons 0 0 (cons 30476806846 0 (cons 0 0 (cons 0 137078400669 (cons 0 0 (cons 104305082058 0 (cons 0 0 (cons 0 1207482020 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 3443829365 0 (cons 0 0 (cons 0 39285114375 (cons 0 0 (cons 78655407391 0 (cons 0 0 (cons 0 47453205703 (cons 0 0 (cons 2431497552 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 6219376669 0 (cons 0 0 (cons 261580930 0 (cons 0 0 (cons 0 7922198942 (cons 0 0 (cons 11079019717 0 (cons 0 0 (cons 0 3361088147 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near6_1 : checkLine 4294967296 60517936080 0 16122642432 0 411914207232 256 18 [6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near6 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near6_2 : checkLine 4294967296 62494031952 0 16383737856 0 415236096000 256 18 [13, 14, 11, 9, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near6 = true := by decide +kernel

theorem near6_pos {κ : ℝ} (h₁ : (31/16 : ℝ) ≤ κ) (h₂ : κ ≤ (125/64 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 248) (H := 1) (d := 128) (L := 16) near6_1 near6_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near7 : Form :=
  .cons 0 0 (cons 0 0 (cons 186754932433 0 (cons 0 0 (cons 48606230359 0 (cons 0 0 (cons 1128752039801 0 (cons 0 0 (cons 0 3323703259782 (cons 0 0 (cons 2213905514251 0 nil)))))))))) <|
  .cons 0 1 (cons 17757910266 0 (cons 0 0 (cons 203800015219 0 (cons 0 0 (cons 208090343055 0 (cons 0 0 (cons 0 1198709634190 (cons 0 0 (cons 896452734556 0 nil))))))))) <|
  .cons 0 2 (cons 0 62920047964 (cons 0 0 (cons 272841039552 0 (cons 0 0 (cons 0 407760712574 (cons 0 0 (cons 337072351335 0 (cons 0 0 (cons 0 138573537030 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 28021660536 0 (cons 0 0 (cons 25885461932 0 (cons 0 0 (cons 0 127809283974 (cons 0 0 (cons 99135025951 0 (cons 0 0 (cons 0 1285404195 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 2977690688 0 (cons 0 0 (cons 0 35886580748 (cons 0 0 (cons 72664515203 0 (cons 0 0 (cons 0 44760759071 (cons 0 0 (cons 2863937942 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 6186168526 0 (cons 0 0 (cons 0 365149832 (cons 0 0 (cons 0 6599745611 (cons 0 0 (cons 10799469514 0 (cons 0 0 (cons 0 3752061868 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near7_1 : checkLine 4294967296 62493967952 0 16383737856 0 415236096000 256 18 [6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near7 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near7_2 : checkLine 4294967296 64518064080 0 16646930432 0 418557984768 256 18 [13, 10, 11, 9, 9, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near7 = true := by decide +kernel

theorem near7_pos {κ : ℝ} (h₁ : (125/64 : ℝ) ≤ κ) (h₂ : κ ≤ (63/32 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 250) (H := 1) (d := 128) (L := 16) near7_1 near7_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

end ShearStability.Cert.PoiData
