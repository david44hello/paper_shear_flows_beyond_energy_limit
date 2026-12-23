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

noncomputable def near0 : Form :=
  .cons 0 0 (cons 0 0 (cons 188143522176 0 (cons 0 0 (cons 0 1056098789132 (cons 0 0 (cons 8045498074735 0 (cons 0 0 (cons 0 15520496112142 (cons 0 0 (cons 8618457675217 0 nil)))))))))) <|
  .cons 0 1 (cons 21322250319 0 (cons 0 0 (cons 0 203014007841 (cons 0 0 (cons 2951515657029 0 (cons 0 0 (cons 0 6274192202066 (cons 0 0 (cons 3641233149341 0 nil))))))))) <|
  .cons 0 2 (cons 0 55406669658 (cons 0 0 (cons 397473201152 0 (cons 0 0 (cons 0 1240913378761 (cons 0 0 (cons 1653039266616 0 (cons 0 0 (cons 0 756522866459 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 0 9581129675 (cons 0 0 (cons 307831227344 0 (cons 0 0 (cons 0 687559848006 (cons 0 0 (cons 435079686909 0 (cons 0 0 (cons 0 21271457395 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 29692577150 0 (cons 0 0 (cons 0 198072876928 (cons 0 0 (cons 307791696889 0 (cons 0 0 (cons 0 101732469708 (cons 0 0 (cons 0 41130719318 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 0 1366358252 (cons 0 0 (cons 39246490637 0 (cons 0 0 (cons 0 91379061346 (cons 0 0 (cons 109003137648 0 (cons 0 0 (cons 0 49880953468 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near0_1 : checkLine 4294967296 21504000000 0 9646899200 0 318901321728 256 18 [18, 15, 16, 13, 14, 11, 12, 13, 10, 11, 12, 9, 6, 6, 6, 9, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] near0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near0_2 : checkLine 4294967296 29696000000 0 11324620800 0 345476431872 256 18 [24, 15, 16, 13, 10, 8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] near0 = true := by decide +kernel

theorem near0_pos {κ : ℝ} (h₁ : (3/2 : ℝ) ≤ κ) (h₂ : κ ≤ (13/8 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 192) (H := 8) (d := 128) (L := 16) near0_1 near0_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near1 : Form :=
  .cons 0 0 (cons 0 0 (cons 190978500908 0 (cons 0 0 (cons 0 613159428160 (cons 0 0 (cons 5513247528719 0 (cons 0 0 (cons 0 11343524599562 (cons 0 0 (cons 6525625937465 0 nil)))))))))) <|
  .cons 0 1 (cons 20609943643 0 (cons 0 0 (cons 0 16299482922 (cons 0 0 (cons 1870775250885 0 (cons 0 0 (cons 0 4447758897993 (cons 0 0 (cons 2708088211301 0 nil))))))))) <|
  .cons 0 2 (cons 0 57770724083 (cons 0 0 (cons 351750968915 0 (cons 0 0 (cons 0 951463141869 (cons 0 0 (cons 1215358201425 0 (cons 0 0 (cons 0 559686402602 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 12094793574 0 (cons 0 0 (cons 183317096831 0 (cons 0 0 (cons 0 475669664186 (cons 0 0 (cons 323745575710 0 (cons 0 0 (cons 0 18957621031 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 19598882189 0 (cons 0 0 (cons 0 133135233792 (cons 0 0 (cons 197677680452 0 (cons 0 0 (cons 0 46657702323 (cons 0 0 (cons 0 40612771204 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 715179792 0 (cons 0 0 (cons 31799039465 0 (cons 0 0 (cons 0 79635967002 (cons 0 0 (cons 90638151170 0 (cons 0 0 (cons 0 37528674460 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near1_1 : checkLine 4294967296 29668737024 0 11324620800 0 345476431872 256 18 [13, 10, 11, 12, 13, 14, 15, 12, 13, 14, 11, 9, 9, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 3, 3, 3, 3, 3, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near1_2 : checkLine 4294967296 39988297728 0 13136560128 0 372051542016 256 18 [24, 20, 12, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near1 = true := by decide +kernel

theorem near1_pos {κ : ℝ} (h₁ : (13/8 : ℝ) ≤ κ) (h₂ : κ ≤ (7/4 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 208) (H := 8) (d := 128) (L := 16) near1_1 near1_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near2 : Form :=
  .cons 0 0 (cons 0 0 (cons 189689688442 0 (cons 0 0 (cons 0 382151423613 (cons 0 0 (cons 4294541324600 0 (cons 0 0 (cons 0 9343938973507 (cons 0 0 (cons 5517317904485 0 nil)))))))))) <|
  .cons 0 1 (cons 19699118341 0 (cons 0 0 (cons 30285976745 0 (cons 0 0 (cons 1486616873315 0 (cons 0 0 (cons 0 3687340190169 (cons 0 0 (cons 2286969752373 0 nil))))))))) <|
  .cons 0 2 (cons 0 59490792864 (cons 0 0 (cons 315007249952 0 (cons 0 0 (cons 0 829177849502 (cons 0 0 (cons 1100851972638 0 (cons 0 0 (cons 0 529687077724 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 14114625772 0 (cons 0 0 (cons 145891673856 0 (cons 0 0 (cons 0 380782661123 (cons 0 0 (cons 251728930838 0 (cons 0 0 (cons 0 6219546273 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 15985456601 0 (cons 0 0 (cons 0 121010413279 (cons 0 0 (cons 204937545569 0 (cons 0 0 (cons 0 89374075774 (cons 0 0 (cons 0 13515576651 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 3953703372 0 (cons 0 0 (cons 20312880104 0 (cons 0 0 (cons 0 47381009138 (cons 0 0 (cons 39923344996 0 (cons 0 0 (cons 0 10547600046 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near2_1 : checkLine 4294967296 40203177984 0 13149143040 0 372051542016 256 18 [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 13, 10, 11, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 3, 3, 3, 3, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near2_2 : checkLine 4294967296 46271582208 0 14105444352 0 385339097088 256 18 [24, 20, 12, 9, 6, 6, 6, 6, 4, 4, 4, 4, 4, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near2 = true := by decide +kernel

theorem near2_pos {κ : ℝ} (h₁ : (7/4 : ℝ) ≤ κ) (h₂ : κ ≤ (29/16 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 224) (H := 4) (d := 128) (L := 16) near2_1 near2_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near3 : Form :=
  .cons 0 0 (cons 0 0 (cons 190321033847 0 (cons 0 0 (cons 0 320495480443 (cons 0 0 (cons 3744146417419 0 (cons 0 0 (cons 0 8201701414111 (cons 0 0 (cons 4856793499726 0 nil)))))))))) <|
  .cons 0 1 (cons 19151188456 0 (cons 0 0 (cons 33563405935 0 (cons 0 0 (cons 1331859136545 0 (cons 0 0 (cons 0 3266076034604 (cons 0 0 (cons 2014008577923 0 nil))))))))) <|
  .cons 0 2 (cons 0 60755883004 (cons 0 0 (cons 305972627453 0 (cons 0 0 (cons 0 769316280139 (cons 0 0 (cons 1029909628429 0 (cons 0 0 (cons 0 509176802770 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 13402637225 0 (cons 0 0 (cons 132642058577 0 (cons 0 0 (cons 0 333471566488 (cons 0 0 (cons 214024968241 0 (cons 0 0 (cons 0 2311916929 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 15881934966 0 (cons 0 0 (cons 0 114525325523 (cons 0 0 (cons 200325240462 0 (cons 0 0 (cons 0 98214502152 (cons 0 0 (cons 0 6594937135 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 5001296819 0 (cons 0 0 (cons 17461944338 0 (cons 0 0 (cons 0 40997657645 (cons 0 0 (cons 29299808916 0 (cons 0 0 (cons 0 4414524269 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near3_1 : checkLine 4294967296 46267781120 0 14105444352 0 385339097088 512 18 [11, 12, 9, 9, 9, 9, 9, 13, 14, 15, 16, 18, 20, 22, 24, 20, 22, 24, 20, 16, 13, 14, 11, 12, 13, 10, 11, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near3_2 : checkLine 4294967296 52997640192 0 15095300096 0 398626652160 512 18 [50, 31, 25, 20, 16, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 13, 10, 8, 9, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] near3 = true := by decide +kernel

theorem near3_pos {κ : ℝ} (h₁ : (29/16 : ℝ) ≤ κ) (h₂ : κ ≤ (15/8 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 232) (H := 4) (d := 128) (L := 16) near3_1 near3_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

end ShearStability.Cert.PoiData
