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

noncomputable def near8 : Form :=
  .cons 0 0 (cons 0 0 (cons 186495452151 0 (cons 0 0 (cons 60967207683 0 (cons 0 0 (cons 908436927772 0 (cons 0 0 (cons 0 2803402369671 (cons 0 0 (cons 1898529357381 0 nil)))))))))) <|
  .cons 0 1 (cons 17577575139 0 (cons 0 0 (cons 212926895742 0 (cons 0 0 (cons 106259423946 0 (cons 0 0 (cons 0 970569795656 (cons 0 0 (cons 759870911837 0 nil))))))))) <|
  .cons 0 2 (cons 0 63220417508 (cons 0 0 (cons 274029895051 0 (cons 0 0 (cons 0 378090997038 (cons 0 0 (cons 263009914817 0 (cons 0 0 (cons 0 94442120345 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 28808894573 0 (cons 0 0 (cons 16093601864 0 (cons 0 0 (cons 0 105048034270 (cons 0 0 (cons 85394351300 0 (cons 0 0 (cons 0 1420882230 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 2375705838 0 (cons 0 0 (cons 0 28599234011 (cons 0 0 (cons 58101795980 0 (cons 0 0 (cons 0 37557032100 (cons 0 0 (cons 3696477115 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 6093865884 0 (cons 0 0 (cons 0 1614412014 (cons 0 0 (cons 0 3588300224 (cons 0 0 (cons 9419756809 0 (cons 0 0 (cons 0 4041501927 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near8_1 : checkLine 4294967296 64517999568 0 16646930432 0 418557984768 256 18 [6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near8 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near8_2 : checkLine 4294967296 66590867024 0 16912220160 0 421879873536 256 18 [13, 10, 11, 9, 9, 6, 6, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near8 = true := by decide +kernel

theorem near8_pos {κ : ℝ} (h₁ : (63/32 : ℝ) ≤ κ) (h₂ : κ ≤ (127/64 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 252) (H := 1) (d := 128) (L := 16) near8_1 near8_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near9 : Form :=
  .cons 0 0 (cons 0 0 (cons 186131381824 0 (cons 0 0 (cons 63026512502 0 (cons 0 0 (cons 508058806188 0 (cons 0 0 (cons 0 1740908076792 (cons 0 0 (cons 1225987708615 0 nil)))))))))) <|
  .cons 0 1 (cons 17388797869 0 (cons 0 0 (cons 223460613548 0 (cons 0 0 (cons 0 85994932632 (cons 0 0 (cons 0 499523223154 (cons 0 0 (cons 467033839962 0 nil))))))))) <|
  .cons 0 2 (cons 0 63513230768 (cons 0 0 (cons 278892468718 0 (cons 0 0 (cons 0 324322756328 (cons 0 0 (cons 112118245155 0 (cons 0 0 (cons 0 596962110 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 29841846786 0 (cons 0 0 (cons 0 2862148129 (cons 0 0 (cons 0 57613738516 (cons 0 0 (cons 55848690966 0 (cons 0 0 (cons 0 1753919482 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 1780640630 0 (cons 0 0 (cons 0 14792291777 (cons 0 0 (cons 27555169885 0 (cons 0 0 (cons 0 21595315640 (cons 0 0 (cons 5416900632 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 5737113444 0 (cons 0 0 (cons 0 3816578526 (cons 0 0 (cons 2718059934 0 (cons 0 0 (cons 5983372474 0 (cons 0 0 (cons 0 4334229586 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near9_1 : checkLine 4294967296 66590802000 0 16912220160 0 421879873536 256 18 [4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 6, 6, 6, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near9 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near9_2 : checkLine 4294967296 68713218000 0 17179607040 0 425201762304 256 18 [13, 10, 11, 9, 9, 6, 6, 6, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 6, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near9 = true := by decide +kernel

theorem near9_pos {κ : ℝ} (h₁ : (127/64 : ℝ) ≤ κ) (h₂ : κ ≤ (2 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 254) (H := 1) (d := 128) (L := 16) near9_1 near9_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near10 : Form :=
  .cons 0 0 (cons 0 0 (cons 185702996720 0 (cons 0 0 (cons 40061976821 0 (cons 0 0 (cons 87850792723 0 (cons 0 0 (cons 0 470591870759 (cons 0 0 (cons 385743644746 0 nil)))))))))) <|
  .cons 0 1 (cons 17193953875 0 (cons 0 0 (cons 230347220392 0 (cons 0 0 (cons 0 308194523433 (cons 0 0 (cons 80761411889 0 (cons 0 0 (cons 96344177521 0 nil))))))))) <|
  .cons 0 2 (cons 0 63802358154 (cons 0 0 (cons 289663465365 0 (cons 0 0 (cons 0 269017119065 (cons 0 0 (cons 0 75589378102 (cons 0 0 (cons 122987689264 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 30694727193 0 (cons 0 0 (cons 0 25496349252 (cons 0 0 (cons 1468829692 0 (cons 0 0 (cons 18461619465 0 (cons 0 0 (cons 0 2286373747 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 1607539513 0 (cons 0 0 (cons 1014853533 0 (cons 0 0 (cons 0 10974243167 (cons 0 0 (cons 0 599752180 (cons 0 0 (cons 7770627558 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 5036344226 0 (cons 0 0 (cons 0 6180434290 (cons 0 0 (cons 10870076228 0 (cons 0 0 (cons 1383919470 0 (cons 0 0 (cons 0 4791263980 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near10_1 : checkLine 4294967296 68713152464 0 17179607040 0 425201762304 256 18 [4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 4, 4, 4, 6, 6, 6, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near10 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near10_2 : checkLine 4294967296 70885900368 0 17449091072 0 428523651072 256 18 [13, 10, 11, 9, 9, 6, 6, 6, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near10 = true := by decide +kernel

theorem near10_pos {κ : ℝ} (h₁ : (2 : ℝ) ≤ κ) (h₂ : κ ≤ (129/64 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 256) (H := 1) (d := 128) (L := 16) near10_1 near10_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near11 : Form :=
  .cons 0 0 (cons 0 0 (cons 185244390239 0 (cons 0 0 (cons 10863405355 0 (cons 0 0 (cons 0 289524913988 (cons 0 0 (cons 740877206986 0 (cons 0 0 (cons 0 434372569518 nil)))))))))) <|
  .cons 0 1 (cons 16995481079 0 (cons 0 0 (cons 235011811129 0 (cons 0 0 (cons 0 515479625592 (cons 0 0 (cons 639910681774 0 (cons 0 0 (cons 0 267028133910 nil))))))))) <|
  .cons 0 2 (cons 0 64091135888 (cons 0 0 (cons 301361513302 0 (cons 0 0 (cons 0 219813431162 (cons 0 0 (cons 0 257804033686 (cons 0 0 (cons 246155684906 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 31360912035 0 (cons 0 0 (cons 0 47081354198 (cons 0 0 (cons 59049962659 0 (cons 0 0 (cons 0 18470838331 (cons 0 0 (cons 0 2781767000 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 1625502179 0 (cons 0 0 (cons 15558283561 0 (cons 0 0 (cons 0 48648092394 (cons 0 0 (cons 20699462721 0 (cons 0 0 (cons 10022440197 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 4308145857 0 (cons 0 0 (cons 0 8355281952 (cons 0 0 (cons 18835711740 0 (cons 0 0 (cons 0 3330990435 (cons 0 0 (cons 0 5096950240 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near11_1 : checkLine 4294967296 70885834320 0 17449091072 0 428523651072 128 18 [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near11 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near11_2 : checkLine 4294967296 73109703632 0 17720672256 0 431845539840 128 18 [6, 6, 4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near11 = true := by decide +kernel

theorem near11_pos {κ : ℝ} (h₁ : (129/64 : ℝ) ≤ κ) (h₂ : κ ≤ (65/32 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 258) (H := 1) (d := 128) (L := 16) near11_1 near11_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

end ShearStability.Cert.PoiData
