-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for `a = 0` at `r = 50791 / 1024`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def near9_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2905546810865 0 (cons 0 0 (cons 0 8182120091351 (cons 0 0 (cons 20376453788418 0 (cons 0 0 (cons 0 8313919505069 (cons 0 0 (cons 0 3752374493625 nil)))))))))) <|
  .cons 0 1 (cons 250829548605 0 (cons 0 0 (cons 0 1267109840 (cons 0 0 (cons 4587303654976 0 (cons 0 0 (cons 0 816855954524 (cons 0 0 (cons 0 2569029451222 nil))))))))) <|
  .cons 0 2 (cons 0 1057616429464 (cons 0 0 (cons 6304777141049 0 (cons 0 0 (cons 0 7924823933611 (cons 0 0 (cons 2724479914408 0 (cons 0 0 (cons 0 179903266628 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 288497979034 0 (cons 0 0 (cons 329394890644 0 (cons 0 0 (cons 0 32697874749 (cons 0 0 (cons 0 252257249847 (cons 0 0 (cons 0 26354062362 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 429729391270 0 (cons 0 0 (cons 0 592407904499 (cons 0 0 (cons 110498431398 0 (cons 0 0 (cons 7368837350 0 (cons 0 0 (cons 0 4405604962 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 31544578553 0 (cons 0 0 (cons 118129835351 0 (cons 0 0 (cons 0 35444352275 (cons 0 0 (cons 10448553350 0 (cons 0 0 (cons 0 3400785494 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near9_1 : checkLine 68719476736 1393688576000 0 310042951680 0 7243118411776 256 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near9_a = true := by decide +kernel

noncomputable def near9_b : Form :=
  .cons 0 0 (cons 0 0 (cons 2802424861562 0 (cons 0 0 (cons 0 7939376791518 (cons 0 0 (cons 19686961701026 0 (cons 0 0 (cons 0 7272274149533 (cons 0 0 (cons 0 4330334312317 nil)))))))))) <|
  .cons 0 1 (cons 220432088347 0 (cons 0 0 (cons 481501324 0 (cons 0 0 (cons 4531082257510 0 (cons 0 0 (cons 0 561810130718 (cons 0 0 (cons 0 2776543796074 nil))))))))) <|
  .cons 0 2 (cons 0 1093992922763 (cons 0 0 (cons 6517484219611 0 (cons 0 0 (cons 0 8263942955519 (cons 0 0 (cons 2985279274606 0 (cons 0 0 (cons 0 271151213645 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 274961105131 0 (cons 0 0 (cons 344448601220 0 (cons 0 0 (cons 0 23530230141 (cons 0 0 (cons 0 268404279751 (cons 0 0 (cons 0 26919079731 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 436765815958 0 (cons 0 0 (cons 0 615183172097 (cons 0 0 (cons 139620934085 0 (cons 0 0 (cons 0 6176942485 (cons 0 0 (cons 0 6217477650 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 24163210233 0 (cons 0 0 (cons 127447023204 0 (cons 0 0 (cons 0 44932618086 (cons 0 0 (cons 15141081076 0 (cons 0 0 (cons 0 5285590143 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near9_2 : checkLine 68719476736 1753350144000 0 347623915520 0 7669184200704 128 18 [6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1] near9_b = true := by decide +kernel

theorem near9_pos {κ : ℝ} (h₁ : (17/8 : ℝ) ≤ κ) (h₂ : κ ≤ (9/4 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (50791 / 1024) κ v e y :=
  line_near (A := 34) (H := 1) (d := 16) (L := 1048576) (rn := 50791) (rd := 1024) near9_1 near9_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near10_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2802742664208 0 (cons 0 0 (cons 0 7939366517967 (cons 0 0 (cons 19684686857519 0 (cons 0 0 (cons 0 7270114387104 (cons 0 0 (cons 0 4329852065285 nil)))))))))) <|
  .cons 0 1 (cons 220482411863 0 (cons 0 0 (cons 388469722 0 (cons 0 0 (cons 4530710253081 0 (cons 0 0 (cons 0 561577401843 (cons 0 0 (cons 0 2776068320795 nil))))))))) <|
  .cons 0 2 (cons 0 1093970307824 (cons 0 0 (cons 6517391611770 0 (cons 0 0 (cons 0 8263570996628 (cons 0 0 (cons 2985125971951 0 (cons 0 0 (cons 0 271376380835 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 274966084164 0 (cons 0 0 (cons 344411485443 0 (cons 0 0 (cons 0 23515685666 (cons 0 0 (cons 0 268354399996 (cons 0 0 (cons 0 26913272180 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 436776522698 0 (cons 0 0 (cons 0 615141789583 (cons 0 0 (cons 139582520794 0 (cons 0 0 (cons 0 6207222705 (cons 0 0 (cons 0 6224435941 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 24174820517 0 (cons 0 0 (cons 127441551355 0 (cons 0 0 (cons 0 44934543979 (cons 0 0 (cons 15136369409 0 (cons 0 0 (cons 0 5282064699 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near10_1 : checkLine 68719476736 1752746164224 0 347623915520 0 7669184200704 128 18 [6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 3, 3, 2, 2, 2, 1, 1] near10_a = true := by decide +kernel

noncomputable def near10_b : Form :=
  .cons 0 0 (cons 0 0 (cons 2652865081333 0 (cons 0 0 (cons 0 7167505584758 (cons 0 0 (cons 17876055638476 0 (cons 0 0 (cons 0 5545973777021 (cons 0 0 (cons 0 4974564596554 nil)))))))))) <|
  .cons 0 1 (cons 185787569994 0 (cons 0 0 (cons 149469290520 0 (cons 0 0 (cons 4052099768562 0 (cons 0 0 (cons 3754338157 0 (cons 0 0 (cons 0 3019930222124 nil))))))))) <|
  .cons 0 2 (cons 0 1128404083678 (cons 0 0 (cons 6654942571577 0 (cons 0 0 (cons 0 8483665549806 (cons 0 0 (cons 3102632586123 0 (cons 0 0 (cons 0 258665798186 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 266856636555 0 (cons 0 0 (cons 327871539256 0 (cons 0 0 (cons 12737941579 0 (cons 0 0 (cons 0 285207841112 (cons 0 0 (cons 0 28198042006 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 428839553620 0 (cons 0 0 (cons 0 616395500644 (cons 0 0 (cons 148929808311 0 (cons 0 0 (cons 0 5317383628 (cons 0 0 (cons 0 5492758356 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 18265382001 0 (cons 0 0 (cons 131290836608 0 (cons 0 0 (cons 0 47037121348 (cons 0 0 (cons 17204255824 0 (cons 0 0 (cons 0 6656384706 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near10_2 : checkLine 68719476736 2177654325248 0 387352363008 0 8095249989632 64 18 [4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] near10_b = true := by decide +kernel

theorem near10_pos {κ : ℝ} (h₁ : (9/4 : ℝ) ≤ κ) (h₂ : κ ≤ (19/8 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (50791 / 1024) κ v e y :=
  line_near (A := 36) (H := 1) (d := 16) (L := 1048576) (rn := 50791) (rd := 1024) near10_1 near10_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near11_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2653190280788 0 (cons 0 0 (cons 0 7167881793281 (cons 0 0 (cons 17874562728210 0 (cons 0 0 (cons 0 5544166749277 (cons 0 0 (cons 0 4974284758615 nil)))))))))) <|
  .cons 0 1 (cons 185838290743 0 (cons 0 0 (cons 149256725404 0 (cons 0 0 (cons 4052063646411 0 (cons 0 0 (cons 3794278552 0 (cons 0 0 (cons 0 3019532240184 nil))))))))) <|
  .cons 0 2 (cons 0 1128381703122 (cons 0 0 (cons 6654915999070 0 (cons 0 0 (cons 0 8483400656856 (cons 0 0 (cons 3102628008346 0 (cons 0 0 (cons 0 258954001637 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 266855096028 0 (cons 0 0 (cons 327861573420 0 (cons 0 0 (cons 12738931708 0 (cons 0 0 (cons 0 285171007072 (cons 0 0 (cons 0 28191313899 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 428861102376 0 (cons 0 0 (cons 0 616372644894 (cons 0 0 (cons 148908544379 0 (cons 0 0 (cons 0 5345542797 (cons 0 0 (cons 0 5504451218 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 18273517773 0 (cons 0 0 (cons 131289811333 0 (cons 0 0 (cons 0 47046968806 (cons 0 0 (cons 17199058528 0 (cons 0 0 (cons 0 6649785543 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near11_1 : checkLine 68719476736 2177016791040 0 387352363008 0 8095249989632 64 18 [4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] near11_a = true := by decide +kernel

noncomputable def near11_b : Form :=
  .cons 0 0 (cons 0 0 (cons 2452221191150 0 (cons 0 0 (cons 0 5753126815879 (cons 0 0 (cons 14817289234417 0 (cons 0 0 (cons 0 3170492653329 (cons 0 0 (cons 0 5573484791558 nil)))))))))) <|
  .cons 0 1 (cons 147008968124 0 (cons 0 0 (cons 458876122425 0 (cons 0 0 (cons 3141478449882 0 (cons 0 0 (cons 844113723122 0 (cons 0 0 (cons 0 3249751995194 nil))))))))) <|
  .cons 0 2 (cons 0 1160661732592 (cons 0 0 (cons 6694714960831 0 (cons 0 0 (cons 0 8570448615382 (cons 0 0 (cons 3075294714474 0 (cons 0 0 (cons 0 155007122374 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 264437485258 0 (cons 0 0 (cons 280624262693 0 (cons 0 0 (cons 70954801690 0 (cons 0 0 (cons 0 297155455491 (cons 0 0 (cons 0 30228079065 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 405103141180 0 (cons 0 0 (cons 0 595795609848 (cons 0 0 (cons 140465285206 0 (cons 0 0 (cons 4597462061 0 (cons 0 0 (cons 0 1431056096 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 15381408114 0 (cons 0 0 (cons 130153076970 0 (cons 0 0 (cons 0 41156056917 (cons 0 0 (cons 17554704989 0 (cons 0 0 (cons 0 8493285186 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near11_2 : checkLine 68719476736 2674620628992 0 429228294144 0 8521315778560 64 18 [6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1] near11_b = true := by decide +kernel

theorem near11_pos {κ : ℝ} (h₁ : (19/8 : ℝ) ≤ κ) (h₂ : κ ≤ (5/2 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (50791 / 1024) κ v e y :=
  line_near (A := 38) (H := 1) (d := 16) (L := 1048576) (rn := 50791) (rd := 1024) near11_1 near11_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

end ShearStability.Cert.PoiData
