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

noncomputable def near12_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2452552405661 0 (cons 0 0 (cons 0 5753769270775 (cons 0 0 (cons 14816584522983 0 (cons 0 0 (cons 0 3169002937433 (cons 0 0 (cons 0 5573695168556 nil)))))))))) <|
  .cons 0 1 (cons 147059754551 0 (cons 0 0 (cons 458571194494 0 (cons 0 0 (cons 3141932351818 0 (cons 0 0 (cons 843816133358 0 (cons 0 0 (cons 0 3249514974010 nil))))))))) <|
  .cons 0 2 (cons 0 1160639626485 (cons 0 0 (cons 6694731230428 0 (cons 0 0 (cons 0 8570304752975 (cons 0 0 (cons 3075585171857 0 (cons 0 0 (cons 0 155433301522 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 264432972730 0 (cons 0 0 (cons 280666993693 0 (cons 0 0 (cons 70915514509 0 (cons 0 0 (cons 0 297139442651 (cons 0 0 (cons 0 30219745763 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 405132798219 0 (cons 0 0 (cons 0 595800179584 (cons 0 0 (cons 140497516901 0 (cons 0 0 (cons 4552458559 0 (cons 0 0 (cons 0 1447818699 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 15387032789 0 (cons 0 0 (cons 130157865281 0 (cons 0 0 (cons 0 41182525598 (cons 0 0 (cons 17556245221 0 (cons 0 0 (cons 0 8487641950 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near12_1 : checkLine 68719476736 2673949540352 0 429228294144 0 8521315778560 64 18 [6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1] near12_a = true := by decide +kernel

noncomputable def near12_b : Form :=
  .cons 0 0 (cons 0 0 (cons 2195555280152 0 (cons 0 0 (cons 0 4050236255716 (cons 0 0 (cons 11291367614091 0 (cons 0 0 (cons 0 520947736345 (cons 0 0 (cons 0 6142873030343 nil)))))))))) <|
  .cons 0 1 (cons 104349987391 0 (cons 0 0 (cons 849240508656 0 (cons 0 0 (cons 1976890689391 0 (cons 0 0 (cons 1915441531099 0 (cons 0 0 (cons 0 3507631751379 nil))))))))) <|
  .cons 0 2 (cons 0 1190527822393 (cons 0 0 (cons 6711317925358 0 (cons 0 0 (cons 0 8613111003762 (cons 0 0 (cons 2904335290731 0 (cons 0 0 (cons 47085787703 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 264506533878 0 (cons 0 0 (cons 211234942879 0 (cons 0 0 (cons 152566328290 0 (cons 0 0 (cons 0 309217885390 (cons 0 0 (cons 0 33713771195 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 374384371552 0 (cons 0 0 (cons 0 561457211801 (cons 0 0 (cons 106770997986 0 (cons 0 0 (cons 28037087818 0 (cons 0 0 (cons 5672750670 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 12026622744 0 (cons 0 0 (cons 125590205711 0 (cons 0 0 (cons 0 25604440987 (cons 0 0 (cons 13985989972 0 (cons 0 0 (cons 0 9383917526 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near12_2 : checkLine 68719476736 3252100792320 0 473251708928 0 8947381567488 32 18 [3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] near12_b = true := by decide +kernel

theorem near12_pos {κ : ℝ} (h₁ : (5/2 : ℝ) ≤ κ) (h₂ : κ ≤ (21/8 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (50791 / 1024) κ v e y :=
  line_near (A := 40) (H := 1) (d := 16) (L := 1048576) (rn := 50791) (rd := 1024) near12_1 near12_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near13_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2195891450113 0 (cons 0 0 (cons 0 4049926680285 (cons 0 0 (cons 11288757393501 0 (cons 0 0 (cons 0 518841312375 (cons 0 0 (cons 0 6142882905320 nil)))))))))) <|
  .cons 0 1 (cons 104400511955 0 (cons 0 0 (cons 849103341803 0 (cons 0 0 (cons 1976992239512 0 (cons 0 0 (cons 1915089391792 0 (cons 0 0 (cons 0 3507223910829 nil))))))))) <|
  .cons 0 2 (cons 0 1190506025380 (cons 0 0 (cons 6711134016579 0 (cons 0 0 (cons 0 8612791673648 (cons 0 0 (cons 2904700790056 0 (cons 0 0 (cons 46604593008 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 264502220674 0 (cons 0 0 (cons 211268638803 0 (cons 0 0 (cons 152509202273 0 (cons 0 0 (cons 0 309185945047 (cons 0 0 (cons 0 33703022766 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 374393613952 0 (cons 0 0 (cons 0 561458368702 (cons 0 0 (cons 106839910383 0 (cons 0 0 (cons 27975482415 0 (cons 0 0 (cons 5655396775 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 12041622047 0 (cons 0 0 (cons 125594680213 0 (cons 0 0 (cons 0 25641073119 (cons 0 0 (cons 13996408120 0 (cons 0 0 (cons 0 9382337803 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near13_1 : checkLine 68719476736 3251396149248 0 473251708928 0 8947381567488 32 18 [3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] near13_a = true := by decide +kernel

noncomputable def near13_b : Form :=
  .cons 0 0 (cons 0 0 (cons 1877146301969 0 (cons 0 0 (cons 0 2671423536982 (cons 0 0 (cons 8463798652510 0 (cons 0 0 (cons 2320978273612 0 (cons 0 0 (cons 0 7093154239461 nil)))))))))) <|
  .cons 0 1 (cons 58157151480 0 (cons 0 0 (cons 1150479741066 0 (cons 0 0 (cons 1036645519017 0 (cons 0 0 (cons 3123869584778 0 (cons 0 0 (cons 0 3955087027429 nil))))))))) <|
  .cons 0 2 (cons 0 1217750894566 (cons 0 0 (cons 6827968410508 0 (cons 0 0 (cons 0 8769026203685 (cons 0 0 (cons 2763068571537 0 (cons 0 0 (cons 255828364918 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 262843078655 0 (cons 0 0 (cons 161367584749 0 (cons 0 0 (cons 245287822680 0 (cons 0 0 (cons 0 338000696055 (cons 0 0 (cons 0 38728553330 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 354320427644 0 (cons 0 0 (cons 0 532103611573 (cons 0 0 (cons 67890405638 0 (cons 0 0 (cons 54438658182 0 (cons 0 0 (cons 13366035121 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 2445384347 0 (cons 0 0 (cons 122692166220 0 (cons 0 0 (cons 0 7027334553 (cons 0 0 (cons 7880447879 0 (cons 0 0 (cons 0 9472227731 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near13_2 : checkLine 68719476736 3918349205504 0 519422607360 0 9373447356416 32 18 [4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] near13_b = true := by decide +kernel

theorem near13_pos {κ : ℝ} (h₁ : (21/8 : ℝ) ≤ κ) (h₂ : κ ≤ (11/4 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (50791 / 1024) κ v e y :=
  line_near (A := 42) (H := 1) (d := 16) (L := 1048576) (rn := 50791) (rd := 1024) near13_1 near13_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

end ShearStability.Cert.PoiData
