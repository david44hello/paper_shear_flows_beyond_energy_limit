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

noncomputable def near6_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2949915389932 0 (cons 0 0 (cons 0 8032448790897 (cons 0 0 (cons 20143224684032 0 (cons 0 0 (cons 0 8608143700282 (cons 0 0 (cons 0 3399072998658 nil)))))))))) <|
  .cons 0 1 (cons 269973927523 0 (cons 0 0 (cons 116609223113 0 (cons 0 0 (cons 4279225351031 0 (cons 0 0 (cons 0 739054874010 (cons 0 0 (cons 0 2462588821092 nil))))))))) <|
  .cons 0 2 (cons 0 1029272635973 (cons 0 0 (cons 6105287170740 0 (cons 0 0 (cons 0 7584797891044 (cons 0 0 (cons 2395588044032 0 (cons 0 0 (cons 0 13016380056 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 305616443608 0 (cons 0 0 (cons 285175219070 0 (cons 0 0 (cons 0 11130300102 (cons 0 0 (cons 0 243661641468 (cons 0 0 (cons 0 26550517854 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 413027879175 0 (cons 0 0 (cons 0 554958711947 (cons 0 0 (cons 62999714477 0 (cons 0 0 (cons 36231923699 0 (cons 0 0 (cons 0 1706560958 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 36891812472 0 (cons 0 0 (cons 106352575320 0 (cons 0 0 (cons 0 20940917754 (cons 0 0 (cons 2181745033 0 (cons 0 0 (cons 0 28246728 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near6_1 : checkLine 68719476736 1169438953472 0 283518173184 0 6923569070080 512 18 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near6_a = true := by decide +kernel

noncomputable def near6_b : Form :=
  .cons 0 0 (cons 0 0 (cons 2936126322185 0 (cons 0 0 (cons 0 8115049236451 (cons 0 0 (cons 20312615832297 0 (cons 0 0 (cons 0 8575724013751 (cons 0 0 (cons 0 3512119616714 nil)))))))))) <|
  .cons 0 1 (cons 263607838044 0 (cons 0 0 (cons 64293698286 0 (cons 0 0 (cons 4425193279266 0 (cons 0 0 (cons 0 798566565498 (cons 0 0 (cons 0 2495597285459 nil))))))))) <|
  .cons 0 2 (cons 0 1038856504228 (cons 0 0 (cons 6175780154586 0 (cons 0 0 (cons 0 7709833121538 (cons 0 0 (cons 2523013821618 0 (cons 0 0 (cons 0 79246456671 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 298874583943 0 (cons 0 0 (cons 304467407866 0 (cons 0 0 (cons 0 22122175675 (cons 0 0 (cons 0 246405867070 (cons 0 0 (cons 0 26451557613 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 419730746106 0 (cons 0 0 (cons 0 570170953899 (cons 0 0 (cons 82674583332 0 (cons 0 0 (cons 24308818784 0 (cons 0 0 (cons 0 2686871672 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 35058369676 0 (cons 0 0 (cons 110868358113 0 (cons 0 0 (cons 0 26683421348 (cons 0 0 (cons 5655584000 0 (cons 0 0 (cons 0 1465615263 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near6_2 : checkLine 68719476736 1243104399360 0 292309434368 0 7030085517312 512 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near6_b = true := by decide +kernel

theorem near6_pos {κ : ℝ} (h₁ : (65/32 : ℝ) ≤ κ) (h₂ : κ ≤ (33/16 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (50791 / 1024) κ v e y :=
  line_near (A := 130) (H := 1) (d := 64) (L := 4096) (rn := 50791) (rd := 1024) near6_1 near6_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near7_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2936131073911 0 (cons 0 0 (cons 0 8115105064523 (cons 0 0 (cons 20312641650988 0 (cons 0 0 (cons 0 8575722521425 (cons 0 0 (cons 0 3512131947787 nil)))))))))) <|
  .cons 0 1 (cons 263608607280 0 (cons 0 0 (cons 64250939390 0 (cons 0 0 (cons 4425248500127 0 (cons 0 0 (cons 0 798598318221 (cons 0 0 (cons 0 2495594799209 nil))))))))) <|
  .cons 0 2 (cons 0 1038856147537 (cons 0 0 (cons 6175783107319 0 (cons 0 0 (cons 0 7709850846997 (cons 0 0 (cons 2523048610951 0 (cons 0 0 (cons 0 79262217901 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 298869227246 0 (cons 0 0 (cons 304475365994 0 (cons 0 0 (cons 0 22126545131 (cons 0 0 (cons 0 246405921603 (cons 0 0 (cons 0 26451347023 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 419733619711 0 (cons 0 0 (cons 0 570177670399 (cons 0 0 (cons 82682970381 0 (cons 0 0 (cons 24305672759 0 (cons 0 0 (cons 0 2687131879 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 35058611976 0 (cons 0 0 (cons 110869930971 0 (cons 0 0 (cons 0 26686103836 (cons 0 0 (cons 5657094872 0 (cons 0 0 (cons 0 1466154040 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near7_1 : checkLine 68719476736 1243095748608 0 292309434368 0 7030085517312 512 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near7_a = true := by decide +kernel

noncomputable def near7_b : Form :=
  .cons 0 0 (cons 0 0 (cons 2919782224038 0 (cons 0 0 (cons 0 8165303337395 (cons 0 0 (cons 20400527562679 0 (cons 0 0 (cons 0 8486957237986 (cons 0 0 (cons 0 3633141599484 nil)))))))))) <|
  .cons 0 1 (cons 256968380368 0 (cons 0 0 (cons 25229049941 0 (cons 0 0 (cons 4529738786155 0 (cons 0 0 (cons 0 825517407950 (cons 0 0 (cons 0 2533675132471 nil))))))))) <|
  .cons 0 2 (cons 0 1048335017821 (cons 0 0 (cons 6242737316964 0 (cons 0 0 (cons 0 7825215454964 (cons 0 0 (cons 2633695843373 0 (cons 0 0 (cons 0 133793590197 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 293104572071 0 (cons 0 0 (cons 319385903533 0 (cons 0 0 (cons 0 29350512550 (cons 0 0 (cons 0 249555161610 (cons 0 0 (cons 0 26411621438 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 425246735406 0 (cons 0 0 (cons 0 582880401744 (cons 0 0 (cons 98691002245 0 (cons 0 0 (cons 14882272061 0 (cons 0 0 (cons 0 3561609785 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 33178248416 0 (cons 0 0 (cons 114845081225 0 (cons 0 0 (cons 0 31523787642 (cons 0 0 (cons 8419125546 0 (cons 0 0 (cons 0 2596786598 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near7_2 : checkLine 68719476736 1320186957824 0 301234913280 0 7136601964544 256 18 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] near7_b = true := by decide +kernel

theorem near7_pos {κ : ℝ} (h₁ : (33/16 : ℝ) ≤ κ) (h₂ : κ ≤ (67/32 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (50791 / 1024) κ v e y :=
  line_near (A := 132) (H := 1) (d := 64) (L := 4096) (rn := 50791) (rd := 1024) near7_1 near7_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near8_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2919786992420 0 (cons 0 0 (cons 0 8165096689407 (cons 0 0 (cons 20399957652149 0 (cons 0 0 (cons 0 8486600882712 (cons 0 0 (cons 0 3633126408672 nil)))))))))) <|
  .cons 0 1 (cons 256969150076 0 (cons 0 0 (cons 25287061436 0 (cons 0 0 (cons 4529549488773 0 (cons 0 0 (cons 0 825399996463 (cons 0 0 (cons 0 2533654226045 nil))))))))) <|
  .cons 0 2 (cons 0 1048334659421 (cons 0 0 (cons 6242696590419 0 (cons 0 0 (cons 0 7825134162912 (cons 0 0 (cons 2633632024834 0 (cons 0 0 (cons 0 133767581529 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 293107957946 0 (cons 0 0 (cons 319370920283 0 (cons 0 0 (cons 0 29340868934 (cons 0 0 (cons 0 249551843025 (cons 0 0 (cons 0 26411474714 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 425240762107 0 (cons 0 0 (cons 0 582867818947 (cons 0 0 (cons 98682162651 0 (cons 0 0 (cons 14885635786 0 (cons 0 0 (cons 0 3561027377 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 33180248674 0 (cons 0 0 (cons 114842159701 0 (cons 0 0 (cons 0 31521048817 (cons 0 0 (cons 8417998319 0 (cons 0 0 (cons 0 2596410392 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near8_1 : checkLine 68719476736 1320178176000 0 301234913280 0 7136601964544 256 18 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] near8_a = true := by decide +kernel

noncomputable def near8_b : Form :=
  .cons 0 0 (cons 0 0 (cons 2900820933505 0 (cons 0 0 (cons 0 8183059780197 (cons 0 0 (cons 20408178894319 0 (cons 0 0 (cons 0 8343632842047 (cons 0 0 (cons 0 3761403688423 nil)))))))))) <|
  .cons 0 1 (cons 250054885216 0 (cons 0 0 (cons 0 1201396220 (cons 0 0 (cons 4595144853631 0 (cons 0 0 (cons 0 822019889239 (cons 0 0 (cons 0 2576278768282 nil))))))))) <|
  .cons 0 2 (cons 0 1057706084181 (cons 0 0 (cons 6305915103554 0 (cons 0 0 (cons 0 7930971844709 (cons 0 0 (cons 2728746698096 0 (cons 0 0 (cons 0 177559973560 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 288192636051 0 (cons 0 0 (cons 330357393721 0 (cons 0 0 (cons 0 33192887147 (cons 0 0 (cons 0 253031459026 (cons 0 0 (cons 0 26428815356 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 429597381733 0 (cons 0 0 (cons 0 593227013291 (cons 0 0 (cons 111468352517 0 (cons 0 0 (cons 7656821340 0 (cons 0 0 (cons 0 4322111418 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 31277805696 0 (cons 0 0 (cons 118288259244 0 (cons 0 0 (cons 0 35519956339 (cons 0 0 (cons 10571143451 0 (cons 0 0 (cons 0 3465104255 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near8_2 : checkLine 68719476736 1400799744000 0 310294609920 0 7243118411776 128 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near8_b = true := by decide +kernel

theorem near8_pos {κ : ℝ} (h₁ : (67/32 : ℝ) ≤ κ) (h₂ : κ ≤ (17/8 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (50791 / 1024) κ v e y :=
  line_near (A := 134) (H := 1) (d := 64) (L := 4096) (rn := 50791) (rd := 1024) near8_1 near8_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

end ShearStability.Cert.PoiData
