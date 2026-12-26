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

noncomputable def near3_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2983173951477 0 (cons 0 0 (cons 0 7194971820159 (cons 0 0 (cons 18163180339951 0 (cons 0 0 (cons 0 7940644838652 (cons 0 0 (cons 0 2959588343903 nil)))))))))) <|
  .cons 0 1 (cons 297843305643 0 (cons 0 0 (cons 553985543275 0 (cons 0 0 (cons 2965349778151 0 (cons 0 0 (cons 35891945391 0 (cons 0 0 (cons 0 2372678492599 nil))))))))) <|
  .cons 0 2 (cons 0 979843308207 (cons 0 0 (cons 5711362559999 0 (cons 0 0 (cons 0 6844523703945 (cons 0 0 (cons 1535083527104 0 (cons 0 0 (cons 483193078179 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 352926760477 0 (cons 0 0 (cons 124048709697 0 (cons 0 0 (cons 100719824451 0 (cons 0 0 (cons 0 236117420550 (cons 0 0 (cons 0 27845033848 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 364398756295 0 (cons 0 0 (cons 0 446017473202 (cons 0 0 (cons 0 88083798978 (cons 0 0 (cons 132306510247 0 (cons 0 0 (cons 4800889789 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 44731641228 0 (cons 0 0 (cons 77857324364 0 (cons 0 0 (cons 19496129514 0 (cons 0 0 (cons 0 25598355912 (cons 0 0 (cons 11142307487 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near3_1 : checkLine 68719476736 847899328512 0 241524801536 0 6390986833920 64 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near3_a = true := by decide +kernel

noncomputable def near3_b : Form :=
  .cons 0 0 (cons 0 0 (cons 2977250691905 0 (cons 0 0 (cons 0 7606011179207 (cons 0 0 (cons 19161086927441 0 (cons 0 0 (cons 0 8362120208275 (cons 0 0 (cons 0 3109383138271 nil)))))))))) <|
  .cons 0 1 (cons 287563841904 0 (cons 0 0 (cons 349328090684 0 (cons 0 0 (cons 3593652757895 0 (cons 0 0 (cons 0 360079115339 (cons 0 0 (cons 0 2394356756159 nil))))))))) <|
  .cons 0 2 (cons 0 999902501208 (cons 0 0 (cons 5876178407592 0 (cons 0 0 (cons 0 7158078427047 (cons 0 0 (cons 1914960170710 0 (cons 0 0 (cons 256020140885 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 331826645808 0 (cons 0 0 (cons 199781942220 0 (cons 0 0 (cons 45894272460 0 (cons 0 0 (cons 0 238040544299 (cons 0 0 (cons 0 27178144669 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 386423741376 0 (cons 0 0 (cons 0 494885914068 (cons 0 0 (cons 0 19037116183 (cons 0 0 (cons 87727953889 0 (cons 0 0 (cons 1813011051 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 41912017841 0 (cons 0 0 (cons 90044166026 0 (cons 0 0 (cons 1472069510 0 (cons 0 0 (cons 0 12793274069 (cons 0 0 (cons 6151508642 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near3_2 : checkLine 68719476736 966902743040 0 257899364352 0 6604019728384 128 18 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] near3_b = true := by decide +kernel

theorem near3_pos {κ : ℝ} (h₁ : (15/8 : ℝ) ≤ κ) (h₂ : κ ≤ (31/16 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (50791 / 1024) κ v e y :=
  line_near (A := 60) (H := 1) (d := 32) (L := 65536) (rn := 50791) (rd := 1024) near3_1 near3_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near4_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2977287173465 0 (cons 0 0 (cons 0 7605944786808 (cons 0 0 (cons 19160392888100 0 (cons 0 0 (cons 0 8361496479864 (cons 0 0 (cons 0 3109282954034 nil)))))))))) <|
  .cons 0 1 (cons 287569824838 0 (cons 0 0 (cons 349347671669 0 (cons 0 0 (cons 3593382680050 0 (cons 0 0 (cons 0 359848302036 (cons 0 0 (cons 0 2394287133765 nil))))))))) <|
  .cons 0 2 (cons 0 999899624238 (cons 0 0 (cons 5876161095791 0 (cons 0 0 (cons 0 7157983237624 (cons 0 0 (cons 1914836890434 0 (cons 0 0 (cons 256045856808 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 331828428672 0 (cons 0 0 (cons 199753276182 0 (cons 0 0 (cons 45919156824 0 (cons 0 0 (cons 0 238032338619 (cons 0 0 (cons 0 27177665298 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 386421816877 0 (cons 0 0 (cons 0 494869394208 (cons 0 0 (cons 0 19062831087 (cons 0 0 (cons 87734724330 0 (cons 0 0 (cons 1812608121 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 41913383437 0 (cons 0 0 (cons 90040723772 0 (cons 0 0 (cons 1476216902 0 (cons 0 0 (cons 0 12796648513 (cons 0 0 (cons 6153241383 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near4_1 : checkLine 68719476736 966837731328 0 257899364352 0 6604019728384 128 18 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] near4_a = true := by decide +kernel

noncomputable def near4_b : Form :=
  .cons 0 0 (cons 0 0 (cons 2962011952472 0 (cons 0 0 (cons 0 7918466571802 (cons 0 0 (cons 19886895192528 0 (cons 0 0 (cons 0 8577029550113 (cons 0 0 (cons 0 3292757073825 nil)))))))))) <|
  .cons 0 1 (cons 276204296871 0 (cons 0 0 (cons 182289117571 0 (cons 0 0 (cons 4088944161011 0 (cons 0 0 (cons 0 644061182340 (cons 0 0 (cons 0 2433700599491 nil))))))))) <|
  .cons 0 2 (cons 0 1019573410158 (cons 0 0 (cons 6031492400168 0 (cons 0 0 (cons 0 7449407372002 (cons 0 0 (cons 2249963569185 0 (cons 0 0 (cons 65105388196 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 313457981248 0 (cons 0 0 (cons 260984384382 0 (cons 0 0 (cons 4078604944 0 (cons 0 0 (cons 0 241241675255 (cons 0 0 (cons 0 26696224434 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 405191879298 0 (cons 0 0 (cons 0 537046754723 (cons 0 0 (cons 39147448741 0 (cons 0 0 (cons 50836991012 0 (cons 0 0 (cons 0 645528598 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 38694958042 0 (cons 0 0 (cons 101291894365 0 (cons 0 0 (cons 0 14257616312 (cons 0 0 (cons 0 2101540236 (cons 0 0 (cons 1757131850 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near4_2 : checkLine 68719476736 1097934372864 0 274810798080 0 6817052622848 256 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near4_b = true := by decide +kernel

theorem near4_pos {κ : ℝ} (h₁ : (31/16 : ℝ) ≤ κ) (h₂ : κ ≤ (2 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (50791 / 1024) κ v e y :=
  line_near (A := 62) (H := 1) (d := 32) (L := 65536) (rn := 50791) (rd := 1024) near4_1 near4_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near5_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2961196664796 0 (cons 0 0 (cons 0 7919379764256 (cons 0 0 (cons 19894626725232 0 (cons 0 0 (cons 0 8584013762625 (cons 0 0 (cons 0 3294212006428 nil)))))))))) <|
  .cons 0 1 (cons 276065330213 0 (cons 0 0 (cons 181917847252 0 (cons 0 0 (cons 4091547612673 0 (cons 0 0 (cons 0 645995995287 (cons 0 0 (cons 0 2434876619120 nil))))))))) <|
  .cons 0 2 (cons 0 1019586474055 (cons 0 0 (cons 6031749046095 0 (cons 0 0 (cons 0 7450788462704 (cons 0 0 (cons 2251274966592 0 (cons 0 0 (cons 65218192238 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 313362848847 0 (cons 0 0 (cons 261304475270 0 (cons 0 0 (cons 3859352588 0 (cons 0 0 (cons 0 241365123587 (cons 0 0 (cons 0 26709055296 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 405194190267 0 (cons 0 0 (cons 0 537267058575 (cons 0 0 (cons 39453580069 0 (cons 0 0 (cons 50807094679 0 (cons 0 0 (cons 0 627516502 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 38645301086 0 (cons 0 0 (cons 101336804128 0 (cons 0 0 (cons 0 14294380781 (cons 0 0 (cons 0 2055986352 (cons 0 0 (cons 1731875002 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near5_1 : checkLine 68719476736 1099104768000 0 274861129728 0 6817052622848 256 18 [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] near5_a = true := by decide +kernel

noncomputable def near5_b : Form :=
  .cons 0 0 (cons 0 0 (cons 2949910689273 0 (cons 0 0 (cons 0 8032617686675 (cons 0 0 (cons 20143444402943 0 (cons 0 0 (cons 0 8608176288131 (cons 0 0 (cons 0 3399050069672 nil)))))))))) <|
  .cons 0 1 (cons 269973162821 0 (cons 0 0 (cons 116566183085 0 (cons 0 0 (cons 4279287563042 0 (cons 0 0 (cons 0 739056401817 (cons 0 0 (cons 0 2462580516610 nil))))))))) <|
  .cons 0 2 (cons 0 1029272994299 (cons 0 0 (cons 6105321814613 0 (cons 0 0 (cons 0 7584818417013 (cons 0 0 (cons 2395599618249 0 (cons 0 0 (cons 0 13028231358 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 305615918382 0 (cons 0 0 (cons 285177259871 0 (cons 0 0 (cons 0 11128849329 (cons 0 0 (cons 0 243660766071 (cons 0 0 (cons 0 26550584055 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 413033411423 0 (cons 0 0 (cons 0 554957957650 (cons 0 0 (cons 62997387427 0 (cons 0 0 (cons 36231269055 0 (cons 0 0 (cons 0 1706888572 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 36890159267 0 (cons 0 0 (cons 106353613910 0 (cons 0 0 (cons 0 20940402610 (cons 0 0 (cons 2181077812 0 (cons 0 0 (cons 0 27998271 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near5_2 : checkLine 68719476736 1169447473152 0 283518173184 0 6923569070080 512 18 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near5_b = true := by decide +kernel

theorem near5_pos {κ : ℝ} (h₁ : (2 : ℝ) ≤ κ) (h₂ : κ ≤ (65/32 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (50791 / 1024) κ v e y :=
  line_near (A := 128) (H := 1) (d := 64) (L := 4096) (rn := 50791) (rd := 1024) near5_1 near5_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

end ShearStability.Cert.PoiData
