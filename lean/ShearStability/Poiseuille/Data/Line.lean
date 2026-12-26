-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for `a = 0`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def line0 : Form :=
  .cons 0 0 (cons 0 0 (cons 15869057 0 (cons 0 0 (cons 68463517 0 (cons 0 0 (cons 13255487 0 (cons 0 0 (cons 0 85297652 nil)))))))) <|
  .cons 0 1 (cons 5546435 0 (cons 0 0 (cons 21326174 0 (cons 0 0 (cons 49210625 0 (cons 0 0 (cons 0 69550266 nil))))))) <|
  .cons 0 2 (cons 0 3294685 (cons 0 0 (cons 11315368 0 (cons 0 0 (cons 0 13301406 (cons 0 0 (cons 5477949 0 nil))))))) <|
  .cons 1 1 (cons 0 0 (cons 5002013 0 (cons 0 0 (cons 5648846 0 (cons 0 0 (cons 0 6176303 (cons 0 0 (cons 0 2281578 nil)))))))) <|
  .cons 1 2 (cons 0 0 (cons 259732 0 (cons 0 0 (cons 0 409686 (cons 0 0 (cons 0 115635 (cons 0 0 (cons 328836 0 nil)))))))) <|
  .cons 2 2 (cons 0 0 (cons 1303147 0 (cons 0 0 (cons 974433 0 (cons 0 0 (cons 0 1474760 (cons 0 0 (cons 568026 0 nil)))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem line0_1 : checkLine 1048576 0 12288 0 65536 0 32 14 [6, 6, 4, 4, 3, 2, 2, 2, 1, 1, 1] line0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem line0_2 : checkLine 1048576 20480 0 196608 0 26214400 32 14 [6, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1] line0 = true := by decide +kernel

theorem line0_pos {κ : ℝ} (h₁ : (0 : ℝ) ≤ κ) (h₂ : κ ≤ (1/2 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDens κ v e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 0) (H := 4) (d := 16) (L := 16) (qp₁ := 0) (qn₁ := 12288) (bp₁ := 0) (bn₁ := 65536) (k₁ := 0) (qp₂ := 20480) (qn₂ := 0) (bp₂ := 196608) (bn₂ := 0) (k₂ := 26214400)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact line_nonneg line0_1 line0_2 (by norm_num) hs ht hst hq hb hk hv he

noncomputable def line1 : Form :=
  .cons 0 0 (cons 0 0 (cons 29427765 0 (cons 0 0 (cons 0 103221741 (cons 0 0 (cons 378794477 0 (cons 0 0 (cons 0 272842498 nil)))))))) <|
  .cons 0 1 (cons 5899045 0 (cons 0 0 (cons 0 42033239 (cons 0 0 (cons 187432329 0 (cons 0 0 (cons 0 133808489 nil))))))) <|
  .cons 0 2 (cons 0 8495384 (cons 0 0 (cons 49773952 0 (cons 0 0 (cons 0 85596965 (cons 0 0 (cons 45831628 0 nil))))))) <|
  .cons 1 1 (cons 0 0 (cons 0 1845069 (cons 0 0 (cons 20546120 0 (cons 0 0 (cons 0 14043966 (cons 0 0 (cons 0 596602 nil)))))))) <|
  .cons 1 2 (cons 0 0 (cons 5447435 0 (cons 0 0 (cons 0 12969640 (cons 0 0 (cons 6757287 0 (cons 0 0 (cons 1124627 0 nil)))))))) <|
  .cons 2 2 (cons 0 0 (cons 1347293 0 (cons 0 0 (cons 1742222 0 (cons 0 0 (cons 0 1869502 (cons 0 0 (cons 402045 0 nil)))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem line1_1 : checkLine 1048576 0 110592 196608 0 26214400 32 14 [6, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] line1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem line1_2 : checkLine 1048576 774144 0 983040 0 52428800 32 14 [4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] line1 = true := by decide +kernel

theorem line1_pos {κ : ℝ} (h₁ : (1/2 : ℝ) ≤ κ) (h₂ : κ ≤ (1 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDens κ v e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 8) (H := 4) (d := 16) (L := 16) (qp₁ := 0) (qn₁ := 110592) (bp₁ := 196608) (bn₁ := 0) (k₁ := 26214400) (qp₂ := 774144) (qn₂ := 0) (bp₂ := 983040) (bn₂ := 0) (k₂ := 52428800)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact line_nonneg line1_1 line1_2 (by norm_num) hs ht hst hq hb hk hv he

noncomputable def line2 : Form :=
  .cons 0 0 (cons 0 0 (cons 41320536 0 (cons 0 0 (cons 0 129344636 (cons 0 0 (cons 463521738 0 (cons 0 0 (cons 0 342996045 nil)))))))) <|
  .cons 0 1 (cons 5467546 0 (cons 0 0 (cons 0 24838735 (cons 0 0 (cons 189951601 0 (cons 0 0 (cons 0 153643723 nil))))))) <|
  .cons 0 2 (cons 0 11554988 (cons 0 0 (cons 60765916 0 (cons 0 0 (cons 0 85208813 (cons 0 0 (cons 36306086 0 nil))))))) <|
  .cons 1 1 (cons 0 0 (cons 391412 0 (cons 0 0 (cons 20866563 0 (cons 0 0 (cons 0 17558002 (cons 0 0 (cons 284418 0 nil)))))))) <|
  .cons 1 2 (cons 0 0 (cons 5170479 0 (cons 0 0 (cons 0 12846779 (cons 0 0 (cons 6232938 0 (cons 0 0 (cons 1294579 0 nil)))))))) <|
  .cons 2 2 (cons 0 0 (cons 1355152 0 (cons 0 0 (cons 1363360 0 (cons 0 0 (cons 0 4558606 (cons 0 0 (cons 3444373 0 nil)))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem line2_1 : checkLine 1048576 933120 0 1032192 0 52428800 64 14 [11, 6, 6, 6, 4, 4, 4, 4, 3, 3, 2, 2, 2, 3, 2, 1, 1] line2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem line2_2 : checkLine 1048576 2426112 0 1622016 0 65536000 64 14 [8, 6, 6, 6, 4, 3, 3, 3, 3, 4, 3, 2, 2, 2, 2, 3, 2, 1, 1] line2 = true := by decide +kernel

theorem line2_pos {κ : ℝ} (h₁ : (1 : ℝ) ≤ κ) (h₂ : κ ≤ (5/4 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDens κ v e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 16) (H := 2) (d := 16) (L := 16) (qp₁ := 933120) (qn₁ := 0) (bp₁ := 1032192) (bn₁ := 0) (k₁ := 52428800) (qp₂ := 2426112) (qn₂ := 0) (bp₂ := 1622016) (bn₂ := 0) (k₂ := 65536000)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact line_nonneg line2_1 line2_2 (by norm_num) hs ht hst hq hb hk hv he

noncomputable def line3 : Form :=
  .cons 0 0 (cons 0 0 (cons 45837463 0 (cons 0 0 (cons 0 205920108 (cons 0 0 (cons 680942614 0 (cons 0 0 (cons 0 493526194 nil)))))))) <|
  .cons 0 1 (cons 5449865 0 (cons 0 0 (cons 0 48000647 (cons 0 0 (cons 270596438 0 (cons 0 0 (cons 0 214126866 nil))))))) <|
  .cons 0 2 (cons 0 12923808 (cons 0 0 (cons 79017202 0 (cons 0 0 (cons 0 116353965 (cons 0 0 (cons 50432023 0 nil))))))) <|
  .cons 1 1 (cons 0 0 (cons 0 1758803 (cons 0 0 (cons 28394290 0 (cons 0 0 (cons 0 22896577 (cons 0 0 (cons 0 17949 nil)))))))) <|
  .cons 1 2 (cons 0 0 (cons 7385739 0 (cons 0 0 (cons 0 19441936 (cons 0 0 (cons 10450095 0 (cons 0 0 (cons 1403267 0 nil)))))))) <|
  .cons 2 2 (cons 0 0 (cons 883856 0 (cons 0 0 (cons 2306986 0 (cons 0 0 (cons 0 6990875 (cons 0 0 (cons 5539713 0 nil)))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem line3_1 : checkLine 1048576 2385152 0 1622016 0 65536000 128 14 [12, 13, 10, 11, 9, 6, 6, 6, 6, 6, 6, 4, 4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1] line3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem line3_2 : checkLine 1048576 5111040 0 2342912 0 78643200 128 14 [16, 13, 7, 7, 7, 7, 5, 5, 3, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 4, 4, 2, 2, 2, 2, 1, 1] line3 = true := by decide +kernel

theorem line3_pos {κ : ℝ} (h₁ : (5/4 : ℝ) ≤ κ) (h₂ : κ ≤ (3/2 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDens κ v e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 20) (H := 2) (d := 16) (L := 16) (qp₁ := 2385152) (qn₁ := 0) (bp₁ := 1622016) (bn₁ := 0) (k₁ := 65536000) (qp₂ := 5111040) (qn₂ := 0) (bp₂ := 2342912) (bn₂ := 0) (k₂ := 78643200)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact line_nonneg line3_1 line3_2 (by norm_num) hs ht hst hq hb hk hv he

noncomputable def line4 : Form :=
  .cons 0 0 (cons 0 0 (cons 29836029 0 (cons 0 0 (cons 89016184 0 (cons 0 0 (cons 0 98238750 (cons 0 0 (cons 22067590 0 nil)))))))) <|
  .cons 0 1 (cons 1009159 0 (cons 0 0 (cons 52851055 0 (cons 0 0 (cons 0 35516725 (cons 0 0 (cons 3702329 0 nil))))))) <|
  .cons 0 2 (cons 0 18742623 (cons 0 0 (cons 77962188 0 (cons 0 0 (cons 0 92808887 (cons 0 0 (cons 34077623 0 nil))))))) <|
  .cons 1 1 (cons 0 0 (cons 4623715 0 (cons 0 0 (cons 2194257 0 (cons 0 0 (cons 0 2831092 (cons 0 0 (cons 658855 0 nil)))))))) <|
  .cons 1 2 (cons 0 0 (cons 1644476 0 (cons 0 0 (cons 0 7574276 (cons 0 0 (cons 7740190 0 (cons 0 0 (cons 0 2094924 nil)))))))) <|
  .cons 2 2 (cons 0 0 (cons 1448051 0 (cons 0 0 (cons 0 169513 (cons 0 0 (cons 0 1613624 (cons 0 0 (cons 1835857 0 nil)))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem line4_1 : checkLine 1048576 59180288 0 7913472 0 144179200 32 14 [3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] line4 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem line4_2 : checkLine 1048576 84098304 0 9420800 0 157286400 32 14 [6, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2] line4 = true := by decide +kernel

theorem line4_pos {κ : ℝ} (h₁ : (11/4 : ℝ) ≤ κ) (h₂ : κ ≤ (3 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDens κ v e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 44) (H := 2) (d := 16) (L := 16) (qp₁ := 59180288) (qn₁ := 0) (bp₁ := 7913472) (bn₁ := 0) (k₁ := 144179200) (qp₂ := 84098304) (qn₂ := 0) (bp₂ := 9420800) (bn₂ := 0) (k₂ := 157286400)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact line_nonneg line4_1 line4_2 (by norm_num) hs ht hst hq hb hk hv he

noncomputable def line5 : Form :=
  .cons 0 0 (cons 0 0 (cons 18725491 0 (cons 0 0 (cons 139904245 0 (cons 0 0 (cons 0 187063599 (cons 0 0 (cons 68375567 0 nil)))))))) <|
  .cons 0 1 (cons 0 340211 (cons 0 0 (cons 62605348 0 (cons 0 0 (cons 0 60198200 (cons 0 0 (cons 18921370 0 nil))))))) <|
  .cons 0 2 (cons 0 19438175 (cons 0 0 (cons 80391428 0 (cons 0 0 (cons 0 97722909 (cons 0 0 (cons 37187827 0 nil))))))) <|
  .cons 1 1 (cons 0 0 (cons 4823801 0 (cons 0 0 (cons 440512 0 (cons 0 0 (cons 0 1529222 (cons 0 0 (cons 687943 0 nil)))))))) <|
  .cons 1 2 (cons 0 0 (cons 1175395 0 (cons 0 0 (cons 0 6853679 (cons 0 0 (cons 7431271 0 (cons 0 0 (cons 0 2002767 nil)))))))) <|
  .cons 2 2 (cons 0 0 (cons 1241102 0 (cons 0 0 (cons 0 57897 (cons 0 0 (cons 0 1400561 (cons 0 0 (cons 1633768 0 nil)))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem line5_1 : checkLine 1048576 80990208 0 9371648 0 157286400 32 14 [4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 3, 3] line5 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem line5_2 : checkLine 1048576 152981504 0 12779520 0 183500800 32 14 [6, 4, 4, 4, 3, 3, 3, 3, 2] line5 = true := by decide +kernel

theorem line5_pos {κ : ℝ} (h₁ : (3 : ℝ) ≤ κ) (h₂ : κ ≤ (7/2 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDens κ v e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 48) (H := 4) (d := 16) (L := 16) (qp₁ := 80990208) (qn₁ := 0) (bp₁ := 9371648) (bn₁ := 0) (k₁ := 157286400) (qp₂ := 152981504) (qn₂ := 0) (bp₂ := 12779520) (bn₂ := 0) (k₂ := 183500800)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact line_nonneg line5_1 line5_2 (by norm_num) hs ht hst hq hb hk hv he

noncomputable def line6 : Form :=
  .cons 0 0 (cons 0 0 (cons 0 22788429 (cons 0 0 (cons 279152144 0 (cons 0 0 (cons 0 402175891 (cons 0 0 (cons 181093279 0 nil)))))))) <|
  .cons 0 1 (cons 0 3768340 (cons 0 0 (cons 83884989 0 (cons 0 0 (cons 0 117406223 (cons 0 0 (cons 57038584 0 nil))))))) <|
  .cons 0 2 (cons 0 20336732 (cons 0 0 (cons 89148512 0 (cons 0 0 (cons 0 114510399 (cons 0 0 (cons 45253920 0 nil))))))) <|
  .cons 1 1 (cons 0 0 (cons 4920630 0 (cons 0 0 (cons 0 3290150 (cons 0 0 (cons 1534871 0 (cons 0 0 (cons 853790 0 nil)))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 114349 (cons 0 0 (cons 0 4841315 (cons 0 0 (cons 6739260 0 (cons 0 0 (cons 0 1999366 nil)))))))) <|
  .cons 2 2 (cons 0 0 (cons 492595 0 (cons 0 0 (cons 0 431390 (cons 0 0 (cons 121266 0 (cons 0 0 (cons 1053386 0 nil)))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem line6_1 : checkLine 1048576 152064000 0 12779520 0 183500800 32 14 [4, 4, 3, 4, 3, 2, 2, 3, 3, 3, 1] line6 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem line6_2 : checkLine 1048576 262656000 0 16711680 0 209715200 32 14 [6, 6, 4, 4, 3, 3, 3, 3] line6 = true := by decide +kernel

theorem line6_pos {κ : ℝ} (h₁ : (7/2 : ℝ) ≤ κ) (h₂ : κ ≤ (4 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDens κ v e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 56) (H := 4) (d := 16) (L := 16) (qp₁ := 152064000) (qn₁ := 0) (bp₁ := 12779520) (bn₁ := 0) (k₁ := 183500800) (qp₂ := 262656000) (qn₂ := 0) (bp₂ := 16711680) (bn₂ := 0) (k₂ := 209715200)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact line_nonneg line6_1 line6_2 (by norm_num) hs ht hst hq hb hk hv he

noncomputable def line7 : Form :=
  .cons 0 0 (cons 0 0 (cons 0 78000699 (cons 0 0 (cons 446435039 0 (cons 0 0 (cons 0 656305261 (cons 0 0 (cons 313042177 0 nil)))))))) <|
  .cons 0 1 (cons 0 6181613 (cons 0 0 (cons 94663715 0 (cons 0 0 (cons 0 173479318 (cons 0 0 (cons 101618966 0 nil))))))) <|
  .cons 0 2 (cons 0 20843680 (cons 0 0 (cons 105266648 0 (cons 0 0 (cons 0 146227519 (cons 0 0 (cons 61803801 0 nil))))))) <|
  .cons 1 1 (cons 0 0 (cons 3095810 0 (cons 0 0 (cons 0 5861599 (cons 0 0 (cons 5170960 0 (cons 0 0 (cons 1136000 0 nil)))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 175268 (cons 0 0 (cons 0 4560758 (cons 0 0 (cons 6046848 0 (cons 0 0 (cons 0 1311363 nil)))))))) <|
  .cons 2 2 (cons 0 0 (cons 0 573170 (cons 0 0 (cons 24400 0 (cons 0 0 (cons 936693 0 (cons 0 0 (cons 577845 0 nil)))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem line7_1 : checkLine 1048576 238878720 0 16515072 0 209715200 32 14 [4, 4, 4, 4, 3, 3, 3, 3, 2, 1, 1] line7 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem line7_2 : checkLine 1048576 621084672 0 25952256 0 262144000 32 14 [6, 6, 6, 4, 3, 3, 2, 1, 1] line7 = true := by decide +kernel

theorem line7_pos {κ : ℝ} (h₁ : (4 : ℝ) ≤ κ) (h₂ : κ ≤ (5 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDens κ v e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 64) (H := 8) (d := 16) (L := 16) (qp₁ := 238878720) (qn₁ := 0) (bp₁ := 16515072) (bn₁ := 0) (k₁ := 209715200) (qp₂ := 621084672) (qn₂ := 0) (bp₂ := 25952256) (bn₂ := 0) (k₂ := 262144000)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact line_nonneg line7_1 line7_2 (by norm_num) hs ht hst hq hb hk hv he

noncomputable def line8 : Form :=
  .cons 0 0 (cons 0 0 (cons 0 120691169 (cons 0 0 (cons 566326547 0 (cons 0 0 (cons 0 761206323 (cons 0 0 (cons 339426639 0 nil)))))))) <|
  .cons 0 1 (cons 8294830 0 (cons 0 0 (cons 19338651 0 (cons 0 0 (cons 0 51959427 (cons 0 0 (cons 40075019 0 nil))))))) <|
  .cons 0 2 (cons 0 14236427 (cons 0 0 (cons 63542246 0 (cons 0 0 (cons 0 78464404 (cons 0 0 (cons 29139758 0 nil))))))) <|
  .cons 1 1 (cons 0 0 (cons 0 1171037 (cons 0 0 (cons 7661912 0 (cons 0 0 (cons 0 8440810 (cons 0 0 (cons 5345778 0 nil)))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 4095319 (cons 0 0 (cons 10649092 0 (cons 0 0 (cons 0 10439464 (cons 0 0 (cons 3879394 0 nil)))))))) <|
  .cons 2 2 (cons 0 0 (cons 0 1431860 (cons 0 0 (cons 4813584 0 (cons 0 0 (cons 0 6865231 (cons 0 0 (cons 4346100 0 nil)))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem line8_1 : checkLine 1048576 610598912 0 25952256 0 262144000 32 14 [6, 6, 4, 4, 4, 3, 3, 2] line8 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem line8_2 : checkLine 1048576 1308426240 0 37486592 0 314572800 32 14 [6, 6, 6, 4, 4, 3, 2, 1] line8 = true := by decide +kernel

theorem line8_pos {κ : ℝ} (h₁ : (5 : ℝ) ≤ κ) (h₂ : κ ≤ (6 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDens κ v e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 80) (H := 8) (d := 16) (L := 16) (qp₁ := 610598912) (qn₁ := 0) (bp₁ := 25952256) (bn₁ := 0) (k₁ := 262144000) (qp₂ := 1308426240) (qn₂ := 0) (bp₂ := 37486592) (bn₂ := 0) (k₂ := 314572800)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact line_nonneg line8_1 line8_2 (by norm_num) hs ht hst hq hb hk hv he

noncomputable def line9 : Form :=
  .cons 0 0 (cons 0 0 (cons 0 145731975 (cons 0 0 (cons 618472406 0 (cons 0 0 (cons 0 788267016 (cons 0 0 (cons 339018445 0 nil)))))))) <|
  .cons 0 1 (cons 17464335 0 (cons 0 0 (cons 0 16794062 (cons 0 0 (cons 0 6080602 (cons 0 0 (cons 20916955 0 nil))))))) <|
  .cons 0 2 (cons 0 10971093 (cons 0 0 (cons 43514324 0 (cons 0 0 (cons 0 46945774 (cons 0 0 (cons 14368754 0 nil))))))) <|
  .cons 1 1 (cons 0 0 (cons 0 1736450 (cons 0 0 (cons 8406825 0 (cons 0 0 (cons 0 9504148 (cons 0 0 (cons 6189211 0 nil)))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 3500173 (cons 0 0 (cons 6505268 0 (cons 0 0 (cons 0 2832974 (cons 0 0 (cons 0 183394 nil)))))))) <|
  .cons 2 2 (cons 0 0 (cons 0 940447 (cons 0 0 (cons 2921828 0 (cons 0 0 (cons 0 5397130 (cons 0 0 (cons 4269987 0 nil)))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem line9_1 : checkLine 1048576 1257712896 0 37339136 0 314572800 32 14 [6, 6, 6, 4, 4, 3, 2, 1] line9 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem line9_2 : checkLine 1048576 2782213376 0 54706176 0 380108800 32 14 [9, 6, 6, 4, 3, 2, 2] line9 = true := by decide +kernel

theorem line9_pos {κ : ℝ} (h₁ : (6 : ℝ) ≤ κ) (h₂ : κ ≤ (29/4 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDens κ v e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 96) (H := 10) (d := 16) (L := 16) (qp₁ := 1257712896) (qn₁ := 0) (bp₁ := 37339136) (bn₁ := 0) (k₁ := 314572800) (qp₂ := 2782213376) (qn₂ := 0) (bp₂ := 54706176) (bn₂ := 0) (k₂ := 380108800)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact line_nonneg line9_1 line9_2 (by norm_num) hs ht hst hq hb hk hv he

end ShearStability.Cert.PoiData
