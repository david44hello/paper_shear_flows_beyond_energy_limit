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

noncomputable def near20 : Form :=
  .cons 0 0 (cons 0 0 (cons 180756484756 0 (cons 0 0 (cons 370352791247 0 (cons 0 0 (cons 0 3317771034895 (cons 0 0 (cons 7164959983397 0 (cons 0 0 (cons 0 4259294502805 nil)))))))))) <|
  .cons 0 1 (cons 14537342599 0 (cons 0 0 (cons 401708745817 0 (cons 0 0 (cons 0 1796357629792 (cons 0 0 (cons 3340419523930 0 (cons 0 0 (cons 0 1887089768363 nil))))))))) <|
  .cons 0 2 (cons 0 67646260208 (cons 0 0 (cons 267188046709 0 (cons 0 0 (cons 239967253712 0 (cons 0 0 (cons 0 1213952636586 (cons 0 0 (cons 781826358128 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 44633666127 0 (cons 0 0 (cons 0 170983622925 (cons 0 0 (cons 337250054450 0 (cons 0 0 (cons 0 194565271216 (cons 0 0 (cons 1465172039 0 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 11832333287 (cons 0 0 (cons 108599463208 0 (cons 0 0 (cons 0 222357457009 (cons 0 0 (cons 98235706229 0 (cons 0 0 (cons 27572316573 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 5766682216 0 (cons 0 0 (cons 0 30312398611 (cons 0 0 (cons 64747348549 0 (cons 0 0 (cons 0 41355634516 (cons 0 0 (cons 8051853066 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near20_1 : checkLine 4294967296 98222231552 0 20547895296 0 465064427520 512 18 [8, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 13, 14, 15, 22, 18, 20, 22, 18, 20, 16, 13, 10, 8, 6, 6, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 6, 6, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] near20 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near20_2 : checkLine 4294967296 109950259200 0 21739077632 0 478351982592 512 18 [37, 30, 33, 27, 22, 18, 11, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] near20 = true := by decide +kernel

theorem near20_pos {κ : ℝ} (h₁ : (35/16 : ℝ) ≤ κ) (h₂ : κ ≤ (9/4 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 280) (H := 4) (d := 128) (L := 16) near20_1 near20_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near21 : Form :=
  .cons 0 0 (cons 0 0 (cons 178176695162 0 (cons 0 0 (cons 1867174112655 0 (cons 0 0 (cons 0 11209048229756 (cons 0 0 (cons 20001022770367 0 (cons 0 0 (cons 0 10773193328077 nil)))))))))) <|
  .cons 0 1 (cons 13414660020 0 (cons 0 0 (cons 801354789293 0 (cons 0 0 (cons 0 4386328111503 (cons 0 0 (cons 8048850359833 0 (cons 0 0 (cons 0 4443218528967 nil))))))))) <|
  .cons 0 2 (cons 0 68961546224 (cons 0 0 (cons 0 12039330220 (cons 0 0 (cons 1405429824569 0 (cons 0 0 (cons 0 2758565729869 (cons 0 0 (cons 1437860691995 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 64063688277 0 (cons 0 0 (cons 0 371731935223 (cons 0 0 (cons 767215170287 0 (cons 0 0 (cons 0 452742750645 (cons 0 0 (cons 6040123342 0 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 52151655431 (cons 0 0 (cons 293818517312 0 (cons 0 0 (cons 0 479177235479 (cons 0 0 (cons 193647098346 0 (cons 0 0 (cons 43797596923 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 19141199848 0 (cons 0 0 (cons 0 75035666218 (cons 0 0 (cons 117981669262 0 (cons 0 0 (cons 0 74958495796 (cons 0 0 (cons 20384579750 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near21_1 : checkLine 4294967296 109546635264 0 21726494720 0 478351982592 512 18 [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 13, 14, 15, 22, 24, 27, 16, 13, 14, 11, 12, 9, 9, 6, 6, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near21 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near21_2 : checkLine 4294967296 136103395328 0 24209522688 0 504927092736 512 18 [37, 30, 33, 27, 22, 18, 15, 12, 13, 10, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near21 = true := by decide +kernel

theorem near21_pos {κ : ℝ} (h₁ : (9/4 : ℝ) ≤ κ) (h₂ : κ ≤ (19/8 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 288) (H := 8) (d := 128) (L := 16) near21_1 near21_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near22 : Form :=
  .cons 0 0 (cons 0 0 (cons 167793065219 0 (cons 0 0 (cons 2182874120644 0 (cons 0 0 (cons 0 13020990382031 (cons 0 0 (cons 22883700743875 0 (cons 0 0 (cons 0 12156871325900 nil)))))))))) <|
  .cons 0 1 (cons 11153471958 0 (cons 0 0 (cons 826302781641 0 (cons 0 0 (cons 0 4847422808212 (cons 0 0 (cons 8998493985731 0 (cons 0 0 (cons 0 4959029782252 nil))))))))) <|
  .cons 0 2 (cons 0 70909706121 (cons 0 0 (cons 0 65567813569 (cons 0 0 (cons 1632880029659 0 (cons 0 0 (cons 0 3029725095096 (cons 0 0 (cons 1535278304126 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 64070143364 0 (cons 0 0 (cons 0 417391354259 (cons 0 0 (cons 869717103823 0 (cons 0 0 (cons 0 510676882465 (cons 0 0 (cons 6355247142 0 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 53240188749 (cons 0 0 (cons 328228672469 0 (cons 0 0 (cons 0 563740722795 (cons 0 0 (cons 260782875366 0 (cons 0 0 (cons 27700160354 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 22652026165 0 (cons 0 0 (cons 0 80222008634 (cons 0 0 (cons 120457166264 0 (cons 0 0 (cons 0 86109702739 (cons 0 0 (cons 30838068576 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near22_1 : checkLine 4294967296 136063549440 0 24209522688 0 504927092736 256 18 [9, 9, 9, 9, 9, 9, 9, 6, 6, 9, 9, 9, 9, 13, 10, 8, 6, 6, 6, 6, 6, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near22 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near22_2 : checkLine 4294967296 167163789312 0 26826768384 0 531502202880 256 18 [18, 15, 16, 13, 14, 11, 12, 9, 9, 9, 6, 6, 4, 4, 4, 4, 4, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near22 = true := by decide +kernel

theorem near22_pos {κ : ℝ} (h₁ : (19/8 : ℝ) ≤ κ) (h₂ : κ ≤ (5/2 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 304) (H := 8) (d := 128) (L := 16) near22_1 near22_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near23 : Form :=
  .cons 0 0 (cons 0 0 (cons 155989130374 0 (cons 0 0 (cons 569179410158 0 (cons 0 0 (cons 0 3987560849870 (cons 0 0 (cons 7824584622947 0 (cons 0 0 (cons 0 4413905213745 nil)))))))))) <|
  .cons 0 1 (cons 9029246674 0 (cons 0 0 (cons 407834321036 0 (cons 0 0 (cons 0 1847661789898 (cons 0 0 (cons 3411144512682 0 (cons 0 0 (cons 0 1904087633159 nil))))))))) <|
  .cons 0 2 (cons 0 72886588079 (cons 0 0 (cons 256738945270 0 (cons 0 0 (cons 301915793639 0 (cons 0 0 (cons 0 1190981961766 (cons 0 0 (cons 708028505752 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 33544249860 0 (cons 0 0 (cons 0 141446643672 (cons 0 0 (cons 307076677219 0 (cons 0 0 (cons 0 180658261583 (cons 0 0 (cons 0 830290098 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 14439553716 (cons 0 0 (cons 110390647524 0 (cons 0 0 (cons 0 201788642881 (cons 0 0 (cons 73216066453 0 (cons 0 0 (cons 32045821274 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 7478922710 0 (cons 0 0 (cons 0 36263473841 (cons 0 0 (cons 68394531633 0 (cons 0 0 (cons 0 49876145917 (cons 0 0 (cons 17145520150 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near23_1 : checkLine 4294967296 167121846272 0 26826768384 0 531502202880 128 18 [9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 3, 3, 3, 3, 3, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] near23 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near23_2 : checkLine 4294967296 203256299520 0 29578231808 0 558077313024 128 18 [16, 13, 10, 8, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 3, 2, 2, 2, 2, 3, 2, 1, 1] near23 = true := by decide +kernel

theorem near23_pos {κ : ℝ} (h₁ : (5/2 : ℝ) ≤ κ) (h₂ : κ ≤ (21/8 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 320) (H := 8) (d := 128) (L := 16) near23_1 near23_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

end ShearStability.Cert.PoiData
