-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for the pair, `11/4 ≤ κ ≤ 3`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def pair7 : Form :=
  .cons 0 0 (cons 0 0 (cons 155877908 0 (cons 0 0 (cons 0 184878614 (cons 0 0 (cons 186930335 0 nil)))))) <|
  .cons 0 1 (cons 0 0 (cons 0 48293053 (cons 0 0 (cons 0 149575916 (cons 0 0 (cons 176251228 0 nil)))))) <|
  .cons 0 2 (cons 18662344 0 (cons 0 0 (cons 30033755 0 (cons 0 0 (cons 31187161 0 nil))))) <|
  .cons 0 3 (cons 26075841 0 (cons 0 0 (cons 0 109140809 (cons 0 0 (cons 77308710 0 nil))))) <|
  .cons 0 4 (cons 1192147 0 (cons 0 0 (cons 39645523 0 (cons 0 0 (cons 0 41276802 nil))))) <|
  .cons 0 5 (cons 0 198218279 (cons 0 0 (cons 389289485 0 (cons 0 0 (cons 0 1055668787 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 97020764 0 (cons 0 0 (cons 24124033 0 (cons 0 0 (cons 0 107659190 nil)))))) <|
  .cons 1 2 (cons 0 38282272 (cons 0 0 (cons 52468606 0 (cons 0 0 (cons 0 21159153 nil))))) <|
  .cons 1 3 (cons 13196747 0 (cons 0 0 (cons 80792694 0 (cons 0 0 (cons 0 87875976 nil))))) <|
  .cons 1 4 (cons 744343 0 (cons 0 0 (cons 42863522 0 (cons 0 0 (cons 0 45746947 nil))))) <|
  .cons 1 5 (cons 357992586 0 (cons 0 0 (cons 936908986 0 (cons 0 0 (cons 0 1150567705 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 14848141 0 (cons 0 0 (cons 0 3906655 (cons 0 0 (cons 2839099 0 nil)))))) <|
  .cons 2 3 (cons 0 0 (cons 0 10251617 (cons 0 0 (cons 14258588 0 (cons 0 0 (cons 0 5995679 nil)))))) <|
  .cons 2 4 (cons 0 0 (cons 3970010 0 (cons 0 0 (cons 943205 0 (cons 0 0 (cons 0 5524145 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 0 105387898 (cons 0 0 (cons 107792402 0 (cons 0 0 (cons 0 178459375 nil)))))) <|
  .cons 3 3 (cons 0 0 (cons 13848374 0 (cons 0 0 (cons 0 10800174 (cons 0 0 (cons 0 603789 nil)))))) <|
  .cons 3 4 (cons 0 0 (cons 6113620 0 (cons 0 0 (cons 0 5270958 (cons 0 0 (cons 0 1850771 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 158044939 0 (cons 0 0 (cons 75193711 0 (cons 0 0 (cons 0 176106793 nil)))))) <|
  .cons 4 4 (cons 0 0 (cons 780429 0 (cons 0 0 (cons 0 1277407 (cons 0 0 (cons 1762777 0 nil)))))) <|
  .cons 4 5 (cons 0 0 (cons 119038360 0 (cons 0 0 (cons 8863433 0 (cons 0 0 (cons 0 88115062 nil)))))) <|
  .cons 5 5 (cons 0 0 (cons 1907911620 0 (cons 0 0 (cons 5322782472 0 (cons 0 0 (cons 4071571528 0 nil)))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem pair7_1 : checkPair 1048576 59180288 0 7913472 0 144179200 64 10 [3, 3, 3, 4, 4, 3, 3, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] pair7 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pair7_2 : checkPair 1048576 84098304 0 9420800 0 157286400 64 10 [8, 6, 6, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] pair7 = true := by decide +kernel

theorem pair7_pos {κ : ℝ} (h₁ : (11/4 : ℝ) ≤ κ) (h₂ : κ ≤ (3 : ℝ)) {v₁ v₂ e : ℝ → ℝ} (hv₁ : IsReal2 v₁) (hv₂ : IsReal2 v₂) (he : IsReal1 e) (h0 : ∫ y in (-1 : ℝ)..1, v₂ y = 0) : 0 ≤ ∫ y in (-1 : ℝ)..1, pairDens κ v₁ v₂ e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 44) (H := 2) (d := 16) (L := 16) (qp₁ := 59180288) (qn₁ := 0) (bp₁ := 7913472) (bn₁ := 0) (k₁ := 144179200) (qp₂ := 84098304) (qn₂ := 0) (bp₂ := 9420800) (bn₂ := 0) (k₂ := 157286400)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact pair_nonneg pair7_1 pair7_2 (by norm_num) hs ht hst hq hb hk hv₁ hv₂ he h0

end ShearStability.Cert.PoiData
