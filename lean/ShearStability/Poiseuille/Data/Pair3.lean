-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for the pair, `7/4 ≤ κ ≤ 2`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def pair3 : Form :=
  .cons 0 0 (cons 0 0 (cons 120300806 0 (cons 0 0 (cons 0 45477819 (cons 0 0 (cons 55377102 0 nil)))))) <|
  .cons 0 1 (cons 0 0 (cons 0 88169130 (cons 0 0 (cons 89238265 0 (cons 0 0 (cons 0 47103496 nil)))))) <|
  .cons 0 2 (cons 21733682 0 (cons 0 0 (cons 37237138 0 (cons 0 0 (cons 8384075 0 nil))))) <|
  .cons 0 3 (cons 15953514 0 (cons 0 0 (cons 0 52741754 (cons 0 0 (cons 25211328 0 nil))))) <|
  .cons 0 4 (cons 3002527 0 (cons 0 0 (cons 18088345 0 (cons 0 0 (cons 0 20293547 nil))))) <|
  .cons 0 5 (cons 0 118906040 (cons 0 0 (cons 161074044 0 (cons 0 0 (cons 0 791820160 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 47697797 0 (cons 0 0 (cons 116065777 0 (cons 0 0 (cons 0 151357076 nil)))))) <|
  .cons 1 2 (cons 0 30049908 (cons 0 0 (cons 67586728 0 (cons 0 0 (cons 0 51304677 nil))))) <|
  .cons 1 3 (cons 6361844 0 (cons 0 0 (cons 86612198 0 (cons 0 0 (cons 0 87348894 nil))))) <|
  .cons 1 4 (cons 0 6184709 (cons 0 0 (cons 46991280 0 (cons 0 0 (cons 0 43048405 nil))))) <|
  .cons 1 5 (cons 208983470 0 (cons 0 0 (cons 333026808 0 (cons 0 0 (cons 0 399861665 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 14005913 0 (cons 0 0 (cons 0 3495750 (cons 0 0 (cons 1818176 0 nil)))))) <|
  .cons 2 3 (cons 0 0 (cons 1268983 0 (cons 0 0 (cons 0 5364827 (cons 0 0 (cons 347964 0 nil)))))) <|
  .cons 2 4 (cons 0 0 (cons 4654428 0 (cons 0 0 (cons 0 5395470 (cons 0 0 (cons 102865 0 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 0 10114979 (cons 0 0 (cons 0 78434753 (cons 0 0 (cons 0 76997806 nil)))))) <|
  .cons 3 3 (cons 0 0 (cons 10994786 0 (cons 0 0 (cons 0 6170680 (cons 0 0 (cons 0 2443517 nil)))))) <|
  .cons 3 4 (cons 0 0 (cons 1064321 0 (cons 0 0 (cons 3295548 0 (cons 0 0 (cons 0 5690635 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 36178668 0 (cons 0 0 (cons 174169330 0 (cons 0 0 (cons 0 163365758 nil)))))) <|
  .cons 4 4 (cons 0 0 (cons 1343046 0 (cons 0 0 (cons 0 576000 (cons 0 0 (cons 241886 0 nil)))))) <|
  .cons 4 5 (cons 0 0 (cons 28415853 0 (cons 0 0 (cons 146099096 0 (cons 0 0 (cons 0 146606007 nil)))))) <|
  .cons 5 5 (cons 0 0 (cons 885841044 0 (cons 0 0 (cons 3644640381 0 (cons 0 0 (cons 1385590701 0 nil)))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem pair3_1 : checkPair 1048576 9504000 0 3194880 0 91750400 64 10 [4, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] pair3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pair3_2 : checkPair 1048576 16416000 0 4177920 0 104857600 64 10 [8, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] pair3 = true := by decide +kernel

theorem pair3_pos {κ : ℝ} (h₁ : (7/4 : ℝ) ≤ κ) (h₂ : κ ≤ (2 : ℝ)) {v₁ v₂ e : ℝ → ℝ} (hv₁ : IsReal2 v₁) (hv₂ : IsReal2 v₂) (he : IsReal1 e) (h0 : ∫ y in (-1 : ℝ)..1, v₂ y = 0) : 0 ≤ ∫ y in (-1 : ℝ)..1, pairDens κ v₁ v₂ e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 28) (H := 2) (d := 16) (L := 16) (qp₁ := 9504000) (qn₁ := 0) (bp₁ := 3194880) (bn₁ := 0) (k₁ := 91750400) (qp₂ := 16416000) (qn₂ := 0) (bp₂ := 4177920) (bn₂ := 0) (k₂ := 104857600)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact pair_nonneg pair3_1 pair3_2 (by norm_num) hs ht hst hq hb hk hv₁ hv₂ he h0

end ShearStability.Cert.PoiData
