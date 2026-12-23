-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for the pair, `5/2 ≤ κ ≤ 11/4`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def pair6 : Form :=
  .cons 0 0 (cons 0 0 (cons 139681897 0 (cons 0 0 (cons 0 122584516 (cons 0 0 (cons 142262239 0 nil)))))) <|
  .cons 0 1 (cons 0 0 (cons 0 59652106 (cons 0 0 (cons 0 108063151 (cons 0 0 (cons 136016980 0 nil)))))) <|
  .cons 0 2 (cons 18461721 0 (cons 0 0 (cons 41066540 0 (cons 0 0 (cons 20943072 0 nil))))) <|
  .cons 0 3 (cons 23094882 0 (cons 0 0 (cons 0 100880787 (cons 0 0 (cons 69859096 0 nil))))) <|
  .cons 0 4 (cons 970819 0 (cons 0 0 (cons 32628010 0 (cons 0 0 (cons 0 33449009 nil))))) <|
  .cons 0 5 (cons 0 182413429 (cons 0 0 (cons 260983331 0 (cons 0 0 (cons 0 992503540 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 85729468 0 (cons 0 0 (cons 68060035 0 (cons 0 0 (cons 0 141355997 nil)))))) <|
  .cons 1 2 (cons 0 32065284 (cons 0 0 (cons 41355786 0 (cons 0 0 (cons 0 18892246 nil))))) <|
  .cons 1 3 (cons 9727420 0 (cons 0 0 (cons 97013739 0 (cons 0 0 (cons 0 101330699 nil))))) <|
  .cons 1 4 (cons 0 1530378 (cons 0 0 (cons 46993083 0 (cons 0 0 (cons 0 47958276 nil))))) <|
  .cons 1 5 (cons 307942637 0 (cons 0 0 (cons 976250222 0 (cons 0 0 (cons 0 1133756256 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 15119621 0 (cons 0 0 (cons 0 2343107 (cons 0 0 (cons 1117547 0 nil)))))) <|
  .cons 2 3 (cons 0 0 (cons 0 7380501 (cons 0 0 (cons 6640019 0 (cons 0 0 (cons 0 1848787 nil)))))) <|
  .cons 2 4 (cons 0 0 (cons 2575207 0 (cons 0 0 (cons 2018692 0 (cons 0 0 (cons 0 5176601 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 0 68189451 (cons 0 0 (cons 0 6859128 (cons 0 0 (cons 0 113672440 nil)))))) <|
  .cons 3 3 (cons 0 0 (cons 13431920 0 (cons 0 0 (cons 0 8917763 (cons 0 0 (cons 0 2114927 nil)))))) <|
  .cons 3 4 (cons 0 0 (cons 4849265 0 (cons 0 0 (cons 0 3554321 (cons 0 0 (cons 0 2420769 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 123844004 0 (cons 0 0 (cons 140879733 0 (cons 0 0 (cons 0 211089180 nil)))))) <|
  .cons 4 4 (cons 0 0 (cons 1539203 0 (cons 0 0 (cons 0 2993624 (cons 0 0 (cons 2710649 0 nil)))))) <|
  .cons 4 5 (cons 0 0 (cons 106253067 0 (cons 0 0 (cons 21055263 0 (cons 0 0 (cons 0 92157859 nil)))))) <|
  .cons 5 5 (cons 0 0 (cons 1664059274 0 (cons 0 0 (cons 5716432083 0 (cons 0 0 (cons 2868546275 0 nil)))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem pair6_1 : checkPair 1048576 40303872 0 6537216 0 131072000 64 10 [2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] pair6 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pair6_2 : checkPair 1048576 59270400 0 7913472 0 144179200 64 10 [8, 6, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] pair6 = true := by decide +kernel

theorem pair6_pos {κ : ℝ} (h₁ : (5/2 : ℝ) ≤ κ) (h₂ : κ ≤ (11/4 : ℝ)) {v₁ v₂ e : ℝ → ℝ} (hv₁ : IsReal2 v₁) (hv₂ : IsReal2 v₂) (he : IsReal1 e) (h0 : ∫ y in (-1 : ℝ)..1, v₂ y = 0) : 0 ≤ ∫ y in (-1 : ℝ)..1, pairDens κ v₁ v₂ e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 40) (H := 2) (d := 16) (L := 16) (qp₁ := 40303872) (qn₁ := 0) (bp₁ := 6537216) (bn₁ := 0) (k₁ := 131072000) (qp₂ := 59270400) (qn₂ := 0) (bp₂ := 7913472) (bn₂ := 0) (k₂ := 144179200)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact pair_nonneg pair6_1 pair6_2 (by norm_num) hs ht hst hq hb hk hv₁ hv₂ he h0

end ShearStability.Cert.PoiData
