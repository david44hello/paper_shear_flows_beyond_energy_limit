-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for the pair, `3 ≤ κ ≤ 4`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def pair8 : Form :=
  .cons 0 0 (cons 0 0 (cons 79370494 0 (cons 0 0 (cons 152977219 0 (cons 0 0 (cons 0 118550896 nil)))))) <|
  .cons 0 1 (cons 0 0 (cons 0 32640144 (cons 0 0 (cons 0 209935299 (cons 0 0 (cons 273909858 0 nil)))))) <|
  .cons 0 2 (cons 18926272 0 (cons 0 0 (cons 97236340 0 (cons 0 0 (cons 0 59662125 nil))))) <|
  .cons 0 3 (cons 19166070 0 (cons 0 0 (cons 0 116172268 (cons 0 0 (cons 105415645 0 nil))))) <|
  .cons 0 4 (cons 5755219 0 (cons 0 0 (cons 4167859 0 (cons 0 0 (cons 0 10689022 nil))))) <|
  .cons 0 5 (cons 0 255116860 (cons 0 0 (cons 754373436 0 (cons 0 0 (cons 0 1465017473 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 142105656 0 (cons 0 0 (cons 0 132726875 (cons 0 0 (cons 14555251 0 nil)))))) <|
  .cons 1 2 (cons 0 36030411 (cons 0 0 (cons 54899163 0 (cons 0 0 (cons 0 13562607 nil))))) <|
  .cons 1 3 (cons 17064264 0 (cons 0 0 (cons 23280557 0 (cons 0 0 (cons 0 28380195 nil))))) <|
  .cons 1 4 (cons 0 14906496 (cons 0 0 (cons 51840604 0 (cons 0 0 (cons 0 39253402 nil))))) <|
  .cons 1 5 (cons 306995685 0 (cons 0 0 (cons 429463302 0 (cons 0 0 (cons 0 658722501 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 21924791 0 (cons 0 0 (cons 0 15703677 (cons 0 0 (cons 4264325 0 nil)))))) <|
  .cons 2 3 (cons 0 0 (cons 0 12106384 (cons 0 0 (cons 19982168 0 (cons 0 0 (cons 0 6475015 nil)))))) <|
  .cons 2 4 (cons 0 0 (cons 0 181826 (cons 0 0 (cons 3888263 0 (cons 0 0 (cons 0 4694568 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 0 143645116 (cons 0 0 (cons 394362076 0 (cons 0 0 (cons 0 474152676 nil)))))) <|
  .cons 3 3 (cons 0 0 (cons 6212749 0 (cons 0 0 (cons 0 3361024 (cons 0 0 (cons 493919 0 nil)))))) <|
  .cons 3 4 (cons 0 0 (cons 2190907 0 (cons 0 0 (cons 0 3394605 (cons 0 0 (cons 481093 0 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 99430904 0 (cons 0 0 (cons 0 223244194 (cons 0 0 (cons 161434838 0 nil)))))) <|
  .cons 4 4 (cons 0 0 (cons 2359420 0 (cons 0 0 (cons 0 2916611 (cons 0 0 (cons 1905256 0 nil)))))) <|
  .cons 4 5 (cons 0 0 (cons 40693660 0 (cons 0 0 (cons 0 96919161 (cons 0 0 (cons 82960273 0 nil)))))) <|
  .cons 5 5 (cons 0 0 (cons 1489618424 0 (cons 0 0 (cons 0 429512232 (cons 0 0 (cons 8934727647 0 nil)))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem pair8_1 : checkPair 1048576 67436544 0 9175040 0 157286400 64 10 [3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] pair8 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pair8_2 : checkPair 1048576 247267328 0 16515072 0 209715200 64 10 [11, 6, 6, 6, 4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1] pair8 = true := by decide +kernel

theorem pair8_pos {κ : ℝ} (h₁ : (3 : ℝ) ≤ κ) (h₂ : κ ≤ (4 : ℝ)) {v₁ v₂ e : ℝ → ℝ} (hv₁ : IsReal2 v₁) (hv₂ : IsReal2 v₂) (he : IsReal1 e) (h0 : ∫ y in (-1 : ℝ)..1, v₂ y = 0) : 0 ≤ ∫ y in (-1 : ℝ)..1, pairDens κ v₁ v₂ e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 48) (H := 8) (d := 16) (L := 16) (qp₁ := 67436544) (qn₁ := 0) (bp₁ := 9175040) (bn₁ := 0) (k₁ := 157286400) (qp₂ := 247267328) (qn₂ := 0) (bp₂ := 16515072) (bn₂ := 0) (k₂ := 209715200)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact pair_nonneg pair8_1 pair8_2 (by norm_num) hs ht hst hq hb hk hv₁ hv₂ he h0

end ShearStability.Cert.PoiData
