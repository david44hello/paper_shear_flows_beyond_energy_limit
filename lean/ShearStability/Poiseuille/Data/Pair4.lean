-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for the pair, `2 ≤ κ ≤ 9/4`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def pair4 : Form :=
  .cons 0 0 (cons 0 0 (cons 124030284 0 (cons 0 0 (cons 0 69080690 (cons 0 0 (cons 84599297 0 nil)))))) <|
  .cons 0 1 (cons 0 0 (cons 0 89619653 (cons 0 0 (cons 31672705 0 (cons 0 0 (cons 8652833 0 nil)))))) <|
  .cons 0 2 (cons 20984830 0 (cons 0 0 (cons 39104458 0 (cons 0 0 (cons 11000890 0 nil))))) <|
  .cons 0 3 (cons 18143521 0 (cons 0 0 (cons 0 75815958 (cons 0 0 (cons 45584763 0 nil))))) <|
  .cons 0 4 (cons 3150889 0 (cons 0 0 (cons 20148582 0 (cons 0 0 (cons 0 22511772 nil))))) <|
  .cons 0 5 (cons 0 136575867 (cons 0 0 (cons 108421283 0 (cons 0 0 (cons 0 797119656 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 66883819 0 (cons 0 0 (cons 84900825 0 (cons 0 0 (cons 0 137723820 nil)))))) <|
  .cons 1 2 (cons 0 30304319 (cons 0 0 (cons 52203896 0 (cons 0 0 (cons 0 36478518 nil))))) <|
  .cons 1 3 (cons 5894638 0 (cons 0 0 (cons 92537959 0 (cons 0 0 (cons 0 92063040 nil))))) <|
  .cons 1 4 (cons 0 5711653 (cons 0 0 (cons 50457720 0 (cons 0 0 (cons 0 47235197 nil))))) <|
  .cons 1 5 (cons 229505910 0 (cons 0 0 (cons 643512238 0 (cons 0 0 (cons 0 714478215 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 14802665 0 (cons 0 0 (cons 0 3067971 (cons 0 0 (cons 1011005 0 nil)))))) <|
  .cons 2 3 (cons 0 0 (cons 0 1973849 (cons 0 0 (cons 0 3739145 (cons 0 0 (cons 1872926 0 nil)))))) <|
  .cons 2 4 (cons 0 0 (cons 4271365 0 (cons 0 0 (cons 0 3549304 (cons 0 0 (cons 0 1349590 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 0 27719810 (cons 0 0 (cons 0 78157859 (cons 0 0 (cons 0 78664788 nil)))))) <|
  .cons 3 3 (cons 0 0 (cons 10408985 0 (cons 0 0 (cons 0 4078366 (cons 0 0 (cons 0 3800256 nil)))))) <|
  .cons 3 4 (cons 0 0 (cons 2272712 0 (cons 0 0 (cons 1465515 0 (cons 0 0 (cons 0 5030344 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 39038700 0 (cons 0 0 (cons 237540447 0 (cons 0 0 (cons 0 217852123 nil)))))) <|
  .cons 4 4 (cons 0 0 (cons 1437859 0 (cons 0 0 (cons 0 1112148 (cons 0 0 (cons 761799 0 nil)))))) <|
  .cons 4 5 (cons 0 0 (cons 47079385 0 (cons 0 0 (cons 132381211 0 (cons 0 0 (cons 0 141050132 nil)))))) <|
  .cons 5 5 (cons 0 0 (cons 1025998967 0 (cons 0 0 (cons 4928716164 0 (cons 0 0 (cons 2104362906 0 nil)))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem pair4_1 : checkPair 1048576 16350464 0 4177920 0 104857600 64 10 [4, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] pair4 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pair4_2 : checkPair 1048576 26412288 0 5292032 0 117964800 64 10 [8, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] pair4 = true := by decide +kernel

theorem pair4_pos {κ : ℝ} (h₁ : (2 : ℝ) ≤ κ) (h₂ : κ ≤ (9/4 : ℝ)) {v₁ v₂ e : ℝ → ℝ} (hv₁ : IsReal2 v₁) (hv₂ : IsReal2 v₂) (he : IsReal1 e) (h0 : ∫ y in (-1 : ℝ)..1, v₂ y = 0) : 0 ≤ ∫ y in (-1 : ℝ)..1, pairDens κ v₁ v₂ e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 32) (H := 2) (d := 16) (L := 16) (qp₁ := 16350464) (qn₁ := 0) (bp₁ := 4177920) (bn₁ := 0) (k₁ := 104857600) (qp₂ := 26412288) (qn₂ := 0) (bp₂ := 5292032) (bn₂ := 0) (k₂ := 117964800)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact pair_nonneg pair4_1 pair4_2 (by norm_num) hs ht hst hq hb hk hv₁ hv₂ he h0

end ShearStability.Cert.PoiData
