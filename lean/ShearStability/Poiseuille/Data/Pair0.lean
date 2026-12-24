-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for the pair, `0 ≤ κ ≤ 1`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def pair0 : Form :=
  .cons 0 0 (cons 0 0 (cons 81521735 0 (cons 0 0 (cons 17342179 0 (cons 0 0 (cons 10311631 0 nil)))))) <|
  .cons 0 1 (cons 0 0 (cons 0 82737268 (cons 0 0 (cons 157671743 0 (cons 0 0 (cons 0 100656713 nil)))))) <|
  .cons 0 2 (cons 16640719 0 (cons 0 0 (cons 41844464 0 (cons 0 0 (cons 0 1699738 nil))))) <|
  .cons 0 3 (cons 1460723 0 (cons 0 0 (cons 0 11210172 (cons 0 0 (cons 2665106 0 nil))))) <|
  .cons 0 4 (cons 1574835 0 (cons 0 0 (cons 824849 0 (cons 0 0 (cons 0 2864848 nil))))) <|
  .cons 0 5 (cons 0 79117980 (cons 0 0 (cons 0 146629856 (cons 0 0 (cons 0 69951919 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 122202697 0 (cons 0 0 (cons 0 195144426 (cons 0 0 (cons 119719710 0 nil)))))) <|
  .cons 1 2 (cons 0 14421139 (cons 0 0 (cons 24443923 0 (cons 0 0 (cons 0 16118939 nil))))) <|
  .cons 1 3 (cons 27463513 0 (cons 0 0 (cons 0 30462363 (cons 0 0 (cons 27066264 0 nil))))) <|
  .cons 1 4 (cons 0 4931440 (cons 0 0 (cons 19287261 0 (cons 0 0 (cons 0 15207914 nil))))) <|
  .cons 1 5 (cons 227722062 0 (cons 0 0 (cons 312895834 0 (cons 0 0 (cons 0 535347465 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 12078444 0 (cons 0 0 (cons 0 2404104 (cons 0 0 (cons 1071353 0 nil)))))) <|
  .cons 2 3 (cons 0 0 (cons 2450467 0 (cons 0 0 (cons 0 10429792 (cons 0 0 (cons 6360900 0 nil)))))) <|
  .cons 2 4 (cons 0 0 (cons 1457119 0 (cons 0 0 (cons 0 2121847 (cons 0 0 (cons 561351 0 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 23413576 0 (cons 0 0 (cons 0 311378693 (cons 0 0 (cons 255337810 0 nil)))))) <|
  .cons 3 3 (cons 0 0 (cons 2591227 0 (cons 0 0 (cons 4589687 0 (cons 0 0 (cons 0 2554815 nil)))))) <|
  .cons 3 4 (cons 0 0 (cons 0 2020696 (cons 0 0 (cons 6599000 0 (cons 0 0 (cons 0 4972857 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 33186552 0 (cons 0 0 (cons 122013657 0 (cons 0 0 (cons 0 130046153 nil)))))) <|
  .cons 4 4 (cons 0 0 (cons 1431451 0 (cons 0 0 (cons 927094 0 (cons 0 0 (cons 0 831783 nil)))))) <|
  .cons 4 5 (cons 0 0 (cons 0 20759919 (cons 0 0 (cons 147440252 0 (cons 0 0 (cons 0 101313722 nil)))))) <|
  .cons 5 5 (cons 0 0 (cons 658186955 0 (cons 0 0 (cons 2893978284 0 (cons 0 0 (cons 2080733642 0 nil)))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem pair0_1 : checkPair 1048576 0 196608 0 262144 0 32 10 [4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] pair0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pair0_2 : checkPair 1048576 327680 0 786432 0 52428800 32 10 [4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] pair0 = true := by decide +kernel

theorem pair0_pos {κ : ℝ} (h₁ : (0 : ℝ) ≤ κ) (h₂ : κ ≤ (1 : ℝ)) {v₁ v₂ e : ℝ → ℝ} (hv₁ : IsReal2 v₁) (hv₂ : IsReal2 v₂) (he : IsReal1 e) (h0 : ∫ y in (-1 : ℝ)..1, v₂ y = 0) : 0 ≤ ∫ y in (-1 : ℝ)..1, pairDens κ v₁ v₂ e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 0) (H := 8) (d := 16) (L := 16) (qp₁ := 0) (qn₁ := 196608) (bp₁ := 0) (bn₁ := 262144) (k₁ := 0) (qp₂ := 327680) (qn₂ := 0) (bp₂ := 786432) (bn₂ := 0) (k₂ := 52428800)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact pair_nonneg pair0_1 pair0_2 (by norm_num) hs ht hst hq hb hk hv₁ hv₂ he h0

end ShearStability.Cert.PoiData
