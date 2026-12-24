-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for the pair, `6 ≤ κ ≤ 17/2`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def pair10 : Form :=
  .cons 0 0 (cons 0 0 (cons 88213535 0 (cons 0 0 (cons 0 53883163 (cons 0 0 (cons 23822688 0 nil)))))) <|
  .cons 0 1 (cons 0 0 (cons 0 115015202 (cons 0 0 (cons 270206406 0 (cons 0 0 (cons 0 156225534 nil)))))) <|
  .cons 0 2 (cons 30837016 0 (cons 0 0 (cons 0 30702884 (cons 0 0 (cons 33220122 0 nil))))) <|
  .cons 0 3 (cons 4693964 0 (cons 0 0 (cons 0 17950579 (cons 0 0 (cons 12911919 0 nil))))) <|
  .cons 0 4 (cons 0 716745 (cons 0 0 (cons 12294312 0 (cons 0 0 (cons 0 11717148 nil))))) <|
  .cons 0 5 (cons 0 690928547 (cons 0 0 (cons 844186421 0 (cons 0 0 (cons 0 172249773 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 237787090 0 (cons 0 0 (cons 0 469485011 (cons 0 0 (cons 254520452 0 nil)))))) <|
  .cons 1 2 (cons 0 19301721 (cons 0 0 (cons 55895049 0 (cons 0 0 (cons 0 36991273 nil))))) <|
  .cons 1 3 (cons 40538344 0 (cons 0 0 (cons 0 76729411 (cons 0 0 (cons 51251406 0 nil))))) <|
  .cons 1 4 (cons 0 5864939 (cons 0 0 (cons 23722593 0 (cons 0 0 (cons 0 17918539 nil))))) <|
  .cons 1 5 (cons 787989797 0 (cons 0 0 (cons 1194200383 0 (cons 0 0 (cons 0 2185025905 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 2014757 0 (cons 0 0 (cons 212074 0 (cons 0 0 (cons 4697072 0 nil)))))) <|
  .cons 2 3 (cons 0 0 (cons 3133032 0 (cons 0 0 (cons 0 5023709 (cons 0 0 (cons 1758058 0 nil)))))) <|
  .cons 2 4 (cons 0 0 (cons 0 661003 (cons 0 0 (cons 3363248 0 (cons 0 0 (cons 0 2757268 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 13991080 0 (cons 0 0 (cons 0 21535089 (cons 0 0 (cons 4961736 0 nil)))))) <|
  .cons 3 3 (cons 0 0 (cons 3282508 0 (cons 0 0 (cons 0 5356669 (cons 0 0 (cons 5355218 0 nil)))))) <|
  .cons 3 4 (cons 0 0 (cons 0 2622912 (cons 0 0 (cons 5239102 0 (cons 0 0 (cons 0 2636499 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 102211241 0 (cons 0 0 (cons 84280860 0 (cons 0 0 (cons 0 254093336 nil)))))) <|
  .cons 4 4 (cons 0 0 (cons 734243 0 (cons 0 0 (cons 0 4148635 (cons 0 0 (cons 4259833 0 nil)))))) <|
  .cons 4 5 (cons 0 0 (cons 88608746 0 (cons 0 0 (cons 0 189602533 (cons 0 0 (cons 93231971 0 nil)))))) <|
  .cons 5 5 (cons 0 0 (cons 3819019324 0 (cons 0 0 (cons 3519763669 0 (cons 0 0 (cons 15725491384 0 nil)))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem pair10_1 : checkPair 1048576 899076096 0 36110336 0 314572800 64 10 [11, 9, 6, 6, 6, 4, 4, 3, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1] pair10 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pair10_2 : checkPair 1048576 4894969856 0 74121216 0 445644800 64 10 [15, 12, 9, 9, 6, 4, 3, 2, 1, 1, 1, 1] pair10 = true := by decide +kernel

theorem pair10_pos {κ : ℝ} (h₁ : (6 : ℝ) ≤ κ) (h₂ : κ ≤ (17/2 : ℝ)) {v₁ v₂ e : ℝ → ℝ} (hv₁ : IsReal2 v₁) (hv₂ : IsReal2 v₂) (he : IsReal1 e) (h0 : ∫ y in (-1 : ℝ)..1, v₂ y = 0) : 0 ≤ ∫ y in (-1 : ℝ)..1, pairDens κ v₁ v₂ e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 96) (H := 20) (d := 16) (L := 16) (qp₁ := 899076096) (qn₁ := 0) (bp₁ := 36110336) (bn₁ := 0) (k₁ := 314572800) (qp₂ := 4894969856) (qn₂ := 0) (bp₂ := 74121216) (bn₂ := 0) (k₂ := 445644800)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact pair_nonneg pair10_1 pair10_2 (by norm_num) hs ht hst hq hb hk hv₁ hv₂ he h0

end ShearStability.Cert.PoiData
