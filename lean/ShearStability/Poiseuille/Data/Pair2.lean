-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for the pair, `3/2 ≤ κ ≤ 7/4`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def pair2 : Form :=
  .cons 0 0 (cons 0 0 (cons 115841751 0 (cons 0 0 (cons 0 19125572 (cons 0 0 (cons 26660618 0 nil)))))) <|
  .cons 0 1 (cons 0 0 (cons 0 93761651 (cons 0 0 (cons 142483161 0 (cons 0 0 (cons 0 90937272 nil)))))) <|
  .cons 0 2 (cons 21047943 0 (cons 0 0 (cons 45578382 0 (cons 0 0 (cons 0 1447793 nil))))) <|
  .cons 0 3 (cons 14780566 0 (cons 0 0 (cons 0 37456643 (cons 0 0 (cons 12318360 0 nil))))) <|
  .cons 0 4 (cons 1825136 0 (cons 0 0 (cons 18400864 0 (cons 0 0 (cons 0 18421869 nil))))) <|
  .cons 0 5 (cons 0 102785242 (cons 0 0 (cons 62571872 0 (cons 0 0 (cons 0 586870978 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 31335100 0 (cons 0 0 (cons 137130217 0 (cons 0 0 (cons 0 157303271 nil)))))) <|
  .cons 1 2 (cons 0 27940152 (cons 0 0 (cons 72793492 0 (cons 0 0 (cons 0 57643720 nil))))) <|
  .cons 1 3 (cons 4519290 0 (cons 0 0 (cons 85314883 0 (cons 0 0 (cons 0 84967209 nil))))) <|
  .cons 1 4 (cons 0 3760561 (cons 0 0 (cons 37960238 0 (cons 0 0 (cons 0 36511187 nil))))) <|
  .cons 1 5 (cons 194813493 0 (cons 0 0 (cons 235092200 0 (cons 0 0 (cons 0 331731334 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 13036113 0 (cons 0 0 (cons 0 1331864 (cons 0 0 (cons 393697 0 nil)))))) <|
  .cons 2 3 (cons 0 0 (cons 5934785 0 (cons 0 0 (cons 0 11778499 (cons 0 0 (cons 2364764 0 nil)))))) <|
  .cons 2 4 (cons 0 0 (cons 4030741 0 (cons 0 0 (cons 0 4645817 (cons 0 0 (cons 229795 0 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 19107794 0 (cons 0 0 (cons 0 192315995 (cons 0 0 (cons 42111973 0 nil)))))) <|
  .cons 3 3 (cons 0 0 (cons 10644633 0 (cons 0 0 (cons 0 6300906 (cons 0 0 (cons 0 2147123 nil)))))) <|
  .cons 3 4 (cons 0 0 (cons 1136870 0 (cons 0 0 (cons 2162624 0 (cons 0 0 (cons 0 4628073 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 18697479 0 (cons 0 0 (cons 206207561 0 (cons 0 0 (cons 0 196079532 nil)))))) <|
  .cons 4 4 (cons 0 0 (cons 1373050 0 (cons 0 0 (cons 0 727673 (cons 0 0 (cons 380100 0 nil)))))) <|
  .cons 4 5 (cons 0 0 (cons 38531534 0 (cons 0 0 (cons 98966789 0 (cons 0 0 (cons 0 119463368 nil)))))) <|
  .cons 5 5 (cons 0 0 (cons 827824227 0 (cons 0 0 (cons 3811919512 0 (cons 0 0 (cons 0 477894472 nil)))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem pair2_1 : checkPair 1048576 5061888 0 2342912 0 78643200 64 10 [4, 4, 4, 4, 4, 4, 6, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] pair2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pair2_2 : checkPair 1048576 9561344 0 3194880 0 91750400 64 10 [6, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] pair2 = true := by decide +kernel

theorem pair2_pos {κ : ℝ} (h₁ : (3/2 : ℝ) ≤ κ) (h₂ : κ ≤ (7/4 : ℝ)) {v₁ v₂ e : ℝ → ℝ} (hv₁ : IsReal2 v₁) (hv₂ : IsReal2 v₂) (he : IsReal1 e) (h0 : ∫ y in (-1 : ℝ)..1, v₂ y = 0) : 0 ≤ ∫ y in (-1 : ℝ)..1, pairDens κ v₁ v₂ e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 24) (H := 2) (d := 16) (L := 16) (qp₁ := 5061888) (qn₁ := 0) (bp₁ := 2342912) (bn₁ := 0) (k₁ := 78643200) (qp₂ := 9561344) (qn₂ := 0) (bp₂ := 3194880) (bn₂ := 0) (k₂ := 91750400)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact pair_nonneg pair2_1 pair2_2 (by norm_num) hs ht hst hq hb hk hv₁ hv₂ he h0

end ShearStability.Cert.PoiData
