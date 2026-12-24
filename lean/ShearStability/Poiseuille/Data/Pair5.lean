-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for the pair, `9/4 ≤ κ ≤ 5/2`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def pair5 : Form :=
  .cons 0 0 (cons 0 0 (cons 134109865 0 (cons 0 0 (cons 0 87870809 (cons 0 0 (cons 102943216 0 nil)))))) <|
  .cons 0 1 (cons 0 0 (cons 0 96591186 (cons 0 0 (cons 7992783 0 (cons 0 0 (cons 40124225 0 nil)))))) <|
  .cons 0 2 (cons 20332633 0 (cons 0 0 (cons 43532569 0 (cons 0 0 (cons 11897727 0 nil))))) <|
  .cons 0 3 (cons 20893604 0 (cons 0 0 (cons 0 90373247 (cons 0 0 (cons 57546167 0 nil))))) <|
  .cons 0 4 (cons 3111173 0 (cons 0 0 (cons 23518305 0 (cons 0 0 (cons 0 26168521 nil))))) <|
  .cons 0 5 (cons 0 152881441 (cons 0 0 (cons 56129016 0 (cons 0 0 (cons 0 817372684 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 73989007 0 (cons 0 0 (cons 74407973 0 (cons 0 0 (cons 0 135527728 nil)))))) <|
  .cons 1 2 (cons 0 32135621 (cons 0 0 (cons 48148312 0 (cons 0 0 (cons 0 30158509 nil))))) <|
  .cons 1 3 (cons 6230092 0 (cons 0 0 (cons 95619412 0 (cons 0 0 (cons 0 96193489 nil))))) <|
  .cons 1 4 (cons 0 4389190 (cons 0 0 (cons 52716196 0 (cons 0 0 (cons 0 50824544 nil))))) <|
  .cons 1 5 (cons 259346775 0 (cons 0 0 (cons 797509997 0 (cons 0 0 (cons 0 951610908 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 15324432 0 (cons 0 0 (cons 0 2752955 (cons 0 0 (cons 810690 0 nil)))))) <|
  .cons 2 3 (cons 0 0 (cons 0 4122784 (cons 0 0 (cons 0 778745 (cons 0 0 (cons 1179389 0 nil)))))) <|
  .cons 2 4 (cons 0 0 (cons 3997900 0 (cons 0 0 (cons 0 2006723 (cons 0 0 (cons 0 2579686 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 0 47648945 (cons 0 0 (cons 0 46527791 (cons 0 0 (cons 0 93386895 nil)))))) <|
  .cons 3 3 (cons 0 0 (cons 11341105 0 (cons 0 0 (cons 0 5341004 (cons 0 0 (cons 0 3561265 nil)))))) <|
  .cons 3 4 (cons 0 0 (cons 3549643 0 (cons 0 0 (cons 100543 0 (cons 0 0 (cons 0 4903060 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 63472111 0 (cons 0 0 (cons 230709455 0 (cons 0 0 (cons 0 250132225 nil)))))) <|
  .cons 4 4 (cons 0 0 (cons 1617688 0 (cons 0 0 (cons 0 1815912 (cons 0 0 (cons 1347571 0 nil)))))) <|
  .cons 4 5 (cons 0 0 (cons 70956261 0 (cons 0 0 (cons 138500461 0 (cons 0 0 (cons 0 159801960 nil)))))) <|
  .cons 5 5 (cons 0 0 (cons 1248848807 0 (cons 0 0 (cons 5726177122 0 (cons 0 0 (cons 2539428390 0 nil)))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem pair5_1 : checkPair 1048576 26338560 0 5292032 0 117964800 64 10 [3, 3, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] pair5 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pair5_2 : checkPair 1048576 40385792 0 6537216 0 131072000 64 10 [8, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] pair5 = true := by decide +kernel

theorem pair5_pos {κ : ℝ} (h₁ : (9/4 : ℝ) ≤ κ) (h₂ : κ ≤ (5/2 : ℝ)) {v₁ v₂ e : ℝ → ℝ} (hv₁ : IsReal2 v₁) (hv₂ : IsReal2 v₂) (he : IsReal1 e) (h0 : ∫ y in (-1 : ℝ)..1, v₂ y = 0) : 0 ≤ ∫ y in (-1 : ℝ)..1, pairDens κ v₁ v₂ e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 36) (H := 2) (d := 16) (L := 16) (qp₁ := 26338560) (qn₁ := 0) (bp₁ := 5292032) (bn₁ := 0) (k₁ := 117964800) (qp₂ := 40385792) (qn₂ := 0) (bp₂ := 6537216) (bn₂ := 0) (k₂ := 131072000)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact pair_nonneg pair5_1 pair5_2 (by norm_num) hs ht hst hq hb hk hv₁ hv₂ he h0

end ShearStability.Cert.PoiData
