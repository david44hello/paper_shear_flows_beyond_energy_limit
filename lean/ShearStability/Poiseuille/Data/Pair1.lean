-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for the pair, `1 ≤ κ ≤ 3/2`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def pair1 : Form :=
  .cons 0 0 (cons 0 0 (cons 100846367 0 (cons 0 0 (cons 11918929 0 (cons 0 0 (cons 16380031 0 nil)))))) <|
  .cons 0 1 (cons 0 0 (cons 0 102609725 (cons 0 0 (cons 137084029 0 (cons 0 0 (cons 0 57941200 nil)))))) <|
  .cons 0 2 (cons 19825053 0 (cons 0 0 (cons 52074447 0 (cons 0 0 (cons 0 3973923 nil))))) <|
  .cons 0 3 (cons 6763934 0 (cons 0 0 (cons 0 27603522 (cons 0 0 (cons 16103471 0 nil))))) <|
  .cons 0 4 (cons 72518 0 (cons 0 0 (cons 19806906 0 (cons 0 0 (cons 0 17278483 nil))))) <|
  .cons 0 5 (cons 0 125141251 (cons 0 0 (cons 0 30424309 (cons 0 0 (cons 0 181732308 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 74954391 0 (cons 0 0 (cons 0 27759369 (cons 0 0 (cons 0 35976951 nil)))))) <|
  .cons 1 2 (cons 0 27917150 (cons 0 0 (cons 60062896 0 (cons 0 0 (cons 0 39707285 nil))))) <|
  .cons 1 3 (cons 19035309 0 (cons 0 0 (cons 18378515 0 (cons 0 0 (cons 0 32785902 nil))))) <|
  .cons 1 4 (cons 0 1795852 (cons 0 0 (cons 26638394 0 (cons 0 0 (cons 0 27174162 nil))))) <|
  .cons 1 5 (cons 273424503 0 (cons 0 0 (cons 90980561 0 (cons 0 0 (cons 0 427000643 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 14367671 0 (cons 0 0 (cons 0 3316347 (cons 0 0 (cons 1432643 0 nil)))))) <|
  .cons 2 3 (cons 0 0 (cons 4056109 0 (cons 0 0 (cons 0 10311006 (cons 0 0 (cons 4343406 0 nil)))))) <|
  .cons 2 4 (cons 0 0 (cons 4201762 0 (cons 0 0 (cons 0 5471492 (cons 0 0 (cons 1288726 0 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 3419709 0 (cons 0 0 (cons 0 236654314 (cons 0 0 (cons 162823027 0 nil)))))) <|
  .cons 3 3 (cons 0 0 (cons 7364230 0 (cons 0 0 (cons 0 4509345 (cons 0 0 (cons 0 761969 nil)))))) <|
  .cons 3 4 (cons 0 0 (cons 353440 0 (cons 0 0 (cons 2200477 0 (cons 0 0 (cons 0 3848761 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 64797152 0 (cons 0 0 (cons 38837789 0 (cons 0 0 (cons 0 137246750 nil)))))) <|
  .cons 4 4 (cons 0 0 (cons 2007634 0 (cons 0 0 (cons 0 2213665 (cons 0 0 (cons 1352347 0 nil)))))) <|
  .cons 4 5 (cons 0 0 (cons 44599549 0 (cons 0 0 (cons 103517607 0 (cons 0 0 (cons 0 181240089 nil)))))) <|
  .cons 5 5 (cons 0 0 (cons 1295244678 0 (cons 0 0 (cons 2612176585 0 (cons 0 0 (cons 760789880 0 nil)))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem pair1_1 : checkPair 1048576 512000 0 983040 0 52428800 64 10 [4, 4, 4, 4, 6, 6, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] pair1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pair1_2 : checkPair 1048576 4608000 0 2293760 0 78643200 64 10 [8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1] pair1 = true := by decide +kernel

theorem pair1_pos {κ : ℝ} (h₁ : (1 : ℝ) ≤ κ) (h₂ : κ ≤ (3/2 : ℝ)) {v₁ v₂ e : ℝ → ℝ} (hv₁ : IsReal2 v₁) (hv₂ : IsReal2 v₂) (he : IsReal1 e) (h0 : ∫ y in (-1 : ℝ)..1, v₂ y = 0) : 0 ≤ ∫ y in (-1 : ℝ)..1, pairDens κ v₁ v₂ e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 16) (H := 4) (d := 16) (L := 16) (qp₁ := 512000) (qn₁ := 0) (bp₁ := 983040) (bn₁ := 0) (k₁ := 52428800) (qp₂ := 4608000) (qn₂ := 0) (bp₂ := 2293760) (bn₂ := 0) (k₂ := 78643200)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact pair_nonneg pair1_1 pair1_2 (by norm_num) hs ht hst hq hb hk hv₁ hv₂ he h0

end ShearStability.Cert.PoiData
