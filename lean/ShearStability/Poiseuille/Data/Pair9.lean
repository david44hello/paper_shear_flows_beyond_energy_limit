-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for the pair, `4 ≤ κ ≤ 6`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def pair9 : Form :=
  .cons 0 0 (cons 0 0 (cons 171659866 0 (cons 0 0 (cons 0 85508267 (cons 0 0 (cons 25754254 0 nil)))))) <|
  .cons 0 1 (cons 0 0 (cons 0 126299300 (cons 0 0 (cons 136695420 0 (cons 0 0 (cons 0 37366500 nil)))))) <|
  .cons 0 2 (cons 1973835 0 (cons 0 0 (cons 132502235 0 (cons 0 0 (cons 0 76174780 nil))))) <|
  .cons 0 3 (cons 39737125 0 (cons 0 0 (cons 0 126578806 (cons 0 0 (cons 80570377 0 nil))))) <|
  .cons 0 4 (cons 3061820 0 (cons 0 0 (cons 17596450 0 (cons 0 0 (cons 0 18488953 nil))))) <|
  .cons 0 5 (cons 0 265307652 (cons 0 0 (cons 0 126092271 (cons 0 0 (cons 0 322432370 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 65789440 0 (cons 0 0 (cons 74901617 0 (cons 0 0 (cons 0 131384002 nil)))))) <|
  .cons 1 2 (cons 0 29511350 (cons 0 0 (cons 62956993 0 (cons 0 0 (cons 0 42085559 nil))))) <|
  .cons 1 3 (cons 0 15329353 (cons 0 0 (cons 131121892 0 (cons 0 0 (cons 0 111314691 nil))))) <|
  .cons 1 4 (cons 0 19392231 (cons 0 0 (cons 89541094 0 (cons 0 0 (cons 0 72187484 nil))))) <|
  .cons 1 5 (cons 203015864 0 (cons 0 0 (cons 815056537 0 (cons 0 0 (cons 0 744962003 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 21858355 0 (cons 0 0 (cons 0 12170845 (cons 0 0 (cons 1204291 0 nil)))))) <|
  .cons 2 3 (cons 0 0 (cons 952813 0 (cons 0 0 (cons 0 5430163 (cons 0 0 (cons 2277656 0 nil)))))) <|
  .cons 2 4 (cons 0 0 (cons 1174073 0 (cons 0 0 (cons 3490463 0 (cons 0 0 (cons 0 4810788 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 0 11758042 (cons 0 0 (cons 285455825 0 (cons 0 0 (cons 0 436289842 nil)))))) <|
  .cons 3 3 (cons 0 0 (cons 10697763 0 (cons 0 0 (cons 0 7521662 (cons 0 0 (cons 0 1018862 nil)))))) <|
  .cons 3 4 (cons 0 0 (cons 438184 0 (cons 0 0 (cons 5057359 0 (cons 0 0 (cons 0 6340808 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 0 46945099 (cons 0 0 (cons 86106401 0 (cons 0 0 (cons 63417006 0 nil)))))) <|
  .cons 4 4 (cons 0 0 (cons 2501896 0 (cons 0 0 (cons 0 7705518 (cons 0 0 (cons 6238784 0 nil)))))) <|
  .cons 4 5 (cons 0 0 (cons 29495521 0 (cons 0 0 (cons 94734209 0 (cons 0 0 (cons 0 58249134 nil)))))) <|
  .cons 5 5 (cons 0 0 (cons 686998285 0 (cons 0 0 (cons 3189368609 0 (cons 0 0 (cons 13031637799 0 nil)))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem pair9_1 : checkPair 1048576 131072000 0 15728640 0 209715200 64 10 [3, 3, 3, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] pair9 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pair9_2 : checkPair 1048576 1179648000 0 36700160 0 314572800 64 10 [11, 12, 9, 6, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1] pair9 = true := by decide +kernel

theorem pair9_pos {κ : ℝ} (h₁ : (4 : ℝ) ≤ κ) (h₂ : κ ≤ (6 : ℝ)) {v₁ v₂ e : ℝ → ℝ} (hv₁ : IsReal2 v₁) (hv₂ : IsReal2 v₂) (he : IsReal1 e) (h0 : ∫ y in (-1 : ℝ)..1, v₂ y = 0) : 0 ≤ ∫ y in (-1 : ℝ)..1, pairDens κ v₁ v₂ e y := by
  obtain ⟨s, t, hs, ht, hst, hq, hb, hk⟩ := ends_ok (κ := κ) (A := 64) (H := 16) (d := 16) (L := 16) (qp₁ := 131072000) (qn₁ := 0) (bp₁ := 15728640) (bn₁ := 0) (k₁ := 209715200) (qp₂ := 1179648000) (qn₂ := 0) (bp₂ := 36700160) (bn₂ := 0) (k₂ := 314572800)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact pair_nonneg pair9_1 pair9_2 (by norm_num) hs ht hst hq hb hk hv₁ hv₂ he h0

end ShearStability.Cert.PoiData
