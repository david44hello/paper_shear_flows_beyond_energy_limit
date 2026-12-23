-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxC.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 1
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxC

open Row

noncomputable def certA01 : Form :=
  .cons 0 0 (cons 0 0 (cons 23710919 0 (cons 0 0 (cons 0 4680794 (cons 0 0 (cons 130335 0 nil)))))) <|
  .cons 0 2 (cons 0 0 (cons 5641525 0 (cons 0 0 (cons 0 66095767 (cons 0 0 (cons 64116915 0 nil)))))) <|
  .cons 0 4 (cons 9517469 0 (cons 0 0 (cons 81187660 0 (cons 0 0 (cons 0 36254258 (cons 0 0 (cons 0 8844430 nil))))))) <|
  .cons 1 1 (cons 0 0 (cons 23710919 0 (cons 0 0 (cons 0 4680794 (cons 0 0 (cons 130335 0 nil)))))) <|
  .cons 1 3 (cons 0 0 (cons 5641525 0 (cons 0 0 (cons 0 66095767 (cons 0 0 (cons 64116915 0 nil)))))) <|
  .cons 1 5 (cons 9517469 0 (cons 0 0 (cons 81187660 0 (cons 0 0 (cons 0 36254258 (cons 0 0 (cons 0 8844430 nil))))))) <|
  .cons 2 2 (cons 0 0 (cons 44221005 0 (cons 0 0 (cons 0 107880707 (cons 0 0 (cons 83922644 0 nil)))))) <|
  .cons 2 4 (cons 0 15266027 (cons 0 0 (cons 106183032 0 (cons 0 0 (cons 0 155068818 (cons 0 0 (cons 74768610 0 nil))))))) <|
  .cons 3 3 (cons 0 0 (cons 44221005 0 (cons 0 0 (cons 0 107880707 (cons 0 0 (cons 83922644 0 nil)))))) <|
  .cons 3 5 (cons 0 15266027 (cons 0 0 (cons 106183032 0 (cons 0 0 (cons 0 155068818 (cons 0 0 (cons 74768610 0 nil))))))) <|
  .cons 4 4 (cons 0 0 (cons 40115991 0 (cons 0 0 (cons 55385005 0 (cons 0 0 (cons 0 45420209 nil)))))) <|
  .cons 5 5 (cons 0 0 (cons 40115991 0 (cons 0 0 (cons 55385005 0 (cons 0 0 (cons 0 45420209 nil)))))) <|
  .nil

theorem checkA01 : check6 256 12 50625000 1 0 5 [12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 3]
    (cons 3388957 0 (cons 0 0 (cons 0 13555828 (cons 0 0 (cons 20333742 0 (cons 0 0 (cons 0 13555828 (cons 0 0 (cons 3388957 0 nil))))))))) (cons 30500613 0 (cons 0 0 (cons 0 61001226 (cons 0 0 (cons 30500613 0 nil))))) (cons 65656863 0 (cons 0 0 (cons 0 131313726 (cons 0 0 (cons 65656863 0 nil))))) nil (cons 72563850 0 (cons 0 0 (cons 0 104234850 (cons 0 0 (cons 0 234924300 (cons 0 0 (cons 641058300 0 (cons 0 0 (cons 0 559738350 (cons 0 0 (cons 221790150 0 (cons 0 0 (cons 0 36514800 nil)))))))))))))
    certA01 = true := by decide +kernel

theorem modeA01 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 0) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (833 / 25000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (2 / 3 * 0) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA01 (N := 279450000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA02 : Form :=
  .cons 0 0 (cons 0 0 (cons 3538414 0 (cons 0 0 (cons 0 1165534 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 3829886 (cons 0 0 (cons 3991819 0 nil)))) <|
  .cons 0 4 (cons 6195182 0 (cons 0 0 (cons 20210169 0 (cons 0 0 (cons 0 11581535 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 3538414 0 (cons 0 0 (cons 0 1165534 nil)))) <|
  .cons 1 3 (cons 0 0 (cons 0 3829886 (cons 0 0 (cons 3991819 0 nil)))) <|
  .cons 1 5 (cons 6195182 0 (cons 0 0 (cons 20210169 0 (cons 0 0 (cons 0 11581535 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 1196874 0 (cons 0 0 (cons 9568875 0 nil)))) <|
  .cons 2 4 (cons 7653472 0 (cons 0 0 (cons 0 4216700 (cons 0 0 (cons 0 2897000 nil))))) <|
  .cons 3 3 (cons 0 0 (cons 1196874 0 (cons 0 0 (cons 9568875 0 nil)))) <|
  .cons 3 5 (cons 7653472 0 (cons 0 0 (cons 0 4216700 (cons 0 0 (cons 0 2897000 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 35640025 0 (cons 0 0 (cons 0 1927914 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 35640025 0 (cons 0 0 (cons 0 1927914 nil)))) <|
  .nil

theorem checkA02 : check6 64 12 50625000 1 0 10 [18, 11, 12, 9, 7, 7]
    (cons 15107707 0 (cons 0 0 (cons 0 60430828 (cons 0 0 (cons 90646242 0 (cons 0 0 (cons 0 60430828 (cons 0 0 (cons 15107707 0 nil))))))))) (cons 135969363 0 (cons 0 0 (cons 0 271938726 (cons 0 0 (cons 135969363 0 nil))))) (cons 276594363 0 (cons 0 0 (cons 0 553188726 (cons 0 0 (cons 276594363 0 nil))))) nil (cons 72563850 0 (cons 0 0 (cons 0 104234850 (cons 0 0 (cons 0 234924300 (cons 0 0 (cons 641058300 0 (cons 0 0 (cons 0 559738350 (cons 0 0 (cons 221790150 0 (cons 0 0 (cons 0 36514800 nil)))))))))))))
    certA02 = true := by decide +kernel

theorem modeA02 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 0) (5 / 3 * 2) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (833 / 25000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (2 / 3 * 0) (5 / 3 * 2) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA02 (N := 279450000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA10 : Form :=
  .cons 0 0 (cons 0 0 (cons 53420946 0 (cons 0 0 (cons 13231189 0 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 6940733 (cons 0 0 (cons 6940874 0 nil)))) <|
  .cons 0 3 (cons 32491586 0 (cons 0 0 (cons 81939674 0 (cons 0 0 (cons 0 25987869 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 53420946 0 (cons 0 0 (cons 13231189 0 nil)))) <|
  .cons 1 2 (cons 0 32491586 (cons 0 0 (cons 0 81939674 (cons 0 0 (cons 25987869 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 6940733 (cons 0 0 (cons 6940874 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 49037373 0 (cons 0 0 (cons 0 10716026 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 49037373 0 (cons 0 0 (cons 0 10716026 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 10292446 0 (cons 0 0 (cons 0 65586 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 10292446 0 (cons 0 0 (cons 0 65586 nil)))) <|
  .nil

theorem checkA10 : check6 64 12 50625000 1 2 0 [18, 15, 12, 10, 9]
    (cons 107707 0 (cons 0 0 (cons 0 430828 (cons 0 0 (cons 646242 0 (cons 0 0 (cons 0 430828 (cons 0 0 (cons 107707 0 nil))))))))) (cons 6594363 0 (cons 0 0 (cons 0 13188726 (cons 0 0 (cons 6594363 0 nil))))) (cons 969363 0 (cons 0 0 (cons 0 1938726 (cons 0 0 (cons 969363 0 nil))))) nil (cons 72563850 0 (cons 0 0 (cons 0 104234850 (cons 0 0 (cons 0 234924300 (cons 0 0 (cons 641058300 0 (cons 0 0 (cons 0 559738350 (cons 0 0 (cons 221790150 0 (cons 0 0 (cons 0 36514800 nil)))))))))))))
    certA10 = true := by decide +kernel

theorem modeA10 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 1) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (833 / 25000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (2 / 3 * 1) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA10 (N := 279450000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA11 : Form :=
  .cons 0 0 (cons 0 0 (cons 18519194 0 (cons 0 0 (cons 0 10996926 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 5708954 (cons 0 0 (cons 4984063 0 nil)))) <|
  .cons 0 3 (cons 4360889 0 (cons 0 0 (cons 5573088 0 (cons 0 0 (cons 0 1479957 nil))))) <|
  .cons 0 4 (cons 4416416 0 (cons 0 0 (cons 30329193 0 (cons 0 0 (cons 0 14836819 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 5084979 0 (cons 0 0 (cons 0 5889822 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 18519194 0 (cons 0 0 (cons 0 10996926 nil)))) <|
  .cons 1 2 (cons 0 4360889 (cons 0 0 (cons 0 5573088 (cons 0 0 (cons 1479957 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 5708954 (cons 0 0 (cons 4984063 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 0 5084979 (cons 0 0 (cons 5889822 0 nil)))) <|
  .cons 1 5 (cons 4416416 0 (cons 0 0 (cons 30329193 0 (cons 0 0 (cons 0 14836819 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 30183127 0 (cons 0 0 (cons 0 13735111 nil)))) <|
  .cons 2 4 (cons 0 20138609 (cons 0 0 (cons 64452762 0 (cons 0 0 (cons 0 41925670 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 4022775 0 (cons 0 0 (cons 0 20173772 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 30183127 0 (cons 0 0 (cons 0 13735111 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 0 4022775 (cons 0 0 (cons 20173772 0 nil)))) <|
  .cons 3 5 (cons 0 20138609 (cons 0 0 (cons 64452762 0 (cons 0 0 (cons 0 41925670 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 26082025 0 (cons 0 0 (cons 8896844 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 26082025 0 (cons 0 0 (cons 8896844 0 nil)))) <|
  .nil

theorem checkA11 : check6 64 12 50625000 1 2 5 [9, 6, 6, 6, 6, 6, 4, 4, 6, 6, 5]
    (cons 4013957 0 (cons 0 0 (cons 0 16055828 (cons 0 0 (cons 24083742 0 (cons 0 0 (cons 0 16055828 (cons 0 0 (cons 4013957 0 nil))))))))) (cons 41750613 0 (cons 0 0 (cons 0 83501226 (cons 0 0 (cons 41750613 0 nil))))) (cons 71281863 0 (cons 0 0 (cons 0 142563726 (cons 0 0 (cons 71281863 0 nil))))) (cons 28125000 0 (cons 0 0 (cons 0 56250000 (cons 0 0 (cons 28125000 0 nil))))) (cons 72563850 0 (cons 0 0 (cons 0 104234850 (cons 0 0 (cons 0 234924300 (cons 0 0 (cons 641058300 0 (cons 0 0 (cons 0 559738350 (cons 0 0 (cons 221790150 0 (cons 0 0 (cons 0 36514800 nil)))))))))))))
    certA11 = true := by decide +kernel

theorem modeA11 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 1) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (833 / 25000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (2 / 3 * 1) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA11 (N := 279450000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

end ShearStability.Cert.BoxC
