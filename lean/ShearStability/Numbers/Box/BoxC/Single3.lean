-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxC.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 3
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxC

open Row

noncomputable def certA30 : Form :=
  .cons 0 0 (cons 0 0 (cons 1149678 0 (cons 0 0 (cons 0 380123 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 346991 (cons 0 0 (cons 346993 0 nil)))) <|
  .cons 0 3 (cons 1298708 0 (cons 0 0 (cons 4213964 0 (cons 0 0 (cons 0 2544478 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 1149678 0 (cons 0 0 (cons 0 380123 nil)))) <|
  .cons 1 2 (cons 0 1298708 (cons 0 0 (cons 0 4213964 (cons 0 0 (cons 2544478 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 346991 (cons 0 0 (cons 346993 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 6120267 0 (cons 0 0 (cons 0 2081489 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 6120267 0 (cons 0 0 (cons 0 2081489 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 686443 0 (cons 0 0 (cons 587782 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 686443 0 (cons 0 0 (cons 587782 0 nil)))) <|
  .nil

theorem checkA30 : check6 64 12 5625000 1 6 0 [18, 15, 9, 9, 9, 4]
    (cons 567523 0 (cons 0 0 (cons 0 2270092 (cons 0 0 (cons 3405138 0 (cons 0 0 (cons 0 2270092 (cons 0 0 (cons 567523 0 nil))))))))) (cons 10732707 0 (cons 0 0 (cons 0 21465414 (cons 0 0 (cons 10732707 0 nil))))) (cons 5107707 0 (cons 0 0 (cons 0 10215414 (cons 0 0 (cons 5107707 0 nil))))) nil (cons 8062650 0 (cons 0 0 (cons 0 11581650 (cons 0 0 (cons 0 26102700 (cons 0 0 (cons 71228700 0 (cons 0 0 (cons 0 62193150 (cons 0 0 (cons 24643350 0 (cons 0 0 (cons 0 4057200 nil)))))))))))))
    certA30 = true := by decide +kernel

theorem modeA30 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 3) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (833 / 25000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (2 / 3 * 3) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA30 (N := 31050000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA31 : Form :=
  .cons 0 0 (cons 0 0 (cons 6103188 0 (cons 0 0 (cons 0 2668199 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 3704113 (cons 0 0 (cons 3820276 0 nil)))) <|
  .cons 0 3 (cons 6785856 0 (cons 0 0 (cons 18617683 0 (cons 0 0 (cons 0 12351043 nil))))) <|
  .cons 0 4 (cons 3165836 0 (cons 0 0 (cons 21103164 0 (cons 0 0 (cons 0 13429261 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 1397053 (cons 0 0 (cons 1536428 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 6103188 0 (cons 0 0 (cons 0 2668199 nil)))) <|
  .cons 1 2 (cons 0 6785856 (cons 0 0 (cons 0 18617683 (cons 0 0 (cons 12351043 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 3704113 (cons 0 0 (cons 3820276 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 1397053 0 (cons 0 0 (cons 0 1536428 nil)))) <|
  .cons 1 5 (cons 3165836 0 (cons 0 0 (cons 21103164 0 (cons 0 0 (cons 0 13429261 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 25552722 0 (cons 0 0 (cons 0 3463697 nil)))) <|
  .cons 2 4 (cons 4182770 0 (cons 0 0 (cons 0 186775 (cons 0 0 (cons 0 3523539 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 41442013 (cons 0 0 (cons 21348106 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 25552722 0 (cons 0 0 (cons 0 3463697 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 41442013 0 (cons 0 0 (cons 0 21348106 nil)))) <|
  .cons 3 5 (cons 4182770 0 (cons 0 0 (cons 0 186775 (cons 0 0 (cons 0 3523539 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 21688537 0 (cons 0 0 (cons 0 3359244 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 21688537 0 (cons 0 0 (cons 0 3359244 nil)))) <|
  .nil

theorem checkA31 : check6 64 12 50625000 1 6 5 [13, 14, 11, 9, 9, 8]
    (cons 9013957 0 (cons 0 0 (cons 0 36055828 (cons 0 0 (cons 54083742 0 (cons 0 0 (cons 0 36055828 (cons 0 0 (cons 9013957 0 nil))))))))) (cons 131750613 0 (cons 0 0 (cons 0 263501226 (cons 0 0 (cons 131750613 0 nil))))) (cons 116281863 0 (cons 0 0 (cons 0 232563726 (cons 0 0 (cons 116281863 0 nil))))) (cons 84375000 0 (cons 0 0 (cons 0 168750000 (cons 0 0 (cons 84375000 0 nil))))) (cons 72563850 0 (cons 0 0 (cons 0 104234850 (cons 0 0 (cons 0 234924300 (cons 0 0 (cons 641058300 0 (cons 0 0 (cons 0 559738350 (cons 0 0 (cons 221790150 0 (cons 0 0 (cons 0 36514800 nil)))))))))))))
    certA31 = true := by decide +kernel

theorem modeA31 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 3) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (833 / 25000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (2 / 3 * 3) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA31 (N := 279450000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA40 : Form :=
  .cons 0 0 (cons 0 0 (cons 6181719 0 (cons 0 0 (cons 0 2140024 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 2548740 (cons 0 0 (cons 2548765 0 nil)))) <|
  .cons 0 3 (cons 9007463 0 (cons 0 0 (cons 29947251 0 (cons 0 0 (cons 0 18514723 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 6181719 0 (cons 0 0 (cons 0 2140024 nil)))) <|
  .cons 1 2 (cons 0 9007463 (cons 0 0 (cons 0 29947251 (cons 0 0 (cons 18514723 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 2548740 (cons 0 0 (cons 2548765 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 50622824 0 (cons 0 0 (cons 0 13268663 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 50622824 0 (cons 0 0 (cons 0 13268663 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 3770834 0 (cons 0 0 (cons 8335827 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 3770834 0 (cons 0 0 (cons 8335827 0 nil)))) <|
  .nil

theorem checkA40 : check6 64 12 50625000 1 8 0 [18, 15, 12, 10, 9]
    (cons 9482707 0 (cons 0 0 (cons 0 37930828 (cons 0 0 (cons 56896242 0 (cons 0 0 (cons 0 37930828 (cons 0 0 (cons 9482707 0 nil))))))))) (cons 175344363 0 (cons 0 0 (cons 0 350688726 (cons 0 0 (cons 175344363 0 nil))))) (cons 85344363 0 (cons 0 0 (cons 0 170688726 (cons 0 0 (cons 85344363 0 nil))))) nil (cons 72563850 0 (cons 0 0 (cons 0 104234850 (cons 0 0 (cons 0 234924300 (cons 0 0 (cons 641058300 0 (cons 0 0 (cons 0 559738350 (cons 0 0 (cons 221790150 0 (cons 0 0 (cons 0 36514800 nil)))))))))))))
    certA40 = true := by decide +kernel

theorem modeA40 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 4) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (833 / 25000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (2 / 3 * 4) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA40 (N := 279450000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA41 : Form :=
  .cons 0 0 (cons 0 0 (cons 3860460 0 (cons 0 0 (cons 0 1273263 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 2704258 (cons 0 0 (cons 2760409 0 nil)))) <|
  .cons 0 3 (cons 6365079 0 (cons 0 0 (cons 16085168 0 (cons 0 0 (cons 0 9486096 nil))))) <|
  .cons 0 4 (cons 2523854 0 (cons 0 0 (cons 13197834 0 (cons 0 0 (cons 0 7615278 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 862471 (cons 0 0 (cons 952288 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 3860460 0 (cons 0 0 (cons 0 1273263 nil)))) <|
  .cons 1 2 (cons 0 6365079 (cons 0 0 (cons 0 16085168 (cons 0 0 (cons 9486096 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 2704258 (cons 0 0 (cons 2760409 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 862471 0 (cons 0 0 (cons 0 952288 nil)))) <|
  .cons 1 5 (cons 2523854 0 (cons 0 0 (cons 13197834 0 (cons 0 0 (cons 0 7615278 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 25196923 0 (cons 0 0 (cons 1416455 0 nil)))) <|
  .cons 2 4 (cons 4351082 0 (cons 0 0 (cons 0 4109366 (cons 0 0 (cons 91379 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 32144205 (cons 0 0 (cons 12095919 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 25196923 0 (cons 0 0 (cons 1416455 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 32144205 0 (cons 0 0 (cons 0 12095919 nil)))) <|
  .cons 3 5 (cons 4351082 0 (cons 0 0 (cons 0 4109366 (cons 0 0 (cons 91379 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 11365215 0 (cons 0 0 (cons 5485965 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 11365215 0 (cons 0 0 (cons 5485965 0 nil)))) <|
  .nil

theorem checkA41 : check6 64 12 50625000 1 8 5 [18, 15, 12, 10, 6, 3]
    (cons 13388957 0 (cons 0 0 (cons 0 53555828 (cons 0 0 (cons 80333742 0 (cons 0 0 (cons 0 53555828 (cons 0 0 (cons 13388957 0 nil))))))))) (cons 210500613 0 (cons 0 0 (cons 0 421001226 (cons 0 0 (cons 210500613 0 nil))))) (cons 155656863 0 (cons 0 0 (cons 0 311313726 (cons 0 0 (cons 155656863 0 nil))))) (cons 112500000 0 (cons 0 0 (cons 0 225000000 (cons 0 0 (cons 112500000 0 nil))))) (cons 72563850 0 (cons 0 0 (cons 0 104234850 (cons 0 0 (cons 0 234924300 (cons 0 0 (cons 641058300 0 (cons 0 0 (cons 0 559738350 (cons 0 0 (cons 221790150 0 (cons 0 0 (cons 0 36514800 nil)))))))))))))
    certA41 = true := by decide +kernel

theorem modeA41 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 4) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (833 / 25000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (2 / 3 * 4) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA41 (N := 279450000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

end ShearStability.Cert.BoxC
