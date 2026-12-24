-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxB.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 1
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxB

open Row

noncomputable def certA01 : Form :=
  .cons 0 0 (cons 0 0 (cons 213273845 0 (cons 0 0 (cons 360316081 0 (cons 0 0 (cons 356989065 0 nil)))))) <|
  .cons 0 2 (cons 0 0 (cons 0 909415784 (cons 0 0 (cons 249740783 0 (cons 0 0 (cons 768300232 0 nil)))))) <|
  .cons 0 4 (cons 80416374 0 (cons 0 0 (cons 439103234 0 (cons 0 0 (cons 3302910747 0 (cons 0 0 (cons 0 1580884459 nil))))))) <|
  .cons 1 1 (cons 0 0 (cons 213273845 0 (cons 0 0 (cons 360316081 0 (cons 0 0 (cons 356989065 0 nil)))))) <|
  .cons 1 3 (cons 0 0 (cons 0 909415784 (cons 0 0 (cons 249740783 0 (cons 0 0 (cons 768300232 0 nil)))))) <|
  .cons 1 5 (cons 80416374 0 (cons 0 0 (cons 439103234 0 (cons 0 0 (cons 3302910747 0 (cons 0 0 (cons 0 1580884459 nil))))))) <|
  .cons 2 2 (cons 0 0 (cons 433491238 0 (cons 0 0 (cons 0 1917456656 (cons 0 0 (cons 2173088682 0 nil)))))) <|
  .cons 2 4 (cons 0 801352207 (cons 0 0 (cons 5715375067 0 (cons 0 0 (cons 0 8148772394 (cons 0 0 (cons 3539630579 0 nil))))))) <|
  .cons 3 3 (cons 0 0 (cons 433491238 0 (cons 0 0 (cons 0 1917456656 (cons 0 0 (cons 2173088682 0 nil)))))) <|
  .cons 3 5 (cons 0 801352207 (cons 0 0 (cons 5715375067 0 (cons 0 0 (cons 0 8148772394 (cons 0 0 (cons 3539630579 0 nil))))))) <|
  .cons 4 4 (cons 0 0 (cons 0 1449647578 (cons 0 0 (cons 6967841904 0 (cons 0 0 (cons 0 3431458066 nil)))))) <|
  .cons 5 5 (cons 0 0 (cons 0 1449647578 (cons 0 0 (cons 6967841904 0 (cons 0 0 (cons 0 3431458066 nil)))))) <|
  .nil

theorem checkA01 : check6 256 12 1620000000 1 0 5 [16, 13, 14, 11, 9, 9, 9, 13, 10, 11, 12, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 2]
    (cons 90431819 0 (cons 0 0 (cons 0 361727276 (cons 0 0 (cons 542590914 0 (cons 0 0 (cons 0 361727276 (cons 0 0 (cons 90431819 0 nil))))))))) (cons 813886371 0 (cons 0 0 (cons 0 1627772742 (cons 0 0 (cons 813886371 0 nil))))) (cons 1938886371 0 (cons 0 0 (cons 0 3877772742 (cons 0 0 (cons 1938886371 0 nil))))) nil (cons 1825480800 0 (cons 0 0 (cons 1972285200 0 (cons 0 0 (cons 0 23826992400 (cons 0 0 (cons 43313680800 0 (cons 0 0 (cons 0 34084152000 (cons 0 0 (cons 12720920400 0 (cons 0 0 (cons 0 1921222800 nil)))))))))))))
    certA01 = true := by decide +kernel

theorem modeA01 {u v o : ℝ → ℂ} (h : IsMode (1 * 0) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (6499 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 * 0) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA01 (N := 9574200000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA02 : Form :=
  .cons 0 0 (cons 0 0 (cons 105938242 0 (cons 0 0 (cons 0 24091860 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 60500128 (cons 0 0 (cons 56209526 0 nil)))) <|
  .cons 0 4 (cons 197106793 0 (cons 0 0 (cons 584454563 0 (cons 0 0 (cons 0 268390286 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 105938242 0 (cons 0 0 (cons 0 24091860 nil)))) <|
  .cons 1 3 (cons 0 0 (cons 0 60500128 (cons 0 0 (cons 56209526 0 nil)))) <|
  .cons 1 5 (cons 197106793 0 (cons 0 0 (cons 584454563 0 (cons 0 0 (cons 0 268390286 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 0 6040222 (cons 0 0 (cons 364317049 0 nil)))) <|
  .cons 2 4 (cons 194896686 0 (cons 0 0 (cons 446343365 0 (cons 0 0 (cons 0 655543032 nil))))) <|
  .cons 3 3 (cons 0 0 (cons 0 6040222 (cons 0 0 (cons 364317049 0 nil)))) <|
  .cons 3 5 (cons 194896686 0 (cons 0 0 (cons 446343365 0 (cons 0 0 (cons 0 655543032 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 972965777 0 (cons 0 0 (cons 176095125 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 972965777 0 (cons 0 0 (cons 176095125 0 nil)))) <|
  .nil

theorem checkA02 : check6 64 12 1620000000 1 0 10 [18, 11, 9, 9, 9, 6, 2]
    (cons 465431819 0 (cons 0 0 (cons 0 1861727276 (cons 0 0 (cons 2792590914 0 (cons 0 0 (cons 0 1861727276 (cons 0 0 (cons 465431819 0 nil))))))))) (cons 4188886371 0 (cons 0 0 (cons 0 8377772742 (cons 0 0 (cons 4188886371 0 nil))))) (cons 8688886371 0 (cons 0 0 (cons 0 17377772742 (cons 0 0 (cons 8688886371 0 nil))))) nil (cons 1825480800 0 (cons 0 0 (cons 1972285200 0 (cons 0 0 (cons 0 23826992400 (cons 0 0 (cons 43313680800 0 (cons 0 0 (cons 0 34084152000 (cons 0 0 (cons 12720920400 0 (cons 0 0 (cons 0 1921222800 nil)))))))))))))
    certA02 = true := by decide +kernel

theorem modeA02 {u v o : ℝ → ℂ} (h : IsMode (1 * 0) (5 / 3 * 2) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (6499 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 * 0) (5 / 3 * 2) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA02 (N := 9574200000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA10 : Form :=
  .cons 0 0 (cons 0 0 (cons 90415228 0 (cons 0 0 (cons 22276747 0 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 21086754 (cons 0 0 (cons 21086438 0 nil)))) <|
  .cons 0 3 (cons 78663566 0 (cons 0 0 (cons 185348985 0 (cons 0 0 (cons 0 40835204 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 90415228 0 (cons 0 0 (cons 22276747 0 nil)))) <|
  .cons 1 2 (cons 0 78663566 (cons 0 0 (cons 0 185348985 (cons 0 0 (cons 40835204 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 21086754 (cons 0 0 (cons 21086438 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 164426161 0 (cons 0 0 (cons 0 20247433 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 164426161 0 (cons 0 0 (cons 0 20247433 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 39111732 0 (cons 0 0 (cons 0 188617 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 39111732 0 (cons 0 0 (cons 0 188617 nil)))) <|
  .nil

theorem checkA10 : check6 64 12 180000000 1 3 0 [18, 11, 12, 12, 11]
    (cons 1159091 0 (cons 0 0 (cons 0 4636364 (cons 0 0 (cons 6954546 0 (cons 0 0 (cons 0 4636364 (cons 0 0 (cons 1159091 0 nil))))))))) (cons 55431819 0 (cons 0 0 (cons 0 110863638 (cons 0 0 (cons 55431819 0 nil))))) (cons 10431819 0 (cons 0 0 (cons 0 20863638 (cons 0 0 (cons 10431819 0 nil))))) nil (cons 202831200 0 (cons 0 0 (cons 219142800 0 (cons 0 0 (cons 0 2647443600 (cons 0 0 (cons 4812631200 0 (cons 0 0 (cons 0 3787128000 (cons 0 0 (cons 1413435600 0 (cons 0 0 (cons 0 213469200 nil)))))))))))))
    certA10 = true := by decide +kernel

theorem modeA10 {u v o : ℝ → ℂ} (h : IsMode (1 * 1) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (6499 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 * 1) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA10 (N := 1063800000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA11 : Form :=
  .cons 0 0 (cons 0 0 (cons 184215171 0 (cons 0 0 (cons 442735170 0 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 557786400 (cons 0 0 (cons 647821299 0 nil)))) <|
  .cons 0 3 (cons 63009853 0 (cons 0 0 (cons 248626939 0 (cons 0 0 (cons 711394572 0 nil))))) <|
  .cons 0 4 (cons 0 128970388 (cons 0 0 (cons 1256152030 0 (cons 0 0 (cons 587996527 0 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 177460544 0 (cons 0 0 (cons 0 163042623 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 184215171 0 (cons 0 0 (cons 442735170 0 nil)))) <|
  .cons 1 2 (cons 0 63009853 (cons 0 0 (cons 0 248626939 (cons 0 0 (cons 0 711394572 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 557786400 (cons 0 0 (cons 647821299 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 0 177460544 (cons 0 0 (cons 163042623 0 nil)))) <|
  .cons 1 5 (cons 0 128970388 (cons 0 0 (cons 1256152030 0 (cons 0 0 (cons 587996527 0 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 410893301 0 (cons 0 0 (cons 404243517 0 nil)))) <|
  .cons 2 4 (cons 0 926930930 (cons 0 0 (cons 2852868845 0 (cons 0 0 (cons 0 1711041271 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 616620512 0 (cons 0 0 (cons 0 2228039818 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 410893301 0 (cons 0 0 (cons 404243517 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 0 616620512 (cons 0 0 (cons 2228039818 0 nil)))) <|
  .cons 3 5 (cons 0 926930930 (cons 0 0 (cons 2852868845 0 (cons 0 0 (cons 0 1711041271 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 391974735 0 (cons 0 0 (cons 1371651095 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 391974735 0 (cons 0 0 (cons 1371651095 0 nil)))) <|
  .nil

theorem checkA11 : check6 64 12 1620000000 1 3 5 [9, 6, 6, 6, 6, 6, 6, 4, 4, 3, 3, 3, 2]
    (cons 135431819 0 (cons 0 0 (cons 0 541727276 (cons 0 0 (cons 812590914 0 (cons 0 0 (cons 0 541727276 (cons 0 0 (cons 135431819 0 nil))))))))) (cons 1623886371 0 (cons 0 0 (cons 0 3247772742 (cons 0 0 (cons 1623886371 0 nil))))) (cons 2343886371 0 (cons 0 0 (cons 0 4687772742 (cons 0 0 (cons 2343886371 0 nil))))) (cons 1350000000 0 (cons 0 0 (cons 0 2700000000 (cons 0 0 (cons 1350000000 0 nil))))) (cons 1825480800 0 (cons 0 0 (cons 1972285200 0 (cons 0 0 (cons 0 23826992400 (cons 0 0 (cons 43313680800 0 (cons 0 0 (cons 0 34084152000 (cons 0 0 (cons 12720920400 0 (cons 0 0 (cons 0 1921222800 nil)))))))))))))
    certA11 = true := by decide +kernel

theorem modeA11 {u v o : ℝ → ℂ} (h : IsMode (1 * 1) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (6499 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 * 1) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA11 (N := 9574200000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

end ShearStability.Cert.BoxB
