-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxB.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 2
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxB

open Row

noncomputable def certA12 : Form :=
  .cons 0 0 (cons 0 0 (cons 93601143 0 (cons 0 0 (cons 0 17743192 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 59931728 (cons 0 0 (cons 57461421 0 nil)))) <|
  .cons 0 3 (cons 77034069 0 (cons 0 0 (cons 109727132 0 (cons 0 0 (cons 0 43857542 nil))))) <|
  .cons 0 4 (cons 189099187 0 (cons 0 0 (cons 517568342 0 (cons 0 0 (cons 0 232474158 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 496649 0 (cons 0 0 (cons 0 1237810 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 93601143 0 (cons 0 0 (cons 0 17743192 nil)))) <|
  .cons 1 2 (cons 0 77034069 (cons 0 0 (cons 0 109727132 (cons 0 0 (cons 43857542 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 59931728 (cons 0 0 (cons 57461421 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 0 496649 (cons 0 0 (cons 1237810 0 nil)))) <|
  .cons 1 5 (cons 189099187 0 (cons 0 0 (cons 517568342 0 (cons 0 0 (cons 0 232474158 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 49341675 0 (cons 0 0 (cons 378634910 0 nil)))) <|
  .cons 2 4 (cons 207455227 0 (cons 0 0 (cons 269222626 0 (cons 0 0 (cons 0 485654938 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 480119484 (cons 0 0 (cons 39100219 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 49341675 0 (cons 0 0 (cons 378634910 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 480119484 0 (cons 0 0 (cons 0 39100219 nil)))) <|
  .cons 3 5 (cons 207455227 0 (cons 0 0 (cons 269222626 0 (cons 0 0 (cons 0 485654938 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 861514557 0 (cons 0 0 (cons 231431881 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 861514557 0 (cons 0 0 (cons 231431881 0 nil)))) <|
  .nil

theorem checkA12 : check6 64 12 1620000000 1 3 10 [18, 11, 9, 9, 9, 6, 2]
    (cons 510431819 0 (cons 0 0 (cons 0 2041727276 (cons 0 0 (cons 3062590914 0 (cons 0 0 (cons 0 2041727276 (cons 0 0 (cons 510431819 0 nil))))))))) (cons 4998886371 0 (cons 0 0 (cons 0 9997772742 (cons 0 0 (cons 4998886371 0 nil))))) (cons 9093886371 0 (cons 0 0 (cons 0 18187772742 (cons 0 0 (cons 9093886371 0 nil))))) (cons 2700000000 0 (cons 0 0 (cons 0 5400000000 (cons 0 0 (cons 2700000000 0 nil))))) (cons 1825480800 0 (cons 0 0 (cons 1972285200 0 (cons 0 0 (cons 0 23826992400 (cons 0 0 (cons 43313680800 0 (cons 0 0 (cons 0 34084152000 (cons 0 0 (cons 12720920400 0 (cons 0 0 (cons 0 1921222800 nil)))))))))))))
    certA12 = true := by decide +kernel

theorem modeA12 {u v o : ℝ → ℂ} (h : IsMode (1 * 1) (5 / 3 * 2) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (6499 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 * 1) (5 / 3 * 2) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA12 (N := 9574200000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA20 : Form :=
  .cons 0 0 (cons 0 0 (cons 32947485 0 (cons 0 0 (cons 0 6035048 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 10860864 (cons 0 0 (cons 10860718 0 nil)))) <|
  .cons 0 3 (cons 40603358 0 (cons 0 0 (cons 119264134 0 (cons 0 0 (cons 0 55795740 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 32947485 0 (cons 0 0 (cons 0 6035048 nil)))) <|
  .cons 1 2 (cons 0 40603358 (cons 0 0 (cons 0 119264134 (cons 0 0 (cons 55795740 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 10860864 (cons 0 0 (cons 10860718 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 172285926 0 (cons 0 0 (cons 0 33407352 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 172285926 0 (cons 0 0 (cons 0 33407352 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 25255799 0 (cons 0 0 (cons 16308167 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 25255799 0 (cons 0 0 (cons 16308167 0 nil)))) <|
  .nil

theorem checkA20 : check6 64 12 180000000 1 6 0 [13, 10, 11, 9, 9, 9, 3]
    (cons 16159091 0 (cons 0 0 (cons 0 64636364 (cons 0 0 (cons 96954546 0 (cons 0 0 (cons 0 64636364 (cons 0 0 (cons 16159091 0 nil))))))))) (cons 325431819 0 (cons 0 0 (cons 0 650863638 (cons 0 0 (cons 325431819 0 nil))))) (cons 145431819 0 (cons 0 0 (cons 0 290863638 (cons 0 0 (cons 145431819 0 nil))))) nil (cons 202831200 0 (cons 0 0 (cons 219142800 0 (cons 0 0 (cons 0 2647443600 (cons 0 0 (cons 4812631200 0 (cons 0 0 (cons 0 3787128000 (cons 0 0 (cons 1413435600 0 (cons 0 0 (cons 0 213469200 nil)))))))))))))
    certA20 = true := by decide +kernel

theorem modeA20 {u v o : ℝ → ℂ} (h : IsMode (1 * 2) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (6499 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 * 2) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA20 (N := 1063800000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA21 : Form :=
  .cons 0 0 (cons 0 0 (cons 170042181 0 (cons 0 0 (cons 0 44487514 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 90432726 (cons 0 0 (cons 88832867 0 nil)))) <|
  .cons 0 3 (cons 211228047 0 (cons 0 0 (cons 468222477 0 (cons 0 0 (cons 0 197910610 nil))))) <|
  .cons 0 4 (cons 91868856 0 (cons 0 0 (cons 602481388 0 (cons 0 0 (cons 0 298012135 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 13316824 0 (cons 0 0 (cons 0 15237490 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 170042181 0 (cons 0 0 (cons 0 44487514 nil)))) <|
  .cons 1 2 (cons 0 211228047 (cons 0 0 (cons 0 468222477 (cons 0 0 (cons 197910610 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 90432726 (cons 0 0 (cons 88832867 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 0 13316824 (cons 0 0 (cons 15237490 0 nil)))) <|
  .cons 1 5 (cons 91868856 0 (cons 0 0 (cons 602481388 0 (cons 0 0 (cons 0 298012135 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 583482120 0 (cons 0 0 (cons 196597058 0 nil)))) <|
  .cons 2 4 (cons 82167232 0 (cons 0 0 (cons 531495446 0 (cons 0 0 (cons 0 620170343 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 1025550044 (cons 0 0 (cons 283861655 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 583482120 0 (cons 0 0 (cons 196597058 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 1025550044 0 (cons 0 0 (cons 0 283861655 nil)))) <|
  .cons 3 5 (cons 82167232 0 (cons 0 0 (cons 531495446 0 (cons 0 0 (cons 0 620170343 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 583183429 0 (cons 0 0 (cons 50868293 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 583183429 0 (cons 0 0 (cons 50868293 0 nil)))) <|
  .nil

theorem checkA21 : check6 64 12 1620000000 1 6 5 [13, 10, 11, 9, 9, 9, 3]
    (cons 270431819 0 (cons 0 0 (cons 0 1081727276 (cons 0 0 (cons 1622590914 0 (cons 0 0 (cons 0 1081727276 (cons 0 0 (cons 270431819 0 nil))))))))) (cons 4053886371 0 (cons 0 0 (cons 0 8107772742 (cons 0 0 (cons 4053886371 0 nil))))) (cons 3558886371 0 (cons 0 0 (cons 0 7117772742 (cons 0 0 (cons 3558886371 0 nil))))) (cons 2700000000 0 (cons 0 0 (cons 0 5400000000 (cons 0 0 (cons 2700000000 0 nil))))) (cons 1825480800 0 (cons 0 0 (cons 1972285200 0 (cons 0 0 (cons 0 23826992400 (cons 0 0 (cons 43313680800 0 (cons 0 0 (cons 0 34084152000 (cons 0 0 (cons 12720920400 0 (cons 0 0 (cons 0 1921222800 nil)))))))))))))
    certA21 = true := by decide +kernel

theorem modeA21 {u v o : ℝ → ℂ} (h : IsMode (1 * 2) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (6499 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 * 2) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA21 (N := 9574200000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA22 : Form :=
  .cons 0 0 (cons 0 0 (cons 66790241 0 (cons 0 0 (cons 0 3099133 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 53278632 (cons 0 0 (cons 52466108 0 nil)))) <|
  .cons 0 3 (cons 134267229 0 (cons 0 0 (cons 141327390 0 (cons 0 0 (cons 0 37502154 nil))))) <|
  .cons 0 4 (cons 178412541 0 (cons 0 0 (cons 333534091 0 (cons 0 0 (cons 0 115935200 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 959016 (cons 0 0 (cons 471385 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 66790241 0 (cons 0 0 (cons 0 3099133 nil)))) <|
  .cons 1 2 (cons 0 134267229 (cons 0 0 (cons 0 141327390 (cons 0 0 (cons 37502154 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 53278632 (cons 0 0 (cons 52466108 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 959016 0 (cons 0 0 (cons 0 471385 nil)))) <|
  .cons 1 5 (cons 178412541 0 (cons 0 0 (cons 333534091 0 (cons 0 0 (cons 0 115935200 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 129504868 0 (cons 0 0 (cons 463726866 0 nil)))) <|
  .cons 2 4 (cons 202393049 0 (cons 0 0 (cons 80283583 0 (cons 0 0 (cons 0 286361601 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 661635369 (cons 0 0 (cons 0 75197039 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 129504868 0 (cons 0 0 (cons 463726866 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 661635369 0 (cons 0 0 (cons 75197039 0 nil)))) <|
  .cons 3 5 (cons 202393049 0 (cons 0 0 (cons 80283583 0 (cons 0 0 (cons 0 286361601 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 535942553 0 (cons 0 0 (cons 448432113 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 535942553 0 (cons 0 0 (cons 448432113 0 nil)))) <|
  .nil

theorem checkA22 : check6 64 12 1620000000 1 6 10 [18, 11, 12, 9, 7, 7]
    (cons 645431819 0 (cons 0 0 (cons 0 2581727276 (cons 0 0 (cons 3872590914 0 (cons 0 0 (cons 0 2581727276 (cons 0 0 (cons 645431819 0 nil))))))))) (cons 7428886371 0 (cons 0 0 (cons 0 14857772742 (cons 0 0 (cons 7428886371 0 nil))))) (cons 10308886371 0 (cons 0 0 (cons 0 20617772742 (cons 0 0 (cons 10308886371 0 nil))))) (cons 5400000000 0 (cons 0 0 (cons 0 10800000000 (cons 0 0 (cons 5400000000 0 nil))))) (cons 1825480800 0 (cons 0 0 (cons 1972285200 0 (cons 0 0 (cons 0 23826992400 (cons 0 0 (cons 43313680800 0 (cons 0 0 (cons 0 34084152000 (cons 0 0 (cons 12720920400 0 (cons 0 0 (cons 0 1921222800 nil)))))))))))))
    certA22 = true := by decide +kernel

theorem modeA22 {u v o : ℝ → ℂ} (h : IsMode (1 * 2) (5 / 3 * 2) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (6499 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 * 2) (5 / 3 * 2) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA22 (N := 9574200000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

end ShearStability.Cert.BoxB
