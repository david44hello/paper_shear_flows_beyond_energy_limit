-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxA.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 2
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxA

open Row

noncomputable def certA12 : Form :=
  .cons 0 0 (cons 0 0 (cons 8760332939 0 (cons 0 0 (cons 0 1359065776 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 32147617036 (cons 0 0 (cons 29512862557 0 nil)))) <|
  .cons 0 3 (cons 59420400783 0 (cons 0 0 (cons 80619667039 0 (cons 0 0 (cons 0 28448915016 nil))))) <|
  .cons 0 4 (cons 128960913329 0 (cons 0 0 (cons 334813339072 0 (cons 0 0 (cons 0 139980585707 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 2974821055 0 (cons 0 0 (cons 0 3878203790 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 8760332939 0 (cons 0 0 (cons 0 1359065776 nil)))) <|
  .cons 1 2 (cons 0 59420400783 (cons 0 0 (cons 0 80619667039 (cons 0 0 (cons 28448915016 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 32147617036 (cons 0 0 (cons 29512862557 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 0 2974821055 (cons 0 0 (cons 3878203790 0 nil)))) <|
  .cons 1 5 (cons 128960913329 0 (cons 0 0 (cons 334813339072 0 (cons 0 0 (cons 0 139980585707 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 263026493298 0 (cons 0 0 (cons 1911528279848 0 nil)))) <|
  .cons 2 4 (cons 950406313706 0 (cons 0 0 (cons 1712771659717 0 (cons 0 0 (cons 0 2731890107930 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 2476773069938 (cons 0 0 (cons 67564154518 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 263026493298 0 (cons 0 0 (cons 1911528279848 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 2476773069938 0 (cons 0 0 (cons 0 67564154518 nil)))) <|
  .cons 3 5 (cons 950406313706 0 (cons 0 0 (cons 1712771659717 0 (cons 0 0 (cons 0 2731890107930 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 3866265954167 0 (cons 0 0 (cons 1386802080937 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 3866265954167 0 (cons 0 0 (cons 1386802080937 0 nil)))) <|
  .nil

theorem checkA12 : check6 64 12 7779240000000 1 24 70 [13, 7, 7, 7, 5, 5, 5, 5, 5, 3, 2]
    (cons 50872641889 0 (cons 0 0 (cons 0 203490567556 (cons 0 0 (cons 305235851334 0 (cons 0 0 (cons 0 203490567556 (cons 0 0 (cons 50872641889 0 nil))))))))) (cons 24974995073049 0 (cons 0 0 (cons 0 49949990146098 (cons 0 0 (cons 24974995073049 0 nil))))) (cons 44043835073049 0 (cons 0 0 (cons 0 88087670146098 (cons 0 0 (cons 44043835073049 0 nil))))) (cons 14817600000000 0 (cons 0 0 (cons 0 29635200000000 (cons 0 0 (cons 14817600000000 0 nil))))) (cons 1172787109200 0 (cons 0 0 (cons 2042267207400 0 (cons 0 0 (cons 0 18083838011400 (cons 0 0 (cons 31701199446000 0 (cons 0 0 (cons 0 24615048981600 (cons 0 0 (cons 9213792978600 0 (cons 0 0 (cons 0 1431159748200 nil)))))))))))))
    certA12 = true := by decide +kernel

theorem modeA12 {u v o : ℝ → ℂ} (h : IsMode (8 / 7 * 1) (5 / 3 * 2) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (50 / 1213) (7267 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (8 / 7 * 1) (5 / 3 * 2) u v o y :=
  h.energy_nonneg (d := 21) (by norm_num) checkA12 (N := 47181090600000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA20 : Form :=
  .cons 0 0 (cons 0 0 (cons 854837998 0 (cons 0 0 (cons 0 173077149 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 1954094160 (cons 0 0 (cons 1954065902 0 nil)))) <|
  .cons 0 3 (cons 8183006226 0 (cons 0 0 (cons 25004200018 0 (cons 0 0 (cons 0 12246574275 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 854837998 0 (cons 0 0 (cons 0 173077149 nil)))) <|
  .cons 1 2 (cons 0 8183006226 (cons 0 0 (cons 0 25004200018 (cons 0 0 (cons 12246574275 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 1954094160 (cons 0 0 (cons 1954065902 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 271203497456 0 (cons 0 0 (cons 0 46548073587 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 271203497456 0 (cons 0 0 (cons 0 46548073587 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 35378797776 0 (cons 0 0 (cons 33062907514 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 35378797776 0 (cons 0 0 (cons 33062907514 0 nil)))) <|
  .nil

theorem checkA20 : check6 64 12 288120000000 1 48 0 [9, 6, 6, 6, 9, 6, 4, 4, 6, 4, 4]
    (cons 709357107 0 (cons 0 0 (cons 0 2837428428 (cons 0 0 (cons 4256142642 0 (cons 0 0 (cons 0 2837428428 (cons 0 0 (cons 709357107 0 nil))))))))) (cons 689146484187 0 (cons 0 0 (cons 0 1378292968374 (cons 0 0 (cons 689146484187 0 nil))))) (cons 312826484187 0 (cons 0 0 (cons 0 625652968374 (cons 0 0 (cons 312826484187 0 nil))))) nil (cons 43436559600 0 (cons 0 0 (cons 75639526200 0 (cons 0 0 (cons 0 669771778200 (cons 0 0 (cons 1174118498000 0 (cons 0 0 (cons 0 911668480800 (cons 0 0 (cons 341251591800 0 (cons 0 0 (cons 0 53005916600 nil)))))))))))))
    certA20 = true := by decide +kernel

theorem modeA20 {u v o : ℝ → ℂ} (h : IsMode (8 / 7 * 2) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (50 / 1213) (7267 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (8 / 7 * 2) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 21) (by norm_num) checkA20 (N := 1747447800000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA21 : Form :=
  .cons 0 0 (cons 0 0 (cons 14042547826 0 (cons 0 0 (cons 0 3472583739 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 44558484049 (cons 0 0 (cons 43264406361 0 nil)))) <|
  .cons 0 3 (cons 141876604637 0 (cons 0 0 (cons 335981678248 0 (cons 0 0 (cons 0 155736836976 nil))))) <|
  .cons 0 4 (cons 60960243575 0 (cons 0 0 (cons 347989087647 0 (cons 0 0 (cons 0 176655778850 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 6836436115 0 (cons 0 0 (cons 0 8611208043 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 14042547826 0 (cons 0 0 (cons 0 3472583739 nil)))) <|
  .cons 1 2 (cons 0 141876604637 (cons 0 0 (cons 0 335981678248 (cons 0 0 (cons 155736836976 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 44558484049 (cons 0 0 (cons 43264406361 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 0 6836436115 (cons 0 0 (cons 8611208043 0 nil)))) <|
  .cons 1 5 (cons 60960243575 0 (cons 0 0 (cons 347989087647 0 (cons 0 0 (cons 0 176655778850 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 3233183055772 0 (cons 0 0 (cons 805913514552 0 nil)))) <|
  .cons 2 4 (cons 516728778414 0 (cons 0 0 (cons 1606857490363 0 (cons 0 0 (cons 0 2167081351417 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 4962379468422 (cons 0 0 (cons 1500962701587 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 3233183055772 0 (cons 0 0 (cons 805913514552 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 4962379468422 0 (cons 0 0 (cons 0 1500962701587 nil)))) <|
  .cons 3 5 (cons 516728778414 0 (cons 0 0 (cons 1606857490363 0 (cons 0 0 (cons 0 2167081351417 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 2350765351951 0 (cons 0 0 (cons 533301370321 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 2350765351951 0 (cons 0 0 (cons 533301370321 0 nil)))) <|
  .nil

theorem checkA21 : check6 64 12 7779240000000 1 48 35 [9, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 3, 2]
    (cons 31402641889 0 (cons 0 0 (cons 0 125610567556 (cons 0 0 (cons 188415851334 0 (cons 0 0 (cons 0 125610567556 (cons 0 0 (cons 31402641889 0 nil))))))))) (cons 24009205073049 0 (cons 0 0 (cons 0 48018410146098 (cons 0 0 (cons 24009205073049 0 nil))))) (cons 19250815073049 0 (cons 0 0 (cons 0 38501630146098 (cons 0 0 (cons 19250815073049 0 nil))))) (cons 14817600000000 0 (cons 0 0 (cons 0 29635200000000 (cons 0 0 (cons 14817600000000 0 nil))))) (cons 1172787109200 0 (cons 0 0 (cons 2042267207400 0 (cons 0 0 (cons 0 18083838011400 (cons 0 0 (cons 31701199446000 0 (cons 0 0 (cons 0 24615048981600 (cons 0 0 (cons 9213792978600 0 (cons 0 0 (cons 0 1431159748200 nil)))))))))))))
    certA21 = true := by decide +kernel

theorem modeA21 {u v o : ℝ → ℂ} (h : IsMode (8 / 7 * 2) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (50 / 1213) (7267 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (8 / 7 * 2) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 21) (by norm_num) checkA21 (N := 47181090600000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA22 : Form :=
  .cons 0 0 (cons 0 0 (cons 5751182780 0 (cons 0 0 (cons 188102377 0 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 29892984818 (cons 0 0 (cons 28967097469 0 nil)))) <|
  .cons 0 3 (cons 102175207502 0 (cons 0 0 (cons 87460291523 0 (cons 0 0 (cons 0 12259312210 nil))))) <|
  .cons 0 4 (cons 122205150192 0 (cons 0 0 (cons 184777163134 0 (cons 0 0 (cons 0 48844627048 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 2068690949 0 (cons 0 0 (cons 0 2703651808 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 5751182780 0 (cons 0 0 (cons 188102377 0 nil)))) <|
  .cons 1 2 (cons 0 102175207502 (cons 0 0 (cons 0 87460291523 (cons 0 0 (cons 12259312210 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 29892984818 (cons 0 0 (cons 28967097469 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 0 2068690949 (cons 0 0 (cons 2703651808 0 nil)))) <|
  .cons 1 5 (cons 122205150192 0 (cons 0 0 (cons 184777163134 0 (cons 0 0 (cons 0 48844627048 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 629754277932 0 (cons 0 0 (cons 2508795336321 0 nil)))) <|
  .cons 2 4 (cons 905133422753 0 (cons 0 0 (cons 621702337340 0 (cons 0 0 (cons 0 1558605036533 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 3077211181696 (cons 0 0 (cons 0 766346894293 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 629754277932 0 (cons 0 0 (cons 2508795336321 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 3077211181696 0 (cons 0 0 (cons 766346894293 0 nil)))) <|
  .cons 3 5 (cons 905133422753 0 (cons 0 0 (cons 621702337340 0 (cons 0 0 (cons 0 1558605036533 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 2060572131741 0 (cons 0 0 (cons 2553588769533 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 2060572131741 0 (cons 0 0 (cons 2553588769533 0 nil)))) <|
  .nil

theorem checkA22 : check6 64 12 7779240000000 1 48 70 [13, 10, 8, 6, 6, 4, 4, 4, 4, 3, 2]
    (cons 68152641889 0 (cons 0 0 (cons 0 272610567556 (cons 0 0 (cons 408915851334 0 (cons 0 0 (cons 0 272610567556 (cons 0 0 (cons 68152641889 0 nil))))))))) (cons 40215955073049 0 (cons 0 0 (cons 0 80431910146098 (cons 0 0 (cons 40215955073049 0 nil))))) (cons 51664315073049 0 (cons 0 0 (cons 0 103328630146098 (cons 0 0 (cons 51664315073049 0 nil))))) (cons 29635200000000 0 (cons 0 0 (cons 0 59270400000000 (cons 0 0 (cons 29635200000000 0 nil))))) (cons 1172787109200 0 (cons 0 0 (cons 2042267207400 0 (cons 0 0 (cons 0 18083838011400 (cons 0 0 (cons 31701199446000 0 (cons 0 0 (cons 0 24615048981600 (cons 0 0 (cons 9213792978600 0 (cons 0 0 (cons 0 1431159748200 nil)))))))))))))
    certA22 = true := by decide +kernel

theorem modeA22 {u v o : ℝ → ℂ} (h : IsMode (8 / 7 * 2) (5 / 3 * 2) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (50 / 1213) (7267 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (8 / 7 * 2) (5 / 3 * 2) u v o y :=
  h.energy_nonneg (d := 21) (by norm_num) checkA22 (N := 47181090600000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

end ShearStability.Cert.BoxA
