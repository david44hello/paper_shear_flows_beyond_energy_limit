-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxD.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 1
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxD

open Row

noncomputable def certA01 : Form :=
  .cons 0 0 (cons 0 0 (cons 1820508864 0 (cons 0 0 (cons 0 1281815626 (cons 0 0 (cons 811228357 0 nil)))))) <|
  .cons 0 2 (cons 0 0 (cons 1309488516 0 (cons 0 0 (cons 0 10643210588 (cons 0 0 (cons 9708955226 0 nil)))))) <|
  .cons 0 4 (cons 1946722159 0 (cons 0 0 (cons 8823119651 0 (cons 0 0 (cons 0 4758048982 (cons 0 0 (cons 530295473 0 nil))))))) <|
  .cons 1 1 (cons 0 0 (cons 1820508864 0 (cons 0 0 (cons 0 1281815626 (cons 0 0 (cons 811228357 0 nil)))))) <|
  .cons 1 3 (cons 0 0 (cons 1309488516 0 (cons 0 0 (cons 0 10643210588 (cons 0 0 (cons 9708955226 0 nil)))))) <|
  .cons 1 5 (cons 1946722159 0 (cons 0 0 (cons 8823119651 0 (cons 0 0 (cons 0 4758048982 (cons 0 0 (cons 530295473 0 nil))))))) <|
  .cons 2 2 (cons 0 0 (cons 11258886419 0 (cons 0 0 (cons 0 23560556034 (cons 0 0 (cons 17234554928 0 nil)))))) <|
  .cons 2 4 (cons 0 1629515540 (cons 0 0 (cons 13018989922 0 (cons 0 0 (cons 0 24660240312 (cons 0 0 (cons 15986039947 0 nil))))))) <|
  .cons 3 3 (cons 0 0 (cons 11258886419 0 (cons 0 0 (cons 0 23560556034 (cons 0 0 (cons 17234554928 0 nil)))))) <|
  .cons 3 5 (cons 0 1629515540 (cons 0 0 (cons 13018989922 0 (cons 0 0 (cons 0 24660240312 (cons 0 0 (cons 15986039947 0 nil))))))) <|
  .cons 4 4 (cons 0 0 (cons 14607055268 0 (cons 0 0 (cons 5326564719 0 (cons 0 0 (cons 0 6165150206 nil)))))) <|
  .cons 5 5 (cons 0 0 (cons 14607055268 0 (cons 0 0 (cons 5326564719 0 (cons 0 0 (cons 0 6165150206 nil)))))) <|
  .nil

theorem checkA01 : check6 256 12 12960000000 1 0 10 [12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 7]
    (cons 223652401 0 (cons 0 0 (cons 0 894609604 (cons 0 0 (cons 1341914406 0 (cons 0 0 (cons 0 894609604 (cons 0 0 (cons 223652401 0 nil))))))))) (cons 8051486436 0 (cons 0 0 (cons 0 16102972872 (cons 0 0 (cons 8051486436 0 nil))))) (cons 17051486436 0 (cons 0 0 (cons 0 34102972872 (cons 0 0 (cons 17051486436 0 nil))))) nil (cons 9733705200 0 (cons 0 0 (cons 0 18085177800 (cons 0 0 (cons 0 16807483800 (cons 0 0 (cons 66556242000 0 (cons 0 0 (cons 0 63977623200 (cons 0 0 (cons 27540113400 0 (cons 0 0 (cons 0 4959775800 nil)))))))))))))
    certA01 = true := by decide +kernel

theorem modeA01 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 0) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 0) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA01 (N := 69692400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA02 : Form :=
  .cons 0 0 (cons 0 0 (cons 231115506 0 (cons 0 0 (cons 0 82567025 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 561046705 (cons 0 0 (cons 591035229 0 nil)))) <|
  .cons 0 4 (cons 789090172 0 (cons 0 0 (cons 2651537797 0 (cons 0 0 (cons 0 1586423110 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 231115506 0 (cons 0 0 (cons 0 82567025 nil)))) <|
  .cons 1 3 (cons 0 0 (cons 0 561046705 (cons 0 0 (cons 591035229 0 nil)))) <|
  .cons 1 5 (cons 789090172 0 (cons 0 0 (cons 2651537797 0 (cons 0 0 (cons 0 1586423110 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 416154381 0 (cons 0 0 (cons 2304443580 0 nil)))) <|
  .cons 2 4 (cons 2026002834 0 (cons 0 0 (cons 0 2135942863 (cons 0 0 (cons 309863531 0 nil))))) <|
  .cons 3 3 (cons 0 0 (cons 416154381 0 (cons 0 0 (cons 2304443580 0 nil)))) <|
  .cons 3 5 (cons 2026002834 0 (cons 0 0 (cons 0 2135942863 (cons 0 0 (cons 309863531 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 9410869172 0 (cons 0 0 (cons 0 942201684 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 9410869172 0 (cons 0 0 (cons 0 942201684 nil)))) <|
  .nil

theorem checkA02 : check6 64 12 12960000000 1 0 20 [18, 11, 9, 9, 6, 8, 3]
    (cons 973652401 0 (cons 0 0 (cons 0 3894609604 (cons 0 0 (cons 5841914406 0 (cons 0 0 (cons 0 3894609604 (cons 0 0 (cons 973652401 0 nil))))))))) (cons 35051486436 0 (cons 0 0 (cons 0 70102972872 (cons 0 0 (cons 35051486436 0 nil))))) (cons 71051486436 0 (cons 0 0 (cons 0 142102972872 (cons 0 0 (cons 71051486436 0 nil))))) nil (cons 9733705200 0 (cons 0 0 (cons 0 18085177800 (cons 0 0 (cons 0 16807483800 (cons 0 0 (cons 66556242000 0 (cons 0 0 (cons 0 63977623200 (cons 0 0 (cons 27540113400 0 (cons 0 0 (cons 0 4959775800 nil)))))))))))))
    certA02 = true := by decide +kernel

theorem modeA02 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 0) (5 / 3 * 2) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 0) (5 / 3 * 2) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA02 (N := 69692400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA10 : Form :=
  .cons 0 0 (cons 0 0 (cons 630035580 0 (cons 0 0 (cons 203643389 0 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 109179989 (cons 0 0 (cons 109182932 0 nil)))) <|
  .cons 0 3 (cons 602698310 0 (cons 0 0 (cons 1533384479 0 (cons 0 0 (cons 0 473362020 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 630035580 0 (cons 0 0 (cons 203643389 0 nil)))) <|
  .cons 1 2 (cons 0 602698310 (cons 0 0 (cons 0 1533384479 (cons 0 0 (cons 473362020 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 109179989 (cons 0 0 (cons 109182932 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 1378851860 0 (cons 0 0 (cons 0 299629044 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 1378851860 0 (cons 0 0 (cons 0 299629044 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 290394514 0 (cons 0 0 (cons 0 8270866 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 290394514 0 (cons 0 0 (cons 0 8270866 nil)))) <|
  .nil

theorem checkA10 : check6 64 12 1440000000 1 3 0 [18, 15, 12, 10, 9]
    (cons 0 427511 (cons 0 0 (cons 1710044 0 (cons 0 0 (cons 0 2565066 (cons 0 0 (cons 1710044 0 (cons 0 0 (cons 0 427511 nil))))))))) (cons 74609604 0 (cons 0 0 (cons 0 149219208 (cons 0 0 (cons 74609604 0 nil))))) (cons 0 15390396 (cons 0 0 (cons 30780792 0 (cons 0 0 (cons 0 15390396 nil))))) nil (cons 1081522800 0 (cons 0 0 (cons 0 2009464200 (cons 0 0 (cons 0 1867498200 (cons 0 0 (cons 7395138000 0 (cons 0 0 (cons 0 7108624800 (cons 0 0 (cons 3060012600 0 (cons 0 0 (cons 0 551086200 nil)))))))))))))
    certA10 = true := by decide +kernel

theorem modeA10 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 1) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 1) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA10 (N := 7743600000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA11 : Form :=
  .cons 0 0 (cons 0 0 (cons 1125070889 0 (cons 0 0 (cons 0 457484190 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 1983936325 (cons 0 0 (cons 2028476027 0 nil)))) <|
  .cons 0 3 (cons 433683137 0 (cons 0 0 (cons 1237502107 0 (cons 0 0 (cons 0 625700675 nil))))) <|
  .cons 0 4 (cons 573251383 0 (cons 0 0 (cons 5343969290 0 (cons 0 0 (cons 0 2623935956 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 61152166 (cons 0 0 (cons 18487523 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 1125070889 0 (cons 0 0 (cons 0 457484190 nil)))) <|
  .cons 1 2 (cons 0 433683137 (cons 0 0 (cons 0 1237502107 (cons 0 0 (cons 625700675 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 1983936325 (cons 0 0 (cons 2028476027 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 61152166 0 (cons 0 0 (cons 0 18487523 nil)))) <|
  .cons 1 5 (cons 573251383 0 (cons 0 0 (cons 5343969290 0 (cons 0 0 (cons 0 2623935956 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 6974233262 0 (cons 0 0 (cons 0 3000858554 nil)))) <|
  .cons 2 4 (cons 0 5866303795 (cons 0 0 (cons 16552895465 0 (cons 0 0 (cons 0 9156873575 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 1935756998 (cons 0 0 (cons 0 1696140905 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 6974233262 0 (cons 0 0 (cons 0 3000858554 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 1935756998 0 (cons 0 0 (cons 1696140905 0 nil)))) <|
  .cons 3 5 (cons 0 5866303795 (cons 0 0 (cons 16552895465 0 (cons 0 0 (cons 0 9156873575 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 8935470262 0 (cons 0 0 (cons 938620579 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 8935470262 0 (cons 0 0 (cons 938620579 0 nil)))) <|
  .nil

theorem checkA11 : check6 64 12 12960000000 1 3 10 [6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6]
    (cons 246152401 0 (cons 0 0 (cons 0 984609604 (cons 0 0 (cons 1476914406 0 (cons 0 0 (cons 0 984609604 (cons 0 0 (cons 246152401 0 nil))))))))) (cons 9671486436 0 (cons 0 0 (cons 0 19342972872 (cons 0 0 (cons 9671486436 0 nil))))) (cons 17861486436 0 (cons 0 0 (cons 0 35722972872 (cons 0 0 (cons 17861486436 0 nil))))) (cons 5400000000 0 (cons 0 0 (cons 0 10800000000 (cons 0 0 (cons 5400000000 0 nil))))) (cons 9733705200 0 (cons 0 0 (cons 0 18085177800 (cons 0 0 (cons 0 16807483800 (cons 0 0 (cons 66556242000 0 (cons 0 0 (cons 0 63977623200 (cons 0 0 (cons 27540113400 0 (cons 0 0 (cons 0 4959775800 nil)))))))))))))
    certA11 = true := by decide +kernel

theorem modeA11 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 1) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 1) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA11 (N := 69692400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

end ShearStability.Cert.BoxD
