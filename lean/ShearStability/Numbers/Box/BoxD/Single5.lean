-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxD.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 5
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxD

open Row

noncomputable def certA70 : Form :=
  .cons 0 0 (cons 0 0 (cons 22636946 0 (cons 0 0 (cons 0 4274795 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 30957304 (cons 0 0 (cons 30957654 0 nil)))) <|
  .cons 0 3 (cons 116188929 0 (cons 0 0 (cons 252127968 0 (cons 0 0 (cons 0 127771637 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 22636946 0 (cons 0 0 (cons 0 4274795 nil)))) <|
  .cons 1 2 (cons 0 116188929 (cons 0 0 (cons 0 252127968 (cons 0 0 (cons 127771637 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 30957304 (cons 0 0 (cons 30957654 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 1028376856 0 (cons 0 0 (cons 114309288 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 1028376856 0 (cons 0 0 (cons 114309288 0 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 14239176 0 (cons 0 0 (cons 347633479 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 14239176 0 (cons 0 0 (cons 347633479 0 nil)))) <|
  .nil

theorem checkA70 : check6 64 12 1440000000 1 21 0 [18, 15, 9, 9, 9, 4]
    (cons 119572489 0 (cons 0 0 (cons 0 478289956 (cons 0 0 (cons 717434934 0 (cons 0 0 (cons 0 478289956 (cons 0 0 (cons 119572489 0 nil))))))))) (cons 8714609604 0 (cons 0 0 (cons 0 17429219208 (cons 0 0 (cons 8714609604 0 nil))))) (cons 4304609604 0 (cons 0 0 (cons 0 8609219208 (cons 0 0 (cons 4304609604 0 nil))))) nil (cons 1081522800 0 (cons 0 0 (cons 0 2009464200 (cons 0 0 (cons 0 1867498200 (cons 0 0 (cons 7395138000 0 (cons 0 0 (cons 0 7108624800 (cons 0 0 (cons 3060012600 0 (cons 0 0 (cons 0 551086200 nil)))))))))))))
    certA70 = true := by decide +kernel

theorem modeA70 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 7) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 7) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA70 (N := 7743600000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certD20 : Form :=
  .cons 0 0 (cons 0 0 (cons 110933557559 0 (cons 0 0 (cons 0 11301722388 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 47114748866 (cons 0 0 (cons 47117059689 0 nil)))) <|
  .cons 0 3 (cons 163080925602 0 (cons 0 0 (cons 448290898687 0 (cons 0 0 (cons 0 217135738418 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 110933557559 0 (cons 0 0 (cons 0 11301722388 nil)))) <|
  .cons 1 2 (cons 0 163080925602 (cons 0 0 (cons 0 448290898687 (cons 0 0 (cons 217135738418 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 47114748866 (cons 0 0 (cons 47117059689 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 780705521107 0 (cons 0 0 (cons 0 259572226094 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 780705521107 0 (cons 0 0 (cons 0 259572226094 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 127184112630 0 (cons 0 0 (cons 22835305745 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 127184112630 0 (cons 0 0 (cons 22835305745 0 nil)))) <|
  .nil

theorem checkD20 : check6 64 14 720000000000 1 6 0 [13, 14, 11, 9, 9, 8]
    (cons 3414824852 0 (cons 0 0 (cons 0 20765396783 (cons 0 0 (cons 56815318893 0 (cons 0 0 (cons 0 89935400621 (cons 0 0 (cons 87377479394 0 (cons 0 0 (cons 0 50903593533 (cons 0 0 (cons 16028363637 0 (cons 0 0 (cons 0 2031595839 nil))))))))))))))) (cons 359806410000 0 (cons 0 0 (cons 0 719612820000 (cons 0 0 (cons 359806410000 0 nil))))) (cons 122933694672 0 (cons 0 0 (cons 0 501686894844 (cons 0 0 (cons 919043995788 0 (cons 0 0 (cons 0 897899535936 (cons 0 0 (cons 430746190524 0 (cons 0 0 (cons 0 73137450204 nil))))))))))) nil (cons 645300000000 0 (cons 0 0 (cons 0 1935900000000 (cons 0 0 (cons 1935900000000 0 (cons 0 0 (cons 0 645300000000 nil)))))))
    certD20 = true := by decide +kernel

theorem modeD20 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 2) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1 / 20000) (fun _ => 1) (fun y => 2 * (1391 / 100000) * Roll.σ y) (1 / 2 * 2) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkD20 (N := 3871800000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD21 : Form :=
  .cons 0 0 (cons 0 0 (cons 636215285041 0 (cons 0 0 (cons 0 144431869818 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 489815085197 (cons 0 0 (cons 468172026859 0 nil)))) <|
  .cons 0 3 (cons 629201350350 0 (cons 0 0 (cons 1593404184122 0 (cons 0 0 (cons 0 649653207374 nil))))) <|
  .cons 0 4 (cons 854109923817 0 (cons 0 0 (cons 2984616663999 0 (cons 0 0 (cons 0 1360124315704 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 55891831343 (cons 0 0 (cons 13194036014 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 636215285041 0 (cons 0 0 (cons 0 144431869818 nil)))) <|
  .cons 1 2 (cons 0 629201350350 (cons 0 0 (cons 0 1593404184122 (cons 0 0 (cons 649653207374 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 489815085197 (cons 0 0 (cons 468172026859 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 55891831343 0 (cons 0 0 (cons 0 13194036014 nil)))) <|
  .cons 1 5 (cons 854109923817 0 (cons 0 0 (cons 2984616663999 0 (cons 0 0 (cons 0 1360124315704 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 4694968838403 0 (cons 0 0 (cons 0 1353983710843 nil)))) <|
  .cons 2 4 (cons 363798335042 0 (cons 0 0 (cons 0 616611259981 (cons 0 0 (cons 805403061092 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 5637839810742 (cons 0 0 (cons 1214605132671 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 4694968838403 0 (cons 0 0 (cons 0 1353983710843 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 5637839810742 0 (cons 0 0 (cons 0 1214605132671 nil)))) <|
  .cons 3 5 (cons 363798335042 0 (cons 0 0 (cons 0 616611259981 (cons 0 0 (cons 805403061092 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 7695684537031 0 (cons 0 0 (cons 0 2007632319795 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 7695684537031 0 (cons 0 0 (cons 0 2007632319795 nil)))) <|
  .nil

theorem checkD21 : check6 64 14 6480000000000 1 6 10 [6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5]
    (cons 155733423668 0 (cons 0 0 (cons 0 686888571047 (cons 0 0 (cons 1261337870037 0 (cons 0 0 (cons 0 1309418605589 (cons 0 0 (cons 911397314546 0 (cons 0 0 (cons 0 458132341797 (cons 0 0 (cons 144255272733 0 (cons 0 0 (cons 0 18284362551 nil))))))))))))))) (cons 7738257690000 0 (cons 0 0 (cons 0 15476515380000 (cons 0 0 (cons 7738257690000 0 nil))))) (cons 10106403252048 0 (cons 0 0 (cons 0 22515182053596 (cons 0 0 (cons 17271395962092 0 (cons 0 0 (cons 0 8081095823424 (cons 0 0 (cons 3876715714716 0 (cons 0 0 (cons 0 658237051836 nil))))))))))) (cons 5400000000000 0 (cons 0 0 (cons 0 10800000000000 (cons 0 0 (cons 5400000000000 0 nil))))) (cons 5807700000000 0 (cons 0 0 (cons 0 17423100000000 (cons 0 0 (cons 17423100000000 0 (cons 0 0 (cons 0 5807700000000 nil)))))))
    certD21 = true := by decide +kernel

theorem modeD21 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 2) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1 / 20000) (fun _ => 1) (fun y => 2 * (1391 / 100000) * Roll.σ y) (1 / 2 * 2) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkD21 (N := 34846200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD30 : Form :=
  .cons 0 0 (cons 0 0 (cons 7079273045 0 (cons 0 0 (cons 0 2453598181 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 3616126265 (cons 0 0 (cons 3616229225 0 nil)))) <|
  .cons 0 3 (cons 12739340454 0 (cons 0 0 (cons 38765027319 0 (cons 0 0 (cons 0 24402055665 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 7079273045 0 (cons 0 0 (cons 0 2453598181 nil)))) <|
  .cons 1 2 (cons 0 12739340454 (cons 0 0 (cons 0 38765027319 (cons 0 0 (cons 24402055665 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 3616126265 (cons 0 0 (cons 3616229225 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 95321488776 0 (cons 0 0 (cons 0 40089849047 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 95321488776 0 (cons 0 0 (cons 0 40089849047 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 11819323664 0 (cons 0 0 (cons 5508898574 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 11819323664 0 (cons 0 0 (cons 5508898574 0 nil)))) <|
  .nil

theorem checkD30 : check6 64 14 80000000000 1 9 0 [13, 10, 11, 9, 9, 9, 3]
    (cons 1073869428 0 (cons 0 0 (cons 0 5085044087 (cons 0 0 (cons 10479479877 0 (cons 0 0 (cons 0 12770600069 (cons 0 0 (cons 10403053266 0 (cons 0 0 (cons 0 5655954837 (cons 0 0 (cons 1780929293 0 (cons 0 0 (cons 0 225732871 nil))))))))))))))) (cons 89978490000 0 (cons 0 0 (cons 0 179956980000 (cons 0 0 (cons 89978490000 0 nil))))) (cons 38659299408 0 (cons 0 0 (cons 0 105742988316 (cons 0 0 (cons 127115999532 0 (cons 0 0 (cons 0 99766615104 (cons 0 0 (cons 47860687836 0 (cons 0 0 (cons 0 8126383356 nil))))))))))) nil (cons 71700000000 0 (cons 0 0 (cons 0 215100000000 (cons 0 0 (cons 215100000000 0 (cons 0 0 (cons 0 71700000000 nil)))))))
    certD30 = true := by decide +kernel

theorem modeD30 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 3) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1 / 20000) (fun _ => 1) (fun y => 2 * (1391 / 100000) * Roll.σ y) (1 / 2 * 3) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkD30 (N := 430200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

end ShearStability.Cert.BoxD
