-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxD.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 6
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxD

open Row

noncomputable def certD31 : Form :=
  .cons 0 0 (cons 0 0 (cons 329718339891 0 (cons 0 0 (cons 0 83123613125 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 828036731454 (cons 0 0 (cons 735831100559 0 nil)))) <|
  .cons 0 3 (cons 437726497390 0 (cons 0 0 (cons 1299931515768 0 (cons 0 0 (cons 0 523517282441 nil))))) <|
  .cons 0 4 (cons 176442301296 0 (cons 0 0 (cons 2791528088397 0 (cons 0 0 (cons 0 1557930406366 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 40589656687 (cons 0 0 (cons 0 23071476536 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 329718339891 0 (cons 0 0 (cons 0 83123613125 nil)))) <|
  .cons 1 2 (cons 0 437726497390 (cons 0 0 (cons 0 1299931515768 (cons 0 0 (cons 523517282441 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 828036731454 (cons 0 0 (cons 735831100559 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 40589656687 0 (cons 0 0 (cons 23071476536 0 nil)))) <|
  .cons 1 5 (cons 176442301296 0 (cons 0 0 (cons 2791528088397 0 (cons 0 0 (cons 0 1557930406366 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 3758461666421 0 (cons 0 0 (cons 0 494417911136 nil)))) <|
  .cons 2 4 (cons 0 912725412831 (cons 0 0 (cons 0 478672333806 (cons 0 0 (cons 1058643096283 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 5828713833770 (cons 0 0 (cons 2359293074224 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 3758461666421 0 (cons 0 0 (cons 0 494417911136 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 5828713833770 0 (cons 0 0 (cons 0 2359293074224 nil)))) <|
  .cons 3 5 (cons 0 912725412831 (cons 0 0 (cons 0 478672333806 (cons 0 0 (cons 1058643096283 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 6369722202805 0 (cons 0 0 (cons 0 2541093609194 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 6369722202805 0 (cons 0 0 (cons 0 2541093609194 nil)))) <|
  .nil

theorem checkD31 : check6 64 14 6480000000000 1 9 10 [9, 9, 9, 9, 6, 6, 6, 7, 3]
    (cons 211983423668 0 (cons 0 0 (cons 0 911888571047 (cons 0 0 (cons 1598837870037 0 (cons 0 0 (cons 0 1534418605589 (cons 0 0 (cons 967647314546 0 (cons 0 0 (cons 0 458132341797 (cons 0 0 (cons 144255272733 0 (cons 0 0 (cons 0 18284362551 nil))))))))))))))) (cons 11788257690000 0 (cons 0 0 (cons 0 23576515380000 (cons 0 0 (cons 11788257690000 0 nil))))) (cons 12131403252048 0 (cons 0 0 (cons 0 26565182053596 (cons 0 0 (cons 19296395962092 0 (cons 0 0 (cons 0 8081095823424 (cons 0 0 (cons 3876715714716 0 (cons 0 0 (cons 0 658237051836 nil))))))))))) (cons 8100000000000 0 (cons 0 0 (cons 0 16200000000000 (cons 0 0 (cons 8100000000000 0 nil))))) (cons 5807700000000 0 (cons 0 0 (cons 0 17423100000000 (cons 0 0 (cons 17423100000000 0 (cons 0 0 (cons 0 5807700000000 nil)))))))
    certD31 = true := by decide +kernel

theorem modeD31 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 3) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1 / 20000) (fun _ => 1) (fun y => 2 * (1391 / 100000) * Roll.σ y) (1 / 2 * 3) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkD31 (N := 34846200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD40 : Form :=
  .cons 0 0 (cons 0 0 (cons 41982766276 0 (cons 0 0 (cons 0 19229660277 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 24554103007 (cons 0 0 (cons 24554542906 0 nil)))) <|
  .cons 0 3 (cons 86636540885 0 (cons 0 0 (cons 302622437616 0 (cons 0 0 (cons 0 214232341814 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 41982766276 0 (cons 0 0 (cons 0 19229660277 nil)))) <|
  .cons 1 2 (cons 0 86636540885 (cons 0 0 (cons 0 302622437616 (cons 0 0 (cons 214232341814 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 24554103007 (cons 0 0 (cons 24554542906 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 893708903108 0 (cons 0 0 (cons 0 407481028332 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 893708903108 0 (cons 0 0 (cons 0 407481028332 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 83341677868 0 (cons 0 0 (cons 79467198541 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 83341677868 0 (cons 0 0 (cons 79467198541 0 nil)))) <|
  .nil

theorem checkD40 : check6 64 14 720000000000 1 12 0 [13, 10, 11, 9, 6, 9, 6]
    (cons 18414824852 0 (cons 0 0 (cons 0 80765396783 (cons 0 0 (cons 146815318893 0 (cons 0 0 (cons 0 149935400621 (cons 0 0 (cons 102377479394 0 (cons 0 0 (cons 0 50903593533 (cons 0 0 (cons 16028363637 0 (cons 0 0 (cons 0 2031595839 nil))))))))))))))) (cons 1439806410000 0 (cons 0 0 (cons 0 2879612820000 (cons 0 0 (cons 1439806410000 0 nil))))) (cons 662933694672 0 (cons 0 0 (cons 0 1581686894844 (cons 0 0 (cons 1459043995788 0 (cons 0 0 (cons 0 897899535936 (cons 0 0 (cons 430746190524 0 (cons 0 0 (cons 0 73137450204 nil))))))))))) nil (cons 645300000000 0 (cons 0 0 (cons 0 1935900000000 (cons 0 0 (cons 1935900000000 0 (cons 0 0 (cons 0 645300000000 nil)))))))
    certD40 = true := by decide +kernel

theorem modeD40 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 4) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1 / 20000) (fun _ => 1) (fun y => 2 * (1391 / 100000) * Roll.σ y) (1 / 2 * 4) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkD40 (N := 3871800000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD41 : Form :=
  .cons 0 0 (cons 0 0 (cons 230875421731 0 (cons 0 0 (cons 0 134021756061 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 345552867437 (cons 0 0 (cons 365206716296 0 nil)))) <|
  .cons 0 3 (cons 461050164579 0 (cons 0 0 (cons 1430471348729 0 (cons 0 0 (cons 0 1164393471610 nil))))) <|
  .cons 0 4 (cons 211647749226 0 (cons 0 0 (cons 1543328500817 0 (cons 0 0 (cons 0 1143083610808 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 210754568518 (cons 0 0 (cons 234336527883 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 230875421731 0 (cons 0 0 (cons 0 134021756061 nil)))) <|
  .cons 1 2 (cons 0 461050164579 (cons 0 0 (cons 0 1430471348729 (cons 0 0 (cons 1164393471610 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 345552867437 (cons 0 0 (cons 365206716296 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 210754568518 0 (cons 0 0 (cons 0 234336527883 nil)))) <|
  .cons 1 5 (cons 211647749226 0 (cons 0 0 (cons 1543328500817 0 (cons 0 0 (cons 0 1143083610808 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 4255051232471 0 (cons 0 0 (cons 0 1663431632634 nil)))) <|
  .cons 2 4 (cons 651068014044 0 (cons 0 0 (cons 0 1646684807508 (cons 0 0 (cons 1155498251161 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 6627569590523 (cons 0 0 (cons 4392894754699 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 4255051232471 0 (cons 0 0 (cons 0 1663431632634 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 6627569590523 0 (cons 0 0 (cons 0 4392894754699 nil)))) <|
  .cons 3 5 (cons 651068014044 0 (cons 0 0 (cons 0 1646684807508 (cons 0 0 (cons 1155498251161 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 3400301194114 0 (cons 0 0 (cons 0 1194141984054 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 3400301194114 0 (cons 0 0 (cons 0 1194141984054 nil)))) <|
  .nil

theorem checkD41 : check6 64 14 6480000000000 1 12 10 [13, 10, 8, 9, 6, 6, 6, 6]
    (cons 290733423668 0 (cons 0 0 (cons 0 1226888571047 (cons 0 0 (cons 2071337870037 0 (cons 0 0 (cons 0 1849418605589 (cons 0 0 (cons 1046397314546 0 (cons 0 0 (cons 0 458132341797 (cons 0 0 (cons 144255272733 0 (cons 0 0 (cons 0 18284362551 nil))))))))))))))) (cons 17458257690000 0 (cons 0 0 (cons 0 34916515380000 (cons 0 0 (cons 17458257690000 0 nil))))) (cons 14966403252048 0 (cons 0 0 (cons 0 32235182053596 (cons 0 0 (cons 22131395962092 0 (cons 0 0 (cons 0 8081095823424 (cons 0 0 (cons 3876715714716 0 (cons 0 0 (cons 0 658237051836 nil))))))))))) (cons 10800000000000 0 (cons 0 0 (cons 0 21600000000000 (cons 0 0 (cons 10800000000000 0 nil))))) (cons 5807700000000 0 (cons 0 0 (cons 0 17423100000000 (cons 0 0 (cons 17423100000000 0 (cons 0 0 (cons 0 5807700000000 nil)))))))
    certD41 = true := by decide +kernel

theorem modeD41 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 4) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1 / 20000) (fun _ => 1) (fun y => 2 * (1391 / 100000) * Roll.σ y) (1 / 2 * 4) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkD41 (N := 34846200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD50 : Form :=
  .cons 0 0 (cons 0 0 (cons 28278425912 0 (cons 0 0 (cons 0 13189383040 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 22395958519 (cons 0 0 (cons 22396349138 0 nil)))) <|
  .cons 0 3 (cons 69244025975 0 (cons 0 0 (cons 254453793398 0 (cons 0 0 (cons 0 180534726307 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 28278425912 0 (cons 0 0 (cons 0 13189383040 nil)))) <|
  .cons 1 2 (cons 0 69244025975 (cons 0 0 (cons 0 254453793398 (cons 0 0 (cons 180534726307 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 22395958519 (cons 0 0 (cons 22396349138 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 843404527270 0 (cons 0 0 (cons 0 344248277691 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 843404527270 0 (cons 0 0 (cons 0 344248277691 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 58835683262 0 (cons 0 0 (cons 110761967104 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 58835683262 0 (cons 0 0 (cons 110761967104 0 nil)))) <|
  .nil

theorem checkD50 : check6 64 14 720000000000 1 15 0 [13, 10, 11, 9, 9, 9, 3]
    (cons 29664824852 0 (cons 0 0 (cons 0 125765396783 (cons 0 0 (cons 214315318893 0 (cons 0 0 (cons 0 194935400621 (cons 0 0 (cons 113627479394 0 (cons 0 0 (cons 0 50903593533 (cons 0 0 (cons 16028363637 0 (cons 0 0 (cons 0 2031595839 nil))))))))))))))) (cons 2249806410000 0 (cons 0 0 (cons 0 4499612820000 (cons 0 0 (cons 2249806410000 0 nil))))) (cons 1067933694672 0 (cons 0 0 (cons 0 2391686894844 (cons 0 0 (cons 1864043995788 0 (cons 0 0 (cons 0 897899535936 (cons 0 0 (cons 430746190524 0 (cons 0 0 (cons 0 73137450204 nil))))))))))) nil (cons 645300000000 0 (cons 0 0 (cons 0 1935900000000 (cons 0 0 (cons 1935900000000 0 (cons 0 0 (cons 0 645300000000 nil)))))))
    certD50 = true := by decide +kernel

theorem modeD50 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 5) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1 / 20000) (fun _ => 1) (fun y => 2 * (1391 / 100000) * Roll.σ y) (1 / 2 * 5) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkD50 (N := 3871800000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

end ShearStability.Cert.BoxD
