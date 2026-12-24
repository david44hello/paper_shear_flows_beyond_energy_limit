-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxD.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 7
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxD

open Row

noncomputable def certD51 : Form :=
  .cons 0 0 (cons 0 0 (cons 158470191724 0 (cons 0 0 (cons 0 76022222194 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 257102144477 (cons 0 0 (cons 266963777406 0 nil)))) <|
  .cons 0 3 (cons 419380532971 0 (cons 0 0 (cons 1250249597500 0 (cons 0 0 (cons 0 898279958905 nil))))) <|
  .cons 0 4 (cons 158175948296 0 (cons 0 0 (cons 1084049360720 0 (cons 0 0 (cons 0 723754696887 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 128478252312 (cons 0 0 (cons 143267882663 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 158470191724 0 (cons 0 0 (cons 0 76022222194 nil)))) <|
  .cons 1 2 (cons 0 419380532971 (cons 0 0 (cons 0 1250249597500 (cons 0 0 (cons 898279958905 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 257102144477 (cons 0 0 (cons 266963777406 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 128478252312 0 (cons 0 0 (cons 0 143267882663 nil)))) <|
  .cons 1 5 (cons 158175948296 0 (cons 0 0 (cons 1084049360720 0 (cons 0 0 (cons 0 723754696887 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 3948980421810 0 (cons 0 0 (cons 0 853970968705 nil)))) <|
  .cons 2 4 (cons 650828241330 0 (cons 0 0 (cons 0 1425758074840 (cons 0 0 (cons 881754712352 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 5113536387126 (cons 0 0 (cons 2722982678012 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 3948980421810 0 (cons 0 0 (cons 0 853970968705 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 5113536387126 0 (cons 0 0 (cons 0 2722982678012 nil)))) <|
  .cons 3 5 (cons 650828241330 0 (cons 0 0 (cons 0 1425758074840 (cons 0 0 (cons 881754712352 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 1994611701496 0 (cons 0 0 (cons 127292344908 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 1994611701496 0 (cons 0 0 (cons 127292344908 0 nil)))) <|
  .nil

theorem checkD51 : check6 64 14 6480000000000 1 15 10 [13, 10, 11, 9, 9, 6, 6]
    (cons 391983423668 0 (cons 0 0 (cons 0 1631888571047 (cons 0 0 (cons 2678837870037 0 (cons 0 0 (cons 0 2254418605589 (cons 0 0 (cons 1147647314546 0 (cons 0 0 (cons 0 458132341797 (cons 0 0 (cons 144255272733 0 (cons 0 0 (cons 0 18284362551 nil))))))))))))))) (cons 24748257690000 0 (cons 0 0 (cons 0 49496515380000 (cons 0 0 (cons 24748257690000 0 nil))))) (cons 18611403252048 0 (cons 0 0 (cons 0 39525182053596 (cons 0 0 (cons 25776395962092 0 (cons 0 0 (cons 0 8081095823424 (cons 0 0 (cons 3876715714716 0 (cons 0 0 (cons 0 658237051836 nil))))))))))) (cons 13500000000000 0 (cons 0 0 (cons 0 27000000000000 (cons 0 0 (cons 13500000000000 0 nil))))) (cons 5807700000000 0 (cons 0 0 (cons 0 17423100000000 (cons 0 0 (cons 17423100000000 0 (cons 0 0 (cons 0 5807700000000 nil)))))))
    certD51 = true := by decide +kernel

theorem modeD51 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 5) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1 / 20000) (fun _ => 1) (fun y => 2 * (1391 / 100000) * Roll.σ y) (1 / 2 * 5) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkD51 (N := 34846200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD60 : Form :=
  .cons 0 0 (cons 0 0 (cons 2081730746 0 (cons 0 0 (cons 0 825485814 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 2305596662 (cons 0 0 (cons 2305633043 0 nil)))) <|
  .cons 0 3 (cons 6707114246 0 (cons 0 0 (cons 21787105484 0 (cons 0 0 (cons 0 14321574621 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 2081730746 0 (cons 0 0 (cons 0 825485814 nil)))) <|
  .cons 1 2 (cons 0 6707114246 (cons 0 0 (cons 0 21787105484 (cons 0 0 (cons 14321574621 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 2305596662 (cons 0 0 (cons 2305633043 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 79543083634 0 (cons 0 0 (cons 0 20797164358 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 79543083634 0 (cons 0 0 (cons 0 20797164358 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 3680966824 0 (cons 0 0 (cons 15855453626 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 3680966824 0 (cons 0 0 (cons 15855453626 0 nil)))) <|
  .nil

theorem checkD60 : check6 64 14 80000000000 1 18 0 [18, 11, 9, 9, 9, 6, 2]
    (cons 4823869428 0 (cons 0 0 (cons 0 20085044087 (cons 0 0 (cons 32979479877 0 (cons 0 0 (cons 0 27770600069 (cons 0 0 (cons 14153053266 0 (cons 0 0 (cons 0 5655954837 (cons 0 0 (cons 1780929293 0 (cons 0 0 (cons 0 225732871 nil))))))))))))))) (cons 359978490000 0 (cons 0 0 (cons 0 719956980000 (cons 0 0 (cons 359978490000 0 nil))))) (cons 173659299408 0 (cons 0 0 (cons 0 375742988316 (cons 0 0 (cons 262115999532 0 (cons 0 0 (cons 0 99766615104 (cons 0 0 (cons 47860687836 0 (cons 0 0 (cons 0 8126383356 nil))))))))))) nil (cons 71700000000 0 (cons 0 0 (cons 0 215100000000 (cons 0 0 (cons 215100000000 0 (cons 0 0 (cons 0 71700000000 nil)))))))
    certD60 = true := by decide +kernel

theorem modeD60 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 6) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1 / 20000) (fun _ => 1) (fun y => 2 * (1391 / 100000) * Roll.σ y) (1 / 2 * 6) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkD60 (N := 430200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

end ShearStability.Cert.BoxD
