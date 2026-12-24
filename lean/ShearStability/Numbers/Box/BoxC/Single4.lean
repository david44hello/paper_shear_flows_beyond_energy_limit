-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxC.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 4
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxC

open Row

noncomputable def certA50 : Form :=
  .cons 0 0 (cons 0 0 (cons 3618420 0 (cons 0 0 (cons 0 808100 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 2191636 (cons 0 0 (cons 2191659 0 nil)))) <|
  .cons 0 3 (cons 8170196 0 (cons 0 0 (cons 20071495 0 (cons 0 0 (cons 0 10669904 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 3618420 0 (cons 0 0 (cons 0 808100 nil)))) <|
  .cons 1 2 (cons 0 8170196 (cons 0 0 (cons 0 20071495 (cons 0 0 (cons 10669904 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 2191636 (cons 0 0 (cons 2191659 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 39119786 0 (cons 0 0 (cons 689937 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 39119786 0 (cons 0 0 (cons 689937 0 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 1250003 0 (cons 0 0 (cons 11407539 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 1250003 0 (cons 0 0 (cons 11407539 0 nil)))) <|
  .nil

theorem checkA50 : check6 64 12 50625000 1 10 0 [18, 15, 12, 10, 6, 3]
    (cons 15107707 0 (cons 0 0 (cons 0 60430828 (cons 0 0 (cons 90646242 0 (cons 0 0 (cons 0 60430828 (cons 0 0 (cons 15107707 0 nil))))))))) (cons 276594363 0 (cons 0 0 (cons 0 553188726 (cons 0 0 (cons 276594363 0 nil))))) (cons 135969363 0 (cons 0 0 (cons 0 271938726 (cons 0 0 (cons 135969363 0 nil))))) nil (cons 72563850 0 (cons 0 0 (cons 0 104234850 (cons 0 0 (cons 0 234924300 (cons 0 0 (cons 641058300 0 (cons 0 0 (cons 0 559738350 (cons 0 0 (cons 221790150 0 (cons 0 0 (cons 0 36514800 nil)))))))))))))
    certA50 = true := by decide +kernel

theorem modeA50 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 5) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (833 / 25000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (2 / 3 * 5) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA50 (N := 279450000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certD20 : Form :=
  .cons 0 0 (cons 0 0 (cons 10744658982 0 (cons 0 0 (cons 0 3098815524 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 2708236527 (cons 0 0 (cons 2708375292 0 nil)))) <|
  .cons 0 3 (cons 9075266685 0 (cons 0 0 (cons 26118304902 0 (cons 0 0 (cons 0 15187778457 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 10744658982 0 (cons 0 0 (cons 0 3098815524 nil)))) <|
  .cons 1 2 (cons 0 9075266685 (cons 0 0 (cons 0 26118304902 (cons 0 0 (cons 15187778457 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 2708236527 (cons 0 0 (cons 2708375292 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 29596639313 0 (cons 0 0 (cons 0 11667866153 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 29596639313 0 (cons 0 0 (cons 0 11667866153 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 4402700208 0 (cons 0 0 (cons 1237981315 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 4402700208 0 (cons 0 0 (cons 1237981315 0 nil)))) <|
  .nil

theorem checkD20 : check6 64 14 25312500000 1 4 0 [13, 14, 11, 9, 9, 8]
    (cons 725586614 0 (cons 0 0 (cons 0 5257721831 (cons 0 0 (cons 16394198601 0 (cons 0 0 (cons 0 28184697797 (cons 0 0 (cons 28555710308 0 (cons 0 0 (cons 0 16872421581 (cons 0 0 (cons 5312735109 0 (cons 0 0 (cons 0 673389423 nil))))))))))))))) (cons 22493013750 0 (cons 0 0 (cons 0 44986027500 (cons 0 0 (cons 22493013750 0 nil))))) (cons 6530279526 0 (cons 0 0 (cons 0 34258937427 (cons 0 0 (cons 72499633029 0 (cons 0 0 (cons 0 74404076688 (cons 0 0 (cons 35693606367 0 (cons 0 0 (cons 0 6060504807 nil))))))))))) nil (cons 46575000000 0 (cons 0 0 (cons 0 139725000000 (cons 0 0 (cons 139725000000 0 (cons 0 0 (cons 0 46575000000 nil)))))))
    certD20 = true := by decide +kernel

theorem modeD20 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 2) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (1 / 20000) (fun _ => 1) (fun y => 2 * (1597 / 50000) * Roll.σ y) (2 / 3 * 2) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkD20 (N := 139725000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD21 : Form :=
  .cons 0 0 (cons 0 0 (cons 9172544302 0 (cons 0 0 (cons 0 2195381752 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 1689316621 (cons 0 0 (cons 208390865 0 nil)))) <|
  .cons 0 3 (cons 5703406789 0 (cons 0 0 (cons 13564048575 0 (cons 0 0 (cons 0 2816873700 nil))))) <|
  .cons 0 4 (cons 6373960287 0 (cons 0 0 (cons 25186361468 0 (cons 0 0 (cons 0 13853920661 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 2268317755 0 (cons 0 0 (cons 0 3934848552 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 9172544302 0 (cons 0 0 (cons 0 2195381752 nil)))) <|
  .cons 1 2 (cons 0 5703406789 (cons 0 0 (cons 0 13564048575 (cons 0 0 (cons 2816873700 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 1689316621 (cons 0 0 (cons 208390865 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 0 2268317755 (cons 0 0 (cons 3934848552 0 nil)))) <|
  .cons 1 5 (cons 6373960287 0 (cons 0 0 (cons 25186361468 0 (cons 0 0 (cons 0 13853920661 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 20408077988 0 (cons 0 0 (cons 0 2443084621 nil)))) <|
  .cons 2 4 (cons 4768820588 0 (cons 0 0 (cons 0 9685047331 (cons 0 0 (cons 2679423598 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 27461326252 (cons 0 0 (cons 5133617580 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 20408077988 0 (cons 0 0 (cons 0 2443084621 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 27461326252 0 (cons 0 0 (cons 0 5133617580 nil)))) <|
  .cons 3 5 (cons 4768820588 0 (cons 0 0 (cons 0 9685047331 (cons 0 0 (cons 2679423598 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 33949046980 0 (cons 0 0 (cons 0 13255409469 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 33949046980 0 (cons 0 0 (cons 0 13255409469 nil)))) <|
  .nil

theorem checkD21 : check6 64 14 25312500000 1 4 5 [6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5]
    (cons 2678711614 0 (cons 0 0 (cons 0 13070221831 (cons 0 0 (cons 28112948601 0 (cons 0 0 (cons 0 35997197797 (cons 0 0 (cons 30508835308 0 (cons 0 0 (cons 0 16872421581 (cons 0 0 (cons 5312735109 0 (cons 0 0 (cons 0 673389423 nil))))))))))))))) (cons 40071138750 0 (cons 0 0 (cons 0 80142277500 (cons 0 0 (cons 40071138750 0 nil))))) (cons 41686529526 0 (cons 0 0 (cons 0 104571437427 (cons 0 0 (cons 107655883029 0 (cons 0 0 (cons 0 74404076688 (cons 0 0 (cons 35693606367 0 (cons 0 0 (cons 0 6060504807 nil))))))))))) (cons 28125000000 0 (cons 0 0 (cons 0 56250000000 (cons 0 0 (cons 28125000000 0 nil))))) (cons 46575000000 0 (cons 0 0 (cons 0 139725000000 (cons 0 0 (cons 139725000000 0 (cons 0 0 (cons 0 46575000000 nil)))))))
    certD21 = true := by decide +kernel

theorem modeD21 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 2) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (1 / 20000) (fun _ => 1) (fun y => 2 * (1597 / 50000) * Roll.σ y) (2 / 3 * 2) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkD21 (N := 139725000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD30 : Form :=
  .cons 0 0 (cons 0 0 (cons 676418056 0 (cons 0 0 (cons 0 320842431 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 192094765 (cons 0 0 (cons 192097976 0 nil)))) <|
  .cons 0 3 (cons 684836623 0 (cons 0 0 (cons 2386349620 0 (cons 0 0 (cons 0 1703919141 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 676418056 0 (cons 0 0 (cons 0 320842431 nil)))) <|
  .cons 1 2 (cons 0 684836623 (cons 0 0 (cons 0 2386349620 (cons 0 0 (cons 1703919141 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 192094765 (cons 0 0 (cons 192097976 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 3555248669 0 (cons 0 0 (cons 0 1652681004 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 3555248669 0 (cons 0 0 (cons 0 1652681004 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 358371999 0 (cons 0 0 (cons 289506227 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 358371999 0 (cons 0 0 (cons 289506227 0 nil)))) <|
  .nil

theorem checkD30 : check6 64 14 2812500000 1 6 0 [13, 14, 11, 9, 9, 8]
    (cons 254231846 0 (cons 0 0 (cons 0 1278635759 (cons 0 0 (cons 2863244289 0 (cons 0 0 (cons 0 3826077533 (cons 0 0 (cons 3346467812 0 (cons 0 0 (cons 0 1874713509 (cons 0 0 (cons 590303901 0 (cons 0 0 (cons 0 74821047 nil))))))))))))))) (cons 5624223750 0 (cons 0 0 (cons 0 11248447500 (cons 0 0 (cons 5624223750 0 nil))))) (cons 2288086614 0 (cons 0 0 (cons 0 6931548603 (cons 0 0 (cons 9618014781 0 (cons 0 0 (cons 0 8267119632 (cons 0 0 (cons 3965956263 0 (cons 0 0 (cons 0 673389423 nil))))))))))) nil (cons 5175000000 0 (cons 0 0 (cons 0 15525000000 (cons 0 0 (cons 15525000000 0 (cons 0 0 (cons 0 5175000000 nil)))))))
    certD30 = true := by decide +kernel

theorem modeD30 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 3) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (1 / 20000) (fun _ => 1) (fun y => 2 * (1597 / 50000) * Roll.σ y) (2 / 3 * 3) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkD30 (N := 15525000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

end ShearStability.Cert.BoxC
