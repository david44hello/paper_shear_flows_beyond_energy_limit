-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxD.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 2
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxD

open Row

noncomputable def certA12 : Form :=
  .cons 0 0 (cons 0 0 (cons 222634756 0 (cons 0 0 (cons 0 76099243 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 542665734 (cons 0 0 (cons 570985954 0 nil)))) <|
  .cons 0 3 (cons 164382587 0 (cons 0 0 (cons 280849777 0 (cons 0 0 (cons 0 171400114 nil))))) <|
  .cons 0 4 (cons 777749207 0 (cons 0 0 (cons 2548767190 0 (cons 0 0 (cons 0 1498017855 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 39934267 (cons 0 0 (cons 44181977 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 222634756 0 (cons 0 0 (cons 0 76099243 nil)))) <|
  .cons 1 2 (cons 0 164382587 (cons 0 0 (cons 0 280849777 (cons 0 0 (cons 171400114 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 542665734 (cons 0 0 (cons 570985954 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 39934267 0 (cons 0 0 (cons 0 44181977 nil)))) <|
  .cons 1 5 (cons 777749207 0 (cons 0 0 (cons 2548767190 0 (cons 0 0 (cons 0 1498017855 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 538520720 0 (cons 0 0 (cons 2320365408 0 nil)))) <|
  .cons 2 4 (cons 2031047652 0 (cons 0 0 (cons 0 2218111252 (cons 0 0 (cons 380111402 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 2473215593 (cons 0 0 (cons 775377201 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 538520720 0 (cons 0 0 (cons 2320365408 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 2473215593 0 (cons 0 0 (cons 0 775377201 nil)))) <|
  .cons 3 5 (cons 2031047652 0 (cons 0 0 (cons 0 2218111252 (cons 0 0 (cons 380111402 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 8965913368 0 (cons 0 0 (cons 0 564842722 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 8965913368 0 (cons 0 0 (cons 0 564842722 nil)))) <|
  .nil

theorem checkA12 : check6 64 12 12960000000 1 3 20 [18, 11, 9, 9, 6, 6, 5]
    (cons 996152401 0 (cons 0 0 (cons 0 3984609604 (cons 0 0 (cons 5976914406 0 (cons 0 0 (cons 0 3984609604 (cons 0 0 (cons 996152401 0 nil))))))))) (cons 36671486436 0 (cons 0 0 (cons 0 73342972872 (cons 0 0 (cons 36671486436 0 nil))))) (cons 71861486436 0 (cons 0 0 (cons 0 143722972872 (cons 0 0 (cons 71861486436 0 nil))))) (cons 10800000000 0 (cons 0 0 (cons 0 21600000000 (cons 0 0 (cons 10800000000 0 nil))))) (cons 9733705200 0 (cons 0 0 (cons 0 18085177800 (cons 0 0 (cons 0 16807483800 (cons 0 0 (cons 66556242000 0 (cons 0 0 (cons 0 63977623200 (cons 0 0 (cons 27540113400 0 (cons 0 0 (cons 0 4959775800 nil)))))))))))))
    certA12 = true := by decide +kernel

theorem modeA12 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 1) (5 / 3 * 2) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 1) (5 / 3 * 2) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA12 (N := 69692400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA20 : Form :=
  .cons 0 0 (cons 0 0 (cons 203621703 0 (cons 0 0 (cons 938812 0 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 85853957 (cons 0 0 (cons 85855926 0 nil)))) <|
  .cons 0 3 (cons 317925549 0 (cons 0 0 (cons 833626377 0 (cons 0 0 (cons 0 341876312 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 203621703 0 (cons 0 0 (cons 938812 0 nil)))) <|
  .cons 1 2 (cons 0 317925549 (cons 0 0 (cons 0 833626377 (cons 0 0 (cons 341876312 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 85853957 (cons 0 0 (cons 85855926 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 1455821375 0 (cons 0 0 (cons 0 392350709 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 1455821375 0 (cons 0 0 (cons 0 392350709 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 259220658 0 (cons 0 0 (cons 36141752 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 259220658 0 (cons 0 0 (cons 36141752 0 nil)))) <|
  .nil

theorem checkA20 : check6 64 12 1440000000 1 6 0 [18, 15, 9, 9, 9, 4]
    (cons 7072489 0 (cons 0 0 (cons 0 28289956 (cons 0 0 (cons 42434934 0 (cons 0 0 (cons 0 28289956 (cons 0 0 (cons 7072489 0 nil))))))))) (cons 614609604 0 (cons 0 0 (cons 0 1229219208 (cons 0 0 (cons 614609604 0 nil))))) (cons 254609604 0 (cons 0 0 (cons 0 509219208 (cons 0 0 (cons 254609604 0 nil))))) nil (cons 1081522800 0 (cons 0 0 (cons 0 2009464200 (cons 0 0 (cons 0 1867498200 (cons 0 0 (cons 7395138000 0 (cons 0 0 (cons 0 7108624800 (cons 0 0 (cons 3060012600 0 (cons 0 0 (cons 0 551086200 nil)))))))))))))
    certA20 = true := by decide +kernel

theorem modeA20 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 2) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 2) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA20 (N := 7743600000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA21 : Form :=
  .cons 0 0 (cons 0 0 (cons 561482557 0 (cons 0 0 (cons 0 263484698 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 2581702663 (cons 0 0 (cons 2737444785 0 nil)))) <|
  .cons 0 3 (cons 263465807 0 (cons 0 0 (cons 1360602997 0 (cons 0 0 (cons 0 675115494 nil))))) <|
  .cons 0 4 (cons 0 633636973 (cons 0 0 (cons 3844747359 0 (cons 0 0 (cons 0 1717249262 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 336721486 (cons 0 0 (cons 326129353 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 561482557 0 (cons 0 0 (cons 0 263484698 nil)))) <|
  .cons 1 2 (cons 0 263465807 (cons 0 0 (cons 0 1360602997 (cons 0 0 (cons 675115494 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 2581702663 (cons 0 0 (cons 2737444785 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 336721486 0 (cons 0 0 (cons 0 326129353 nil)))) <|
  .cons 1 5 (cons 0 633636973 (cons 0 0 (cons 3844747359 0 (cons 0 0 (cons 0 1717249262 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 5763065480 0 (cons 0 0 (cons 0 2033457836 nil)))) <|
  .cons 2 4 (cons 0 8693487387 (cons 0 0 (cons 19133272509 0 (cons 0 0 (cons 0 8929750483 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 258280037 0 (cons 0 0 (cons 0 4243642524 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 5763065480 0 (cons 0 0 (cons 0 2033457836 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 0 258280037 (cons 0 0 (cons 4243642524 0 nil)))) <|
  .cons 3 5 (cons 0 8693487387 (cons 0 0 (cons 19133272509 0 (cons 0 0 (cons 0 8929750483 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 4189251437 0 (cons 0 0 (cons 2148312436 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 4189251437 0 (cons 0 0 (cons 2148312436 0 nil)))) <|
  .nil

theorem checkA21 : check6 64 12 12960000000 1 6 10 [13, 7, 7, 7, 7, 7, 7, 6, 3]
    (cons 313652401 0 (cons 0 0 (cons 0 1254609604 (cons 0 0 (cons 1881914406 0 (cons 0 0 (cons 0 1254609604 (cons 0 0 (cons 313652401 0 nil))))))))) (cons 14531486436 0 (cons 0 0 (cons 0 29062972872 (cons 0 0 (cons 14531486436 0 nil))))) (cons 20291486436 0 (cons 0 0 (cons 0 40582972872 (cons 0 0 (cons 20291486436 0 nil))))) (cons 10800000000 0 (cons 0 0 (cons 0 21600000000 (cons 0 0 (cons 10800000000 0 nil))))) (cons 9733705200 0 (cons 0 0 (cons 0 18085177800 (cons 0 0 (cons 0 16807483800 (cons 0 0 (cons 66556242000 0 (cons 0 0 (cons 0 63977623200 (cons 0 0 (cons 27540113400 0 (cons 0 0 (cons 0 4959775800 nil)))))))))))))
    certA21 = true := by decide +kernel

theorem modeA21 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 2) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 2) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA21 (N := 69692400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA22 : Form :=
  .cons 0 0 (cons 0 0 (cons 200025969 0 (cons 0 0 (cons 0 59222803 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 492688848 (cons 0 0 (cons 516500337 0 nil)))) <|
  .cons 0 3 (cons 311425165 0 (cons 0 0 (cons 496249081 0 (cons 0 0 (cons 0 281857555 nil))))) <|
  .cons 0 4 (cons 750488954 0 (cons 0 0 (cons 2265214002 0 (cons 0 0 (cons 0 1260284333 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 67432997 (cons 0 0 (cons 74575836 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 200025969 0 (cons 0 0 (cons 0 59222803 nil)))) <|
  .cons 1 2 (cons 0 311425165 (cons 0 0 (cons 0 496249081 (cons 0 0 (cons 281857555 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 492688848 (cons 0 0 (cons 516500337 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 67432997 0 (cons 0 0 (cons 0 74575836 nil)))) <|
  .cons 1 5 (cons 750488954 0 (cons 0 0 (cons 2265214002 0 (cons 0 0 (cons 0 1260284333 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 834663205 0 (cons 0 0 (cons 2417971549 0 nil)))) <|
  .cons 2 4 (cons 2026348998 0 (cons 0 0 (cons 0 2365106058 (cons 0 0 (cons 511781759 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 4366569378 (cons 0 0 (cons 1105048378 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 834663205 0 (cons 0 0 (cons 2417971549 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 4366569378 0 (cons 0 0 (cons 0 1105048378 nil)))) <|
  .cons 3 5 (cons 2026348998 0 (cons 0 0 (cons 0 2365106058 (cons 0 0 (cons 511781759 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 7775942452 0 (cons 0 0 (cons 433133835 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 7775942452 0 (cons 0 0 (cons 433133835 0 nil)))) <|
  .nil

theorem checkA22 : check6 64 12 12960000000 1 6 20 [18, 11, 9, 9, 6, 6, 5]
    (cons 1063652401 0 (cons 0 0 (cons 0 4254609604 (cons 0 0 (cons 6381914406 0 (cons 0 0 (cons 0 4254609604 (cons 0 0 (cons 1063652401 0 nil))))))))) (cons 41531486436 0 (cons 0 0 (cons 0 83062972872 (cons 0 0 (cons 41531486436 0 nil))))) (cons 74291486436 0 (cons 0 0 (cons 0 148582972872 (cons 0 0 (cons 74291486436 0 nil))))) (cons 21600000000 0 (cons 0 0 (cons 0 43200000000 (cons 0 0 (cons 21600000000 0 nil))))) (cons 9733705200 0 (cons 0 0 (cons 0 18085177800 (cons 0 0 (cons 0 16807483800 (cons 0 0 (cons 66556242000 0 (cons 0 0 (cons 0 63977623200 (cons 0 0 (cons 27540113400 0 (cons 0 0 (cons 0 4959775800 nil)))))))))))))
    certA22 = true := by decide +kernel

theorem modeA22 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 2) (5 / 3 * 2) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 2) (5 / 3 * 2) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA22 (N := 69692400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

end ShearStability.Cert.BoxD
