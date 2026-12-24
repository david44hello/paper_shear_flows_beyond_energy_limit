-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxD.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 3
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxD

open Row

noncomputable def certA30 : Form :=
  .cons 0 0 (cons 0 0 (cons 12743311 0 (cons 0 0 (cons 0 3033348 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 6835441 (cons 0 0 (cons 6835503 0 nil)))) <|
  .cons 0 3 (cons 24453962 0 (cons 0 0 (cons 70947543 0 (cons 0 0 (cons 0 38443810 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 12743311 0 (cons 0 0 (cons 0 3033348 nil)))) <|
  .cons 1 2 (cons 0 24453962 (cons 0 0 (cons 0 70947543 (cons 0 0 (cons 38443810 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 6835441 (cons 0 0 (cons 6835503 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 172305871 0 (cons 0 0 (cons 0 57713194 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 172305871 0 (cons 0 0 (cons 0 57713194 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 24090352 0 (cons 0 0 (cons 10282365 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 24090352 0 (cons 0 0 (cons 10282365 0 nil)))) <|
  .nil

theorem checkA30 : check6 64 12 160000000 1 9 0 [13, 14, 11, 9, 9, 8]
    (cons 2174721 0 (cons 0 0 (cons 0 8698884 (cons 0 0 (cons 13048326 0 (cons 0 0 (cons 0 8698884 (cons 0 0 (cons 2174721 0 nil))))))))) (cons 168289956 0 (cons 0 0 (cons 0 336579912 (cons 0 0 (cons 168289956 0 nil))))) (cons 78289956 0 (cons 0 0 (cons 0 156579912 (cons 0 0 (cons 78289956 0 nil))))) nil (cons 120169200 0 (cons 0 0 (cons 0 223273800 (cons 0 0 (cons 0 207499800 (cons 0 0 (cons 821682000 0 (cons 0 0 (cons 0 789847200 (cons 0 0 (cons 340001400 0 (cons 0 0 (cons 0 61231800 nil)))))))))))))
    certA30 = true := by decide +kernel

theorem modeA30 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 3) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 3) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA30 (N := 860400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA31 : Form :=
  .cons 0 0 (cons 0 0 (cons 237099047 0 (cons 0 0 (cons 103575857 0 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 2120271983 (cons 0 0 (cons 2304844014 0 nil)))) <|
  .cons 0 3 (cons 0 28707837 (cons 0 0 (cons 2041397673 0 (cons 0 0 (cons 0 410117290 nil))))) <|
  .cons 0 4 (cons 0 1282381738 (cons 0 0 (cons 4969652985 0 (cons 0 0 (cons 0 1562059290 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 501849227 (cons 0 0 (cons 669848553 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 237099047 0 (cons 0 0 (cons 103575857 0 nil)))) <|
  .cons 1 2 (cons 28707837 0 (cons 0 0 (cons 0 2041397673 (cons 0 0 (cons 410117290 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 2120271983 (cons 0 0 (cons 2304844014 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 501849227 0 (cons 0 0 (cons 0 669848553 nil)))) <|
  .cons 1 5 (cons 0 1282381738 (cons 0 0 (cons 4969652985 0 (cons 0 0 (cons 0 1562059290 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 4498907890 0 (cons 0 0 (cons 0 244276476 nil)))) <|
  .cons 2 4 (cons 0 10137874040 (cons 0 0 (cons 19152961246 0 (cons 0 0 (cons 0 7542705486 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 660983172 (cons 0 0 (cons 0 4995217171 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 4498907890 0 (cons 0 0 (cons 0 244276476 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 660983172 0 (cons 0 0 (cons 4995217171 0 nil)))) <|
  .cons 3 5 (cons 0 10137874040 (cons 0 0 (cons 19152961246 0 (cons 0 0 (cons 0 7542705486 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 3999845181 0 (cons 0 0 (cons 2058483902 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 3999845181 0 (cons 0 0 (cons 2058483902 0 nil)))) <|
  .nil

theorem checkA31 : check6 64 12 12960000000 1 9 10 [9, 9, 9, 9, 6, 6, 6, 7, 3]
    (cons 426152401 0 (cons 0 0 (cons 0 1704609604 (cons 0 0 (cons 2556914406 0 (cons 0 0 (cons 0 1704609604 (cons 0 0 (cons 426152401 0 nil))))))))) (cons 22631486436 0 (cons 0 0 (cons 0 45262972872 (cons 0 0 (cons 22631486436 0 nil))))) (cons 24341486436 0 (cons 0 0 (cons 0 48682972872 (cons 0 0 (cons 24341486436 0 nil))))) (cons 16200000000 0 (cons 0 0 (cons 0 32400000000 (cons 0 0 (cons 16200000000 0 nil))))) (cons 9733705200 0 (cons 0 0 (cons 0 18085177800 (cons 0 0 (cons 0 16807483800 (cons 0 0 (cons 66556242000 0 (cons 0 0 (cons 0 63977623200 (cons 0 0 (cons 27540113400 0 (cons 0 0 (cons 0 4959775800 nil)))))))))))))
    certA31 = true := by decide +kernel

theorem modeA31 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 3) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 3) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA31 (N := 69692400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA40 : Form :=
  .cons 0 0 (cons 0 0 (cons 75327177 0 (cons 0 0 (cons 0 27216821 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 45318748 (cons 0 0 (cons 45319128 0 nil)))) <|
  .cons 0 3 (cons 166750637 0 (cons 0 0 (cons 553473551 0 (cons 0 0 (cons 0 349335482 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 75327177 0 (cons 0 0 (cons 0 27216821 nil)))) <|
  .cons 1 2 (cons 0 166750637 (cons 0 0 (cons 0 553473551 (cons 0 0 (cons 349335482 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 45318748 (cons 0 0 (cons 45319128 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 1609498498 0 (cons 0 0 (cons 0 595374061 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 1609498498 0 (cons 0 0 (cons 0 595374061 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 169790576 0 (cons 0 0 (cons 154151674 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 169790576 0 (cons 0 0 (cons 154151674 0 nil)))) <|
  .nil

theorem checkA40 : check6 64 12 1440000000 1 12 0 [13, 14, 11, 9, 9, 8]
    (cons 37072489 0 (cons 0 0 (cons 0 148289956 (cons 0 0 (cons 222434934 0 (cons 0 0 (cons 0 148289956 (cons 0 0 (cons 37072489 0 nil))))))))) (cons 2774609604 0 (cons 0 0 (cons 0 5549219208 (cons 0 0 (cons 2774609604 0 nil))))) (cons 1334609604 0 (cons 0 0 (cons 0 2669219208 (cons 0 0 (cons 1334609604 0 nil))))) nil (cons 1081522800 0 (cons 0 0 (cons 0 2009464200 (cons 0 0 (cons 0 1867498200 (cons 0 0 (cons 7395138000 0 (cons 0 0 (cons 0 7108624800 (cons 0 0 (cons 3060012600 0 (cons 0 0 (cons 0 551086200 nil)))))))))))))
    certA40 = true := by decide +kernel

theorem modeA40 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 4) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 4) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA40 (N := 7743600000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA41 : Form :=
  .cons 0 0 (cons 0 0 (cons 402420433 0 (cons 0 0 (cons 0 190195483 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 517228561 (cons 0 0 (cons 537753955 0 nil)))) <|
  .cons 0 3 (cons 871654711 0 (cons 0 0 (cons 2489413580 0 (cons 0 0 (cons 0 1752738339 nil))))) <|
  .cons 0 4 (cons 405391806 0 (cons 0 0 (cons 2769468065 0 (cons 0 0 (cons 0 1834717921 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 234939314 (cons 0 0 (cons 259566689 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 402420433 0 (cons 0 0 (cons 0 190195483 nil)))) <|
  .cons 1 2 (cons 0 871654711 (cons 0 0 (cons 0 2489413580 (cons 0 0 (cons 1752738339 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 517228561 (cons 0 0 (cons 537753955 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 234939314 0 (cons 0 0 (cons 0 259566689 nil)))) <|
  .cons 1 5 (cons 405391806 0 (cons 0 0 (cons 2769468065 0 (cons 0 0 (cons 0 1834717921 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 6940845214 0 (cons 0 0 (cons 0 1438993044 nil)))) <|
  .cons 2 4 (cons 1136266473 0 (cons 0 0 (cons 0 970126165 (cons 0 0 (cons 818356 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 11065824936 (cons 0 0 (cons 6108034807 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 6940845214 0 (cons 0 0 (cons 0 1438993044 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 11065824936 0 (cons 0 0 (cons 0 6108034807 nil)))) <|
  .cons 3 5 (cons 1136266473 0 (cons 0 0 (cons 0 970126165 (cons 0 0 (cons 818356 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 5712523852 0 (cons 0 0 (cons 0 1120120602 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 5712523852 0 (cons 0 0 (cons 0 1120120602 nil)))) <|
  .nil

theorem checkA41 : check6 64 12 12960000000 1 12 10 [13, 10, 11, 9, 6, 6, 6, 3]
    (cons 583652401 0 (cons 0 0 (cons 0 2334609604 (cons 0 0 (cons 3501914406 0 (cons 0 0 (cons 0 2334609604 (cons 0 0 (cons 583652401 0 nil))))))))) (cons 33971486436 0 (cons 0 0 (cons 0 67942972872 (cons 0 0 (cons 33971486436 0 nil))))) (cons 30011486436 0 (cons 0 0 (cons 0 60022972872 (cons 0 0 (cons 30011486436 0 nil))))) (cons 21600000000 0 (cons 0 0 (cons 0 43200000000 (cons 0 0 (cons 21600000000 0 nil))))) (cons 9733705200 0 (cons 0 0 (cons 0 18085177800 (cons 0 0 (cons 0 16807483800 (cons 0 0 (cons 66556242000 0 (cons 0 0 (cons 0 63977623200 (cons 0 0 (cons 27540113400 0 (cons 0 0 (cons 0 4959775800 nil)))))))))))))
    certA41 = true := by decide +kernel

theorem modeA41 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 4) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 4) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA41 (N := 69692400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

end ShearStability.Cert.BoxD
