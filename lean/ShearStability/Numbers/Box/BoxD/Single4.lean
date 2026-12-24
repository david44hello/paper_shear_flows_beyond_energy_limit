-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxD.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 4
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxD

open Row

noncomputable def certA50 : Form :=
  .cons 0 0 (cons 0 0 (cons 51034147 0 (cons 0 0 (cons 0 19427051 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 39189477 (cons 0 0 (cons 39189930 0 nil)))) <|
  .cons 0 3 (cons 135013881 0 (cons 0 0 (cons 466897082 0 (cons 0 0 (cons 0 301294348 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 51034147 0 (cons 0 0 (cons 0 19427051 nil)))) <|
  .cons 1 2 (cons 0 135013881 (cons 0 0 (cons 0 466897082 (cons 0 0 (cons 301294348 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 39189477 (cons 0 0 (cons 39189930 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 1527945523 0 (cons 0 0 (cons 0 493908473 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 1527945523 0 (cons 0 0 (cons 0 493908473 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 119967675 0 (cons 0 0 (cons 218030330 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 119967675 0 (cons 0 0 (cons 218030330 0 nil)))) <|
  .nil

theorem checkA50 : check6 64 12 1440000000 1 15 0 [18, 11, 9, 9, 6, 8, 3]
    (cons 59572489 0 (cons 0 0 (cons 0 238289956 (cons 0 0 (cons 357434934 0 (cons 0 0 (cons 0 238289956 (cons 0 0 (cons 59572489 0 nil))))))))) (cons 4394609604 0 (cons 0 0 (cons 0 8789219208 (cons 0 0 (cons 4394609604 0 nil))))) (cons 2144609604 0 (cons 0 0 (cons 0 4289219208 (cons 0 0 (cons 2144609604 0 nil))))) nil (cons 1081522800 0 (cons 0 0 (cons 0 2009464200 (cons 0 0 (cons 0 1867498200 (cons 0 0 (cons 7395138000 0 (cons 0 0 (cons 0 7108624800 (cons 0 0 (cons 3060012600 0 (cons 0 0 (cons 0 551086200 nil)))))))))))))
    certA50 = true := by decide +kernel

theorem modeA50 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 5) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 5) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA50 (N := 7743600000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA51 : Form :=
  .cons 0 0 (cons 0 0 (cons 283371412 0 (cons 0 0 (cons 0 110416876 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 401505055 (cons 0 0 (cons 412888231 0 nil)))) <|
  .cons 0 3 (cons 818957251 0 (cons 0 0 (cons 2242827412 0 (cons 0 0 (cons 0 1435631992 nil))))) <|
  .cons 0 4 (cons 329017372 0 (cons 0 0 (cons 1955920377 0 (cons 0 0 (cons 0 1198570851 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 157892458 (cons 0 0 (cons 174963611 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 283371412 0 (cons 0 0 (cons 0 110416876 nil)))) <|
  .cons 1 2 (cons 0 818957251 (cons 0 0 (cons 0 2242827412 (cons 0 0 (cons 1435631992 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 401505055 (cons 0 0 (cons 412888231 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 157892458 0 (cons 0 0 (cons 0 174963611 nil)))) <|
  .cons 1 5 (cons 329017372 0 (cons 0 0 (cons 1955920377 0 (cons 0 0 (cons 0 1198570851 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 6847812911 0 (cons 0 0 (cons 0 440010326 nil)))) <|
  .cons 2 4 (cons 1167282443 0 (cons 0 0 (cons 0 1500652101 (cons 0 0 (cons 456672843 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 9080634549 (cons 0 0 (cons 4048828559 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 6847812911 0 (cons 0 0 (cons 0 440010326 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 9080634549 0 (cons 0 0 (cons 0 4048828559 nil)))) <|
  .cons 3 5 (cons 1167282443 0 (cons 0 0 (cons 0 1500652101 (cons 0 0 (cons 456672843 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 3509206701 0 (cons 0 0 (cons 814286867 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 3509206701 0 (cons 0 0 (cons 814286867 0 nil)))) <|
  .nil

theorem checkA51 : check6 64 12 12960000000 1 15 10 [18, 11, 9, 9, 6, 8, 3]
    (cons 786152401 0 (cons 0 0 (cons 0 3144609604 (cons 0 0 (cons 4716914406 0 (cons 0 0 (cons 0 3144609604 (cons 0 0 (cons 786152401 0 nil))))))))) (cons 48551486436 0 (cons 0 0 (cons 0 97102972872 (cons 0 0 (cons 48551486436 0 nil))))) (cons 37301486436 0 (cons 0 0 (cons 0 74602972872 (cons 0 0 (cons 37301486436 0 nil))))) (cons 27000000000 0 (cons 0 0 (cons 0 54000000000 (cons 0 0 (cons 27000000000 0 nil))))) (cons 9733705200 0 (cons 0 0 (cons 0 18085177800 (cons 0 0 (cons 0 16807483800 (cons 0 0 (cons 66556242000 0 (cons 0 0 (cons 0 63977623200 (cons 0 0 (cons 27540113400 0 (cons 0 0 (cons 0 4959775800 nil)))))))))))))
    certA51 = true := by decide +kernel

theorem modeA51 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 5) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 5) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA51 (N := 69692400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA60 : Form :=
  .cons 0 0 (cons 0 0 (cons 3804858 0 (cons 0 0 (cons 0 1212708 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 3933341 (cons 0 0 (cons 3933388 0 nil)))) <|
  .cons 0 3 (cons 13275477 0 (cons 0 0 (cons 40234571 0 (cons 0 0 (cons 0 24208836 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 3804858 0 (cons 0 0 (cons 0 1212708 nil)))) <|
  .cons 1 2 (cons 0 13275477 (cons 0 0 (cons 0 40234571 (cons 0 0 (cons 24208836 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 3933341 (cons 0 0 (cons 3933388 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 145756486 0 (cons 0 0 (cons 0 25396995 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 145756486 0 (cons 0 0 (cons 0 25396995 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 7546949 0 (cons 0 0 (cons 31426089 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 7546949 0 (cons 0 0 (cons 31426089 0 nil)))) <|
  .nil

theorem checkA60 : check6 64 12 160000000 1 18 0 [18, 15, 9, 9, 9, 4]
    (cons 9674721 0 (cons 0 0 (cons 0 38698884 (cons 0 0 (cons 58048326 0 (cons 0 0 (cons 0 38698884 (cons 0 0 (cons 9674721 0 nil))))))))) (cons 708289956 0 (cons 0 0 (cons 0 1416579912 (cons 0 0 (cons 708289956 0 nil))))) (cons 348289956 0 (cons 0 0 (cons 0 696579912 (cons 0 0 (cons 348289956 0 nil))))) nil (cons 120169200 0 (cons 0 0 (cons 0 223273800 (cons 0 0 (cons 0 207499800 (cons 0 0 (cons 821682000 0 (cons 0 0 (cons 0 789847200 (cons 0 0 (cons 340001400 0 (cons 0 0 (cons 0 61231800 nil)))))))))))))
    certA60 = true := by decide +kernel

theorem modeA60 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 6) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 6) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA60 (N := 860400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA61 : Form :=
  .cons 0 0 (cons 0 0 (cons 195896842 0 (cons 0 0 (cons 0 51163181 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 320911897 (cons 0 0 (cons 326792544 0 nil)))) <|
  .cons 0 3 (cons 821625828 0 (cons 0 0 (cons 1746568186 0 (cons 0 0 (cons 0 943187700 nil))))) <|
  .cons 0 4 (cons 310500556 0 (cons 0 0 (cons 1281134398 0 (cons 0 0 (cons 0 687485417 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 98604682 (cons 0 0 (cons 109186290 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 195896842 0 (cons 0 0 (cons 0 51163181 nil)))) <|
  .cons 1 2 (cons 0 821625828 (cons 0 0 (cons 0 1746568186 (cons 0 0 (cons 943187700 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 320911897 (cons 0 0 (cons 326792544 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 98604682 0 (cons 0 0 (cons 0 109186290 nil)))) <|
  .cons 1 5 (cons 310500556 0 (cons 0 0 (cons 1281134398 0 (cons 0 0 (cons 0 687485417 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 5919056875 0 (cons 0 0 (cons 1371558645 0 nil)))) <|
  .cons 2 4 (cons 1079613072 0 (cons 0 0 (cons 0 1443675158 (cons 0 0 (cons 447151392 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 6901070007 (cons 0 0 (cons 1865388095 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 5919056875 0 (cons 0 0 (cons 1371558645 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 6901070007 0 (cons 0 0 (cons 0 1865388095 nil)))) <|
  .cons 3 5 (cons 1079613072 0 (cons 0 0 (cons 0 1443675158 (cons 0 0 (cons 447151392 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 1914898839 0 (cons 0 0 (cons 2252076448 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 1914898839 0 (cons 0 0 (cons 2252076448 0 nil)))) <|
  .nil

theorem checkA61 : check6 64 12 12960000000 1 18 10 [18, 15, 9, 9, 9, 4]
    (cons 1033652401 0 (cons 0 0 (cons 0 4134609604 (cons 0 0 (cons 6201914406 0 (cons 0 0 (cons 0 4134609604 (cons 0 0 (cons 1033652401 0 nil))))))))) (cons 66371486436 0 (cons 0 0 (cons 0 132742972872 (cons 0 0 (cons 66371486436 0 nil))))) (cons 46211486436 0 (cons 0 0 (cons 0 92422972872 (cons 0 0 (cons 46211486436 0 nil))))) (cons 32400000000 0 (cons 0 0 (cons 0 64800000000 (cons 0 0 (cons 32400000000 0 nil))))) (cons 9733705200 0 (cons 0 0 (cons 0 18085177800 (cons 0 0 (cons 0 16807483800 (cons 0 0 (cons 66556242000 0 (cons 0 0 (cons 0 63977623200 (cons 0 0 (cons 27540113400 0 (cons 0 0 (cons 0 4959775800 nil)))))))))))))
    certA61 = true := by decide +kernel

theorem modeA61 {u v o : ℝ → ℂ} (h : IsMode (1 / 2 * 6) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (100 / 2151) (1361 / 50000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 / 2 * 6) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 6) (by norm_num) checkA61 (N := 69692400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

end ShearStability.Cert.BoxD
