-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxB.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 3
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxB

open Row

noncomputable def certA30 : Form :=
  .cons 0 0 (cons 0 0 (cons 5288238 0 (cons 0 0 (cons 0 1180525 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 2305809 (cons 0 0 (cons 2305813 0 nil)))) <|
  .cons 0 3 (cons 9856114 0 (cons 0 0 (cons 28093067 0 (cons 0 0 (cons 0 14679862 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 5288238 0 (cons 0 0 (cons 0 1180525 nil)))) <|
  .cons 1 2 (cons 0 9856114 (cons 0 0 (cons 0 28093067 (cons 0 0 (cons 14679862 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 2305809 (cons 0 0 (cons 2305813 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 50414663 0 (cons 0 0 (cons 0 3129364 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 50414663 0 (cons 0 0 (cons 0 3129364 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 3665527 0 (cons 0 0 (cons 11223314 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 3665527 0 (cons 0 0 (cons 11223314 0 nil)))) <|
  .nil

theorem checkA30 : check6 64 12 60000000 1 9 0 [18, 11, 12, 9, 7, 7]
    (cons 13719697 0 (cons 0 0 (cons 0 54878788 (cons 0 0 (cons 82318182 0 (cons 0 0 (cons 0 54878788 (cons 0 0 (cons 13719697 0 nil))))))))) (cons 258477273 0 (cons 0 0 (cons 0 516954546 (cons 0 0 (cons 258477273 0 nil))))) (cons 123477273 0 (cons 0 0 (cons 0 246954546 (cons 0 0 (cons 123477273 0 nil))))) nil (cons 67610400 0 (cons 0 0 (cons 73047600 0 (cons 0 0 (cons 0 882481200 (cons 0 0 (cons 1604210400 0 (cons 0 0 (cons 0 1262376000 (cons 0 0 (cons 471145200 0 (cons 0 0 (cons 0 71156400 nil)))))))))))))
    certA30 = true := by decide +kernel

theorem modeA30 {u v o : ℝ → ℂ} (h : IsMode (1 * 3) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (6499 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 * 3) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA30 (N := 354600000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA31 : Form :=
  .cons 0 0 (cons 0 0 (cons 92845101 0 (cons 0 0 (cons 0 16336345 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 57419267 (cons 0 0 (cons 57314561 0 nil)))) <|
  .cons 0 3 (cons 204716852 0 (cons 0 0 (cons 413282103 0 (cons 0 0 (cons 0 187175179 nil))))) <|
  .cons 0 4 (cons 80922213 0 (cons 0 0 (cons 302491956 0 (cons 0 0 (cons 0 144809591 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 3143714 (cons 0 0 (cons 2954927 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 92845101 0 (cons 0 0 (cons 0 16336345 nil)))) <|
  .cons 1 2 (cons 0 204716852 (cons 0 0 (cons 0 413282103 (cons 0 0 (cons 187175179 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 57419267 (cons 0 0 (cons 57314561 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 3143714 0 (cons 0 0 (cons 0 2954927 nil)))) <|
  .cons 1 5 (cons 80922213 0 (cons 0 0 (cons 302491956 0 (cons 0 0 (cons 0 144809591 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 679982980 0 (cons 0 0 (cons 277322173 0 nil)))) <|
  .cons 2 4 (cons 115652750 0 (cons 0 0 (cons 47333320 0 (cons 0 0 (cons 0 163727439 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 819748549 (cons 0 0 (cons 154565115 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 679982980 0 (cons 0 0 (cons 277322173 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 819748549 0 (cons 0 0 (cons 0 154565115 nil)))) <|
  .cons 3 5 (cons 115652750 0 (cons 0 0 (cons 47333320 0 (cons 0 0 (cons 0 163727439 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 242300458 0 (cons 0 0 (cons 298491455 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 242300458 0 (cons 0 0 (cons 298491455 0 nil)))) <|
  .nil

theorem checkA31 : check6 64 12 1620000000 1 9 5 [18, 11, 12, 9, 7, 7]
    (cons 495431819 0 (cons 0 0 (cons 0 1981727276 (cons 0 0 (cons 2972590914 0 (cons 0 0 (cons 0 1981727276 (cons 0 0 (cons 495431819 0 nil))))))))) (cons 8103886371 0 (cons 0 0 (cons 0 16207772742 (cons 0 0 (cons 8103886371 0 nil))))) (cons 5583886371 0 (cons 0 0 (cons 0 11167772742 (cons 0 0 (cons 5583886371 0 nil))))) (cons 4050000000 0 (cons 0 0 (cons 0 8100000000 (cons 0 0 (cons 4050000000 0 nil))))) (cons 1825480800 0 (cons 0 0 (cons 1972285200 0 (cons 0 0 (cons 0 23826992400 (cons 0 0 (cons 43313680800 0 (cons 0 0 (cons 0 34084152000 (cons 0 0 (cons 12720920400 0 (cons 0 0 (cons 0 1921222800 nil)))))))))))))
    certA31 = true := by decide +kernel

theorem modeA31 {u v o : ℝ → ℂ} (h : IsMode (1 * 3) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (6499 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 * 3) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA31 (N := 9574200000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA40 : Form :=
  .cons 0 0 (cons 0 0 (cons 7205459 0 (cons 0 0 (cons 453393 0 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 5594992 (cons 0 0 (cons 5595025 0 nil)))) <|
  .cons 0 3 (cons 30167093 0 (cons 0 0 (cons 36065683 0 (cons 0 0 (cons 0 9130548 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 7205459 0 (cons 0 0 (cons 453393 0 nil)))) <|
  .cons 1 2 (cons 0 30167093 (cons 0 0 (cons 0 36065683 (cons 0 0 (cons 9130548 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 5594992 (cons 0 0 (cons 5595025 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 88325032 0 (cons 0 0 (cons 64932129 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 88325032 0 (cons 0 0 (cons 64932129 0 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 0 3440720 (cons 0 0 (cons 50498462 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 0 3440720 (cons 0 0 (cons 50498462 0 nil)))) <|
  .nil

theorem checkA40 : check6 64 12 180000000 1 12 0 [18, 11, 12, 9, 7, 7]
    (cons 76159091 0 (cons 0 0 (cons 0 304636364 (cons 0 0 (cons 456954546 0 (cons 0 0 (cons 0 304636364 (cons 0 0 (cons 76159091 0 nil))))))))) (cons 1405431819 0 (cons 0 0 (cons 0 2810863638 (cons 0 0 (cons 1405431819 0 nil))))) (cons 685431819 0 (cons 0 0 (cons 0 1370863638 (cons 0 0 (cons 685431819 0 nil))))) nil (cons 202831200 0 (cons 0 0 (cons 219142800 0 (cons 0 0 (cons 0 2647443600 (cons 0 0 (cons 4812631200 0 (cons 0 0 (cons 0 3787128000 (cons 0 0 (cons 1413435600 0 (cons 0 0 (cons 0 213469200 nil)))))))))))))
    certA40 = true := by decide +kernel

theorem modeA40 {u v o : ℝ → ℂ} (h : IsMode (1 * 4) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (6499 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (1 * 4) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA40 (N := 1063800000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certD20 : Form :=
  .cons 0 0 (cons 0 0 (cons 470431975 0 (cons 0 0 (cons 0 257387740 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 166063278 (cons 0 0 (cons 166066826 0 nil)))) <|
  .cons 0 3 (cons 447323127 0 (cons 0 0 (cons 1384366017 0 (cons 0 0 (cons 0 1015498186 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 470431975 0 (cons 0 0 (cons 0 257387740 nil)))) <|
  .cons 1 2 (cons 0 447323127 (cons 0 0 (cons 0 1384366017 (cons 0 0 (cons 1015498186 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 166063278 (cons 0 0 (cons 166066826 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 2144613148 0 (cons 0 0 (cons 0 980245343 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 2144613148 0 (cons 0 0 (cons 0 980245343 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 287834175 0 (cons 0 0 (cons 194622495 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 287834175 0 (cons 0 0 (cons 194622495 0 nil)))) <|
  .nil

theorem checkD20 : check6 64 14 1800000000 1 6 0 [13, 10, 11, 9, 9, 9, 3]
    (cons 84171092 0 (cons 0 0 (cons 0 857429243 (cons 0 0 (cons 3167074353 0 (cons 0 0 (cons 0 5926305041 (cons 0 0 (cons 6237073274 0 (cons 0 0 (cons 0 3730287393 (cons 0 0 (cons 1174581177 0 (cons 0 0 (cons 0 148878219 nil))))))))))))))) (cons 3599468100 0 (cons 0 0 (cons 0 7198936200 (cons 0 0 (cons 3599468100 0 nil))))) (cons 757539828 0 (cons 0 0 (cons 0 6201783531 (cons 0 0 (cons 15342562287 0 (cons 0 0 (cons 0 16449837264 (cons 0 0 (cons 7891422651 0 (cons 0 0 (cons 0 1339903971 nil))))))))))) nil (cons 3546000000 0 (cons 0 0 (cons 0 10638000000 (cons 0 0 (cons 10638000000 0 (cons 0 0 (cons 0 3546000000 nil)))))))
    certD20 = true := by decide +kernel

theorem modeD20 {u v o : ℝ → ℂ} (h : IsMode (1 * 2) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (1 / 20000) (fun _ => 1) (fun y => 2 * (371 / 4000) * Roll.σ y) (1 * 2) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkD20 (N := 10638000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

end ShearStability.Cert.BoxB
