-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxA.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 1
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxA

open Row

noncomputable def certA01 : Form :=
  .cons 0 0 (cons 0 0 (cons 335206428 0 (cons 0 0 (cons 845941109 0 (cons 0 0 (cons 794496187 0 nil)))))) <|
  .cons 0 2 (cons 0 0 (cons 0 14432925224 (cons 0 0 (cons 9524949473 0 (cons 0 0 (cons 6476710295 0 nil)))))) <|
  .cons 0 4 (cons 2485777660 0 (cons 0 0 (cons 0 3732860507 (cons 0 0 (cons 62321893749 0 (cons 0 0 (cons 0 27757086319 nil))))))) <|
  .cons 1 1 (cons 0 0 (cons 335206428 0 (cons 0 0 (cons 845941109 0 (cons 0 0 (cons 794496187 0 nil)))))) <|
  .cons 1 3 (cons 0 0 (cons 0 14432925224 (cons 0 0 (cons 9524949473 0 (cons 0 0 (cons 6476710295 0 nil)))))) <|
  .cons 1 5 (cons 2485777660 0 (cons 0 0 (cons 0 3732860507 (cons 0 0 (cons 62321893749 0 (cons 0 0 (cons 0 27757086319 nil))))))) <|
  .cons 2 2 (cons 0 0 (cons 18789338466 0 (cons 0 0 (cons 0 133543424320 (cons 0 0 (cons 182736021317 0 nil)))))) <|
  .cons 2 4 (cons 0 59918577017 (cons 0 0 (cons 534333680325 0 (cons 0 0 (cons 0 785406397541 (cons 0 0 (cons 340956932550 0 nil))))))) <|
  .cons 3 3 (cons 0 0 (cons 18789338466 0 (cons 0 0 (cons 0 133543424320 (cons 0 0 (cons 182736021317 0 nil)))))) <|
  .cons 3 5 (cons 0 59918577017 (cons 0 0 (cons 534333680325 0 (cons 0 0 (cons 0 785406397541 (cons 0 0 (cons 340956932550 0 nil))))))) <|
  .cons 4 4 (cons 0 0 (cons 0 189414217860 (cons 0 0 (cons 778171593025 0 (cons 0 0 (cons 0 375967061496 nil)))))) <|
  .cons 5 5 (cons 0 0 (cons 0 189414217860 (cons 0 0 (cons 778171593025 0 (cons 0 0 (cons 0 375967061496 nil)))))) <|
  .nil

theorem checkA01 : check6 256 12 158760000000 1 0 35 [9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2]
    (cons 170666161 0 (cons 0 0 (cons 0 682664644 (cons 0 0 (cons 1023996966 0 (cons 0 0 (cons 0 682664644 (cons 0 0 (cons 170666161 0 nil))))))))) (cons 75263777001 0 (cons 0 0 (cons 0 150527554002 (cons 0 0 (cons 75263777001 0 nil))))) (cons 185513777001 0 (cons 0 0 (cons 0 371027554002 (cons 0 0 (cons 185513777001 0 nil))))) nil (cons 23934430800 0 (cons 0 0 (cons 41678922600 0 (cons 0 0 (cons 0 369057918600 (cons 0 0 (cons 646963254000 0 (cons 0 0 (cons 0 502347938400 (cons 0 0 (cons 188036591400 0 (cons 0 0 (cons 0 29207341800 nil)))))))))))))
    certA01 = true := by decide +kernel

theorem modeA01 {u v o : ℝ → ℂ} (h : IsMode (8 / 7 * 0) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (50 / 1213) (7267 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (8 / 7 * 0) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 21) (by norm_num) checkA01 (N := 962879400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA02 : Form :=
  .cons 0 0 (cons 0 0 (cons 208632231 0 (cons 0 0 (cons 0 41150030 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 628864268 (cons 0 0 (cons 533711948 0 nil)))) <|
  .cons 0 4 (cons 2767025960 0 (cons 0 0 (cons 7924907153 0 (cons 0 0 (cons 0 3333918284 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 208632231 0 (cons 0 0 (cons 0 41150030 nil)))) <|
  .cons 1 3 (cons 0 0 (cons 0 628864268 (cons 0 0 (cons 533711948 0 nil)))) <|
  .cons 1 5 (cons 2767025960 0 (cons 0 0 (cons 7924907153 0 (cons 0 0 (cons 0 3333918284 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 0 1453316360 (cons 0 0 (cons 36987172954 0 nil)))) <|
  .cons 2 4 (cons 17560643078 0 (cons 0 0 (cons 60011110245 0 (cons 0 0 (cons 0 79792080204 nil))))) <|
  .cons 3 3 (cons 0 0 (cons 0 1453316360 (cons 0 0 (cons 36987172954 0 nil)))) <|
  .cons 3 5 (cons 17560643078 0 (cons 0 0 (cons 60011110245 0 (cons 0 0 (cons 0 79792080204 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 90462017677 0 (cons 0 0 (cons 24375019885 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 90462017677 0 (cons 0 0 (cons 24375019885 0 nil)))) <|
  .nil

theorem checkA02 : check6 64 12 158760000000 1 0 70 [13, 7, 7, 7, 5, 5, 5, 5, 5, 3, 2]
    (cons 920666161 0 (cons 0 0 (cons 0 3682664644 (cons 0 0 (cons 5523996966 0 (cons 0 0 (cons 0 3682664644 (cons 0 0 (cons 920666161 0 nil))))))))) (cons 406013777001 0 (cons 0 0 (cons 0 812027554002 (cons 0 0 (cons 406013777001 0 nil))))) (cons 847013777001 0 (cons 0 0 (cons 0 1694027554002 (cons 0 0 (cons 847013777001 0 nil))))) nil (cons 23934430800 0 (cons 0 0 (cons 41678922600 0 (cons 0 0 (cons 0 369057918600 (cons 0 0 (cons 646963254000 0 (cons 0 0 (cons 0 502347938400 (cons 0 0 (cons 188036591400 0 (cons 0 0 (cons 0 29207341800 nil)))))))))))))
    certA02 = true := by decide +kernel

theorem modeA02 {u v o : ℝ → ℂ} (h : IsMode (8 / 7 * 0) (5 / 3 * 2) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (50 / 1213) (7267 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (8 / 7 * 0) (5 / 3 * 2) u v o y :=
  h.energy_nonneg (d := 21) (by norm_num) checkA02 (N := 962879400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA10 : Form :=
  .cons 0 0 (cons 0 0 (cons 2318885019 0 (cons 0 0 (cons 582960285 0 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 4882401846 (cons 0 0 (cons 4882327205 0 nil)))) <|
  .cons 0 3 (cons 15726989541 0 (cons 0 0 (cons 36394480749 0 (cons 0 0 (cons 0 6258920300 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 2318885019 0 (cons 0 0 (cons 582960285 0 nil)))) <|
  .cons 1 2 (cons 0 15726989541 (cons 0 0 (cons 0 36394480749 (cons 0 0 (cons 6258920300 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 4882401846 (cons 0 0 (cons 4882327205 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 252690177599 0 (cons 0 0 (cons 0 16277831691 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 252690177599 0 (cons 0 0 (cons 0 16277831691 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 62104227322 0 (cons 0 0 (cons 1311376173 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 62104227322 0 (cons 0 0 (cons 1311376173 0 nil)))) <|
  .nil

theorem checkA10 : check6 64 12 288120000000 1 24 0 [9, 9, 6, 9, 6, 6, 6, 6, 7]
    (cons 69357107 0 (cons 0 0 (cons 0 277428428 (cons 0 0 (cons 416142642 0 (cons 0 0 (cons 0 277428428 (cons 0 0 (cons 69357107 0 nil))))))))) (cons 124666484187 0 (cons 0 0 (cons 0 249332968374 (cons 0 0 (cons 124666484187 0 nil))))) (cons 30586484187 0 (cons 0 0 (cons 0 61172968374 (cons 0 0 (cons 30586484187 0 nil))))) nil (cons 43436559600 0 (cons 0 0 (cons 75639526200 0 (cons 0 0 (cons 0 669771778200 (cons 0 0 (cons 1174118498000 0 (cons 0 0 (cons 0 911668480800 (cons 0 0 (cons 341251591800 0 (cons 0 0 (cons 0 53005916600 nil)))))))))))))
    certA10 = true := by decide +kernel

theorem modeA10 {u v o : ℝ → ℂ} (h : IsMode (8 / 7 * 1) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (50 / 1213) (7267 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (8 / 7 * 1) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 21) (by norm_num) checkA10 (N := 1747447800000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA11 : Form :=
  .cons 0 0 (cons 0 0 (cons 17889466672 0 (cons 0 0 (cons 15894857182 0 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 308504057507 (cons 0 0 (cons 337460637082 0 nil)))) <|
  .cons 0 3 (cons 67526530989 0 (cons 0 0 (cons 0 196211697399 (cons 0 0 (cons 579196046770 0 nil))))) <|
  .cons 0 4 (cons 0 37983753534 (cons 0 0 (cons 156613978400 0 (cons 0 0 (cons 568626421051 0 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 215673039960 0 (cons 0 0 (cons 0 213514217744 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 17889466672 0 (cons 0 0 (cons 15894857182 0 nil)))) <|
  .cons 1 2 (cons 0 67526530989 (cons 0 0 (cons 196211697399 0 (cons 0 0 (cons 0 579196046770 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 308504057507 (cons 0 0 (cons 337460637082 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 0 215673039960 (cons 0 0 (cons 213514217744 0 nil)))) <|
  .cons 1 5 (cons 0 37983753534 (cons 0 0 (cons 156613978400 0 (cons 0 0 (cons 568626421051 0 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 11351096093 0 (cons 0 0 (cons 3133686916742 0 nil)))) <|
  .cons 2 4 (cons 0 3034003522548 (cons 0 0 (cons 12312540616818 0 (cons 0 0 (cons 0 8278092371956 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 7396289648468 0 (cons 0 0 (cons 0 13161998814777 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 11351096093 0 (cons 0 0 (cons 3133686916742 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 0 7396289648468 (cons 0 0 (cons 13161998814777 0 nil)))) <|
  .cons 3 5 (cons 0 3034003522548 (cons 0 0 (cons 12312540616818 0 (cons 0 0 (cons 0 8278092371956 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 0 1832276578517 (cons 0 0 (cons 7861174671667 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 0 1832276578517 (cons 0 0 (cons 7861174671667 0 nil)))) <|
  .nil

theorem checkA11 : check6 64 12 7779240000000 1 24 35 [6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]
    (cons 14122641889 0 (cons 0 0 (cons 0 56490567556 (cons 0 0 (cons 84735851334 0 (cons 0 0 (cons 0 56490567556 (cons 0 0 (cons 14122641889 0 nil))))))))) (cons 8768245073049 0 (cons 0 0 (cons 0 17536490146098 (cons 0 0 (cons 8768245073049 0 nil))))) (cons 11630335073049 0 (cons 0 0 (cons 0 23260670146098 (cons 0 0 (cons 11630335073049 0 nil))))) (cons 7408800000000 0 (cons 0 0 (cons 0 14817600000000 (cons 0 0 (cons 7408800000000 0 nil))))) (cons 1172787109200 0 (cons 0 0 (cons 2042267207400 0 (cons 0 0 (cons 0 18083838011400 (cons 0 0 (cons 31701199446000 0 (cons 0 0 (cons 0 24615048981600 (cons 0 0 (cons 9213792978600 0 (cons 0 0 (cons 0 1431159748200 nil)))))))))))))
    certA11 = true := by decide +kernel

theorem modeA11 {u v o : ℝ → ℂ} (h : IsMode (8 / 7 * 1) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (50 / 1213) (7267 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (8 / 7 * 1) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 21) (by norm_num) checkA11 (N := 47181090600000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

end ShearStability.Cert.BoxA
