-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxA.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 4
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxA

open Row

noncomputable def certD22 : Form :=
  .cons 0 0 (cons 0 0 (cons 922867582965 0 (cons 0 0 (cons 0 215595796155 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 10714066094055 (cons 0 0 (cons 11185700326417 0 nil)))) <|
  .cons 0 3 (cons 10292189412582 0 (cons 0 0 (cons 19664195149645 0 (cons 0 0 (cons 0 8985362628774 nil))))) <|
  .cons 0 4 (cons 13415517659494 0 (cons 0 0 (cons 35204833617187 0 (cons 0 0 (cons 0 17940569956631 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 2824466700428 (cons 0 0 (cons 3147825740725 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 922867582965 0 (cons 0 0 (cons 0 215595796155 nil)))) <|
  .cons 1 2 (cons 0 10292189412582 (cons 0 0 (cons 0 19664195149645 (cons 0 0 (cons 8985362628774 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 10714066094055 (cons 0 0 (cons 11185700326417 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 2824466700428 0 (cons 0 0 (cons 0 3147825740725 nil)))) <|
  .cons 1 5 (cons 13415517659494 0 (cons 0 0 (cons 35204833617187 0 (cons 0 0 (cons 0 17940569956631 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 153559404711306 0 (cons 0 0 (cons 227151778257476 0 nil)))) <|
  .cons 2 4 (cons 173561992352346 0 (cons 0 0 (cons 0 274039956879145 (cons 0 0 (cons 116655585613806 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 518023892088672 (cons 0 0 (cons 62860532591785 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 153559404711306 0 (cons 0 0 (cons 227151778257476 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 518023892088672 0 (cons 0 0 (cons 0 62860532591785 nil)))) <|
  .cons 3 5 (cons 173561992352346 0 (cons 0 0 (cons 0 274039956879145 (cons 0 0 (cons 116655585613806 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 439911205195352 0 (cons 0 0 (cons 118300048702816 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 439911205195352 0 (cons 0 0 (cons 118300048702816 0 nil)))) <|
  .nil

theorem checkD22 : check6 64 14 972405000000000 1 48 70 [13, 10, 8, 6, 6, 6, 6, 4, 3, 2]
    (cons 7222388200934 0 (cons 0 0 (cons 0 36904922009111 (cons 0 0 (cons 84308896583481 0 (cons 0 0 (cons 0 114925682131157 (cons 0 0 (cons 101928615839348 0 (cons 0 0 (cons 0 57417042648861 (cons 0 0 (cons 18079298035029 0 (cons 0 0 (cons 0 2291551869663 nil))))))))))))))) (cons 5240990118183750 0 (cons 0 0 (cons 0 10481980236367500 (cons 0 0 (cons 5240990118183750 0 nil))))) (cons 5886198196611894 0 (cons 0 0 (cons 0 15307174212794163 (cons 0 0 (cons 16886426771114901 0 (cons 0 0 (cons 0 12406698064816272 (cons 0 0 (cons 5951821684405023 0 (cons 0 0 (cons 0 1010574374521383 nil))))))))))) (cons 3704400000000000 0 (cons 0 0 (cons 0 7408800000000000 (cons 0 0 (cons 3704400000000000 0 nil))))) (cons 280839825000000 0 (cons 0 0 (cons 0 842519475000000 (cons 0 0 (cons 842519475000000 0 (cons 0 0 (cons 0 280839825000000 nil)))))))
    certD22 = true := by decide +kernel

theorem modeD22 {u v o : ℝ → ℂ} (h : IsMode (8 / 7 * 2) (5 / 3 * 2) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (50 / 1213) (1 / 20000) (fun _ => 1) (fun y => 2 * (6309 / 50000) * Roll.σ y) (8 / 7 * 2) (5 / 3 * 2) u v o y :=
  h.energy_nonneg (d := 21) (by norm_num) checkD22 (N := 5897636325000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD30 : Form :=
  .cons 0 0 (cons 0 0 (cons 200265702096 0 (cons 0 0 (cons 0 89556415642 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 858598764783 (cons 0 0 (cons 858613150804 0 nil)))) <|
  .cons 0 3 (cons 2190025499274 0 (cons 0 0 (cons 8095342186384 0 (cons 0 0 (cons 0 5332138725889 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 200265702096 0 (cons 0 0 (cons 0 89556415642 nil)))) <|
  .cons 1 2 (cons 0 2190025499274 (cons 0 0 (cons 0 8095342186384 (cons 0 0 (cons 5332138725889 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 858598764783 (cons 0 0 (cons 858613150804 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 107081778041630 0 (cons 0 0 (cons 0 24727313723052 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 107081778041630 0 (cons 0 0 (cons 0 24727313723052 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 5937548783376 0 (cons 0 0 (cons 22721129206350 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 5937548783376 0 (cons 0 0 (cons 22721129206350 0 nil)))) <|
  .nil

theorem checkD30 : check6 64 14 108045000000000 1 72 0 [13, 7, 7, 7, 7, 5, 5, 5, 4, 4]
    (cons 521932022326 0 (cons 0 0 (cons 0 2978324667679 (cons 0 0 (cons 7684321842609 0 (cons 0 0 (cons 0 11647298014573 (cons 0 0 (cons 11044846204372 0 (cons 0 0 (cons 0 6379671405429 (cons 0 0 (cons 2008810892781 0 (cons 0 0 (cons 0 254616874407 nil))))))))))))))) (cons 635007235353750 0 (cons 0 0 (cons 0 1270014470707500 (cons 0 0 (cons 635007235353750 0 nil))))) (cons 230172021845766 0 (cons 0 0 (cons 0 853097134754907 (cons 0 0 (cons 1452419641234989 0 (cons 0 0 (cons 0 1378522007201808 (cons 0 0 (cons 661313520489447 0 (cons 0 0 (cons 0 112286041613487 nil))))))))))) nil (cons 31204425000000 0 (cons 0 0 (cons 0 93613275000000 (cons 0 0 (cons 93613275000000 0 (cons 0 0 (cons 0 31204425000000 nil)))))))
    certD30 = true := by decide +kernel

theorem modeD30 {u v o : ℝ → ℂ} (h : IsMode (8 / 7 * 3) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (50 / 1213) (1 / 20000) (fun _ => 1) (fun y => 2 * (6309 / 50000) * Roll.σ y) (8 / 7 * 3) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 21) (by norm_num) checkD30 (N := 655292925000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD31 : Form :=
  .cons 0 0 (cons 0 0 (cons 1167643496368 0 (cons 0 0 (cons 0 411331276516 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 8270377037408 (cons 0 0 (cons 8421935676457 0 nil)))) <|
  .cons 0 3 (cons 15517570985546 0 (cons 0 0 (cons 42545542715903 0 (cons 0 0 (cons 0 24350578875441 nil))))) <|
  .cons 0 4 (cons 6503436858836 0 (cons 0 0 (cons 24579185195962 0 (cons 0 0 (cons 0 14631908565141 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 2953880196269 (cons 0 0 (cons 3265516151976 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 1167643496368 0 (cons 0 0 (cons 0 411331276516 nil)))) <|
  .cons 1 2 (cons 0 15517570985546 (cons 0 0 (cons 0 42545542715903 (cons 0 0 (cons 24350578875441 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 8270377037408 (cons 0 0 (cons 8421935676457 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 2953880196269 0 (cons 0 0 (cons 0 3265516151976 nil)))) <|
  .cons 1 5 (cons 6503436858836 0 (cons 0 0 (cons 24579185195962 0 (cons 0 0 (cons 0 14631908565141 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 499347437349276 0 (cons 0 0 (cons 97746265807154 0 nil)))) <|
  .cons 2 4 (cons 92984465341320 0 (cons 0 0 (cons 0 142728757582132 (cons 0 0 (cons 58991223984272 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 563409166141602 (cons 0 0 (cons 201836441964293 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 499347437349276 0 (cons 0 0 (cons 97746265807154 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 563409166141602 0 (cons 0 0 (cons 0 201836441964293 nil)))) <|
  .cons 3 5 (cons 92984465341320 0 (cons 0 0 (cons 0 142728757582132 (cons 0 0 (cons 58991223984272 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 159074575233179 0 (cons 0 0 (cons 155912597191564 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 159074575233179 0 (cons 0 0 (cons 155912597191564 0 nil)))) <|
  .nil

theorem checkD31 : check6 64 14 972405000000000 1 72 35 [13, 10, 8, 6, 6, 6, 6, 4, 3, 2]
    (cons 6228638200934 0 (cons 0 0 (cons 0 32929922009111 (cons 0 0 (cons 78346396583481 0 (cons 0 0 (cons 0 110950682131157 (cons 0 0 (cons 100934865839348 0 (cons 0 0 (cons 0 57417042648861 (cons 0 0 (cons 18079298035029 0 (cons 0 0 (cons 0 2291551869663 nil))))))))))))))) (cons 6390346368183750 0 (cons 0 0 (cons 0 12780692736367500 (cons 0 0 (cons 6390346368183750 0 nil))))) (cons 3422110696611894 0 (cons 0 0 (cons 0 10378999212794163 (cons 0 0 (cons 14422339271114901 0 (cons 0 0 (cons 0 12406698064816272 (cons 0 0 (cons 5951821684405023 0 (cons 0 0 (cons 0 1010574374521383 nil))))))))))) (cons 2778300000000000 0 (cons 0 0 (cons 0 5556600000000000 (cons 0 0 (cons 2778300000000000 0 nil))))) (cons 280839825000000 0 (cons 0 0 (cons 0 842519475000000 (cons 0 0 (cons 842519475000000 0 (cons 0 0 (cons 0 280839825000000 nil)))))))
    certD31 = true := by decide +kernel

theorem modeD31 {u v o : ℝ → ℂ} (h : IsMode (8 / 7 * 3) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (50 / 1213) (1 / 20000) (fun _ => 1) (fun y => 2 * (6309 / 50000) * Roll.σ y) (8 / 7 * 3) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 21) (by norm_num) checkD31 (N := 5897636325000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

end ShearStability.Cert.BoxA
