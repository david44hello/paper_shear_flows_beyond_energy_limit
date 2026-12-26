-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxA.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 3
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxA

open Row

noncomputable def certA30 : Form :=
  .cons 0 0 (cons 0 0 (cons 1106746238 0 (cons 0 0 (cons 0 133858650 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 4118800931 (cons 0 0 (cons 4118809595 0 nil)))) <|
  .cons 0 3 (cons 19751983036 0 (cons 0 0 (cons 43385163473 0 (cons 0 0 (cons 0 19324993287 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 1106746238 0 (cons 0 0 (cons 0 133858650 nil)))) <|
  .cons 1 2 (cons 0 19751983036 (cons 0 0 (cons 0 43385163473 (cons 0 0 (cons 19324993287 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 4118800931 (cons 0 0 (cons 4118809595 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 601352837584 0 (cons 0 0 (cons 107715518549 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 601352837584 0 (cons 0 0 (cons 107715518549 0 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 25604727583 0 (cons 0 0 (cons 195214074046 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 25604727583 0 (cons 0 0 (cons 195214074046 0 nil)))) <|
  .nil

theorem checkA30 : check6 64 12 864360000000 1 72 0 [13, 10, 8, 6, 6, 4, 4, 6, 3, 4]
    (cons 5328071321 0 (cons 0 0 (cons 0 21312285284 (cons 0 0 (cons 31968427926 0 (cons 0 0 (cons 0 21312285284 (cons 0 0 (cons 5328071321 0 nil))))))))) (cons 4889839452561 0 (cons 0 0 (cons 0 9779678905122 (cons 0 0 (cons 4889839452561 0 nil))))) (cons 2349679452561 0 (cons 0 0 (cons 0 4699358905122 (cons 0 0 (cons 2349679452561 0 nil))))) nil (cons 130309678800 0 (cons 0 0 (cons 226918578600 0 (cons 0 0 (cons 0 2009315334600 (cons 0 0 (cons 3522355494000 0 (cons 0 0 (cons 0 2735005442400 (cons 0 0 (cons 1023754775400 0 (cons 0 0 (cons 0 159017749800 nil)))))))))))))
    certA30 = true := by decide +kernel

theorem modeA30 {u v o : ℝ → ℂ} (h : IsMode (8 / 7 * 3) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (50 / 1213) (7267 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (8 / 7 * 3) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 21) (by norm_num) checkA30 (N := 5242343400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA31 : Form :=
  .cons 0 0 (cons 0 0 (cons 6706936982 0 (cons 0 0 (cons 0 239630801 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 32933463712 (cons 0 0 (cons 32737085192 0 nil)))) <|
  .cons 0 3 (cons 148195241685 0 (cons 0 0 (cons 207550362439 0 (cons 0 0 (cons 0 65713405372 nil))))) <|
  .cons 0 4 (cons 56364677503 0 (cons 0 0 (cons 134788204753 0 (cons 0 0 (cons 0 50489719850 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 1147199106 0 (cons 0 0 (cons 0 1551360307 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 6706936982 0 (cons 0 0 (cons 0 239630801 nil)))) <|
  .cons 1 2 (cons 0 148195241685 (cons 0 0 (cons 0 207550362439 (cons 0 0 (cons 65713405372 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 32933463712 (cons 0 0 (cons 32737085192 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 0 1147199106 (cons 0 0 (cons 1551360307 0 nil)))) <|
  .cons 1 5 (cons 56364677503 0 (cons 0 0 (cons 134788204753 0 (cons 0 0 (cons 0 50489719850 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 2712472457095 0 (cons 0 0 (cons 2305709196991 0 nil)))) <|
  .cons 2 4 (cons 491144665696 0 (cons 0 0 (cons 268942630219 0 (cons 0 0 (cons 0 772080848044 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 3043545673404 (cons 0 0 (cons 0 96700368818 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 2712472457095 0 (cons 0 0 (cons 2305709196991 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 3043545673404 0 (cons 0 0 (cons 96700368818 0 nil)))) <|
  .cons 3 5 (cons 491144665696 0 (cons 0 0 (cons 268942630219 0 (cons 0 0 (cons 0 772080848044 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 591043786072 0 (cons 0 0 (cons 1950515476761 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 591043786072 0 (cons 0 0 (cons 1950515476761 0 nil)))) <|
  .nil

theorem checkA31 : check6 64 12 7779240000000 1 72 35 [13, 10, 8, 6, 6, 4, 4, 4, 4, 3, 2]
    (cons 60202641889 0 (cons 0 0 (cons 0 240810567556 (cons 0 0 (cons 361215851334 0 (cons 0 0 (cons 0 240810567556 (cons 0 0 (cons 60202641889 0 nil))))))))) (cons 49410805073049 0 (cons 0 0 (cons 0 98821610146098 (cons 0 0 (cons 49410805073049 0 nil))))) (cons 31951615073049 0 (cons 0 0 (cons 0 63903230146098 (cons 0 0 (cons 31951615073049 0 nil))))) (cons 22226400000000 0 (cons 0 0 (cons 0 44452800000000 (cons 0 0 (cons 22226400000000 0 nil))))) (cons 1172787109200 0 (cons 0 0 (cons 2042267207400 0 (cons 0 0 (cons 0 18083838011400 (cons 0 0 (cons 31701199446000 0 (cons 0 0 (cons 0 24615048981600 (cons 0 0 (cons 9213792978600 0 (cons 0 0 (cons 0 1431159748200 nil)))))))))))))
    certA31 = true := by decide +kernel

theorem modeA31 {u v o : ℝ → ℂ} (h : IsMode (8 / 7 * 3) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (50 / 1213) (7267 / 100000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (8 / 7 * 3) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 21) (by norm_num) checkA31 (N := 47181090600000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certD20 : Form :=
  .cons 0 0 (cons 0 0 (cons 161265782089 0 (cons 0 0 (cons 0 97409734960 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 517325227064 (cons 0 0 (cons 517343860489 0 nil)))) <|
  .cons 0 3 (cons 1078671333212 0 (cons 0 0 (cons 3467151826441 0 (cons 0 0 (cons 0 2612479292052 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 161265782089 0 (cons 0 0 (cons 0 97409734960 nil)))) <|
  .cons 1 2 (cons 0 1078671333212 (cons 0 0 (cons 0 3467151826441 (cons 0 0 (cons 2612479292052 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 517325227064 (cons 0 0 (cons 517343860489 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 39453573663933 0 (cons 0 0 (cons 0 16841224189783 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 39453573663933 0 (cons 0 0 (cons 0 16841224189783 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 5389735532118 0 (cons 0 0 (cons 5536161349043 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 5389735532118 0 (cons 0 0 (cons 5536161349043 0 nil)))) <|
  .nil

theorem checkD20 : check6 64 14 36015000000000 1 48 0 [6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5]
    (cons 40644007442 0 (cons 0 0 (cons 0 459441555893 (cons 0 0 (cons 1761440614203 0 (cons 0 0 (cons 0 3349099338191 (cons 0 0 (cons 3548282068124 0 (cons 0 0 (cons 0 2126557135143 (cons 0 0 (cons 669603630927 0 (cons 0 0 (cons 0 84872291469 nil))))))))))))))) (cons 94069078451250 0 (cons 0 0 (cons 0 188138156902500 (cons 0 0 (cons 94069078451250 0 nil))))) (cons 17924007281922 0 (cons 0 0 (cons 0 166765711584969 (cons 0 0 (cons 425339880411663 0 (cons 0 0 (cons 0 459507335733936 (cons 0 0 (cons 220437840163149 0 (cons 0 0 (cons 0 37428680537829 nil))))))))))) nil (cons 10401475000000 0 (cons 0 0 (cons 0 31204425000000 (cons 0 0 (cons 31204425000000 0 (cons 0 0 (cons 0 10401475000000 nil)))))))
    certD20 = true := by decide +kernel

theorem modeD20 {u v o : ℝ → ℂ} (h : IsMode (8 / 7 * 2) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (50 / 1213) (1 / 20000) (fun _ => 1) (fun y => 2 * (6309 / 50000) * Roll.σ y) (8 / 7 * 2) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 21) (by norm_num) checkD20 (N := 218430975000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD21 : Form :=
  .cons 0 0 (cons 0 0 (cons 1298923386135 0 (cons 0 0 (cons 1033495850150 0 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 68050973972870 (cons 0 0 (cons 73437289710687 0 nil)))) <|
  .cons 0 3 (cons 3380436285094 0 (cons 0 0 (cons 60500477329233 0 (cons 0 0 (cons 0 11629021539359 nil))))) <|
  .cons 0 4 (cons 0 8829682038392 (cons 0 0 (cons 58303995618526 0 (cons 0 0 (cons 1305908001871 0 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 31101910153140 (cons 0 0 (cons 37234641513283 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 1298923386135 0 (cons 0 0 (cons 1033495850150 0 nil)))) <|
  .cons 1 2 (cons 0 3380436285094 (cons 0 0 (cons 0 60500477329233 (cons 0 0 (cons 11629021539359 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 68050973972870 (cons 0 0 (cons 73437289710687 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 31101910153140 0 (cons 0 0 (cons 0 37234641513283 nil)))) <|
  .cons 1 5 (cons 0 8829682038392 (cons 0 0 (cons 58303995618526 0 (cons 0 0 (cons 1305908001871 0 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 241611380010237 0 (cons 0 0 (cons 310270444915681 0 nil)))) <|
  .cons 2 4 (cons 0 548211256593002 (cons 0 0 (cons 919255404497057 0 (cons 0 0 (cons 0 213022689161733 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 597372385344437 (cons 0 0 (cons 0 65068475509104 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 241611380010237 0 (cons 0 0 (cons 310270444915681 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 597372385344437 0 (cons 0 0 (cons 65068475509104 0 nil)))) <|
  .cons 3 5 (cons 0 548211256593002 (cons 0 0 (cons 919255404497057 0 (cons 0 0 (cons 0 213022689161733 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 194649253613127 0 (cons 0 0 (cons 375028852750391 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 194649253613127 0 (cons 0 0 (cons 375028852750391 0 nil)))) <|
  .nil

theorem checkD21 : check6 64 14 972405000000000 1 48 35 [6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3]
    (cons 2628638200934 0 (cons 0 0 (cons 0 18529922009111 (cons 0 0 (cons 56746396583481 0 (cons 0 0 (cons 0 96550682131157 (cons 0 0 (cons 97334865839348 0 (cons 0 0 (cons 0 57417042648861 (cons 0 0 (cons 18079298035029 0 (cons 0 0 (cons 0 2291551869663 nil))))))))))))))) (cons 3215146368183750 0 (cons 0 0 (cons 0 6430292736367500 (cons 0 0 (cons 3215146368183750 0 nil))))) (cons 1834510696611894 0 (cons 0 0 (cons 0 7203799212794163 (cons 0 0 (cons 12834739271114901 0 (cons 0 0 (cons 0 12406698064816272 (cons 0 0 (cons 5951821684405023 0 (cons 0 0 (cons 0 1010574374521383 nil))))))))))) (cons 1852200000000000 0 (cons 0 0 (cons 0 3704400000000000 (cons 0 0 (cons 1852200000000000 0 nil))))) (cons 280839825000000 0 (cons 0 0 (cons 0 842519475000000 (cons 0 0 (cons 842519475000000 0 (cons 0 0 (cons 0 280839825000000 nil)))))))
    certD21 = true := by decide +kernel

theorem modeD21 {u v o : ℝ → ℂ} (h : IsMode (8 / 7 * 2) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (50 / 1213) (1 / 20000) (fun _ => 1) (fun y => 2 * (6309 / 50000) * Roll.σ y) (8 / 7 * 2) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 21) (by norm_num) checkD21 (N := 5897636325000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

end ShearStability.Cert.BoxA
