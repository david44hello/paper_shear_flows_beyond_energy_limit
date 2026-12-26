-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxC.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 5
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxC

open Row

noncomputable def certD31 : Form :=
  .cons 0 0 (cons 0 0 (cons 3740842099 0 (cons 0 0 (cons 0 2230083163 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 2928646377 (cons 0 0 (cons 3093872776 0 nil)))) <|
  .cons 0 3 (cons 3652252677 0 (cons 0 0 (cons 11286663157 0 (cons 0 0 (cons 0 9261150585 nil))))) <|
  .cons 0 4 (cons 1784973357 0 (cons 0 0 (cons 12225127366 0 (cons 0 0 (cons 0 9253886482 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 1758008021 (cons 0 0 (cons 1956248761 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 3740842099 0 (cons 0 0 (cons 0 2230083163 nil)))) <|
  .cons 1 2 (cons 0 3652252677 (cons 0 0 (cons 0 11286663157 (cons 0 0 (cons 9261150585 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 2928646377 (cons 0 0 (cons 3093872776 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 1758008021 0 (cons 0 0 (cons 0 1956248761 nil)))) <|
  .cons 1 5 (cons 1784973357 0 (cons 0 0 (cons 12225127366 0 (cons 0 0 (cons 0 9253886482 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 16965920924 0 (cons 0 0 (cons 0 6747641837 nil)))) <|
  .cons 2 4 (cons 2419473677 0 (cons 0 0 (cons 0 6093261118 (cons 0 0 (cons 4345935250 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 27501277573 (cons 0 0 (cons 18921781809 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 16965920924 0 (cons 0 0 (cons 0 6747641837 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 27501277573 0 (cons 0 0 (cons 0 18921781809 nil)))) <|
  .cons 3 5 (cons 2419473677 0 (cons 0 0 (cons 0 6093261118 (cons 0 0 (cons 4345935250 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 14524781808 0 (cons 0 0 (cons 0 5828907602 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 14524781808 0 (cons 0 0 (cons 0 5828907602 nil)))) <|
  .nil

theorem checkD31 : check6 64 14 25312500000 1 6 5 [13, 10, 11, 9, 9, 9, 3]
    (cons 4241211614 0 (cons 0 0 (cons 0 19320221831 (cons 0 0 (cons 37487948601 0 (cons 0 0 (cons 0 42247197797 (cons 0 0 (cons 32071335308 0 (cons 0 0 (cons 0 16872421581 (cons 0 0 (cons 5312735109 0 (cons 0 0 (cons 0 673389423 nil))))))))))))))) (cons 68196138750 0 (cons 0 0 (cons 0 136392277500 (cons 0 0 (cons 68196138750 0 nil))))) (cons 55749029526 0 (cons 0 0 (cons 0 132696437427 (cons 0 0 (cons 121718383029 0 (cons 0 0 (cons 0 74404076688 (cons 0 0 (cons 35693606367 0 (cons 0 0 (cons 0 6060504807 nil))))))))))) (cons 42187500000 0 (cons 0 0 (cons 0 84375000000 (cons 0 0 (cons 42187500000 0 nil))))) (cons 46575000000 0 (cons 0 0 (cons 0 139725000000 (cons 0 0 (cons 139725000000 0 (cons 0 0 (cons 0 46575000000 nil)))))))
    certD31 = true := by decide +kernel

theorem modeD31 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 3) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (1 / 20000) (fun _ => 1) (fun y => 2 * (1597 / 50000) * Roll.σ y) (2 / 3 * 3) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkD31 (N := 139725000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD40 : Form :=
  .cons 0 0 (cons 0 0 (cons 3604365232 0 (cons 0 0 (cons 0 1704905151 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 1546564908 (cons 0 0 (cons 1546591692 0 nil)))) <|
  .cons 0 3 (cons 4593661509 0 (cons 0 0 (cons 17079059104 0 (cons 0 0 (cons 0 12100141319 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 3604365232 0 (cons 0 0 (cons 0 1704905151 nil)))) <|
  .cons 1 2 (cons 0 4593661509 (cons 0 0 (cons 0 17079059104 (cons 0 0 (cons 12100141319 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 1546564908 (cons 0 0 (cons 1546591692 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 29291546617 0 (cons 0 0 (cons 0 11477645588 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 29291546617 0 (cons 0 0 (cons 0 11477645588 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 1989869608 0 (cons 0 0 (cons 4119496627 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 1989869608 0 (cons 0 0 (cons 4119496627 0 nil)))) <|
  .nil

theorem checkD40 : check6 64 14 25312500000 1 8 0 [18, 11, 12, 9, 10, 4]
    (cons 4475586614 0 (cons 0 0 (cons 0 20257721831 (cons 0 0 (cons 38894198601 0 (cons 0 0 (cons 0 43184697797 (cons 0 0 (cons 32305710308 0 (cons 0 0 (cons 0 16872421581 (cons 0 0 (cons 5312735109 0 (cons 0 0 (cons 0 673389423 nil))))))))))))))) (cons 89993013750 0 (cons 0 0 (cons 0 179986027500 (cons 0 0 (cons 89993013750 0 nil))))) (cons 40280279526 0 (cons 0 0 (cons 0 101758937427 (cons 0 0 (cons 106249633029 0 (cons 0 0 (cons 0 74404076688 (cons 0 0 (cons 35693606367 0 (cons 0 0 (cons 0 6060504807 nil))))))))))) nil (cons 46575000000 0 (cons 0 0 (cons 0 139725000000 (cons 0 0 (cons 139725000000 0 (cons 0 0 (cons 0 46575000000 nil)))))))
    certD40 = true := by decide +kernel

theorem modeD40 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 4) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (1 / 20000) (fun _ => 1) (fun y => 2 * (1597 / 50000) * Roll.σ y) (2 / 3 * 4) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkD40 (N := 139725000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD41 : Form :=
  .cons 0 0 (cons 0 0 (cons 2262483176 0 (cons 0 0 (cons 0 1041851853 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 1908536428 (cons 0 0 (cons 1973907638 0 nil)))) <|
  .cons 0 3 (cons 3197968434 0 (cons 0 0 (cons 9478107322 0 (cons 0 0 (cons 0 6594721401 nil))))) <|
  .cons 0 4 (cons 1197638183 0 (cons 0 0 (cons 7673914814 0 (cons 0 0 (cons 0 5043082325 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 904397939 (cons 0 0 (cons 1008968600 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 2262483176 0 (cons 0 0 (cons 0 1041851853 nil)))) <|
  .cons 1 2 (cons 0 3197968434 (cons 0 0 (cons 0 9478107322 (cons 0 0 (cons 6594721401 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 1908536428 (cons 0 0 (cons 1973907638 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 904397939 0 (cons 0 0 (cons 0 1008968600 nil)))) <|
  .cons 1 5 (cons 1197638183 0 (cons 0 0 (cons 7673914814 0 (cons 0 0 (cons 0 5043082325 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 15307233517 0 (cons 0 0 (cons 0 2549984255 nil)))) <|
  .cons 2 4 (cons 2535070194 0 (cons 0 0 (cons 0 5252911938 (cons 0 0 (cons 3105658676 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 19100668501 (cons 0 0 (cons 9695880030 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 15307233517 0 (cons 0 0 (cons 0 2549984255 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 19100668501 0 (cons 0 0 (cons 0 9695880030 nil)))) <|
  .cons 3 5 (cons 2535070194 0 (cons 0 0 (cons 0 5252911938 (cons 0 0 (cons 3105658676 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 7037016889 0 (cons 0 0 (cons 1217382555 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 7037016889 0 (cons 0 0 (cons 1217382555 0 nil)))) <|
  .nil

theorem checkD41 : check6 64 14 25312500000 1 8 5 [18, 11, 12, 9, 10, 4]
    (cons 6428711614 0 (cons 0 0 (cons 0 28070221831 (cons 0 0 (cons 50612948601 0 (cons 0 0 (cons 0 50997197797 (cons 0 0 (cons 34258835308 0 (cons 0 0 (cons 0 16872421581 (cons 0 0 (cons 5312735109 0 (cons 0 0 (cons 0 673389423 nil))))))))))))))) (cons 107571138750 0 (cons 0 0 (cons 0 215142277500 (cons 0 0 (cons 107571138750 0 nil))))) (cons 75436529526 0 (cons 0 0 (cons 0 172071437427 (cons 0 0 (cons 141405883029 0 (cons 0 0 (cons 0 74404076688 (cons 0 0 (cons 35693606367 0 (cons 0 0 (cons 0 6060504807 nil))))))))))) (cons 56250000000 0 (cons 0 0 (cons 0 112500000000 (cons 0 0 (cons 56250000000 0 nil))))) (cons 46575000000 0 (cons 0 0 (cons 0 139725000000 (cons 0 0 (cons 139725000000 0 (cons 0 0 (cons 0 46575000000 nil)))))))
    certD41 = true := by decide +kernel

theorem modeD41 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 4) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (1 / 20000) (fun _ => 1) (fun y => 2 * (1597 / 50000) * Roll.σ y) (2 / 3 * 4) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkD41 (N := 139725000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD50 : Form :=
  .cons 0 0 (cons 0 0 (cons 2056747661 0 (cons 0 0 (cons 0 699385140 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 1371277646 (cons 0 0 (cons 1371298269 0 nil)))) <|
  .cons 0 3 (cons 4033485077 0 (cons 0 0 (cons 11432093783 0 (cons 0 0 (cons 0 6998333976 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 2056747661 0 (cons 0 0 (cons 0 699385140 nil)))) <|
  .cons 1 2 (cons 0 4033485077 (cons 0 0 (cons 0 11432093783 (cons 0 0 (cons 6998333976 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 1371277646 (cons 0 0 (cons 1371298269 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 22186879888 0 (cons 0 0 (cons 0 2813075077 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 22186879888 0 (cons 0 0 (cons 0 2813075077 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 710837852 0 (cons 0 0 (cons 5655180319 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 710837852 0 (cons 0 0 (cons 5655180319 0 nil)))) <|
  .nil

theorem checkD50 : check6 64 14 25312500000 1 10 0 [18, 15, 12, 10, 6, 3]
    (cons 7288086614 0 (cons 0 0 (cons 0 31507721831 (cons 0 0 (cons 55769198601 0 (cons 0 0 (cons 0 54434697797 (cons 0 0 (cons 35118210308 0 (cons 0 0 (cons 0 16872421581 (cons 0 0 (cons 5312735109 0 (cons 0 0 (cons 0 673389423 nil))))))))))))))) (cons 140618013750 0 (cons 0 0 (cons 0 281236027500 (cons 0 0 (cons 140618013750 0 nil))))) (cons 65592779526 0 (cons 0 0 (cons 0 152383937427 (cons 0 0 (cons 131562133029 0 (cons 0 0 (cons 0 74404076688 (cons 0 0 (cons 35693606367 0 (cons 0 0 (cons 0 6060504807 nil))))))))))) nil (cons 46575000000 0 (cons 0 0 (cons 0 139725000000 (cons 0 0 (cons 139725000000 0 (cons 0 0 (cons 0 46575000000 nil)))))))
    certD50 = true := by decide +kernel

theorem modeD50 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 5) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (1 / 20000) (fun _ => 1) (fun y => 2 * (1597 / 50000) * Roll.σ y) (2 / 3 * 5) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkD50 (N := 139725000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

end ShearStability.Cert.BoxC
