-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Zero

/-!
# The certificate for the modes without streamwise wave, imaginary part
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxC

open Row

noncomputable def certI00 : Form :=
  .cons 0 1 (cons 6989289461 0 (cons 0 0 (cons 0 16832833822 (cons 0 0 (cons 9266581916 0 nil))))) <|
  .cons 0 2 (cons 2032855417 0 (cons 0 0 (cons 0 8081578863 (cons 0 0 (cons 2467436036 0 nil))))) <|
  .cons 0 3 (cons 0 0 (cons 0 9018688899 (cons 0 0 (cons 7944816324 0 nil)))) <|
  .cons 0 4 (cons 0 0 (cons 0 322141301 (cons 0 0 (cons 197478652 0 nil)))) <|
  .cons 0 5 (cons 0 0 (cons 171767068 0 (cons 0 0 (cons 0 149538611 nil)))) <|
  .cons 0 6 (cons 370702017 0 (cons 0 0 (cons 0 2733208994 (cons 0 0 (cons 1756855967 0 nil))))) <|
  .cons 0 7 (cons 0 404185852 (cons 0 0 (cons 0 124170801 (cons 0 0 (cons 1258599801 0 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 32506266857738 0 (cons 0 0 (cons 0 15842704555122 nil)))) <|
  .cons 1 2 (cons 0 0 (cons 11609104599963 0 (cons 0 0 (cons 0 14996838006673 nil)))) <|
  .cons 1 3 (cons 43240477289662 0 (cons 0 0 (cons 0 10959666268322 (cons 0 0 (cons 13702351787832 0 nil))))) <|
  .cons 1 4 (cons 0 233176295254 (cons 0 0 (cons 2974140938834 0 (cons 0 0 (cons 0 2302379938920 nil))))) <|
  .cons 1 5 (cons 335386415285 0 (cons 0 0 (cons 0 3591661971102 (cons 0 0 (cons 3693502428584 0 nil))))) <|
  .cons 1 6 (cons 0 0 (cons 11770542039984 0 (cons 0 0 (cons 0 10581571159517 nil)))) <|
  .cons 1 7 (cons 0 0 (cons 3575116848634 0 (cons 0 0 (cons 0 5270447373988 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 31490081051181 0 (cons 0 0 (cons 0 23245746132471 nil)))) <|
  .cons 2 3 (cons 34652862194280 0 (cons 0 0 (cons 0 74041650382775 (cons 0 0 (cons 38523053316546 0 nil))))) <|
  .cons 2 4 (cons 0 187059535322 (cons 0 0 (cons 5781329983891 0 (cons 0 0 (cons 0 6573618534342 nil))))) <|
  .cons 2 5 (cons 394621100475 0 (cons 0 0 (cons 0 863318053766 (cons 0 0 (cons 498694357171 0 nil))))) <|
  .cons 2 6 (cons 0 0 (cons 11233427040581 0 (cons 0 0 (cons 0 15588548936011 nil)))) <|
  .cons 2 7 (cons 0 0 (cons 0 257574840941 (cons 0 0 (cons 4662264478429 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 33330098619412 0 (cons 0 0 (cons 18016328759925 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 0 1982792006827 (cons 0 0 (cons 2989723735290 0 nil)))) <|
  .cons 3 5 (cons 0 0 (cons 0 2972380020777 (cons 0 0 (cons 3569070104672 0 nil)))) <|
  .cons 3 6 (cons 8001103665937 0 (cons 0 0 (cons 0 12693552952644 (cons 0 0 (cons 7528459860615 0 nil))))) <|
  .cons 3 7 (cons 0 2803424018829 (cons 0 0 (cons 7211898659034 0 (cons 0 0 (cons 0 6288224100145 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 6744097857925 0 (cons 0 0 (cons 0 3219136391786 nil)))) <|
  .cons 4 5 (cons 0 0 (cons 0 9204803688518 (cons 0 0 (cons 9816876333553 0 nil)))) <|
  .cons 4 6 (cons 10473010657252 0 (cons 0 0 (cons 29571028776267 0 (cons 0 0 (cons 0 19605054864658 nil))))) <|
  .cons 4 7 (cons 0 274016421187 (cons 0 0 (cons 0 261629739514 (cons 0 0 (cons 401268650436 0 nil))))) <|
  .cons 5 5 (cons 0 0 (cons 6138803782896 0 (cons 0 0 (cons 8196103227616 0 nil)))) <|
  .cons 5 6 (cons 14601163680212 0 (cons 0 0 (cons 0 38041379369580 (cons 0 0 (cons 25833656387216 0 nil))))) <|
  .cons 5 7 (cons 249640421203 0 (cons 0 0 (cons 0 323941633032 (cons 0 0 (cons 100257144507 0 nil))))) <|
  .cons 6 6 (cons 0 0 (cons 65003329708090 0 (cons 0 0 (cons 0 18896597680097 nil)))) <|
  .cons 6 7 (cons 0 0 (cons 0 1929043388958 (cons 0 0 (cons 1791690399578 0 nil)))) <|
  .cons 7 7 (cons 0 0 (cons 8099813951235 0 (cons 0 0 (cons 0 29152558195 nil)))) <|
  .nil

theorem checkI00 : check8 256 18 64800000000000 1 5 10 [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
    (cons 4998012800000 0 (cons 0 0 (cons 0 19992051200000 (cons 0 0 (cons 29988076800000 0 (cons 0 0 (cons 0 19992051200000 (cons 0 0 (cons 4998012800000 0 nil)))))))))
    (cons 44982115200000 0 (cons 0 0 (cons 0 89964230400000 (cons 0 0 (cons 44982115200000 0 nil)))))
    (cons 89982115200000 0 (cons 0 0 (cons 0 179964230400000 (cons 0 0 (cons 89982115200000 0 nil)))))
    (cons 119232000000000 0 (cons 0 0 (cons 0 357696000000000 (cons 0 0 (cons 357696000000000 0 (cons 0 0 (cons 0 119232000000000 nil)))))))
    (cons 19327757265920 0 (cons 0 0 (cons 0 80325909543680 (cons 0 0 (cons 131378612609280 0 (cons 0 0 (cons 0 109672438780160 (cons 0 0 (cons 54950315594240 0 (cons 0 0 (cons 0 21596699623680 (cons 0 0 (cons 6800300939520 0 (cons 0 0 (cons 0 861938461440 nil)))))))))))))))
    (cons 179982115200000 0 (cons 0 0 (cons 0 359964230400000 (cons 0 0 (cons 179982115200000 0 nil)))))
    (cons 353949815393280 0 (cons 0 0 (cons 0 735033555106560 (cons 0 0 (cons 438390587877120 0 (cons 0 0 (cons 0 95237218160640 (cons 0 0 (cons 45687816149760 0 (cons 0 0 (cons 0 7757446152960 nil)))))))))))
    (cons 119232000000000 0 (cons 0 0 (cons 0 357696000000000 (cons 0 0 (cons 357696000000000 0 (cons 0 0 (cons 0 119232000000000 nil)))))))
    (cons 0 8942400000 (cons 0 0 (cons 17884800000 0 (cons 0 0 (cons 0 8942400000 nil)))))
    (cons 0 0 (cons 0 5704788579840 (cons 0 0 (cons 30552481428480 0 (cons 0 0 (cons 0 67485084664320 (cons 0 0 (cons 78805802188800 0 (cons 0 0 (cons 0 51754390387200 (cons 0 0 (cons 18792543421440 0 (cons 0 0 (cons 0 3501069626880 (cons 0 0 (cons 294506219520 0 nil))))))))))))))))
    (cons 0 0 (cons 0 51343097218560 (cons 0 0 (cons 172286138419200 0 (cons 0 0 (cons 0 211450387921920 (cons 0 0 (cons 114065305436160 0 (cons 0 0 (cons 0 26208514690560 (cons 0 0 (cons 2650555975680 0 nil))))))))))))
    (cons 0 1960751321856 (cons 0 0 (cons 19631251435392 0 (cons 0 0 (cons 0 52749618301440 (cons 0 0 (cons 60956313381504 0 (cons 0 0 (cons 0 33180441668352 (cons 0 0 (cons 8006633958528 0 (cons 0 0 (cons 0 611354290176 (cons 0 0 (cons 0 92033193600 nil)))))))))))))))
    (cons 0 0 (cons 0 51343097218560 (cons 0 0 (cons 172286138419200 0 (cons 0 0 (cons 0 211450387921920 (cons 0 0 (cons 114065305436160 0 (cons 0 0 (cons 0 26208514690560 (cons 0 0 (cons 2650555975680 0 nil))))))))))))
    (cons 0 1960751321856 (cons 0 0 (cons 19631251435392 0 (cons 0 0 (cons 0 52749618301440 (cons 0 0 (cons 60956313381504 0 (cons 0 0 (cons 0 33180441668352 (cons 0 0 (cons 8006633958528 0 (cons 0 0 (cons 0 611354290176 (cons 0 0 (cons 0 92033193600 nil)))))))))))))))
    nil
    (cons 0 0 (cons 564528 0 (cons 0 0 (cons 71357 0 nil))))
    (cons 5000 0 (cons 0 0 (cons 0 21235 (cons 0 0 (cons 35085 0 (cons 0 0 (cons 0 27990 (cons 0 0 (cons 10810 0 (cons 0 0 (cons 0 1815 (cons 0 0 (cons 145 0 nil)))))))))))))
    (cons 0 0 (cons 0 40446 (cons 0 0 (cons 95274 0 (cons 0 0 (cons 0 71298 (cons 0 0 (cons 18558 0 (cons 0 0 (cons 0 2088 nil))))))))))
    certI00 = true := by decide +kernel

theorem zeroIm : ∀ u₁ v₁ o₁ u₂ v₂ o₂ o₀, IsRealMode (5 / 3) u₁ v₁ o₁ → IsRealMode (2 * (5 / 3)) u₂ v₂ o₂ → ContDiff ℝ 1 o₀ → ZeroNearWalls o₀ →
    0 ≤ (∫ y in (-1 : ℝ)..1, (25 / 552 * deriv o₀ y ^ 2 / 2 - 1 / 20000 * o₀ y ^ 2 / 2 + densR (25 / 552) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (25 / 552) (1 / 20000) (fun _ => 1) (fun y => 1597 / 50000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun y => 1597 / 50000 * Roll.R₁ y) (fun y => 1597 / 50000 * Roll.B y) (fun _ => 0) o₀ v₁ o₁ y -
      linkR (fun y => 1597 / 50000 * Roll.R₁ y) (fun y => 1597 / 50000 * Roll.B y) v₁ o₁ v₂ o₂ y)) + 1 / 5 * (∫ y in (-1 : ℝ)..1, (Roll.R y * v₁ y + Roll.R₁ y / (5 / 3) * o₁ y)) ^ 2 := by
  intro u₁ v₁ o₁ u₂ v₂ o₂ o₀ h₁ h₂ hs hz
  have h := zero_modes_nonneg h₁ h₂ (o₀ := o₀) hs hz (d := 3) (by norm_num)
    (uo₁ := nil) (uo₂ := nil) checkI00 (N := 357696000000000) (ν := 25 / 552) (r := 1 / 20000) (c := 15000) (K := 1 / 5) (q := 0) (W := fun _ => 1)
    (s := fun y => 1597 / 50000 * Roll.σ y) (T := fun y => 1597 / 50000 * Roll.R₁ y) (B := fun y => 1597 / 50000 * Roll.B y) (T₀ := fun y => 1597 / 50000 * Roll.R₁ y) (B₀ := fun y => 1597 / 50000 * Roll.B y) (V := Roll.R) (Z := fun y => Roll.R₁ y / (5 / 3))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩ (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) Roll.continuous_R (Roll.continuous_R₁.div_const _) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by simp only [ev_cons, ev_nil]; norm_num)
  simpa only [zero_mul, sub_zero] using h

end ShearStability.Cert.BoxC
