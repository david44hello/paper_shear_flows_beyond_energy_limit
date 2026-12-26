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

namespace ShearStability.Cert.BoxB

open Row

noncomputable def certI00 : Form :=
  .cons 0 1 (cons 2426021843 0 (cons 0 0 (cons 0 4923604643 (cons 0 0 (cons 2802598420 0 nil))))) <|
  .cons 0 2 (cons 0 1156907255 (cons 0 0 (cons 0 2846374321 (cons 0 0 (cons 2247234436 0 nil))))) <|
  .cons 0 3 (cons 0 0 (cons 0 2303673246 (cons 0 0 (cons 1164982780 0 nil)))) <|
  .cons 0 4 (cons 0 0 (cons 96282609 0 (cons 0 0 (cons 0 259038388 nil)))) <|
  .cons 0 5 (cons 0 0 (cons 418141377 0 (cons 0 0 (cons 0 287767112 nil)))) <|
  .cons 0 6 (cons 463887832 0 (cons 0 0 (cons 0 4769612691 (cons 0 0 (cons 3862677526 0 nil))))) <|
  .cons 0 7 (cons 0 777434538 (cons 0 0 (cons 0 1273367870 (cons 0 0 (cons 2676235068 0 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 12314574471302 0 (cons 0 0 (cons 0 2102870604238 nil)))) <|
  .cons 1 2 (cons 0 0 (cons 0 11042692689452 (cons 0 0 (cons 13230941457442 0 nil)))) <|
  .cons 1 3 (cons 5291804657809 0 (cons 0 0 (cons 26839741696897 0 (cons 0 0 (cons 0 3951395481635 nil))))) <|
  .cons 1 4 (cons 0 1434249686801 (cons 0 0 (cons 8626705698199 0 (cons 0 0 (cons 0 5007964411127 nil))))) <|
  .cons 1 5 (cons 0 119609102193 (cons 0 0 (cons 0 4222977139561 (cons 0 0 (cons 5524397328748 0 nil))))) <|
  .cons 1 6 (cons 0 0 (cons 13792571854253 0 (cons 0 0 (cons 0 7938949439280 nil)))) <|
  .cons 1 7 (cons 0 0 (cons 2442184407824 0 (cons 0 0 (cons 0 5163537587878 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 17884474029659 0 (cons 0 0 (cons 0 11080777706534 nil)))) <|
  .cons 2 3 (cons 0 7384521998788 (cons 0 0 (cons 0 2978727259451 (cons 0 0 (cons 16827252705539 0 nil))))) <|
  .cons 2 4 (cons 0 1944717315563 (cons 0 0 (cons 17516119412959 0 (cons 0 0 (cons 0 17133474715991 nil))))) <|
  .cons 2 5 (cons 5752988166 0 (cons 0 0 (cons 0 325054707140 (cons 0 0 (cons 1421060987960 0 nil))))) <|
  .cons 2 6 (cons 0 0 (cons 20591518039683 0 (cons 0 0 (cons 0 28786136001734 nil)))) <|
  .cons 2 7 (cons 0 0 (cons 0 9858785474734 (cons 0 0 (cons 12092844419097 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 23918205735957 0 (cons 0 0 (cons 7230764920812 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 0 772694329873 (cons 0 0 (cons 4201109861472 0 nil)))) <|
  .cons 3 5 (cons 0 0 (cons 0 4610135326284 (cons 0 0 (cons 5860958796776 0 nil)))) <|
  .cons 3 6 (cons 2837300468078 0 (cons 0 0 (cons 0 317742167349 (cons 0 0 (cons 9023759034102 0 nil))))) <|
  .cons 3 7 (cons 0 5419196902 (cons 0 0 (cons 0 606895121542 (cons 0 0 (cons 0 1129974234882 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 5465456945738 0 (cons 0 0 (cons 0 3223287865198 nil)))) <|
  .cons 4 5 (cons 0 0 (cons 0 6217245091431 (cons 0 0 (cons 6657058956934 0 nil)))) <|
  .cons 4 6 (cons 7765320488215 0 (cons 0 0 (cons 19263910967300 0 (cons 0 0 (cons 0 14918108974760 nil))))) <|
  .cons 4 7 (cons 235095779188 0 (cons 0 0 (cons 0 1198382966072 (cons 0 0 (cons 771916867855 0 nil))))) <|
  .cons 5 5 (cons 0 0 (cons 5883735125170 0 (cons 0 0 (cons 4581864448403 0 nil)))) <|
  .cons 5 6 (cons 10749660525282 0 (cons 0 0 (cons 0 27540820432202 (cons 0 0 (cons 19225528385735 0 nil))))) <|
  .cons 5 7 (cons 63398757139 0 (cons 0 0 (cons 2121135655915 0 (cons 0 0 (cons 0 2088608522002 nil))))) <|
  .cons 6 6 (cons 0 0 (cons 48664413901586 0 (cons 0 0 (cons 0 19466593177508 nil)))) <|
  .cons 6 7 (cons 0 0 (cons 0 5794556884906 (cons 0 0 (cons 5089907772125 0 nil)))) <|
  .cons 7 7 (cons 0 0 (cons 6171149623699 0 (cons 0 0 (cons 394533558628 0 nil)))) <|
  .nil

theorem checkI00 : check8 256 18 41472000000000 1 5 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]
    (cons 3198638336000 0 (cons 0 0 (cons 0 12794553344000 (cons 0 0 (cons 19191830016000 0 (cons 0 0 (cons 0 12794553344000 (cons 0 0 (cons 3198638336000 0 nil)))))))))
    (cons 28787745024000 0 (cons 0 0 (cons 0 57575490048000 (cons 0 0 (cons 28787745024000 0 nil)))))
    (cons 57587745024000 0 (cons 0 0 (cons 0 115175490048000 (cons 0 0 (cons 57587745024000 0 nil)))))
    (cons 81699840000000 0 (cons 0 0 (cons 0 245099520000000 (cons 0 0 (cons 245099520000000 0 (cons 0 0 (cons 0 81699840000000 nil)))))))
    (cons 11464970147840 0 (cons 0 0 (cons 0 51858861551360 (cons 0 0 (cons 99456611554560 0 (cons 0 0 (cons 0 110252310744320 (cons 0 0 (cons 82346403284480 0 (cons 0 0 (cons 0 42972910767360 (cons 0 0 (cons 13531175159040 0 (cons 0 0 (cons 0 1715077082880 nil)))))))))))))))
    (cons 115187745024000 0 (cons 0 0 (cons 0 230375490048000 (cons 0 0 (cons 115187745024000 0 nil)))))
    (cons 218384731330560 0 (cons 0 0 (cons 0 490760291301120 (cons 0 0 (cons 386404190058240 0 (cons 0 0 (cons 0 189502125281280 (cons 0 0 (cons 90909188939520 0 (cons 0 0 (cons 0 15435693745920 nil)))))))))))
    (cons 81699840000000 0 (cons 0 0 (cons 0 245099520000000 (cons 0 0 (cons 245099520000000 0 (cons 0 0 (cons 0 81699840000000 nil)))))))
    (cons 0 6127488000 (cons 0 0 (cons 12254976000 0 (cons 0 0 (cons 0 6127488000 nil)))))
    (cons 0 0 (cons 0 11351334919680 (cons 0 0 (cons 60793041576960 0 (cons 0 0 (cons 0 134281189808640 (cons 0 0 (cons 156807047577600 0 (cons 0 0 (cons 0 102980401574400 (cons 0 0 (cons 37393227002880 0 (cons 0 0 (cons 0 6966395573760 (cons 0 0 (cons 586005719040 0 nil))))))))))))))))
    (cons 0 0 (cons 0 102162014277120 (cons 0 0 (cons 342813345638400 0 (cons 0 0 (cons 0 420742002723840 (cons 0 0 (cons 226966077112320 0 (cons 0 0 (cons 0 52149457221120 (cons 0 0 (cons 5274051471360 0 nil))))))))))))
    (cons 0 3901484627712 (cons 0 0 (cons 39062080358784 0 (cons 0 0 (cons 0 104960696762880 (cons 0 0 (cons 121290301819008 0 (cons 0 0 (cons 0 66022132264704 (cons 0 0 (cons 15931525309056 0 (cons 0 0 (cons 0 1216467044352 (cons 0 0 (cons 0 183126787200 nil)))))))))))))))
    (cons 0 0 (cons 0 102162014277120 (cons 0 0 (cons 342813345638400 0 (cons 0 0 (cons 0 420742002723840 (cons 0 0 (cons 226966077112320 0 (cons 0 0 (cons 0 52149457221120 (cons 0 0 (cons 5274051471360 0 nil))))))))))))
    (cons 0 3901484627712 (cons 0 0 (cons 39062080358784 0 (cons 0 0 (cons 0 104960696762880 (cons 0 0 (cons 121290301819008 0 (cons 0 0 (cons 0 66022132264704 (cons 0 0 (cons 15931525309056 0 (cons 0 0 (cons 0 1216467044352 (cons 0 0 (cons 0 183126787200 nil)))))))))))))))
    nil
    (cons 0 0 (cons 322222 0 (cons 0 0 (cons 113498 0 nil))))
    (cons 5000 0 (cons 0 0 (cons 0 21235 (cons 0 0 (cons 35085 0 (cons 0 0 (cons 0 27990 (cons 0 0 (cons 10810 0 (cons 0 0 (cons 0 1815 (cons 0 0 (cons 145 0 nil)))))))))))))
    (cons 0 0 (cons 0 40446 (cons 0 0 (cons 95274 0 (cons 0 0 (cons 0 71298 (cons 0 0 (cons 18558 0 (cons 0 0 (cons 0 2088 nil))))))))))
    certI00 = true := by decide +kernel

theorem zeroIm : ∀ u₁ v₁ o₁ u₂ v₂ o₂ o₀, IsRealMode (5 / 3) u₁ v₁ o₁ → IsRealMode (2 * (5 / 3)) u₂ v₂ o₂ → ContDiff ℝ 1 o₀ → ZeroNearWalls o₀ →
    0 ≤ (∫ y in (-1 : ℝ)..1, (25 / 591 * deriv o₀ y ^ 2 / 2 - 1 / 20000 * o₀ y ^ 2 / 2 + densR (25 / 591) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (25 / 591) (1 / 20000) (fun _ => 1) (fun y => 371 / 4000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun y => 371 / 4000 * Roll.R₁ y) (fun y => 371 / 4000 * Roll.B y) (fun _ => 0) o₀ v₁ o₁ y -
      linkR (fun y => 371 / 4000 * Roll.R₁ y) (fun y => 371 / 4000 * Roll.B y) v₁ o₁ v₂ o₂ y)) + 1 / 5 * (∫ y in (-1 : ℝ)..1, (Roll.R y * v₁ y + Roll.R₁ y / (5 / 3) * o₁ y)) ^ 2 := by
  intro u₁ v₁ o₁ u₂ v₂ o₂ o₀ h₁ h₂ hs hz
  have h := zero_modes_nonneg h₁ h₂ (o₀ := o₀) hs hz (d := 3) (by norm_num)
    (uo₁ := nil) (uo₂ := nil) checkI00 (N := 245099520000000) (ν := 25 / 591) (r := 1 / 20000) (c := 15000) (K := 1 / 5) (q := 0) (W := fun _ => 1)
    (s := fun y => 371 / 4000 * Roll.σ y) (T := fun y => 371 / 4000 * Roll.R₁ y) (B := fun y => 371 / 4000 * Roll.B y) (T₀ := fun y => 371 / 4000 * Roll.R₁ y) (B₀ := fun y => 371 / 4000 * Roll.B y) (V := Roll.R) (Z := fun y => Roll.R₁ y / (5 / 3))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩ (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) Roll.continuous_R (Roll.continuous_R₁.div_const _) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by simp only [ev_cons, ev_nil]; norm_num)
  simpa only [zero_mul, sub_zero] using h

end ShearStability.Cert.BoxB
