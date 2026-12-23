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

namespace ShearStability.Cert.BoxA

open Row

noncomputable def certI00 : Form :=
  .cons 0 1 (cons 3248059135 0 (cons 0 0 (cons 0 6242618734 (cons 0 0 (cons 4385154415 0 nil))))) <|
  .cons 0 2 (cons 0 18300864168 (cons 0 0 (cons 0 14868687673 (cons 0 0 (cons 35186310833 0 nil))))) <|
  .cons 0 3 (cons 0 0 (cons 0 40818390363 (cons 0 0 (cons 13921221078 0 nil)))) <|
  .cons 0 4 (cons 0 0 (cons 0 116289115 (cons 0 0 (cons 245084475 0 nil)))) <|
  .cons 0 5 (cons 0 0 (cons 5439808882 0 (cons 0 0 (cons 0 7177074863 nil)))) <|
  .cons 0 6 (cons 5943123827 0 (cons 0 0 (cons 0 53871245686 (cons 0 0 (cons 61448980669 0 nil))))) <|
  .cons 0 7 (cons 0 8657406767 (cons 0 0 (cons 0 27607512652 (cons 0 0 (cons 40332720595 0 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 19958124871733 0 (cons 0 0 (cons 0 8463380148495 nil)))) <|
  .cons 1 2 (cons 0 0 (cons 0 119905151746457 (cons 0 0 (cons 150670512525379 0 nil)))) <|
  .cons 1 3 (cons 31665145717413 0 (cons 0 0 (cons 256706552604403 0 (cons 0 0 (cons 0 42487700192601 nil))))) <|
  .cons 1 4 (cons 0 3224627816706 (cons 0 0 (cons 23423402060260 0 (cons 0 0 (cons 0 16538592739455 nil))))) <|
  .cons 1 5 (cons 0 4702626606860 (cons 0 0 (cons 65798133006827 0 (cons 0 0 (cons 0 61379372333049 nil))))) <|
  .cons 1 6 (cons 0 0 (cons 186032868042425 0 (cons 0 0 (cons 0 91017846879236 nil)))) <|
  .cons 1 7 (cons 0 0 (cons 26450630903940 0 (cons 0 0 (cons 0 44647416987493 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 1566797486009017 0 (cons 0 0 (cons 0 708025192043564 nil)))) <|
  .cons 2 3 (cons 0 944913711034764 (cons 0 0 (cons 841849165093618 0 (cons 0 0 (cons 766590316364382 0 nil))))) <|
  .cons 2 4 (cons 0 31711250267864 (cons 0 0 (cons 234725792327744 0 (cons 0 0 (cons 0 221992053587524 nil))))) <|
  .cons 2 5 (cons 0 34693893877965 (cons 0 0 (cons 240936259137181 0 (cons 0 0 (cons 0 234899322615889 nil))))) <|
  .cons 2 6 (cons 0 0 (cons 1528560027586710 0 (cons 0 0 (cons 0 2182152429800963 nil)))) <|
  .cons 2 7 (cons 0 0 (cons 0 974421449987277 (cons 0 0 (cons 1308487924551970 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 889358803761394 0 (cons 0 0 (cons 1086164737785237 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 57759303909126 0 (cons 0 0 (cons 0 13501659960929 nil)))) <|
  .cons 3 5 (cons 0 0 (cons 630030648137136 0 (cons 0 0 (cons 0 663940449687426 nil)))) <|
  .cons 3 6 (cons 889591434624903 0 (cons 0 0 (cons 0 347212356949420 (cons 0 0 (cons 918609608036707 0 nil))))) <|
  .cons 3 7 (cons 0 953781525673 (cons 0 0 (cons 0 245900046221174 (cons 0 0 (cons 81774472863160 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 8649243759094 0 (cons 0 0 (cons 0 5163291663932 nil)))) <|
  .cons 4 5 (cons 0 0 (cons 0 67655890984017 (cons 0 0 (cons 68952181983833 0 nil)))) <|
  .cons 4 6 (cons 96729819575081 0 (cons 0 0 (cons 126788729927281 0 (cons 0 0 (cons 0 83641825307462 nil))))) <|
  .cons 4 7 (cons 3212747823898 0 (cons 0 0 (cons 0 20466145574260 (cons 0 0 (cons 21715763057458 0 nil))))) <|
  .cons 5 5 (cons 0 0 (cons 509959353708742 0 (cons 0 0 (cons 350301547382164 0 nil)))) <|
  .cons 5 6 (cons 1335421018431967 0 (cons 0 0 (cons 0 2864913059193944 (cons 0 0 (cons 1622351548800110 0 nil))))) <|
  .cons 5 7 (cons 18803355182606 0 (cons 0 0 (cons 0 51930678530489 (cons 0 0 (cons 29996233520856 0 nil))))) <|
  .cons 6 6 (cons 0 0 (cons 2391516427386704 0 (cons 0 0 (cons 74910830883105 0 nil)))) <|
  .cons 6 7 (cons 0 0 (cons 0 692664258246476 (cons 0 0 (cons 871131696649325 0 nil)))) <|
  .cons 7 7 (cons 0 0 (cons 488546941446224 0 (cons 0 0 (cons 64478504002429 0 nil)))) <|
  .nil

theorem checkI00 : check8 256 18 3175200000000000 1 35 70 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    (cons 4997816600000 0 (cons 0 0 (cons 0 19991266400000 (cons 0 0 (cons 29986899600000 0 (cons 0 0 (cons 0 19991266400000 (cons 0 0 (cons 4997816600000 0 nil)))))))))
    (cons 2204037120600000 0 (cons 0 0 (cons 0 4408074241200000 (cons 0 0 (cons 2204037120600000 0 nil)))))
    (cons 4409037120600000 0 (cons 0 0 (cons 0 8818074241200000 (cons 0 0 (cons 4409037120600000 0 nil)))))
    (cons 917028000000000 0 (cons 0 0 (cons 0 2751084000000000 (cons 0 0 (cons 2751084000000000 0 (cons 0 0 (cons 0 917028000000000 nil)))))))
    (cons 17088521689280 0 (cons 0 0 (cons 0 81440403827120 (cons 0 0 (cons 169428382997520 0 (cons 0 0 (cons 0 208821236679440 (cons 0 0 (cons 171710934160160 0 (cons 0 0 (cons 0 93742110447120 (cons 0 0 (cons 29517221281680 0 (cons 0 0 (cons 0 3741309174960 nil)))))))))))))))
    (cons 8819037120600000 0 (cons 0 0 (cons 0 17638074241200000 (cons 0 0 (cons 8819037120600000 0 nil)))))
    (cons 16356038064972480 0 (cons 0 0 (cons 0 38483141957814960 (cons 0 0 (cons 34315594921303920 0 (cons 0 0 (cons 0 20255833575210240 (cons 0 0 (cons 9717259892906160 0 (cons 0 0 (cons 0 1649917346157360 nil)))))))))))
    (cons 917028000000000 0 (cons 0 0 (cons 0 2751084000000000 (cons 0 0 (cons 2751084000000000 0 (cons 0 0 (cons 0 917028000000000 nil)))))))
    (cons 0 481439700000 (cons 0 0 (cons 962879400000 0 (cons 0 0 (cons 0 481439700000 nil)))))
    (cons 0 0 (cons 0 24762066910560 (cons 0 0 (cons 132615359680320 0 (cons 0 0 (cons 0 292924121294880 (cons 0 0 (cons 342062553139200 0 (cons 0 0 (cons 0 224643851344800 (cons 0 0 (cons 81570458064960 0 (cons 0 0 (cons 0 15196657885920 (cons 0 0 (cons 1278326551680 0 nil))))))))))))))))
    (cons 0 0 (cons 0 10920071507556960 (cons 0 0 (cons 36643230603907200 0 (cons 0 0 (cons 0 44973004775670720 (cons 0 0 (cons 24260345779138560 0 (cons 0 0 (cons 0 5574242109108960 (cons 0 0 (cons 563742009290880 0 nil))))))))))))
    (cons 0 59575527336528 (cons 0 0 (cons 596476536061896 0 (cons 0 0 (cons 0 1602745994394720 (cons 0 0 (cons 1852098465376152 0 (cons 0 0 (cons 0 1008155540999376 (cons 0 0 (cons 243273807827064 0 (cons 0 0 (cons 0 18575407202688 (cons 0 0 (cons 0 2796339331800 nil)))))))))))))))
    (cons 0 0 (cons 0 10920071507556960 (cons 0 0 (cons 36643230603907200 0 (cons 0 0 (cons 0 44973004775670720 (cons 0 0 (cons 24260345779138560 0 (cons 0 0 (cons 0 5574242109108960 (cons 0 0 (cons 563742009290880 0 nil))))))))))))
    (cons 0 59575527336528 (cons 0 0 (cons 596476536061896 0 (cons 0 0 (cons 0 1602745994394720 (cons 0 0 (cons 1852098465376152 0 (cons 0 0 (cons 0 1008155540999376 (cons 0 0 (cons 243273807827064 0 (cons 0 0 (cons 0 18575407202688 (cons 0 0 (cons 0 2796339331800 nil)))))))))))))))
    nil
    (cons 0 0 (cons 341239 0 (cons 0 0 (cons 357429 0 nil))))
    (cons 5000 0 (cons 0 0 (cons 0 21235 (cons 0 0 (cons 35085 0 (cons 0 0 (cons 0 27990 (cons 0 0 (cons 10810 0 (cons 0 0 (cons 0 1815 (cons 0 0 (cons 145 0 nil)))))))))))))
    (cons 0 0 (cons 0 283122 (cons 0 0 (cons 666918 0 (cons 0 0 (cons 0 499086 (cons 0 0 (cons 129906 0 (cons 0 0 (cons 0 14616 nil))))))))))
    certI00 = true := by decide +kernel

theorem zeroIm : ∀ u₁ v₁ o₁ u₂ v₂ o₂ o₀, IsRealMode (5 / 3) u₁ v₁ o₁ → IsRealMode (2 * (5 / 3)) u₂ v₂ o₂ → ContDiff ℝ 1 o₀ → ZeroNearWalls o₀ →
    0 ≤ (∫ y in (-1 : ℝ)..1, (50 / 1213 * deriv o₀ y ^ 2 / 2 - 1 / 20000 * o₀ y ^ 2 / 2 + densR (50 / 1213) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (50 / 1213) (1 / 20000) (fun _ => 1) (fun y => 6309 / 50000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun y => 6309 / 50000 * Roll.R₁ y) (fun y => 6309 / 50000 * Roll.B y) (fun _ => 0) o₀ v₁ o₁ y -
      linkR (fun y => 6309 / 50000 * Roll.R₁ y) (fun y => 6309 / 50000 * Roll.B y) v₁ o₁ v₂ o₂ y)) + 1 / 5 * (∫ y in (-1 : ℝ)..1, (Roll.R y * v₁ y + Roll.R₁ y / (5 / 3) * o₁ y)) ^ 2 := by
  intro u₁ v₁ o₁ u₂ v₂ o₂ o₀ h₁ h₂ hs hz
  have h := zero_modes_nonneg h₁ h₂ (o₀ := o₀) hs hz (d := 21) (by norm_num)
    (uo₁ := nil) (uo₂ := nil) checkI00 (N := 19257588000000000) (ν := 50 / 1213) (r := 1 / 20000) (c := 105000) (K := 1 / 5) (q := 0) (W := fun _ => 1)
    (s := fun y => 6309 / 50000 * Roll.σ y) (T := fun y => 6309 / 50000 * Roll.R₁ y) (B := fun y => 6309 / 50000 * Roll.B y) (T₀ := fun y => 6309 / 50000 * Roll.R₁ y) (B₀ := fun y => 6309 / 50000 * Roll.B y) (V := Roll.R) (Z := fun y => Roll.R₁ y / (5 / 3))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩ (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) Roll.continuous_R (Roll.continuous_R₁.div_const _) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by simp only [ev_cons, ev_nil]; norm_num)
  simpa only [zero_mul, sub_zero] using h

end ShearStability.Cert.BoxA
