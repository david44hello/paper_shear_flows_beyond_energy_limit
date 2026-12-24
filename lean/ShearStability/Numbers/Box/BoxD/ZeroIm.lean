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

namespace ShearStability.Cert.BoxD

open Row

noncomputable def certI00 : Form :=
  .cons 0 1 (cons 6996733712 0 (cons 0 0 (cons 0 16800221288 (cons 0 0 (cons 8997402510 0 nil))))) <|
  .cons 0 2 (cons 4208450375 0 (cons 0 0 (cons 0 14767592104 (cons 0 0 (cons 4256243747 0 nil))))) <|
  .cons 0 3 (cons 0 0 (cons 0 17132815350 (cons 0 0 (cons 15203983222 0 nil)))) <|
  .cons 0 4 (cons 0 0 (cons 0 167368944 (cons 0 0 (cons 117777620 0 nil)))) <|
  .cons 0 5 (cons 0 0 (cons 172242910 0 (cons 0 0 (cons 0 151980000 nil)))) <|
  .cons 0 6 (cons 313480053 0 (cons 0 0 (cons 0 2254656199 (cons 0 0 (cons 1463581370 0 nil))))) <|
  .cons 0 7 (cons 0 317674074 (cons 0 0 (cons 556465380 0 (cons 0 0 (cons 679036519 0 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 29677365564194 0 (cons 0 0 (cons 0 13060570562234 nil)))) <|
  .cons 1 2 (cons 0 0 (cons 18110319804721 0 (cons 0 0 (cons 0 26008360589325 nil)))) <|
  .cons 1 3 (cons 83478090796436 0 (cons 0 0 (cons 0 20686862596932 (cons 0 0 (cons 28218367230814 0 nil))))) <|
  .cons 1 4 (cons 0 5900392851 (cons 0 0 (cons 1173713409783 0 (cons 0 0 (cons 0 876004183282 nil))))) <|
  .cons 1 5 (cons 301476430605 0 (cons 0 0 (cons 0 3210959027677 (cons 0 0 (cons 3319108706020 0 nil))))) <|
  .cons 1 6 (cons 0 0 (cons 10077363346293 0 (cons 0 0 (cons 0 8318074346323 nil)))) <|
  .cons 1 7 (cons 0 0 (cons 2181118462128 0 (cons 0 0 (cons 0 2977404541205 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 117370198486900 0 (cons 0 0 (cons 0 84636198205026 nil)))) <|
  .cons 2 3 (cons 132983645451039 0 (cons 0 0 (cons 0 281327886002759 (cons 0 0 (cons 147103613090413 0 nil))))) <|
  .cons 2 4 (cons 49149463674 0 (cons 0 0 (cons 3849661008549 0 (cons 0 0 (cons 0 4653005094233 nil))))) <|
  .cons 2 5 (cons 770947300165 0 (cons 0 0 (cons 0 1423559831314 (cons 0 0 (cons 627994318769 0 nil))))) <|
  .cons 2 6 (cons 0 0 (cons 16825018898770 0 (cons 0 0 (cons 0 23604205910825 nil)))) <|
  .cons 2 7 (cons 0 0 (cons 0 451291666089 (cons 0 0 (cons 12508477553003 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 131947121270480 0 (cons 0 0 (cons 67732741291681 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 0 1289794684952 (cons 0 0 (cons 2403569277329 0 nil)))) <|
  .cons 3 5 (cons 0 0 (cons 0 5172336903187 (cons 0 0 (cons 6345818217166 0 nil)))) <|
  .cons 3 6 (cons 15936610960015 0 (cons 0 0 (cons 0 22502882232186 (cons 0 0 (cons 13381502733216 0 nil))))) <|
  .cons 3 7 (cons 0 7486703663262 (cons 0 0 (cons 22200159259593 0 (cons 0 0 (cons 0 17171120389946 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 6013268899676 0 (cons 0 0 (cons 0 2765797247824 nil)))) <|
  .cons 4 5 (cons 0 0 (cons 0 17195480660753 (cons 0 0 (cons 18403578505806 0 nil)))) <|
  .cons 4 6 (cons 19051064559279 0 (cons 0 0 (cons 56900327853214 0 (cons 0 0 (cons 0 37257866855018 nil))))) <|
  .cons 4 7 (cons 0 224333178408 (cons 0 0 (cons 258582454908 0 (cons 0 0 (cons 0 182058727613 nil))))) <|
  .cons 5 5 (cons 0 0 (cons 19405192169672 0 (cons 0 0 (cons 35688338400323 0 nil)))) <|
  .cons 5 6 (cons 53410373458505 0 (cons 0 0 (cons 0 132941178754763 (cons 0 0 (cons 88230183367832 0 nil))))) <|
  .cons 5 7 (cons 313515196767 0 (cons 0 0 (cons 0 957027741665 (cons 0 0 (cons 685085571835 0 nil))))) <|
  .cons 6 6 (cons 0 0 (cons 234710921200814 0 (cons 0 0 (cons 0 59061146117661 nil)))) <|
  .cons 6 7 (cons 0 0 (cons 0 1290811684788 (cons 0 0 (cons 863209216473 0 nil)))) <|
  .cons 7 7 (cons 0 0 (cons 31098206793871 0 (cons 0 0 (cons 0 1189941718405 nil)))) <|
  .nil

theorem checkI00 : check8 256 18 259200000000000 1 10 20 [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]
    (cons 4998064100000 0 (cons 0 0 (cons 0 19992256400000 (cons 0 0 (cons 29988384600000 0 (cons 0 0 (cons 0 19992256400000 (cons 0 0 (cons 4998064100000 0 nil)))))))))
    (cons 179930307600000 0 (cons 0 0 (cons 0 359860615200000 (cons 0 0 (cons 179930307600000 0 nil)))))
    (cons 359930307600000 0 (cons 0 0 (cons 0 719860615200000 (cons 0 0 (cons 359930307600000 0 nil)))))
    (cons 232308000000000 0 (cons 0 0 (cons 0 696924000000000 (cons 0 0 (cons 696924000000000 0 (cons 0 0 (cons 0 232308000000000 nil)))))))
    (cons 19713700523360 0 (cons 0 0 (cons 0 80133899620940 (cons 0 0 (cons 124820949700740 0 (cons 0 0 (cons 0 92584500311780 (cons 0 0 (cons 34826978340920 0 (cons 0 0 (cons 0 9162646835940 (cons 0 0 (cons 2885105454660 0 (cons 0 0 (cons 0 365687251020 nil)))))))))))))))
    (cons 719930307600000 0 (cons 0 0 (cons 0 1439860615200000 (cons 0 0 (cons 719930307600000 0 nil)))))
    (cons 1429693218840960 0 (cons 0 0 (cons 0 2905433948671920 (cons 0 0 (cons 1572993073041840 0 (cons 0 0 (cons 0 161621916468480 (cons 0 0 (cons 77534314294320 0 (cons 0 0 (cons 0 13164741036720 nil)))))))))))
    (cons 232308000000000 0 (cons 0 0 (cons 0 696924000000000 (cons 0 0 (cons 696924000000000 0 (cons 0 0 (cons 0 232308000000000 nil)))))))
    (cons 0 34846200000 (cons 0 0 (cons 69692400000 0 (cons 0 0 (cons 0 34846200000 nil)))))
    (cons 0 0 (cons 0 2420321805720 (cons 0 0 (cons 12962239701840 0 (cons 0 0 (cons 0 28631319055560 (cons 0 0 (cons 33434262950400 0 (cons 0 0 (cons 0 21957392082600 (cons 0 0 (cons 7972951493520 0 (cons 0 0 (cons 0 1485368834040 (cons 0 0 (cons 124947632160 0 nil))))))))))))))))
    (cons 0 0 (cons 0 87131585005920 (cons 0 0 (cons 292377459254400 0 (cons 0 0 (cons 0 358840982485440 (cons 0 0 (cons 193574041989120 0 (cons 0 0 (cons 0 44477048509920 (cons 0 0 (cons 4498114757760 0 nil))))))))))))
    (cons 0 1663742350296 (cons 0 0 (cons 16657565922972 0 (cons 0 0 (cons 0 44759257817040 (cons 0 0 (cons 51722826326964 0 (cons 0 0 (cons 0 28154363783832 (cons 0 0 (cons 6793812071748 0 (cons 0 0 (cons 0 518748100416 (cons 0 0 (cons 0 78092270100 nil)))))))))))))))
    (cons 0 0 (cons 0 87131585005920 (cons 0 0 (cons 292377459254400 0 (cons 0 0 (cons 0 358840982485440 (cons 0 0 (cons 193574041989120 0 (cons 0 0 (cons 0 44477048509920 (cons 0 0 (cons 4498114757760 0 nil))))))))))))
    (cons 0 1663742350296 (cons 0 0 (cons 16657565922972 0 (cons 0 0 (cons 0 44759257817040 (cons 0 0 (cons 51722826326964 0 (cons 0 0 (cons 0 28154363783832 (cons 0 0 (cons 6793812071748 0 (cons 0 0 (cons 0 518748100416 (cons 0 0 (cons 0 78092270100 nil)))))))))))))))
    nil
    (cons 0 0 (cons 615895 0 (cons 0 0 (cons 3574 0 nil))))
    (cons 5000 0 (cons 0 0 (cons 0 21235 (cons 0 0 (cons 35085 0 (cons 0 0 (cons 0 27990 (cons 0 0 (cons 10810 0 (cons 0 0 (cons 0 1815 (cons 0 0 (cons 145 0 nil)))))))))))))
    (cons 0 0 (cons 0 80892 (cons 0 0 (cons 190548 0 (cons 0 0 (cons 0 142596 (cons 0 0 (cons 37116 0 (cons 0 0 (cons 0 4176 nil))))))))))
    certI00 = true := by decide +kernel

theorem zeroIm : ∀ u₁ v₁ o₁ u₂ v₂ o₂ o₀, IsRealMode (5 / 3) u₁ v₁ o₁ → IsRealMode (2 * (5 / 3)) u₂ v₂ o₂ → ContDiff ℝ 1 o₀ → ZeroNearWalls o₀ →
    0 ≤ (∫ y in (-1 : ℝ)..1, (100 / 2151 * deriv o₀ y ^ 2 / 2 - 1 / 20000 * o₀ y ^ 2 / 2 + densR (100 / 2151) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (100 / 2151) (1 / 20000) (fun _ => 1) (fun y => 1391 / 100000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun y => 1391 / 100000 * Roll.R₁ y) (fun y => 1391 / 100000 * Roll.B y) (fun _ => 0) o₀ v₁ o₁ y -
      linkR (fun y => 1391 / 100000 * Roll.R₁ y) (fun y => 1391 / 100000 * Roll.B y) v₁ o₁ v₂ o₂ y)) + 1 / 5 * (∫ y in (-1 : ℝ)..1, (Roll.R y * v₁ y + Roll.R₁ y / (5 / 3) * o₁ y)) ^ 2 := by
  intro u₁ v₁ o₁ u₂ v₂ o₂ o₀ h₁ h₂ hs hz
  have h := zero_modes_nonneg h₁ h₂ (o₀ := o₀) hs hz (d := 6) (by norm_num)
    (uo₁ := nil) (uo₂ := nil) checkI00 (N := 1393848000000000) (ν := 100 / 2151) (r := 1 / 20000) (c := 30000) (K := 1 / 5) (q := 0) (W := fun _ => 1)
    (s := fun y => 1391 / 100000 * Roll.σ y) (T := fun y => 1391 / 100000 * Roll.R₁ y) (B := fun y => 1391 / 100000 * Roll.B y) (T₀ := fun y => 1391 / 100000 * Roll.R₁ y) (B₀ := fun y => 1391 / 100000 * Roll.B y) (V := Roll.R) (Z := fun y => Roll.R₁ y / (5 / 3))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩ (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) Roll.continuous_R (Roll.continuous_R₁.div_const _) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by simp only [ev_cons, ev_nil]; norm_num)
  simpa only [zero_mul, sub_zero] using h

end ShearStability.Cert.BoxD
