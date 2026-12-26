-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Zero

/-!
# The certificate for the modes without streamwise wave, real part
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxA

open Row

noncomputable def certR00 : Form :=
  .cons 0 1 (cons 2357019076 0 (cons 0 0 (cons 0 5900421622 (cons 0 0 (cons 6052517554 0 nil))))) <|
  .cons 0 2 (cons 0 4020212172 (cons 0 0 (cons 0 30176042525 (cons 0 0 (cons 9996869043 0 nil))))) <|
  .cons 0 3 (cons 0 0 (cons 0 39801626409 (cons 0 0 (cons 51917655963 0 nil)))) <|
  .cons 0 4 (cons 0 0 (cons 693858525 0 (cons 0 0 (cons 0 1580100518 nil)))) <|
  .cons 0 5 (cons 0 0 (cons 2614406353 0 (cons 0 0 (cons 3526362789 0 nil)))) <|
  .cons 0 6 (cons 5794694111 0 (cons 0 0 (cons 0 74016492819 (cons 0 0 (cons 60110984797 0 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 29823835485465 0 (cons 0 0 (cons 2380352654820 0 nil)))) <|
  .cons 1 2 (cons 0 0 (cons 0 200988798356194 (cons 0 0 (cons 267936188815604 0 nil)))) <|
  .cons 1 3 (cons 204041023611442 0 (cons 0 0 (cons 424618504410259 0 (cons 0 0 (cons 0 21101932373125 nil))))) <|
  .cons 1 4 (cons 0 5176338092533 (cons 0 0 (cons 28390308450064 0 (cons 0 0 (cons 0 26652253853000 nil))))) <|
  .cons 1 5 (cons 0 54431891147585 (cons 0 0 (cons 75786500146422 0 (cons 0 0 (cons 0 1213183180042 nil))))) <|
  .cons 1 6 (cons 0 0 (cons 248837023833859 0 (cons 0 0 (cons 0 328576800502096 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 999553339333247 0 (cons 0 0 (cons 0 144439357799042 nil)))) <|
  .cons 2 3 (cons 364640542268872 0 (cons 0 0 (cons 0 1766505660011259 (cons 0 0 (cons 2019770839314844 0 nil))))) <|
  .cons 2 4 (cons 0 51621305663866 (cons 0 0 (cons 420871182846312 0 (cons 0 0 (cons 0 421060473840994 nil))))) <|
  .cons 2 5 (cons 0 505818107057577 (cons 0 0 (cons 131010916208727 0 (cons 0 0 (cons 781342742304798 0 nil))))) <|
  .cons 2 6 (cons 0 0 (cons 3126740986771204 0 (cons 0 0 (cons 0 3922045744330680 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 3847252230037278 0 (cons 0 0 (cons 421647261189030 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 0 14830044209298 (cons 0 0 (cons 0 13795071471889 nil)))) <|
  .cons 3 5 (cons 0 0 (cons 342430475473817 0 (cons 0 0 (cons 0 196795318522358 nil)))) <|
  .cons 3 6 (cons 0 323300287847392 (cons 0 0 (cons 0 1509578827193726 (cons 0 0 (cons 1316921265459782 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 10602929249729 0 (cons 0 0 (cons 0 5253414371901 nil)))) <|
  .cons 4 5 (cons 0 0 (cons 0 67235880126560 (cons 0 0 (cons 74198078286810 0 nil)))) <|
  .cons 4 6 (cons 107866052209368 0 (cons 0 0 (cons 227984221064238 0 (cons 0 0 (cons 0 142307791853807 nil))))) <|
  .cons 5 5 (cons 0 0 (cons 810185541765945 0 (cons 0 0 (cons 177899401296230 0 nil)))) <|
  .cons 5 6 (cons 785391639850823 0 (cons 0 0 (cons 0 1830565619768752 (cons 0 0 (cons 1364759951581294 0 nil))))) <|
  .cons 6 6 (cons 0 0 (cons 4206409424862126 0 (cons 0 0 (cons 0 1139525041857632 nil)))) <|
  .cons 7 7 (cons 0 0 (cons 283515697915832 0 (cons 0 0 (cons 0 58720632087 nil)))) <|
  .nil

theorem checkR00 : check8 1024 18 3175200000000000 1 35 70 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]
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
    nil
    nil
    (cons 1643580000 0 (cons 0 0 (cons 0 6574320000 (cons 0 0 (cons 9861480000 0 (cons 0 0 (cons 0 6574320000 (cons 0 0 (cons 1643580000 0 nil)))))))))
    (cons 0 0 (cons 116257 0 (cons 0 0 (cons 212647 0 nil))))
    (cons 5000 0 (cons 0 0 (cons 0 21235 (cons 0 0 (cons 35085 0 (cons 0 0 (cons 0 27990 (cons 0 0 (cons 10810 0 (cons 0 0 (cons 0 1815 (cons 0 0 (cons 145 0 nil)))))))))))))
    (cons 0 0 (cons 0 283122 (cons 0 0 (cons 666918 0 (cons 0 0 (cons 0 499086 (cons 0 0 (cons 129906 0 (cons 0 0 (cons 0 14616 nil))))))))))
    certR00 = true := by decide +kernel

theorem zeroRe : ∀ u₁ v₁ o₁ u₂ v₂ o₂, IsRealMode (5 / 3) u₁ v₁ o₁ → IsRealMode (2 * (5 / 3)) u₂ v₂ o₂ →
    0 ≤ (∫ y in (-1 : ℝ)..1, (densR (50 / 1213) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (50 / 1213) (1 / 20000) (fun _ => 1) (fun y => 6309 / 50000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun y => 6309 / 50000 * Roll.R₁ y) (fun y => 6309 / 50000 * Roll.B y) v₁ o₁ v₂ o₂ y - 9131 / 242600000 * v₁ y ^ 2)) + 45682461 / 485200000 * (∫ y in (-1 : ℝ)..1, (Roll.R y * v₁ y + Roll.R₁ y / (5 / 3) * o₁ y)) ^ 2 := by
  intro u₁ v₁ o₁ u₂ v₂ o₂ h₁ h₂
  have h := zero_modes_nonneg h₁ h₂ (o₀ := fun _ => 0) contDiff_const ⟨0, one_pos, fun _ _ => rfl⟩ (d := 21) (by norm_num)
    (uo₁ := nil) (uo₂ := nil) checkR00 (N := 19257588000000000) (ν := 50 / 1213) (r := 1 / 20000) (c := 105000) (K := 45682461 / 485200000) (q := 9131 / 242600000) (W := fun _ => 1)
    (s := fun y => 6309 / 50000 * Roll.σ y) (T := fun y => 6309 / 50000 * Roll.R₁ y) (B := fun y => 6309 / 50000 * Roll.B y) (T₀ := fun _ => 0) (B₀ := fun _ => 0) (V := Roll.R) (Z := fun y => Roll.R₁ y / (5 / 3))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩ (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) Roll.continuous_R (Roll.continuous_R₁.div_const _) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by simp only [ev_cons, ev_nil]; norm_num)
  have e : ∀ y : ℝ, 50 / 1213 * deriv (fun _ : ℝ => (0 : ℝ)) y ^ 2 / 2 - 1 / 20000 * (0 : ℝ) ^ 2 / 2 + densR (50 / 1213) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (50 / 1213) (1 / 20000) (fun _ => 1) (fun y => 6309 / 50000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) v₁ o₁ y -
      linkR (fun y => 6309 / 50000 * Roll.R₁ y) (fun y => 6309 / 50000 * Roll.B y) v₁ o₁ v₂ o₂ y - 9131 / 242600000 * v₁ y ^ 2 =
      densR (50 / 1213) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (50 / 1213) (1 / 20000) (fun _ => 1) (fun y => 6309 / 50000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun y => 6309 / 50000 * Roll.R₁ y) (fun y => 6309 / 50000 * Roll.B y) v₁ o₁ v₂ o₂ y - 9131 / 242600000 * v₁ y ^ 2 := by
    intro y
    simp only [deriv_const, linkR]
    ring
  simp only [e] at h
  exact h

end ShearStability.Cert.BoxA
