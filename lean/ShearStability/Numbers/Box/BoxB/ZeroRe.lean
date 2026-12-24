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

namespace ShearStability.Cert.BoxB

open Row

noncomputable def certR00 : Form :=
  .cons 0 1 (cons 1223246687 0 (cons 0 0 (cons 0 3057410986 (cons 0 0 (cons 3100462734 0 nil))))) <|
  .cons 0 2 (cons 0 262801159 (cons 0 0 (cons 0 2272755691 (cons 0 0 (cons 792704851 0 nil))))) <|
  .cons 0 3 (cons 0 0 (cons 0 3012075700 (cons 0 0 (cons 3786199164 0 nil)))) <|
  .cons 0 4 (cons 0 0 (cons 415197522 0 (cons 0 0 (cons 0 809109737 nil)))) <|
  .cons 0 5 (cons 0 0 (cons 214659803 0 (cons 0 0 (cons 77319316 0 nil)))) <|
  .cons 0 6 (cons 328687980 0 (cons 0 0 (cons 0 4452542244 (cons 0 0 (cons 3571490057 0 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 17829161016747 0 (cons 0 0 (cons 3585079269659 0 nil)))) <|
  .cons 1 2 (cons 0 0 (cons 0 19865846196263 (cons 0 0 (cons 25890489723816 0 nil)))) <|
  .cons 1 3 (cons 16196765896000 0 (cons 0 0 (cons 43497333528142 0 (cons 0 0 (cons 0 3467850925350 nil))))) <|
  .cons 1 4 (cons 0 2494998701366 (cons 0 0 (cons 13946867195808 0 (cons 0 0 (cons 0 13020860504241 nil))))) <|
  .cons 1 5 (cons 0 2968511839398 (cons 0 0 (cons 700098953311 0 (cons 0 0 (cons 3874359729424 0 nil))))) <|
  .cons 1 6 (cons 0 0 (cons 13718033569380 0 (cons 0 0 (cons 0 18014849586495 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 14190862200248 0 (cons 0 0 (cons 0 2212108818231 nil)))) <|
  .cons 2 3 (cons 1002097691807 0 (cons 0 0 (cons 0 14910812240427 (cons 0 0 (cons 22826334674381 0 nil))))) <|
  .cons 2 4 (cons 0 3645016951682 (cons 0 0 (cons 29681224344431 0 (cons 0 0 (cons 0 29404090984833 nil))))) <|
  .cons 2 5 (cons 0 4056968037866 (cons 0 0 (cons 1144573546972 0 (cons 0 0 (cons 5753191012004 0 nil))))) <|
  .cons 2 6 (cons 0 0 (cons 26061092021421 0 (cons 0 0 (cons 0 33061105708005 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 51151841533200 0 (cons 0 0 (cons 4200537401621 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 0 181415633118 (cons 0 0 (cons 0 1709261202153 nil)))) <|
  .cons 3 5 (cons 0 0 (cons 0 1288468785784 (cons 0 0 (cons 3070695268290 0 nil)))) <|
  .cons 3 6 (cons 0 3017039919511 (cons 0 0 (cons 0 13563969405103 (cons 0 0 (cons 12452405559378 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 6716736490723 0 (cons 0 0 (cons 0 2944449912177 nil)))) <|
  .cons 4 5 (cons 0 0 (cons 0 6454123595868 (cons 0 0 (cons 7112553494012 0 nil)))) <|
  .cons 4 6 (cons 10165954050411 0 (cons 0 0 (cons 23277630102525 0 (cons 0 0 (cons 0 13936679712000 nil))))) <|
  .cons 5 5 (cons 0 0 (cons 9860005558229 0 (cons 0 0 (cons 2918054328427 0 nil)))) <|
  .cons 5 6 (cons 11472859121417 0 (cons 0 0 (cons 0 28171896804785 (cons 0 0 (cons 20033005774724 0 nil))))) <|
  .cons 6 6 (cons 0 0 (cons 58142447793752 0 (cons 0 0 (cons 0 16013312855551 nil)))) <|
  .cons 7 7 (cons 0 0 (cons 3674703116699 0 (cons 0 0 (cons 0 726340256 nil)))) <|
  .nil

theorem checkR00 : check8 1024 18 41472000000000 1 5 10 [8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]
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
    nil
    nil
    (cons 836006400 0 (cons 0 0 (cons 0 3344025600 (cons 0 0 (cons 5016038400 0 (cons 0 0 (cons 0 3344025600 (cons 0 0 (cons 836006400 0 nil)))))))))
    (cons 0 0 (cons 55680 0 (cons 0 0 (cons 111609 0 nil))))
    (cons 5000 0 (cons 0 0 (cons 0 21235 (cons 0 0 (cons 35085 0 (cons 0 0 (cons 0 27990 (cons 0 0 (cons 10810 0 (cons 0 0 (cons 0 1815 (cons 0 0 (cons 145 0 nil)))))))))))))
    (cons 0 0 (cons 0 40446 (cons 0 0 (cons 95274 0 (cons 0 0 (cons 0 71298 (cons 0 0 (cons 18558 0 (cons 0 0 (cons 0 2088 nil))))))))))
    certR00 = true := by decide +kernel

theorem zeroRe : ∀ u₁ v₁ o₁ u₂ v₂ o₂, IsRealMode (5 / 3) u₁ v₁ o₁ → IsRealMode (2 * (5 / 3)) u₂ v₂ o₂ →
    0 ≤ (∫ y in (-1 : ℝ)..1, (densR (25 / 591) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (25 / 591) (1 / 20000) (fun _ => 1) (fun y => 371 / 4000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun y => 371 / 4000 * Roll.R₁ y) (fun y => 371 / 4000 * Roll.B y) v₁ o₁ v₂ o₂ y - 2419 / 78800000 * v₁ y ^ 2)) + 6050847 / 78800000 * (∫ y in (-1 : ℝ)..1, (Roll.R y * v₁ y + Roll.R₁ y / (5 / 3) * o₁ y)) ^ 2 := by
  intro u₁ v₁ o₁ u₂ v₂ o₂ h₁ h₂
  have h := zero_modes_nonneg h₁ h₂ (o₀ := fun _ => 0) contDiff_const ⟨0, one_pos, fun _ _ => rfl⟩ (d := 3) (by norm_num)
    (uo₁ := nil) (uo₂ := nil) checkR00 (N := 245099520000000) (ν := 25 / 591) (r := 1 / 20000) (c := 15000) (K := 6050847 / 78800000) (q := 2419 / 78800000) (W := fun _ => 1)
    (s := fun y => 371 / 4000 * Roll.σ y) (T := fun y => 371 / 4000 * Roll.R₁ y) (B := fun y => 371 / 4000 * Roll.B y) (T₀ := fun _ => 0) (B₀ := fun _ => 0) (V := Roll.R) (Z := fun y => Roll.R₁ y / (5 / 3))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩ (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) Roll.continuous_R (Roll.continuous_R₁.div_const _) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by simp only [ev_cons, ev_nil]; norm_num)
  have e : ∀ y : ℝ, 25 / 591 * deriv (fun _ : ℝ => (0 : ℝ)) y ^ 2 / 2 - 1 / 20000 * (0 : ℝ) ^ 2 / 2 + densR (25 / 591) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (25 / 591) (1 / 20000) (fun _ => 1) (fun y => 371 / 4000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) v₁ o₁ y -
      linkR (fun y => 371 / 4000 * Roll.R₁ y) (fun y => 371 / 4000 * Roll.B y) v₁ o₁ v₂ o₂ y - 2419 / 78800000 * v₁ y ^ 2 =
      densR (25 / 591) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (25 / 591) (1 / 20000) (fun _ => 1) (fun y => 371 / 4000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun y => 371 / 4000 * Roll.R₁ y) (fun y => 371 / 4000 * Roll.B y) v₁ o₁ v₂ o₂ y - 2419 / 78800000 * v₁ y ^ 2 := by
    intro y
    simp only [deriv_const, linkR]
    ring
  simp only [e] at h
  exact h

end ShearStability.Cert.BoxB
