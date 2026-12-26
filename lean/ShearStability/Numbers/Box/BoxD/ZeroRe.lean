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

namespace ShearStability.Cert.BoxD

open Row

noncomputable def certR00 : Form :=
  .cons 0 1 (cons 447305994 0 (cons 0 0 (cons 0 1322063359 (cons 0 0 (cons 1748062917 0 nil))))) <|
  .cons 0 2 (cons 0 375742256 (cons 0 0 (cons 0 1685171596 (cons 0 0 (cons 1219115198 0 nil))))) <|
  .cons 0 3 (cons 0 0 (cons 0 2826348351 (cons 0 0 (cons 4091317072 0 nil)))) <|
  .cons 0 4 (cons 0 0 (cons 116183621 0 (cons 0 0 (cons 0 167367567 nil)))) <|
  .cons 0 5 (cons 0 0 (cons 64130181 0 (cons 0 0 (cons 5642104 0 nil)))) <|
  .cons 0 6 (cons 111583097 0 (cons 0 0 (cons 0 1301434729 (cons 0 0 (cons 1123803098 0 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 29487056994743 0 (cons 0 0 (cons 3218693378395 0 nil)))) <|
  .cons 1 2 (cons 0 0 (cons 0 49579901435863 (cons 0 0 (cons 60076236322869 0 nil)))) <|
  .cons 1 3 (cons 42583342408364 0 (cons 0 0 (cons 161050690944427 0 (cons 0 0 (cons 0 36951665372384 nil))))) <|
  .cons 1 4 (cons 0 626254941212 (cons 0 0 (cons 3391855846432 0 (cons 0 0 (cons 0 3076803338412 nil))))) <|
  .cons 1 5 (cons 0 793053031867 (cons 0 0 (cons 0 1619229960968 (cons 0 0 (cons 3123338782070 0 nil))))) <|
  .cons 1 6 (cons 0 0 (cons 3605525413937 0 (cons 0 0 (cons 0 4876625435585 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 122458346123774 0 (cons 0 0 (cons 0 32754419166766 nil)))) <|
  .cons 2 3 (cons 0 24229667361099 (cons 0 0 (cons 14485808974408 0 (cons 0 0 (cons 67792150424063 0 nil))))) <|
  .cons 2 4 (cons 0 1993455759523 (cons 0 0 (cons 14760821399821 0 (cons 0 0 (cons 0 14139012622172 nil))))) <|
  .cons 2 5 (cons 0 2361644896033 (cons 0 0 (cons 248555151163 0 (cons 0 0 (cons 3923419402964 0 nil))))) <|
  .cons 2 6 (cons 0 0 (cons 17706013419469 0 (cons 0 0 (cons 0 22309068931948 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 356945477002523 0 (cons 0 0 (cons 0 27514228066074 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 664987432679 0 (cons 0 0 (cons 0 1208273253561 nil)))) <|
  .cons 3 5 (cons 0 0 (cons 0 4823612102402 (cons 0 0 (cons 6308767441113 0 nil)))) <|
  .cons 3 6 (cons 0 3173111237640 (cons 0 0 (cons 0 6664434511333 (cons 0 0 (cons 8358896639003 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 10365899575733 0 (cons 0 0 (cons 0 4105232664638 nil)))) <|
  .cons 4 5 (cons 0 0 (cons 0 19341519483916 (cons 0 0 (cons 20896645737445 0 nil)))) <|
  .cons 4 6 (cons 33513990172381 0 (cons 0 0 (cons 73797141383295 0 (cons 0 0 (cons 0 42067840769945 nil))))) <|
  .cons 5 5 (cons 0 0 (cons 56416661335323 0 (cons 0 0 (cons 23078190843291 0 nil)))) <|
  .cons 5 6 (cons 67880982767486 0 (cons 0 0 (cons 0 165058240045350 (cons 0 0 (cons 109049269080563 0 nil))))) <|
  .cons 6 6 (cons 0 0 (cons 357533582956388 0 (cons 0 0 (cons 0 85690271219292 nil)))) <|
  .cons 7 7 (cons 0 0 (cons 22305488070359 0 (cons 0 0 (cons 0 3683528582 nil)))) <|
  .nil

theorem checkR00 : check8 1024 18 259200000000000 1 10 20 [11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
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
    nil
    nil
    (cons 337500000 0 (cons 0 0 (cons 0 1350000000 (cons 0 0 (cons 2025000000 0 (cons 0 0 (cons 0 1350000000 (cons 0 0 (cons 337500000 0 nil)))))))))
    (cons 0 0 (cons 29235 0 (cons 0 0 (cons 38279 0 nil))))
    (cons 5000 0 (cons 0 0 (cons 0 21235 (cons 0 0 (cons 35085 0 (cons 0 0 (cons 0 27990 (cons 0 0 (cons 10810 0 (cons 0 0 (cons 0 1815 (cons 0 0 (cons 145 0 nil)))))))))))))
    (cons 0 0 (cons 0 80892 (cons 0 0 (cons 190548 0 (cons 0 0 (cons 0 142596 (cons 0 0 (cons 37116 0 (cons 0 0 (cons 0 4176 nil))))))))))
    certR00 = true := by decide +kernel

theorem zeroRe : ∀ u₁ v₁ o₁ u₂ v₂ o₂, IsRealMode (5 / 3) u₁ v₁ o₁ → IsRealMode (2 * (5 / 3)) u₂ v₂ o₂ →
    0 ≤ (∫ y in (-1 : ℝ)..1, (densR (100 / 2151) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (100 / 2151) (1 / 20000) (fun _ => 1) (fun y => 1391 / 100000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun y => 1391 / 100000 * Roll.R₁ y) (fun y => 1391 / 100000 * Roll.B y) v₁ o₁ v₂ o₂ y - 1 / 114720 * v₁ y ^ 2)) + 1041931 / 47800000 * (∫ y in (-1 : ℝ)..1, (Roll.R y * v₁ y + Roll.R₁ y / (5 / 3) * o₁ y)) ^ 2 := by
  intro u₁ v₁ o₁ u₂ v₂ o₂ h₁ h₂
  have h := zero_modes_nonneg h₁ h₂ (o₀ := fun _ => 0) contDiff_const ⟨0, one_pos, fun _ _ => rfl⟩ (d := 6) (by norm_num)
    (uo₁ := nil) (uo₂ := nil) checkR00 (N := 1393848000000000) (ν := 100 / 2151) (r := 1 / 20000) (c := 30000) (K := 1041931 / 47800000) (q := 1 / 114720) (W := fun _ => 1)
    (s := fun y => 1391 / 100000 * Roll.σ y) (T := fun y => 1391 / 100000 * Roll.R₁ y) (B := fun y => 1391 / 100000 * Roll.B y) (T₀ := fun _ => 0) (B₀ := fun _ => 0) (V := Roll.R) (Z := fun y => Roll.R₁ y / (5 / 3))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩ (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) Roll.continuous_R (Roll.continuous_R₁.div_const _) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by simp only [ev_cons, ev_nil]; norm_num)
  have e : ∀ y : ℝ, 100 / 2151 * deriv (fun _ : ℝ => (0 : ℝ)) y ^ 2 / 2 - 1 / 20000 * (0 : ℝ) ^ 2 / 2 + densR (100 / 2151) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (100 / 2151) (1 / 20000) (fun _ => 1) (fun y => 1391 / 100000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) v₁ o₁ y -
      linkR (fun y => 1391 / 100000 * Roll.R₁ y) (fun y => 1391 / 100000 * Roll.B y) v₁ o₁ v₂ o₂ y - 1 / 114720 * v₁ y ^ 2 =
      densR (100 / 2151) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (100 / 2151) (1 / 20000) (fun _ => 1) (fun y => 1391 / 100000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun y => 1391 / 100000 * Roll.R₁ y) (fun y => 1391 / 100000 * Roll.B y) v₁ o₁ v₂ o₂ y - 1 / 114720 * v₁ y ^ 2 := by
    intro y
    simp only [deriv_const, linkR]
    ring
  simp only [e] at h
  exact h

end ShearStability.Cert.BoxD
