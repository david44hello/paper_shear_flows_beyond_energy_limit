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

namespace ShearStability.Cert.BoxC

open Row

noncomputable def certR00 : Form :=
  .cons 0 1 (cons 872561238 0 (cons 0 0 (cons 0 2141240501 (cons 0 0 (cons 2503933193 0 nil))))) <|
  .cons 0 2 (cons 0 247296214 (cons 0 0 (cons 0 1628406217 (cons 0 0 (cons 767626063 0 nil))))) <|
  .cons 0 3 (cons 0 0 (cons 0 2214713513 (cons 0 0 (cons 3024857295 0 nil)))) <|
  .cons 0 4 (cons 0 0 (cons 272264745 0 (cons 0 0 (cons 0 427034200 nil)))) <|
  .cons 0 5 (cons 0 0 (cons 102096707 0 (cons 0 0 (cons 297142 0 nil)))) <|
  .cons 0 6 (cons 136498124 0 (cons 0 0 (cons 0 1764562422 (cons 0 0 (cons 1469831054 0 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 28202570447566 0 (cons 0 0 (cons 4979424300053 0 nil)))) <|
  .cons 1 2 (cons 0 0 (cons 0 28100970625623 (cons 0 0 (cons 35186371044025 0 nil)))) <|
  .cons 1 3 (cons 21842344971707 0 (cons 0 0 (cons 78548924927856 0 (cons 0 0 (cons 0 15122756390970 nil))))) <|
  .cons 1 4 (cons 0 1408483882909 (cons 0 0 (cons 7898825640231 0 (cons 0 0 (cons 0 7157269671202 nil))))) <|
  .cons 1 5 (cons 0 1019510686954 (cons 0 0 (cons 0 1675371440952 (cons 0 0 (cons 3515721323593 0 nil))))) <|
  .cons 1 6 (cons 0 0 (cons 5153108343490 0 (cons 0 0 (cons 0 6563933306499 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 27019024093666 0 (cons 0 0 (cons 0 5715646084559 nil)))) <|
  .cons 2 3 (cons 0 4456118878294 (cons 0 0 (cons 0 3380909531803 (cons 0 0 (cons 22645450640961 0 nil))))) <|
  .cons 2 4 (cons 0 2182145596504 (cons 0 0 (cons 16850492557643 0 (cons 0 0 (cons 0 16321073930824 nil))))) <|
  .cons 2 5 (cons 0 1476244552693 (cons 0 0 (cons 218282631314 0 (cons 0 0 (cons 2359480617309 0 nil))))) <|
  .cons 2 6 (cons 0 0 (cons 11610252300123 0 (cons 0 0 (cons 0 14663495539931 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 87196772971097 0 (cons 0 0 (cons 0 3472786550582 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 723047294554 0 (cons 0 0 (cons 0 1402100161881 nil)))) <|
  .cons 3 5 (cons 0 0 (cons 0 2514701261306 (cons 0 0 (cons 3431293179831 0 nil)))) <|
  .cons 3 6 (cons 0 1925643610497 (cons 0 0 (cons 0 4296338646434 (cons 0 0 (cons 5281319075603 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 10331183082155 0 (cons 0 0 (cons 0 4136034321140 nil)))) <|
  .cons 4 5 (cons 0 0 (cons 0 9959505786740 (cons 0 0 (cons 10793659857904 0 nil)))) <|
  .cons 4 6 (cons 16558541514875 0 (cons 0 0 (cons 36888476596121 0 (cons 0 0 (cons 0 21146650085765 nil))))) <|
  .cons 5 5 (cons 0 0 (cons 14273281790880 0 (cons 0 0 (cons 5515063971810 0 nil)))) <|
  .cons 5 6 (cons 17425184974759 0 (cons 0 0 (cons 0 42615309001404 (cons 0 0 (cons 28473012505981 0 nil))))) <|
  .cons 6 6 (cons 0 0 (cons 89600305218913 0 (cons 0 0 (cons 0 22040611534857 nil)))) <|
  .cons 7 7 (cons 0 0 (cons 5622748189526 0 (cons 0 0 (cons 0 977512935 nil)))) <|
  .nil

theorem checkR00 : check8 256 18 64800000000000 1 5 10 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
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
    nil
    nil
    (cons 615960000 0 (cons 0 0 (cons 0 2463840000 (cons 0 0 (cons 3695760000 0 (cons 0 0 (cons 0 2463840000 (cons 0 0 (cons 615960000 0 nil)))))))))
    (cons 0 0 (cons 43204 0 (cons 0 0 (cons 80056 0 nil))))
    (cons 5000 0 (cons 0 0 (cons 0 21235 (cons 0 0 (cons 35085 0 (cons 0 0 (cons 0 27990 (cons 0 0 (cons 10810 0 (cons 0 0 (cons 0 1815 (cons 0 0 (cons 145 0 nil)))))))))))))
    (cons 0 0 (cons 0 40446 (cons 0 0 (cons 95274 0 (cons 0 0 (cons 0 71298 (cons 0 0 (cons 18558 0 (cons 0 0 (cons 0 2088 nil))))))))))
    certR00 = true := by decide +kernel

theorem zeroRe : ∀ u₁ v₁ o₁ u₂ v₂ o₂, IsRealMode (5 / 3) u₁ v₁ o₁ → IsRealMode (2 * (5 / 3)) u₂ v₂ o₂ →
    0 ≤ (∫ y in (-1 : ℝ)..1, (densR (25 / 552) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (25 / 552) (1 / 20000) (fun _ => 1) (fun y => 1597 / 50000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun y => 1597 / 50000 * Roll.R₁ y) (fun y => 1597 / 50000 * Roll.B y) v₁ o₁ v₂ o₂ y - 1711 / 110400000 * v₁ y ^ 2)) + 5706723 / 147200000 * (∫ y in (-1 : ℝ)..1, (Roll.R y * v₁ y + Roll.R₁ y / (5 / 3) * o₁ y)) ^ 2 := by
  intro u₁ v₁ o₁ u₂ v₂ o₂ h₁ h₂
  have h := zero_modes_nonneg h₁ h₂ (o₀ := fun _ => 0) contDiff_const ⟨0, one_pos, fun _ _ => rfl⟩ (d := 3) (by norm_num)
    (uo₁ := nil) (uo₂ := nil) checkR00 (N := 357696000000000) (ν := 25 / 552) (r := 1 / 20000) (c := 15000) (K := 5706723 / 147200000) (q := 1711 / 110400000) (W := fun _ => 1)
    (s := fun y => 1597 / 50000 * Roll.σ y) (T := fun y => 1597 / 50000 * Roll.R₁ y) (B := fun y => 1597 / 50000 * Roll.B y) (T₀ := fun _ => 0) (B₀ := fun _ => 0) (V := Roll.R) (Z := fun y => Roll.R₁ y / (5 / 3))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩
    (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring⟩ (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) Roll.continuous_R (Roll.continuous_R₁.div_const _) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by intro y; simp only [ev_cons, ev_nil, Roll.σ, Roll.R, Roll.R₁, Roll.B]; push_cast; ring) (by simp only [ev_cons, ev_nil]; norm_num)
  have e : ∀ y : ℝ, 25 / 552 * deriv (fun _ : ℝ => (0 : ℝ)) y ^ 2 / 2 - 1 / 20000 * (0 : ℝ) ^ 2 / 2 + densR (25 / 552) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (25 / 552) (1 / 20000) (fun _ => 1) (fun y => 1597 / 50000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) v₁ o₁ y -
      linkR (fun y => 1597 / 50000 * Roll.R₁ y) (fun y => 1597 / 50000 * Roll.B y) v₁ o₁ v₂ o₂ y - 1711 / 110400000 * v₁ y ^ 2 =
      densR (25 / 552) (1 / 20000) (fun _ => 1) (fun _ => 0) (5 / 3) u₁ v₁ o₁ y +
      densR (25 / 552) (1 / 20000) (fun _ => 1) (fun y => 1597 / 50000 * Roll.σ y) (2 * (5 / 3)) u₂ v₂ o₂ y - linkR (fun y => 1597 / 50000 * Roll.R₁ y) (fun y => 1597 / 50000 * Roll.B y) v₁ o₁ v₂ o₂ y - 1711 / 110400000 * v₁ y ^ 2 := by
    intro y
    simp only [deriv_const, linkR]
    ring
  simp only [e] at h
  exact h

end ShearStability.Cert.BoxC
