-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxB.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 5
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxB

open Row

noncomputable def certD40 : Form :=
  .cons 0 0 (cons 0 0 (cons 92269295 0 (cons 0 0 (cons 0 18715051 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 84783297 (cons 0 0 (cons 84784511 0 nil)))) <|
  .cons 0 3 (cons 271983124 0 (cons 0 0 (cons 531623671 0 (cons 0 0 (cons 0 256858558 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 92269295 0 (cons 0 0 (cons 0 18715051 nil)))) <|
  .cons 1 2 (cons 0 271983124 (cons 0 0 (cons 0 531623671 (cons 0 0 (cons 256858558 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 84783297 (cons 0 0 (cons 84784511 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 1146986762 0 (cons 0 0 (cons 337039535 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 1146986762 0 (cons 0 0 (cons 337039535 0 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 0 9134133 (cons 0 0 (cons 487034524 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 0 9134133 (cons 0 0 (cons 487034524 0 nil)))) <|
  .nil

theorem checkD40 : check6 64 14 1800000000 1 12 0 [18, 11, 12, 12, 8, 3]
    (cons 684171092 0 (cons 0 0 (cons 0 3257429243 (cons 0 0 (cons 6767074353 0 (cons 0 0 (cons 0 8326305041 (cons 0 0 (cons 6837073274 0 (cons 0 0 (cons 0 3730287393 (cons 0 0 (cons 1174581177 0 (cons 0 0 (cons 0 148878219 nil))))))))))))))) (cons 14399468100 0 (cons 0 0 (cons 0 28798936200 (cons 0 0 (cons 14399468100 0 nil))))) (cons 6157539828 0 (cons 0 0 (cons 0 17001783531 (cons 0 0 (cons 20742562287 0 (cons 0 0 (cons 0 16449837264 (cons 0 0 (cons 7891422651 0 (cons 0 0 (cons 0 1339903971 nil))))))))))) nil (cons 3546000000 0 (cons 0 0 (cons 0 10638000000 (cons 0 0 (cons 10638000000 0 (cons 0 0 (cons 0 3546000000 nil)))))))
    certD40 = true := by decide +kernel

theorem modeD40 {u v o : ℝ → ℂ} (h : IsMode (1 * 4) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (1 / 20000) (fun _ => 1) (fun y => 2 * (371 / 4000) * Roll.σ y) (1 * 4) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkD40 (N := 10638000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

end ShearStability.Cert.BoxB
