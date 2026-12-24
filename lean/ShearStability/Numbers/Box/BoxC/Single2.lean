-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxC.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 2
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxC

open Row

noncomputable def certA12 : Form :=
  .cons 0 0 (cons 0 0 (cons 3320346 0 (cons 0 0 (cons 0 1009331 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 3639087 (cons 0 0 (cons 3788652 0 nil)))) <|
  .cons 0 3 (cons 1684569 0 (cons 0 0 (cons 2752810 0 (cons 0 0 (cons 0 1552312 nil))))) <|
  .cons 0 4 (cons 6047309 0 (cons 0 0 (cons 18897767 0 (cons 0 0 (cons 0 10518480 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 309187 (cons 0 0 (cons 339097 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 3320346 0 (cons 0 0 (cons 0 1009331 nil)))) <|
  .cons 1 2 (cons 0 1684569 (cons 0 0 (cons 0 2752810 (cons 0 0 (cons 1552312 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 3639087 (cons 0 0 (cons 3788652 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 309187 0 (cons 0 0 (cons 0 339097 nil)))) <|
  .cons 1 5 (cons 6047309 0 (cons 0 0 (cons 18897767 0 (cons 0 0 (cons 0 10518480 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 2023239 0 (cons 0 0 (cons 9705506 0 nil)))) <|
  .cons 2 4 (cons 7697696 0 (cons 0 0 (cons 0 5103096 (cons 0 0 (cons 0 2076124 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 12136258 (cons 0 0 (cons 3201281 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 2023239 0 (cons 0 0 (cons 9705506 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 12136258 0 (cons 0 0 (cons 0 3201281 nil)))) <|
  .cons 3 5 (cons 7697696 0 (cons 0 0 (cons 0 5103096 (cons 0 0 (cons 0 2076124 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 32881891 0 (cons 0 0 (cons 292999 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 32881891 0 (cons 0 0 (cons 292999 0 nil)))) <|
  .nil

theorem checkA12 : check6 64 12 50625000 1 2 10 [18, 11, 12, 9, 7, 7]
    (cons 15732707 0 (cons 0 0 (cons 0 62930828 (cons 0 0 (cons 94396242 0 (cons 0 0 (cons 0 62930828 (cons 0 0 (cons 15732707 0 nil))))))))) (cons 147219363 0 (cons 0 0 (cons 0 294438726 (cons 0 0 (cons 147219363 0 nil))))) (cons 282219363 0 (cons 0 0 (cons 0 564438726 (cons 0 0 (cons 282219363 0 nil))))) (cons 56250000 0 (cons 0 0 (cons 0 112500000 (cons 0 0 (cons 56250000 0 nil))))) (cons 72563850 0 (cons 0 0 (cons 0 104234850 (cons 0 0 (cons 0 234924300 (cons 0 0 (cons 641058300 0 (cons 0 0 (cons 0 559738350 (cons 0 0 (cons 221790150 0 (cons 0 0 (cons 0 36514800 nil)))))))))))))
    certA12 = true := by decide +kernel

theorem modeA12 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 1) (5 / 3 * 2) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (833 / 25000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (2 / 3 * 1) (5 / 3 * 2) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA12 (N := 279450000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA20 : Form :=
  .cons 0 0 (cons 0 0 (cons 18560763 0 (cons 0 0 (cons 0 2420529 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 4874804 (cons 0 0 (cons 4874835 0 nil)))) <|
  .cons 0 3 (cons 17194853 0 (cons 0 0 (cons 46681969 0 (cons 0 0 (cons 0 21598815 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 18560763 0 (cons 0 0 (cons 0 2420529 nil)))) <|
  .cons 1 2 (cons 0 17194853 (cons 0 0 (cons 0 46681969 (cons 0 0 (cons 21598815 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 4874804 (cons 0 0 (cons 4874835 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 51982748 0 (cons 0 0 (cons 0 14614324 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 51982748 0 (cons 0 0 (cons 0 14614324 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 8423909 0 (cons 0 0 (cons 2379722 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 8423909 0 (cons 0 0 (cons 2379722 0 nil)))) <|
  .nil

theorem checkA20 : check6 64 12 50625000 1 4 0 [18, 15, 12, 10, 9]
    (cons 1982707 0 (cons 0 0 (cons 0 7930828 (cons 0 0 (cons 11896242 0 (cons 0 0 (cons 0 7930828 (cons 0 0 (cons 1982707 0 nil))))))))) (cons 40344363 0 (cons 0 0 (cons 0 80688726 (cons 0 0 (cons 40344363 0 nil))))) (cons 17844363 0 (cons 0 0 (cons 0 35688726 (cons 0 0 (cons 17844363 0 nil))))) nil (cons 72563850 0 (cons 0 0 (cons 0 104234850 (cons 0 0 (cons 0 234924300 (cons 0 0 (cons 641058300 0 (cons 0 0 (cons 0 559738350 (cons 0 0 (cons 221790150 0 (cons 0 0 (cons 0 36514800 nil)))))))))))))
    certA20 = true := by decide +kernel

theorem modeA20 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 2) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (833 / 25000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (2 / 3 * 2) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA20 (N := 279450000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA21 : Form :=
  .cons 0 0 (cons 0 0 (cons 4576625 0 (cons 0 0 (cons 0 707214 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 19144123 (cons 0 0 (cons 19766604 0 nil)))) <|
  .cons 0 3 (cons 246172 0 (cons 0 0 (cons 8605919 0 (cons 0 0 (cons 0 815525 nil))))) <|
  .cons 0 4 (cons 0 8687782 (cons 0 0 (cons 26718404 0 (cons 0 0 (cons 0 6878761 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 1836251 (cons 0 0 (cons 2153833 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 4576625 0 (cons 0 0 (cons 0 707214 nil)))) <|
  .cons 1 2 (cons 0 246172 (cons 0 0 (cons 0 8605919 (cons 0 0 (cons 815525 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 19144123 (cons 0 0 (cons 19766604 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 1836251 0 (cons 0 0 (cons 0 2153833 nil)))) <|
  .cons 1 5 (cons 0 8687782 (cons 0 0 (cons 26718404 0 (cons 0 0 (cons 0 6878761 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 12172332 0 (cons 0 0 (cons 485910 0 nil)))) <|
  .cons 2 4 (cons 0 37922014 (cons 0 0 (cons 83931595 0 (cons 0 0 (cons 0 39736906 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 13509319 0 (cons 0 0 (cons 0 31663797 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 12172332 0 (cons 0 0 (cons 485910 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 0 13509319 (cons 0 0 (cons 31663797 0 nil)))) <|
  .cons 3 5 (cons 0 37922014 (cons 0 0 (cons 83931595 0 (cons 0 0 (cons 0 39736906 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 4813305 0 (cons 0 0 (cons 15537723 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 4813305 0 (cons 0 0 (cons 15537723 0 nil)))) <|
  .nil

theorem checkA21 : check6 64 12 50625000 1 4 5 [13, 10, 11, 9, 6, 6, 6, 3]
    (cons 5888957 0 (cons 0 0 (cons 0 23555828 (cons 0 0 (cons 35333742 0 (cons 0 0 (cons 0 23555828 (cons 0 0 (cons 5888957 0 nil))))))))) (cons 75500613 0 (cons 0 0 (cons 0 151001226 (cons 0 0 (cons 75500613 0 nil))))) (cons 88156863 0 (cons 0 0 (cons 0 176313726 (cons 0 0 (cons 88156863 0 nil))))) (cons 56250000 0 (cons 0 0 (cons 0 112500000 (cons 0 0 (cons 56250000 0 nil))))) (cons 72563850 0 (cons 0 0 (cons 0 104234850 (cons 0 0 (cons 0 234924300 (cons 0 0 (cons 641058300 0 (cons 0 0 (cons 0 559738350 (cons 0 0 (cons 221790150 0 (cons 0 0 (cons 0 36514800 nil)))))))))))))
    certA21 = true := by decide +kernel

theorem modeA21 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 2) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (833 / 25000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (2 / 3 * 2) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA21 (N := 279450000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

noncomputable def certA22 : Form :=
  .cons 0 0 (cons 0 0 (cons 2780307 0 (cons 0 0 (cons 0 633482 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 3142120 (cons 0 0 (cons 3256483 0 nil)))) <|
  .cons 0 3 (cons 3094917 0 (cons 0 0 (cons 4453670 0 (cons 0 0 (cons 0 2199948 nil))))) <|
  .cons 0 4 (cons 5746125 0 (cons 0 0 (cons 15415415 0 (cons 0 0 (cons 0 7785420 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 469869 (cons 0 0 (cons 515609 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 2780307 0 (cons 0 0 (cons 0 633482 nil)))) <|
  .cons 1 2 (cons 0 3094917 (cons 0 0 (cons 0 4453670 (cons 0 0 (cons 2199948 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 3142120 (cons 0 0 (cons 3256483 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 469869 0 (cons 0 0 (cons 0 515609 nil)))) <|
  .cons 1 5 (cons 5746125 0 (cons 0 0 (cons 15415415 0 (cons 0 0 (cons 0 7785420 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 3746060 0 (cons 0 0 (cons 10604461 0 nil)))) <|
  .cons 2 4 (cons 7613585 0 (cons 0 0 (cons 0 6435838 (cons 0 0 (cons 0 735578 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 19776036 (cons 0 0 (cons 3197630 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 3746060 0 (cons 0 0 (cons 10604461 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 19776036 0 (cons 0 0 (cons 0 3197630 nil)))) <|
  .cons 3 5 (cons 7613585 0 (cons 0 0 (cons 0 6435838 (cons 0 0 (cons 0 735578 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 25884024 0 (cons 0 0 (cons 5882580 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 25884024 0 (cons 0 0 (cons 5882580 0 nil)))) <|
  .nil

theorem checkA22 : check6 64 12 50625000 1 4 10 [18, 15, 9, 9, 9, 4]
    (cons 17607707 0 (cons 0 0 (cons 0 70430828 (cons 0 0 (cons 105646242 0 (cons 0 0 (cons 0 70430828 (cons 0 0 (cons 17607707 0 nil))))))))) (cons 180969363 0 (cons 0 0 (cons 0 361938726 (cons 0 0 (cons 180969363 0 nil))))) (cons 299094363 0 (cons 0 0 (cons 0 598188726 (cons 0 0 (cons 299094363 0 nil))))) (cons 112500000 0 (cons 0 0 (cons 0 225000000 (cons 0 0 (cons 112500000 0 nil))))) (cons 72563850 0 (cons 0 0 (cons 0 104234850 (cons 0 0 (cons 0 234924300 (cons 0 0 (cons 641058300 0 (cons 0 0 (cons 0 559738350 (cons 0 0 (cons 221790150 0 (cons 0 0 (cons 0 36514800 nil)))))))))))))
    certA22 = true := by decide +kernel

theorem modeA22 {u v o : ℝ → ℂ} (h : IsMode (2 / 3 * 2) (5 / 3 * 2) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 552) (833 / 25000 / 2) (fun y => 1 - h₁ y) (fun _ => 0) (2 / 3 * 2) (5 / 3 * 2) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkA22 (N := 279450000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, h₁]; push_cast; ring⟩

end ShearStability.Cert.BoxC
