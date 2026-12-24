-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Lower

/-!
# Upper bounds for the energy limits of pipes of fixed length

A field with polynomials in `r²` as coefficients gives an upper bound for the energy limit of the pipe that has its wavenumber. There is one field for the axial wavenumber
`0` and one for each of `1`, `5/4` and `15/16`, all with one wave around the axis.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Complex Cert
open scoped ContDiff ComplexConjugate Interval

namespace BoxTrial

open Trial (cx contDiff_cx deriv_cx)

/-- Polynomials of degree at most 5 and their derivatives. -/
noncomputable def q6 (c₀ c₁ c₂ c₃ c₄ c₅ s : ℝ) : ℝ := c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4 + c₅ * s ^ 5
noncomputable def qd6 (c₁ c₂ c₃ c₄ c₅ s : ℝ) : ℝ := c₁ + 2 * c₂ * s + 3 * c₃ * s ^ 2 + 4 * c₄ * s ^ 3 + 5 * c₅ * s ^ 4

theorem hasDerivAt_q6 (c₀ c₁ c₂ c₃ c₄ c₅ s : ℝ) : HasDerivAt (q6 c₀ c₁ c₂ c₃ c₄ c₅) (qd6 c₁ c₂ c₃ c₄ c₅ s) s := by
  have h := ((((hasDerivAt_id s).const_mul c₁).const_add c₀).add ((hasDerivAt_pow 2 s).const_mul c₂)).add ((hasDerivAt_pow 3 s).const_mul c₃) |>.add ((hasDerivAt_pow 4 s).const_mul c₄) |>.add
    ((hasDerivAt_pow 5 s).const_mul c₅)
  exact h.congr_deriv (by simp only [qd6]; push_cast; ring)

theorem contDiff_q6 (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) : ContDiff ℝ ∞ (q6 c₀ c₁ c₂ c₃ c₄ c₅) := by unfold q6; fun_prop


namespace Zero

noncomputable def P : ℝ → ℝ := q6 1 (-163/100) (79/100) (-4/25) 0 0
noncomputable def Q : ℝ → ℝ := q6 0 0 0 0 0 0
noncomputable def M : ℝ → ℝ := q6 (49/120) (-2) (489/200) (-79/75) (1/5) 0
noncomputable def N : ℝ → ℝ := q6 0 0 0 0 0 0
noncomputable def X : ℝ → ℝ := q6 0 0 0 0 0 0
noncomputable def Y : ℝ → ℝ := q6 (-24/25) (51/25) (-3/2) (21/50) 0 0

theorem isProfile : IsProfile 0 (cx P Q) (cx M N) (cx X Y) := by
  refine ⟨contDiff_cx (contDiff_q6 _ _ _ _ _ _) (contDiff_q6 _ _ _ _ _ _), contDiff_cx (contDiff_q6 _ _ _ _ _ _) (contDiff_q6 _ _ _ _ _ _),
    contDiff_cx (contDiff_q6 _ _ _ _ _ _) (contDiff_q6 _ _ _ _ _ _), fun s => ?_⟩
  have d₁ : deriv (cx P Q) s = _ := deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ s) (hasDerivAt_q6 _ _ _ _ _ _ s)
  have d₂ : deriv (cx M N) s = _ := deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ s) (hasDerivAt_q6 _ _ _ _ _ _ s)
  rw [d₁, d₂]
  simp only [cx, P, Q, M, N, X, Y, q6, qd6]
  push_cast; ring

theorem eDens_eq (r : ℝ) : r * eDens (25/2072) 0 (cx P Q) (cx M N) (cx X Y) r =
    (144/6475) * r ^ 1 +
      (-28247/64750) * r ^ 3 +
      (232531/129500) * r ^ 5 +
      (-17296407/5180000) * r ^ 7 +
      (17876017/5180000) * r ^ 9 +
      (-10731633/5180000) * r ^ 11 +
      (234397/323750) * r ^ 13 +
      (-26761/185000) * r ^ 15 +
      (21/1250) * r ^ 17 := by
  rw [eDens_parts (gp := cx P Q) (gm := cx M N) (gx := cx X Y) rfl (deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ _) (hasDerivAt_q6 _ _ _ _ _ _ _)) rfl
    (deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ _) (hasDerivAt_q6 _ _ _ _ _ _ _)) rfl (deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ _) (hasDerivAt_q6 _ _ _ _ _ _ _))]
  simp only [P, Q, M, N, X, Y, q6, qd6]
  ring

theorem integral_neg : ∫ r in (0 : ℝ)..1, r * eDens (25/2072) 0 (cx P Q) (cx M N) (cx X Y) r < 0 := by
  let F : ℝ → ℝ := fun r => (72/6475) * r ^ 2 +
    (-28247/259000) * r ^ 4 +
    (232531/777000) * r ^ 6 +
    (-17296407/41440000) * r ^ 8 +
    (17876017/51800000) * r ^ 10 +
    (-3577211/20720000) * r ^ 12 +
    (234397/4532500) * r ^ 14 +
    (-26761/2960000) * r ^ 16 +
    (7/7500) * r ^ 18
  have h : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt F (r * eDens (25/2072) 0 (cx P Q) (cx M N) (cx X Y) r) r := fun r _ => by
    have h := ((((((((((hasDerivAt_pow 2 r).const_mul (72/6475)).add
      ((hasDerivAt_pow 4 r).const_mul (-28247/259000))).add
      ((hasDerivAt_pow 6 r).const_mul (232531/777000))).add
      ((hasDerivAt_pow 8 r).const_mul (-17296407/41440000))).add
      ((hasDerivAt_pow 10 r).const_mul (17876017/51800000))).add
      ((hasDerivAt_pow 12 r).const_mul (-3577211/20720000))).add
      ((hasDerivAt_pow 14 r).const_mul (234397/4532500))).add
      ((hasDerivAt_pow 16 r).const_mul (-26761/2960000))).add
      ((hasDerivAt_pow 18 r).const_mul (7/7500)))
    refine h.congr_deriv ?_
    rw [eDens_eq]; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((continuous_id.mul (isProfile.continuous_eDens _)).intervalIntegrable _ _)]
  norm_num [F]

theorem wall : cx P Q 1 = 0 ∧ cx M N 1 = 0 ∧ cx X Y 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cx, P, Q, M, N, X, Y, q6] <;> norm_num

end Zero

namespace One

noncomputable def P : ℝ → ℝ := q6 (57/100) (-1119/1000) (743/1000) (-97/500) 0 0
noncomputable def Q : ℝ → ℝ := q6 (-62/125) (86/125) (-187/1000) (-1/200) 0 0
noncomputable def M : ℝ → ℝ := q6 (179/500) (-679/500) (1551/1000) (-313/500) (13/500) (49/1000)
noncomputable def N : ℝ → ℝ := q6 (-23/1000) (149/500) (-117/1000) (-27/100) (113/1000) (-1/1000)
noncomputable def X : ℝ → ℝ := q6 (-109/500) (-51/200) (547/500) (-433/500) (49/200) 0
noncomputable def Y : ℝ → ℝ := q6 (-347/500) (183/100) (-779/500) (427/1000) (-1/200) 0

theorem isProfile : IsProfile 1 (cx P Q) (cx M N) (cx X Y) := by
  refine ⟨contDiff_cx (contDiff_q6 _ _ _ _ _ _) (contDiff_q6 _ _ _ _ _ _), contDiff_cx (contDiff_q6 _ _ _ _ _ _) (contDiff_q6 _ _ _ _ _ _),
    contDiff_cx (contDiff_q6 _ _ _ _ _ _) (contDiff_q6 _ _ _ _ _ _), fun s => ?_⟩
  have d₁ : deriv (cx P Q) s = _ := deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ s) (hasDerivAt_q6 _ _ _ _ _ _ s)
  have d₂ : deriv (cx M N) s = _ := deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ s) (hasDerivAt_q6 _ _ _ _ _ _ s)
  rw [d₁, d₂]
  simp only [cx, P, Q, M, N, X, Y, q6, qd6]
  push_cast; ring

theorem eDens_eq (r : ℝ) : r * eDens (200/16309) 1 (cx P Q) (cx M N) (cx X Y) r =
    (2245333/163090000) * r ^ 1 +
      (-2419858297/8154500000) * r ^ 3 +
      (21755094347/16309000000) * r ^ 5 +
      (-22545431079/8154500000) * r ^ 7 +
      (10912667169/3261800000) * r ^ 9 +
      (-21680387631/8154500000) * r ^ 11 +
      (6130219533/4077250000) * r ^ 13 +
      (-9391268559/16309000000) * r ^ 15 +
      (465346579/4077250000) * r ^ 17 +
      (-54464767/16309000000) * r ^ 19 +
      (1201/81545000) * r ^ 21 := by
  rw [eDens_parts (gp := cx P Q) (gm := cx M N) (gx := cx X Y) rfl (deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ _) (hasDerivAt_q6 _ _ _ _ _ _ _)) rfl
    (deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ _) (hasDerivAt_q6 _ _ _ _ _ _ _)) rfl (deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ _) (hasDerivAt_q6 _ _ _ _ _ _ _))]
  simp only [P, Q, M, N, X, Y, q6, qd6]
  ring

theorem integral_neg : ∫ r in (0 : ℝ)..1, r * eDens (200/16309) 1 (cx P Q) (cx M N) (cx X Y) r < 0 := by
  let F : ℝ → ℝ := fun r => (2245333/326180000) * r ^ 2 +
    (-2419858297/32618000000) * r ^ 4 +
    (21755094347/97854000000) * r ^ 6 +
    (-22545431079/65236000000) * r ^ 8 +
    (10912667169/32618000000) * r ^ 10 +
    (-7226795877/32618000000) * r ^ 12 +
    (6130219533/57081500000) * r ^ 14 +
    (-9391268559/260944000000) * r ^ 16 +
    (465346579/73390500000) * r ^ 18 +
    (-54464767/326180000000) * r ^ 20 +
    (1201/1793990000) * r ^ 22
  have h : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt F (r * eDens (200/16309) 1 (cx P Q) (cx M N) (cx X Y) r) r := fun r _ => by
    have h := ((((((((((((hasDerivAt_pow 2 r).const_mul (2245333/326180000)).add
      ((hasDerivAt_pow 4 r).const_mul (-2419858297/32618000000))).add
      ((hasDerivAt_pow 6 r).const_mul (21755094347/97854000000))).add
      ((hasDerivAt_pow 8 r).const_mul (-22545431079/65236000000))).add
      ((hasDerivAt_pow 10 r).const_mul (10912667169/32618000000))).add
      ((hasDerivAt_pow 12 r).const_mul (-7226795877/32618000000))).add
      ((hasDerivAt_pow 14 r).const_mul (6130219533/57081500000))).add
      ((hasDerivAt_pow 16 r).const_mul (-9391268559/260944000000))).add
      ((hasDerivAt_pow 18 r).const_mul (465346579/73390500000))).add
      ((hasDerivAt_pow 20 r).const_mul (-54464767/326180000000))).add
      ((hasDerivAt_pow 22 r).const_mul (1201/1793990000)))
    refine h.congr_deriv ?_
    rw [eDens_eq]; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((continuous_id.mul (isProfile.continuous_eDens _)).intervalIntegrable _ _)]
  norm_num [F]

theorem wall : cx P Q 1 = 0 ∧ cx M N 1 = 0 ∧ cx X Y 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cx, P, Q, M, N, X, Y, q6] <;> norm_num

end One

namespace FiveFour

noncomputable def P : ℝ → ℝ := q6 (-1) (1709/1000) (-883/1000) (87/500) 0 0
noncomputable def Q : ℝ → ℝ := q6 (-129/1000) (291/500) (-7/10) (247/1000) 0 0
noncomputable def M : ℝ → ℝ := q6 (-63/200) (1289/1000) (-1091/1000) (-1/50) (197/1000) (-3/50)
noncomputable def N : ℝ → ℝ := q6 (-197/500) (49/40) (-193/125) (102/125) (-7/1000) (-12/125)
noncomputable def X : ℝ → ℝ := q6 (-711/1250) (589/250) (-1796/625) (829/625) (-6/25) 0
noncomputable def Y : ℝ → ℝ := q6 (967/1250) (-671/625) (-176/625) (1207/1250) (-48/125) 0

theorem isProfile : IsProfile (5/4) (cx P Q) (cx M N) (cx X Y) := by
  refine ⟨contDiff_cx (contDiff_q6 _ _ _ _ _ _) (contDiff_q6 _ _ _ _ _ _), contDiff_cx (contDiff_q6 _ _ _ _ _ _) (contDiff_q6 _ _ _ _ _ _),
    contDiff_cx (contDiff_q6 _ _ _ _ _ _) (contDiff_q6 _ _ _ _ _ _), fun s => ?_⟩
  have d₁ : deriv (cx P Q) s = _ := deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ s) (hasDerivAt_q6 _ _ _ _ _ _ s)
  have d₂ : deriv (cx M N) s = _ := deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ s) (hasDerivAt_q6 _ _ _ _ _ _ s)
  rw [d₁, d₂]
  simp only [cx, P, Q, M, N, X, Y, q6, qd6]
  push_cast; ring

theorem eDens_eq (r : ℝ) : r * eDens (500/40817) (5/4) (cx P Q) (cx M N) (cx X Y) r =
    (6670297/266560000) * r ^ 1 +
      (-451098092133/816340000000) * r ^ 3 +
      (4134780941101/1632680000000) * r ^ 5 +
      (-4391243952269/816340000000) * r ^ 7 +
      (79633046151/11662000000) * r ^ 9 +
      (-609610972413/102042500000) * r ^ 11 +
      (6275350533243/1632680000000) * r ^ 13 +
      (-662242696271/408170000000) * r ^ 15 +
      (105785709739/326536000000) * r ^ 17 +
      (-796843851/204085000000) * r ^ 19 +
      (801/6530720) * r ^ 21 := by
  rw [eDens_parts (gp := cx P Q) (gm := cx M N) (gx := cx X Y) rfl (deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ _) (hasDerivAt_q6 _ _ _ _ _ _ _)) rfl
    (deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ _) (hasDerivAt_q6 _ _ _ _ _ _ _)) rfl (deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ _) (hasDerivAt_q6 _ _ _ _ _ _ _))]
  simp only [P, Q, M, N, X, Y, q6, qd6]
  ring

theorem integral_neg : ∫ r in (0 : ℝ)..1, r * eDens (500/40817) (5/4) (cx P Q) (cx M N) (cx X Y) r < 0 := by
  let F : ℝ → ℝ := fun r => (6670297/533120000) * r ^ 2 +
    (-451098092133/3265360000000) * r ^ 4 +
    (4134780941101/9796080000000) * r ^ 6 +
    (-4391243952269/6530720000000) * r ^ 8 +
    (79633046151/116620000000) * r ^ 10 +
    (-203203657471/408170000000) * r ^ 12 +
    (6275350533243/22857520000000) * r ^ 14 +
    (-662242696271/6530720000000) * r ^ 16 +
    (105785709739/5877648000000) * r ^ 18 +
    (-796843851/4081700000000) * r ^ 20 +
    (801/143675840) * r ^ 22
  have h : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt F (r * eDens (500/40817) (5/4) (cx P Q) (cx M N) (cx X Y) r) r := fun r _ => by
    have h := ((((((((((((hasDerivAt_pow 2 r).const_mul (6670297/533120000)).add
      ((hasDerivAt_pow 4 r).const_mul (-451098092133/3265360000000))).add
      ((hasDerivAt_pow 6 r).const_mul (4134780941101/9796080000000))).add
      ((hasDerivAt_pow 8 r).const_mul (-4391243952269/6530720000000))).add
      ((hasDerivAt_pow 10 r).const_mul (79633046151/116620000000))).add
      ((hasDerivAt_pow 12 r).const_mul (-203203657471/408170000000))).add
      ((hasDerivAt_pow 14 r).const_mul (6275350533243/22857520000000))).add
      ((hasDerivAt_pow 16 r).const_mul (-662242696271/6530720000000))).add
      ((hasDerivAt_pow 18 r).const_mul (105785709739/5877648000000))).add
      ((hasDerivAt_pow 20 r).const_mul (-796843851/4081700000000))).add
      ((hasDerivAt_pow 22 r).const_mul (801/143675840)))
    refine h.congr_deriv ?_
    rw [eDens_eq]; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((continuous_id.mul (isProfile.continuous_eDens _)).intervalIntegrable _ _)]
  norm_num [F]

theorem wall : cx P Q 1 = 0 ∧ cx M N 1 = 0 ∧ cx X Y 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cx, P, Q, M, N, X, Y, q6] <;> norm_num

end FiveFour

namespace Fifteen

noncomputable def P : ℝ → ℝ := q6 (179/250) (-137/125) (439/1000) (-59/1000) 0 0
noncomputable def Q : ℝ → ℝ := q6 (233/500) (-493/500) (723/1000) (-203/1000) 0 0
noncomputable def M : ℝ → ℝ := q6 (73/500) (-797/1000) (347/500) (21/500) (-103/1000) (9/500)
noncomputable def N : ℝ → ℝ := q6 (93/250) (-343/250) (207/125) (-789/1000) (89/1000) (11/250)
noncomputable def X : ℝ → ℝ := q6 (254/375) (-152/75) (3764/1875) (-1414/1875) (12/125) 0
noncomputable def Y : ℝ → ℝ := q6 (-176/375) (236/625) (14/25) (-1318/1875) (88/375) 0

theorem isProfile : IsProfile (15/16) (cx P Q) (cx M N) (cx X Y) := by
  refine ⟨contDiff_cx (contDiff_q6 _ _ _ _ _ _) (contDiff_q6 _ _ _ _ _ _), contDiff_cx (contDiff_q6 _ _ _ _ _ _) (contDiff_q6 _ _ _ _ _ _),
    contDiff_cx (contDiff_q6 _ _ _ _ _ _) (contDiff_q6 _ _ _ _ _ _), fun s => ?_⟩
  have d₁ : deriv (cx P Q) s = _ := deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ s) (hasDerivAt_q6 _ _ _ _ _ _ s)
  have d₂ : deriv (cx M N) s = _ := deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ s) (hasDerivAt_q6 _ _ _ _ _ _ s)
  rw [d₁, d₂]
  simp only [cx, P, Q, M, N, X, Y, q6, qd6]
  push_cast; ring

theorem eDens_eq (r : ℝ) : r * eDens (1000/81591) (15/16) (cx P Q) (cx M N) (cx X Y) r =
    (1645389053/93992832000) * r ^ 1 +
      (-4398960845521/11749104000000) * r ^ 3 +
      (393540653333693/234982080000000) * r ^ 5 +
      (-203149667898649/58745520000000) * r ^ 7 +
      (244625595569647/58745520000000) * r ^ 9 +
      (-127935667742923/39163680000000) * r ^ 11 +
      (422650739638739/234982080000000) * r ^ 13 +
      (-78388913352061/117491040000000) * r ^ 15 +
      (7657816103681/58745520000000) * r ^ 17 +
      (-29002573513/6527280000000) * r ^ 19 +
      (339/27849728) * r ^ 21 := by
  rw [eDens_parts (gp := cx P Q) (gm := cx M N) (gx := cx X Y) rfl (deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ _) (hasDerivAt_q6 _ _ _ _ _ _ _)) rfl
    (deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ _) (hasDerivAt_q6 _ _ _ _ _ _ _)) rfl (deriv_cx (hasDerivAt_q6 _ _ _ _ _ _ _) (hasDerivAt_q6 _ _ _ _ _ _ _))]
  simp only [P, Q, M, N, X, Y, q6, qd6]
  ring

theorem integral_neg : ∫ r in (0 : ℝ)..1, r * eDens (1000/81591) (15/16) (cx P Q) (cx M N) (cx X Y) r < 0 := by
  let F : ℝ → ℝ := fun r => (1645389053/187985664000) * r ^ 2 +
    (-4398960845521/46996416000000) * r ^ 4 +
    (393540653333693/1409892480000000) * r ^ 6 +
    (-203149667898649/469964160000000) * r ^ 8 +
    (244625595569647/587455200000000) * r ^ 10 +
    (-127935667742923/469964160000000) * r ^ 12 +
    (422650739638739/3289749120000000) * r ^ 14 +
    (-78388913352061/1879856640000000) * r ^ 16 +
    (7657816103681/1057419360000000) * r ^ 18 +
    (-29002573513/130545600000000) * r ^ 20 +
    (339/612694016) * r ^ 22
  have h : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt F (r * eDens (1000/81591) (15/16) (cx P Q) (cx M N) (cx X Y) r) r := fun r _ => by
    have h := ((((((((((((hasDerivAt_pow 2 r).const_mul (1645389053/187985664000)).add
      ((hasDerivAt_pow 4 r).const_mul (-4398960845521/46996416000000))).add
      ((hasDerivAt_pow 6 r).const_mul (393540653333693/1409892480000000))).add
      ((hasDerivAt_pow 8 r).const_mul (-203149667898649/469964160000000))).add
      ((hasDerivAt_pow 10 r).const_mul (244625595569647/587455200000000))).add
      ((hasDerivAt_pow 12 r).const_mul (-127935667742923/469964160000000))).add
      ((hasDerivAt_pow 14 r).const_mul (422650739638739/3289749120000000))).add
      ((hasDerivAt_pow 16 r).const_mul (-78388913352061/1879856640000000))).add
      ((hasDerivAt_pow 18 r).const_mul (7657816103681/1057419360000000))).add
      ((hasDerivAt_pow 20 r).const_mul (-29002573513/130545600000000))).add
      ((hasDerivAt_pow 22 r).const_mul (339/612694016)))
    refine h.congr_deriv ?_
    rw [eDens_eq]; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((continuous_id.mul (isProfile.continuous_eDens _)).intervalIntegrable _ _)]
  norm_num [F]

theorem wall : cx P Q 1 = 0 ∧ cx M N 1 = 0 ∧ cx X Y 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cx, P, Q, M, N, X, Y, q6] <;> norm_num

end Fifteen

end BoxTrial

open BoxTrial in
/-- **Upper bounds for the energy limits of the five pipes of Theorem 7.** -/
theorem pipe_energyLimit_lt (i : Fin 5) : 0 < (pipeFlow (2 * Real.pi / (pipeTable i).1)).energyLimit ∧
    (pipeFlow (2 * Real.pi / (pipeTable i).1)).energyLimit < ![82.88, 81.545, 81.634, 81.545, 81.591] i := by
  have key : ∀ {L R : ℝ}, 0 < R → 1 / R < (pipeFlow L).criticalViscosity → 0 < (pipeFlow L).energyLimit ∧ (pipeFlow L).energyLimit < R := fun {L R} hR h => by
    have h0 : 0 < 1 / R := by positivity
    unfold ShearFlow.energyLimit
    exact ⟨one_div_pos.2 (h0.trans h), by rwa [one_div_lt (h0.trans h) hR]⟩
  have hpi := Real.pi_pos
  have hpi' := Real.pi_ne_zero
  fin_cases i <;> simp only [pipeTable, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · refine key (by norm_num) (lt_of_eq_of_lt (by norm_num) (criticalViscosity_gt_of_profile (by positivity) (n := 0) (by simp) Zero.isProfile Zero.wall.1 Zero.wall.2.1 Zero.wall.2.2 Zero.integral_neg))
  · refine key (by norm_num) (lt_of_eq_of_lt (by norm_num) (criticalViscosity_gt_of_profile (by positivity) (n := 1) (by push_cast; field_simp) One.isProfile One.wall.1 One.wall.2.1 One.wall.2.2 One.integral_neg))
  · refine key (by norm_num) (lt_of_eq_of_lt (by norm_num) (criticalViscosity_gt_of_profile (by positivity) (n := 2) (by push_cast; field_simp; norm_num) FiveFour.isProfile FiveFour.wall.1 FiveFour.wall.2.1 FiveFour.wall.2.2 FiveFour.integral_neg))
  · refine key (by norm_num) (lt_of_eq_of_lt (by norm_num) (criticalViscosity_gt_of_profile (by positivity) (n := 2) (by push_cast; field_simp) One.isProfile One.wall.1 One.wall.2.1 One.wall.2.2 One.integral_neg))
  · refine key (by norm_num) (lt_of_eq_of_lt (by norm_num) (criticalViscosity_gt_of_profile (by positivity) (n := 3) (by push_cast; field_simp; norm_num) Fifteen.isProfile Fifteen.wall.1 Fifteen.wall.2.1 Fifteen.wall.2.2 Fifteen.integral_neg))

/-- The bounds of Theorem 7 exceed these energy limits. -/
theorem pipe_beyond_energy_limit_proof (i : Fin 5) : 0 < (pipeFlow (2 * Real.pi / (pipeTable i).1)).energyLimit ∧
    (pipeFlow (2 * Real.pi / (pipeTable i).1)).energyLimit < ![82.88, 81.545, 81.634, 81.545, 81.591] i ∧
      ![1.053, 1.014, 1.008, 1.008, 1.005] i * (pipeFlow (2 * Real.pi / (pipeTable i).1)).energyLimit < (pipeTable i).2 := by
  obtain ⟨h₀, h₁⟩ := pipe_energyLimit_lt i
  refine ⟨h₀, h₁, ?_⟩
  revert h₀ h₁
  generalize (pipeFlow (2 * Real.pi / (pipeTable i).1)).energyLimit = r
  intro h₀ h₁
  fin_cases i <;> norm_num [pipeTable] at h₁ ⊢ <;> linarith

end ShearStability.Tube
