-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Pair
public import ShearStability.Numbers.WallCut

/-!
# A pair of test functions with a negative energy form at `ν = 1 / 49.72`
-/

@[expose] public section

namespace ShearStability.Poiseuille

open MeasureTheory Set Filter Topology Cert Couette
open scoped ContDiff ComplexConjugate Interval

private noncomputable def profP (y : ℝ) : ℝ := 1 + (9 / 10) * y ^ 2

private noncomputable def profQ (y : ℝ) : ℝ := (918 / 125) * y * (1 - (7 / 12) * y ^ 2)

private noncomputable def profW (y : ℝ) : ℝ := (-27 / 5) * y ^ 3 - (11 / 5) * y

private noncomputable def profW' (y : ℝ) : ℝ := (-81 / 5) * y ^ 2 - 11 / 5

private noncomputable def profH' (y : ℝ) : ℝ := (1071 / 50) * y ^ 4 - (8721 / 250) * y ^ 2 + 918 / 125

private noncomputable def cutU (δ y : ℝ) : ℝ :=
  (1 - y ^ 2) * ((1 - y ^ 2) * profP y) * (Roll.weights ((1 - y ^ 2) / δ)).1

private noncomputable def cutH (δ y : ℝ) : ℝ :=
  (1 - y ^ 2) * profQ y * (Roll.weights ((1 - y ^ 2) / δ)).1

private noncomputable def energyDensity (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let y := p.1
  let w₀ := p.2.1
  let w₁ := p.2.2.1
  let w₂ := p.2.2.2
  let u₀ := (1 - y ^ 2) * ((1 - y ^ 2) * profP y) * w₀
  let u₁ := (1 - y ^ 2) * profW y * w₀ + -2 * y * ((1 - y ^ 2) * profP y) * w₁
  let u₂ :=
    (-2 * y * profW y + (1 - y ^ 2) * profW' y) * w₀ +
      (-4 * y * profW y - 2 * (1 - y ^ 2) * profP y) * w₁ +
      4 * y ^ 2 * profP y * w₂
  let h₀ := (1 - y ^ 2) * profQ y * w₀
  let h₁ := profH' y * w₀ + -2 * y * profQ y * w₁
  25 / 1243 *
      (u₂ ^ 2 + 2 * (51 / 25 : ℝ) ^ 2 * u₁ ^ 2 + (51 / 25 : ℝ) ^ 4 * u₀ ^ 2 + h₁ ^ 2 + (51 / 25 : ℝ) ^ 2 * h₀ ^ 2) +
    51 / 25 * (-2 * y * (h₀ * u₀))

private noncomputable def energyPrim (y : ℝ) : ℝ :=
  (-30004275069 / 25248437500) * y ^ 13 + (121575023847 / 21364062500) * y ^ 11 - (7854077817 / 1942187500) * y ^ 9 -
    (19593054369 / 1942187500) * y ^ 7 + (95744754891 / 4855468750) * y ^ 5 - (5642208977 / 485546875) * y ^ 3 + (29723926 / 19421875) * y

private lemma hasDerivAt_term (c : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (fun x : ℝ => c * x ^ (n + 1)) (c * ((n + 1 : ℕ) : ℝ) * y ^ n) y := by
  have h := ((hasDerivAt_id' y).pow (n + 1)).const_mul c
  convert h using 1
  simp only [Nat.add_sub_cancel]
  ring

private lemma hasDerivAt_sq (y : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by
  have h : (fun x : ℝ => x ^ 2) = fun x : ℝ => x * x := by
    funext x
    ring
  rw [h]
  convert (hasDerivAt_id' y).mul (hasDerivAt_id' y) using 1
  ring

private lemma hasDerivAt_wall (y : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * y) y := by
  convert (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_sq y) using 1
  ring

private lemma hasDerivAt_profP (y : ℝ) : HasDerivAt profP (9 / 5 * y) y := by
  unfold profP
  have h := (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_term (9 / 10) 1 y)
  convert h using 1
  push_cast
  ring

private lemma hasDerivAt_profQ (y : ℝ) : HasDerivAt profQ (918 / 125 - 3213 / 250 * y ^ 2) y := by
  have hq : profQ = fun x : ℝ => (918 / 125 : ℝ) * x - (1071 / 250) * x ^ 3 := by
    funext x
    unfold profQ
    ring
  rw [hq]
  have h := ((hasDerivAt_id' y).const_mul (918 / 125 : ℝ)).sub (hasDerivAt_term (1071 / 250) 2 y)
  convert h using 1
  push_cast
  ring

private lemma hasDerivAt_profW (y : ℝ) : HasDerivAt profW (profW' y) y := by
  unfold profW
  have h := (hasDerivAt_term (-27 / 5) 2 y).sub ((hasDerivAt_id' y).const_mul (11 / 5))
  convert h using 1
  unfold profW'
  push_cast
  ring

private lemma hasDerivAt_H (y : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - x ^ 2) * profQ x) (profH' y) y := by
  convert (hasDerivAt_wall y).mul (hasDerivAt_profQ y) using 1
  unfold profH' profQ
  ring

private lemma hasDerivAt_V (y : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - x ^ 2) * ((1 - x ^ 2) * profP x)) ((1 - y ^ 2) * profW y) y := by
  have hv : (fun x : ℝ => (1 - x ^ 2) * ((1 - x ^ 2) * profP x)) =
      fun x : ℝ => (1 : ℝ) - (11 / 10) * x ^ 2 - (4 / 5) * x ^ 4 + (9 / 10) * x ^ 6 := by
    funext x
    unfold profP
    ring
  rw [hv]
  have h :=
    (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_term (11 / 10) 1 y)).sub
      (hasDerivAt_term (4 / 5) 3 y)).add
      (hasDerivAt_term (9 / 10) 5 y)
  convert h using 1
  unfold profW
  push_cast
  ring

private lemma deriv_cutU (δ : ℝ) :
    deriv (cutU δ) = fun y =>
      (1 - y ^ 2) * profW y * (Roll.weights ((1 - y ^ 2) / δ)).1 +
        -2 * y * ((1 - y ^ 2) * profP y) * (Roll.weights ((1 - y ^ 2) / δ)).2.1 := by
  funext y
  exact (Roll.hasDerivAt_cut (Q := fun x => (1 - x ^ 2) * profP x) (δ := δ) (hasDerivAt_V y)).deriv

private lemma deriv_deriv_cutU (δ : ℝ) :
    deriv (deriv (cutU δ)) = fun y =>
      (-2 * y * profW y + (1 - y ^ 2) * profW' y) * (Roll.weights ((1 - y ^ 2) / δ)).1 +
        (-4 * y * profW y - 2 * (1 - y ^ 2) * profP y) * (Roll.weights ((1 - y ^ 2) / δ)).2.1 +
        4 * y ^ 2 * profP y * (Roll.weights ((1 - y ^ 2) / δ)).2.2 := by
  rw [deriv_cutU]
  funext y
  have hPW : profW y = -4 * y * profP y + (1 - y ^ 2) * (9 / 5 * y) := by
    unfold profW profP
    ring
  exact (Roll.hasDerivAt_cut_second (δ := δ) (hasDerivAt_profP y) (hasDerivAt_profW y) hPW).deriv

private lemma deriv_cutH (δ : ℝ) :
    deriv (cutH δ) = fun y =>
      profH' y * (Roll.weights ((1 - y ^ 2) / δ)).1 +
        -2 * y * profQ y * (Roll.weights ((1 - y ^ 2) / δ)).2.1 := by
  funext y
  exact (Roll.hasDerivAt_cut (Q := profQ) (δ := δ) (hasDerivAt_H y)).deriv

private lemma contDiff_cutU (δ : ℝ) : ContDiff ℝ ∞ (cutU δ) := by
  have hwall : ContDiff ℝ ∞ (fun y : ℝ => 1 - y ^ 2) :=
    contDiff_const.sub (contDiff_id.pow 2)
  have hP : ContDiff ℝ ∞ profP :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  exact (hwall.mul (hwall.mul hP)).mul (Roll.contDiff_weights_fst δ)

private lemma contDiff_cutH (δ : ℝ) : ContDiff ℝ ∞ (cutH δ) := by
  have hwall : ContDiff ℝ ∞ (fun y : ℝ => 1 - y ^ 2) :=
    contDiff_const.sub (contDiff_id.pow 2)
  have hQ : ContDiff ℝ ∞ profQ :=
    (contDiff_const.mul contDiff_id).mul
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  exact (hwall.mul hQ).mul (Roll.contDiff_weights_fst δ)

private lemma isLineTest_cutU {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsLineTest (fun y : ℝ => (cutU δ y : ℂ)) where
  smooth := by
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.contDiff.comp (contDiff_cutU δ)
  zero_near_walls := by
    refine ⟨1 - δ / 4, by linarith, fun y hy => ?_⟩
    have hy2 : 1 - δ / 2 ≤ y ^ 2 := by
      have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
      have hpos : 0 ≤ 1 - δ / 4 := by linarith
      have hmul : (1 - δ / 4) ^ 2 ≤ |y| ^ 2 := by nlinarith
      nlinarith
    simp [cutU, Roll.weights_fst_eq_zero hδ0 hy2]

private lemma isLineTest_cutH {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsLineTest (fun y : ℝ => (cutH δ y : ℂ)) where
  smooth := by
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.contDiff.comp (contDiff_cutH δ)
  zero_near_walls := by
    refine ⟨1 - δ / 4, by linarith, fun y hy => ?_⟩
    have hy2 : 1 - δ / 2 ≤ y ^ 2 := by
      have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
      have hpos : 0 ≤ 1 - δ / 4 := by linarith
      have hmul : (1 - δ / 4) ^ 2 ≤ |y| ^ 2 := by nlinarith
      nlinarith
    simp [cutH, Roll.weights_fst_eq_zero hδ0 hy2]

private lemma continuous_energyDensity : Continuous energyDensity := by
  have hy : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.1) := continuous_fst
  have hw0 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have hw1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hw2 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hwall : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => 1 - p.1 ^ 2) :=
    continuous_const.sub (hy.pow 2)
  have hP : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => profP p.1) :=
    continuous_const.add (continuous_const.mul (hy.pow 2))
  have hQ : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => profQ p.1) :=
    (continuous_const.mul hy).mul (continuous_const.sub (continuous_const.mul (hy.pow 2)))
  have hW : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => profW p.1) :=
    (continuous_const.mul (hy.pow 3)).sub (continuous_const.mul hy)
  have hW' : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => profW' p.1) :=
    (continuous_const.mul (hy.pow 2)).sub continuous_const
  have hH' : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => profH' p.1) :=
    ((continuous_const.mul (hy.pow 4)).sub (continuous_const.mul (hy.pow 2))).add continuous_const
  have hu0 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      (1 - p.1 ^ 2) * ((1 - p.1 ^ 2) * profP p.1) * p.2.1) :=
    (hwall.mul (hwall.mul hP)).mul hw0
  have hu1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      (1 - p.1 ^ 2) * profW p.1 * p.2.1 +
        -2 * p.1 * ((1 - p.1 ^ 2) * profP p.1) * p.2.2.1) :=
    ((hwall.mul hW).mul hw0).add (((continuous_const.mul hy).mul (hwall.mul hP)).mul hw1)
  have hu2 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      (-2 * p.1 * profW p.1 + (1 - p.1 ^ 2) * profW' p.1) * p.2.1 +
        (-4 * p.1 * profW p.1 - 2 * (1 - p.1 ^ 2) * profP p.1) * p.2.2.1 +
        4 * p.1 ^ 2 * profP p.1 * p.2.2.2) :=
    (((((continuous_const.mul hy).mul hW).add (hwall.mul hW')).mul hw0).add
      ((((continuous_const.mul hy).mul hW).sub ((continuous_const.mul hwall).mul hP)).mul hw1)).add
      (((continuous_const.mul (hy.pow 2)).mul hP).mul hw2)
  have hh0 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (1 - p.1 ^ 2) * profQ p.1 * p.2.1) :=
    (hwall.mul hQ).mul hw0
  have hh1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      profH' p.1 * p.2.1 + -2 * p.1 * profQ p.1 * p.2.2.1) :=
    (hH'.mul hw0).add (((continuous_const.mul hy).mul hQ).mul hw1)
  exact (continuous_const.mul
    (((((hu2.pow 2).add (continuous_const.mul (hu1.pow 2))).add
      (continuous_const.mul (hu0.pow 2))).add (hh1.pow 2)).add
      (continuous_const.mul (hh0.pow 2)))).add
    (continuous_const.mul ((continuous_const.mul hy).mul (hh0.mul hu0)))

private lemma form_eq_integral_energyDensity {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    25 / 1243 * rD (51 / 25) (cutU δ) (cutH δ) + 51 / 25 * rP (cutU δ) (cutH δ) =
      ∫ y in (-1 : ℝ)..1, energyDensity (y, Roll.weights ((1 - y ^ 2) / δ)) := by
  have hU2 : IsReal2 (cutU δ) := by
    simpa [Complex.ofReal_re] using (isReal2_part (isLineTest_cutU hδ0 hδ1)).1
  have hH1 : IsReal1 (cutH δ) := by
    simpa [Complex.ofReal_re] using (isReal1_part (isLineTest_cutH hδ0 hδ1)).1
  obtain ⟨hU0, hU1, hU2'⟩ := hU2.conts
  obtain ⟨hH0, hH1'⟩ := hH1.conts
  have hD_cont : Continuous (fun y : ℝ =>
      25 / 1243 * (deriv (deriv (cutU δ)) y ^ 2 + 2 * (51 / 25 : ℝ) ^ 2 * deriv (cutU δ) y ^ 2 +
        (51 / 25 : ℝ) ^ 4 * cutU δ y ^ 2 + deriv (cutH δ) y ^ 2 + (51 / 25 : ℝ) ^ 2 * cutH δ y ^ 2)) :=
    continuous_const.mul
      (((((hU2'.pow 2).add (continuous_const.mul (hU1.pow 2))).add
        (continuous_const.mul (hU0.pow 2))).add (hH1'.pow 2)).add
        (continuous_const.mul (hH0.pow 2)))
  have hP_cont : Continuous (fun y : ℝ => 51 / 25 * (-2 * y * (cutH δ y * cutU δ y))) :=
    continuous_const.mul ((continuous_const.mul continuous_id).mul (hH0.mul hU0))
  rw [rD, rP, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (ii hD_cont) (ii hP_cont)]
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [deriv_deriv_cutU, deriv_cutU, deriv_cutH]
  unfold energyDensity cutU cutH
  dsimp only

private lemma hasDerivAt_energyPrim (y : ℝ) :
    HasDerivAt energyPrim (energyDensity (y, 1, 0, 0)) y := by
  unfold energyPrim
  have h :=
    ((((((hasDerivAt_term (-30004275069 / 25248437500) 12 y).add (hasDerivAt_term (121575023847 / 21364062500) 10 y)).sub
      (hasDerivAt_term (7854077817 / 1942187500) 8 y)).sub
      (hasDerivAt_term (19593054369 / 1942187500) 6 y)).add
      (hasDerivAt_term (95744754891 / 4855468750) 4 y)).sub
      (hasDerivAt_term (5642208977 / 485546875) 2 y)).add
      ((hasDerivAt_id' y).const_mul (29723926 / 19421875))
  convert h using 1
  unfold energyDensity profP profQ profW profW' profH'
  dsimp only
  push_cast
  ring

private lemma integral_energyDensity_limit :
    (∫ y in (-1 : ℝ)..1, energyDensity (y, 1, 0, 0)) = -507579062 / 347166015625 := by
  have hcont : Continuous (fun y : ℝ => energyDensity (y, 1, 0, 0)) :=
    continuous_energyDensity.comp (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_energyPrim y) (ii hcont)]
  unfold energyPrim
  norm_num

private lemma real_pair_form {F E : ℝ → ℝ}
    (hF : IsLineTest (fun y => (F y : ℂ))) (hE : IsLineTest (fun y => (E y : ℂ))) :
    25 / 1243 * pairDiss ((51 / 25) ^ 2) (fun y => (F y : ℂ)) (fun y => (E y : ℂ)) +
        prodW 0 (51 / 25) (fun y => (F y : ℂ)) (fun y => (E y : ℂ)) =
      25 / 1243 * rD (51 / 25) F E + 51 / 25 * rP F E := by
  rw [diss_split hF hE (51 / 25), prod_split hF hE 0 (51 / 25)]
  simp only [Complex.ofReal_re, Complex.ofReal_im, rD_zero, rP_zero_left,
    zero_mul, add_zero, zero_add]

/-- The energy form of plane Poiseuille flow at `ν = 1 / 49.72` and `b = 2.04` has a negative value. -/
theorem exists_negative_pair : ∃ f η : ℝ → ℂ, IsLineTest f ∧ IsLineTest η ∧ 25 / 1243 * pairDiss ((51 / 25) ^ 2) f η + prodW 0 (51 / 25) f η < 0 := by
  have hlim :
      Tendsto (fun δ : ℝ => ∫ y in (-1 : ℝ)..1, energyDensity (y, Roll.weights ((1 - y ^ 2) / δ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (-507579062 / 347166015625 : ℝ)) := by
    rw [← integral_energyDensity_limit]
    exact Roll.tendsto_integral_weights continuous_energyDensity
  have hmem :
      {δ : ℝ | (∫ y in (-1 : ℝ)..1, energyDensity (y, Roll.weights ((1 - y ^ 2) / δ))) < 0} ∈
        𝓝[>] (0 : ℝ) :=
    hlim (Iio_mem_nhds (by norm_num))
  rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨ε, hε, hsub⟩
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_ball : δ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hneg : (∫ y in (-1 : ℝ)..1, energyDensity (y, Roll.weights ((1 - y ^ 2) / δ))) < 0 :=
    hsub ⟨hδ_ball, hδ0⟩
  have hf : IsLineTest (fun y : ℝ => (cutU δ y : ℂ)) := isLineTest_cutU hδ0 hδ1
  have hη : IsLineTest (fun y : ℝ => (cutH δ y : ℂ)) := isLineTest_cutH hδ0 hδ1
  refine ⟨fun y => (cutU δ y : ℂ), fun y => (cutH δ y : ℂ), hf, hη, ?_⟩
  rw [real_pair_form hf hη, form_eq_integral_energyDensity hδ0 hδ1]
  exact hneg

end ShearStability.Poiseuille
