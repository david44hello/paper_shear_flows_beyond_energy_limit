-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Couette.Line
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The energy problem of plane Couette flow for one wavevector

A field with the wavevector `(a, b)` is given by its normal velocity `v` and the amplitude `η`, two functions on `[-1, 1]`.
-/

@[expose] public section

namespace ShearStability.Couette

open MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology

/-- Smooth complex functions on the line that vanish near `±1` and outside. -/
structure IsLineTest (v : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ v
  zero_near_walls : ∃ ρ < 1, ∀ y, ρ ≤ |y| → v y = 0

/-- The square of the norm in `L²(-1, 1)`. -/
noncomputable def sqNorm (v : ℝ → ℂ) : ℝ := ∫ y in (-1 : ℝ)..1, ‖v y‖ ^ 2

/-- The dissipation, multiplied by `s = a² + b²`. -/
noncomputable def pairDiss (s : ℝ) (v η : ℝ → ℂ) : ℝ :=
  sqNorm (deriv (deriv v)) + 2 * s * sqNorm (deriv v) + s ^ 2 * sqNorm v + sqNorm (deriv η) + s * sqNorm η

/-- The production `⟨U' u, v⟩` for `U = y`, multiplied by `a² + b²`. -/
noncomputable def pairProd (a b : ℝ) (v η : ℝ → ℂ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, ((Complex.I * a * deriv v y + b * η y) * conj (v y)).re

private theorem sqNorm_nonneg (v : ℝ → ℂ) : 0 ≤ sqNorm v := by
  unfold sqNorm
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact MeasureTheory.integral_nonneg (fun y => sq_nonneg ‖v y‖)

private theorem pairDiss_nonneg {s : ℝ} (hs : 0 ≤ s) (v η : ℝ → ℂ) :
    0 ≤ pairDiss s v η := by
  have hv₂ := sqNorm_nonneg (deriv (deriv v))
  have hv₁ := sqNorm_nonneg (deriv v)
  have hv₀ := sqNorm_nonneg v
  have hη₁ := sqNorm_nonneg (deriv η)
  have hη₀ := sqNorm_nonneg η
  unfold pairDiss
  positivity

private theorem test_zero_left {v : ℝ → ℂ} (hv : IsLineTest v) :
    v (-1) = 0 := by
  obtain ⟨ρ, hρ, hzero⟩ := hv.zero_near_walls
  exact hzero (-1) (by simpa using hρ.le)

private theorem test_zero_right {v : ℝ → ℂ} (hv : IsLineTest v) :
    v 1 = 0 := by
  obtain ⟨ρ, hρ, hzero⟩ := hv.zero_near_walls
  exact hzero 1 (by simpa using hρ.le)

theorem test_deriv {v : ℝ → ℂ} (hv : IsLineTest v) :
    IsLineTest (deriv v) := by
  constructor
  · apply ContDiff.deriv'
    simpa using hv.smooth
  · obtain ⟨ρ, hρ, hzero⟩ := hv.zero_near_walls
    refine ⟨(ρ + 1) / 2, by linarith only [hρ], ?_⟩
    intro y hy
    have hy' : ρ < |y| := by
      linarith only [hρ, hy]
    have hn : {z : ℝ | ρ < |z|} ∈ 𝓝 y :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hy'
    have heq : v =ᶠ[𝓝 y] (fun _ : ℝ => (0 : ℂ)) := by
      filter_upwards [hn] with z hz
      exact hzero z (le_of_lt hz)
    calc
      deriv v y = deriv (fun _ : ℝ => (0 : ℂ)) y := heq.deriv_eq
      _ = 0 := by simp

private theorem sqNorm_split {u : ℝ → ℂ} (hu : Continuous u) :
    (∫ y in (-1 : ℝ)..0, ‖u y‖ ^ 2) +
      (∫ y in (0 : ℝ)..1, ‖u y‖ ^ 2) = sqNorm u := by
  unfold sqNorm
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hu.norm.pow 2).intervalIntegrable _ _)
    ((hu.norm.pow 2).intervalIntegrable _ _)

private theorem test_wirtinger {u : ℝ → ℂ} (hu : IsLineTest u) :
    2.4649 * sqNorm u ≤ sqNorm (deriv u) := by
  have hπ : (1.57 : ℝ) * (1 - (-1)) < Real.pi := by
    nlinarith only [Real.pi_gt_d2]
  have hw := wirtinger (l := (-1 : ℝ)) (r := 1) (θ := 1.57) (u := u)
    (by norm_num) (by norm_num) hπ
    (hu.smooth.of_le (by simp)) (test_zero_left hu) (test_zero_right hu)
  norm_num [sqNorm] at hw ⊢
  exact hw

private theorem test_beam {v : ℝ → ℂ} (hv : IsLineTest v) :
    29.4 * sqNorm v ≤ sqNorm (deriv (deriv v)) := by
  exact beam (hv.smooth.of_le (by simp))
    (test_zero_left hv) (test_zero_right hv)
    (test_zero_left (test_deriv hv)) (test_zero_right (test_deriv hv))

private theorem test_interpolation {v : ℝ → ℂ} (hv : IsLineTest v) :
    sqNorm (deriv v) ^ 2 ≤ sqNorm v * sqNorm (deriv (deriv v)) := by
  exact interpolation (hv.smooth.of_le (by simp))
    (test_zero_left hv) (test_zero_right hv)

private theorem test_wirtinger_of_node {u : ℝ → ℂ}
    (hu : IsLineTest u) (h0 : u 0 = 0) :
    9 * sqNorm u ≤ sqNorm (deriv u) := by
  have hleft := wirtinger (l := (-1 : ℝ)) (r := 0) (θ := 3) (u := u)
    (by norm_num) (by norm_num)
    (by nlinarith only [Real.pi_gt_three])
    (hu.smooth.of_le (by simp)) (test_zero_left hu) h0
  have hright := wirtinger (l := (0 : ℝ)) (r := 1) (θ := 3) (u := u)
    (by norm_num) (by norm_num)
    (by nlinarith only [Real.pi_gt_three])
    (hu.smooth.of_le (by simp)) h0 (test_zero_right hu)
  have hsplit := sqNorm_split hu.smooth.continuous
  have hdsplit := sqNorm_split (test_deriv hu).smooth.continuous
  norm_num at hleft hright
  linarith only [hleft, hright, hsplit, hdsplit]

private theorem test_beam_of_node {v : ℝ → ℂ}
    (hv : IsLineTest v) (h0 : v 0 = 0) :
    81 * sqNorm v ≤ sqNorm (deriv (deriv v)) := by
  by_cases hzero : sqNorm v = 0
  · rw [hzero]
    simpa using sqNorm_nonneg (deriv (deriv v))
  · have hV0 := sqNorm_nonneg v
    have hV1 := sqNorm_nonneg (deriv v)
    have hV : 0 < sqNorm v := lt_of_le_of_ne hV0 (Ne.symm hzero)
    have hW := test_wirtinger_of_node hv h0
    have hI := test_interpolation hv
    have hplus : 0 ≤ sqNorm (deriv v) + 9 * sqNorm v := by
      linarith only [hV0, hV1]
    have haux :
        0 ≤ (sqNorm (deriv v) - 9 * sqNorm v) *
          (sqNorm (deriv v) + 9 * sqNorm v) :=
      mul_nonneg (sub_nonneg.mpr hW) hplus
    by_contra h
    have hbad : sqNorm (deriv (deriv v)) < 81 * sqNorm v :=
      lt_of_not_ge h
    have hm := mul_lt_mul_of_pos_right hbad hV
    nlinarith only [hI, haux, hm]

private theorem pairDiss_lower {v η : ℝ → ℂ}
    (hv : IsLineTest v) (hη : IsLineTest η) {s : ℝ} (hs : 0 ≤ s) :
    (29.4 + 2 * 2.4649 * s + s ^ 2) * sqNorm v +
      (2.4649 + s) * sqNorm η ≤ pairDiss s v η := by
  have hB := test_beam hv
  have hW := test_wirtinger hv
  have hηW := test_wirtinger hη
  have hsW := mul_le_mul_of_nonneg_left hW (show 0 ≤ 2 * s by positivity)
  unfold pairDiss
  nlinarith only [hB, hsW, hηW]

private theorem pairDiss_lower_of_node {v η : ℝ → ℂ}
    (hv : IsLineTest v) (hη : IsLineTest η) (h0 : v 0 = 0)
    {s : ℝ} (hs : 0 ≤ s) :
    (9 + s) ^ 2 * sqNorm v +
      (2.4649 + s) * sqNorm η ≤ pairDiss s v η := by
  have hB := test_beam_of_node hv h0
  have hW := test_wirtinger_of_node hv h0
  have hηW := test_wirtinger hη
  have hsW := mul_le_mul_of_nonneg_left hW (show 0 ≤ 2 * s by positivity)
  unfold pairDiss
  nlinarith only [hB, hsW, hηW]

/-- A nonnegative quadratic has nonpositive discriminant, including its
degenerate case. -/
private theorem sq_le_mul_of_quadratic {A B C : ℝ}
    (hA : 0 ≤ A)
    (hq : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C) :
    B ^ 2 ≤ A * C := by
  by_cases hA0 : A = 0
  · by_contra hbad
    have hB : B ≠ 0 := by
      intro hB0
      simp [hA0, hB0] at hbad
    have ht := hq ((C + 1) / (2 * B))
    have heq : 2 * B * ((C + 1) / (2 * B)) = C + 1 := by
      field_simp [hB]
    rw [hA0] at ht
    nlinarith only [ht, heq]
  · have hm := mul_nonneg hA (hq (B / A))
    have heq :
        A * (A * (B / A) ^ 2 - 2 * B * (B / A) + C) =
          A * C - B ^ 2 := by
      field_simp [hA0]
      <;> ring
    rw [heq] at hm
    linarith only [hm]

private theorem complex_norm_sq (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  simpa only [Complex.normSq_apply, pow_two] using
    (Complex.normSq_eq_norm_sq z).symm

/-- Expansion of the square needed for an elementary integral
Cauchy–Schwarz proof. -/
private theorem sqNorm_real_sub {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    sqNorm (fun y => (t : ℂ) * f y - g y) =
      t ^ 2 * sqNorm f -
        2 * t * (∫ y in (-1 : ℝ)..1, (f y * conj (g y)).re) +
        sqNorm g := by
  have hf₂ : IntervalIntegrable (fun y => ‖f y‖ ^ 2) volume (-1) 1 :=
    (hf.norm.pow 2).intervalIntegrable _ _
  have hg₂ : IntervalIntegrable (fun y => ‖g y‖ ^ 2) volume (-1) 1 :=
    (hg.norm.pow 2).intervalIntegrable _ _
  have hcross_cont : Continuous (fun y => (f y * conj (g y)).re) := by
    fun_prop
  have hcross :
      IntervalIntegrable (fun y => (f y * conj (g y)).re) volume (-1) 1 :=
    hcross_cont.intervalIntegrable _ _
  have hpoint (y : ℝ) :
      ‖(t : ℂ) * f y - g y‖ ^ 2 =
        t ^ 2 * ‖f y‖ ^ 2 -
          2 * t * (f y * conj (g y)).re + ‖g y‖ ^ 2 := by
    simp only [complex_norm_sq, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  unfold sqNorm
  simp_rw [hpoint]
  rw [intervalIntegral.integral_add
    ((hf₂.const_mul (t ^ 2)).sub (hcross.const_mul (2 * t))) hg₂]
  rw [intervalIntegral.integral_sub
    (hf₂.const_mul (t ^ 2)) (hcross.const_mul (2 * t))]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

private theorem integral_re_mul_conj_sq_le {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ y in (-1 : ℝ)..1, (f y * conj (g y)).re) ^ 2 ≤
      sqNorm f * sqNorm g := by
  apply sq_le_mul_of_quadratic (sqNorm_nonneg f)
  intro t
  have hn := sqNorm_nonneg (fun y => (t : ℂ) * f y - g y)
  rw [sqNorm_real_sub hf hg t] at hn
  nlinarith only [hn]

/-- The Cauchy–Schwarz estimate needed for streamwise-independent production. -/
private theorem pairProd_basic_sq_le {v η : ℝ → ℂ}
    (hv : IsLineTest v) (hη : IsLineTest η) (b : ℝ) :
    pairProd 0 b v η ^ 2 ≤ b ^ 2 * sqNorm v * sqNorm η := by
  have hc := integral_re_mul_conj_sq_le hη.smooth.continuous hv.smooth.continuous
  have hp :
      pairProd 0 b v η =
        b * (∫ y in (-1 : ℝ)..1, (η y * conj (v y)).re) := by
    unfold pairProd
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    simp [Complex.mul_re, Complex.mul_im]
    <;> ring
  rw [hp, mul_pow]
  calc
    b ^ 2 * (∫ y in (-1 : ℝ)..1, (η y * conj (v y)).re) ^ 2
        ≤ b ^ 2 * (sqNorm η * sqNorm v) :=
      mul_le_mul_of_nonneg_left hc (sq_nonneg b)
    _ = b ^ 2 * sqNorm v * sqNorm η := by ring

/-- The scalar arithmetic shared by the two squared-production estimates. -/
private theorem prod_sq_of_diss_lower {X Y V H D P s : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hs : 0 ≤ s) (hD : X * V + Y * H ≤ D)
    (hP : P ^ 2 ≤ s * V * H) :
    4 * Y * X * P ^ 2 ≤ s * D ^ 2 := by
  have hlower : 0 ≤ X * V + Y * H :=
    add_nonneg (mul_nonneg hX hV) (mul_nonneg hY hH)
  have hD0 : 0 ≤ D := le_trans hlower hD
  have hDsq : (X * V + Y * H) ^ 2 ≤ D ^ 2 := by
    have hm :=
      mul_nonneg (sub_nonneg.mpr hD) (add_nonneg hD0 hlower)
    nlinarith only [hm]
  have ham : 4 * X * Y * V * H ≤ (X * V + Y * H) ^ 2 := by
    nlinarith only [sq_nonneg (X * V - Y * H)]
  have hscaleP :=
    mul_le_mul_of_nonneg_left hP (show 0 ≤ 4 * Y * X by positivity)
  have hscaleD := mul_le_mul_of_nonneg_left (le_trans ham hDsq) hs
  calc
    4 * Y * X * P ^ 2 ≤ 4 * Y * X * (s * V * H) := hscaleP
    _ = s * (4 * X * Y * V * H) := by ring
    _ ≤ s * D ^ 2 := hscaleD

/-- A strict scalar bound gives a uniform gap for every admissible `D` and `P`. -/
private theorem exists_gap_of_sq_bound {K s ν : ℝ}
    (hK : 0 < K) (hs : 0 ≤ s) (hν : 1 / 20.7315 ≤ ν)
    (hstrict : s < (1 / 20.7315 : ℝ) ^ 2 * K) :
    ∃ ε > 0, ∀ D P : ℝ, 0 ≤ D → K * P ^ 2 ≤ s * D ^ 2 →
      ε * D ≤ ν * D + P := by
  let c : ℝ := Real.sqrt (s / K)
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = s / K := by
    dsimp [c]
    exact Real.sq_sqrt (div_nonneg hs (le_of_lt hK))
  have hcK : c ^ 2 * K = s :=
    (eq_div_iff (ne_of_gt hK)).mp hc_sq
  have hc_sq_lt : c ^ 2 < (1 / 20.7315 : ℝ) ^ 2 := by
    rw [hc_sq]
    exact (div_lt_iff₀ hK).mpr hstrict
  have hc_lt : c < (1 / 20.7315 : ℝ) := by
    nlinarith only [hc_sq_lt, sq_nonneg (c - (1 / 20.7315 : ℝ))]
  refine ⟨ν - c, sub_pos.mpr (lt_of_lt_of_le hc_lt hν), ?_⟩
  intro D P hD hbound
  have hsq : P ^ 2 ≤ (c * D) ^ 2 := by
    have hmul : K * P ^ 2 ≤ K * (c * D) ^ 2 := by
      calc
        K * P ^ 2 ≤ s * D ^ 2 := hbound
        _ = K * (c * D) ^ 2 := by
          rw [← hcK]
          ring
    by_contra h
    have hlt : K * (c * D) ^ 2 < K * P ^ 2 :=
      mul_lt_mul_of_pos_left (lt_of_not_ge h) hK
    exact (not_lt_of_ge hmul) hlt
  have hcD : 0 ≤ c * D := mul_nonneg hc_nonneg hD
  have hlow : -(c * D) ≤ P := by
    by_contra h
    have hlt : P < -(c * D) := lt_of_not_ge h
    have hleft : 0 < c * D - P := by
      linarith only [hlt, hcD]
    have hright : c * D + P < 0 := by
      linarith only [hlt]
    have hbad : (c * D - P) * (c * D + P) < 0 :=
      mul_neg_of_pos_of_neg hleft hright
    nlinarith only [hsq, hbad]
  nlinarith only [hlow]

/-- The scalar inequality away from the intermediate band. -/
private theorem far_scalar {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ 1.3 ∨ 4.3 ≤ s) :
    s < (1 / 20.7315 : ℝ) ^ 2 *
      (4 * (2.4649 + s) * (29.4 + 2 * 2.4649 * s + s ^ 2)) := by
  rcases hs with hs | hs
  · have hrem : 0 ≤ (s - 1.3) ^ 2 * (s + 9.9947) :=
      mul_nonneg (sq_nonneg _) (by linarith only [hs0])
    nlinarith only [hs, hrem]
  · have hrem : 0 ≤ (s - 4.3) ^ 2 * (s + 15.9947) :=
      mul_nonneg (sq_nonneg _) (by linarith only [hs0])
    nlinarith only [hs, hrem]

/-- The scalar inequality for a normal velocity with a node. -/
private theorem node_scalar {s : ℝ} (hs : 0 ≤ s) :
    s < (1 / 20.7315 : ℝ) ^ 2 *
      (4 * (2.4649 + s) * (9 + s) ^ 2) := by
  have hs₂ : 0 ≤ s ^ 2 := sq_nonneg s
  have hs₃ : 0 ≤ s ^ 3 := pow_nonneg hs 3
  nlinarith only [hs, hs₂, hs₃]

/-- A polynomial margin for the oblique estimate, with both the retained
dissipation factor and the scaling loss equal to `0.999`. -/
private theorem oblique_scalar_margin {s : ℝ} (hs : 0 ≤ s) :
    (0.999 : ℝ) * s * (9 + 2 * s) + 4 * s * (9 + s) <
      4 * (0.999 : ℝ) * (0.999 / 20.7315 : ℝ) ^ 2 *
        (9 + s) ^ 3 * (9 + 2 * s) := by
  have hs₂ : 0 ≤ s ^ 2 := sq_nonneg s
  have hs₃ : 0 ≤ s ^ 3 := pow_nonneg hs 3
  have hs₄ : 0 ≤ s ^ 4 := pow_nonneg hs 4
  have hcenter : 0 ≤ (s - 8) ^ 2 := sq_nonneg _
  nlinarith only [hs, hs₂, hs₃, hs₄, hcenter]

/-- The bound for all pairs. -/
theorem pairProd_sq_le {v η : ℝ → ℂ} (hv : IsLineTest v) (hη : IsLineTest η) (b : ℝ) :
    4 * (2.4649 + b ^ 2) * (29.4 + 2 * 2.4649 * b ^ 2 + b ^ 4) * pairProd 0 b v η ^ 2 ≤ b ^ 2 * pairDiss (b ^ 2) v η ^ 2 := by
  have hbound := prod_sq_of_diss_lower
    (X := 29.4 + 2 * 2.4649 * b ^ 2 + (b ^ 2) ^ 2)
    (Y := 2.4649 + b ^ 2)
    (V := sqNorm v) (H := sqNorm η)
    (D := pairDiss (b ^ 2) v η) (P := pairProd 0 b v η) (s := b ^ 2)
    (by positivity) (by positivity)
    (sqNorm_nonneg v) (sqNorm_nonneg η) (sq_nonneg b)
    (pairDiss_lower hv hη (sq_nonneg b))
    (pairProd_basic_sq_le hv hη b)
  convert hbound using 1 <;> ring

/-- The bound for pairs whose normal velocity vanishes in the middle of the channel. -/
theorem pairProd_sq_le_of_node {v η : ℝ → ℂ} (hv : IsLineTest v) (hη : IsLineTest η) (h0 : v 0 = 0) (b : ℝ) :
    4 * (2.4649 + b ^ 2) * (9 + b ^ 2) ^ 2 * pairProd 0 b v η ^ 2 ≤ b ^ 2 * pairDiss (b ^ 2) v η ^ 2 := by
  exact prod_sq_of_diss_lower
    (X := (9 + b ^ 2) ^ 2) (Y := 2.4649 + b ^ 2)
    (V := sqNorm v) (H := sqNorm η)
    (D := pairDiss (b ^ 2) v η) (P := pairProd 0 b v η) (s := b ^ 2)
    (by positivity) (by positivity)
    (sqNorm_nonneg v) (sqNorm_nonneg η) (sq_nonneg b)
    (pairDiss_lower_of_node hv hη h0 (sq_nonneg b))
    (pairProd_basic_sq_le hv hη b)

/-- For small and for large `b` the energy form is coercive. -/
theorem exists_gap_far {ν : ℝ} (hν : 1 / 20.7315 ≤ ν) {b : ℝ} (hs : b ^ 2 ≤ 1.3 ∨ 4.3 ≤ b ^ 2) :
    ∃ ε > 0, ∀ v η, IsLineTest v → IsLineTest η → ε * pairDiss (b ^ 2) v η ≤ ν * pairDiss (b ^ 2) v η + pairProd 0 b v η := by
  have hK :
      0 < 4 * (2.4649 + b ^ 2) *
        (29.4 + 2 * 2.4649 * b ^ 2 + b ^ 4) := by
    positivity
  have hstrict := far_scalar (sq_nonneg b) hs
  have hb4 : (b ^ 2) ^ 2 = b ^ 4 := by ring
  rw [hb4] at hstrict
  obtain ⟨ε, hε, hgap⟩ :=
    exists_gap_of_sq_bound hK (sq_nonneg b) hν hstrict
  refine ⟨ε, hε, ?_⟩
  intro v η hv hη
  exact hgap (pairDiss (b ^ 2) v η) (pairProd 0 b v η)
    (pairDiss_nonneg (sq_nonneg b) v η) (pairProd_sq_le hv hη b)

/-- On the pairs whose normal velocity vanishes in the middle of the channel the energy form is coercive. -/
theorem exists_gap_node {ν : ℝ} (hν : 1 / 20.7315 ≤ ν) (b : ℝ) :
    ∃ ε > 0, ∀ v η, IsLineTest v → IsLineTest η → v 0 = 0 →
      ε * pairDiss (b ^ 2) v η ≤ ν * pairDiss (b ^ 2) v η + pairProd 0 b v η := by
  have hK : 0 < 4 * (2.4649 + b ^ 2) * (9 + b ^ 2) ^ 2 := by
    positivity
  have hstrict := node_scalar (sq_nonneg b)
  obtain ⟨ε, hε, hgap⟩ :=
    exists_gap_of_sq_bound hK (sq_nonneg b) hν hstrict
  refine ⟨ε, hε, ?_⟩
  intro v η hv hη h0
  exact hgap (pairDiss (b ^ 2) v η) (pairProd 0 b v η)
    (pairDiss_nonneg (sq_nonneg b) v η) (pairProd_sq_le_of_node hv hη h0 b)

private theorem test_add {v w : ℝ → ℂ}
    (hv : IsLineTest v) (hw : IsLineTest w) :
    IsLineTest (fun y => v y + w y) := by
  refine ⟨hv.smooth.add hw.smooth, ?_⟩
  obtain ⟨ρ, hρ, hzv⟩ := hv.zero_near_walls
  obtain ⟨σ, hσ, hzw⟩ := hw.zero_near_walls
  refine ⟨max ρ σ, max_lt_iff.mpr ⟨hρ, hσ⟩, ?_⟩
  intro y hy
  simp [hzv y (le_trans (le_max_left ρ σ) hy),
    hzw y (le_trans (le_max_right ρ σ) hy)]

private theorem test_sub {v w : ℝ → ℂ}
    (hv : IsLineTest v) (hw : IsLineTest w) :
    IsLineTest (fun y => v y - w y) := by
  refine ⟨hv.smooth.sub hw.smooth, ?_⟩
  obtain ⟨ρ, hρ, hzv⟩ := hv.zero_near_walls
  obtain ⟨σ, hσ, hzw⟩ := hw.zero_near_walls
  refine ⟨max ρ σ, max_lt_iff.mpr ⟨hρ, hσ⟩, ?_⟩
  intro y hy
  simp [hzv y (le_trans (le_max_left ρ σ) hy),
    hzw y (le_trans (le_max_right ρ σ) hy)]

private theorem test_const_mul (c : ℂ) {v : ℝ → ℂ}
    (hv : IsLineTest v) :
    IsLineTest (fun y => c * v y) := by
  refine ⟨contDiff_const.mul hv.smooth, ?_⟩
  obtain ⟨ρ, hρ, hzero⟩ := hv.zero_near_walls
  refine ⟨ρ, hρ, ?_⟩
  intro y hy
  simp [hzero y hy]

private theorem test_reflect {v : ℝ → ℂ} (hv : IsLineTest v) :
    IsLineTest (fun y => v (-y)) := by
  refine ⟨hv.smooth.comp (contDiff_id.neg), ?_⟩
  obtain ⟨ρ, hρ, hzero⟩ := hv.zero_near_walls
  refine ⟨ρ, hρ, ?_⟩
  intro y hy
  exact hzero (-y) (by simpa only [abs_neg] using hy)

private noncomputable def evenPart (v : ℝ → ℂ) : ℝ → ℂ :=
  fun y => ((1 / 2 : ℝ) : ℂ) * (v y + v (-y))

private noncomputable def oddPart (v : ℝ → ℂ) : ℝ → ℂ :=
  fun y => ((1 / 2 : ℝ) : ℂ) * (v y - v (-y))

private theorem test_evenPart {v : ℝ → ℂ} (hv : IsLineTest v) :
    IsLineTest (evenPart v) := by
  exact test_const_mul ((1 / 2 : ℝ) : ℂ) (test_add hv (test_reflect hv))

private theorem test_oddPart {v : ℝ → ℂ} (hv : IsLineTest v) :
    IsLineTest (oddPart v) := by
  exact test_const_mul ((1 / 2 : ℝ) : ℂ) (test_sub hv (test_reflect hv))

private theorem evenPart_continuous {v : ℝ → ℂ} (hv : Continuous v) :
    Continuous (evenPart v) := by
  exact continuous_const.mul (hv.add (hv.comp continuous_neg))

private theorem oddPart_continuous {v : ℝ → ℂ} (hv : Continuous v) :
    Continuous (oddPart v) := by
  exact continuous_const.mul (hv.sub (hv.comp continuous_neg))

private theorem evenPart_neg (v : ℝ → ℂ) (y : ℝ) :
    evenPart v (-y) = evenPart v y := by
  simp only [evenPart, neg_neg, add_comm]

private theorem oddPart_neg (v : ℝ → ℂ) (y : ℝ) :
    oddPart v (-y) = -oddPart v y := by
  simp only [oddPart, neg_neg]
  <;> ring

private theorem oddPart_zero (v : ℝ → ℂ) :
    oddPart v 0 = 0 := by
  simp [oddPart]

private theorem evenPart_add_oddPart (v : ℝ → ℂ) (y : ℝ) :
    evenPart v y + oddPart v y = v y := by
  have hc : ((1 / 2 : ℝ) : ℂ) * 2 = 1 := by
    norm_num
  calc
    evenPart v y + oddPart v y =
        (((1 / 2 : ℝ) : ℂ) * 2) * v y := by
      dsimp [evenPart, oddPart]
      ring
    _ = v y := by rw [hc, one_mul]

private theorem sqNorm_reflect (v : ℝ → ℂ) :
    sqNorm (fun y => v (-y)) = sqNorm v := by
  unfold sqNorm
  simpa using
    (intervalIntegral.integral_comp_neg
      (f := fun y : ℝ => ‖v y‖ ^ 2) (a := (-1 : ℝ)) (b := (1 : ℝ)))

private theorem integral_odd_eq_zero {f : ℝ → ℝ}
    (hf : ∀ y, f (-y) = -f y) :
    (∫ y in (-1 : ℝ)..1, f y) = 0 := by
  have href :
      (∫ y in (-1 : ℝ)..1, f (-y)) =
        ∫ y in (-1 : ℝ)..1, f y := by
    simpa using
      (intervalIntegral.integral_comp_neg
        (f := f) (a := (-1 : ℝ)) (b := (1 : ℝ)))
  have hneg :
      (∫ y in (-1 : ℝ)..1, f (-y)) =
        -(∫ y in (-1 : ℝ)..1, f y) := by
    simp only [hf, intervalIntegral.integral_neg]
  linarith only [href, hneg]

private theorem integral_re_even_odd_eq_zero {f g : ℝ → ℂ}
    (hf : ∀ y, f (-y) = f y) (hg : ∀ y, g (-y) = -g y) :
    (∫ y in (-1 : ℝ)..1, (f y * conj (g y)).re) = 0 := by
  apply integral_odd_eq_zero
  intro y
  simp [hf y, hg y]

private theorem integral_re_evenPart_oddPart (v η : ℝ → ℂ) :
    (∫ y in (-1 : ℝ)..1,
      (evenPart v y * conj (oddPart η y)).re) = 0 := by
  exact integral_re_even_odd_eq_zero (evenPart_neg v) (oddPart_neg η)

private theorem sqNorm_parity_split {v : ℝ → ℂ} (hv : Continuous v) :
    sqNorm (evenPart v) + sqNorm (oddPart v) = sqNorm v := by
  have heint :
      IntervalIntegrable (fun y => ‖evenPart v y‖ ^ 2) volume (-1) 1 :=
    ((evenPart_continuous hv).norm.pow 2).intervalIntegrable _ _
  have hoint :
      IntervalIntegrable (fun y => ‖oddPart v y‖ ^ 2) volume (-1) 1 :=
    ((oddPart_continuous hv).norm.pow 2).intervalIntegrable _ _
  have hvint :
      IntervalIntegrable (fun y => ‖v y‖ ^ 2) volume (-1) 1 :=
    (hv.norm.pow 2).intervalIntegrable _ _
  have hrint :
      IntervalIntegrable (fun y => ‖v (-y)‖ ^ 2) volume (-1) 1 :=
    ((hv.comp continuous_neg).norm.pow 2).intervalIntegrable _ _
  have hpoint (y : ℝ) :
      ‖evenPart v y‖ ^ 2 + ‖oddPart v y‖ ^ 2 =
        (1 / 2 : ℝ) * (‖v y‖ ^ 2 + ‖v (-y)‖ ^ 2) := by
    simp only [evenPart, oddPart, complex_norm_sq,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    <;> ring
  calc
    sqNorm (evenPart v) + sqNorm (oddPart v) =
        ∫ y in (-1 : ℝ)..1,
          ‖evenPart v y‖ ^ 2 + ‖oddPart v y‖ ^ 2 :=
      (intervalIntegral.integral_add heint hoint).symm
    _ = ∫ y in (-1 : ℝ)..1,
          (1 / 2 : ℝ) * (‖v y‖ ^ 2 + ‖v (-y)‖ ^ 2) := by
      apply intervalIntegral.integral_congr
      intro y hy
      exact hpoint y
    _ = (1 / 2 : ℝ) *
          (sqNorm v + sqNorm (fun y => v (-y))) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hvint hrint]
      <;> rfl
    _ = sqNorm v := by
      rw [sqNorm_reflect]
      <;> ring

private theorem sqNorm_evenPart_le {v : ℝ → ℂ} (hv : Continuous v) :
    sqNorm (evenPart v) ≤ sqNorm v := by
  have hsplit := sqNorm_parity_split hv
  have hn := sqNorm_nonneg (oddPart v)
  linarith only [hsplit, hn]

private theorem sqNorm_oddPart_le {v : ℝ → ℂ} (hv : Continuous v) :
    sqNorm (oddPart v) ≤ sqNorm v := by
  have hsplit := sqNorm_parity_split hv
  have hn := sqNorm_nonneg (evenPart v)
  linarith only [hsplit, hn]

private theorem test_deriv_reflect {v : ℝ → ℂ} (hv : IsLineTest v) :
    deriv (fun y => v (-y)) = fun y => -deriv v (-y) := by
  funext y
  have hd := ((hv.smooth.differentiable (by simp)) (-y)).hasDerivAt
  have hc := hd.scomp y ((hasDerivAt_id y).neg)
  simpa only [Function.comp_def, neg_smul, one_smul] using hc.deriv

private theorem test_deriv_const_mul (c : ℂ) {v : ℝ → ℂ}
    (hv : IsLineTest v) :
    deriv (fun y => c * v y) = fun y => c * deriv v y := by
  funext y
  exact deriv_const_mul c ((hv.smooth.differentiable (by simp)) y)

private theorem deriv_evenPart {v : ℝ → ℂ} (hv : IsLineTest v) :
    deriv (evenPart v) = oddPart (deriv v) := by
  funext y
  have hdv : Differentiable ℝ v := hv.smooth.differentiable (by simp)
  have hdr : Differentiable ℝ (fun y => v (-y)) :=
    (test_reflect hv).smooth.differentiable (by simp)
  have hmul :
      deriv (fun z : ℝ => ((1 / 2 : ℝ) : ℂ) * (v z + v (-z))) y =
        ((1 / 2 : ℝ) : ℂ) *
          deriv (fun z : ℝ => v z + v (-z)) y :=
    deriv_const_mul ((1 / 2 : ℝ) : ℂ) ((hdv y).add (hdr y))
  have hadd :
      deriv (fun z : ℝ => v z + v (-z)) y =
        deriv v y + deriv (fun z : ℝ => v (-z)) y :=
    deriv_add (hdv y) (hdr y)
  change deriv (fun z : ℝ => ((1 / 2 : ℝ) : ℂ) * (v z + v (-z))) y =
    oddPart (deriv v) y
  rw [hmul, hadd, test_deriv_reflect hv]
  simp only [oddPart, sub_eq_add_neg]

private theorem deriv_oddPart {v : ℝ → ℂ} (hv : IsLineTest v) :
    deriv (oddPart v) = evenPart (deriv v) := by
  funext y
  have hdv : Differentiable ℝ v := hv.smooth.differentiable (by simp)
  have hdr : Differentiable ℝ (fun y => v (-y)) :=
    (test_reflect hv).smooth.differentiable (by simp)
  have hmul :
      deriv (fun z : ℝ => ((1 / 2 : ℝ) : ℂ) * (v z - v (-z))) y =
        ((1 / 2 : ℝ) : ℂ) *
          deriv (fun z : ℝ => v z - v (-z)) y :=
    deriv_const_mul ((1 / 2 : ℝ) : ℂ) ((hdv y).sub (hdr y))
  have hsub :
      deriv (fun z : ℝ => v z - v (-z)) y =
        deriv v y - deriv (fun z : ℝ => v (-z)) y :=
    deriv_sub (hdv y) (hdr y)
  change deriv (fun z : ℝ => ((1 / 2 : ℝ) : ℂ) * (v z - v (-z))) y =
    evenPart (deriv v) y
  rw [hmul, hsub, test_deriv_reflect hv]
  simp [evenPart]

private theorem deriv_deriv_evenPart {v : ℝ → ℂ} (hv : IsLineTest v) :
    deriv (deriv (evenPart v)) = evenPart (deriv (deriv v)) := by
  rw [deriv_evenPart hv, deriv_oddPart (test_deriv hv)]

private theorem deriv_deriv_oddPart {v : ℝ → ℂ} (hv : IsLineTest v) :
    deriv (deriv (oddPart v)) = oddPart (deriv (deriv v)) := by
  rw [deriv_oddPart hv, deriv_evenPart (test_deriv hv)]

private theorem deriv_evenPart_zero {v : ℝ → ℂ} (hv : IsLineTest v) :
    deriv (evenPart v) 0 = 0 := by
  rw [deriv_evenPart hv, oddPart_zero]

private theorem sqNorm_real_mul (c : ℝ) (v : ℝ → ℂ) :
    sqNorm (fun y => (c : ℂ) * v y) = c ^ 2 * sqNorm v := by
  have hpoint (y : ℝ) :
      ‖(c : ℂ) * v y‖ ^ 2 = c ^ 2 * ‖v y‖ ^ 2 := by
    simp only [complex_norm_sq, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  unfold sqNorm
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]

/-- The normal-velocity contribution to dissipation. -/
private noncomputable def velocityDiss (s : ℝ) (v : ℝ → ℂ) : ℝ :=
  sqNorm (deriv (deriv v)) + 2 * s * sqNorm (deriv v) + s ^ 2 * sqNorm v

/-- The vorticity contribution to dissipation. -/
private noncomputable def vorticityDiss (s : ℝ) (η : ℝ → ℂ) : ℝ :=
  sqNorm (deriv η) + s * sqNorm η

private theorem pairDiss_eq_components (s : ℝ) (v η : ℝ → ℂ) :
    pairDiss s v η = velocityDiss s v + vorticityDiss s η := by
  unfold pairDiss velocityDiss vorticityDiss
  ring

private theorem velocityDiss_nonneg {s : ℝ} (hs : 0 ≤ s) (v : ℝ → ℂ) :
    0 ≤ velocityDiss s v := by
  have hv₂ := sqNorm_nonneg (deriv (deriv v))
  have hv₁ := sqNorm_nonneg (deriv v)
  have hv₀ := sqNorm_nonneg v
  unfold velocityDiss
  positivity

private theorem vorticityDiss_nonneg {s : ℝ} (hs : 0 ≤ s) (η : ℝ → ℂ) :
    0 ≤ vorticityDiss s η := by
  have hη₁ := sqNorm_nonneg (deriv η)
  have hη₀ := sqNorm_nonneg η
  unfold vorticityDiss
  positivity

private theorem velocityDiss_real_mul {v : ℝ → ℂ} (hv : IsLineTest v)
    (s c : ℝ) :
    velocityDiss s (fun y => (c : ℂ) * v y) = c ^ 2 * velocityDiss s v := by
  unfold velocityDiss
  rw [test_deriv_const_mul _ hv, test_deriv_const_mul _ (test_deriv hv)]
  simp only [sqNorm_real_mul]
  ring

private theorem vorticityDiss_real_mul {η : ℝ → ℂ} (hη : IsLineTest η)
    (s c : ℝ) :
    vorticityDiss s (fun y => (c : ℂ) * η y) = c ^ 2 * vorticityDiss s η := by
  unfold vorticityDiss
  rw [test_deriv_const_mul _ hη]
  simp only [sqNorm_real_mul]
  ring

private theorem velocityDiss_parity_split {v : ℝ → ℂ}
    (hv : IsLineTest v) (s : ℝ) :
    velocityDiss s (evenPart v) + velocityDiss s (oddPart v) =
      velocityDiss s v := by
  have h₀ := sqNorm_parity_split hv.smooth.continuous
  have h₁ := sqNorm_parity_split (test_deriv hv).smooth.continuous
  have h₂ := sqNorm_parity_split (test_deriv (test_deriv hv)).smooth.continuous
  unfold velocityDiss
  rw [deriv_deriv_evenPart hv, deriv_deriv_oddPart hv,
    deriv_evenPart hv, deriv_oddPart hv]
  linear_combination h₂ + 2 * s * h₁ + s ^ 2 * h₀

private theorem vorticityDiss_parity_split {η : ℝ → ℂ}
    (hη : IsLineTest η) (s : ℝ) :
    vorticityDiss s (evenPart η) + vorticityDiss s (oddPart η) =
      vorticityDiss s η := by
  have h₀ := sqNorm_parity_split hη.smooth.continuous
  have h₁ := sqNorm_parity_split (test_deriv hη).smooth.continuous
  unfold vorticityDiss
  rw [deriv_evenPart hη, deriv_oddPart hη]
  linear_combination h₁ + s * h₀

private theorem pairDiss_parity_split {v η : ℝ → ℂ}
    (hv : IsLineTest v) (hη : IsLineTest η) (s : ℝ) :
    pairDiss s (evenPart v) (evenPart η) +
      pairDiss s (oddPart v) (oddPart η) = pairDiss s v η := by
  simp only [pairDiss_eq_components]
  linear_combination velocityDiss_parity_split hv s +
    vorticityDiss_parity_split hη s

private theorem velocityDiss_lower_of_node {v : ℝ → ℂ}
    (hv : IsLineTest v) (h0 : v 0 = 0) {s : ℝ} (hs : 0 ≤ s) :
    (9 + s) ^ 2 * sqNorm v ≤ velocityDiss s v := by
  have hB := test_beam_of_node hv h0
  have hW := test_wirtinger_of_node hv h0
  have hsW := mul_le_mul_of_nonneg_left hW (show 0 ≤ 2 * s by positivity)
  unfold velocityDiss
  nlinarith only [hB, hsW]

private theorem vorticityDiss_lower {η : ℝ → ℂ}
    (hη : IsLineTest η) (s : ℝ) :
    (2.4649 + s) * sqNorm η ≤ vorticityDiss s η := by
  have hW := test_wirtinger hη
  unfold vorticityDiss
  nlinarith only [hW]

private theorem vorticityDiss_lower_of_node {η : ℝ → ℂ}
    (hη : IsLineTest η) (h0 : η 0 = 0) (s : ℝ) :
    (9 + s) * sqNorm η ≤ vorticityDiss s η := by
  have hW := test_wirtinger_of_node hη h0
  unfold vorticityDiss
  nlinarith only [hW]

private theorem velocityDiss_oddPart_lower {v : ℝ → ℂ}
    (hv : IsLineTest v) {s : ℝ} (hs : 0 ≤ s) :
    (9 + s) ^ 2 * sqNorm (oddPart v) ≤ velocityDiss s (oddPart v) := by
  exact velocityDiss_lower_of_node (test_oddPart hv) (oddPart_zero v) hs

private theorem vorticityDiss_oddPart_lower {η : ℝ → ℂ}
    (hη : IsLineTest η) (s : ℝ) :
    (9 + s) * sqNorm (oddPart η) ≤ vorticityDiss s (oddPart η) := by
  exact vorticityDiss_lower_of_node (test_oddPart hη) (oddPart_zero η) s

private theorem velocityDiss_evenPart_deriv_lower {v : ℝ → ℂ}
    (hv : IsLineTest v) (s : ℝ) :
    (9 + 2 * s) * sqNorm (deriv (evenPart v)) ≤
      velocityDiss s (evenPart v) := by
  have hW := test_wirtinger_of_node (test_deriv (test_evenPart hv))
    (deriv_evenPart_zero hv)
  have hlast : 0 ≤ s ^ 2 * sqNorm (evenPart v) :=
    mul_nonneg (sq_nonneg s) (sqNorm_nonneg (evenPart v))
  unfold velocityDiss
  nlinarith only [hW, hlast]

/-- The real integral pairing used in production. -/
private noncomputable def realPair (f g : ℝ → ℂ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, (f y * conj (g y)).re

private theorem realPair_comm (f g : ℝ → ℂ) :
    realPair f g = realPair g f := by
  unfold realPair
  apply intervalIntegral.integral_congr
  intro y hy
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem realPair_sq_le {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    realPair f g ^ 2 ≤ sqNorm f * sqNorm g := by
  exact integral_re_mul_conj_sq_le hf hg

private theorem realPair_add_left {f g h : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    realPair (fun y => f y + g y) h = realPair f h + realPair g h := by
  have hfh : Continuous (fun y => (f y * conj (h y)).re) := by
    fun_prop
  have hgh : Continuous (fun y => (g y * conj (h y)).re) := by
    fun_prop
  unfold realPair
  simp_rw [add_mul, Complex.add_re]
  exact intervalIntegral.integral_add
    (hfh.intervalIntegrable _ _) (hgh.intervalIntegrable _ _)

private theorem realPair_add_right {f g h : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    realPair f (fun y => g y + h y) = realPair f g + realPair f h := by
  rw [realPair_comm f (fun y => g y + h y),
    realPair_add_left hg hh hf, realPair_comm g f, realPair_comm h f]

private theorem realPair_real_mul (c : ℝ) (f g : ℝ → ℂ) :
    realPair (fun y => (c : ℂ) * f y) g = c * realPair f g := by
  have hpoint (y : ℝ) :
      (((c : ℂ) * f y) * conj (g y)).re =
        c * (f y * conj (g y)).re := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  unfold realPair
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]

private theorem realPair_even_odd {f g : ℝ → ℂ}
    (hf : ∀ y, f (-y) = f y) (hg : ∀ y, g (-y) = -g y) :
    realPair f g = 0 := by
  exact integral_re_even_odd_eq_zero hf hg

private theorem realPair_odd_even {f g : ℝ → ℂ}
    (hf : ∀ y, f (-y) = -f y) (hg : ∀ y, g (-y) = g y) :
    realPair f g = 0 := by
  rw [realPair_comm]
  exact realPair_even_odd hg hf

private theorem realPair_sum_parity {f₁ f₂ g₁ g₂ : ℝ → ℂ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hfe : ∀ y, f₁ (-y) = f₁ y)
    (hfo : ∀ y, f₂ (-y) = -f₂ y)
    (hge : ∀ y, g₁ (-y) = g₁ y)
    (hgo : ∀ y, g₂ (-y) = -g₂ y) :
    realPair (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y) =
      realPair f₁ g₁ + realPair f₂ g₂ := by
  have hleft :
      realPair (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y) =
        realPair f₁ (fun y => g₁ y + g₂ y) +
          realPair f₂ (fun y => g₁ y + g₂ y) :=
    realPair_add_left hf₁ hf₂ (hg₁.add hg₂)
  rw [hleft,
    realPair_add_right hf₁ hg₁ hg₂,
    realPair_add_right hf₂ hg₁ hg₂,
    realPair_even_odd hfe hgo, realPair_odd_even hfo hge]
  <;> simp only [add_zero, zero_add]

private theorem realPair_parity_split {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    realPair f g =
      realPair (evenPart f) (evenPart g) +
        realPair (oddPart f) (oddPart g) := by
  have hsum := realPair_sum_parity
    (evenPart_continuous hf) (oddPart_continuous hf)
    (evenPart_continuous hg) (oddPart_continuous hg)
    (evenPart_neg f) (oddPart_neg f) (evenPart_neg g) (oddPart_neg g)
  have hfsum : (fun y => evenPart f y + oddPart f y) = f :=
    funext (evenPart_add_oddPart f)
  have hgsum : (fun y => evenPart g y + oddPart g y) = g :=
    funext (evenPart_add_oddPart g)
  rw [hfsum, hgsum] at hsum
  exact hsum

private theorem pairProd_zero_eq_realPair (b : ℝ) (v η : ℝ → ℂ) :
    pairProd 0 b v η = b * realPair η v := by
  change realPair
    (fun y => Complex.I * (0 : ℂ) * deriv v y + (b : ℂ) * η y) v = _
  simp only [mul_zero, zero_mul, zero_add]
  exact realPair_real_mul b η v

private theorem pairProd_eq_realPair {v η : ℝ → ℂ}
    (hv : IsLineTest v) (hη : IsLineTest η) (a b : ℝ) :
    pairProd a b v η =
      realPair (fun y => Complex.I * (a : ℂ) * deriv v y) v +
        b * realPair η v := by
  have hia : Continuous (fun y => Complex.I * (a : ℂ) * deriv v y) :=
    continuous_const.mul (test_deriv hv).smooth.continuous
  have hbη : Continuous (fun y => (b : ℂ) * η y) :=
    continuous_const.mul hη.smooth.continuous
  change realPair
    (fun y => Complex.I * (a : ℂ) * deriv v y + (b : ℂ) * η y) v = _
  rw [realPair_add_left hia hbη hv.smooth.continuous, realPair_real_mul]

private theorem realPair_I_deriv_split {v : ℝ → ℂ}
    (hv : IsLineTest v) (a : ℝ) :
    realPair (fun y => Complex.I * (a : ℂ) * deriv v y) v =
      realPair (fun y => Complex.I * (a : ℂ) * deriv (oddPart v) y)
        (evenPart v) +
      realPair (fun y => Complex.I * (a : ℂ) * deriv (evenPart v) y)
        (oddPart v) := by
  have hf₁ : Continuous
      (fun y => Complex.I * (a : ℂ) * deriv (oddPart v) y) :=
    continuous_const.mul (test_deriv (test_oddPart hv)).smooth.continuous
  have hf₂ : Continuous
      (fun y => Complex.I * (a : ℂ) * deriv (evenPart v) y) :=
    continuous_const.mul (test_deriv (test_evenPart hv)).smooth.continuous
  have hfe : ∀ y : ℝ,
      Complex.I * (a : ℂ) * deriv (oddPart v) (-y) =
        Complex.I * (a : ℂ) * deriv (oddPart v) y := by
    intro y
    rw [deriv_oddPart hv, evenPart_neg]
  have hfo : ∀ y : ℝ,
      Complex.I * (a : ℂ) * deriv (evenPart v) (-y) =
        -(Complex.I * (a : ℂ) * deriv (evenPart v) y) := by
    intro y
    rw [deriv_evenPart hv, oddPart_neg]
    ring
  have hsum := realPair_sum_parity hf₁ hf₂
    (evenPart_continuous hv.smooth.continuous)
    (oddPart_continuous hv.smooth.continuous)
    hfe hfo (evenPart_neg v) (oddPart_neg v)
  have hdsum :
      (fun y => Complex.I * (a : ℂ) * deriv (oddPart v) y +
        Complex.I * (a : ℂ) * deriv (evenPart v) y) =
      (fun y => Complex.I * (a : ℂ) * deriv v y) := by
    funext y
    rw [deriv_oddPart hv, deriv_evenPart hv, ← mul_add,
      evenPart_add_oddPart]
  have hvsum : (fun y => evenPart v y + oddPart v y) = v :=
    funext (evenPart_add_oddPart v)
  rw [hdsum, hvsum] at hsum
  exact hsum

/-- Production consists of the two same-parity vorticity pairings and
the two opposite-parity derivative pairings. -/
private theorem pairProd_parity_split {v η : ℝ → ℂ}
    (hv : IsLineTest v) (hη : IsLineTest η) (a b : ℝ) :
    pairProd a b v η =
      pairProd 0 b (evenPart v) (evenPart η) +
      pairProd 0 b (oddPart v) (oddPart η) +
      realPair (fun y => Complex.I * (a : ℂ) * deriv (oddPart v) y)
        (evenPart v) +
      realPair (fun y => Complex.I * (a : ℂ) * deriv (evenPart v) y)
        (oddPart v) := by
  rw [pairProd_eq_realPair hv hη a b, realPair_I_deriv_split hv a,
    realPair_parity_split hη.smooth.continuous hv.smooth.continuous,
    pairProd_zero_eq_realPair, pairProd_zero_eq_realPair]
  ring

private theorem realPair_real_mul_right (c : ℝ) (f g : ℝ → ℂ) :
    realPair f (fun y => (c : ℂ) * g y) = c * realPair f g := by
  rw [realPair_comm f (fun y => (c : ℂ) * g y),
    realPair_real_mul, realPair_comm g f]

private theorem pairProd_zero_real_mul (b c d : ℝ) (v η : ℝ → ℂ) :
    pairProd 0 b (fun y => (c : ℂ) * v y) (fun y => (d : ℂ) * η y) =
      b * c * d * realPair η v := by
  rw [pairProd_zero_eq_realPair, realPair_real_mul, realPair_real_mul_right]
  ring

/-- The hypothesis on streamwise-independent fields, applied after
independent real scalings of velocity and vorticity. -/
private theorem hall_rescaled {ν : ℝ}
    (hall : ∀ b ≠ 0, ∀ v η, IsLineTest v → IsLineTest η →
      0 ≤ ν * pairDiss (b ^ 2) v η + pairProd 0 b v η)
    {κ s : ℝ} (hκ : κ ≠ 0) (hs : κ ^ 2 = s)
    {v η : ℝ → ℂ} (hv : IsLineTest v) (hη : IsLineTest η)
    (c d : ℝ) :
    0 ≤ ν * (c ^ 2 * velocityDiss s v + d ^ 2 * vorticityDiss s η) +
      κ * c * d * realPair η v := by
  have hh := hall κ hκ
    (fun y => (c : ℂ) * v y) (fun y => (d : ℂ) * η y)
    (test_const_mul (c : ℂ) hv) (test_const_mul (d : ℂ) hη)
  rw [pairDiss_eq_components, velocityDiss_real_mul hv,
    vorticityDiss_real_mul hη, pairProd_zero_real_mul, hs] at hh
  exact hh

private theorem sqNorm_I_mul (v : ℝ → ℂ) :
    sqNorm (fun y => Complex.I * v y) = sqNorm v := by
  unfold sqNorm
  simp only [norm_mul, Complex.norm_I, one_mul]

private theorem sqNorm_I_real_mul (a : ℝ) (v : ℝ → ℂ) :
    sqNorm (fun y => Complex.I * (a : ℂ) * v y) = a ^ 2 * sqNorm v := by
  have hfun :
      (fun y => Complex.I * (a : ℂ) * v y) =
        (fun y => Complex.I * ((a : ℂ) * v y)) := by
    funext y
    exact mul_assoc _ _ _
  rw [hfun, sqNorm_I_mul, sqNorm_real_mul]

/-- Cauchy–Schwarz for an imaginary real multiple of the first argument. -/
private theorem realPair_I_real_mul_sq_le {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (a : ℝ) :
    realPair (fun y => Complex.I * (a : ℂ) * f y) g ^ 2 ≤
      a ^ 2 * sqNorm f * sqNorm g := by
  have hcont : Continuous (fun y => Complex.I * (a : ℂ) * f y) :=
    continuous_const.mul hf
  have hbound := realPair_sq_le hcont hg
  rw [sqNorm_I_real_mul] at hbound
  exact hbound

/-- A real-coordinate integration-by-parts identity. -/
private theorem test_integral_re_im_by_parts {f g : ℝ → ℂ}
    (hf : IsLineTest f) (hg : IsLineTest g) :
    (∫ y in (-1 : ℝ)..1,
      (deriv f y).re * (g y).im + (f y).re * (deriv g y).im) = 0 := by
  have hdf : Continuous (fun y => (deriv f y).re) :=
    Complex.continuous_re.comp (test_deriv hf).smooth.continuous
  have hdg : Continuous (fun y => (deriv g y).im) :=
    Complex.continuous_im.comp (test_deriv hg).smooth.continuous
  have h := intervalIntegral.integral_deriv_mul_eq_sub
    (a := (-1 : ℝ)) (b := (1 : ℝ))
    (u := fun y => (f y).re) (v := fun y => (g y).im)
    (u' := fun y => (deriv f y).re)
    (v' := fun y => (deriv g y).im)
    (fun y _ => Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
      (((hf.smooth.differentiable (by simp)) y).hasDerivAt))
    (fun y _ => Complex.imCLM.hasFDerivAt.comp_hasDerivAt y
      (((hg.smooth.differentiable (by simp)) y).hasDerivAt))
    (hdf.intervalIntegrable _ _) (hdg.intervalIntegrable _ _)
  simpa only [test_zero_left hf, test_zero_right hf, Complex.zero_re,
    zero_mul, sub_self] using h

/-- Integration by parts and the imaginary factor make this derivative
pairing symmetric. -/
private theorem realPair_I_deriv_swap {f g : ℝ → ℂ}
    (hf : IsLineTest f) (hg : IsLineTest g) (a : ℝ) :
    realPair (fun y => Complex.I * (a : ℂ) * deriv f y) g =
      realPair (fun y => Complex.I * (a : ℂ) * deriv g y) f := by
  have hfc : Continuous f := hf.smooth.continuous
  have hgc : Continuous g := hg.smooth.continuous
  have hdfc : Continuous (deriv f) := (test_deriv hf).smooth.continuous
  have hdgc : Continuous (deriv g) := (test_deriv hg).smooth.continuous
  have hF : Continuous
      (fun y => ((Complex.I * (a : ℂ) * deriv f y) * conj (g y)).re) := by
    fun_prop
  have hG : Continuous
      (fun y => ((Complex.I * (a : ℂ) * deriv g y) * conj (f y)).re) := by
    fun_prop
  have hH₁ : Continuous
      (fun y => (deriv f y).re * (g y).im +
        (f y).re * (deriv g y).im) := by
    fun_prop
  have hH₂ : Continuous
      (fun y => (deriv g y).re * (f y).im +
        (g y).re * (deriv f y).im) := by
    fun_prop
  have hfg := test_integral_re_im_by_parts hf hg
  have hgf := test_integral_re_im_by_parts hg hf
  have heq :
      (∫ y in (-1 : ℝ)..1,
        ((Complex.I * (a : ℂ) * deriv f y) * conj (g y)).re -
          ((Complex.I * (a : ℂ) * deriv g y) * conj (f y)).re) =
      ∫ y in (-1 : ℝ)..1,
        a * (((deriv f y).re * (g y).im +
          (f y).re * (deriv g y).im) -
          ((deriv g y).re * (f y).im +
          (g y).re * (deriv f y).im)) := by
    apply intervalIntegral.integral_congr
    intro y hy
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [intervalIntegral.integral_sub
      (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      (hH₁.intervalIntegrable _ _) (hH₂.intervalIntegrable _ _),
    hfg, hgf] at heq
  unfold realPair
  linarith only [heq]

/-- The two derivative cross terms coincide after integration by parts. -/
private theorem pairProd_parity_ibp {v η : ℝ → ℂ}
    (hv : IsLineTest v) (hη : IsLineTest η) (a b : ℝ) :
    pairProd a b v η =
      pairProd 0 b (evenPart v) (evenPart η) +
      pairProd 0 b (oddPart v) (oddPart η) +
      2 * realPair
        (fun y => Complex.I * (a : ℂ) * deriv (evenPart v) y)
        (oddPart v) := by
  rw [pairProd_parity_split hv hη a b,
    realPair_I_deriv_swap (test_oddPart hv) (test_evenPart hv) a]
  ring

/-- Squared control of the remaining derivative cross term. -/
private theorem pairProd_cross_sq_le {v η : ℝ → ℂ}
    (hv : IsLineTest v) (hη : IsLineTest η) (a b : ℝ) :
    (pairProd a b v η -
      pairProd 0 b (evenPart v) (evenPart η) -
      pairProd 0 b (oddPart v) (oddPart η)) ^ 2 ≤
      4 * a ^ 2 * sqNorm (deriv (evenPart v)) * sqNorm (oddPart v) := by
  have hbound := realPair_I_real_mul_sq_le
    (test_deriv (test_evenPart hv)).smooth.continuous
    (test_oddPart hv).smooth.continuous a
  rw [pairProd_parity_ibp hv hη a b]
  nlinarith only [hbound]

/-- A weighted consequence of `hall`. Only one square root is needed:
scale velocity by `b / (sqrt s * m)` and then multiply the inequality by `m`. -/
private theorem hall_weighted {ν : ℝ}
    (hall : ∀ b ≠ 0, ∀ v η, IsLineTest v → IsLineTest η →
      0 ≤ ν * pairDiss (b ^ 2) v η + pairProd 0 b v η)
    {s : ℝ} (hs : 0 < s)
    {v η : ℝ → ℂ} (hv : IsLineTest v) (hη : IsLineTest η)
    (b : ℝ) {m : ℝ} (hm : 0 < m) :
    0 ≤ ν * (b ^ 2 / s / m * velocityDiss s v +
      m * vorticityDiss s η) + pairProd 0 b v η := by
  let κ : ℝ := Real.sqrt s
  let c : ℝ := b / (κ * m)
  have hκsq : κ ^ 2 = s := Real.sq_sqrt hs.le
  have hκ : κ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  have hweight : m * c ^ 2 = b ^ 2 / s / m := by
    dsimp only [c]
    rw [div_pow, mul_pow, hκsq]
    field_simp [ne_of_gt hs, ne_of_gt hm]
    <;> ring
  have hprod : m * κ * c = b := by
    dsimp only [c]
    field_simp [hκ, ne_of_gt hm]
    <;> ring
  have hh := hall_rescaled hall hκ hκsq hv hη c 1
  have hmul := mul_nonneg hm.le hh
  have heq :
      m * (ν * (c ^ 2 * velocityDiss s v +
        (1 : ℝ) ^ 2 * vorticityDiss s η) +
        κ * c * 1 * realPair η v) =
      ν * (b ^ 2 / s / m * velocityDiss s v +
        m * vorticityDiss s η) + b * realPair η v := by
    calc
      _ = ν * ((m * c ^ 2) * velocityDiss s v +
            m * vorticityDiss s η) +
          (m * κ * c) * realPair η v := by ring
      _ = _ := by rw [hweight, hprod]
  rw [heq] at hmul
  rw [pairProd_zero_eq_realPair]
  exact hmul

private theorem oblique_frequency_pos {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    0 < a ^ 2 + b ^ 2 := by
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)

private theorem oblique_alpha_bounds {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    0 ≤ b ^ 2 / (a ^ 2 + b ^ 2) ∧
      b ^ 2 / (a ^ 2 + b ^ 2) < 1 := by
  have hs := oblique_frequency_pos ha b
  refine ⟨div_nonneg (sq_nonneg b) hs.le, ?_⟩
  apply (div_lt_iff₀ hs).mpr
  have ha₂ : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  nlinarith only [ha₂]

/-- An explicit scaling weight preserves almost all of `1 - α`. -/
private theorem oblique_weight_bounds {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let m : ℝ := 1 - (1 - α) / 1000
    0 < m ∧ α < m ∧ m < 1 ∧
      (0.999 : ℝ) * (1 - α) ≤ 1 - α / m := by
  let m : ℝ := 1 - (1 - α) / 1000
  change 0 < m ∧ α < m ∧ m < 1 ∧
    (0.999 : ℝ) * (1 - α) ≤ 1 - α / m
  have hm : 0 < m := by
    dsimp only [m]
    linarith only [hα0]
  have ham : α < m := by
    dsimp only [m]
    linarith only [hα1]
  have hm1 : m < 1 := by
    dsimp only [m]
    linarith only [hα1]
  refine ⟨hm, ham, hm1, ?_⟩
  have hdiff : 0 ≤ m - α := sub_nonneg.mpr ham.le
  have hscale := mul_le_mul_of_nonneg_left hm1.le hdiff
  have hquot : m - α ≤ (m - α) / m :=
    (le_div_iff₀ hm).mpr (by simpa only [mul_one] using hscale)
  have heq : (m - α) / m = 1 - α / m := by
    rw [sub_div, div_self (ne_of_gt hm)]
  rw [heq] at hquot
  have hdiff_eq : m - α = (0.999 : ℝ) * (1 - α) := by
    dsimp only [m]
    ring
  rw [hdiff_eq] at hquot
  exact hquot

/-- Weighted arithmetic-geometric mean, stated directly for a squared
bound on a possibly negative production term. -/
private theorem weighted_sq_absorb {p x y A B : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : p ^ 2 ≤ 4 * A * B * x * y) :
    0 ≤ A * x + B * y + p := by
  have hS : 0 ≤ A * x + B * y :=
    add_nonneg (mul_nonneg hA hx) (mul_nonneg hB hy)
  have hsq : p ^ 2 ≤ (A * x + B * y) ^ 2 := by
    nlinarith only [hp, sq_nonneg (A * x - B * y)]
  by_contra h
  have hneg : A * x + B * y + p < 0 := lt_of_not_ge h
  have hpos : 0 < A * x + B * y - p := by
    linarith only [hS, hneg]
  have hbad :
      (A * x + B * y - p) * (A * x + B * y + p) < 0 :=
    mul_neg_of_pos_of_neg hpos hneg
  nlinarith only [hsq, hbad]

/-- The polynomial margin controls the two Young-inequality coefficients. -/
private theorem oblique_coefficient_bound {ν s δ a b : ℝ}
    (hν : 1 / 20.7315 ≤ ν) (hs : 0 < s) (hδ : 0 < δ)
    (hb : b ^ 2 ≤ s) (haδ : (0.999 : ℝ) * a ^ 2 ≤ s * δ) :
    b ^ 2 / (4 * (0.999 * ν) * (9 + s)) +
      a ^ 2 / ((0.999 * ν) * δ * (9 + 2 * s)) <
      (0.999 * ν) * (9 + s) ^ 2 := by
  let c : ℝ := 0.999 * ν
  let L : ℝ := 9 + s
  let J : ℝ := 9 + 2 * s
  have hνpos : 0 < ν :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 20.7315) hν
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hL : 0 < L := by
    dsimp only [L]
    linarith only [hs]
  have hJ : 0 < J := by
    dsimp only [J]
    linarith only [hs]
  have hνsq : (0.999 / 20.7315 : ℝ) ^ 2 ≤ c ^ 2 := by
    dsimp only [c]
    nlinarith only [hν, sq_nonneg (ν - (1 / 20.7315 : ℝ))]
  have hbase := oblique_scalar_margin hs.le
  change (0.999 : ℝ) * s * J + 4 * s * L <
    4 * (0.999 : ℝ) * (0.999 / 20.7315 : ℝ) ^ 2 * L ^ 3 * J at hbase
  have hscale := mul_le_mul_of_nonneg_right hνsq
    (show 0 ≤ 4 * (0.999 : ℝ) * L ^ 3 * J by positivity)
  have hmargin :
      (0.999 : ℝ) * s * J + 4 * s * L <
        4 * (0.999 : ℝ) * c ^ 2 * L ^ 3 * J := by
    nlinarith only [hbase, hscale]
  have hden : 0 < 4 * (0.999 : ℝ) * c * L * J := by
    positivity
  have hformula :
      (s / (4 * c * L) + (s / (0.999 : ℝ)) / (c * J)) *
          (4 * (0.999 : ℝ) * c * L * J) =
        (0.999 : ℝ) * s * J + 4 * s * L := by
    field_simp [ne_of_gt hc, ne_of_gt hL, ne_of_gt hJ]
    <;> ring
  have hrhs :
      (c * L ^ 2) * (4 * (0.999 : ℝ) * c * L * J) =
        4 * (0.999 : ℝ) * c ^ 2 * L ^ 3 * J := by
    ring
  have hlarge :
      s / (4 * c * L) + (s / (0.999 : ℝ)) / (c * J) < c * L ^ 2 := by
    by_contra h
    have hbad :=
      mul_le_mul_of_nonneg_right (le_of_not_gt h) hden.le
    rw [hformula, hrhs] at hbad
    exact (not_le_of_gt hmargin) hbad
  have hfrac : a ^ 2 / δ ≤ s / (0.999 : ℝ) := by
    apply (div_le_iff₀ hδ).mpr
    calc
      a ^ 2 ≤ (s * δ) / (0.999 : ℝ) :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.999)).mpr (by
          nlinarith only [haδ])
      _ = (s / (0.999 : ℝ)) * δ := by ring
  have hleft₁ :
      b ^ 2 / (4 * c * L) ≤ s / (4 * c * L) :=
    div_le_div_of_nonneg_right hb (by positivity)
  have hquot :
      a ^ 2 / (c * δ * J) = (a ^ 2 / δ) / (c * J) := by
    field_simp [ne_of_gt hc, ne_of_gt hδ, ne_of_gt hJ]
    <;> ring
  have hleft₂ :
      a ^ 2 / (c * δ * J) ≤ (s / (0.999 : ℝ)) / (c * J) := by
    rw [hquot]
    exact div_le_div_of_nonneg_right hfrac (by positivity)
  exact lt_of_le_of_lt (add_le_add hleft₁ hleft₂) hlarge

/-- Absorb the odd production and the derivative cross production, leaving
a fixed fraction of all three available dissipation terms. -/
private theorem oblique_absorption
    {ν s δ a b M U H W E V p q : ℝ}
    (hν : 0 < ν) (hs : 0 < s) (hδ : 0 < δ)
    (hW : 0 ≤ W) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hM : (9 + 2 * s) * W ≤ M)
    (hH : (9 + s) * E ≤ H)
    (hU : (9 + s) ^ 2 * V ≤ U)
    (hp : p ^ 2 ≤ b ^ 2 * V * E)
    (hq : q ^ 2 ≤ 4 * a ^ 2 * W * V)
    (hcoef :
      b ^ 2 / (4 * (0.999 * ν) * (9 + s)) +
        a ^ 2 / ((0.999 * ν) * δ * (9 + 2 * s)) ≤
        (0.999 * ν) * (9 + s) ^ 2) :
    0 ≤ (0.999 * ν) * (δ * M + U + H) + p + q := by
  let c : ℝ := 0.999 * ν
  let L : ℝ := 9 + s
  let J : ℝ := 9 + 2 * s
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hL : 0 < L := by
    dsimp only [L]
    linarith only [hs]
  have hJ : 0 < J := by
    dsimp only [J]
    linarith only [hs]
  have hpcoef :
      4 * (c * L) * (b ^ 2 / (4 * c * L)) = b ^ 2 := by
    field_simp [ne_of_gt hc, ne_of_gt hL]
    <;> ring
  have hqcoef :
      4 * (c * δ * J) * (a ^ 2 / (c * δ * J)) = 4 * a ^ 2 := by
    field_simp [ne_of_gt hc, ne_of_gt hδ, ne_of_gt hJ]
    <;> ring
  have hpbound :
      p ^ 2 ≤ 4 * (c * L) * (b ^ 2 / (4 * c * L)) * E * V := by
    rw [hpcoef]
    nlinarith only [hp]
  have hqbound :
      q ^ 2 ≤ 4 * (c * δ * J) * (a ^ 2 / (c * δ * J)) * W * V := by
    rw [hqcoef]
    exact hq
  have hpa := weighted_sq_absorb hE hV
    (show 0 ≤ c * L by positivity)
    (show 0 ≤ b ^ 2 / (4 * c * L) by positivity) hpbound
  have hqa := weighted_sq_absorb hW hV
    (show 0 ≤ c * δ * J by positivity)
    (show 0 ≤ a ^ 2 / (c * δ * J) by positivity) hqbound
  change J * W ≤ M at hM
  change L * E ≤ H at hH
  change L ^ 2 * V ≤ U at hU
  change b ^ 2 / (4 * c * L) + a ^ 2 / (c * δ * J) ≤ c * L ^ 2 at hcoef
  have hm := mul_le_mul_of_nonneg_left hM
    (show 0 ≤ c * δ by positivity)
  have hh := mul_le_mul_of_nonneg_left hH hc.le
  have hu := mul_le_mul_of_nonneg_left hU hc.le
  have hv := mul_le_mul_of_nonneg_right hcoef hV
  change 0 ≤ c * (δ * M + U + H) + p + q
  nlinarith only [hpa, hqa, hm, hh, hu, hv]

/-- If the energy form is nonnegative for all fields that do not depend on `x`, it is coercive at every wavevector with `a ≠ 0`. -/
theorem exists_gap_oblique {ν : ℝ} (hν : 1 / 20.7315 ≤ ν)
    (hall : ∀ b ≠ 0, ∀ v η, IsLineTest v → IsLineTest η → 0 ≤ ν * pairDiss (b ^ 2) v η + pairProd 0 b v η) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃ ε > 0, ∀ v η, IsLineTest v → IsLineTest η →
      ε * pairDiss (a ^ 2 + b ^ 2) v η ≤ ν * pairDiss (a ^ 2 + b ^ 2) v η + pairProd a b v η := by
  let s : ℝ := a ^ 2 + b ^ 2
  let α : ℝ := b ^ 2 / s
  let m : ℝ := 1 - (1 - α) / 1000
  let δ : ℝ := 1 - α / m
  have hs : 0 < s := oblique_frequency_pos ha b
  have hνpos : 0 < ν :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 20.7315) hν
  have hα : 0 ≤ α ∧ α < 1 := oblique_alpha_bounds ha b
  have hw := oblique_weight_bounds hα.1 hα.2
  change 0 < m ∧ α < m ∧ m < 1 ∧
    (0.999 : ℝ) * (1 - α) ≤ δ at hw
  obtain ⟨hm, ham, hm1, hδbound⟩ := hw
  have hαgap : 0 < 1 - α := sub_pos.mpr hα.2
  have hδ : 0 < δ :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 0.999 * (1 - α)) hδbound
  have hcancel : s * α = b ^ 2 := by
    dsimp only [α]
    field_simp [ne_of_gt hs]
  have hfreq : s * (1 - α) = a ^ 2 := by
    have heq : s = a ^ 2 + b ^ 2 := rfl
    nlinarith only [heq, hcancel]
  have haδ : (0.999 : ℝ) * a ^ 2 ≤ s * δ := by
    have hh := mul_le_mul_of_nonneg_left hδbound hs.le
    nlinarith only [hh, hfreq]
  have hb : b ^ 2 ≤ s := by
    dsimp only [s]
    nlinarith only [sq_nonneg a]
  have hcoef := oblique_coefficient_bound hν hs hδ hb haδ
  have hret : 0 < (1 - (0.999 : ℝ)) * ν := by
    positivity
  have hmgap : 0 < 1 - m := sub_pos.mpr hm1
  let ε : ℝ :=
    min ((1 - (0.999 : ℝ)) * ν * δ)
      (min (ν * (1 - m)) ((1 - (0.999 : ℝ)) * ν))
  have hε : 0 < ε := by
    dsimp only [ε]
    exact lt_min (mul_pos hret hδ)
      (lt_min (mul_pos hνpos hmgap) hret)
  have hεM : ε ≤ (1 - (0.999 : ℝ)) * ν * δ :=
    min_le_left _ _
  have hεN : ε ≤ ν * (1 - m) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hεU : ε ≤ (1 - (0.999 : ℝ)) * ν :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨ε, hε, ?_⟩
  intro v η hv hη
  let M : ℝ := velocityDiss s (evenPart v)
  let N : ℝ := vorticityDiss s (evenPart η)
  let U : ℝ := velocityDiss s (oddPart v)
  let H : ℝ := vorticityDiss s (oddPart η)
  let pe : ℝ := pairProd 0 b (evenPart v) (evenPart η)
  let po : ℝ := pairProd 0 b (oddPart v) (oddPart η)
  let q : ℝ := pairProd a b v η - pe - po
  have hhall := hall_weighted hall hs
    (test_evenPart hv) (test_evenPart hη) b hm
  change 0 ≤ ν * (α / m * M + m * N) + pe at hhall
  have hp :
      po ^ 2 ≤ b ^ 2 * sqNorm (oddPart v) * sqNorm (oddPart η) :=
    pairProd_basic_sq_le (test_oddPart hv) (test_oddPart hη) b
  have hq :
      q ^ 2 ≤ 4 * a ^ 2 * sqNorm (deriv (evenPart v)) * sqNorm (oddPart v) :=
    pairProd_cross_sq_le hv hη a b
  have hrest :
      0 ≤ (0.999 * ν) * (δ * M + U + H) + po + q :=
    oblique_absorption hνpos hs hδ
      (sqNorm_nonneg (deriv (evenPart v)))
      (sqNorm_nonneg (oddPart η))
      (sqNorm_nonneg (oddPart v))
      (velocityDiss_evenPart_deriv_lower hv s)
      (vorticityDiss_oddPart_lower hη s)
      (velocityDiss_oddPart_lower hv hs.le)
      hp hq hcoef.le
  have hM0 : 0 ≤ M := velocityDiss_nonneg hs.le _
  have hN0 : 0 ≤ N := vorticityDiss_nonneg hs.le _
  have hU0 : 0 ≤ U := velocityDiss_nonneg hs.le _
  have hH0 : 0 ≤ H := vorticityDiss_nonneg hs.le _
  have hεMM := mul_le_mul_of_nonneg_right hεM hM0
  have hεNN := mul_le_mul_of_nonneg_right hεN hN0
  have hεUU := mul_le_mul_of_nonneg_right hεU hU0
  have hεHH := mul_le_mul_of_nonneg_right hεU hH0
  have hsplit : pairDiss s v η = M + N + U + H := by
    calc
      pairDiss s v η =
          pairDiss s (evenPart v) (evenPart η) +
            pairDiss s (oddPart v) (oddPart η) :=
        (pairDiss_parity_split hv hη s).symm
      _ = M + N + U + H := by
        simp only [pairDiss_eq_components]
        dsimp only [M, N, U, H]
        ring
  change ε * pairDiss s v η ≤ ν * pairDiss s v η + pairProd a b v η
  rw [hsplit]
  dsimp only [δ] at hrest hεMM
  dsimp only [q] at hrest
  nlinarith only [hhall, hrest, hεMM, hεNN, hεUU, hεHH]

end ShearStability.Couette
