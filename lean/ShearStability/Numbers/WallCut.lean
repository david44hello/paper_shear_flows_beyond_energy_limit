-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.RollCutoff

/-!
# Profiles that vanish at the walls, cut off near the walls
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set
open scoped ContDiff

private noncomputable def cutProfile (η : ℝ) (V : ℝ → ℝ) (y : ℝ) : ℝ :=
  V y * (Roll.weights ((1 - y ^ 2) / η)).1

private theorem contDiff_wall :
    ContDiff ℝ ∞ (fun y : ℝ => 1 - y ^ 2) :=
  contDiff_const.sub (contDiff_id.pow 2)

private theorem contDiff_cutProfile (η : ℝ) {V : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (cutProfile η V) := by
  exact hV.mul (Roll.contDiff_weights_fst η)

private theorem wall_nonneg {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    0 ≤ 1 - y ^ 2 := by
  have h₁ : 0 ≤ 1 - y := by linarith [hy.2]
  have h₂ : 0 ≤ 1 + y := by linarith [hy.1]
  nlinarith [mul_nonneg h₁ h₂]

private theorem weights_eq_interior {η y : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hy : |y| < 1 - η) :
    Roll.weights ((1 - y ^ 2) / η) = (1, 0, 0) := by
  have hη₁ : 0 ≤ 1 - η := by linarith [hη.2]
  have hprod : 0 ≤ (1 - η - |y|) * (1 - η + |y|) :=
    mul_nonneg (by linarith) (add_nonneg hη₁ (abs_nonneg y))
  have hy₂ : y ^ 2 ≤ (1 - η) ^ 2 := by
    nlinarith [sq_abs y]
  have hpos : 0 < η * (1 - η) :=
    mul_pos hη.1 (by linarith [hη.2])
  have hs : η < 1 - y ^ 2 := by
    nlinarith
  apply Roll.weights_eq
  apply (lt_div_iff₀ hη.1).2
  simpa only [one_mul] using hs

private theorem cutProfile_agrees {η : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (V : ℝ → ℝ) :
    ∀ y, |y| < 1 - η → cutProfile η V y = V y := by
  intro y hy
  simp only [cutProfile, weights_eq_interior hη hy, mul_one]

private theorem cutProfile_vanishes_near_walls {η : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (V : ℝ → ℝ) :
    ∃ ρ < 1, ∀ y, ρ ≤ |y| → cutProfile η V y = 0 := by
  refine ⟨1 - η / 4, by linarith [hη.1], ?_⟩
  intro y hy
  have hρ : 0 ≤ 1 - η / 4 := by
    linarith [hη.2]
  have hprod :
      0 ≤ (|y| - (1 - η / 4)) * (|y| + (1 - η / 4)) :=
    mul_nonneg (sub_nonneg.mpr hy) (add_nonneg (abs_nonneg y) hρ)
  have hy₂ : (1 - η / 4) ^ 2 ≤ y ^ 2 := by
    nlinarith [sq_abs y]
  have hwall : 1 - η / 2 ≤ y ^ 2 := by
    nlinarith [sq_nonneg η]
  change V y * (Roll.weights ((1 - y ^ 2) / η)).1 = 0
  rw [Roll.weights_fst_eq_zero hη.1 hwall, mul_zero]

private theorem exists_abs_bound_on_compact {α : Type*} [TopologicalSpace α]
    {S : Set α} (hS : IsCompact S) {f : α → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, |f x| ≤ C := by
  obtain ⟨M, hM⟩ : BddAbove ((fun x => |f x|) '' S) :=
    (hS.image hf.abs).bddAbove
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), ?_⟩
  intro x hx
  exact (hM ⟨x, hx, rfl⟩).trans (le_max_left M 1)

private theorem exists_weight_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ r, 0 ≤ r →
      |(Roll.weights r).1 - 1| ≤ K ∧
      |(Roll.weights r).2.1| ≤ K ∧
      |(Roll.weights r).2.2| ≤ K := by
  obtain ⟨S, hS, hmem⟩ := Roll.exists_isCompact_weights
  let F : ℝ × ℝ × ℝ → ℝ :=
    fun t => |t.1 - 1| + |t.2.1| + |t.2.2|
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  obtain ⟨K, hK, hbound⟩ := exists_abs_bound_on_compact hS hF
  refine ⟨K, hK, ?_⟩
  intro r hr
  have hb : F (Roll.weights r) ≤ K :=
    (le_abs_self _).trans (hbound _ (hmem r hr))
  dsimp only [F] at hb
  refine ⟨?_, ?_, ?_⟩ <;>
    linarith [abs_nonneg ((Roll.weights r).1 - 1),
      abs_nonneg ((Roll.weights r).2.1),
      abs_nonneg ((Roll.weights r).2.2)]

private theorem cutProfile_sub (η : ℝ) (V : ℝ → ℝ) (y : ℝ) :
    cutProfile η V y - V y =
      V y * ((Roll.weights ((1 - y ^ 2) / η)).1 - 1) := by
  dsimp only [cutProfile]
  ring

private theorem cutProfile_value_bound (n : ℕ) {P : ℝ → ℝ}
    {η y B K : ℝ} (hη : 0 < η) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hPy : |P y| ≤ B)
    (hw : |(Roll.weights ((1 - y ^ 2) / η)).1 - 1| ≤ K) :
    |cutProfile η (fun z => (1 - z ^ 2) ^ n * P z) y -
        (1 - y ^ 2) ^ n * P y| ≤ B * K * η ^ n := by
  by_cases hs : η < 1 - y ^ 2
  · have hr : 1 < (1 - y ^ 2) / η := by
      apply (lt_div_iff₀ hη).2
      simpa only [one_mul] using hs
    have heq := Roll.weights_eq hr
    simp only [cutProfile, heq, mul_one, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hB hK) (pow_nonneg (le_of_lt hη) n)
  · have hs₀ : 0 ≤ 1 - y ^ 2 := wall_nonneg hy
    have hs₁ : 1 - y ^ 2 ≤ η := le_of_not_gt hs
    have hpow : (1 - y ^ 2) ^ n ≤ η ^ n := by
      gcongr <;> assumption
    rw [cutProfile_sub, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg hs₀ n)]
    calc
      (1 - y ^ 2) ^ n * |P y| *
          |(Roll.weights ((1 - y ^ 2) / η)).1 - 1|
          ≤ (η ^ n * B) * K := by
        exact mul_le_mul
          (mul_le_mul hpow hPy (abs_nonneg _)
            (pow_nonneg (le_of_lt hη) n))
          hw (abs_nonneg _)
          (mul_nonneg (pow_nonneg (le_of_lt hη) n) hB)
      _ = B * K * η ^ n := by ring

private theorem exists_cutProfile_value_bounds (n : ℕ) {P : ℝ → ℝ}
    (hP : Continuous P) :
    ∃ C : ℝ, 0 < C ∧ ∀ η, 0 < η → ∀ y ∈ Icc (-1 : ℝ) 1,
      |cutProfile η (fun z => (1 - z ^ 2) ^ n * P z) y -
        (1 - y ^ 2) ^ n * P y| ≤ C * η ^ n := by
  obtain ⟨B, hB, hPb⟩ := exists_abs_bound_on_compact isCompact_Icc hP
  obtain ⟨K, hK, hKb⟩ := exists_weight_bounds
  refine ⟨B * K, mul_pos hB hK, ?_⟩
  intro η hη y hy
  have hr : 0 ≤ (1 - y ^ 2) / η :=
    div_nonneg (wall_nonneg hy) (le_of_lt hη)
  exact cutProfile_value_bound n hη hy (le_of_lt hB) (le_of_lt hK)
    (hPb y hy) (hKb _ hr).1

private theorem hasDerivAt_wall (y : ℝ) :
    HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-2 * y) y := by
  convert (hasDerivAt_const y (1 : ℝ)).sub
    ((hasDerivAt_id y).pow 2) using 1 <;> (try dsimp) <;> ring
  all_goals rfl

private theorem hasDerivAt_profile_single {P : ℝ → ℝ} {p y : ℝ}
    (hP : HasDerivAt P p y) :
    HasDerivAt (fun z => (1 - z ^ 2) * P z)
      (-2 * y * P y + (1 - y ^ 2) * p) y := by
  convert (hasDerivAt_wall y).mul hP using 1 <;> dsimp <;> ring

private theorem hasDerivAt_profile_double {P : ℝ → ℝ} {p y : ℝ}
    (hP : HasDerivAt P p y) :
    HasDerivAt (fun z => (1 - z ^ 2) ^ 2 * P z)
      ((1 - y ^ 2) * (-4 * y * P y + (1 - y ^ 2) * p)) y := by
  convert ((hasDerivAt_wall y).pow 2).mul hP using 1 <;> dsimp <;> ring

private theorem deriv_cutProfile_single {P : ℝ → ℝ} {d η y : ℝ}
    (hd : HasDerivAt (fun z => (1 - z ^ 2) * P z) d y) :
    deriv (cutProfile η (fun z => (1 - z ^ 2) * P z)) y =
      d * (Roll.weights ((1 - y ^ 2) / η)).1 +
        -2 * y * P y * (Roll.weights ((1 - y ^ 2) / η)).2.1 := by
  exact (Roll.hasDerivAt_cut (δ := η) hd).deriv

private theorem exists_bound_with_weights
    {F : ℝ × (ℝ × ℝ × ℝ) → ℝ} (hF : Continuous F) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ Icc (-1 : ℝ) 1,
      ∀ r, 0 ≤ r → |F (y, Roll.weights r)| ≤ C := by
  obtain ⟨S, hS, hmem⟩ := Roll.exists_isCompact_weights
  have hprod : IsCompact ((Icc (-1 : ℝ) 1) ×ˢ S) :=
    isCompact_Icc.prod hS
  obtain ⟨C, hC, hb⟩ := exists_abs_bound_on_compact hprod hF
  refine ⟨C, hC, ?_⟩
  intro y hy r hr
  exact hb (y, Roll.weights r) ⟨hy, hmem r hr⟩

private theorem hasDerivAt_cutProfile_double {P : ℝ → ℝ} {p η y : ℝ}
    (hP : HasDerivAt P p y) :
    HasDerivAt (cutProfile η (fun z => (1 - z ^ 2) ^ 2 * P z))
      ((1 - y ^ 2) * (-4 * y * P y + (1 - y ^ 2) * p) *
          (Roll.weights ((1 - y ^ 2) / η)).1 +
        -2 * y * ((1 - y ^ 2) * P y) *
          (Roll.weights ((1 - y ^ 2) / η)).2.1) y := by
  have hpoly :
      (fun z : ℝ => (1 - z ^ 2) ^ 2 * P z) =
        (fun z : ℝ => (1 - z ^ 2) * ((1 - z ^ 2) * P z)) := by
    funext z
    ring
  have hd := hasDerivAt_profile_double hP
  rw [hpoly] at hd
  have hc := Roll.hasDerivAt_cut (δ := η) hd
  change HasDerivAt
    (cutProfile η (fun z => (1 - z ^ 2) * ((1 - z ^ 2) * P z))) _ y at hc
  rw [← hpoly] at hc
  exact hc

/-! ## Uniform derivative bounds -/

private theorem exists_cut_double_deriv_bounds {P : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P) :
    ∃ D : ℝ, 0 < D ∧ ∀ η ∈ Ioo (0 : ℝ) (1 / 2),
      ∀ y ∈ Icc (-1 : ℝ) 1,
        |deriv (cutProfile η (fun z => (1 - z ^ 2) ^ 2 * P z)) y -
            deriv (fun z => (1 - z ^ 2) ^ 2 * P z) y| ≤ D * η ∧
        |deriv (deriv (cutProfile η (fun z => (1 - z ^ 2) ^ 2 * P z))) y -
            deriv (deriv fun z => (1 - z ^ 2) ^ 2 * P z) y| ≤ D := by
  have hPd : ContDiff ℝ ∞ (deriv P) := by
    apply ContDiff.deriv'
    simpa using hP
  let W : ℝ → ℝ :=
    fun y => -4 * y * P y + (1 - y ^ 2) * deriv P y
  have hW : ContDiff ℝ ∞ W := by
    exact ((contDiff_const.mul contDiff_id).mul hP).add
      (contDiff_wall.mul hPd)
  have hPc : Continuous P := hP.continuous
  have hWc : Continuous W := hW.continuous
  have hWd : Continuous (deriv W) := hW.continuous_deriv (by simp)
  let V : ℝ → ℝ := fun y => (1 - y ^ 2) ^ 2 * P y
  have hVderiv : deriv V = fun y => (1 - y ^ 2) * W y := by
    funext y
    exact (hasDerivAt_profile_double
      ((hP.differentiable (by simp) y).hasDerivAt)).deriv
  have hVsecond (y : ℝ) :
      deriv (deriv V) y = -2 * y * W y + (1 - y ^ 2) * deriv W y := by
    rw [hVderiv]
    exact (hasDerivAt_profile_single
      ((hW.differentiable (by simp) y).hasDerivAt)).deriv
  have hcutderiv (η : ℝ) :
      deriv (cutProfile η V) =
        fun y => (1 - y ^ 2) * W y * (Roll.weights ((1 - y ^ 2) / η)).1 +
          -2 * y * ((1 - y ^ 2) * P y) *
            (Roll.weights ((1 - y ^ 2) / η)).2.1 := by
    funext y
    exact (hasDerivAt_cutProfile_double (η := η)
      ((hP.differentiable (by simp) y).hasDerivAt)).deriv
  have hcutsecond (η y : ℝ) :
      deriv (deriv (cutProfile η V)) y =
        (-2 * y * W y + (1 - y ^ 2) * deriv W y) *
            (Roll.weights ((1 - y ^ 2) / η)).1 +
          (-4 * y * W y - 2 * (1 - y ^ 2) * P y) *
            (Roll.weights ((1 - y ^ 2) / η)).2.1 +
          4 * y ^ 2 * P y * (Roll.weights ((1 - y ^ 2) / η)).2.2 := by
    rw [hcutderiv η]
    exact (Roll.hasDerivAt_cut_second (δ := η)
      ((hP.differentiable (by simp) y).hasDerivAt)
      ((hW.differentiable (by simp) y).hasDerivAt) rfl).deriv
  let F₁ : ℝ × (ℝ × ℝ × ℝ) → ℝ :=
    fun t => W t.1 * (t.2.1 - 1) + -2 * t.1 * P t.1 * t.2.2.1
  let F₂ : ℝ × (ℝ × ℝ × ℝ) → ℝ :=
    fun t =>
      (-2 * t.1 * W t.1 + (1 - t.1 ^ 2) * deriv W t.1) * (t.2.1 - 1) +
        (-4 * t.1 * W t.1 - 2 * (1 - t.1 ^ 2) * P t.1) * t.2.2.1 +
        4 * t.1 ^ 2 * P t.1 * t.2.2.2
  have hF₁ : Continuous F₁ := by
    dsimp only [F₁]
    fun_prop
  have hF₂ : Continuous F₂ := by
    dsimp only [F₂]
    fun_prop
  obtain ⟨A, hA, hAb⟩ := exists_bound_with_weights hF₁
  obtain ⟨B, hB, hBb⟩ := exists_bound_with_weights hF₂
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro η hη y hy
  have hs₀ : 0 ≤ 1 - y ^ 2 := wall_nonneg hy
  have hr : 0 ≤ (1 - y ^ 2) / η :=
    div_nonneg hs₀ (le_of_lt hη.1)
  have hfirsteq :
      deriv (cutProfile η V) y - deriv V y =
        (1 - y ^ 2) * F₁ (y, Roll.weights ((1 - y ^ 2) / η)) := by
    rw [hcutderiv η, hVderiv]
    dsimp only [F₁]
    ring
  have hsecondeq :
      deriv (deriv (cutProfile η V)) y - deriv (deriv V) y =
        F₂ (y, Roll.weights ((1 - y ^ 2) / η)) := by
    rw [hcutsecond η y, hVsecond y]
    dsimp only [F₂]
    ring
  have hfirst :
      |deriv (cutProfile η V) y - deriv V y| ≤ A * η := by
    rw [hfirsteq]
    by_cases hs : η < 1 - y ^ 2
    · have hw : Roll.weights ((1 - y ^ 2) / η) = (1, 0, 0) := by
        apply Roll.weights_eq
        apply (lt_div_iff₀ hη.1).2
        simpa only [one_mul] using hs
      have hz : F₁ (y, Roll.weights ((1 - y ^ 2) / η)) = 0 := by
        simp [hw, F₁]
      rw [hz, mul_zero, abs_zero]
      exact le_of_lt (mul_pos hA hη.1)
    · rw [abs_mul, abs_of_nonneg hs₀]
      calc
        (1 - y ^ 2) * |F₁ (y, Roll.weights ((1 - y ^ 2) / η))|
            ≤ (1 - y ^ 2) * A :=
          mul_le_mul_of_nonneg_left (hAb y hy _ hr) hs₀
        _ ≤ η * A :=
          mul_le_mul_of_nonneg_right (le_of_not_gt hs) (le_of_lt hA)
        _ = A * η := mul_comm _ _
  have hsecond :
      |deriv (deriv (cutProfile η V)) y - deriv (deriv V) y| ≤ B := by
    rw [hsecondeq]
    exact hBb y hy _ hr
  refine ⟨hfirst.trans ?_, hsecond.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith : A ≤ A + B)
      (le_of_lt hη.1)
  · linarith

private theorem exists_cut_single_deriv_bounds {P : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P) :
    ∃ D : ℝ, 0 < D ∧ ∀ η ∈ Ioo (0 : ℝ) (1 / 2),
      ∀ y ∈ Icc (-1 : ℝ) 1,
        |deriv (cutProfile η (fun z => (1 - z ^ 2) * P z)) y -
            deriv (fun z => (1 - z ^ 2) * P z) y| ≤ D := by
  let V : ℝ → ℝ := fun y => (1 - y ^ 2) * P y
  have hV : ContDiff ℝ ∞ V := contDiff_wall.mul hP
  have hPc : Continuous P := hP.continuous
  have hVd : Continuous (deriv V) := hV.continuous_deriv (by simp)
  let F : ℝ × (ℝ × ℝ × ℝ) → ℝ :=
    fun t => deriv V t.1 * (t.2.1 - 1) +
      -2 * t.1 * P t.1 * t.2.2.1
  have hF : Continuous F := by
    dsimp only [F]
    fun_prop
  obtain ⟨D, hD, hDb⟩ := exists_bound_with_weights hF
  refine ⟨D, hD, ?_⟩
  intro η hη y hy
  have hr : 0 ≤ (1 - y ^ 2) / η :=
    div_nonneg (wall_nonneg hy) (le_of_lt hη.1)
  have heq :
      deriv (cutProfile η V) y - deriv V y =
        F (y, Roll.weights ((1 - y ^ 2) / η)) := by
    rw [deriv_cutProfile_single (P := P) (η := η)
      ((hV.differentiable (by simp) y).hasDerivAt)]
    dsimp only [F]
    ring
  change |deriv (cutProfile η V) y - deriv V y| ≤ D
  rw [heq]
  exact hDb y hy _ hr

/-- A profile with a double zero at both walls agrees, up to layers of width `η`, with a smooth profile that vanishes near the walls. The second
derivatives stay bounded in the layers. -/
theorem exists_cut_double {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) : ∃ C, 0 < C ∧ ∀ η ∈ Ioo (0 : ℝ) (1 / 2), ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧
    (∃ ρ < 1, ∀ y, ρ ≤ |y| → u y = 0) ∧ (∀ y, |y| < 1 - η → u y = (1 - y ^ 2) ^ 2 * P y) ∧
    ∀ y ∈ Icc (-1 : ℝ) 1, |u y - (1 - y ^ 2) ^ 2 * P y| ≤ C * η ^ 2 ∧
      |deriv u y - deriv (fun y => (1 - y ^ 2) ^ 2 * P y) y| ≤ C * η ∧
      |deriv (deriv u) y - deriv (deriv fun y => (1 - y ^ 2) ^ 2 * P y) y| ≤ C := by
  obtain ⟨A, hA, hvalue⟩ := exists_cutProfile_value_bounds 2 hP.continuous
  obtain ⟨D, hD, hderiv⟩ := exists_cut_double_deriv_bounds hP
  refine ⟨A + D, add_pos hA hD, ?_⟩
  intro η hη
  refine ⟨cutProfile η (fun y => (1 - y ^ 2) ^ 2 * P y), ?_, ?_, ?_, ?_⟩
  · exact contDiff_cutProfile η ((contDiff_wall.pow 2).mul hP)
  · exact cutProfile_vanishes_near_walls hη _
  · exact cutProfile_agrees hη _
  · intro y hy
    have hv := hvalue η hη.1 y hy
    obtain ⟨hd₁, hd₂⟩ := hderiv η hη y hy
    refine ⟨hv.trans ?_, hd₁.trans ?_, hd₂.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith : A ≤ A + D)
        (sq_nonneg η)
    · exact mul_le_mul_of_nonneg_right (by linarith : D ≤ A + D)
        (le_of_lt hη.1)
    · linarith

/-- A profile with a simple zero at both walls agrees, up to layers of width `η`, with a smooth profile that vanishes near the walls. The first
derivatives stay bounded in the layers. -/
theorem exists_cut_single {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) : ∃ C, 0 < C ∧ ∀ η ∈ Ioo (0 : ℝ) (1 / 2), ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧
    (∃ ρ < 1, ∀ y, ρ ≤ |y| → u y = 0) ∧ (∀ y, |y| < 1 - η → u y = (1 - y ^ 2) * P y) ∧
    ∀ y ∈ Icc (-1 : ℝ) 1, |u y - (1 - y ^ 2) * P y| ≤ C * η ∧ |deriv u y - deriv (fun y => (1 - y ^ 2) * P y) y| ≤ C := by
  obtain ⟨A, hA, hvalue⟩ := exists_cutProfile_value_bounds 1 hP.continuous
  obtain ⟨D, hD, hderiv⟩ := exists_cut_single_deriv_bounds hP
  refine ⟨A + D, add_pos hA hD, ?_⟩
  intro η hη
  refine ⟨cutProfile η (fun y => (1 - y ^ 2) * P y), ?_, ?_, ?_, ?_⟩
  · exact contDiff_cutProfile η (contDiff_wall.mul hP)
  · exact cutProfile_vanishes_near_walls hη _
  · exact cutProfile_agrees hη _
  · intro y hy
    have hv :
        |cutProfile η (fun z => (1 - z ^ 2) * P z) y -
            (1 - y ^ 2) * P y| ≤ A * η := by
      simpa only [pow_one] using hvalue η hη.1 y hy
    have hd := hderiv η hη y hy
    refine ⟨hv.trans ?_, hd.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith : A ≤ A + D)
        (le_of_lt hη.1)
    · linarith

end ShearStability
