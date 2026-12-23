-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Forms
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A cut-off near the walls, as a function of the wall coordinate

The wall coordinate is `y` in the channel and `y² + z²` in the pipe. All functions of this file depend on it only.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ## The square of the height -/

/-- The square of the height as a function of the wall coordinate. -/
def Domain.wallSq : Domain → ℝ → ℝ
  | .channel _ _, s => s ^ 2
  | .pipe _, s => s
  | .infiniteChannel, s => s ^ 2
  | .infinitePipe, s => s

theorem Domain.contDiff_wallSq (D : Domain) : ContDiff ℝ ∞ D.wallSq := by
  cases D with
  | channel Lx Lz => exact (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => s ^ 2)
  | pipe Lx => exact (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => s)
  | infiniteChannel => exact (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => s ^ 2)
  | infinitePipe => exact (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => s)

theorem Domain.height_eq_sqrt (D : Domain) (p : Point) : D.height p = √(D.wallSq (D.wallCoord p)) := by
  cases D with
  | channel Lx Lz => exact (Real.sqrt_sq_eq_abs _).symm
  | pipe Lx => rfl
  | infiniteChannel => exact (Real.sqrt_sq_eq_abs _).symm
  | infinitePipe => rfl

theorem Domain.mem_region_iff (D : Domain) (p : Point) : p ∈ D.region ↔ D.wallSq (D.wallCoord p) < 1 := by
  change D.height p < 1 ↔ _
  rw [D.height_eq_sqrt, sqrt_lt_one_iff]

theorem Domain.abs_deriv_wallSq_le (D : Domain) {s : ℝ} (hs : s ∈ D.profileInterval) : |deriv D.wallSq s| ≤ 2 := by
  have hsq : s ∈ Icc (-1 : ℝ) 1 → |deriv (fun s : ℝ => s ^ 2) s| ≤ 2 := fun h => by
    have h' := abs_le.2 h
    rw [deriv_pow_field, abs_mul]
    norm_num
    linarith
  have hid : |deriv (fun s : ℝ => s) s| ≤ 2 := by simp
  cases D with
  | channel Lx Lz => exact hsq hs
  | pipe Lx => exact hid
  | infiniteChannel => exact hsq hs
  | infinitePipe => exact hid

/-! ## The cut-off -/

theorem exists_bound_deriv_smoothTransition : ∃ K, 0 ≤ K ∧ ∀ t, |deriv Real.smoothTransition t| ≤ K := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hK t ht).trans (le_max_left _ _)
  have hzero : deriv Real.smoothTransition t = 0 := by
    rcases lt_or_ge t 0 with h | h
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with r hr using Real.smoothTransition.zero_of_nonpos (le_of_lt hr)
      rw [hev.deriv_eq, deriv_const]
    · have h1 : 1 < t := not_le.1 fun h' => ht ⟨h, h'⟩
      have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h1] with r hr using Real.smoothTransition.one_of_one_le (le_of_lt hr)
      rw [hev.deriv_eq, deriv_const]
  rw [hzero, abs_zero]
  exact le_max_right _ _

/-- The cut-off: zero where the square of the height is at least `1 - δ / 2`, one where it is at most `1 - δ`. -/
noncomputable def Domain.cutoff (D : Domain) (δ : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * ((1 - D.wallSq s) / δ) - 1)

theorem Domain.contDiff_cutoff (D : Domain) (δ : ℝ) : ContDiff ℝ ∞ (D.cutoff δ) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul ((contDiff_const.sub D.contDiff_wallSq).div_const δ)).sub contDiff_const)

theorem Domain.cutoff_mem_Icc (D : Domain) (δ s : ℝ) : D.cutoff δ s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem Domain.cutoff_eq_zero (D : Domain) {δ s : ℝ} (hδ : 0 < δ) (hs : 1 - δ / 2 ≤ D.wallSq s) :
    D.cutoff δ s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h : (1 - D.wallSq s) / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ hδ]
    linarith
  linarith

theorem Domain.cutoff_eq_one (D : Domain) {δ s : ℝ} (hδ : 0 < δ) (hs : D.wallSq s ≤ 1 - δ) : D.cutoff δ s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h : 1 ≤ (1 - D.wallSq s) / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  linarith

theorem Domain.exists_bound_deriv_cutoff (D : Domain) : ∃ K, 0 ≤ K ∧ ∀ δ, 0 < δ → ∀ s ∈ D.profileInterval,
    |deriv (D.cutoff δ) s| ≤ K / δ := by
  obtain ⟨K, hK, hbd⟩ := exists_bound_deriv_smoothTransition
  refine ⟨4 * K, by positivity, fun δ hδ s hs => ?_⟩
  have hsq : HasDerivAt D.wallSq (deriv D.wallSq s) s :=
    (D.contDiff_wallSq.differentiable (by simp) s).hasDerivAt
  have harg : HasDerivAt (fun s => 2 * ((1 - D.wallSq s) / δ) - 1) (2 * (-deriv D.wallSq s / δ)) s :=
    (((hsq.const_sub 1).div_const δ).const_mul 2).sub_const 1
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 * ((1 - D.wallSq s) / δ) - 1))
      (2 * ((1 - D.wallSq s) / δ) - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hcomp : deriv (D.cutoff δ) s = _ := (hst.comp s harg).deriv
  rw [hcomp, abs_mul, abs_mul, abs_div, abs_neg, abs_two, abs_of_pos hδ]
  have h₁ := hbd (2 * ((1 - D.wallSq s) / δ) - 1)
  have h₂ : 2 * (|deriv D.wallSq s| / δ) ≤ 4 / δ := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [D.abs_deriv_wallSq_le hs]) hδ.le
  calc _ ≤ K * (4 / δ) := mul_le_mul h₁ h₂ (by positivity) hK
    _ = 4 * K / δ := by ring

/-! ## Functions of the wall coordinate -/

/-- The chain rule for a function of the wall coordinate. -/
theorem Domain.partialD_comp_wallCoord (D : Domain) {Q : ℝ → ℝ} (hQ : ContDiffOn ℝ ∞ Q D.profileInterval) {p : Point}
    (hp : p ∈ D.region) (j : Fin 3) : partialD j (fun p => Q (D.wallCoord p)) p =
      derivWithin Q D.profileInterval (D.wallCoord p) * partialD j D.wallCoord p := by
  have hP : HasDerivWithinAt Q (derivWithin Q D.profileInterval (D.wallCoord p)) D.profileInterval (D.wallCoord p) :=
    (hQ.differentiableOn (by simp) _ (D.mapsTo_wallCoord hp)).hasDerivWithinAt
  have hs : HasFDerivWithinAt D.wallCoord (fderiv ℝ D.wallCoord p) D.region p :=
    (D.contDiff_wallCoord.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt
  have hcomp := (hP.comp_hasFDerivWithinAt p hs D.mapsTo_wallCoord).hasFDerivAt (D.isOpen_region.mem_nhds hp)
  rw [partialD, partialD]
  change fderiv ℝ (Q ∘ D.wallCoord) p (axis j) = _
  rw [hcomp.fderiv]
  simp

/-- The profile with the cut-off. -/
noncomputable def ShearFlow.cutProfile (F : ShearFlow) (δ : ℝ) (s : ℝ) : ℝ := F.domain.cutoff δ s * F.profile s

theorem ShearFlow.contDiffOn_cutProfile (F : ShearFlow) (hF : F.Admissible) (δ : ℝ) :
    ContDiffOn ℝ ∞ (F.cutProfile δ) F.domain.profileInterval :=
  (F.domain.contDiff_cutoff δ).contDiffOn.mul (F.contDiffOn_profile hF)

/-- The cut-off profile has the same slope away from the walls. -/
theorem ShearFlow.derivWithin_cutProfile_eq (F : ShearFlow) {δ s : ℝ} (hδ : 0 < δ)
    (hs : F.domain.wallSq s < 1 - δ) :
    derivWithin (F.cutProfile δ) F.domain.profileInterval s = derivWithin F.profile F.domain.profileInterval s := by
  have hev : F.cutProfile δ =ᶠ[𝓝 s] F.profile := by
    filter_upwards [(isOpen_lt F.domain.contDiff_wallSq.continuous continuous_const).mem_nhds hs] with r hr
    rw [cutProfile, F.domain.cutoff_eq_one hδ (le_of_lt hr), one_mul]
  exact Filter.EventuallyEq.derivWithin_eq (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds

/-- The change of the slope by the cut-off is at most `K / δ`. -/
theorem ShearFlow.exists_bound_cutProfile (F : ShearFlow) (hF : F.Admissible) : ∃ K, 0 ≤ K ∧ ∀ δ, 0 < δ → δ ≤ 1 →
    ∀ s ∈ F.domain.profileInterval, |derivWithin F.profile F.domain.profileInterval s
      - derivWithin (F.cutProfile δ) F.domain.profileInterval s| ≤ K / δ := by
  have hP := F.contDiffOn_profile hF
  obtain ⟨M₀, h₀⟩ := F.domain.isCompact_profileInterval.exists_bound_of_continuousOn hP.continuousOn
  obtain ⟨M₁, h₁⟩ := F.domain.isCompact_profileInterval.exists_bound_of_continuousOn
    (hP.continuousOn_derivWithin F.domain.uniqueDiffOn_profileInterval (by simp))
  obtain ⟨K, hK, hbd⟩ := F.domain.exists_bound_deriv_cutoff
  refine ⟨max M₁ 0 + K * max M₀ 0, by positivity, fun δ hδ hδ1 s hs => ?_⟩
  have hc : HasDerivWithinAt (F.domain.cutoff δ) (deriv (F.domain.cutoff δ) s) F.domain.profileInterval s :=
    ((F.domain.contDiff_cutoff δ).differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
  have hp : HasDerivWithinAt F.profile (derivWithin F.profile F.domain.profileInterval s) F.domain.profileInterval s :=
    (hP.differentiableOn (by simp) s hs).hasDerivWithinAt
  have hprod : derivWithin (F.cutProfile δ) F.domain.profileInterval s = _ :=
    (hc.mul hp).derivWithin (F.domain.uniqueDiffOn_profileInterval s hs)
  rw [hprod]
  obtain ⟨hc0, hc1⟩ := F.domain.cutoff_mem_Icc δ s
  have e : derivWithin F.profile F.domain.profileInterval s - (deriv (F.domain.cutoff δ) s * F.profile s
      + F.domain.cutoff δ s * derivWithin F.profile F.domain.profileInterval s)
      = (1 - F.domain.cutoff δ s) * derivWithin F.profile F.domain.profileInterval s
        - deriv (F.domain.cutoff δ) s * F.profile s := by ring
  rw [e]
  have b₁ : |(1 - F.domain.cutoff δ s) * derivWithin F.profile F.domain.profileInterval s| ≤ max M₁ 0 / δ := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    calc _ ≤ 1 * max M₁ 0 := mul_le_mul (by linarith) ((h₁ s hs).trans (le_max_left _ _)) (abs_nonneg _) zero_le_one
      _ ≤ max M₁ 0 / δ := by
        rw [one_mul, le_div_iff₀ hδ]
        exact mul_le_of_le_one_right (le_max_right _ _) hδ1
  have b₂ : |deriv (F.domain.cutoff δ) s * F.profile s| ≤ K / δ * max M₀ 0 := by
    rw [abs_mul]
    exact mul_le_mul (hbd δ hδ s hs) ((h₀ s hs).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  calc _ ≤ _ := abs_sub _ _
    _ ≤ max M₁ 0 / δ + K / δ * max M₀ 0 := add_le_add b₁ b₂
    _ = _ := by ring

end ShearStability
