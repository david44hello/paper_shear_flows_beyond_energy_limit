-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Integrals
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The base flow and the test fields as functions of the point
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The flow region between the walls, for all `x` (and all `z` in the channel). -/
def Domain.region (D : Domain) : Set Point := {p | D.height p < 1}

theorem Domain.continuous_height (D : Domain) : Continuous D.height := by
  cases D with
  | channel Lx Lz => exact (by fun_prop : Continuous fun p : Point => |p.2.1|)
  | pipe Lx => exact (by fun_prop : Continuous fun p : Point => √(p.2.1 ^ 2 + p.2.2 ^ 2))
  | infiniteChannel => exact (by fun_prop : Continuous fun p : Point => |p.2.1|)
  | infinitePipe => exact (by fun_prop : Continuous fun p : Point => √(p.2.1 ^ 2 + p.2.2 ^ 2))

theorem Domain.isOpen_region (D : Domain) : IsOpen D.region := isOpen_lt D.continuous_height continuous_const

theorem sqrt_lt_one_iff {s : ℝ} : √s < 1 ↔ s < 1 := by
  rw [Real.sqrt_lt' one_pos, one_pow]

theorem Domain.cell_subset_region (D : Domain) : D.cell ⊆ D.region := by
  cases D with
  | channel Lx Lz => exact fun p hp => hp.2.1
  | pipe Lx => exact fun p hp => sqrt_lt_one_iff.2 hp.2
  | infiniteChannel => exact fun p hp => hp
  | infinitePipe => exact fun p hp => sqrt_lt_one_iff.2 hp

theorem Domain.ae_mem_cell (D : Domain) : ∀ᵐ p ∂D.boxMeasure, p ∈ D.cell :=
  ae_restrict_mem D.measurableSet_cell

/-- The variable of the profile. -/
def Domain.wallCoord : Domain → Point → ℝ
  | .channel _ _, p => p.2.1
  | .pipe _, p => p.2.1 ^ 2 + p.2.2 ^ 2
  | .infiniteChannel, p => p.2.1
  | .infinitePipe, p => p.2.1 ^ 2 + p.2.2 ^ 2

/-- The closed interval on which the profile is smooth. -/
def Domain.profileInterval : Domain → Set ℝ
  | .channel _ _ => Icc (-1) 1
  | .pipe _ => Icc 0 1
  | .infiniteChannel => Icc (-1) 1
  | .infinitePipe => Icc 0 1

theorem Domain.isCompact_profileInterval (D : Domain) : IsCompact D.profileInterval := by
  cases D <;> exact isCompact_Icc

theorem Domain.uniqueDiffOn_profileInterval (D : Domain) : UniqueDiffOn ℝ D.profileInterval := by
  cases D <;> exact uniqueDiffOn_Icc (by norm_num)

theorem Domain.contDiff_wallCoord (D : Domain) : ContDiff ℝ ∞ D.wallCoord := by
  cases D with
  | channel Lx Lz => exact (by fun_prop : ContDiff ℝ ∞ fun p : Point => p.2.1)
  | pipe Lx => exact (by fun_prop : ContDiff ℝ ∞ fun p : Point => p.2.1 ^ 2 + p.2.2 ^ 2)
  | infiniteChannel => exact (by fun_prop : ContDiff ℝ ∞ fun p : Point => p.2.1)
  | infinitePipe => exact (by fun_prop : ContDiff ℝ ∞ fun p : Point => p.2.1 ^ 2 + p.2.2 ^ 2)

theorem Domain.mapsTo_wallCoord (D : Domain) : MapsTo D.wallCoord D.region D.profileInterval := by
  cases D with
  | channel Lx Lz => exact fun p hp => abs_le.1 (le_of_lt hp)
  | pipe Lx => exact fun p hp => ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), (sqrt_lt_one_iff.1 hp).le⟩
  | infiniteChannel => exact fun p hp => abs_le.1 (le_of_lt hp)
  | infinitePipe => exact fun p hp => ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), (sqrt_lt_one_iff.1 hp).le⟩

theorem Domain.wallCoord_add_axis_zero (D : Domain) (p : Point) (t : ℝ) :
    D.wallCoord (p + (t, 0, 0)) = D.wallCoord p := by
  cases D <;> simp [Domain.wallCoord]

theorem partialD_snd_fst (j : Fin 3) (p : Point) : partialD j (fun p : Point => p.2.1) p = (axis j).2.1 := by
  have h : HasFDerivAt (fun p : Point => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  rw [partialD, h.fderiv]
  rfl

theorem partialD_radius_sq (j : Fin 3) (p : Point) : partialD j (fun p : Point => p.2.1 ^ 2 + p.2.2 ^ 2) p
    = 2 * p.2.1 * (axis j).2.1 + 2 * p.2.2 * (axis j).2.2 := by
  have hy : HasFDerivAt (fun p : Point => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have hz : HasFDerivAt (fun p : Point => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  rw [partialD, ((hy.pow 2).fun_add (hz.pow 2)).fderiv]
  simp

theorem axis_bounds (j : Fin 3) : |(axis j).2.1| ≤ 1 ∧ |(axis j).2.2| ≤ 1 := by
  fin_cases j <;> simp [axis]

theorem abs_partialD_radius_sq_le (j : Fin 3) {p : Point} (hp : p.2.1 ^ 2 + p.2.2 ^ 2 < 1) :
    |partialD j (fun p : Point => p.2.1 ^ 2 + p.2.2 ^ 2) p| ≤ 4 := by
  have hy : |p.2.1| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg p.2.2])
  have hz : |p.2.2| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg p.2.1])
  obtain ⟨h₁, h₂⟩ := axis_bounds j
  rw [partialD_radius_sq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
  nlinarith [mul_le_mul hy h₁ (abs_nonneg _) zero_le_one, mul_le_mul hz h₂ (abs_nonneg _) zero_le_one]

theorem Domain.abs_partialD_wallCoord_le (D : Domain) {p : Point} (hp : p ∈ D.region) (j : Fin 3) :
    |partialD j D.wallCoord p| ≤ 4 := by
  have hch : |partialD j (fun p : Point => p.2.1) p| ≤ 4 := by
    rw [partialD_snd_fst]
    linarith [(axis_bounds j).1]
  cases D with
  | channel Lx Lz => exact hch
  | pipe Lx => exact abs_partialD_radius_sq_le j (sqrt_lt_one_iff.1 hp)
  | infiniteChannel => exact hch
  | infinitePipe => exact abs_partialD_radius_sq_le j (sqrt_lt_one_iff.1 hp)

theorem ShearFlow.base_eq (F : ShearFlow) : F.base = fun p => F.profile (F.domain.wallCoord p) := by
  obtain ⟨D, P, q⟩ := F
  cases D <;> rfl

theorem ShearFlow.contDiffOn_profile (F : ShearFlow) (hF : F.Admissible) :
    ContDiffOn ℝ ∞ F.profile F.domain.profileInterval := by
  have hch := hF.smooth_channel
  have hpi := hF.smooth_pipe
  obtain ⟨D, P, q⟩ := F
  cases D with
  | channel Lx Lz => exact hch (fun h => h)
  | pipe Lx => exact hpi trivial
  | infiniteChannel => exact hch (fun h => h)
  | infinitePipe => exact hpi trivial

/-- The base flow is smooth between the walls. In the pipe this includes the axis. -/
theorem ShearFlow.contDiffOn_base (F : ShearFlow) (hF : F.Admissible) : ContDiffOn ℝ ∞ F.base F.domain.region := by
  rw [F.base_eq]
  exact (F.contDiffOn_profile hF).comp F.domain.contDiff_wallCoord.contDiffOn F.domain.mapsTo_wallCoord

theorem ShearFlow.contDiffAt_base (F : ShearFlow) (hF : F.Admissible) {p : Point} (hp : p ∈ F.domain.region) :
    ContDiffAt ℝ ∞ F.base p :=
  (F.contDiffOn_base hF).contDiffAt (F.domain.isOpen_region.mem_nhds hp)

/-- The chain rule for the base flow, with the one-sided derivative of the profile at the ends of its interval. -/
theorem ShearFlow.partialD_base (F : ShearFlow) (hF : F.Admissible) {p : Point} (hp : p ∈ F.domain.region)
    (j : Fin 3) : partialD j F.base p =
      derivWithin F.profile F.domain.profileInterval (F.domain.wallCoord p) * partialD j F.domain.wallCoord p := by
  have hP : HasDerivWithinAt F.profile (derivWithin F.profile F.domain.profileInterval (F.domain.wallCoord p))
      F.domain.profileInterval (F.domain.wallCoord p) :=
    ((F.contDiffOn_profile hF).differentiableOn (by simp) _ (F.domain.mapsTo_wallCoord hp)).hasDerivWithinAt
  have hs : HasFDerivWithinAt F.domain.wallCoord (fderiv ℝ F.domain.wallCoord p) F.domain.region p :=
    (F.domain.contDiff_wallCoord.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt
  have hcomp := (hP.comp_hasFDerivWithinAt p hs F.domain.mapsTo_wallCoord).hasFDerivAt
    (F.domain.isOpen_region.mem_nhds hp)
  rw [F.base_eq, partialD, partialD]
  change fderiv ℝ (F.profile ∘ F.domain.wallCoord) p (axis j) = _
  rw [hcomp.fderiv]
  simp

/-- The base flow does not depend on `x`. -/
theorem ShearFlow.base_add_axis_zero (F : ShearFlow) (p : Point) (t : ℝ) : F.base (p + (t, 0, 0)) = F.base p := by
  simp only [F.base_eq, F.domain.wallCoord_add_axis_zero]

theorem Domain.partialD_zero_wallCoord (D : Domain) (p : Point) : partialD 0 D.wallCoord p = 0 := by
  have hch : partialD 0 (fun p : Point => p.2.1) p = 0 := by
    rw [partialD_snd_fst]
    simp [axis]
  have hpi : partialD 0 (fun p : Point => p.2.1 ^ 2 + p.2.2 ^ 2) p = 0 := by
    rw [partialD_radius_sq]
    simp [axis]
  cases D with
  | channel Lx Lz => exact hch
  | pipe Lx => exact hpi
  | infiniteChannel => exact hch
  | infinitePipe => exact hpi

theorem ShearFlow.partialD_zero_base (F : ShearFlow) (hF : F.Admissible) {p : Point} (hp : p ∈ F.domain.region) :
    partialD 0 F.base p = 0 := by
  rw [F.partialD_base hF hp, F.domain.partialD_zero_wallCoord, mul_zero]

/-! ## Test fields -/

theorem isFiniteMeasure_boxMeasure {D : Domain} (hper : D.IsPeriodic) : IsFiniteMeasure D.boxMeasure :=
  ⟨by simpa [Domain.boxMeasure] using D.volume_cell_lt_top hper⟩

/-- A continuous function is bounded on a box of periods. -/
theorem exists_bound_of_continuous {D : Domain} (hper : D.IsPeriodic) {E : Type*} [NormedAddCommGroup E]
    {f : Point → E} (hf : Continuous f) : ∃ C, 0 ≤ C ∧ ∀ p ∈ D.cell, ‖f p‖ ≤ C := by
  obtain ⟨K, hK, hsub⟩ := D.exists_isCompact_cell_subset hper
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun p hp => (hC p (hsub hp)).trans (le_max_left _ _)⟩

theorem memLp_of_continuous {D : Domain} (hper : D.IsPeriodic) {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopologyEither Point E] {f : Point → E} (hf : Continuous f) : MemLp f 2 D.boxMeasure := by
  have := isFiniteMeasure_boxMeasure hper
  obtain ⟨C, -, hC⟩ := exists_bound_of_continuous hper hf
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [D.ae_mem_cell] with p hp using hC p hp

theorem contDiff_component {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) : ContDiff ℝ 1 fun p => φ p i :=
  (contDiff_euclidean.1 hφ i).of_le (by exact_mod_cast le_top)

theorem continuous_gradient {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) : Continuous (gradient φ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ji => ?_)
  exact continuous_partialD (contDiff_component hφ ji.2) ji.1

end ShearStability
