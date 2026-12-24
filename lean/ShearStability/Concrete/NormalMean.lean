-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Forms

/-!
# The mean flow through a surface of constant height is zero

For a field `w` of `V` and a function `τ` of the wall coordinate `s`, the integral of `τ(s) w · ∇s` vanishes.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ## Functions of the wall coordinate have all periods -/

theorem Domain.repeatsScalar_wallCoord_mul (D : Domain) (hper : D.IsPeriodic) (T : ℝ → ℝ) {φ : Point → Vec}
    (hφ : D.Repeats φ) (j : Fin 3) : D.RepeatsScalar fun p => T (D.wallCoord p) * φ p j := by
  cases D with
  | channel Lx Lz =>
    refine ⟨fun p => ?_, fun p => ?_⟩
    · simp only [hφ.1 p]
      simp [Domain.wallCoord]
    · simp only [hφ.2 p]
      simp [Domain.wallCoord]
  | pipe Lx =>
    intro p
    simp only [hφ p]
    simp [Domain.wallCoord]
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

theorem Domain.repeats_wallCoord (D : Domain) (hper : D.IsPeriodic) (T : ℝ → Vec) :
    D.Repeats fun p => T (D.wallCoord p) := by
  cases D with
  | channel Lx Lz => exact ⟨fun p => by simp [Domain.wallCoord], fun p => by simp [Domain.wallCoord]⟩
  | pipe Lx => exact fun p => by simp [Domain.wallCoord]
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

/-! ## Test fields -/

theorem exists_primitive {τ : ℝ → ℝ} (hτ : Continuous τ) : ∃ T : ℝ → ℝ, ContDiff ℝ 1 T ∧ ∀ s, HasDerivAt T (τ s) s := by
  have h : ∀ s, HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, τ r) (τ s) s := fun s =>
    (hτ.integral_hasStrictDerivAt 0 s).hasDerivAt
  refine ⟨_, contDiff_one_iff_deriv.2 ⟨fun s => (h s).differentiableAt, ?_⟩, h⟩
  rw [funext fun s => (h s).deriv]
  exact hτ

theorem Domain.partialD_wallCoord_mul (D : Domain) {T : ℝ → ℝ} {τ : ℝ → ℝ} (hT : ∀ s, HasDerivAt T (τ s) s)
    {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) (j : Fin 3) (p : Point) :
    partialD j (fun p => T (D.wallCoord p) * φ p j) p =
      T (D.wallCoord p) * partialD j (fun p => φ p j) p + φ p j * (τ (D.wallCoord p) * partialD j D.wallCoord p) := by
  have hs : HasFDerivAt D.wallCoord (fderiv ℝ D.wallCoord p) p :=
    (D.contDiff_wallCoord.differentiable (by simp) p).hasFDerivAt
  have h₁ : HasFDerivAt (fun p => T (D.wallCoord p)) (τ (D.wallCoord p) • fderiv ℝ D.wallCoord p) p :=
    (hT (D.wallCoord p)).comp_hasFDerivAt p hs
  have h₂ : HasFDerivAt (fun p => φ p j) (fderiv ℝ (fun p => φ p j) p) p :=
    ((contDiff_component hφ j).differentiable one_ne_zero p).hasFDerivAt
  rw [partialD, (h₁.fun_mul h₂).fderiv]
  simp [partialD]

theorem integral_normal_of_test (D : Domain) (hD : D.PosPeriods) (hper : D.IsPeriodic) {τ : ℝ → ℝ} (hτ : Continuous τ)
    {φ : Point → Vec} (hφ : IsTestField D φ) :
    ∫ p, τ (D.wallCoord p) * ∑ j, φ p j * partialD j D.wallCoord p ∂D.boxMeasure = 0 := by
  have := isFiniteMeasure_boxMeasure hper
  obtain ⟨T, hT1, hT⟩ := exists_primitive hτ
  obtain ⟨ρ, hρ, hzero⟩ := hφ.zero_near_walls
  have hsmooth : ∀ j, ContDiff ℝ 1 fun p => T (D.wallCoord p) * φ p j := fun j =>
    (hT1.comp (D.contDiff_wallCoord.of_le (by exact_mod_cast le_top))).mul (contDiff_component hφ.smooth j)
  have hint : ∀ j, Integrable (partialD j fun p => T (D.wallCoord p) * φ p j) D.boxMeasure := fun j =>
    (memLp_of_continuous hper (continuous_partialD (hsmooth j) j)).integrable one_le_two
  have hsum : ∫ p, ∑ j, partialD j (fun p => T (D.wallCoord p) * φ p j) p ∂D.boxMeasure = 0 := by
    rw [integral_finsetSum _ fun j _ => hint j]
    exact Finset.sum_eq_zero fun j _ => integral_partialD_eq_zero D hD hper (hsmooth j)
      (D.repeatsScalar_wallCoord_mul hper T hφ.repeats j) ⟨ρ, hρ, fun p hp => by simp [hzero p hp]⟩ j
  rw [← hsum]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hdiv := hφ.divergence_eq_zero p
  simp only [D.partialD_wallCoord_mul hT hφ.smooth, Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ = T (D.wallCoord p) * divergence φ p + _
  rw [hdiv, mul_zero, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ## Fields of `V` -/

/-- A continuous vector field that is orthogonal to all test fields is orthogonal to `V`. -/
theorem integral_eq_zero_of_test {D : Domain} (hper : D.IsPeriodic) {k : Point → Vec} (hk : Continuous k)
    (h : ∀ φ, IsTestField D φ → ∫ p, ∑ j, φ p j * k p j ∂D.boxMeasure = 0) {w : Pair D} (hw : w ∈ spaceV D) :
    ∫ p, ∑ j, w.fst p j * k p j ∂D.boxMeasure = 0 := by
  have hmem := memLp_of_continuous hper hk
  have hform : ∀ w : Pair D, ∫ p, ∑ j, w.fst p j * k p j ∂D.boxMeasure = inner ℝ (hmem.toLp k) w.fst := by
    intro w
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with p hp
    rw [hp, inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let S : Pair D →L[ℝ] ℝ := (innerSL ℝ (hmem.toLp k)).comp (WithLp.fstL 2 ℝ (L2Vec D) (L2Mat D))
  have hle : spaceV D ≤ LinearMap.ker S.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) S.isClosed_ker
    rintro w ⟨φ, hφ, hw, -⟩
    change inner ℝ (hmem.toLp k) w.fst = 0
    rw [← hform, ← h φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [hw] with p hp
    rw [hp]
  rw [hform]
  exact hle hw

/-- The mean flow through a surface of constant height is zero. -/
theorem integral_normal_eq_zero (D : Domain) (hD : D.PosPeriods) (hper : D.IsPeriodic) {τ : ℝ → ℝ}
    (hτ : ContinuousOn τ D.profileInterval) {w : Pair D} (hw : w ∈ spaceV D) :
    ∫ p, τ (D.wallCoord p) * ∑ j, w.fst p j * partialD j D.wallCoord p ∂D.boxMeasure = 0 := by
  obtain ⟨τ', hτ', heq⟩ : ∃ τ' : ℝ → ℝ, Continuous τ' ∧ EqOn τ' τ D.profileInterval := by
    have hI : ∀ {a b : ℝ}, a ≤ b → ContinuousOn τ (Icc a b) → ∃ τ' : ℝ → ℝ, Continuous τ' ∧ EqOn τ' τ (Icc a b) :=
      fun hab hc => ⟨IccExtend hab ((Icc _ _).restrict τ), (continuousOn_iff_continuous_restrict.1 hc).Icc_extend',
        fun s hs => by rw [IccExtend_of_mem _ _ hs]; rfl⟩
    cases D with
    | channel Lx Lz => exact hI (by norm_num) hτ
    | pipe Lx => exact hI (by norm_num) hτ
    | infiniteChannel => exact hper.elim
    | infinitePipe => exact hper.elim
  let k : Point → Vec := fun p => WithLp.toLp 2 fun j => τ' (D.wallCoord p) * partialD j D.wallCoord p
  have hk : Continuous k := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (hτ'.comp D.contDiff_wallCoord.continuous).mul
      (continuous_partialD (D.contDiff_wallCoord.of_le (by exact_mod_cast le_top)) j))
  have hpoint : ∀ (e : Vec) (p : Point), ∑ j, e j * k p j
      = τ' (D.wallCoord p) * ∑ j, e j * partialD j D.wallCoord p := fun e p => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [← integral_eq_zero_of_test hper hk (fun φ hφ => ?_) hw]
  · refine integral_congr_ae ?_
    filter_upwards [D.ae_mem_cell] with p hp
    rw [hpoint, heq (D.mapsTo_wallCoord (D.cell_subset_region hp))]
  · simp only [hpoint]
    exact integral_normal_of_test D hD hper hτ' hφ

end ShearStability
