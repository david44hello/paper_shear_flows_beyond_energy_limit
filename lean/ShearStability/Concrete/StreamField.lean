-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.WallCutoff
public import ShearStability.Concrete.NormalMean
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Test fields that do not depend on `x`

The mean flow `Q(s) e_x` of the wall coordinate `s`, and the field with the stream function `Ψ(y, z)` in the
cross-section and with the component `-(φ · ∇U)` along the stream.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ## Shifts -/

theorem partialD_add_of_invariant {f : Point → ℝ} {v : Point} (hf : ∀ p, f (p + v) = f p) (j : Fin 3) (p : Point) :
    partialD j f (p + v) = partialD j f p := by
  rw [partialD, partialD, ← fderiv_comp_add_right v, funext hf]

theorem partialD_zero_of_invariant {f : Point → ℝ} (hf : ∀ p (t : ℝ), f (p + (t, 0, 0)) = f p) (p : Point) :
    partialD 0 f p = 0 := by
  by_cases hd : DifferentiableAt ℝ f p
  · rw [partialD, ← hd.lineDeriv_eq_fderiv, lineDeriv]
    have hconst : (fun t : ℝ => f (p + t • axis 0)) = fun _ => f p := by
      funext t
      rw [← hf p t]
      simp [axis]
    rw [hconst, deriv_const]
  · rw [partialD, fderiv_zero_of_not_differentiableAt hd]
    rfl

theorem partialD_const_zero (j : Fin 3) (p : Point) : partialD j (fun _ => 0) p = 0 := by
  simp [partialD]

/-- A product with a factor that is smooth between the walls only. -/
theorem contDiff_of_zero_near_walls {D : Domain} {f : Point → ℝ} (hf : ∀ p ∈ D.region, ContDiffAt ℝ ∞ f p)
    (hwall : ∃ ρ < 1, ∀ p, ρ ≤ D.height p → f p = 0) : ContDiff ℝ ∞ f := by
  obtain ⟨ρ, hρ, hzero⟩ := hwall
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p ∈ D.region
  · exact hf p hp
  · have hheight : ρ < D.height p := hρ.trans_le (not_lt.1 hp)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const D.continuous_height).mem_nhds hheight] with q hq
    exact hzero q (le_of_lt hq)

theorem partialD_zero_near_walls {D : Domain} {f : Point → ℝ} (hwall : ∃ ρ < 1, ∀ p, ρ ≤ D.height p → f p = 0) :
    ∃ ρ < 1, ∀ j p, ρ ≤ D.height p → partialD j f p = 0 := by
  obtain ⟨ρ, hρ, hzero⟩ := hwall
  refine ⟨(ρ + 1) / 2, by linarith, fun j p hp => partialD_eq_zero_of_eventuallyEq ?_ j⟩
  have hheight : ρ < D.height p := by linarith
  filter_upwards [(isOpen_lt continuous_const D.continuous_height).mem_nhds hheight] with q hq
  exact hzero q (le_of_lt hq)

/-! ## The mean flow -/

/-- The mean flow `Q(s) e_x`. -/
noncomputable def Domain.meanFlow (D : Domain) (Q : ℝ → ℝ) (p : Point) : Vec :=
  WithLp.toLp 2 ![Q (D.wallCoord p), 0, 0]

theorem Domain.meanFlow_zero (D : Domain) (Q : ℝ → ℝ) (p : Point) : D.meanFlow Q p 0 = Q (D.wallCoord p) := rfl

theorem Domain.meanFlow_one (D : Domain) (Q : ℝ → ℝ) (p : Point) : D.meanFlow Q p 1 = 0 := rfl

theorem Domain.meanFlow_two (D : Domain) (Q : ℝ → ℝ) (p : Point) : D.meanFlow Q p 2 = 0 := rfl

theorem isTestField_meanFlow {D : Domain} (hper : D.IsPeriodic) {Q : ℝ → ℝ} (hQ : ContDiffOn ℝ ∞ Q D.profileInterval)
    {δ : ℝ} (hδ : 0 < δ) (hzero : ∀ s, 1 - δ ≤ D.wallSq s → Q s = 0) : IsTestField D (D.meanFlow Q) := by
  have hwall : ∃ ρ < 1, ∀ p, ρ ≤ D.height p → Q (D.wallCoord p) = 0 := by
    refine ⟨√(max (1 - δ) (1 / 2)), sqrt_lt_one_iff.2 (max_lt (by linarith) (by norm_num)), fun p hp => hzero _ ?_⟩
    rw [D.height_eq_sqrt] at hp
    have h := (Real.sqrt_le_sqrt_iff' (lt_max_of_lt_right (by norm_num))).1 hp
    exact (le_max_left _ _).trans h
  refine ⟨contDiff_euclidean.2 fun i => ?_, D.repeats_wallCoord hper fun s => WithLp.toLp 2 ![Q s, 0, 0],
    fun p => ?_, ?_⟩
  · fin_cases i
    · refine contDiff_of_zero_near_walls (D := D) (fun p hp => ?_) hwall
      exact (hQ.comp D.contDiff_wallCoord.contDiffOn D.mapsTo_wallCoord).contDiffAt (D.isOpen_region.mem_nhds hp)
    · exact contDiff_const
    · exact contDiff_const
  · rw [divergence, Fin.sum_univ_three]
    have h₀ : partialD 0 (fun p => D.meanFlow Q p 0) p = 0 := partialD_zero_of_invariant (fun p t => by
      rw [D.meanFlow_zero, D.meanFlow_zero, D.wallCoord_add_axis_zero]) p
    have h₁ : partialD 1 (fun p => D.meanFlow Q p 1) p = 0 := partialD_const_zero 1 p
    have h₂ : partialD 2 (fun p => D.meanFlow Q p 2) p = 0 := partialD_const_zero 2 p
    rw [h₀, h₁, h₂]
    norm_num
  · obtain ⟨ρ, hρ, h⟩ := hwall
    refine ⟨ρ, hρ, fun p hp => ?_⟩
    rw [Domain.meanFlow, h p hp]
    ext i
    fin_cases i <;> rfl

/-- The slope of the mean flow. -/
theorem gradient_meanFlow {D : Domain} {Q : ℝ → ℝ} (hQ : ContDiffOn ℝ ∞ Q D.profileInterval) {p : Point}
    (hp : p ∈ D.region) (l : Fin 3) : gradient (D.meanFlow Q) p (l, 0) =
      derivWithin Q D.profileInterval (D.wallCoord p) * partialD l D.wallCoord p ∧
      gradient (D.meanFlow Q) p (l, 1) = 0 ∧ gradient (D.meanFlow Q) p (l, 2) = 0 :=
  ⟨D.partialD_comp_wallCoord hQ hp l, partialD_const_zero l p, partialD_const_zero l p⟩

/-! ## The field with a given stream function -/

/-- The field with the stream function `Ψ` in the cross-section and the component `-(φ · ∇U)` along the stream. -/
noncomputable def ShearFlow.liftField (F : ShearFlow) (Ψ : Point → ℝ) (p : Point) : Vec :=
  WithLp.toLp 2 ![-(partialD 2 Ψ p * partialD 1 F.base p - partialD 1 Ψ p * partialD 2 F.base p),
    partialD 2 Ψ p, -partialD 1 Ψ p]

theorem contDiff_partialD {f : Point → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) : ContDiff ℝ ∞ (partialD j f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem partialD_comm {f : Point → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (p : Point) :
    partialD i (partialD j f) p = partialD j (partialD i f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  have h : ∀ i j, partialD i (partialD j f) p = fderiv ℝ (fderiv ℝ f) p (axis i) (axis j) := fun i j => by
    rw [partialD]
    change fderiv ℝ (fun p => fderiv ℝ f p (axis j)) p (axis i) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem ShearFlow.contDiffAt_partialD_base (F : ShearFlow) (hF : F.Admissible) {p : Point} (hp : p ∈ F.domain.region)
    (j : Fin 3) : ContDiffAt ℝ ∞ (partialD j F.base) p :=
  ((F.contDiffAt_base hF hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem ShearFlow.isTestField_liftField (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic)
    {Ψ : Point → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hrep : F.domain.RepeatsScalar Ψ)
    (hx : ∀ p (t : ℝ), Ψ (p + (t, 0, 0)) = Ψ p) (hwall : ∃ ρ < 1, ∀ p, ρ ≤ F.domain.height p → Ψ p = 0) :
    IsTestField F.domain (F.liftField Ψ) := by
  have hshift : ∀ v : Point, (∀ p, Ψ (p + v) = Ψ p) → (∀ p, F.base (p + v) = F.base p) →
      ∀ p, F.liftField Ψ (p + v) = F.liftField Ψ p := fun v h₁ h₂ p => by
    simp only [liftField, partialD_add_of_invariant h₁, partialD_add_of_invariant h₂]
  obtain ⟨ρ, hρ, hzero⟩ := partialD_zero_near_walls hwall
  refine ⟨contDiff_euclidean.2 fun i => ?_, ?_, fun p => ?_, ρ, hρ, fun p hp => ?_⟩
  · fin_cases i
    · refine contDiff_of_zero_near_walls (D := F.domain) (fun p hp => ?_)
        ⟨ρ, hρ, fun p hp => by simp [liftField, hzero _ p hp]⟩
      exact (((contDiff_partialD hΨ 2).contDiffAt.mul (F.contDiffAt_partialD_base hF hp 1)).sub
        ((contDiff_partialD hΨ 1).contDiffAt.mul (F.contDiffAt_partialD_base hF hp 2))).neg
    · exact contDiff_partialD hΨ 2
    · exact (contDiff_partialD hΨ 1).neg
  · obtain ⟨D, P, q⟩ := F
    cases D with
    | channel Lx Lz =>
      exact ⟨hshift _ hrep.1 fun p => by simp [base], hshift _ hrep.2 fun p => by simp [base]⟩
    | pipe Lx => exact hshift _ hrep fun p => by simp [base]
    | infiniteChannel => exact hper.elim
    | infinitePipe => exact hper.elim
  · rw [divergence, Fin.sum_univ_three]
    have h₀ : partialD 0 (fun p => F.liftField Ψ p 0) p = 0 := partialD_zero_of_invariant (fun p t => by
      rw [hshift _ (fun p => hx p t) (fun p => F.base_add_axis_zero p t)]) p
    have h₁ : partialD 1 (fun p => F.liftField Ψ p 1) p = partialD 1 (partialD 2 Ψ) p := rfl
    have h₂ : partialD 2 (fun p => F.liftField Ψ p 2) p = -partialD 2 (partialD 1 Ψ) p := by
      change fderiv ℝ (fun p => -partialD 1 Ψ p) p (axis 2) = _
      rw [fderiv_fun_neg]
      rfl
    rw [h₀, h₁, h₂, partialD_comm hΨ 1 2]
    ring
  · ext i
    fin_cases i <;> simp [liftField, hzero _ p hp]

/-- The production density of this field is minus a square. -/
theorem ShearFlow.productionDensity_liftField (F : ShearFlow) (hF : F.Admissible) (Ψ : Point → ℝ) {p : Point}
    (hp : p ∈ F.domain.region) : F.productionDensity (F.liftField Ψ p) p = -(F.liftField Ψ p 0) ^ 2 := by
  have e₀ : F.liftField Ψ p 0
      = -(partialD 2 Ψ p * partialD 1 F.base p - partialD 1 Ψ p * partialD 2 F.base p) := rfl
  have e₁ : F.liftField Ψ p 1 = partialD 2 Ψ p := rfl
  have e₂ : F.liftField Ψ p 2 = -partialD 1 Ψ p := rfl
  rw [productionDensity, Fin.sum_univ_three, F.partialD_zero_base hF hp, e₀, e₁, e₂]
  ring

/-- The field takes energy from the shear if its component along the stream is not zero. -/
theorem ShearFlow.integral_production_liftField_neg (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic)
    {Ψ : Point → ℝ} (htest : IsTestField F.domain (F.liftField Ψ)) {p₀ : Point} (hp₀ : p₀ ∈ F.domain.cell)
    (hne : F.liftField Ψ p₀ 0 ≠ 0) :
    ∫ p, F.productionDensity (F.liftField Ψ p) p ∂F.domain.boxMeasure < 0 := by
  have := isFiniteMeasure_boxMeasure hper
  have hcont : Continuous fun p => (F.liftField Ψ p 0) ^ 2 :=
    ((contDiff_component htest.smooth 0).continuous).pow 2
  have heq : ∫ p, F.productionDensity (F.liftField Ψ p) p ∂F.domain.boxMeasure
      = -∫ p, (F.liftField Ψ p 0) ^ 2 ∂F.domain.boxMeasure := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [F.domain.ae_mem_cell] with p hp
    exact F.productionDensity_liftField hF Ψ (F.domain.cell_subset_region hp)
  rw [heq, neg_lt_zero, integral_pos_iff_support_of_nonneg (fun p => sq_nonneg _)
    ((memLp_of_continuous hper hcont).integrable one_le_two)]
  have hopen : IsOpen (Function.support (fun p => (F.liftField Ψ p 0) ^ 2) ∩ F.domain.cell) :=
    hcont.isOpen_support.inter F.domain.isOpen_cell
  rw [Domain.boxMeasure, Measure.restrict_apply hcont.isOpen_support.measurableSet]
  exact hopen.measure_pos _ ⟨p₀, pow_ne_zero 2 hne, hp₀⟩

end ShearStability
