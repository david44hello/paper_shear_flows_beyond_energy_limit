-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Integrals
public import ShearStability.Concrete.BaseFlow
public import ShearStability.Concrete.L2Bilinear

/-!
# The production form, the skew form and the nonlinear term are bounded
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The base flow and its gradient are bounded and measurable on the box. -/
theorem ShearFlow.exists_base_bound (F : ShearFlow) (hF : F.Admissible) : ∃ C, ∀ p ∈ F.domain.cell,
    |F.base p| ≤ C ∧ ∀ j, |partialD j F.base p| ≤ C := by
  have hP := F.contDiffOn_profile hF
  obtain ⟨C₀, h₀⟩ := F.domain.isCompact_profileInterval.exists_bound_of_continuousOn hP.continuousOn
  obtain ⟨C₁, h₁⟩ := F.domain.isCompact_profileInterval.exists_bound_of_continuousOn
    (hP.continuousOn_derivWithin F.domain.uniqueDiffOn_profileInterval (by simp))
  refine ⟨max C₀ (C₁ * 4), fun p hp => ?_⟩
  have hreg := F.domain.cell_subset_region hp
  have hs := F.domain.mapsTo_wallCoord hreg
  refine ⟨?_, fun j => ?_⟩
  · rw [F.base_eq]
    exact (h₀ _ hs).trans (le_max_left _ _)
  · rw [F.partialD_base hF hreg, abs_mul]
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul (h₁ _ hs) (F.domain.abs_partialD_wallCoord_le hreg j) (abs_nonneg _)
      ((norm_nonneg _).trans (h₁ _ hs))

theorem ShearFlow.measurable_base (F : ShearFlow) (hF : F.Admissible) :
    AEStronglyMeasurable F.base F.domain.boxMeasure ∧
      ∀ j, AEStronglyMeasurable (partialD j F.base) F.domain.boxMeasure :=
  ⟨((F.contDiffOn_base hF).continuousOn.mono F.domain.cell_subset_region).aestronglyMeasurable
      F.domain.measurableSet_cell,
    fun j => (measurable_fderiv_apply_const ℝ F.base (axis j)).aestronglyMeasurable⟩

theorem IsTestField.memLp {D : Domain} (hper : D.IsPeriodic) {φ : Point → Vec} (hφ : IsTestField D φ) :
    MemLp φ 2 D.boxMeasure ∧ MemLp (gradient φ) 2 D.boxMeasure :=
  ⟨memLp_of_continuous hper hφ.smooth.continuous, memLp_of_continuous hper (continuous_gradient hφ.smooth)⟩

/-! ## The densities -/

theorem ShearFlow.exists_base_bound_nonneg (F : ShearFlow) (hF : F.Admissible) : ∃ C, 0 ≤ C ∧ ∀ p ∈ F.domain.cell,
    |F.base p| ≤ C ∧ ∀ j, |partialD j F.base p| ≤ C := by
  obtain ⟨C, hC⟩ := F.exists_base_bound hF
  exact ⟨max C 0, le_max_right _ _, fun p hp =>
    ⟨(hC p hp).1.trans (le_max_left _ _), fun j => ((hC p hp).2 j).trans (le_max_left _ _)⟩⟩

theorem abs_component_le {ι : Type*} [Fintype ι] (e : EuclideanSpace ℝ ι) (i : ι) : |e i| ≤ ‖e‖ :=
  PiLp.norm_apply_le e i

theorem aestronglyMeasurable_component {ι : Type*} [Fintype ι] {μ : Measure Point}
    (f : Lp (EuclideanSpace ℝ ι) 2 μ) (i : ι) : AEStronglyMeasurable (fun p => f p i) μ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)

namespace ShearFlow

/-- `f · ∇U`. -/
noncomputable def shear (F : ShearFlow) (p : Point) (f : Vec) : ℝ := ∑ j, f j * partialD j F.base p

theorem shear_add (F : ShearFlow) (p : Point) (f g : Vec) : F.shear p (f + g) = F.shear p f + F.shear p g := by
  simp [shear, add_mul, Finset.sum_add_distrib]

theorem shear_smul (F : ShearFlow) (p : Point) (c : ℝ) (f : Vec) : F.shear p (c • f) = c * F.shear p f := by
  simp [shear, mul_assoc, Finset.mul_sum]

theorem abs_shear_le (F : ShearFlow) {p : Point} {C : ℝ} (hC : ∀ j, |partialD j F.base p| ≤ C) (f : Vec) :
    |F.shear p f| ≤ 3 * C * ‖f‖ := by
  calc |F.shear p f| ≤ ∑ j, |f j * partialD j F.base p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, ‖f‖ * C := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul (abs_component_le f j) (hC j) (abs_nonneg _) (norm_nonneg _)
    _ = 3 * C * ‖f‖ := by simp; ring

theorem aestronglyMeasurable_shear (F : ShearFlow) (hF : F.Admissible) (f : L2Vec F.domain) :
    AEStronglyMeasurable (fun p => F.shear p (f p)) F.domain.boxMeasure :=
  Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
    (aestronglyMeasurable_component f j).mul ((F.measurable_base hF).2 j)

/-- The density of the symmetric production form. -/
noncomputable def symmDensity (F : ShearFlow) (p : Point) (f g : Vec) : ℝ :=
  (f 0 * F.shear p g + g 0 * F.shear p f) / 2

/-- The advection part of the skew form. -/
noncomputable def advectionDensity (F : ShearFlow) (p : Point) (G : Mat) (g : Vec) : ℝ :=
  -F.base p * ∑ i, G (0, i) * g i

/-- The rotation part of the skew form. -/
noncomputable def tiltDensity (F : ShearFlow) (p : Point) (f g : Vec) : ℝ :=
  -((F.shear p f * g 0 - f 0 * F.shear p g) / 2) + F.rotation * (f 1 * g 0 - f 0 * g 1)

theorem isBilinearDensity_symm (F : ShearFlow) (hF : F.Admissible) :
    ∃ C, 0 ≤ C ∧ IsBilinearDensity F.domain.boxMeasure F.symmDensity C := by
  obtain ⟨C, hC, hbd⟩ := F.exists_base_bound_nonneg hF
  refine ⟨3 * C, by positivity, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p e e' f
    simp only [symmDensity, shear_add, PiLp.add_apply]
    ring
  · intro p c e f
    simp only [symmDensity, shear_smul, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro p e f f'
    simp only [symmDensity, shear_add, PiLp.add_apply]
    ring
  · intro p c e f
    simp only [symmDensity, shear_smul, PiLp.smul_apply, smul_eq_mul]
    ring
  · filter_upwards [F.domain.ae_mem_cell] with p hp e f
    have h₁ : |e 0 * F.shear p f| ≤ ‖e‖ * (3 * C * ‖f‖) := by
      rw [abs_mul]
      exact mul_le_mul (abs_component_le e 0) (F.abs_shear_le (hbd p hp).2 f) (abs_nonneg _) (norm_nonneg _)
    have h₂ : |f 0 * F.shear p e| ≤ ‖f‖ * (3 * C * ‖e‖) := by
      rw [abs_mul]
      exact mul_le_mul (abs_component_le f 0) (F.abs_shear_le (hbd p hp).2 e) (abs_nonneg _) (norm_nonneg _)
    rw [symmDensity, abs_div, abs_two]
    linarith [abs_add_le (e 0 * F.shear p f) (f 0 * F.shear p e)]
  · intro f g
    simp only [symmDensity, div_eq_mul_inv]
    exact (((aestronglyMeasurable_component f 0).mul (F.aestronglyMeasurable_shear hF g)).add
      ((aestronglyMeasurable_component g 0).mul (F.aestronglyMeasurable_shear hF f))).mul_const _

theorem isBilinearDensity_advection (F : ShearFlow) (hF : F.Admissible) :
    ∃ C, 0 ≤ C ∧ IsBilinearDensity F.domain.boxMeasure F.advectionDensity C := by
  obtain ⟨C, hC, hbd⟩ := F.exists_base_bound_nonneg hF
  refine ⟨3 * C, by positivity, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p e e' f
    simp only [advectionDensity, Fin.sum_univ_three, PiLp.add_apply]
    ring
  · intro p c e f
    simp only [advectionDensity, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro p e f f'
    simp only [advectionDensity, Fin.sum_univ_three, PiLp.add_apply]
    ring
  · intro p c e f
    simp only [advectionDensity, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul]
    ring
  · filter_upwards [F.domain.ae_mem_cell] with p hp e f
    have hsum : |∑ i, e (0, i) * f i| ≤ 3 * (‖e‖ * ‖f‖) := by
      calc |∑ i, e (0, i) * f i| ≤ ∑ i, |e (0, i) * f i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, ‖e‖ * ‖f‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (abs_component_le e _) (abs_component_le f i) (abs_nonneg _) (norm_nonneg _)
        _ = 3 * (‖e‖ * ‖f‖) := by simp
    rw [advectionDensity, abs_mul, abs_neg]
    calc |F.base p| * |∑ i, e (0, i) * f i| ≤ C * (3 * (‖e‖ * ‖f‖)) :=
          mul_le_mul (hbd p hp).1 hsum (abs_nonneg _) hC
      _ = 3 * C * (‖e‖ * ‖f‖) := by ring
  · intro f g
    exact (F.measurable_base hF).1.neg.mul (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (aestronglyMeasurable_component f (0, i)).mul (aestronglyMeasurable_component g i))

theorem isBilinearDensity_tilt (F : ShearFlow) (hF : F.Admissible) :
    ∃ C, 0 ≤ C ∧ IsBilinearDensity F.domain.boxMeasure F.tiltDensity C := by
  obtain ⟨C, hC, hbd⟩ := F.exists_base_bound_nonneg hF
  refine ⟨3 * C + 2 * |F.rotation|, by positivity, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p e e' f
    simp only [tiltDensity, shear_add, PiLp.add_apply]
    ring
  · intro p c e f
    simp only [tiltDensity, shear_smul, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro p e f f'
    simp only [tiltDensity, shear_add, PiLp.add_apply]
    ring
  · intro p c e f
    simp only [tiltDensity, shear_smul, PiLp.smul_apply, smul_eq_mul]
    ring
  · filter_upwards [F.domain.ae_mem_cell] with p hp e f
    have h₁ : |e 0 * F.shear p f| ≤ ‖e‖ * (3 * C * ‖f‖) := by
      rw [abs_mul]
      exact mul_le_mul (abs_component_le e 0) (F.abs_shear_le (hbd p hp).2 f) (abs_nonneg _) (norm_nonneg _)
    have h₂ : |F.shear p e * f 0| ≤ (3 * C * ‖e‖) * ‖f‖ := by
      rw [abs_mul]
      exact mul_le_mul (F.abs_shear_le (hbd p hp).2 e) (abs_component_le f 0) (abs_nonneg _) (by positivity)
    have h₃ : ∀ i k, |e i * f k| ≤ ‖e‖ * ‖f‖ := fun i k => by
      rw [abs_mul]
      exact mul_le_mul (abs_component_le e i) (abs_component_le f k) (abs_nonneg _) (norm_nonneg _)
    have h₄ : |F.rotation * (e 1 * f 0 - e 0 * f 1)| ≤ |F.rotation| * (2 * (‖e‖ * ‖f‖)) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      linarith [abs_sub (e 1 * f 0) (e 0 * f 1), h₃ 1 0, h₃ 0 1]
    have h₅ : |-((F.shear p e * f 0 - e 0 * F.shear p f) / 2)| ≤ 3 * C * (‖e‖ * ‖f‖) := by
      rw [abs_neg, abs_div, abs_two]
      linarith [abs_sub (F.shear p e * f 0) (e 0 * F.shear p f)]
    rw [tiltDensity]
    refine (abs_add_le _ _).trans ?_
    linarith
  · intro f g
    have hf := aestronglyMeasurable_component f
    have hg := aestronglyMeasurable_component g
    simp only [tiltDensity, div_eq_mul_inv]
    exact ((((F.aestronglyMeasurable_shear hF f).mul (hg 0)).sub
      ((hf 0).mul (F.aestronglyMeasurable_shear hF g))).mul_const _).neg.add
        ((((hf 1).mul (hg 0)).sub ((hf 0).mul (hg 1))).const_mul F.rotation)

end ShearFlow

/-- The symmetric production form. -/
theorem ShearFlow.exists_productionForm (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) :
    ∃ B : L2Vec F.domain →L[ℝ] L2Vec F.domain →L[ℝ] ℝ, (∀ f g, B f g = B g f) ∧ (∀ f, B f f = F.production f) ∧
      ∀ f g, B f g = ∫ p, (f p 0 * ∑ j, g p j * partialD j F.base p + g p 0 * ∑ j, f p j * partialD j F.base p) / 2
        ∂F.domain.boxMeasure := by
  obtain ⟨C, hC, hb⟩ := F.isBilinearDensity_symm hF
  obtain ⟨B, hB⟩ := hb.exists_form hC
  refine ⟨B, fun f g => ?_, fun f => ?_, hB⟩
  · rw [hB, hB]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [symmDensity]
    ring
  · rw [hB]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [symmDensity, productionDensity, shear]
    ring

/-! ## The skew form -/

namespace ShearFlow

theorem skewForm_eq_add (F : ShearFlow) (hF : F.Admissible) (w φ : Pair F.domain) : F.skewForm w φ =
    ∫ p, F.advectionDensity p (w.snd p) (φ.fst p) ∂F.domain.boxMeasure
      + ∫ p, F.tiltDensity p (w.fst p) (φ.fst p) ∂F.domain.boxMeasure := by
  obtain ⟨C₁, -, h₁⟩ := F.isBilinearDensity_advection hF
  obtain ⟨C₂, -, h₂⟩ := F.isBilinearDensity_tilt hF
  rw [← integral_add (h₁.integrable w.snd φ.fst) (h₂.integrable w.fst φ.fst)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [advectionDensity, tiltDensity, shear]
  ring

/-- `U φ · ψ`, the function whose derivative along the stream integrates to zero. -/
noncomputable def advected (F : ShearFlow) (φ ψ : Point → Vec) (p : Point) : ℝ := F.base p * ∑ i, φ p i * ψ p i

theorem contDiff_dot {φ ψ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ 1 fun p => ∑ i, φ p i * ψ p i :=
  ContDiff.sum fun i _ => (contDiff_component hφ i).mul (contDiff_component hψ i)

theorem advected_eq_zero (F : ShearFlow) {φ : Point → Vec} (ψ : Point → Vec) {p : Point} (hp : φ p = 0) :
    F.advected φ ψ p = 0 := by
  simp [advected, hp]

theorem contDiff_advected (F : ShearFlow) (hF : F.Admissible) {φ ψ : Point → Vec} (hφ : IsTestField F.domain φ)
    (hψ : IsTestField F.domain ψ) : ContDiff ℝ 1 (F.advected φ ψ) := by
  obtain ⟨ρ, hρ, hzero⟩ := hφ.zero_near_walls
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p ∈ F.domain.region
  · exact ((F.contDiffAt_base hF hp).of_le (by exact_mod_cast le_top)).mul
      (contDiff_dot hφ.smooth hψ.smooth).contDiffAt
  · have hheight : ρ < F.domain.height p := hρ.trans_le (not_lt.1 hp)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const F.domain.continuous_height).mem_nhds hheight] with q hq
    exact F.advected_eq_zero ψ (hzero q (le_of_lt hq))

theorem repeatsScalar_advected (F : ShearFlow) (hper : F.domain.IsPeriodic) {φ ψ : Point → Vec}
    (hφ : F.domain.Repeats φ) (hψ : F.domain.Repeats ψ) : F.domain.RepeatsScalar (F.advected φ ψ) := by
  obtain ⟨D, P, q⟩ := F
  cases D with
  | channel Lx Lz =>
    refine ⟨fun p => ?_, fun p => ?_⟩
    · simp only [advected, hφ.1 p, hψ.1 p]
      simp [base]
    · simp only [advected, hφ.2 p, hψ.2 p]
      simp [base]
  | pipe Lx =>
    intro p
    simp only [advected, hφ p, hψ p]
    simp [base]
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

theorem partialD_zero_advected (F : ShearFlow) (hF : F.Admissible) {φ ψ : Point → Vec} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) {p : Point} (hp : p ∈ F.domain.region) : partialD 0 (F.advected φ ψ) p =
      F.base p * ∑ i, (φ p i * gradient ψ p (0, i) + ψ p i * gradient φ p (0, i)) := by
  have hcomp : ∀ {χ : Point → Vec}, ContDiff ℝ ∞ χ → ∀ i, DifferentiableAt ℝ (fun p => χ p i) p := fun hχ i =>
    (contDiff_component hχ i).differentiable one_ne_zero p
  have hbase : DifferentiableAt ℝ F.base p := (F.contDiffAt_base hF hp).differentiableAt (by simp)
  have hdot : partialD 0 (fun p => ∑ i, φ p i * ψ p i) p
      = ∑ i, (φ p i * gradient ψ p (0, i) + ψ p i * gradient φ p (0, i)) := by
    rw [partialD, fderiv_fun_sum fun i _ => (hcomp hφ i).fun_mul (hcomp hψ i), sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_fun_mul (hcomp hφ i) (hcomp hψ i)]
    rfl
  have hzero := F.partialD_zero_base hF hp
  rw [← hdot, partialD]
  change fderiv ℝ (fun p => F.base p * ∑ i, φ p i * ψ p i) p (axis 0) = _
  rw [fderiv_fun_mul hbase ((contDiff_dot hφ hψ).differentiable one_ne_zero p)]
  change F.base p * partialD 0 (fun p => ∑ i, φ p i * ψ p i) p + _ * partialD 0 F.base p = _
  rw [hzero, mul_zero, add_zero]

/-- The advection part is skew on test fields. -/
theorem integral_advection_add (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) {φ ψ : Point → Vec}
    (hφ : IsTestField F.domain φ) (hψ : IsTestField F.domain ψ) :
    ∫ p, (F.advectionDensity p (gradient φ p) (ψ p) + F.advectionDensity p (gradient ψ p) (φ p))
      ∂F.domain.boxMeasure = 0 := by
  have hkey : ∫ p, partialD 0 (F.advected φ ψ) p ∂F.domain.boxMeasure = 0 := by
    refine integral_partialD_eq_zero F.domain hF.periods hper (F.contDiff_advected hF hφ hψ)
      (F.repeatsScalar_advected hper hφ.repeats hψ.repeats) ?_ 0
    obtain ⟨ρ, hρ, hzero⟩ := hφ.zero_near_walls
    exact ⟨ρ, hρ, fun p hp => F.advected_eq_zero ψ (hzero p hp)⟩
  rw [← neg_zero, ← hkey, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [F.domain.ae_mem_cell] with p hp
  rw [F.partialD_zero_advected hF hφ.smooth hψ.smooth (F.domain.cell_subset_region hp)]
  simp only [advectionDensity, Fin.sum_univ_three]
  ring

theorem tiltDensity_skew (F : ShearFlow) (p : Point) (f g : Vec) : F.tiltDensity p f g = -F.tiltDensity p g f := by
  simp only [tiltDensity]
  ring

/-- The skew form is skew on the pairs that come from test fields. -/
theorem skewForm_add_eq_zero_of_test (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic)
    {φ ψ : Point → Vec} (hφ : IsTestField F.domain φ) (hψ : IsTestField F.domain ψ) {w v : Pair F.domain}
    (hw : w.fst =ᵐ[F.domain.boxMeasure] φ) (hw' : w.snd =ᵐ[F.domain.boxMeasure] gradient φ)
    (hv : v.fst =ᵐ[F.domain.boxMeasure] ψ) (hv' : v.snd =ᵐ[F.domain.boxMeasure] gradient ψ) :
    F.skewForm w v + F.skewForm v w = 0 := by
  obtain ⟨C₁, -, h₁⟩ := F.isBilinearDensity_advection hF
  have htilt : ∫ p, F.tiltDensity p (w.fst p) (v.fst p) ∂F.domain.boxMeasure
      = -∫ p, F.tiltDensity p (v.fst p) (w.fst p) ∂F.domain.boxMeasure := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun p => F.tiltDensity_skew p _ _)
  have hadv : ∫ p, F.advectionDensity p (w.snd p) (v.fst p) ∂F.domain.boxMeasure
      + ∫ p, F.advectionDensity p (v.snd p) (w.fst p) ∂F.domain.boxMeasure = 0 := by
    rw [← integral_add (h₁.integrable w.snd v.fst) (h₁.integrable v.snd w.fst),
      ← F.integral_advection_add hF hper hφ hψ]
    refine integral_congr_ae ?_
    filter_upwards [hw, hw', hv, hv'] with p h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
  rw [F.skewForm_eq_add hF, F.skewForm_eq_add hF, htilt]
  linarith

end ShearFlow

/-- A continuous bilinear form that vanishes on the pairs of test fields vanishes on `V`. -/
theorem eq_zero_of_test {D : Domain} (S : Pair D →L[ℝ] Pair D →L[ℝ] ℝ)
    (hS : ∀ φ ψ, IsTestField D φ → IsTestField D ψ → ∀ w v : Pair D, w.fst =ᵐ[D.boxMeasure] φ →
      w.snd =ᵐ[D.boxMeasure] gradient φ → v.fst =ᵐ[D.boxMeasure] ψ → v.snd =ᵐ[D.boxMeasure] gradient ψ → S w v = 0) :
    ∀ w ∈ spaceV D, ∀ v ∈ spaceV D, S w v = 0 := by
  have hfirst : ∀ v : Pair D,
      (∃ ψ, IsTestField D ψ ∧ v.fst =ᵐ[D.boxMeasure] ψ ∧ v.snd =ᵐ[D.boxMeasure] gradient ψ) →
      ∀ w ∈ spaceV D, S w v = 0 := by
    rintro v ⟨ψ, hψ, hv, hv'⟩ w hw
    have hle : spaceV D ≤ LinearMap.ker (S.flip v).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (S.flip v).isClosed_ker
      rintro w ⟨φ, hφ, hw, hw'⟩
      exact hS φ ψ hφ hψ w v hw hw' hv hv'
    exact hle hw
  intro w hw v hv
  have hle : spaceV D ≤ LinearMap.ker (S w).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (S w).isClosed_ker
    intro v hv
    exact hfirst v hv w hw
  exact hle hv

/-- The skew form is bounded by the norm of `V` in the first argument and the norm of `H` in the second, and it is skew on
`V`. -/
theorem ShearFlow.exists_skewForm (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) :
    ∃ B : Pair F.domain →L[ℝ] L2Vec F.domain →L[ℝ] ℝ, (∀ w φ : Pair F.domain, B w φ.fst = F.skewForm w φ) ∧
      ∀ w ∈ spaceV F.domain, ∀ φ ∈ spaceV F.domain, F.skewForm w φ = -F.skewForm φ w := by
  obtain ⟨C₁, hC₁, h₁⟩ := F.isBilinearDensity_advection hF
  obtain ⟨C₂, hC₂, h₂⟩ := F.isBilinearDensity_tilt hF
  obtain ⟨B₁, hB₁⟩ := h₁.exists_form hC₁
  obtain ⟨B₂, hB₂⟩ := h₂.exists_form hC₂
  let first : Pair F.domain →L[ℝ] L2Vec F.domain := WithLp.fstL 2 ℝ (L2Vec F.domain) (L2Mat F.domain)
  let second : Pair F.domain →L[ℝ] L2Mat F.domain := WithLp.sndL 2 ℝ (L2Vec F.domain) (L2Mat F.domain)
  let B : Pair F.domain →L[ℝ] L2Vec F.domain →L[ℝ] ℝ := B₁.comp second + B₂.comp first
  have hB : ∀ w φ : Pair F.domain, B w φ.fst = F.skewForm w φ := by
    intro w φ
    rw [F.skewForm_eq_add hF, ← hB₁, ← hB₂]
    rfl
  refine ⟨B, hB, ?_⟩
  let T : Pair F.domain →L[ℝ] Pair F.domain →L[ℝ] ℝ := B.bilinearComp (ContinuousLinearMap.id ℝ _) first
  have hT : ∀ w φ, (T + T.flip) w φ = F.skewForm w φ + F.skewForm φ w := by
    intro w φ
    rw [← hB, ← hB]
    rfl
  intro w hw φ hφ
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← hT]
  refine eq_zero_of_test (T + T.flip) ?_ w hw φ hφ
  intro φ ψ hφ hψ w v hw hw' hv hv'
  rw [hT]
  exact F.skewForm_add_eq_zero_of_test hF hper hφ hψ hw hw' hv hv'

theorem inner_eq_sum_mul {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) : inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- The linearized operator is the sum of its symmetric and its skew part. -/
theorem ShearFlow.linearForm_eq (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) (ν : ℝ)
    (w φ : Pair F.domain) : F.linearForm ν w φ = -ν * inner ℝ w.snd φ.snd
      - ∫ p, (w.fst p 0 * ∑ j, φ.fst p j * partialD j F.base p + φ.fst p 0 * ∑ j, w.fst p j * partialD j F.base p) / 2
        ∂F.domain.boxMeasure + F.skewForm w φ := by
  obtain ⟨C₀, -, h₀⟩ := F.isBilinearDensity_symm hF
  obtain ⟨C₁, -, h₁⟩ := F.isBilinearDensity_advection hF
  obtain ⟨C₂, -, h₂⟩ := F.isBilinearDensity_tilt hF
  have hi₀ := h₀.integrable w.fst φ.fst
  have hi₁ := h₁.integrable w.snd φ.fst
  have hi₂ := h₂.integrable w.fst φ.fst
  have hi : Integrable (fun p => inner ℝ (w.snd p) (φ.snd p)) F.domain.boxMeasure := L2.integrable_inner w.snd φ.snd
  have hsplit : ∫ p, ((-ν * inner ℝ (w.snd p) (φ.snd p) - F.symmDensity p (w.fst p) (φ.fst p))
      + (F.advectionDensity p (w.snd p) (φ.fst p) + F.tiltDensity p (w.fst p) (φ.fst p))) ∂F.domain.boxMeasure
      = -ν * inner ℝ w.snd φ.snd - ∫ p, F.symmDensity p (w.fst p) (φ.fst p) ∂F.domain.boxMeasure
        + F.skewForm w φ := by
    have hsymm : Integrable (fun p => -ν * inner ℝ (w.snd p) (φ.snd p) - F.symmDensity p (w.fst p) (φ.fst p))
        F.domain.boxMeasure := (hi.const_mul (-ν)).sub hi₀
    have hskew : Integrable (fun p => F.advectionDensity p (w.snd p) (φ.fst p)
        + F.tiltDensity p (w.fst p) (φ.fst p)) F.domain.boxMeasure := hi₁.add hi₂
    rw [integral_add hsymm hskew, integral_sub (hi.const_mul (-ν)) hi₀,
      integral_const_mul, integral_add hi₁ hi₂, F.skewForm_eq_add hF, L2.inner_def]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_)) hsplit
  simp only [linearDensity, symmDensity, advectionDensity, tiltDensity, shear, inner_eq_sum_mul]
  ring

/-- The nonlinear term tested with a fixed test field. -/
noncomputable def convection (D : Domain) (φ : Point → Vec) (f : L2Vec D) : ℝ :=
  ∫ p, ShearFlow.convectionDensity φ (f p) p ∂D.boxMeasure

/-- The bilinear density of the nonlinear term. -/
noncomputable def stressDensity (φ : Point → Vec) (p : Point) (f g : Vec) : ℝ :=
  ∑ l, ∑ i, f i * g l * gradient φ p (l, i)

theorem isBilinearDensity_stress {D : Domain} (hper : D.IsPeriodic) {φ : Point → Vec} (hφ : IsTestField D φ) :
    ∃ C, 0 ≤ C ∧ IsBilinearDensity D.boxMeasure (stressDensity φ) C := by
  have hcont := continuous_gradient hφ.smooth
  obtain ⟨C, hC, hbd⟩ := exists_bound_of_continuous hper hcont
  refine ⟨9 * C, by positivity, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p e e' f
    simp only [stressDensity, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  · intro p c e f
    simp only [stressDensity, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  · intro p e f f'
    simp only [stressDensity, PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · intro p c e f
    simp only [stressDensity, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm c]
  · filter_upwards [D.ae_mem_cell] with p hp e f
    calc |stressDensity φ p e f| ≤ ∑ l, |∑ i, e i * f l * gradient φ p (l, i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, ∑ i, |e i * f l * gradient φ p (l, i)| :=
        Finset.sum_le_sum fun l _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin 3, ∑ _i : Fin 3, ‖e‖ * ‖f‖ * C := by
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (abs_component_le e i) (abs_component_le f l) (abs_nonneg _) (norm_nonneg _))
          ((abs_component_le _ _).trans (hbd p hp)) (abs_nonneg _) (by positivity)
      _ = 9 * C * (‖e‖ * ‖f‖) := by simp; ring
  · intro f g
    refine Finset.aestronglyMeasurable_fun_sum _ fun l _ => Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    refine ((aestronglyMeasurable_component f i).mul (aestronglyMeasurable_component g l)).mul ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (l, i)).continuous.comp hcont).aestronglyMeasurable

theorem integrable_convectionDensity {D : Domain} (hper : D.IsPeriodic) {φ : Point → Vec} (hφ : IsTestField D φ)
    (f : L2Vec D) : Integrable (fun p => ShearFlow.convectionDensity φ (f p) p) D.boxMeasure := by
  obtain ⟨C, -, hb⟩ := isBilinearDensity_stress hper hφ
  exact hb.integrable f f

theorem exists_convection_eq_form {D : Domain} (hper : D.IsPeriodic) {φ : Point → Vec} (hφ : IsTestField D φ) :
    ∃ B : L2Vec D →L[ℝ] L2Vec D →L[ℝ] ℝ, ∀ f, convection D φ f = B f f := by
  obtain ⟨C, hC, hb⟩ := isBilinearDensity_stress hper hφ
  obtain ⟨B, hB⟩ := hb.exists_form hC
  exact ⟨B, fun f => (hB f f).symm⟩

theorem exists_convection_bound {D : Domain} (hper : D.IsPeriodic) {φ : Point → Vec} (hφ : IsTestField D φ) :
    ∃ C, ∀ f, |convection D φ f| ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨B, hB⟩ := exists_convection_eq_form hper hφ
  refine ⟨‖B‖, fun f => ?_⟩
  rw [hB, pow_two, ← mul_assoc]
  exact B.le_opNorm₂ f f

theorem continuous_convection {D : Domain} (hper : D.IsPeriodic) {φ : Point → Vec} (hφ : IsTestField D φ) :
    Continuous (convection D φ) := by
  obtain ⟨B, hB⟩ := exists_convection_eq_form hper hφ
  rw [funext hB]
  exact B.continuous.clm_apply continuous_id

end ShearStability
