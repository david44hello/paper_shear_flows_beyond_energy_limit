-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Components
public import ShearStability.Periods.MeanFlowLemmas
public import ShearStability.Concrete.Shift

/-!
# A mean flow without net flux that takes up the production of every single wavevector
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

namespace MeanFlowAux

/-! ## The profile -/

/-- The profile minus the constant `a`, with the cut-off. -/
noncomputable def shiftProfile (F : ShearFlow) (δ a s : ℝ) : ℝ := F.cutProfile δ s - a * F.domain.cutoff δ s

theorem contDiffOn_shiftProfile (F : ShearFlow) (hF : F.Admissible) (δ a : ℝ) :
    ContDiffOn ℝ ∞ (shiftProfile F δ a) F.domain.profileInterval :=
  (F.contDiffOn_cutProfile hF δ).sub (contDiffOn_const.mul (F.domain.contDiff_cutoff δ).contDiffOn)

theorem shiftProfile_eq_zero (F : ShearFlow) {δ s : ℝ} (a : ℝ) (hδ : 0 < δ) (hs : 1 - δ / 2 ≤ F.domain.wallSq s) :
    shiftProfile F δ a s = 0 := by
  rw [shiftProfile, ShearFlow.cutProfile, F.domain.cutoff_eq_zero hδ hs, zero_mul, mul_zero, sub_zero]

/-- Away from the walls the slope is the slope of the profile. -/
theorem derivWithin_shiftProfile_eq (F : ShearFlow) {δ s : ℝ} (a : ℝ) (hδ : 0 < δ) (hs : F.domain.wallSq s < 1 - δ) :
    derivWithin (shiftProfile F δ a) F.domain.profileInterval s = F.slope s := by
  have hev : shiftProfile F δ a =ᶠ[𝓝 s] fun r => F.profile r - a := by
    filter_upwards [(isOpen_lt F.domain.contDiff_wallSq.continuous continuous_const).mem_nhds hs] with r hr
    rw [shiftProfile, ShearFlow.cutProfile, F.domain.cutoff_eq_one hδ (le_of_lt hr), one_mul, mul_one]
  rw [Filter.EventuallyEq.derivWithin_eq (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds, derivWithin_sub_const]
  rfl

/-- The change of the slope is at most `K / δ`, for all shifts that are not larger than the profile. -/
theorem exists_bound_shiftProfile (F : ShearFlow) (hF : F.Admissible) : ∃ M K, 0 ≤ M ∧ 0 ≤ K ∧
    (∀ s ∈ F.domain.profileInterval, |F.profile s| ≤ M) ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ a, |a| ≤ M → ∀ s ∈ F.domain.profileInterval,
      |F.slope s - derivWithin (shiftProfile F δ a) F.domain.profileInterval s| ≤ K / δ := by
  obtain ⟨M, hM⟩ := F.domain.isCompact_profileInterval.exists_bound_of_continuousOn (F.contDiffOn_profile hF).continuousOn
  obtain ⟨K₁, hK₁, h₁⟩ := F.exists_bound_cutProfile hF
  obtain ⟨K₂, hK₂, h₂⟩ := F.domain.exists_bound_deriv_cutoff
  refine ⟨max M 0, K₁ + max M 0 * K₂, le_max_right _ _, by positivity, fun s hs => (hM s hs).trans (le_max_left _ _),
    fun δ hδ hδ1 a ha s hs => ?_⟩
  have hc : HasDerivWithinAt (F.domain.cutoff δ) (deriv (F.domain.cutoff δ) s) F.domain.profileInterval s :=
    ((F.domain.contDiff_cutoff δ).differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
  have hp : HasDerivWithinAt (F.cutProfile δ) (derivWithin (F.cutProfile δ) F.domain.profileInterval s) F.domain.profileInterval s :=
    ((F.contDiffOn_cutProfile hF δ).differentiableOn (by simp) s hs).hasDerivWithinAt
  have hd : derivWithin (shiftProfile F δ a) F.domain.profileInterval s =
      derivWithin (F.cutProfile δ) F.domain.profileInterval s - a * deriv (F.domain.cutoff δ) s :=
    (hp.sub (hc.const_mul a)).derivWithin (F.domain.uniqueDiffOn_profileInterval s hs)
  have e : F.slope s - derivWithin (shiftProfile F δ a) F.domain.profileInterval s =
      (F.slope s - derivWithin (F.cutProfile δ) F.domain.profileInterval s) + a * deriv (F.domain.cutoff δ) s := by
    rw [hd]
    ring
  have b₂ : |a * deriv (F.domain.cutoff δ) s| ≤ max M 0 * (K₂ / δ) := by
    rw [abs_mul]
    exact mul_le_mul ha (h₂ δ hδ s hs) (abs_nonneg _) (le_max_right _ _)
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ K₁ / δ + max M 0 * (K₂ / δ) := add_le_add (h₁ δ hδ hδ1 s hs) b₂
    _ = _ := by ring

/-! ## The flux -/

section Flux

variable (F : ShearFlow) {δ : ℝ}

theorem isTestField_shift (hF : F.Admissible) (hδ : 0 < δ) (a : ℝ) :
    IsTestField (unitBox F.domain) (F.domain.meanFlow (shiftProfile F δ a)) := by
  rw [← unitBox_meanFlow]
  refine isTestField_meanFlow (unitBox_isPeriodic _) ?_ (half_pos hδ) fun s hs => ?_
  · rw [unitBox_profileInterval]
    exact contDiffOn_shiftProfile F hF δ a
  · rw [unitBox_wallSq] at hs
    exact shiftProfile_eq_zero F a hδ hs

theorem integrable_of_continuous {f : Point → ℝ} (hf : Continuous f) : Integrable f (volume.restrict F.domain.unitCell) :=
  (memLp_unitCell hf).integrable (by norm_num)

/-- A point of the piece in the middle between the walls. -/
theorem exists_mem_unitCell_axis (C : Domain) : ∃ q ∈ C.unitCell, C.wallSq (C.wallCoord q) = 0 := by
  cases C with
  | channel _ _ => exact ⟨(1 / 2, 0, 1 / 2), by norm_num [Domain.unitCell, Domain.height, Domain.IsPipe], by norm_num [Domain.wallSq, Domain.wallCoord]⟩
  | infiniteChannel => exact ⟨(1 / 2, 0, 1 / 2), by norm_num [Domain.unitCell, Domain.height, Domain.IsPipe], by norm_num [Domain.wallSq, Domain.wallCoord]⟩
  | pipe _ => exact ⟨(1 / 2, 0, 0), by norm_num [Domain.unitCell, Domain.height, Domain.IsPipe], by norm_num [Domain.wallSq, Domain.wallCoord]⟩
  | infinitePipe => exact ⟨(1 / 2, 0, 0), by norm_num [Domain.unitCell, Domain.height, Domain.IsPipe], by norm_num [Domain.wallSq, Domain.wallCoord]⟩

theorem integral_cutoff_pos (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < ∫ p in F.domain.unitCell, F.domain.cutoff δ (F.domain.wallCoord p) := by
  have hc : Continuous fun p => F.domain.cutoff δ (F.domain.wallCoord p) :=
    (F.domain.contDiff_cutoff δ).continuous.comp F.domain.contDiff_wallCoord.continuous
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun p => (F.domain.cutoff_mem_Icc δ _).1)
    (integrable_of_continuous F hc)]
  refine (hc.isOpen_support.inter (isOpen_unitCell _)).measure_pos _ ?_
  obtain ⟨q, hq, h0⟩ := exists_mem_unitCell_axis F.domain
  exact ⟨q, by rw [Function.mem_support, F.domain.cutoff_eq_one hδ (by rw [h0]; linarith)]; exact one_ne_zero, hq⟩

/-- The shift for which the flux is zero. It is not larger than the profile. -/
theorem exists_shift_flux (hF : F.Admissible) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {M : ℝ} (hM : ∀ s ∈ F.domain.profileInterval, |F.profile s| ≤ M) :
    ∃ a, |a| ≤ M ∧ ∫ p in F.domain.unitCell, shiftProfile F δ a (F.domain.wallCoord p) = 0 := by
  have hB := integral_cutoff_pos F hδ hδ1
  have hc : Continuous fun p => F.domain.cutoff δ (F.domain.wallCoord p) :=
    (F.domain.contDiff_cutoff δ).continuous.comp F.domain.contDiff_wallCoord.continuous
  have hp : Continuous fun p => F.cutProfile δ (F.domain.wallCoord p) := by
    have h := (contDiff_euclidean.1 (isTestField_shift F hF hδ 0).smooth 0).continuous
    refine h.congr fun p => ?_
    rw [F.domain.meanFlow_zero, shiftProfile, zero_mul, sub_zero]
  have hic := integrable_of_continuous F hc
  have hip := integrable_of_continuous F hp
  set A := ∫ p in F.domain.unitCell, F.cutProfile δ (F.domain.wallCoord p) with hA
  set B := ∫ p in F.domain.unitCell, F.domain.cutoff δ (F.domain.wallCoord p) with hBdef
  have hAB : |A| ≤ M * B := by
    rw [hBdef, ← integral_const_mul, hA, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hic.const_mul M) ?_
    filter_upwards [ae_mem_unitCell F.domain] with p hp
    have h0 := (F.domain.cutoff_mem_Icc δ (F.domain.wallCoord p)).1
    rw [ShearFlow.cutProfile, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ (F.domain.mapsTo_wallCoord (unitCell_subset_region _ hp))) h0
  refine ⟨A / B, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hB, div_le_iff₀ hB]
    exact hAB
  · simp only [shiftProfile]
    rw [integral_sub hip (hic.const_mul _), integral_const_mul, ← hA, ← hBdef, div_mul_cancel₀ _ hB.ne', sub_self]

end Flux

/-! ## Real test fields as complex wave fields -/

theorem gradientC_toC {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) (p : Point) (ji : Fin 3 × Fin 3) :
    gradientC (fun x => toC (φ x)) p ji = (gradient φ p ji : ℂ) := by
  have h1 : HasFDerivAt (fun x => φ x ji.2) (fderiv ℝ (fun x => φ x ji.2) p) p :=
    ((contDiff_euclidean.1 hφ ji.2).differentiable (by simp) p).hasFDerivAt
  have h2 : HasFDerivAt (fun x => ((φ x ji.2 : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (fun x => φ x ji.2) p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p h1
  change fderiv ℝ (fun x => ((φ x ji.2 : ℝ) : ℂ)) p (axis ji.1) = _
  rw [h2.fderiv]
  rfl

/-- A smooth function of the wall coordinate that vanishes near the walls, as a flow along the stream, has the wavevector zero. -/
theorem isWaveField_meanFlow {C : Domain} {Q : ℝ → ℝ} (h : IsTestField (unitBox C) (C.meanFlow Q)) :
    IsWaveField C 0 fun p => toC (C.meanFlow Q p) := by
  refine ⟨(contDiff_piLp 2).2 fun i => Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 h.smooth i), ?_, fun p => ?_, ?_⟩
  · rw [hasWavevector_iff]
    intro r p
    have h1 : phaseOf 0 r = 1 := by simp [phaseOf]
    have h2 : C.meanFlow Q (C.move r p) = C.meanFlow Q p := by simp only [Domain.meanFlow, C.wallCoord_move]
    have h3 : ∀ i, C.entry r 0 i = if 0 = i then 1 else 0 := fun i => by
      cases C <;> fin_cases i <;> simp [Domain.entry, rotEntry]
    rw [h1, one_smul]
    ext i
    rw [seen_apply, h2, Fin.sum_univ_three]
    simp only [toC, C.meanFlow_one, C.meanFlow_two, Complex.ofReal_zero, mul_zero, add_zero, h3]
    fin_cases i <;> simp [Domain.meanFlow]
  · simp only [gradientC_toC h.smooth]
    exact_mod_cast h.divergence_eq_zero p
  · obtain ⟨ρ, hρ, h0⟩ := h.zero_near_walls
    rw [unitBox_height] at h0
    exact ⟨ρ, hρ, fun p hp => by ext i; simp [toC, h0 p hp]⟩

/-! ## The estimate for smooth fields -/

/-- The matrix of the production density. -/
noncomputable def prodMatrix (F : ShearFlow) (p : Point) (l i : Fin 3) : ℂ := if i = 0 then (partialD l F.base p : ℂ) else 0

theorem quadDensity_prodMatrix (F : ShearFlow) (f : CVec) (p : Point) :
    quadDensity (prodMatrix F) f p = f 0 * ∑ j, conj (f j) * (partialD j F.base p : ℂ) := by
  simp only [quadDensity, prodMatrix, Fin.sum_univ_three, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
  ring

/-- The matrix of the nonlinear term tested with `χ`. -/
noncomputable def convMatrix (χ : Point → CVec) (p : Point) (l i : Fin 3) : ℂ := gradientC χ p (l, i)

theorem quadDensity_sub (F : ShearFlow) (hF : F.Admissible) {Q : ℝ → ℝ} (hQ : ContDiffOn ℝ ∞ Q F.domain.profileInterval)
    (hs : ContDiff ℝ ∞ (F.domain.meanFlow Q)) (f : CVec) {p : Point} (hp : p ∈ F.domain.region) :
    quadDensity (convMatrix fun x => toC (F.domain.meanFlow Q x)) f p - quadDensity (prodMatrix F) f p =
      f 0 * (((derivWithin Q F.domain.profileInterval (F.domain.wallCoord p) - F.slope (F.domain.wallCoord p) : ℝ) : ℂ)
        * ∑ j, conj (f j) * (partialD j F.domain.wallCoord p : ℂ)) := by
  have h := gradient_meanFlow hQ hp
  rw [quadDensity_prodMatrix]
  simp only [quadDensity, convMatrix, gradientC_toC hs, Fin.sum_univ_three, (h _).1, (h _).2.1, (h _).2.2, F.partialD_base hF hp,
    ShearFlow.slope]
  push_cast
  ring

theorem norm_quadDensity_sub_le (F : ShearFlow) (hF : F.Admissible) {Q : ℝ → ℝ} (hQ : ContDiffOn ℝ ∞ Q F.domain.profileInterval)
    (hs : ContDiff ℝ ∞ (F.domain.meanFlow Q)) (f : CVec) {p : Point} (hp : p ∈ F.domain.region) :
    ‖quadDensity (convMatrix fun x => toC (F.domain.meanFlow Q x)) f p - quadDensity (prodMatrix F) f p‖ ≤
      12 * |F.slope (F.domain.wallCoord p) - derivWithin Q F.domain.profileInterval (F.domain.wallCoord p)| * ‖f‖ ^ 2 := by
  have hsum : ‖∑ j, conj (f j) * (partialD j F.domain.wallCoord p : ℂ)‖ ≤ 12 * ‖f‖ := by
    calc _ ≤ ∑ j, ‖conj (f j) * (partialD j F.domain.wallCoord p : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, ‖f‖ * 4 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, RCLike.norm_conj, Complex.norm_real]
        exact mul_le_mul (PiLp.norm_apply_le _ _) (F.domain.abs_partialD_wallCoord_le hp j) (norm_nonneg _) (norm_nonneg _)
      _ = 12 * ‖f‖ := by simp; ring
  rw [quadDensity_sub F hF hQ hs f hp, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  calc _ ≤ ‖f‖ * (|F.slope (F.domain.wallCoord p) - derivWithin Q F.domain.profileInterval (F.domain.wallCoord p)| * (12 * ‖f‖)) :=
        mul_le_mul (PiLp.norm_apply_le _ _) (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)) (by positivity) (norm_nonneg _)
    _ = _ := by ring

/-- Hopf's estimate for smooth complex fields on the piece of length one. The fields need no periods. -/
theorem abs_sub_le_of_smooth (F : ShearFlow) (hF : F.Admissible) {δ K a : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hK : 0 ≤ K)
    (hbd : ∀ s ∈ F.domain.profileInterval, |F.slope s - derivWithin (shiftProfile F δ a) F.domain.profileInterval s| ≤ K / δ)
    {ψ : Point → CVec} (hψ : ContDiff ℝ ∞ ψ) (hz : ∃ ρ < 1, ∀ p, ρ ≤ F.domain.height p → ψ p = 0)
    (hi : Integrable (fun p => quadDensity (convMatrix fun x => toC (F.domain.meanFlow (shiftProfile F δ a) x)) (ψ p) p)
      (volume.restrict F.domain.unitCell))
    (hi' : Integrable (fun p => quadDensity (prodMatrix F) (ψ p) p) (volume.restrict F.domain.unitCell)) :
    |(∫ p in F.domain.unitCell, quadDensity (convMatrix fun x => toC (F.domain.meanFlow (shiftProfile F δ a) x)) (ψ p) p).re
      - (∫ p in F.domain.unitCell, quadDensity (prodMatrix F) (ψ p) p).re| ≤ 48 * K * δ * ∫ p in F.domain.unitCell, ‖gradientC ψ p‖ ^ 2 := by
  have hs := (isTestField_shift F hF hδ a).smooth
  have hQ := contDiffOn_shiftProfile F hF δ a
  rw [← Complex.sub_re, ← integral_sub hi hi']
  refine (Complex.abs_re_le_norm _).trans ?_
  have hpoint : ∀ᵐ p ∂(volume : Measure Point).restrict F.domain.unitCell,
      ‖quadDensity (convMatrix fun x => toC (F.domain.meanFlow (shiftProfile F δ a) x)) (ψ p) p - quadDensity (prodMatrix F) (ψ p) p‖ₑ
        ≤ ((unitBox F.domain).layer δ).indicator (fun p => ENNReal.ofReal (12 * K / δ) * ‖ψ p‖ₑ ^ 2) p := by
    filter_upwards [ae_mem_unitCell F.domain] with p hp
    have hreg := unitCell_subset_region _ hp
    have hle := norm_quadDensity_sub_le F hF hQ hs (ψ p) hreg
    by_cases hlayer : p ∈ (unitBox F.domain).layer δ
    · rw [indicator_of_mem hlayer, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc _ ≤ 12 * (K / δ) := mul_le_mul_of_nonneg_left (hbd _ (F.domain.mapsTo_wallCoord hreg)) (by norm_num)
        _ = _ := by ring
    · have hin : F.domain.wallSq (F.domain.wallCoord p) < 1 - δ := not_le.1 fun h => hlayer
        ⟨by rwa [unitBox_cell], by rwa [unitBox_wallSq, unitBox_wallCoord]⟩
      rw [derivWithin_shiftProfile_eq F a hδ hin, sub_self, abs_zero, mul_zero, zero_mul] at hle
      rw [norm_le_zero_iff.1 hle, enorm_zero]
      exact zero_le
  have hlayer := (unitBox F.domain).measurableSet_layer δ
  have hrestrict : ((volume : Measure Point).restrict F.domain.unitCell).restrict ((unitBox F.domain).layer δ)
      = volume.restrict ((unitBox F.domain).layer δ) := by
    rw [Measure.restrict_restrict hlayer, inter_eq_left.2 fun p hp => unitBox_cell F.domain ▸ hp.1]
  have hgrad : Integrable (fun p => ‖gradientC ψ p‖ ^ 2) (volume.restrict F.domain.unitCell) :=
    (memLp_unitCell (continuous_gradientC hψ)).integrable_norm_pow (by norm_num)
  have hgrad' : ∫⁻ p in F.domain.unitCell, ‖gradientC ψ p‖ₑ ^ 2 = ENNReal.ofReal (∫ p in F.domain.unitCell, ‖gradientC ψ p‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgrad (Eventually.of_forall fun p => sq_nonneg _)]
    exact lintegral_congr fun p => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  have hnn : 0 ≤ ∫ p in F.domain.unitCell, ‖gradientC ψ p‖ ^ 2 := integral_nonneg fun p => sq_nonneg _
  have htotal := (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae hpoint)
  rw [lintegral_indicator hlayer, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hrestrict] at htotal
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  have hright := htotal.trans (mul_le_mul' le_rfl (lintegral_layer_complex_le (C := F.domain) hδ hδ' hψ hz))
  rw [hgrad', h4, ← ENNReal.ofReal_pow hδ.le, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hright
  refine hright.trans (le_of_eq ?_)
  field_simp
  ring

/-! ## The matrices are measurable and bounded -/

theorem aestronglyMeasurable_prodMatrix (F : ShearFlow) (hF : F.Admissible) (l i : Fin 3) :
    AEStronglyMeasurable (fun p => prodMatrix F p l i) (volume.restrict F.domain.unitCell) := by
  by_cases hi : i = 0
  · simp only [prodMatrix, hi, ↓reduceIte]
    exact (Complex.continuous_ofReal.comp_continuousOn ((F.continuousOn_partialD_base hF l).mono
      (unitCell_subset_region _))).aestronglyMeasurable (isOpen_unitCell _).measurableSet
  · simp only [prodMatrix, hi, ↓reduceIte]
    exact aestronglyMeasurable_const

theorem aestronglyMeasurable_convMatrix {C : Domain} {χ : Point → CVec} (hχ : ContDiff ℝ ∞ χ) (l i : Fin 3) :
    AEStronglyMeasurable (fun p => convMatrix χ p l i) (volume.restrict C.unitCell) :=
  ((EuclideanSpace.proj (l, i) : CMat →L[ℂ] ℂ).continuous.comp (continuous_gradientC hχ)).aestronglyMeasurable

theorem exists_bound_matrices (F : ShearFlow) (hF : F.Admissible) {χ : Point → CVec} (hχ : ContDiff ℝ ∞ χ) : ∃ S, 0 ≤ S ∧
    (∀ᵐ p ∂volume.restrict F.domain.unitCell, ∀ l i, ‖convMatrix χ p l i‖ ≤ S) ∧
      ∀ᵐ p ∂volume.restrict F.domain.unitCell, ∀ l i, ‖prodMatrix F p l i‖ ≤ S := by
  obtain ⟨S₁, hS₁, h₁⟩ := exists_bound_of_continuous (unitBox_isPeriodic F.domain) (continuous_gradientC hχ)
  obtain ⟨S₂, hS₂, h₂⟩ := F.exists_gradient_bound hF
  refine ⟨max S₁ S₂, hS₁.trans (le_max_left _ _), ?_, ?_⟩
  · filter_upwards [ae_mem_unitCell F.domain] with p hp l i
    exact (PiLp.norm_apply_le _ _).trans ((h₁ p (by rwa [unitBox_cell])).trans (le_max_left _ _))
  · filter_upwards [ae_mem_unitCell F.domain] with p hp l i
    by_cases hi : i = 0
    · rw [prodMatrix, if_pos hi, Complex.norm_real]
      exact (h₂ p (unitCell_subset_region _ hp) l).trans (le_max_right _ _)
    · rw [prodMatrix, if_neg hi, norm_zero]
      exact hS₁.trans (le_max_left _ _)

theorem integrable_quadDensity {μ : Measure Point} {m : Point → Fin 3 → Fin 3 → ℂ} (hm : ∀ l i, AEStronglyMeasurable (fun p => m p l i) μ)
    {S : ℝ} (hS0 : 0 ≤ S) (hS : ∀ᵐ p ∂μ, ∀ l i, ‖m p l i‖ ≤ S) {w : Point → CVec} (hw : MemLp w 2 μ) :
    Integrable (fun p => quadDensity m (w p) p) μ :=
  ((exists_quadForm hm hS0 hS).1 (hw.toLp w)).congr (hw.coeFn_toLp.mono fun p hp => by simp only [hp])

end MeanFlowAux

open MeanFlowAux in
/-- The shifted profile with zero flux. Tested with it, the nonlinear term of a field with one wavevector is its production, up to a small multiple
of its dissipation. -/
theorem exists_mean_flow (F : ShearFlow) (hF : F.Admissible) {c : ℝ} (hc : 0 < c) :
    ∃ g : Point → CVec, IsWaveField F.domain 0 g ∧ (∀ p, g p 1 = 0 ∧ g p 2 = 0) ∧ ∫ p in F.domain.unitCell, g p 0 = 0 ∧
      ∀ k, F.domain.IsWavevector k → ∀ w G, IsWeakWave F.domain k w G →
        |(unitConv F.domain g w w).re
          - ∫ p in F.domain.unitCell, (w p 0 * ∑ j, conj (w p j) * (partialD j F.base p : ℂ)).re| ≤
            c * ∫ p in F.domain.unitCell, ‖G p‖ ^ 2 := by
  obtain ⟨M, K, -, hK, hM, hbd⟩ := exists_bound_shiftProfile F hF
  obtain ⟨δ, hδ, hδ', hsmall⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 48 * K * δ ≤ c := by
    refine ⟨min (1 / 2) (c / (48 * K + 1)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    calc 48 * K * min (1 / 2) (c / (48 * K + 1)) ≤ (48 * K + 1) * (c / (48 * K + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) (le_min (by norm_num) (by positivity)) (by positivity)
      _ = c := by field_simp
  obtain ⟨a, ha, hflux⟩ := exists_shift_flux F hF hδ (by linarith) hM
  have htest := isTestField_shift F hF hδ a
  have hg := isWaveField_meanFlow htest
  set g : Point → CVec := fun p => toC (F.domain.meanFlow (shiftProfile F δ a) p) with hgdef
  refine ⟨g, hg, fun p => ⟨by simp [hgdef, toC, Domain.meanFlow_one], by simp [hgdef, toC, Domain.meanFlow_two]⟩, ?_, ?_⟩
  · change ∫ p in F.domain.unitCell, ((shiftProfile F δ a (F.domain.wallCoord p) : ℝ) : ℂ) = 0
    rw [integral_complex_ofReal, hflux, Complex.ofReal_zero]
  intro k _ w G hw
  obtain ⟨S, hS0, hS, hS'⟩ := exists_bound_matrices F hF hg.smooth
  have hm := aestronglyMeasurable_convMatrix (C := F.domain) hg.smooth
  have hm' := aestronglyMeasurable_prodMatrix F hF
  obtain ⟨hint, hle⟩ := weak_of_smooth (c := 48 * K * δ) hS0 hm hm' hS hS' (fun ψ hψ => by
    have hmem := memLp_unitCell (C := F.domain) hψ.smooth.continuous
    exact abs_sub_le_of_smooth F hF hδ hδ' hK (hbd δ hδ (by linarith) a ha) hψ.smooth hψ.zero_near_walls
      (integrable_quadDensity hm hS0 hS hmem) (integrable_quadDensity hm' hS0 hS' hmem)) hw
  have hre : ∫ p in F.domain.unitCell, (w p 0 * ∑ j, conj (w p j) * (partialD j F.base p : ℂ)).re =
      (∫ p in F.domain.unitCell, quadDensity (prodMatrix F) (w p) p).re := by
    simp only [← quadDensity_prodMatrix F]
    exact integral_re hint
  rw [hre]
  exact hle.trans (mul_le_mul_of_nonneg_right hsmall (integral_nonneg fun p => sq_nonneg _))

end ShearStability
