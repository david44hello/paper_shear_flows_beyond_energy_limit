-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Wave
public import ShearStability.Concrete.Shift
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The energy form in a window as a bounded form
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-- The window is open. -/
theorem Domain.isOpen_window (C : Domain) (L : ℝ) : IsOpen (C.window L) := by
  have h1 : IsOpen {p : Point | |p.1| < L} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {p : Point | C.height p < 1} := C.isOpen_region
  have h3 : IsOpen {p : Point | ¬ C.IsPipe → |p.2.2| < L} := by
    by_cases hp : C.IsPipe
    · simp [hp]
    · simpa [hp] using isOpen_lt (by fun_prop : Continuous fun p : Point => |p.2.2|) continuous_const
  exact h1.inter (h2.inter h3)

theorem Domain.window_subset_region (C : Domain) (L : ℝ) : C.window L ⊆ C.region := fun _ hp => hp.2.1

/-- The gradient of the base flow is bounded and continuous on the flow region. -/
theorem ShearFlow.exists_gradient_bound (F : ShearFlow) (hF : F.Admissible) :
    ∃ S, 0 ≤ S ∧ ∀ p ∈ F.domain.region, ∀ j, |partialD j F.base p| ≤ S := by
  obtain ⟨S, hS⟩ := F.domain.isCompact_profileInterval.exists_bound_of_continuousOn (F.continuousOn_slope hF)
  refine ⟨max S 0 * 4, by positivity, fun p hp j => ?_⟩
  rw [F.partialD_base hF hp, abs_mul]
  exact mul_le_mul ((hS _ (F.domain.mapsTo_wallCoord hp)).trans (le_max_left _ _)) (F.domain.abs_partialD_wallCoord_le hp j)
    (abs_nonneg _) (le_max_right _ _)

theorem ShearFlow.continuousOn_partialD_base (F : ShearFlow) (hF : F.Admissible) (j : Fin 3) :
    ContinuousOn (partialD j F.base) F.domain.region := by
  have h : ContinuousOn (fderiv ℝ F.base) F.domain.region :=
    ((F.contDiffOn_base hF).continuousOn_fderiv_of_isOpen F.domain.isOpen_region (by simp))
  exact h.clm_apply continuousOn_const

/-- The production as a multiplication operator: `f ↦ f_x ∇U`. -/
theorem exists_productionOperator (F : ShearFlow) (hF : F.Admissible) (L : ℝ) :
    ∃ T : Lp CVec 2 (F.domain.windowMeasure L) →L[ℂ] Lp CVec 2 (F.domain.windowMeasure L), ∀ f,
      T f =ᵐ[F.domain.windowMeasure L] fun p => WithLp.toLp 2 fun j => f p 0 * (partialD j F.base p : ℂ) := by
  obtain ⟨S, hS0, hS⟩ := F.exists_gradient_bound hF
  set μ := F.domain.windowMeasure L with hμ
  have hmeas : ∀ j, AEStronglyMeasurable (fun p => (partialD j F.base p : ℂ)) μ := fun j =>
    (Complex.continuous_ofReal.comp_continuousOn ((F.continuousOn_partialD_base hF j).mono
      (F.domain.window_subset_region L))).aestronglyMeasurable (F.domain.isOpen_window L).measurableSet
  have hbound : ∀ (f : Point → CVec), ∀ᵐ p ∂μ,
      ‖(WithLp.toLp 2 fun j => f p 0 * (partialD j F.base p : ℂ) : CVec)‖ ≤ 3 * S * ‖f p‖ := by
    intro f
    filter_upwards [ae_restrict_mem (F.domain.isOpen_window L).measurableSet] with p hp
    have h0 : ‖f p 0‖ ≤ ‖f p‖ := PiLp.norm_apply_le _ _
    have hj : ∀ j, ‖f p 0 * (partialD j F.base p : ℂ)‖ ≤ S * ‖f p‖ := fun j => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hS p (F.domain.window_subset_region L hp) j) h0 (norm_nonneg _) hS0
    have hnn : 0 ≤ S * ‖f p‖ := by positivity
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ∑ j, ‖f p 0 * (partialD j F.base p : ℂ)‖ ^ 2 ≤ ∑ _j : Fin 3, (S * ‖f p‖) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hj j) 2
      _ ≤ (3 * S * ‖f p‖) ^ 2 := by simp; nlinarith [sq_nonneg (S * ‖f p‖)]
  have hfm : ∀ f : Lp CVec 2 μ, AEStronglyMeasurable (fun p => (WithLp.toLp 2 fun j => f p 0 * (partialD j F.base p : ℂ) : CVec)) μ := by
    intro f
    refine (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable (AEMeasurable.aestronglyMeasurable (aemeasurable_pi_iff.2 fun j => ?_))
    refine AEStronglyMeasurable.aemeasurable ?_
    exact ((EuclideanSpace.proj (0 : Fin 3) : CVec →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).mul (hmeas j)
  have hmem : ∀ f : Lp CVec 2 μ, MemLp (fun p => (WithLp.toLp 2 fun j => f p 0 * (partialD j F.base p : ℂ) : CVec)) 2 μ := fun f =>
    (Lp.memLp f).of_le_mul (hfm f) (hbound f)
  let T₀ : Lp CVec 2 μ →ₗ[ℂ] Lp CVec 2 μ :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)] with p h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4]
        ext j
        simp [add_mul]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((hmem f).toLp _)] with p h1 h2 h4 h5
        rw [h1, RingHom.id_apply, h5, Pi.smul_apply, h2, h4]
        ext j
        simp [mul_assoc] }
  refine ⟨T₀.mkContinuous (3 * S) fun f => ?_, fun f => (hmem f).coeFn_toLp⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(hmem f).coeFn_toLp, hbound f] with p h1 h2
  exact (congrArg norm h1).trans_le h2

/-- The energy form in the window is given by a bounded operator. -/
theorem exists_winForm (F : ShearFlow) (hF : F.Admissible) (L ν : ℝ) :
    ∃ T : WinPair F.domain L →L[ℂ] WinPair F.domain L, ∀ W, winEnergy F L ν W = (inner ℂ W (T W)).re := by
  obtain ⟨T, hT⟩ := exists_productionOperator F hF L
  let E := WithLp.prodContinuousLinearEquiv 2 ℂ (Lp CVec 2 (F.domain.windowMeasure L)) (Lp CMat 2 (F.domain.windowMeasure L))
  let R : WinPair F.domain L →L[ℂ] WinPair F.domain L := E.symm.toContinuousLinearMap.comp
    (((T.comp (WithLp.fstL 2 ℂ _ _)).prod ((ν : ℂ) • WithLp.sndL 2 ℂ _ _)))
  refine ⟨R, fun W => ?_⟩
  have h1 : inner ℂ W (R W) =
      inner ℂ W.fst (T W.fst) + (ν : ℂ) * inner ℂ W.snd W.snd := by
    rw [WithLp.prod_inner_apply]
    congr 1
    exact inner_smul_right _ _ _
  rw [h1, winEnergy, inner_self_eq_norm_sq_to_K, Complex.add_re, L2.inner_def, add_comm]
  have hint : Integrable (fun p => inner ℂ (W.fst p) (T W.fst p)) (F.domain.windowMeasure L) := L2.integrable_inner _ _
  congr 1
  · have hre := integral_re (𝕜 := ℂ) hint
    simp only [RCLike.re_eq_complex_re] at hre
    rw [← hre]
    refine integral_congr_ae ?_
    filter_upwards [hT W.fst] with p hp
    rw [hp, PiLp.inner_apply, Finset.mul_sum]
    refine congrArg Complex.re (Finset.sum_congr rfl fun j _ => ?_)
    simp only [RCLike.inner_apply]
    ring
  · change _ = ((ν : ℂ) * ((‖W.snd‖ : ℝ) : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The energy form in the window is locally Lipschitz continuous. -/
theorem exists_winEnergy_lipschitz (F : ShearFlow) (hF : F.Admissible) (L ν : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ W W', |winEnergy F L ν W - winEnergy F L ν W'| ≤ K * (‖W‖ + ‖W'‖) * ‖W - W'‖ := by
  obtain ⟨T, hT⟩ := exists_winForm F hF L ν
  refine ⟨‖T‖, norm_nonneg _, fun W W' => ?_⟩
  have h : inner ℂ W (T W) - inner ℂ W' (T W') = inner ℂ (W - W') (T W) + inner ℂ W' (T (W - W')) := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  rw [hT, hT, ← Complex.sub_re, h]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  have h1 := (norm_inner_le_norm (𝕜 := ℂ) (W - W') (T W)).trans (mul_le_mul_of_nonneg_left (T.le_opNorm W) (norm_nonneg _))
  have h2 := (norm_inner_le_norm (𝕜 := ℂ) W' (T (W - W'))).trans (mul_le_mul_of_nonneg_left (T.le_opNorm (W - W')) (norm_nonneg _))
  nlinarith [h1, h2]

end ShearStability
