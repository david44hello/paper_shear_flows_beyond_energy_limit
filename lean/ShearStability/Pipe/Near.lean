-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.Extend
public import ShearStability.Concrete.System
public import ShearStability.Concrete.WallLayer

/-!
# Test fields that vanish at the wall, but not near it

A smooth field that agrees with test fields outside thin layers at the walls, with bounded differences, is a limit of test fields in `V`, because the volume of the layers
tends to zero. The nonlinear terms converge as well: a field of `V` has the square integral `O(δ²) ‖∇v‖²` over the layer of width `δ`. So the equation of a solution
holds for these fields too.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- A smooth field that agrees with test fields outside thin layers at the walls; the differences are bounded, also those of the gradients. -/
structure NearWallField (D : Domain) (ψ : Point → Vec) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  approx : ∃ C, 0 ≤ C ∧ ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ φ, IsTestField D φ ∧
    (∀ p ∈ D.cell, D.wallSq (D.wallCoord p) < 1 - δ → φ p = ψ p ∧ gradient φ p = gradient ψ p) ∧
    ∀ p ∈ D.cell, ‖φ p - ψ p‖ ≤ C ∧ ‖gradient φ p - gradient ψ p‖ ≤ C

/-! ## Linear operations -/

theorem IsTestField.nearWallField {D : Domain} {φ : Point → Vec} (h : IsTestField D φ) : NearWallField D φ :=
  ⟨h.smooth, 0, le_rfl, fun _ _ => ⟨φ, h, fun _ _ _ => ⟨rfl, rfl⟩, fun p _ => by simp⟩⟩

theorem NearWallField.add {D : Domain} {φ ψ : Point → Vec} (hφ : NearWallField D φ) (hψ : NearWallField D ψ) :
    NearWallField D fun p => φ p + ψ p := by
  obtain ⟨C₁, hC₁, h₁⟩ := hφ.approx
  obtain ⟨C₂, hC₂, h₂⟩ := hψ.approx
  refine ⟨hφ.smooth.add hψ.smooth, C₁ + C₂, add_nonneg hC₁ hC₂, fun δ hδ => ?_⟩
  obtain ⟨φ', k₁, k₂, k₃⟩ := h₁ δ hδ
  obtain ⟨ψ', l₁, l₂, l₃⟩ := h₂ δ hδ
  have e : gradient (fun p => φ p + ψ p) = gradient φ + gradient ψ := gradient_add hφ.smooth hψ.smooth
  refine ⟨φ' + ψ', k₁.add l₁, fun p hp hin => ?_, fun p hp => ?_⟩
  · rw [e, gradient_add k₁.smooth l₁.smooth, Pi.add_apply, Pi.add_apply, Pi.add_apply, (k₂ p hp hin).1, (k₂ p hp hin).2,
      (l₂ p hp hin).1, (l₂ p hp hin).2]
    exact ⟨rfl, rfl⟩
  · rw [e, gradient_add k₁.smooth l₁.smooth, Pi.add_apply, Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_sub_add_comm]
    exact ⟨norm_add_le_of_le (k₃ p hp).1 (l₃ p hp).1, norm_add_le_of_le (k₃ p hp).2 (l₃ p hp).2⟩

theorem NearWallField.smul {D : Domain} {ψ : Point → Vec} (c : ℝ) (hψ : NearWallField D ψ) :
    NearWallField D fun p => c • ψ p := by
  obtain ⟨C, hC, h⟩ := hψ.approx
  refine ⟨hψ.smooth.const_smul c, |c| * C, by positivity, fun δ hδ => ?_⟩
  obtain ⟨φ, k₁, k₂, k₃⟩ := h δ hδ
  have e : gradient (fun p => c • ψ p) = c • gradient ψ := gradient_smul hψ.smooth c
  refine ⟨c • φ, k₁.smul c, fun p hp hin => ?_, fun p hp => ?_⟩
  · rw [e, gradient_smul k₁.smooth, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, (k₂ p hp hin).1, (k₂ p hp hin).2]
    exact ⟨rfl, rfl⟩
  · rw [e, gradient_smul k₁.smooth, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ← smul_sub, ← smul_sub, norm_smul, norm_smul,
      Real.norm_eq_abs]
    exact ⟨mul_le_mul_of_nonneg_left (k₃ p hp).1 (abs_nonneg c), mul_le_mul_of_nonneg_left (k₃ p hp).2 (abs_nonneg c)⟩

/-! ## The volume of the layer -/

private theorem volume_layer_ne_top {D : Domain} (hper : D.IsPeriodic) (δ : ℝ) : volume (D.layer δ) ≠ ⊤ :=
  ((measure_mono fun _ hp => hp.1).trans_lt (D.volume_cell_lt_top hper)).ne

/-- The volume of the layer tends to zero with its width. -/
theorem tendsto_volume_layer {D : Domain} (hper : D.IsPeriodic) :
    Tendsto (fun δ => volume.real (D.layer δ)) (𝓝[>] 0) (𝓝 0) := by
  have hempty : ⋂ δ > (0 : ℝ), D.layer δ = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have hmem : ∀ δ : ℝ, 0 < δ → p ∈ D.layer δ := fun δ hδ => mem_iInter₂.1 hp δ hδ
    have hlt := (D.mem_region_iff p).1 (D.cell_subset_region (hmem 1 one_pos).1)
    have h : 1 - (1 - D.wallSq (D.wallCoord p)) / 2 ≤ D.wallSq (D.wallCoord p) :=
      (hmem ((1 - D.wallSq (D.wallCoord p)) / 2) (by linarith)).2
    linarith
  have h := tendsto_measure_biInter_gt (μ := (volume : Measure Point)) (s := D.layer) (a := 0)
    (fun δ _ => (D.measurableSet_layer δ).nullMeasurableSet)
    (fun i j _ hij p hp => ⟨hp.1, (sub_le_sub_left hij 1).trans hp.2⟩) ⟨1, one_pos, volume_layer_ne_top hper 1⟩
  rw [hempty, measure_empty] at h
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- Two bounded fields that agree outside the layer are close in `L²`. -/
private theorem norm_sub_sq_le {D : Domain} (hper : D.IsPeriodic) {E : Type*} [NormedAddCommGroup E] {f g : Lp E 2 D.boxMeasure}
    {f' g' : Point → E} (hf : f =ᵐ[D.boxMeasure] f') (hg : g =ᵐ[D.boxMeasure] g') {C δ : ℝ} (hC : 0 ≤ C)
    (hin : ∀ p ∈ D.cell, D.wallSq (D.wallCoord p) < 1 - δ → f' p = g' p) (hbd : ∀ p ∈ D.cell, ‖f' p - g' p‖ ≤ C) :
    ‖f - g‖ ^ 2 ≤ C ^ 2 * volume.real (D.layer δ) := by
  have hpoint : ∀ᵐ p ∂D.boxMeasure, ‖(f - g) p‖ₑ ^ 2 ≤ (D.layer δ).indicator (fun _ => ENNReal.ofReal C ^ 2) p := by
    filter_upwards [D.ae_mem_cell, Lp.coeFn_sub f g, hf, hg] with p hp h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃]
    by_cases hl : p ∈ D.layer δ
    · rw [indicator_of_mem hl, ← ofReal_norm]
      gcongr
      exact hbd p hp
    · rw [hin p hp (not_le.1 fun h => hl ⟨hp, h⟩), sub_self]
      simp
  have h : ‖f - g‖ₑ ^ 2 ≤ ENNReal.ofReal C ^ 2 * volume (D.layer δ) := by
    rw [enorm_sq_eq_lintegral]
    refine (lintegral_mono_ae hpoint).trans ?_
    rw [lintegral_indicator (D.measurableSet_layer δ), lintegral_const, Measure.restrict_apply_univ]
    gcongr
    exact Measure.restrict_le_self
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (volume_layer_ne_top hper δ)) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_enorm, ENNReal.toReal_ofReal hC] at h'

/-! ## The nonlinear term of a smooth field -/

theorem abs_stressDensity_le_of_smooth (φ : Point → Vec) (p : Point) (e f : Vec) :
    |stressDensity φ p e f| ≤ 9 * ‖gradient φ p‖ * (‖e‖ * ‖f‖) := by
  calc |stressDensity φ p e f| ≤ ∑ l, |∑ i, e i * f l * gradient φ p (l, i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, ∑ i, |e i * f l * gradient φ p (l, i)| := Finset.sum_le_sum fun l _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin 3, ∑ _i : Fin 3, ‖e‖ * ‖f‖ * ‖gradient φ p‖ := by
      refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (abs_component_le e i) (abs_component_le f l) (abs_nonneg _) (norm_nonneg _))
        (abs_component_le _ _) (abs_nonneg _) (by positivity)
    _ = 9 * ‖gradient φ p‖ * (‖e‖ * ‖f‖) := by simp; ring

theorem isBilinearDensity_stress_of_smooth {D : Domain} (hper : D.IsPeriodic) {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) :
    ∃ C, 0 ≤ C ∧ IsBilinearDensity D.boxMeasure (stressDensity φ) C := by
  have hcont := continuous_gradient hφ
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
    refine (abs_stressDensity_le_of_smooth φ p e f).trans ?_
    gcongr
    exact hbd p hp
  · intro f g
    refine Finset.aestronglyMeasurable_fun_sum _ fun l _ => Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    refine ((aestronglyMeasurable_component f i).mul (aestronglyMeasurable_component g l)).mul ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (l, i)).continuous.comp hcont).aestronglyMeasurable

theorem integrable_convectionDensity_of_smooth {D : Domain} (hper : D.IsPeriodic) {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ)
    (f : L2Vec D) : Integrable (fun p => ShearFlow.convectionDensity φ (f p) p) D.boxMeasure := by
  obtain ⟨C, -, hb⟩ := isBilinearDensity_stress_of_smooth hper hφ
  exact hb.integrable f f

private theorem exists_convection_eq_form_of_smooth {D : Domain} (hper : D.IsPeriodic) {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) :
    ∃ B : L2Vec D →L[ℝ] L2Vec D →L[ℝ] ℝ, ∀ f, convection D φ f = B f f := by
  obtain ⟨C, hC, hb⟩ := isBilinearDensity_stress_of_smooth hper hφ
  obtain ⟨B, hB⟩ := hb.exists_form hC
  exact ⟨B, fun f => (hB f f).symm⟩

theorem exists_convection_bound_of_smooth {D : Domain} (hper : D.IsPeriodic) {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) :
    ∃ C, ∀ f, |convection D φ f| ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨B, hB⟩ := exists_convection_eq_form_of_smooth hper hφ
  refine ⟨‖B‖, fun f => ?_⟩
  rw [hB, pow_two, ← mul_assoc]
  exact B.le_opNorm₂ f f

theorem continuous_convection_of_smooth {D : Domain} (hper : D.IsPeriodic) {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (convection D φ) := by
  obtain ⟨B, hB⟩ := exists_convection_eq_form_of_smooth hper hφ
  rw [funext hB]
  exact B.continuous.clm_apply continuous_id

/-! ## The nonlinear terms of two fields that agree outside the layer -/

private theorem abs_convectionDensity_sub_le {φ ψ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (f : Vec) (p : Point) :
    |ShearFlow.convectionDensity φ f p - ShearFlow.convectionDensity ψ f p| ≤ 9 * ‖gradient φ p - gradient ψ p‖ * ‖f‖ ^ 2 := by
  have e : gradient (φ + (-1 : ℝ) • ψ) p = gradient φ p - gradient ψ p := by
    have hneg : ContDiff ℝ ∞ ((-1 : ℝ) • ψ) := hψ.const_smul (-1 : ℝ)
    rw [gradient_add hφ hneg, gradient_smul hψ, Pi.add_apply, Pi.smul_apply, neg_one_smul, sub_eq_add_neg]
  have h := abs_stressDensity_le_of_smooth (φ + (-1 : ℝ) • ψ) p f f
  have hsub : stressDensity (φ + (-1 : ℝ) • ψ) p f f = ShearFlow.convectionDensity φ f p - ShearFlow.convectionDensity ψ f p := by
    simp only [stressDensity, ShearFlow.convectionDensity, e, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rwa [hsub, e, ← pow_two] at h

/-- The nonlinear terms of two smooth fields that agree outside the layer differ by at most `O(δ²) ‖∇v‖²`. -/
theorem abs_convection_sub_le {D : Domain} (hper : D.IsPeriodic) {φ ψ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hin : ∀ p ∈ D.cell, D.wallSq (D.wallCoord p) < 1 - δ → gradient φ p = gradient ψ p)
    (hbd : ∀ p ∈ D.cell, ‖gradient φ p - gradient ψ p‖ ≤ C) {v : Pair D} (hv : v ∈ spaceV D) :
    |convection D φ v.fst - convection D ψ v.fst| ≤ 36 * C * δ ^ 2 * ‖v.snd‖ ^ 2 := by
  have hfst : Continuous fun w : Pair D => w.fst := (WithLp.fstL 2 ℝ (L2Vec D) (L2Mat D)).continuous
  have hsnd : Continuous fun w : Pair D => w.snd := (WithLp.sndL 2 ℝ (L2Vec D) (L2Mat D)).continuous
  refine spaceV_induction (P := fun v => |convection D φ v.fst - convection D ψ v.fst| ≤ 36 * C * δ ^ 2 * ‖v.snd‖ ^ 2) ?_
    (fun w η hη h₁ h₂ => ?_) hv
  · exact isClosed_le (((continuous_convection_of_smooth hper hφ).comp hfst).sub ((continuous_convection_of_smooth hper hψ).comp hfst)).abs
      (continuous_const.mul (hsnd.norm.pow 2))
  rw [convection, convection, ← integral_sub (integrable_convectionDensity_of_smooth hper hφ _)
    (integrable_convectionDensity_of_smooth hper hψ _)]
  have hpoint : ∀ᵐ p ∂D.boxMeasure, ‖ShearFlow.convectionDensity φ (w.fst p) p - ShearFlow.convectionDensity ψ (w.fst p) p‖ₑ
      ≤ (D.layer δ).indicator (fun p => ENNReal.ofReal (9 * C) * ‖η p‖ₑ ^ 2) p := by
    filter_upwards [D.ae_mem_cell, h₁] with p hp h₁
    have h := abs_convectionDensity_sub_le hφ hψ (w.fst p) p
    rw [h₁] at h ⊢
    by_cases hl : p ∈ D.layer δ
    · rw [indicator_of_mem hl, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (h.trans ?_)
      gcongr
      exact hbd p hp
    · rw [hin p hp (not_le.1 fun h => hl ⟨hp, h⟩), sub_self, norm_zero, mul_zero, zero_mul] at h
      rw [abs_nonpos_iff.1 h, enorm_zero]
      exact zero_le
  have hlayer := D.measurableSet_layer δ
  have hrestrict : D.boxMeasure.restrict (D.layer δ) = volume.restrict (D.layer δ) := by
    rw [Domain.boxMeasure, Measure.restrict_restrict hlayer, inter_eq_left.2 fun p hp => hp.1]
  have htotal : ‖∫ p, (ShearFlow.convectionDensity φ (w.fst p) p - ShearFlow.convectionDensity ψ (w.fst p) p) ∂D.boxMeasure‖ₑ
      ≤ ENNReal.ofReal (9 * C) * (4 * ENNReal.ofReal δ ^ 2 * ‖w.snd‖ₑ ^ 2) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae hpoint).trans ?_)
    rw [lintegral_indicator hlayer, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hrestrict]
    gcongr
    exact lintegral_layer_le D hper hδ hδ' hη h₂
  have hright : ENNReal.ofReal (9 * C) * (4 * ENNReal.ofReal δ ^ 2 * ‖w.snd‖ₑ ^ 2) = ENNReal.ofReal (36 * C * δ ^ 2 * ‖w.snd‖ ^ 2) := by
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    rw [← ofReal_norm, h4, ← ENNReal.ofReal_pow hδ.le, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hright, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity), Real.norm_eq_abs] at htotal
  exact htotal

/-! ## Approximation by test fields -/

/-- The pair of such a field is a limit of pairs of test fields, and the nonlinear terms converge. -/
theorem NearWallField.exists_close {D : Domain} (hper : D.IsPeriodic) {ψ : Point → Vec} (h : NearWallField D ψ) {w : Pair D}
    (h₁ : w.fst =ᵐ[D.boxMeasure] ψ) (h₂ : w.snd =ᵐ[D.boxMeasure] gradient ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ testPairs D, ‖u - w‖ ≤ ε ∧ ∀ v ∈ spaceV D, |convPair D u v.fst - convPair D w v.fst| ≤ ε * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, happ⟩ := h.approx
  have hvol : Tendsto (fun δ => 2 * C ^ 2 * volume.real (D.layer δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_volume_layer hper).const_mul (2 * C ^ 2)
  have hsq : Tendsto (fun δ : ℝ => 36 * C * δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun δ : ℝ => 36 * C * δ ^ 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, k₁, k₂⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).and
    ((hvol.eventually_le_const (pow_pos hε 2)).and (hsq.eventually_le_const hε))).exists
  obtain ⟨φ, hφ, hin, hbd⟩ := happ δ hδ
  obtain ⟨u, hu, l₁, l₂⟩ := hφ.exists_pair hper
  refine ⟨u, hu, ?_, fun v hv => ?_⟩
  · have m₁ := norm_sub_sq_le hper l₁ h₁ hC (fun p hp hh => (hin p hp hh).1) fun p hp => (hbd p hp).1
    have m₂ := norm_sub_sq_le hper l₂ h₂ hC (fun p hp hh => (hin p hp hh).2) fun p hp => (hbd p hp).2
    have hnorm : ‖u - w‖ ^ 2 = ‖u.fst - w.fst‖ ^ 2 + ‖u.snd - w.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 (u - w)
    exact le_of_sq_le_sq (by linarith) hε.le
  · rw [convPair_eq l₂, convPair_eq h₂]
    refine (abs_convection_sub_le hper hφ.smooth h.smooth hC hδ.1 hδ.2.le (fun p hp hh => (hin p hp hh).2)
      (fun p hp => (hbd p hp).2) hv).trans ?_
    have hsnd : ‖v.snd‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      linarith [sq_nonneg ‖v.fst‖]
    exact mul_le_mul k₂ hsnd (sq_nonneg _) hε.le

/-! ## The larger space of test fields -/

/-- The fields of `V` that are given by such smooth fields. -/
def nearV (D : Domain) (hper : D.IsPeriodic) : Submodule ℝ (spaceV D) where
  carrier := {w | ∃ ψ, NearWallField D ψ ∧ (w : Pair D).fst =ᵐ[D.boxMeasure] ψ ∧ (w : Pair D).snd =ᵐ[D.boxMeasure] gradient ψ}
  zero_mem' := by
    refine ⟨0, IsTestField.nearWallField (IsTestField.zero D), ?_, ?_⟩
    · exact Lp.coeFn_zero _ _ _
    · rw [gradient_zero]
      exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro w₁ w₂ ⟨φ, hφ, h₁, h₂⟩ ⟨ψ, hψ, h₃, h₄⟩
    refine ⟨φ + ψ, hφ.add hψ, ?_, ?_⟩
    · exact (Lp.coeFn_add _ _).trans (h₁.add h₃)
    · rw [gradient_add hφ.smooth hψ.smooth]
      exact (Lp.coeFn_add _ _).trans (h₂.add h₄)
  smul_mem' := by
    rintro c w ⟨φ, hφ, h₁, h₂⟩
    refine ⟨c • φ, hφ.smul c, ?_, ?_⟩
    · exact (Lp.coeFn_smul _ _).trans (h₁.const_smul c)
    · rw [gradient_smul hφ.smooth]
      exact (Lp.coeFn_smul _ _).trans (h₂.const_smul c)

theorem mem_nearV {D : Domain} {hper : D.IsPeriodic} {w : spaceV D} : w ∈ nearV D hper ↔ ∃ ψ, NearWallField D ψ ∧
    (w : Pair D).fst =ᵐ[D.boxMeasure] ψ ∧ (w : Pair D).snd =ᵐ[D.boxMeasure] gradient ψ := Iff.rfl

theorem NearWallField.exists_mem {D : Domain} (hD : D.PosPeriods) (hper : D.IsPeriodic) {ψ : Point → Vec} (h : NearWallField D ψ) :
    ∃ w ∈ nearV D hper, (w : Pair D).fst =ᵐ[D.boxMeasure] ψ ∧ (w : Pair D).snd =ᵐ[D.boxMeasure] gradient ψ := by
  have m₁ : MemLp ψ 2 D.boxMeasure := memLp_of_continuous hper h.smooth.continuous
  have m₂ : MemLp (gradient ψ) 2 D.boxMeasure := memLp_of_continuous hper (continuous_gradient h.smooth)
  let w : Pair D := WithLp.toLp 2 (m₁.toLp ψ, m₂.toLp (gradient ψ))
  have h₁ : w.fst =ᵐ[D.boxMeasure] ψ := m₁.coeFn_toLp
  have h₂ : w.snd =ᵐ[D.boxMeasure] gradient ψ := m₂.coeFn_toLp
  have hw : w ∈ spaceV D := by
    refine (isClosed_spaceV D).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨u, hu, hclose, -⟩ := h.exists_close hper h₁ h₂ (half_pos hε)
    refine ⟨u, testPairs_le_spaceV D hu, ?_⟩
    rw [dist_comm, dist_eq_norm]
    linarith
  exact ⟨⟨w, hw⟩, ⟨ψ, h, h₁, h₂⟩, h₁, h₂⟩

theorem testV_le_nearV (D : Domain) (hper : D.IsPeriodic) : testV D ≤ nearV D hper := by
  rintro w ⟨φ, hφ, h₁, h₂⟩
  exact ⟨φ, IsTestField.nearWallField hφ, h₁, h₂⟩

theorem near_of_mem (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) {w : spaceV F.domain}
    (hw : w ∈ nearV F.domain hper) : (F.system hF hper).Near w := by
  obtain ⟨ψ, hψ, h₁, h₂⟩ := hw
  refine ⟨?_, ?_, fun ε hε => ?_⟩
  · exact ((continuous_convection_of_smooth hper hψ.smooth).comp continuous_subtype_val).congr fun h => (convPair_eq h₂ h).symm
  · obtain ⟨C, hC⟩ := exists_convection_bound_of_smooth hper hψ.smooth
    exact ⟨C, fun h => (congrArg abs (convPair_eq h₂ h)).trans_le (hC h)⟩
  · obtain ⟨u, hu, hclose, hconv⟩ := hψ.exists_close hper h₁ h₂ hε
    exact ⟨⟨u, testPairs_le_spaceV _ hu⟩, hu, hclose, fun v => hconv v v.2⟩

/-- The flow with these test fields. -/
noncomputable def systemX (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) :
    Abstract.EnergySystem (spaceH F.domain) (spaceV F.domain) :=
  (F.system hF hper).extend (nearV F.domain hper) (testV_le_nearV F.domain hper) fun _ h => near_of_mem F hF hper h

end ShearStability.Tube
