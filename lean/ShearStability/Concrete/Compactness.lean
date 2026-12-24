-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Grid
public import ShearStability.Concrete.Integrals
public import ShearStability.Concrete.SubseqCriterion
public import ShearStability.Concrete.WallField

/-!
# Poincaré's inequality and the compact embedding of `V` in `H`
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-! ## Integrals over the outer box and over the flow region -/

/-- The square of the norm in `L²` as an integral in `ℝ≥0∞`. -/
theorem enorm_sq_eq_lintegral {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    (f : Lp E 2 μ) : ‖f‖ₑ ^ 2 = ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) two_ne_zero (Lp.aestronglyMeasurable f)
  rw [Lp.enorm_def]
  simpa using h

/-- If a density vanishes on `s` outside `t`, its integral over `s` is at most the integral over `t`. -/
theorem setLIntegral_le_of_ae_eq_zero {g : Point → ℝ≥0∞} (hg : Measurable g) {s t : Set Point}
    (h : ∀ᵐ p : Point, p ∈ s → p ∉ t → g p = 0) : ∫⁻ p in s, g p ≤ ∫⁻ p in t, g p := by
  have hsub : s ≤ᵐ[volume] (t ∪ g ⁻¹' {0} : Set Point) := by
    filter_upwards [h] with p hp hs
    by_cases ht : p ∈ t
    · exact Or.inl ht
    · exact Or.inr (hp hs ht)
  calc ∫⁻ p in s, g p ≤ ∫⁻ p in t ∪ g ⁻¹' {0}, g p := lintegral_mono_set' hsub
    _ ≤ (∫⁻ p in t, g p) + ∫⁻ p in g ⁻¹' {0}, g p := lintegral_union_le _ _ _
    _ = ∫⁻ p in t, g p := by
      rw [setLIntegral_eq_zero (hg (measurableSet_singleton 0)) fun p hp => hp, add_zero]

/-- The square integral of the gradient over the outer box is the norm of the second component. -/
theorem lintegral_gradient_le {D : Domain} {B : Set Point} (hB : ∀ᵐ p : Point, p ∈ B → p ∉ D.cell → 1 ≤ D.height p)
    {w : Pair D} {φ : Point → Vec} (hφ : WallField D φ) (hw : w.snd =ᵐ[D.boxMeasure] gradient φ) :
    ∫⁻ p in B, ‖gradient φ p‖ₑ ^ 2 ≤ ‖w.snd‖ₑ ^ 2 := by
  have hcell : ‖w.snd‖ₑ ^ 2 = ∫⁻ p in D.cell, ‖gradient φ p‖ₑ ^ 2 := by
    rw [enorm_sq_eq_lintegral]
    exact lintegral_congr_ae (hw.mono fun p hp => by simp only [hp])
  rw [hcell]
  refine setLIntegral_le_of_ae_eq_zero (derivBound_gradient hφ.smooth).measurable ?_
  filter_upwards [hB] with p hp h₁ h₂
  rw [hφ.gradient_eq_zero (hp h₁ h₂)]
  simp

/-- The norm of the first component is at most the square integral over the outer box. -/
theorem enorm_fst_sq_le {D : Domain} {B : Set Point} (hB : D.cell ⊆ B) {w : Pair D} {φ : Point → Vec}
    (hw : w.fst =ᵐ[D.boxMeasure] φ) : ‖w.fst‖ₑ ^ 2 ≤ ∫⁻ p in B, ‖φ p‖ₑ ^ 2 := by
  rw [enorm_sq_eq_lintegral]
  exact (lintegral_congr_ae (hw.mono fun p hp => by simp only [hp])).trans_le (lintegral_mono_set hB)

/-- Poincaré's inequality on `V`, with a constant that does not depend on the periods. -/
theorem poincare (D : Domain) (hD : D.PosPeriods) (hper : D.IsPeriodic) {w : Pair D} (hw : w ∈ spaceV D) :
    ‖w.fst‖ ≤ 2 * ‖w.snd‖ := by
  borelize Vec
  obtain ⟨L, a, b, -, -, hsub, hwall, hbottom⟩ := D.exists_outer_box hD hper
  refine spaceV_induction (P := fun w => ‖w.fst‖ ≤ 2 * ‖w.snd‖) ?_ (fun w φ hφ h₁ h₂ => ?_) hw
  · exact isClosed_le (WithLp.fstL 2 ℝ (L2Vec D) (L2Mat D)).continuous.norm
      (continuous_const.mul (WithLp.sndL 2 ℝ (L2Vec D) (L2Mat D)).continuous.norm)
  · have h : ‖w.fst‖ₑ ^ 2 ≤ 4 * ‖w.snd‖ₑ ^ 2 := by
      refine (enorm_fst_sq_le hsub h₁).trans ((lintegral_strip_sq_le (derivBound_gradient hφ.smooth) _ _
        fun x z => hφ.eq_zero (hbottom x z)).trans ?_)
      gcongr
      exact lintegral_gradient_le hwall hφ h₂
    have hreal : ‖w.fst‖ ^ 2 ≤ 4 * ‖w.snd‖ ^ 2 := by
      rw [enorm_eq_nnnorm, enorm_eq_nnnorm] at h
      exact_mod_cast h
    exact le_of_sq_le_sq (by rw [mul_pow]; linarith) (by positivity)

/-! ## Compactness -/

/-- The mean values of the first component over a set are continuous linear functionals. -/
noncomputable def meanFunctional (D : Domain) {s : Set Point} (hs : MeasurableSet s) (hfin : D.boxMeasure s ≠ ⊤)
    (i : Fin 3) : Pair D →L[ℝ] ℝ :=
  (innerSL ℝ (indicatorConstLp 2 hs hfin (EuclideanSpace.single i (1 : ℝ)))).comp
    (WithLp.fstL 2 ℝ (L2Vec D) (L2Mat D))

theorem meanFunctional_apply (D : Domain) {s : Set Point} (hs : MeasurableSet s) (hfin : D.boxMeasure s ≠ ⊤)
    (i : Fin 3) (w : Pair D) : meanFunctional D hs hfin i w = (∫ p in s, w.fst p ∂D.boxMeasure) i := by
  change inner ℝ (indicatorConstLp 2 hs hfin (EuclideanSpace.single i (1 : ℝ))) w.fst = _
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ hs hfin, EuclideanSpace.inner_single_left]
  simp

/-- Finitely many mean values and a small multiple of the norm of `V` control the norm of `L²`. -/
theorem exists_finite_functionals (D : Domain) (hD : D.PosPeriods) (hper : D.IsPeriodic) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (ℓ : ι → Pair D →L[ℝ] ℝ) (C : ℝ), ∀ w ∈ spaceV D,
      ‖WithLp.fstL 2 ℝ (L2Vec D) (L2Mat D) w‖ ^ 2 ≤ C * ∑ i, ℓ i w ^ 2 + ε * ‖w‖ ^ 2 := by
  borelize Vec
  obtain ⟨L, a, b, hL, hab, hsub, hwall, -⟩ := D.exists_outer_box hD hper
  lift ε to NNReal using hε.le
  have hδ : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  obtain ⟨N, C, hN, hC, hgrid⟩ := exists_grid_inequality Vec hL hab hδ
  lift C to NNReal using hC
  have hbox : volume (Ioc 0 L ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc a b) ≠ ⊤ :=
    ((measure_mono (Set.prod_mono Ioc_subset_Icc_self
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))).trans_lt (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top).ne
  have hfin : ∀ s, D.boxMeasure s ≠ ⊤ := fun s =>
    ((measure_mono (subset_univ s)).trans_lt ((Measure.restrict_apply_univ _).trans_lt
      ((measure_mono hsub).trans_lt hbox.lt_top))).ne
  have hmeas := measurableSet_gridBox L a b N
  refine ⟨(Fin N × Fin N × Fin N) × Fin 3, inferInstance, fun k => meanFunctional D (hmeas k.1) (hfin _) k.2, C,
    fun w hw => ?_⟩
  refine spaceV_induction (P := fun w => ‖WithLp.fstL 2 ℝ (L2Vec D) (L2Mat D) w‖ ^ 2 ≤
    C * ∑ k : (Fin N × Fin N × Fin N) × Fin 3, meanFunctional D (hmeas k.1) (hfin _) k.2 w ^ 2 + ε * ‖w‖ ^ 2)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun w φ hφ h₁ h₂ => ?_) hw
  have hmean : ∀ n, ∫ p in gridBox L a b N n, φ p = ∫ p in gridBox L a b N n, w.fst p ∂D.boxMeasure := by
    intro n
    have hcongr : ∫ p in gridBox L a b N n, w.fst p ∂D.boxMeasure = ∫ p in gridBox L a b N n, φ p ∂D.boxMeasure :=
      integral_congr_ae (ae_restrict_of_ae h₁)
    rw [hcongr, Domain.boxMeasure, Measure.restrict_restrict (hmeas n)]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (hmeas n).nullMeasurableSet inter_subset_left ?_
    filter_upwards [hwall] with p hp hdiff
    refine hφ.eq_zero (hp ?_ fun hcell => hdiff.2 ⟨hdiff.1, hcell⟩)
    rw [← iUnion_gridBox hL hab hN]
    exact mem_iUnion.2 ⟨n, hdiff.1⟩
  have h : ‖w.fst‖ₑ ^ 2 ≤ C * ∑ n, ‖∫ p in gridBox L a b N n, w.fst p ∂D.boxMeasure‖ₑ ^ 2 + ε * ‖w.snd‖ₑ ^ 2 := by
    have hφgrid := hgrid φ _ (derivBound_gradient hφ.smooth)
    simp_rw [hmean] at hφgrid
    refine (enorm_fst_sq_le hsub h₁).trans (hφgrid.trans ?_)
    gcongr
    exact lintegral_gradient_le hwall hφ h₂
  have hreal : ‖w.fst‖ ^ 2 ≤ C * ∑ n, ‖∫ p in gridBox L a b N n, w.fst p ∂D.boxMeasure‖ ^ 2 + ε * ‖w.snd‖ ^ 2 := by
    simp_rw [enorm_eq_nnnorm] at h
    norm_cast at h
    have hcoe := NNReal.coe_le_coe.2 h
    push_cast at hcoe
    exact hcoe
  have hsum : ∑ k : (Fin N × Fin N × Fin N) × Fin 3, meanFunctional D (hmeas k.1) (hfin _) k.2 w ^ 2 =
      ∑ n, ‖∫ p in gridBox L a b N n, w.fst p ∂D.boxMeasure‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [meanFunctional_apply]
  have hsnd : ‖w.snd‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖w.fst‖]
  rw [hsum]
  change ‖w.fst‖ ^ 2 ≤ _
  exact hreal.trans (by gcongr)

/-- A bounded sequence of `V` has a subsequence that converges in `L²` (Rellich). -/
theorem exists_subseq_tendsto_fst (D : Domain) (hD : D.PosPeriods) (hper : D.IsPeriodic) (w : ℕ → Pair D)
    (hw : ∀ n, w n ∈ spaceV D) (hbound : ∀ n, ‖w n‖ ≤ 1) :
    ∃ (f : L2Vec D) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (fun n => (w (s n)).fst) atTop (𝓝 f) :=
  exists_subseq_of_finite_functionals (WithLp.fstL 2 ℝ (L2Vec D) (L2Mat D)) (spaceV D)
    (fun _ hε => exists_finite_functionals D hD hper hε) w hw hbound

end ShearStability
