-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Frame
public import ShearStability.Near.Temam

/-!
# Testing the equation with an orthogonal projection of the solution
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]

private theorem dual_aestronglyMeasurable {μ : Measure ℝ} {f : ℝ → V →L[ℝ] ℝ}
    (hf : ∀ φ : V, AEStronglyMeasurable (fun r => f r φ) μ) :
    AEStronglyMeasurable f μ := by
  have hm : AEStronglyMeasurable
      (fun r => (InnerProductSpace.toDual ℝ V).symm (f r)) μ := by
    apply ShearStability.aestronglyMeasurable_of_inner
    intro φ
    simp only [InnerProductSpace.toDual_symm_apply]
    exact hf φ
  exact ((InnerProductSpace.toDual ℝ V).continuous.comp_aestronglyMeasurable hm).congr
    (Eventually.of_forall fun r => (InnerProductSpace.toDual ℝ V).apply_symm_apply (f r))

private theorem integrable_dual_apply {μ : Measure ℝ} {f : ℝ → V →L[ℝ] ℝ} {g : ℝ → V}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun r => f r (g r)) μ := by
  have hm : AEStronglyMeasurable (fun r => f r (g r)) μ :=
    (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
      hf.aestronglyMeasurable hg.aestronglyMeasurable
  exact (hf.norm.integrable_mul hg.norm).mono' hm
    (Eventually.of_forall fun r => (f r).le_opNorm (g r))

theorem balance_of_work {B E : EnergySystem H V} (M : Split B)
    (hi : Function.Injective E.emb) (he : E.emb = B.emb) (ht : E.test = B.test)
    (F : V → V →L[ℝ] ℝ) (hf : ∀ φ, Continuous (fun v => F v φ))
    (hbound : ∃ C > (0 : ℝ), ∀ v, ‖F v‖ ≤ C * ‖B.emb v‖ * ‖v‖)
    (heq : ∀ v, ∀ φ ∈ B.test, F v φ = E.conv (M.J φ) (B.emb v)) :
    Balance E M.j M.J (fun v => F v v) := by
  have hproj (v φ : V) : F v (M.J φ) = F v φ := by
    have htest : Set.EqOn (fun ψ => F v (M.J ψ)) (F v) (B.test : Set V) := by
      intro ψ hψ
      change F v (M.J ψ) = F v ψ
      rw [heq v (M.J ψ) (M.jTest ψ hψ), M.jj, heq v ψ hψ]
    exact htest.closure ((F v).continuous.comp M.J.continuous)
      (F v).continuous (B.test_dense φ)
  have hjemb (v : V) : M.j (E.emb v) = E.emb (M.J v) := by
    rw [he, M.jEmb]
  obtain ⟨C, hC, hboundF⟩ := hbound
  have hboth {ν : ℝ} {u : ℝ → H} {w : ℝ → V} (hu : E.IsSolution ν u w)
      {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      IntervalIntegrable (fun r => E.lin ν (w r) (M.J (w r)) + F (w r) (w r)) volume s t ∧
      ‖M.j (u t)‖ ^ 2 - ‖M.j (u s)‖ ^ 2 =
        2 * ∫ r in s..t, E.lin ν (w r) (M.J (w r)) + F (w r) (w r) := by
    have hsub : Ioc s t ⊆ Ioi (0 : ℝ) := by
      intro r hr
      exact lt_of_le_of_lt hs hr.1
    have hlift : ∀ᵐ r ∂volume.restrict (Ioc s t), E.emb (w r) = u r :=
      ae_restrict_of_ae_restrict_of_subset hsub hu.lift
    have hw : MemLp w 2 (volume.restrict (Ioc s t)) :=
      (hu.square_integrable t).mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioc hs le_rfl) le_rfl)
    have hJ : MemLp (fun r => M.J (w r)) 2 (volume.restrict (Ioc s t)) :=
      M.J.comp_memLp' hw
    have hF : MemLp (fun r => F (w r)) 2 (volume.restrict (Ioc s t)) := by
      obtain ⟨K, hK⟩ := hu.bounded t
      refine hw.of_le_mul (c := C * K) ?_ ?_
      · apply dual_aestronglyMeasurable
        intro φ
        exact (hf φ).comp_aestronglyMeasurable hw.aestronglyMeasurable
      · filter_upwards [hlift, ae_restrict_mem measurableSet_Ioc] with r hr hrt
        have hBr : ‖B.emb (w r)‖ ≤ K := by
          rw [← he, hr]
          exact hK r ⟨hs.trans hrt.1.le, hrt.2⟩
        exact (hboundF (w r)).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBr hC.le) (norm_nonneg _))
    let L : V →L[ℝ] V →L[ℝ] ℝ :=
      (E.linCLM ν).bilinearComp (ContinuousLinearMap.id ℝ V) M.J
    let D : ℝ → V →L[ℝ] ℝ := fun r => L (w r) + F (w r)
    have hD : MemLp D 2 (volume.restrict (Ioc s t)) :=
      (L.comp_memLp' hw).add hF
    have hD_apply (r : ℝ) (φ : V) :
        D r φ = E.lin ν (w r) (M.J φ) + F (w r) φ := by
      simp only [D, L, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
        E.linCLM_apply]
    have hpair : (fun r => D r (M.J (w r))) =
        (fun r => E.lin ν (w r) (M.J (w r)) + F (w r) (w r)) := by
      funext r
      rw [hD_apply, M.jj, hproj]
    rw [← hpair]
    constructor
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
        (integrable_dual_apply hD hJ)
    · refine triple_energy E.emb E.emb_dense hi E.emb_compact E.test E.test_dense
        (fun r => M.j (u r)) (fun r => M.J (w r)) D hst ?_ hJ hD ?_
      · filter_upwards [hlift] with r hr
        rw [← hjemb, hr]
      · intro φ hφ a b ha hab hb
        have hφB : φ ∈ B.test := by
          rw [← ht]
          exact hφ
        have hJφ : M.J φ ∈ E.test := by
          rw [ht]
          exact M.jTest φ hφB
        rw [M.jH (u b), M.jH (u a), hjemb,
          hu.equation (M.J φ) hJφ a b (hs.trans ha) hab,
          intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
        apply MeasureTheory.integral_congr_ae
        have hlift' : ∀ᵐ r ∂volume.restrict (Ioc a b), E.emb (w r) = u r :=
          ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc ha hb) hlift
        filter_upwards [hlift'] with r hr
        rw [hD_apply, heq (w r) φ hφB, ← he, hr]
  constructor
  · intro ν u w hu s t hs hst
    exact (hboth hu hs hst).1
  · intro ν u w hu s t hs hst
    exact (hboth hu hs hst).2

end ShearStability.Near

end
