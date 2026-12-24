-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

/-!
# Weakly measurable functions with values in a separable Hilbert space are strongly measurable
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology

/-- An orthonormal family in a separable space is countable. -/
theorem countable_of_orthonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] {ι : Type*} {b : ι → H} (hb : Orthonormal ℝ b) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 2)) (fun i j hij => ?_)
    (fun i => Metric.isOpen_ball) fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩
  refine Metric.ball_disjoint_ball ?_
  have hsq : ‖b i - b j‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, hb.1 i, hb.1 j, hb.2 hij]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (b i - b j)]

/-- The case of Pettis' theorem that is needed here. -/
theorem aestronglyMeasurable_of_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → H}
    (h : ∀ g : H, AEStronglyMeasurable (fun t => inner ℝ (u t) g) μ) : AEStronglyMeasurable u μ := by
  obtain ⟨S, b, -⟩ := exists_hilbertBasis ℝ H
  have : Countable S := countable_of_orthonormal b.orthonormal
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset S))
    (f := fun A t => ∑ i ∈ A, inner ℝ (u t) (b i) • b i) (fun A => ?_) (Eventually.of_forall fun t => ?_)
  · exact Finset.aestronglyMeasurable_fun_sum A fun i _ => (h (b i)).smul_const (b i)
  · have hsum := b.hasSum_repr (u t)
    simp only [b.repr_apply_apply, real_inner_comm] at hsum
    exact hsum

/-- A weakly continuous function on an interval of times is strongly measurable. -/
theorem aestronglyMeasurable_of_weaklyContinuousOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {u : ℝ → H}
    (h : ∀ g : H, ContinuousOn (fun t => inner ℝ (u t) g) (Ici 0)) (T : ℝ) :
    AEStronglyMeasurable u (volume.restrict (Ioc 0 T)) :=
  aestronglyMeasurable_of_inner fun g =>
    ((h g).mono fun _ hr => hr.1.le).aestronglyMeasurable measurableSet_Ioc

end ShearStability
