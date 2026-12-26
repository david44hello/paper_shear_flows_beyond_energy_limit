-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Smooth
public import ShearStability.Near.MeanIntegral

/-!
# Orthogonal projections on the spaces of test fields
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {X Z : ℝ}

private theorem continuous_coord {ι : Type} [Fintype ι] {f : Point → EuclideanSpace ℝ ι}
    (hf : Continuous f) (i : ι) : Continuous (fun p => f p i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hf

private theorem l2_inner_components {ι : Type} [Fintype ι]
    {u v : Lp (EuclideanSpace ℝ ι) 2 (D X Z).boxMeasure}
    {f g : Point → EuclideanSpace ℝ ι}
    (hu : u =ᵐ[(D X Z).boxMeasure] f) (hv : v =ᵐ[(D X Z).boxMeasure] g)
    (hf : Continuous f) (hg : Continuous g) :
    inner ℝ u v = ∑ i, ∫ p, f p i * g p i ∂(D X Z).boxMeasure := by
  have hper : (D X Z).IsPeriodic := trivial
  haveI : IsFiniteMeasure (D X Z).boxMeasure := isFiniteMeasure_boxMeasure hper
  have hint (i : ι) : Integrable (fun p => f p i * g p i) (D X Z).boxMeasure :=
    (memLp_of_continuous hper ((continuous_coord hf i).mul (continuous_coord hg i))).integrable
      one_le_two
  rw [L2.inner_def]
  calc
    _ = ∫ p, ∑ i, f p i * g p i ∂(D X Z).boxMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hu, hv] with p hp hq
      rw [hp, hq, inner_eq_sum_mul]
    _ = _ := integral_finsetSum Finset.univ (f := fun i p => f p i * g p i)
      fun i _ => hint i

private theorem pairing_of_components {v w a b : Grad X Z} {f g F G : Point → Vec}
    (hv : Rep v f) (hw : Rep w g) (ha : Rep a F) (hb : Rep b G)
    (hval : ∀ i, (∫ p, F p i * g p i ∂(D X Z).boxMeasure) =
      ∫ p, f p i * G p i ∂(D X Z).boxMeasure)
    (hgrad : ∀ j i, (∫ p, gradient F p (j, i) * gradient g p (j, i) ∂(D X Z).boxMeasure) =
      ∫ p, gradient f p (j, i) * gradient G p (j, i) ∂(D X Z).boxMeasure) :
    inner ℝ a w = inner ℝ v b ∧
    inner ℝ (embVH (D X Z) a) (embVH (D X Z) w) = inner ℝ (embVH (D X Z) v) (embVH (D X Z) b) := by
  have hfst : inner ℝ (a : Pair (D X Z)).fst (w : Pair (D X Z)).fst =
      inner ℝ (v : Pair (D X Z)).fst (b : Pair (D X Z)).fst := by
    rw [l2_inner_components ha.2.1 hw.2.1 ha.1.smooth.continuous hw.1.smooth.continuous,
      l2_inner_components hv.2.1 hb.2.1 hv.1.smooth.continuous hb.1.smooth.continuous]
    exact Finset.sum_congr rfl fun i _ => hval i
  have hsnd : inner ℝ (a : Pair (D X Z)).snd (w : Pair (D X Z)).snd =
      inner ℝ (v : Pair (D X Z)).snd (b : Pair (D X Z)).snd := by
    rw [l2_inner_components ha.2.2 hw.2.2 (continuous_gradient ha.1.smooth)
        (continuous_gradient hw.1.smooth),
      l2_inner_components hv.2.2 hb.2.2 (continuous_gradient hv.1.smooth)
        (continuous_gradient hb.1.smooth)]
    refine Finset.sum_congr rfl ?_
    rintro ⟨j, i⟩ _
    exact hgrad j i
  have hpair := congrArg₂ (fun x y : ℝ => x + y) hfst hsnd
  exact ⟨hpair, hfst⟩

private theorem avg_value_pairing (hX : 0 < X) {f g : Point → Vec}
    (hf : IsTestField (D X Z) f) (hg : IsTestField (D X Z) g) (i : Fin 3) :
    (∫ p, avg X f p i * g p i ∂(D X Z).boxMeasure) =
      ∫ p, f p i * avg X g p i ∂(D X Z).boxMeasure :=
  meanX_symm hX Z (continuous_coord hf.smooth.continuous i)
    (continuous_coord hg.smooth.continuous i)

private theorem avg_gradient_pairing (hX : 0 < X) {f g : Point → Vec}
    (hf : IsTestField (D X Z) f) (hg : IsTestField (D X Z) g) (j i : Fin 3) :
    (∫ p, gradient (avg X f) p (j, i) * gradient g p (j, i) ∂(D X Z).boxMeasure) =
      ∫ p, gradient f p (j, i) * gradient (avg X g) p (j, i) ∂(D X Z).boxMeasure := by
  simp only [grad_avg hX hf.smooth hf.repeats.1, grad_avg hX hg.smooth hg.repeats.1]
  exact meanX_symm hX Z (continuous_coord (continuous_gradient hf.smooth) (j, i))
    (continuous_coord (continuous_gradient hg.smooth) (j, i))

/-- The orthogonality identities for test pairs in the two Hilbert spaces. -/
theorem avg_pairing (hX : 0 < X) {v w a b : Grad X Z} {f g : Point → Vec}
    (hv : Rep v f) (hw : Rep w g) (ha : Rep a (avg X f)) (hb : Rep b (avg X g)) :
    inner ℝ a w = inner ℝ v b ∧
    inner ℝ (embVH (D X Z) a) (embVH (D X Z) w) = inner ℝ (embVH (D X Z) v) (embVH (D X Z) b) := by
  exact pairing_of_components hv hw ha hb (avg_value_pairing hX hv.1 hw.1)
    (avg_gradient_pairing hX hv.1 hw.1)

theorem component_pairing (hX : 0 < X) {v w a b : Grad X Z} {f g : Point → Vec}
    (hv : Rep v f) (hw : Rep w g) (ha : Rep a (first (avg X f))) (hb : Rep b (first (avg X g))) :
    inner ℝ a w = inner ℝ v b ∧
    inner ℝ (embVH (D X Z) a) (embVH (D X Z) w) = inner ℝ (embVH (D X Z) v) (embVH (D X Z) b) := by
  refine pairing_of_components hv hw ha hb ?_ ?_
  · intro i
    simp only [first, PiLp.toLp_apply]
    by_cases hi : i = 0
    · subst i
      simpa using avg_value_pairing hX hv.1 hw.1 0
    · simp [hi]
  · intro j i
    simp only [grad_first (avg_smooth X hv.1.smooth), grad_first (avg_smooth X hw.1.smooth)]
    by_cases hi : i = 0
    · subst i
      simpa using avg_gradient_pairing hX hv.1 hw.1 j 0
    · simp [hi]

end ShearStability.Near

end
