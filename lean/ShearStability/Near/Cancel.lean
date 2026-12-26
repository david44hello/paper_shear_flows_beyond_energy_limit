-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Smooth
public import ShearStability.Near.MeanIntegral
public import ShearStability.Existence.Frame

/-!
# Cancellation of the mean transport and mixed stresses
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {X Z : ℝ}

private theorem integrable_cancel_box (X Z : ℝ) {u : Point → ℝ} (hu : Continuous u) :
    Integrable u (D X Z).boxMeasure := by
  have hper : (D X Z).IsPeriodic := trivial
  letI : IsFiniteMeasure (D X Z).boxMeasure := isFiniteMeasure_boxMeasure hper
  exact (memLp_of_continuous hper hu).integrable (by norm_num)

private theorem integrable_self_density {a : Point → Vec} (ha : IsTestField (D X Z) a) :
    Integrable (fun p => ShearFlow.convectionDensity a (a p) p) (D X Z).boxMeasure := by
  apply integrable_cancel_box X Z
  unfold ShearFlow.convectionDensity
  refine continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun i _ => ?_
  exact ((contDiff_component ha.smooth i).continuous.mul
    (contDiff_component ha.smooth l).continuous).mul
      (continuous_partialD (contDiff_component ha.smooth i) l)

private theorem mean_convection_zero (hX : 0 < X) (hZ : 0 < Z) {a : Point → Vec}
    (ha : IsTestField (D X Z) a) (hj : IsTestField (D X Z) (first a))
    (hx : ∀ (p : Point) (i : Fin 3), gradient a p (0, i) = 0) :
    (∫ p, ShearFlow.convectionDensity (first a) (a p) p ∂(D X Z).boxMeasure) = 0 := by
  have hD : (D X Z).PosPeriods := ⟨hX, hZ⟩
  have hper : (D X Z).IsPeriodic := trivial
  have he : a - first a = a + (-1 : ℝ) • first a := by
    rw [neg_one_smul, sub_eq_add_neg]
  have hn := hj.smul (-1 : ℝ)
  have hk : IsTestField (D X Z) (a - first a) := by
    rw [he]
    exact ha.add hn
  have hg : gradient (a - first a) = gradient a - gradient (first a) := by
    rw [he, gradient_add ha.smooth hn.smooth, gradient_smul hj.smooth,
      neg_one_smul, sub_eq_add_neg]
  have hcomp (p : Point) (i : Fin 3) :
      first a p i = if i = 0 then a p 0 else 0 := rfl
  calc
    _ = ∫ p, (ShearFlow.convectionDensity a (a p) p -
        ShearFlow.convectionDensity (a - first a) ((a - first a) p) p)
          ∂(D X Z).boxMeasure := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [ShearFlow.convectionDensity, hg, Pi.sub_apply, PiLp.sub_apply,
        grad_first ha.smooth, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases hl : l = 0
      · subst l
        simp [hx]
      by_cases hi : i = 0
      · subst i
        simp [hcomp, hl]
      simp [hcomp, hl, hi]
    _ = 0 := by
      rw [integral_sub (integrable_self_density ha) (integrable_self_density hk),
        convection_self hD hper ha, convection_self hD hper hk, sub_self]

private theorem weighted_fluctuation (hX : 0 < X) (Z : ℝ) {a b w : Point → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hw : Continuous w)
    (hx : ∀ p : Point, w p = w (0, p.2)) :
    (∫ p, (a p - meanX X a p) * (b p - meanX X b p) * w p ∂(D X Z).boxMeasure) =
      (∫ p, a p * b p * w p ∂(D X Z).boxMeasure) -
        ∫ p, meanX X a p * meanX X b p * w p ∂(D X Z).boxMeasure := by
  let A := meanX X a
  let B := meanX X b
  let μ := (D X Z).boxMeasure
  have hA : Continuous A := meanX_cont X ha
  have hB : Continuous B := meanX_cont X hb
  have hAw : Continuous (fun p => A p * w p) := hA.mul hw
  have hBw : Continuous (fun p => B p * w p) := hB.mul hw
  have e₁ : (∫ p, A p * (B p * w p) ∂μ) = ∫ p, a p * (B p * w p) ∂μ :=
    meanX_pair hX Z ha hBw fun p => congrArg (fun t : ℝ => B p * t) (hx p)
  have e₂ : (∫ p, B p * (A p * w p) ∂μ) = ∫ p, b p * (A p * w p) ∂μ :=
    meanX_pair hX Z hb hAw fun p => congrArg (fun t : ℝ => A p * t) (hx p)
  have i₀ : Integrable (fun p => a p * b p * w p) μ :=
    integrable_cancel_box X Z ((ha.mul hb).mul hw)
  have i₁ : Integrable (fun p => a p * (B p * w p)) μ :=
    integrable_cancel_box X Z (ha.mul hBw)
  have i₂ : Integrable (fun p => b p * (A p * w p)) μ :=
    integrable_cancel_box X Z (hb.mul hAw)
  have i₃ : Integrable (fun p => B p * (A p * w p)) μ :=
    integrable_cancel_box X Z (hB.mul hAw)
  calc
    _ = ∫ p, (a p * b p * w p - a p * (B p * w p) -
        (b p * (A p * w p) - B p * (A p * w p))) ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only [A, B]
      ring
    _ = _ := by
      rw [integral_sub (i₀.sub' i₁) (i₂.sub' i₃), integral_sub i₀ i₁,
        integral_sub i₂ i₃, ← e₁, ← e₂, sub_self, sub_zero]
      simp only [A, B, μ, mul_assoc]

private theorem integral_first_eq_sum (X Z : ℝ) {a u : Point → Vec}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) :
    (∫ p, ShearFlow.convectionDensity (first a) (u p) p ∂(D X Z).boxMeasure) =
      ∑ l : Fin 3, ∫ p, u p 0 * u p l * gradient a p (l, 0) ∂(D X Z).boxMeasure := by
  have hint (l : Fin 3) :
      Integrable (fun p => u p 0 * u p l * gradient a p (l, 0)) (D X Z).boxMeasure :=
    integrable_cancel_box X Z
      (((contDiff_component hu 0).continuous.mul (contDiff_component hu l).continuous).mul
        (continuous_partialD (contDiff_component ha 0) l))
  rw [← integral_finsetSum _ (fun l _ => hint l)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [ShearFlow.convectionDensity, grad_first ha, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem smooth_stress_cancel (hX : 0 < X) (hZ : 0 < Z) {f : Point → Vec}
    (hf : IsTestField (D X Z) f) (ha : IsTestField (D X Z) (avg X f))
    (hj : IsTestField (D X Z) (first (avg X f))) :
    (∫ p, ShearFlow.convectionDensity (first (avg X f)) ((f - avg X f) p) p
      ∂(D X Z).boxMeasure) =
      ∫ p, ShearFlow.convectionDensity (first (avg X f)) (f p) p ∂(D X Z).boxMeasure := by
  have hz := mean_convection_zero hX hZ ha hj (grad_avg_zero X hf.smooth)
  have hd : ContDiff ℝ ∞ (f - avg X f) := hf.smooth.sub ha.smooth
  calc
    _ = (∫ p, ShearFlow.convectionDensity (first (avg X f)) (f p) p ∂(D X Z).boxMeasure) -
        ∫ p, ShearFlow.convectionDensity (first (avg X f)) (avg X f p) p
          ∂(D X Z).boxMeasure := by
      rw [integral_first_eq_sum X Z ha.smooth hd,
        integral_first_eq_sum X Z ha.smooth hf.smooth,
        integral_first_eq_sum X Z ha.smooth ha.smooth, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc : Continuous (fun p => gradient (avg X f) p (l, 0)) :=
        continuous_partialD (contDiff_component ha.smooth 0) l
      have hx : ∀ p : Point,
          gradient (avg X f) p (l, 0) = gradient (avg X f) (0, p.2) (l, 0) := by
        intro p
        exact (grad_avg hX hf.smooth hf.repeats.1 p l 0).trans
          (grad_avg hX hf.smooth hf.repeats.1 (0, p.2) l 0).symm
      simp only [Pi.sub_apply, PiLp.sub_apply]
      exact weighted_fluctuation hX Z (contDiff_component hf.smooth 0).continuous
        (contDiff_component hf.smooth l).continuous hc hx
    _ = _ := by rw [hz, sub_zero]

theorem stress_cancel (hX : 0 < X) (hZ : 0 < Z) (M : Average X Z) (v : Grad X Z) (hv : v ∈ testV (D X Z)) :
    convPair (D X Z) (M.J v) (embVH _ v) =
      convPair (D X Z) (M.J v) (embVH _ (v - M.P v)) := by
  obtain ⟨f, hf⟩ : ∃ f, Rep v f := mem_testV.mp hv
  have ha := M.mean hf
  have hj := M.component hf
  have hsub : ((v - M.P v : Grad X Z) : Pair (D X Z)).fst =ᵐ[(D X Z).boxMeasure]
      f - avg X f :=
    (Lp.coeFn_sub (v : Pair (D X Z)).fst (M.P v : Pair (D X Z)).fst).trans
      (hf.2.1.sub ha.2.1)
  have hconv (w : Grad X Z) (g : Point → Vec)
      (hw : (w : Pair (D X Z)).fst =ᵐ[(D X Z).boxMeasure] g) :
      convPair (D X Z) (M.J v) (embVH _ w) =
        ∫ p, ShearFlow.convectionDensity (first (avg X f)) (g p) p ∂(D X Z).boxMeasure := by
    rw [coe_embVH, convPair_eq hj.2.2]
    unfold convection
    refine integral_congr_ae ?_
    filter_upwards [hw] with p hp
    rw [hp]
  rw [hconv v f hf.2.1, hconv (v - M.P v) (f - avg X f) hsub]
  exact (smooth_stress_cancel hX hZ hf.1 ha.1 hj.1).symm

end ShearStability.Near

end
