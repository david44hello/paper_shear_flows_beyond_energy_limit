-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Basic

/-!
# Integration against functions independent of the streamwise coordinate
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {X Z : ℝ}

theorem meanX_cont (X : ℝ) {f : Point → ℝ} (hf : Continuous f) : Continuous (meanX X f) := by
  have hc : Continuous (fun p : Point => ∫ x in Icc (0 : ℝ) X, f (x, p.2)) :=
    continuous_parametric_integral_of_continuous
      (f := fun (p : Point) (x : ℝ) => f (x, p.2)) (by fun_prop) isCompact_Icc
  have ho : Continuous (fun p : Point => ∫ x in Ioo (0 : ℝ) X, f (x, p.2)) :=
    hc.congr fun _ => integral_Icc_eq_integral_Ioo
  exact (continuous_const (y := X⁻¹)).mul ho

/-- The integral in x can be taken first. -/
theorem meanX_pair (hX : 0 < X) (Z : ℝ) {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hgx : ∀ p : Point, g p = g (0, p.2)) :
    (∫ p, meanX X f p * g p ∂(D X Z).boxMeasure) = ∫ p, f p * g p ∂(D X Z).boxMeasure := by
  have hint (u : Point → ℝ) (hu : Continuous u) : Integrable u (D X Z).boxMeasure := by
    obtain ⟨K, hK, hsub⟩ := (D X Z).exists_isCompact_cell_subset trivial
    exact (hu.continuousOn.integrableOn_compact (μ := volume) hK).mono_set hsub
  have h₁ := hint (fun p => meanX X f p * g p) ((meanX_cont X hf).mul hg)
  have h₂ := hint (fun p => f p * g p) (hf.mul hg)
  unfold D at h₁ h₂ ⊢
  rw [Channel.boxMeasure_eq] at h₁ h₂ ⊢
  rw [integral_prod_symm _ h₁, integral_prod_symm _ h₂]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have hgq (x : ℝ) : g (x, q) = g (0, q) := hgx (x, q)
  simp only [meanX, hgq]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hX.le, sub_zero, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel_left₀ hX.ne', integral_mul_const]

theorem meanX_fixed (hX : 0 < X) {f : Point → ℝ} (hf : ∀ p : Point, f p = f (0, p.2)) :
    meanX X f = f := by
  funext p
  have heq : (fun x : ℝ => f (x, p.2)) = fun _ => f (0, p.2) :=
    funext fun x => hf (x, p.2)
  rw [meanX, heq, setIntegral_const, Real.volume_real_Ioo_of_le hX.le, sub_zero,
    smul_eq_mul, inv_mul_cancel_left₀ hX.ne']
  exact (hf p).symm

theorem meanX_symm (hX : 0 < X) (Z : ℝ) {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ p, meanX X f p * g p ∂(D X Z).boxMeasure) = ∫ p, f p * meanX X g p ∂(D X Z).boxMeasure := by
  calc
    _ = ∫ p, g p * meanX X f p ∂(D X Z).boxMeasure :=
      integral_congr_ae (ae_of_all _ fun p => mul_comm (meanX X f p) (g p))
    _ = ∫ p, meanX X g p * meanX X f p ∂(D X Z).boxMeasure :=
      (meanX_pair hX Z hg (meanX_cont X hf) (fun _ => rfl)).symm
    _ = ∫ p, meanX X f p * meanX X g p ∂(D X Z).boxMeasure :=
      integral_congr_ae (ae_of_all _ fun p => mul_comm (meanX X g p) (meanX X f p))
    _ = _ := meanX_pair hX Z hf (meanX_cont X hg) (fun _ => rfl)

end ShearStability.Near

end
