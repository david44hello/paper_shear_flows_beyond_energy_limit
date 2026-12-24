-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Tactic

/-!
# Bounded bilinear densities define bounded bilinear forms on `L²`
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology

/-- A bilinear density `b p e f` with `|b p e f| ≤ C ‖e‖ ‖f‖`, measurable along `L²` functions. -/
structure IsBilinearDensity {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (μ : Measure α) (b : α → E → F → ℝ) (C : ℝ) : Prop where
  add_left : ∀ p e e' f, b p (e + e') f = b p e f + b p e' f
  smul_left : ∀ p (c : ℝ) e f, b p (c • e) f = c * b p e f
  add_right : ∀ p e f f', b p e (f + f') = b p e f + b p e f'
  smul_right : ∀ p (c : ℝ) e f, b p e (c • f) = c * b p e f
  bound : ∀ᵐ p ∂μ, ∀ e f, |b p e f| ≤ C * (‖e‖ * ‖f‖)
  measurable : ∀ (f : Lp E 2 μ) (g : Lp F 2 μ), AEStronglyMeasurable (fun p => b p (f p) (g p)) μ

namespace IsBilinearDensity

variable {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure α} {b : α → E → F → ℝ} {C : ℝ}

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
theorem integrable_norm_mul_norm (f : Lp E 2 μ) (g : Lp F 2 μ) : Integrable (fun p => ‖f p‖ * ‖g p‖) μ :=
  (Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
theorem integral_norm_mul_norm_le (f : Lp E 2 μ) (g : Lp F 2 μ) : ∫ p, ‖f p‖ * ‖g p‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  set f' : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp _ with hf'
  set g' : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp _ with hg'
  have hnf : ‖f'‖ = ‖f‖ := by
    rw [hf', Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f), Lp.norm_def]
  have hng : ‖g'‖ = ‖g‖ := by
    rw [hg', Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable g), Lp.norm_def]
  have hinner : ∫ p, ‖f p‖ * ‖g p‖ ∂μ = inner ℝ f' g' := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with p hp hq
    rw [hf', hg', hp, hq]
    simp [mul_comm]
  rw [hinner, ← hnf, ← hng]
  exact real_inner_le_norm f' g'

theorem integrable (hb : IsBilinearDensity μ b C) (f : Lp E 2 μ) (g : Lp F 2 μ) :
    Integrable (fun p => b p (f p) (g p)) μ := by
  refine ((integrable_norm_mul_norm f g).const_mul C).mono' (hb.measurable f g) ?_
  filter_upwards [hb.bound] with p hp using hp _ _

theorem abs_integral_le (hb : IsBilinearDensity μ b C) (hC : 0 ≤ C) (f : Lp E 2 μ) (g : Lp F 2 μ) :
    |∫ p, b p (f p) (g p) ∂μ| ≤ C * ‖f‖ * ‖g‖ := by
  calc |∫ p, b p (f p) (g p) ∂μ| ≤ ∫ p, |b p (f p) (g p)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ p, C * (‖f p‖ * ‖g p‖) ∂μ := by
      refine integral_mono_ae (hb.integrable f g).abs ((integrable_norm_mul_norm f g).const_mul C) ?_
      filter_upwards [hb.bound] with p hp using hp _ _
    _ ≤ C * ‖f‖ * ‖g‖ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le f g) hC

/-- A bounded bilinear density defines a bounded bilinear form. -/
theorem exists_form (hb : IsBilinearDensity μ b C) (hC : 0 ≤ C) :
    ∃ B : Lp E 2 μ →L[ℝ] Lp F 2 μ →L[ℝ] ℝ, ∀ f g, B f g = ∫ p, b p (f p) (g p) ∂μ := by
  refine ⟨(LinearMap.mk₂ ℝ (fun f g => ∫ p, b p (f p) (g p) ∂μ) ?_ ?_ ?_ ?_).mkContinuous₂ C ?_, fun f g => rfl⟩
  · intro f f' g
    rw [← integral_add (hb.integrable f g) (hb.integrable f' g)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f f'] with p hp
    rw [hp, Pi.add_apply, hb.add_left]
  · intro c f g
    rw [smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with p hp
    rw [hp, Pi.smul_apply, hb.smul_left]
  · intro f g g'
    rw [← integral_add (hb.integrable f g) (hb.integrable f g')]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add g g'] with p hp
    rw [hp, Pi.add_apply, hb.add_right]
  · intro c f g
    rw [smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c g] with p hp
    rw [hp, Pi.smul_apply, hb.smul_right]
  · intro f g
    exact hb.abs_integral_le hC f g

end IsBilinearDensity

end ShearStability
