-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

/-!
# The cut-off `χ((1 - y²)/δ)` and the limit `δ → 0`

A profile that vanishes at the walls like `1 - y²` or `(1 - y²)²`, times the cut-off, has derivatives that are linear in the three
weights `χ(r)`, `r χ'(r)`, `r² χ''(r)` with `r = (1 - y²)/δ`. The weights are bounded, and they are `1, 0, 0` for `r > 1`. So all
integrals converge as `δ → 0`, by dominated convergence.
-/

@[expose] public section

namespace ShearStability.Roll

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The cut-off as a function of `r = (1 - y²)/δ`: zero for `r ≤ 1/2`, one for `r ≥ 1`. -/
noncomputable def ramp (r : ℝ) : ℝ := Real.smoothTransition (2 * r - 1)

theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_deriv_ramp : ContDiff ℝ ∞ (deriv ramp) := (contDiff_infty_iff_deriv.1 contDiff_ramp).2

theorem continuous_deriv_deriv_ramp : Continuous (deriv (deriv ramp)) :=
  (contDiff_infty_iff_deriv.1 contDiff_deriv_ramp).2.continuous

theorem hasDerivAt_ramp (r : ℝ) : HasDerivAt ramp (deriv ramp r) r :=
  (contDiff_ramp.differentiable (by simp) r).hasDerivAt

theorem hasDerivAt_deriv_ramp (r : ℝ) : HasDerivAt (deriv ramp) (deriv (deriv ramp) r) r :=
  (contDiff_deriv_ramp.differentiable (by simp) r).hasDerivAt

theorem ramp_eq_zero {r : ℝ} (hr : r ≤ 1 / 2) : ramp r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem ramp_eq_one {r : ℝ} (hr : 1 ≤ r) : ramp r = 1 := Real.smoothTransition.one_of_one_le (by linarith)

theorem deriv_ramp_eq_zero {r : ℝ} (hr : 1 < r) : deriv ramp r = 0 := by
  have hev : ramp =ᶠ[𝓝 r] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using ramp_eq_one (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const]

theorem deriv_deriv_ramp_eq_zero {r : ℝ} (hr : 1 < r) : deriv (deriv ramp) r = 0 := by
  have hev : deriv ramp =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using deriv_ramp_eq_zero hs
  rw [hev.deriv_eq, deriv_const]

/-- The weights `χ(r)`, `r χ'(r)`, `r² χ''(r)`. -/
noncomputable def weights (r : ℝ) : ℝ × ℝ × ℝ := (ramp r, r * deriv ramp r, r ^ 2 * deriv (deriv ramp) r)

theorem continuous_weights : Continuous weights :=
  contDiff_ramp.continuous.prodMk ((continuous_id.mul contDiff_deriv_ramp.continuous).prodMk
    ((continuous_id.pow 2).mul continuous_deriv_deriv_ramp))

theorem weights_eq {r : ℝ} (hr : 1 < r) : weights r = (1, 0, 0) := by
  rw [weights, ramp_eq_one hr.le, deriv_ramp_eq_zero hr, deriv_deriv_ramp_eq_zero hr, mul_zero, mul_zero]

theorem exists_isCompact_weights : ∃ S : Set (ℝ × ℝ × ℝ), IsCompact S ∧ ∀ r, 0 ≤ r → weights r ∈ S := by
  refine ⟨weights '' Icc 0 1 ∪ {(1, 0, 0)}, (isCompact_Icc.image continuous_weights).union isCompact_singleton,
    fun r hr => ?_⟩
  rcases le_or_gt r 1 with h | h
  · exact Or.inl ⟨r, ⟨hr, h⟩, rfl⟩
  · exact Or.inr (weights_eq h)

/-- The integral of an expression in the weights converges as the layer shrinks. -/
theorem tendsto_integral_weights {Φ : ℝ × ℝ × ℝ × ℝ → ℝ} (hΦ : Continuous Φ) :
    Tendsto (fun δ : ℝ => ∫ y in (-1 : ℝ)..1, Φ (y, weights ((1 - y ^ 2) / δ))) (𝓝[>] 0)
      (𝓝 (∫ y in (-1 : ℝ)..1, Φ (y, 1, 0, 0))) := by
  obtain ⟨S, hS, hmem⟩ := exists_isCompact_weights
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hS).exists_bound_of_continuousOn hΦ.continuousOn
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ (by simp) ?_
  · refine Eventually.of_forall fun δ => Continuous.aestronglyMeasurable ?_
    exact hΦ.comp (continuous_id.prodMk (continuous_weights.comp (by fun_prop)))
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    refine ae_of_all _ fun y hy => ?_
    rw [uIoc_of_le (by norm_num)] at hy
    refine hC _ ⟨Ioc_subset_Icc_self hy, hmem _ (div_nonneg ?_ (le_of_lt hδ))⟩
    nlinarith [hy.1, hy.2]
  · have hne : ∀ᵐ y : ℝ, y ≠ 1 := by simp [ae_iff]
    filter_upwards [hne] with y hy1 hy
    rw [uIoc_of_le (by norm_num)] at hy
    have hlt : y < 1 := lt_of_le_of_ne hy.2 hy1
    have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hpos)] with δ hδ hδ'
    have h1 : 1 < (1 - y ^ 2) / δ := by
      rw [lt_div_iff₀ hδ, one_mul]
      exact hδ'
    rw [weights_eq h1]

/-! ## Profiles with the cut-off -/

theorem hasDerivAt_layer (δ y : ℝ) : HasDerivAt (fun y : ℝ => (1 - y ^ 2) / δ) (-2 * y / δ) y := by
  have h := ((hasDerivAt_pow 2 y).const_sub 1).div_const δ
  refine h.congr_deriv ?_
  norm_num

theorem hasDerivAt_ramp_layer (δ y : ℝ) : HasDerivAt (fun y : ℝ => ramp ((1 - y ^ 2) / δ))
    (deriv ramp ((1 - y ^ 2) / δ) * (-2 * y / δ)) y :=
  (hasDerivAt_ramp _).comp y (hasDerivAt_layer δ y)

theorem hasDerivAt_deriv_ramp_layer (δ y : ℝ) : HasDerivAt (fun y : ℝ => deriv ramp ((1 - y ^ 2) / δ))
    (deriv (deriv ramp) ((1 - y ^ 2) / δ) * (-2 * y / δ)) y :=
  (hasDerivAt_deriv_ramp _).comp y (hasDerivAt_layer δ y)

/-- The first derivative of `(1 - y²) Q(y) χ`. The function `f₁` is the derivative of `(1 - y²) Q(y)`. -/
theorem hasDerivAt_cut {Q : ℝ → ℝ} {f₁ δ y : ℝ} (hf : HasDerivAt (fun y => (1 - y ^ 2) * Q y) f₁ y) :
    HasDerivAt (fun y => (1 - y ^ 2) * Q y * (weights ((1 - y ^ 2) / δ)).1)
      (f₁ * (weights ((1 - y ^ 2) / δ)).1 + -2 * y * Q y * (weights ((1 - y ^ 2) / δ)).2.1) y := by
  refine (hf.mul (hasDerivAt_ramp_layer δ y)).congr_deriv ?_
  simp only [weights]
  ring

/-- The second derivative of `(1 - y²)² P(y) χ`. The derivative of `(1 - y²)² P(y)` is `(1 - y²) W(y)`, the second is `v₂`. -/
theorem hasDerivAt_cut_second {P W : ℝ → ℝ} {p₁ w₁ δ y : ℝ} (hP : HasDerivAt P p₁ y) (hW : HasDerivAt W w₁ y)
    (hPW : W y = -4 * y * P y + (1 - y ^ 2) * p₁) :
    HasDerivAt (fun y => (1 - y ^ 2) * W y * (weights ((1 - y ^ 2) / δ)).1
        + -2 * y * ((1 - y ^ 2) * P y) * (weights ((1 - y ^ 2) / δ)).2.1)
      ((-2 * y * W y + (1 - y ^ 2) * w₁) * (weights ((1 - y ^ 2) / δ)).1
        + (-4 * y * W y - 2 * (1 - y ^ 2) * P y) * (weights ((1 - y ^ 2) / δ)).2.1
        + 4 * y ^ 2 * P y * (weights ((1 - y ^ 2) / δ)).2.2) y := by
  have ht : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * y) y :=
    ((hasDerivAt_pow 2 y).const_sub 1).congr_deriv (by norm_num)
  have hid : HasDerivAt (fun y : ℝ => -2 * y) (-2) y := by simpa using (hasDerivAt_id y).const_mul (-2)
  have h1 := (ht.mul hW).mul (hasDerivAt_ramp_layer δ y)
  have h2 := (hid.mul (ht.mul hP)).mul ((hasDerivAt_layer δ y).mul (hasDerivAt_deriv_ramp_layer δ y))
  refine (h1.add h2).congr_deriv ?_
  simp only [weights, Pi.mul_apply, hPW]
  ring

/-- Near the walls the cut-off is zero. -/
theorem weights_fst_eq_zero {δ y : ℝ} (hδ : 0 < δ) (hy : 1 - δ / 2 ≤ y ^ 2) : (weights ((1 - y ^ 2) / δ)).1 = 0 := by
  refine ramp_eq_zero ?_
  rw [div_le_iff₀ hδ]
  linarith

theorem contDiff_weights_fst (δ : ℝ) : ContDiff ℝ ∞ fun y : ℝ => (weights ((1 - y ^ 2) / δ)).1 :=
  contDiff_ramp.comp (by fun_prop)

end ShearStability.Roll
