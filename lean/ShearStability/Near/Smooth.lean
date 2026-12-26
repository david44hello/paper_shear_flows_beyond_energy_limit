-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Basic
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Smooth averages are admissible test fields
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {X Z : ℝ}

/-- The derivative of the map that replaces the streamwise coordinate by a fixed value. -/
def transverseProj : Point →L[ℝ] Point :=
  (0 : Point →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- Differentiation under the integral over the streamwise coordinate. -/
theorem hasFDerivAt_integralX (X : ℝ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Point → G} (hg : ContDiff ℝ ∞ g) (p : Point) :
    HasFDerivAt (fun q : Point => ∫ x in Ioo (0 : ℝ) X, g (x, q.2))
      (∫ x in Ioo (0 : ℝ) X, (fderiv ℝ g (x, p.2)).comp transverseProj) p := by
  have hc (q : Point) : Continuous fun x : ℝ => g (x, q.2) :=
    hg.continuous.comp (by fun_prop : Continuous fun x : ℝ => (x, q.2))
  have hd : Continuous fun r : Point × ℝ =>
      (fderiv ℝ g (r.2, r.1.2)).comp transverseProj :=
    ((hg.continuous_fderiv (by simp)).comp
      (by fun_prop : Continuous fun r : Point × ℝ => (r.2, r.1.2))).clm_comp continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := X))).exists_bound_of_continuousOn hd.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (μ := volume.restrict (Ioo (0 : ℝ) X))
    (F := fun (q : Point) (x : ℝ) => g (x, q.2))
    (F' := fun (q : Point) (x : ℝ) => (fderiv ℝ g (x, q.2)).comp transverseProj)
    (bound := fun _ => C) (Metric.closedBall_mem_nhds p one_pos)
    (Eventually.of_forall fun q => (hc q).aestronglyMeasurable)
    ?_ ?_ ?_ (integrable_const C) ?_
  · exact ((hc p).integrableOn_Icc (a := 0) (b := X)).mono_set Ioo_subset_Icc_self
  · exact (hd.comp (by fun_prop : Continuous fun x : ℝ => (p, x))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact fun q hq => hC (q, x) ⟨hq, Ioo_subset_Icc_self hx⟩
  · refine Eventually.of_forall fun x q _ => ?_
    have hx : HasFDerivAt (fun r : Point => (x, r.2)) transverseProj q :=
      (hasFDerivAt_const (𝕜 := ℝ) x q).prodMk hasFDerivAt_snd
    exact HasFDerivAt.comp (g := g) (f := fun r : Point => (x, r.2)) q
      (hg.differentiable (by simp) (x, q.2)).hasFDerivAt hx

/-- The integral is differentiable to every finite order. -/
theorem contDiff_integralX_nat (X : ℝ) (n : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : Point → G},
      ContDiff ℝ ∞ g → ContDiff ℝ n (fun q : Point => ∫ x in Ioo (0 : ℝ) X, g (x, q.2)) := by
  induction n with
  | zero =>
    intro G _ _ g hg
    refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun p => ?_)
    exact (hasFDerivAt_integralX X hg p).continuousAt
  | succ n ih =>
    intro G _ _ g hg
    refine contDiff_succ_iff_hasFDerivAt.2
      ⟨_, ?_, fun p => hasFDerivAt_integralX X hg p⟩
    exact ih (g := fun r => (fderiv ℝ g r).comp transverseProj)
      ((hg.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)

theorem avg_smooth (X : ℝ) {f : Point → Vec} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (avg X f) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  have hi : ContDiff ℝ ∞ (fun r => f r i) := (contDiff_piLp 2).1 hf i
  change ContDiff ℝ ∞ (fun p : Point => X⁻¹ * ∫ x in Ioo (0 : ℝ) X, f (x, p.2) i)
  exact contDiff_const.mul (contDiff_infty.2 fun n => contDiff_integralX_nat X n hi)

/-- The derivative of the average only uses the transverse part of the direction. -/
theorem grad_avg_integral (X : ℝ) {f : Point → Vec} (hf : ContDiff ℝ ∞ f)
    (p : Point) (j i : Fin 3) :
    gradient (avg X f) p (j, i) =
      X⁻¹ * ∫ x in Ioo (0 : ℝ) X, fderiv ℝ (fun r => f r i) (x, p.2) (transverseProj (axis j)) := by
  let g : Point → ℝ := fun r => f r i
  have hg : ContDiff ℝ ∞ g := (contDiff_piLp 2).1 hf i
  have hc : Continuous fun x : ℝ => (fderiv ℝ g (x, p.2)).comp transverseProj :=
    ((hg.continuous_fderiv (by simp)).comp
      (by fun_prop : Continuous fun x : ℝ => (x, p.2))).clm_comp continuous_const
  have hint : Integrable (fun x : ℝ => (fderiv ℝ g (x, p.2)).comp transverseProj)
      (volume.restrict (Ioo 0 X)) :=
    (hc.integrableOn_Icc (a := 0) (b := X)).mono_set Ioo_subset_Icc_self
  change fderiv ℝ (fun q : Point => X⁻¹ * ∫ x in Ioo (0 : ℝ) X, g (x, q.2)) p (axis j) = _
  rw [((hasFDerivAt_integralX X hg p).const_mul X⁻¹).fderiv,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact congrArg (fun t : ℝ => X⁻¹ * t) (ContinuousLinearMap.integral_apply hint (axis j))

theorem grad_avg_zero (X : ℝ) {f : Point → Vec} (hf : ContDiff ℝ ∞ f) (p : Point) (i : Fin 3) :
    gradient (avg X f) p (0, i) = 0 := by
  have h0 : transverseProj (axis 0) = 0 := rfl
  rw [grad_avg_integral X hf]
  simp only [h0, map_zero, integral_zero, mul_zero]

theorem grad_avg (hX : 0 < X) {f : Point → Vec} (hf : ContDiff ℝ ∞ f)
    (hper : ∀ p, f (p + (X, 0, 0)) = f p) (p : Point) (j i : Fin 3) :
    gradient (avg X f) p (j, i) = meanX X (fun r => gradient f r (j, i)) p := by
  fin_cases j
  · have hend : f (X, p.2) = f (0, p.2) := by
      have h := hper (0, p.2)
      change f (0 + X, p.2 + 0) = f (0, p.2) at h
      simpa only [zero_add, add_zero] using h
    have hint := integral_line_eq_zero (contDiff_component hf i) 0
      (line := fun x => (x, p.2))
      (fun x => (hasDerivAt_id x).prodMk (hasDerivAt_const x p.2))
      hX.le (congrArg (fun v : Vec => v i) hend)
    change gradient (avg X f) p (0, i) =
      X⁻¹ * ∫ x in Ioo (0 : ℝ) X, partialD 0 (fun r => f r i) (x, p.2)
    rw [grad_avg_zero X hf, hint, mul_zero]
  · exact grad_avg_integral X hf p 1 i
  · exact grad_avg_integral X hf p 2 i

theorem grad_first {f : Point → Vec} (hf : ContDiff ℝ ∞ f) (p : Point) (j i : Fin 3) :
    gradient (first f) p (j, i) = if i = 0 then gradient f p (j, 0) else 0 := by
  change partialD j (fun r => if i = 0 then f r 0 else 0) p =
    if i = 0 then partialD j (fun r => f r 0) p else 0
  by_cases hi : i = 0
  · simp only [if_pos hi]
  · simp only [if_neg hi, partialD_const_zero]

theorem avg_test (hX : 0 < X) {f : Point → Vec} (hf : IsTestField (D X Z) f) :
    IsTestField (D X Z) (avg X f) := by
  refine ⟨avg_smooth X hf.smooth, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, y, z⟩
    change avg X f (x + X, y + 0, z + 0) = avg X f (x, y, z)
    simp only [add_zero, avg, meanX]
  · rintro ⟨x, y, z⟩
    have hz (t : ℝ) : f (t, y, z + Z) = f (t, y, z) := by
      simpa using hf.repeats.2 (t, y, z)
    change avg X f (x + 0, y + 0, z + Z) = avg X f (x, y, z)
    simp only [add_zero, avg, meanX, hz]
  · intro p
    have hint (j : Fin 3) : Integrable (fun x : ℝ => gradient f (x, p.2) (j, j))
        (volume.restrict (Ioo 0 X)) := by
      have hc : Continuous fun x : ℝ => gradient f (x, p.2) (j, j) :=
        (continuous_partialD (contDiff_component hf.smooth j) j).comp
          (by fun_prop : Continuous fun x : ℝ => (x, p.2))
      exact (hc.integrableOn_Icc (a := 0) (b := X)).mono_set Ioo_subset_Icc_self
    have hdiv (q : Point) : ∑ j, gradient f q (j, j) = 0 := hf.divergence_eq_zero q
    rw [divergence_eq_sum_gradient]
    simp only [grad_avg hX hf.smooth hf.repeats.1, meanX]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ => hint j]
    simp only [hdiv, integral_zero, mul_zero]
  · obtain ⟨ρ, hρ, hw⟩ := hf.zero_near_walls
    refine ⟨ρ, hρ, fun p hp => ?_⟩
    have hz (x : ℝ) : f (x, p.2) = 0 := hw (x, p.2) hp
    ext i
    change X⁻¹ * (∫ x in Ioo (0 : ℝ) X, f (x, p.2) i) = 0
    simp only [hz, PiLp.zero_apply, integral_zero, mul_zero]

theorem first_avg_test (hX : 0 < X) {f : Point → Vec} (hf : IsTestField (D X Z) f) :
    IsTestField (D X Z) (first (avg X f)) := by
  have ha := avg_test hX hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (contDiff_piLp 2).2 fun i => ?_
    change ContDiff ℝ ∞ (fun p => if i = 0 then avg X f p 0 else 0)
    by_cases hi : i = 0
    · simp only [if_pos hi]
      exact (contDiff_piLp 2).1 ha.smooth 0
    · simp only [if_neg hi]
      exact contDiff_const
  · exact ⟨fun p => by simp only [first, ha.repeats.1 p],
      fun p => by simp only [first, ha.repeats.2 p]⟩
  · intro p
    rw [divergence_eq_sum_gradient, Fin.sum_univ_three]
    simp [grad_first ha.smooth, grad_avg_zero X hf.smooth]
  · obtain ⟨ρ, hρ, hw⟩ := ha.zero_near_walls
    refine ⟨ρ, hρ, fun p hp => ?_⟩
    ext i
    change (if i = 0 then avg X f p 0 else 0) = 0
    simp [hw p hp]

end ShearStability.Near

end
