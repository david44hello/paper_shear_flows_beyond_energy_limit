-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Smooth
public import ShearStability.Existence.Injective
public import Mathlib.MeasureTheory.Integral.IntervalAverage

/-!
# An estimate for the part with zero streamwise average
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff ENNReal

variable {X Z : ℝ}

/-- On a line the scalar average is attained at an interior point. -/
private theorem line_deviation (hX : 0 < X) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ s in Ioo (0 : ℝ) X, (g s - X⁻¹ * ∫ r in Ioo (0 : ℝ) X, g r) ^ 2) ≤
      X ^ 2 * ∫ r in Ioo (0 : ℝ) X, (deriv g r) ^ 2 := by
  obtain ⟨t, ht, hmean⟩ := exists_eq_interval_average hX.ne hg.continuous.continuousOn
  rw [uIoo_of_le hX.le] at ht
  rw [interval_average_eq, sub_zero, smul_eq_mul, intervalIntegral.integral_of_le hX.le,
    integral_Ioc_eq_integral_Ioo] at hmean
  rw [← hmean, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
  have hi : IntegrableOn (fun s => (g s - g t) ^ 2) (Ioc 0 X) volume :=
    ((hg.continuous.sub continuous_const).pow 2).integrableOn_Ioc
  have hd : IntegrableOn (fun r => (deriv g r) ^ 2) (Ioc 0 X) volume :=
    ((hg.continuous_deriv le_rfl).pow 2).integrableOn_Ioc
  have hn : 0 ≤ X * ∫ r in Ioc (0 : ℝ) X, (deriv g r) ^ 2 :=
    mul_nonneg hX.le (integral_nonneg fun _ => sq_nonneg _)
  have hsq (a : ℝ) : ENNReal.ofReal (a ^ 2) = ‖a‖ₑ ^ 2 := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]
  calc
    (∫ s in Ioc (0 : ℝ) X, (g s - g t) ^ 2)
        ≤ ∫ _ in Ioc (0 : ℝ) X, X * ∫ r in Ioc (0 : ℝ) X, (deriv g r) ^ 2 := by
      refine setIntegral_mono_on hi continuous_const.integrableOn_Ioc measurableSet_Ioc ?_
      intro s hs
      apply (ENNReal.ofReal_le_ofReal_iff hn).mp
      rw [ENNReal.ofReal_mul hX.le, ofReal_integral_eq_lintegral_ofReal hd
        (Eventually.of_forall fun _ => sq_nonneg _)]
      simpa only [hsq, sub_zero] using
        enorm_sub_sq_le hg (Ioc_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hX.le, sub_zero, smul_eq_mul,
        sq X, mul_assoc]

private theorem integral_le_of_x_lines {u v : Point → ℝ}
    (hu : Integrable u (D X Z).boxMeasure) (hv : Integrable v (D X Z).boxMeasure)
    (h : ∀ q : ℝ × ℝ, (∫ x in Ioo (0 : ℝ) X, u (x, q)) ≤
      X ^ 2 * ∫ x in Ioo (0 : ℝ) X, v (x, q)) :
    (∫ p, u p ∂(D X Z).boxMeasure) ≤ X ^ 2 * ∫ p, v p ∂(D X Z).boxMeasure := by
  rw [Channel.boxMeasure_eq X Z] at hu hv ⊢
  rw [integral_prod_symm _ hu, integral_prod_symm _ hv, ← integral_const_mul]
  exact integral_mono hu.integral_prod_right (hv.integral_prod_right.const_mul _) h

/-- For a test field the mean-square fluctuation is bounded by the square of the period times the energy of the x derivative. -/
theorem mean_deviation (hX : 0 < X) (Z : ℝ) {f : Point → Vec} (hf : IsTestField (D X Z) f) :
    (∫ p, ‖f p - avg X f p‖ ^ 2 ∂(D X Z).boxMeasure) ≤
      X ^ 2 * ∫ p, ∑ i, (gradient f p (0, i)) ^ 2 ∂(D X Z).boxMeasure := by
  have hper : (D X Z).IsPeriodic := trivial
  have hi₁ (i : Fin 3) : Integrable (fun p => (f p i - avg X f p i) ^ 2)
      (D X Z).boxMeasure :=
    (memLp_of_continuous hper
      (((contDiff_component hf.smooth i).continuous.sub
        (contDiff_component (avg_smooth X hf.smooth) i).continuous).pow 2)).integrable one_le_two
  have hi₂ (i : Fin 3) : Integrable (fun p => (gradient f p (0, i)) ^ 2)
      (D X Z).boxMeasure :=
    (memLp_of_continuous hper
      ((continuous_partialD (contDiff_component hf.smooth i) 0).pow 2)).integrable one_le_two
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
  rw [integral_finsetSum _ (fun i _ => hi₁ i), integral_finsetSum _ (fun i _ => hi₂ i),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => integral_le_of_x_lines (hi₁ i) (hi₂ i) ?_
  intro q
  have hline : ContDiff ℝ 1 (fun s : ℝ => (s, q)) :=
    contDiff_id.prodMk contDiff_const
  have hg : ContDiff ℝ 1 (fun s : ℝ => f (s, q) i) :=
    (contDiff_component hf.smooth i).comp hline
  have hd : deriv (fun s : ℝ => f (s, q) i) = fun s => gradient f (s, q) (0, i) := by
    funext s
    have ha : HasDerivAt (fun r : ℝ => (r, q)) (axis 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s q)
    exact ((differentiableAt_component hf.smooth i (s, q)).hasFDerivAt.comp_hasDerivAt s ha).deriv
  have h := line_deviation hX hg
  rw [hd] at h
  exact h

/-- Select the three derivatives in the streamwise direction. -/
private def xRow : Mat →L[ℝ] Vec :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 =>
      (EuclideanSpace.proj ((0 : Fin 3), i) : Mat →L[ℝ] ℝ))

private theorem xRow_norm_sq (A : Mat) : ‖xRow A‖ ^ 2 = ∑ i, (A (0, i)) ^ 2 :=
  EuclideanSpace.real_norm_sq_eq (xRow A)

private theorem xRow_norm_le (A : Mat) : ‖xRow A‖ ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), xRow_norm_sq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun j : Fin 3 => ∑ i, (A (j, i)) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ 0)

/-- The streamwise derivative as a continuous linear map on `V`. -/
private def xGradient (X Z : ℝ) : Grad X Z →L[ℝ] L2Vec (D X Z) :=
  (xRow.compLpL 2 (D X Z).boxMeasure).comp
    ((WithLp.sndL 2 ℝ (L2Vec (D X Z)) (L2Mat (D X Z))).comp (spaceV (D X Z)).subtypeL)

private theorem xGradient_ae (v : Grad X Z) :
    xGradient X Z v =ᵐ[(D X Z).boxMeasure] fun p => xRow (v.val.snd p) :=
  xRow.coeFn_compLpL v.val.snd

private theorem xGradient_norm_le (v : Grad X Z) : ‖xGradient X Z v‖ ≤ ‖v‖ := by
  calc
    ‖xGradient X Z v‖ ≤ ‖v.val.snd‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [xGradient_ae v] with p hp
      rw [hp]
      exact xRow_norm_le _
    _ ≤ ‖v‖ := WithLp.norm_snd_le _ v.val

private theorem xGradient_eq_zero_iff (v : Grad X Z) :
    xGradient X Z v = 0 ↔ (couette X Z (1 / 2)).StreamwiseIndependent v.val := by
  change xGradient X Z v = 0 ↔
    ∀ᵐ p ∂(D X Z).boxMeasure, ∀ i : Fin 3, v.val.snd p (0, i) = 0
  have hrow := xGradient_ae v
  have hzero := Lp.coeFn_zero Vec 2 (D X Z).boxMeasure
  constructor
  · intro h
    rw [h] at hrow
    filter_upwards [hrow, hzero] with p hp hz i
    exact congrArg (fun u : Vec => u i) (hp.symm.trans hz)
  · intro h
    apply Lp.ext
    filter_upwards [hrow, hzero, h] with p hp hz hi
    rw [hp, hz]
    exact PiLp.ext fun i => hi i

private theorem vec_norm_sq_of_ae_eq {u : L2Vec (D X Z)} {f : Point → Vec}
    (h : u =ᵐ[(D X Z).boxMeasure] f) :
    ‖u‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂(D X Z).boxMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with p hp
  rw [hp, real_inner_self_eq_norm_sq]

private theorem rep_induction {P : Grad X Z → Prop} (hc : IsClosed {w | P w})
    (ht : ∀ (w : Grad X Z) (f : Point → Vec), Rep w f → P w) (v : Grad X Z) : P v := by
  refine closure_minimal (s := (testV (D X Z) : Set (Grad X Z))) ?_ hc
    (dense_testV (D X Z) v)
  intro w hw
  obtain ⟨f, hf, h₁, h₂⟩ := mem_testV.mp hw
  exact ht w f ⟨hf, h₁, h₂⟩

/-- Retain the streamwise derivative in the estimate when passing to the closure. -/
private theorem fluctuation_le_xGradient (hX : 0 < X) (M : Average X Z) (v : Grad X Z) :
    ‖embVH (D X Z) (v - M.P v)‖ ^ 2 ≤ X ^ 2 * ‖xGradient X Z v‖ ^ 2 := by
  refine rep_induction (P := fun w : Grad X Z =>
    ‖embVH (D X Z) (w - M.P w)‖ ^ 2 ≤ X ^ 2 * ‖xGradient X Z w‖ ^ 2)
    (isClosed_le (by fun_prop) (by fun_prop)) ?_ v
  intro w f hw
  have ha := M.mean hw
  have hu : (w - M.P w).val.fst =ᵐ[(D X Z).boxMeasure] f - avg X f :=
    (Lp.coeFn_sub w.val.fst (M.P w).val.fst).trans (hw.2.1.sub ha.2.1)
  have hd : xGradient X Z w =ᵐ[(D X Z).boxMeasure] fun p => xRow (gradient f p) := by
    filter_upwards [xGradient_ae w, hw.2.2] with p hp hg
    exact hp.trans (congrArg xRow hg)
  rw [norm_embVH, vec_norm_sq_of_ae_eq hu, vec_norm_sq_of_ae_eq hd]
  simpa only [Pi.sub_apply, xRow_norm_sq] using mean_deviation hX Z hw.1

theorem Average.fluctuation (hX : 0 < X) (hZ : 0 < Z) (M : Average X Z) (v : Grad X Z) :
    ‖embVH _ (v - M.P v)‖ ^ 2 ≤ X ^ 2 * ‖v‖ ^ 2 := by
  refine (fluctuation_le_xGradient hX M v).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (xGradient_norm_le v) 2) (sq_nonneg X)

theorem Average.fixes (hX : 0 < X) (hZ : 0 < Z) (M : Average X Z) (v : Grad X Z)
    (h : (couette X Z (1 / 2)).StreamwiseIndependent v.val) : M.P v = v := by
  have hx : xGradient X Z v = 0 := (xGradient_eq_zero_iff v).mpr h
  have hle : ‖embVH (D X Z) (v - M.P v)‖ ^ 2 ≤ 0 := by
    simpa [hx] using fluctuation_le_xGradient hX M v
  have he : embVH (D X Z) (v - M.P v) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  rw [map_sub] at he
  exact injective_embVH (D := D X Z) ⟨hX, hZ⟩ trivial (sub_eq_zero.mp he).symm

theorem Average.independent (hX : 0 < X) (hZ : 0 < Z) (M : Average X Z) (v : Grad X Z) :
    (couette X Z (1 / 2)).StreamwiseIndependent (M.P v).val := by
  apply (xGradient_eq_zero_iff (M.P v)).mp
  refine rep_induction (P := fun w : Grad X Z => xGradient X Z (M.P w) = 0)
    (isClosed_eq ((xGradient X Z).continuous.comp M.P.continuous) continuous_const) ?_ v
  intro w f hw
  apply (xGradient_eq_zero_iff (M.P w)).mpr
  change ∀ᵐ p ∂(D X Z).boxMeasure, ∀ i : Fin 3, (M.P w).val.snd p (0, i) = 0
  filter_upwards [(M.mean hw).2.2] with p hp i
  rw [hp]
  exact grad_avg_zero X hw.1.smooth p i

end ShearStability.Near

end
