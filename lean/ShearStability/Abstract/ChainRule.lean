-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.Setup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The value of a sum of squares of test fields along a solution
-/

@[expose] public section

namespace ShearStability.Abstract

open MeasureTheory Set Filter Topology

namespace EnergySystem

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V] (E : EnergySystem H V)

variable {E} {ν : ℝ} {u : ℝ → H} {w : ℝ → V}

theorem IsSolution.aestronglyMeasurable (hu : E.IsSolution ν u w) (T : ℝ) :
    AEStronglyMeasurable u (volume.restrict (Ioc 0 T)) := by
  have hsub : Ioc (0 : ℝ) T ⊆ Ioi (0 : ℝ) := by
    intro r hr
    exact hr.1
  have hlift : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) T), E.emb (w r) = u r :=
    ae_restrict_of_ae_restrict_of_subset hsub hu.lift
  exact
    (E.emb.continuous.comp_aestronglyMeasurable
      (hu.square_integrable T).aestronglyMeasurable).congr hlift

private theorem bilinear_bound_aux (B : V →L[ℝ] V →L[ℝ] ℝ) (v z : V) :
    |B v z| ≤ ‖B‖ * ‖v‖ * ‖z‖ := by
  calc
    |B v z| = ‖B v z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖B v‖ * ‖z‖ := (B v).le_opNorm z
    _ ≤ (‖B‖ * ‖v‖) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg _)

private theorem quadratic_integrable_aux (hu : E.IsSolution ν u w)
    {f : V → ℝ} (hf : Continuous f) (C : ℝ)
    (hbound : ∀ v, |f v| ≤ C * ‖v‖ ^ 2)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => f (w r)) volume s t := by
  have hw : Integrable (fun r => ‖w r‖ ^ 2)
      (volume.restrict (Ioc (0 : ℝ) t)) :=
    (memLp_two_iff_integrable_sq_norm
      (hu.square_integrable t).aestronglyMeasurable).1
        (hu.square_integrable t)
  have hfull : IntegrableOn (fun r => f (w r)) (Ioc 0 t) := by
    refine (hw.const_mul C).mono'
      (hf.comp_aestronglyMeasurable
        (hu.square_integrable t).aestronglyMeasurable) ?_
    filter_upwards [] with r
    simpa only [Real.norm_eq_abs] using hbound (w r)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
  apply hfull.mono_set
  intro r hr
  exact ⟨lt_of_le_of_lt hs hr.1, hr.2⟩

theorem IsSolution.integrable_energy (hu : E.IsSolution ν u w) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => E.energy ν (w r)) volume s t := by
  refine quadratic_integrable_aux hu (f := E.energy ν) ?_
    (|ν| * ‖E.dir‖ + ‖E.prod‖) ?_ hs hst
  · change Continuous (fun v : V => ν * E.dir v v + E.prod v v)
    fun_prop
  · intro v
    calc
      |E.energy ν v| ≤ |ν| * |E.dir v v| + |E.prod v v| := by
        simpa only [EnergySystem.energy, Real.norm_eq_abs, abs_mul] using
          (norm_add_le (ν * E.dir v v) (E.prod v v))
      _ ≤ |ν| * (‖E.dir‖ * ‖v‖ * ‖v‖) +
            ‖E.prod‖ * ‖v‖ * ‖v‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (bilinear_bound_aux E.dir v v) (abs_nonneg ν))
          (bilinear_bound_aux E.prod v v)
      _ = (|ν| * ‖E.dir‖ + ‖E.prod‖) * ‖v‖ ^ 2 := by
        ring

private theorem lin_bound_aux (ν : ℝ) (v φ : V) :
    |E.lin ν v φ| ≤
      (|ν| * ‖E.dir‖ + ‖E.prod‖ + ‖E.skw‖) * ‖v‖ * ‖φ‖ := by
  calc
    |E.lin ν v φ| ≤
        (|ν| * |E.dir v φ| + |E.prod v φ|) + |E.skw v φ| := by
      dsimp only [lin]
      calc
        |-ν * E.dir v φ - E.prod v φ + E.skw v φ| ≤
            |-ν * E.dir v φ - E.prod v φ| + |E.skw v φ| := by
          simpa only [Real.norm_eq_abs] using
            (norm_add_le (-ν * E.dir v φ - E.prod v φ) (E.skw v φ))
        _ ≤ (|-ν * E.dir v φ| + |E.prod v φ|) + |E.skw v φ| :=
          add_le_add (abs_sub _ _) (le_refl _)
        _ = _ := by
          rw [abs_mul, abs_neg]
    _ ≤ (|ν| * (‖E.dir‖ * ‖v‖ * ‖φ‖) +
          ‖E.prod‖ * ‖v‖ * ‖φ‖) +
          ‖E.skw‖ * ‖v‖ * ‖φ‖ :=
      add_le_add
        (add_le_add
          (mul_le_mul_of_nonneg_left
            (bilinear_bound_aux E.dir v φ) (abs_nonneg ν))
          (bilinear_bound_aux E.prod v φ))
        (bilinear_bound_aux E.skw v φ)
    _ = (|ν| * ‖E.dir‖ + ‖E.prod‖ + ‖E.skw‖) * ‖v‖ * ‖φ‖ := by
      ring

private theorem rate_bound_aux (Q : E.TestForm) (ν : ℝ) :
    ∃ C : ℝ, ∀ v, |Q.rate ν v| ≤ C * ‖v‖ ^ 2 := by
  let A : ℝ := |ν| * ‖E.dir‖ + ‖E.prod‖ + ‖E.skw‖
  let K : Fin Q.n → ℝ := fun i =>
    |Q.coef i| * (‖E.emb‖ * ‖E.emb (Q.field i)‖) *
      (A * ‖Q.field i‖)
  refine ⟨2 * ∑ i, K i, ?_⟩
  intro v
  have hterm (i : Fin Q.n) :
      |Q.coef i * inner ℝ (E.emb v) (E.emb (Q.field i)) *
        E.lin ν v (Q.field i)| ≤ K i * ‖v‖ ^ 2 := by
    have hinner :
        |inner ℝ (E.emb v) (E.emb (Q.field i))| ≤
          (‖E.emb‖ * ‖E.emb (Q.field i)‖) * ‖v‖ := by
      calc
        |inner ℝ (E.emb v) (E.emb (Q.field i))| ≤
            ‖E.emb v‖ * ‖E.emb (Q.field i)‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ (‖E.emb‖ * ‖v‖) * ‖E.emb (Q.field i)‖ :=
          mul_le_mul_of_nonneg_right
            (E.emb.le_opNorm v) (norm_nonneg _)
        _ = (‖E.emb‖ * ‖E.emb (Q.field i)‖) * ‖v‖ := by
          ring
    have hlin :
        |E.lin ν v (Q.field i)| ≤ (A * ‖Q.field i‖) * ‖v‖ := by
      calc
        |E.lin ν v (Q.field i)| ≤ A * ‖v‖ * ‖Q.field i‖ := by
          simpa only [A] using
            (lin_bound_aux (E := E) ν v (Q.field i))
        _ = (A * ‖Q.field i‖) * ‖v‖ := by
          ring
    calc
      |Q.coef i * inner ℝ (E.emb v) (E.emb (Q.field i)) *
          E.lin ν v (Q.field i)| =
          |Q.coef i| * |inner ℝ (E.emb v) (E.emb (Q.field i))| *
            |E.lin ν v (Q.field i)| := by
              rw [abs_mul, abs_mul]
      _ ≤ |Q.coef i| *
            ((‖E.emb‖ * ‖E.emb (Q.field i)‖) * ‖v‖) *
            ((A * ‖Q.field i‖) * ‖v‖) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hinner (abs_nonneg _))
          hlin
          (abs_nonneg _)
          (by positivity)
      _ = K i * ‖v‖ ^ 2 := by
        dsimp [K]
        ring
  calc
    |Q.rate ν v| =
        2 * |∑ i, Q.coef i * inner ℝ (E.emb v) (E.emb (Q.field i)) *
          E.lin ν v (Q.field i)| := by
            rw [TestForm.rate, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * ∑ i, |Q.coef i * inner ℝ (E.emb v) (E.emb (Q.field i)) *
          E.lin ν v (Q.field i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2 * ∑ i, K i * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => hterm i) (by norm_num)
    _ = (2 * ∑ i, K i) * ‖v‖ ^ 2 := by
      rw [← Finset.sum_mul]
      ring

theorem IsSolution.integrable_rate (hu : E.IsSolution ν u w) (Q : E.TestForm) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => Q.rate ν (w r)) volume s t := by
  obtain ⟨C, hC⟩ := rate_bound_aux Q ν
  refine quadratic_integrable_aux hu (f := Q.rate ν) ?_ C hC hs hst
  unfold TestForm.rate lin
  fun_prop

private theorem continuous_cubic_aux (Q : E.TestForm) :
    Continuous Q.cubic := by
  unfold TestForm.cubic
  refine continuous_const.mul ?_
  exact continuous_finset_sum _ fun i _ =>
    (continuous_const.mul (continuous_id.inner continuous_const)).mul
      (E.conv_continuous _ (Q.mem i))

private theorem cubic_bound_aux (Q : E.TestForm) :
    ∃ C, 0 ≤ C ∧ ∀ h, |Q.cubic h| ≤ C * ‖h‖ ^ 3 := by
  have hbound : ∀ i : Fin Q.n, ∃ C : ℝ, ∀ h : H,
      |E.conv (Q.field i) h| ≤ C * ‖h‖ ^ 2 := by
    intro i
    exact E.conv_bound _ (Q.mem i)
  choose C hC using hbound
  let K : Fin Q.n → ℝ :=
    fun i => |Q.coef i| * ‖E.emb (Q.field i)‖ * max (C i) 0
  have hK (i : Fin Q.n) : 0 ≤ K i := by
    dsimp [K]
    positivity
  refine ⟨2 * ∑ i, K i, ?_, ?_⟩
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hK i)
  · intro h
    have hterm (i : Fin Q.n) :
        |Q.coef i * inner ℝ h (E.emb (Q.field i)) * E.conv (Q.field i) h| ≤
          K i * ‖h‖ ^ 3 := by
      have hc :
          |E.conv (Q.field i) h| ≤ max (C i) 0 * ‖h‖ ^ 2 :=
        (hC i h).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      calc
        |Q.coef i * inner ℝ h (E.emb (Q.field i)) * E.conv (Q.field i) h| =
            |Q.coef i| * |inner ℝ h (E.emb (Q.field i))| *
              |E.conv (Q.field i) h| := by
                rw [abs_mul, abs_mul]
        _ ≤ |Q.coef i| * (‖h‖ * ‖E.emb (Q.field i)‖) *
              (max (C i) 0 * ‖h‖ ^ 2) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left
              (abs_real_inner_le_norm h (E.emb (Q.field i)))
              (abs_nonneg (Q.coef i)))
            hc
            (abs_nonneg _)
            (mul_nonneg (abs_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        _ = K i * ‖h‖ ^ 3 := by
          dsimp [K]
          ring
    calc
      |Q.cubic h| =
          2 * |∑ i, Q.coef i * inner ℝ h (E.emb (Q.field i)) *
            E.conv (Q.field i) h| := by
              rw [TestForm.cubic, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * ∑ i, |Q.coef i * inner ℝ h (E.emb (Q.field i)) *
            E.conv (Q.field i) h| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 2 * ∑ i, K i * ‖h‖ ^ 3 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => hterm i) (by norm_num)
      _ = (2 * ∑ i, K i) * ‖h‖ ^ 3 := by
        rw [← Finset.sum_mul]
        ring

theorem IsSolution.integrable_cubic (hu : E.IsSolution ν u w) (Q : E.TestForm) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => Q.cubic (u r)) volume s t := by
  obtain ⟨B, hB⟩ := hu.bounded t
  obtain ⟨C, hC, hbound⟩ := cubic_bound_aux Q
  have hfull : IntegrableOn (fun r => Q.cubic (u r)) (Ioc 0 t) := by
    refine (integrable_const (C * (max B 0) ^ 3)).mono'
      ((continuous_cubic_aux Q).comp_aestronglyMeasurable
        (hu.aestronglyMeasurable t)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hnorm : ‖u r‖ ≤ max B 0 :=
      (hB r ⟨le_of_lt hr.1, hr.2⟩).trans (le_max_left _ _)
    have hpow : ‖u r‖ ^ 3 ≤ (max B 0) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 3
    simpa only [Real.norm_eq_abs] using
      (hbound (u r)).trans (mul_le_mul_of_nonneg_left hpow hC)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
  apply hfull.mono_set
  intro r hr
  exact ⟨lt_of_le_of_lt hs hr.1, hr.2⟩

private theorem lin_integrable_aux (hu : E.IsSolution ν u w) (φ : V)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => E.lin ν (w r) φ) volume s t := by
  let C : ℝ := (|ν| * ‖E.dir‖ + ‖E.prod‖ + ‖E.skw‖) * ‖φ‖
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hw : Integrable (fun r => ‖w r‖ ^ 2)
      (volume.restrict (Ioc (0 : ℝ) t)) :=
    (memLp_two_iff_integrable_sq_norm
      (hu.square_integrable t).aestronglyMeasurable).1
        (hu.square_integrable t)
  have hdom : Integrable (fun r => C * (1 + ‖w r‖ ^ 2))
      (volume.restrict (Ioc (0 : ℝ) t)) :=
    ((integrable_const (1 : ℝ)).add hw).const_mul C
  have hcont : Continuous (fun v : V => E.lin ν v φ) := by
    unfold lin
    fun_prop
  have hfull : IntegrableOn (fun r => E.lin ν (w r) φ) (Ioc 0 t) := by
    refine hdom.mono'
      (hcont.comp_aestronglyMeasurable
        (hu.square_integrable t).aestronglyMeasurable) ?_
    filter_upwards [] with r
    have hnorm : ‖w r‖ ≤ 1 + ‖w r‖ ^ 2 := by
      have hn : 0 ≤ ‖w r‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖w r‖ - 1)]
    calc
      ‖E.lin ν (w r) φ‖ = |E.lin ν (w r) φ| := Real.norm_eq_abs _
      _ ≤ (|ν| * ‖E.dir‖ + ‖E.prod‖ + ‖E.skw‖) * ‖w r‖ * ‖φ‖ :=
        lin_bound_aux (E := E) ν (w r) φ
      _ = C * ‖w r‖ := by
        dsimp only [C]
        ring
      _ ≤ C * (1 + ‖w r‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm hC
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
  apply hfull.mono_set
  intro r hr
  exact ⟨lt_of_le_of_lt hs hr.1, hr.2⟩

private theorem conv_integrable_aux (hu : E.IsSolution ν u w)
    (φ : V) (hφ : φ ∈ E.test)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => E.conv φ (u r)) volume s t := by
  obtain ⟨B, hB⟩ := hu.bounded t
  obtain ⟨C, hC⟩ := E.conv_bound φ hφ
  have hfull : IntegrableOn (fun r => E.conv φ (u r)) (Ioc 0 t) := by
    refine (integrable_const (max C 0 * (max B 0) ^ 2)).mono'
      ((E.conv_continuous φ hφ).comp_aestronglyMeasurable
        (hu.aestronglyMeasurable t)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hnorm : ‖u r‖ ≤ max B 0 :=
      (hB r ⟨le_of_lt hr.1, hr.2⟩).trans (le_max_left _ _)
    have hpow : ‖u r‖ ^ 2 ≤ (max B 0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hbound : |E.conv φ (u r)| ≤ max C 0 * (max B 0) ^ 2 := by
      calc
        |E.conv φ (u r)| ≤ C * ‖u r‖ ^ 2 := hC (u r)
        _ ≤ max C 0 * ‖u r‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ max C 0 * (max B 0) ^ 2 :=
          mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
    simpa only [Real.norm_eq_abs] using hbound
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
  apply hfull.mono_set
  intro r hr
  exact ⟨lt_of_le_of_lt hs hr.1, hr.2⟩

/-- The remaining scalar identity on a nondegenerate interval. -/
private theorem square_sub_square_eq_aux {x f : ℝ → ℝ} {s t : ℝ}
    (hst : s < t)
    (hx : ContinuousOn x (Icc s t))
    (hf : IntervalIntegrable f volume s t)
    (heq : ∀ r ∈ Icc s t, x r - x s = ∫ q in s..r, f q) :
    x t ^ 2 - x s ^ 2 = ∫ r in s..t, 2 * x r * f r := by
  have hst' := hst.le
  set X : ℝ → ℝ := fun r => ∫ q in s..r, f q with hX
  have hAC : AbsolutelyContinuousOnInterval X s t := hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hd : ∀ᵐ r ∂volume, r ∈ uIoc s t → deriv X r = f r := by
    filter_upwards [hf.ae_hasDerivAt_integral] with r hr hrm
    exact (hr (uIoc_subset_uIcc hrm) s left_mem_uIcc).deriv
  have hXs : X s = 0 := by simp [hX]
  have h1 := hAC.integral_deriv_mul_eq_sub hAC
  have h2 : ∫ r in s..t, (deriv X r * X r + X r * deriv X r) = ∫ r in s..t, 2 * X r * f r := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hd] with r hr hrm
    rw [hr hrm]; ring
  rw [h2, hXs, mul_zero, sub_zero] at h1
  have hXc : ContinuousOn X (uIcc s t) := hAC.continuousOn
  have hxt : x t = x s + X t := by have := heq t ⟨hst', le_rfl⟩; simp only [hX]; linarith
  have h3 : ∫ r in s..t, 2 * x r * f r = ∫ r in s..t, (2 * x s * f r + 2 * X r * f r) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hst'] at hr
    have h4 : x r = x s + X r := by have := heq r hr; simp only [hX]; linarith
    simp only [h4]; ring
  have h5 : IntervalIntegrable (fun r => 2 * X r * f r) volume s t :=
    (hf.continuousOn_mul (continuousOn_const.mul hXc))
  rw [h3, intervalIntegral.integral_add (hf.const_mul _) h5, intervalIntegral.integral_const_mul, h1, hxt]
  simp only [hX]; ring

/-- The scalar chain rule for a continuous function represented by an integral. -/
private theorem square_sub_square_aux {x f : ℝ → ℝ} {s t : ℝ}
    (hst : s ≤ t)
    (hx : ContinuousOn x (Icc s t))
    (hf : IntervalIntegrable f volume s t)
    (heq : ∀ r ∈ Icc s t, x r - x s = ∫ q in s..r, f q) :
    IntervalIntegrable (fun r => 2 * x r * f r) volume s t ∧
      x t ^ 2 - x s ^ 2 = ∫ r in s..t, 2 * x r * f r := by
  have hfi : IntegrableOn f (Ioc s t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hf
  have hxi : AEStronglyMeasurable x (volume.restrict (Ioc s t)) :=
    (hx.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  have hint : IntegrableOn (fun r => 2 * x r * f r) (Ioc s t) := by
    refine (hfi.norm.const_mul (2 * C)).mono'
      ((hxi.const_mul (2 : ℝ)).mul hfi.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    calc
      ‖2 * x r * f r‖ = 2 * ‖x r‖ * ‖f r‖ := by
        norm_num [norm_mul]
      _ ≤ (2 * C) * ‖f r‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (hC r ⟨le_of_lt hr.1, hr.2⟩) (by norm_num))
          (norm_nonneg _)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 hint, ?_⟩
  rcases eq_or_lt_of_le hst with h | h
  · subst t
    simp
  · exact square_sub_square_eq_aux h hx hf heq

/-- The chain rule: a sum of squares of test fields is absolutely continuous along a solution. -/
theorem IsSolution.val_sub_val (hu : E.IsSolution ν u w) (Q : E.TestForm) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Q.val (u t) - Q.val (u s) = ∫ r in s..t, (Q.rate ν (w r) + Q.cubic (u r)) := by
  let x : Fin Q.n → ℝ → ℝ :=
    fun i r => inner ℝ (u r) (E.emb (Q.field i))
  let f : Fin Q.n → ℝ → ℝ :=
    fun i r => E.lin ν (w r) (Q.field i) + E.conv (Q.field i) (u r)
  have hscalar (i : Fin Q.n) :
      IntervalIntegrable (fun r => 2 * x i r * f i r) volume s t ∧
        x i t ^ 2 - x i s ^ 2 = ∫ r in s..t, 2 * x i r * f i r := by
    refine square_sub_square_aux hst ?_ ?_ ?_
    · apply (hu.weakly_continuous (E.emb (Q.field i))).mono
      intro r hr
      exact le_trans hs hr.1
    · exact
        (lin_integrable_aux hu (Q.field i) hs hst).add
          (conv_integrable_aux hu (Q.field i) (Q.mem i) hs hst)
    · intro r hr
      exact hu.equation (Q.field i) (Q.mem i) s r hs hr.1
  have hterm (i : Fin Q.n) :
      IntervalIntegrable
        (fun r => Q.coef i * (2 * x i r * f i r)) volume s t :=
    (hscalar i).1.const_mul (Q.coef i)
  have hsum :
      Q.val (u t) - Q.val (u s) =
        ∫ r in s..t, ∑ i, Q.coef i * (2 * x i r * f i r) := by
    calc
      Q.val (u t) - Q.val (u s) =
          ∑ i, Q.coef i * (x i t ^ 2 - x i s ^ 2) := by
        simp only [TestForm.val, x, mul_sub, Finset.sum_sub_distrib]
      _ = ∑ i, ∫ r in s..t, Q.coef i * (2 * x i r * f i r) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(hscalar i).2, intervalIntegral.integral_const_mul]
      _ = ∫ r in s..t, ∑ i, Q.coef i * (2 * x i r * f i r) := by
        symm
        apply intervalIntegral.integral_finset_sum
        intro i hi
        exact hterm i
  refine hsum.trans ?_
  rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
  apply MeasureTheory.integral_congr_ae
  have hsub : Ioc s t ⊆ Ioi (0 : ℝ) := by
    intro r hr
    exact lt_of_le_of_lt hs hr.1
  have hlift : ∀ᵐ r ∂volume.restrict (Ioc s t), E.emb (w r) = u r :=
    ae_restrict_of_ae_restrict_of_subset hsub hu.lift
  filter_upwards [hlift] with r hr
  dsimp only [x, f, TestForm.rate, TestForm.cubic]
  simp only [← hr, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

/-- The cubic part is of third order. -/
theorem TestForm.exists_cubic_bound (Q : E.TestForm) : ∃ C, 0 ≤ C ∧ ∀ h, |Q.cubic h| ≤ C * ‖h‖ ^ 3 := by
  exact cubic_bound_aux Q

end EnergySystem

end ShearStability.Abstract
