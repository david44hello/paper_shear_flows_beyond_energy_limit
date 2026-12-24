-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-!
# Gronwall's lemma for functions that may jump down (Lemma 7 of the paper)
-/

@[expose] public section

namespace ShearStability.Abstract

open MeasureTheory Set Filter Topology

/-- Let `κ > 0`. A locally integrable function that satisfies the integrated differential inequality `f' ≤ -κ f + b` from its first time and from almost
every later time is at most `b / κ` plus a term that decays like `exp(-κ t)`. It may jump down, so it need not be continuous. -/
theorem gronwall_jump {f : ℝ → ℝ} {t₀ κ b : ℝ} (hκ : 0 < κ) (hf : ∀ T, IntegrableOn f (Icc t₀ T))
    (h₀ : ∀ t, t₀ ≤ t → f t + κ * ∫ r in t₀..t, f r ≤ f t₀ + b * (t - t₀))
    (h : ∀ᵐ s ∂volume.restrict (Ioi t₀), ∀ t, s ≤ t → f t + κ * ∫ r in s..t, f r ≤ f s + b * (t - s))
    (t : ℝ) (ht : t₀ ≤ t) : f t ≤ b / κ + (f t₀ - b / κ) * Real.exp (-κ * (t - t₀)) := by
  have hint : ∀ a c : ℝ, t₀ ≤ a → t₀ ≤ c → IntervalIntegrable f volume a c := by
    intro a c ha hc
    refine (intervalIntegrable_iff.2 ((hf (max a c)).mono_set ?_))
    intro x hx
    rw [uIoc, mem_Ioc] at hx
    exact ⟨le_trans (le_min ha hc) hx.1.le, hx.2⟩
  -- the comparison function, continuous in `s`
  set K : ℝ → ℝ := fun s => f t + κ * (∫ r in s..t, f r) - b * (t - s) - b / κ with hK
  have hKt : K t = f t - b / κ := by simp [hK]
  have hprim : ContinuousOn (fun s => ∫ r in s..t, f r) (Icc t₀ t) := by
    have h1 : ContinuousOn (fun s => ∫ r in t..s, f r) (uIcc t₀ t) := by
      refine intervalIntegral.continuousOn_primitive_interval' (hint t₀ t le_rfl ht) right_mem_uIcc
    rw [uIcc_of_le ht] at h1
    refine h1.neg.congr fun s _ => ?_
    exact intervalIntegral.integral_symm t s
  have hKc : ContinuousOn K (Icc t₀ t) := by
    refine ((continuousOn_const.add (hprim.const_smul κ |>.congr fun s _ => by simp)).sub ?_).sub continuousOn_const
    exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
  have hKint : ∀ a c, a ∈ Icc t₀ t → c ∈ Icc t₀ t → IntervalIntegrable K volume a c := by
    intro a c ha hc
    exact (hKc.mono (uIcc_subset_Icc ha hc)).intervalIntegrable
  have hKle : ∀ᵐ s ∂volume.restrict (Ioi t₀), s ≤ t → K s ≤ f s - b / κ := by
    filter_upwards [h] with s hs hst
    have := hs t hst
    simp only [hK]; linarith
  have key : ∀ s ∈ Icc t₀ t, K t + κ * ∫ r in s..t, K r ≤ K s := by
    intro s hs
    have h1 : ∫ r in s..t, K r ≤ ∫ r in s..t, (f r - b / κ) := by
      refine intervalIntegral.integral_mono_ae_restrict hs.2 (hKint s t hs (right_mem_Icc.2 ht))
        ((hint s t hs.1 ht).sub intervalIntegrable_const) ?_
      have h2 : ∀ᵐ r ∂volume.restrict (Ioc s t), r ≤ t → K r ≤ f r - b / κ :=
        ae_restrict_of_ae_restrict_of_subset (fun x hx => lt_of_le_of_lt hs.1 hx.1) hKle
      have h3 : ∀ᵐ r ∂volume.restrict (Ioc s t), r ∈ Ioc s t := ae_restrict_mem measurableSet_Ioc
      rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := s) (b := t))]
      filter_upwards [h2, h3] with r hr hr'
      exact hr hr'.2
    rw [intervalIntegral.integral_sub (hint s t hs.1 ht) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at h1
    have h4 := mul_le_mul_of_nonneg_left h1 hκ.le
    have h5 : κ * ((∫ r in s..t, f r) - (t - s) * (b / κ)) = κ * (∫ r in s..t, f r) - b * (t - s) := by
      field_simp
    rw [h5] at h4
    rw [hKt]
    simp only [hK] at h4 ⊢
    linarith
  -- `exp (κ s) (∫_s^t K + K t / κ)` does not increase
  set G : ℝ → ℝ := fun s => Real.exp (κ * s) * ((∫ r in s..t, K r) + K t / κ) with hG
  have hLc : ContinuousOn (fun s => ∫ r in s..t, K r) (Icc t₀ t) := by
    have h1 : ContinuousOn (fun s => ∫ r in t..s, K r) (uIcc t₀ t) :=
      intervalIntegral.continuousOn_primitive_interval'
        (hKint t₀ t (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)) right_mem_uIcc
    rw [uIcc_of_le ht] at h1
    refine h1.neg.congr fun s _ => ?_
    exact intervalIntegral.integral_symm t s
  have hGc : ContinuousOn G (Icc t₀ t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul (hLc.add continuousOn_const)
  have hGd : ∀ s ∈ Ioo t₀ t, HasDerivAt G (Real.exp (κ * s) * (κ * (∫ r in s..t, K r) + K t - K s)) s := by
    intro s hs
    have hcont : ContinuousAt K s := hKc.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hmeas : StronglyMeasurableAtFilter K (𝓝 s) :=
      (hKc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    have h1 : HasDerivAt (fun s => ∫ r in s..t, K r) (-K s) s :=
      intervalIntegral.integral_hasDerivAt_left (hKint s t (Ioo_subset_Icc_self hs) (right_mem_Icc.2 ht)) hmeas hcont
    have h2 : HasDerivAt (fun s => Real.exp (κ * s)) (Real.exp (κ * s) * κ) s := by
      simpa using ((hasDerivAt_id s).const_mul κ).exp
    have h3 := h2.mul (h1.add_const (K t / κ))
    convert h3 using 1
    field_simp
    ring
  have hanti : AntitoneOn G (Icc t₀ t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t) hGc (f' := fun s =>
      Real.exp (κ * s) * (κ * (∫ r in s..t, K r) + K t - K s)) ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hGd s hs).hasDerivWithinAt
    · rw [interior_Icc]
      intro s hs
      have := key s (Ioo_subset_Icc_self hs)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hcmp := hanti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  have hk0 := key t₀ (left_mem_Icc.2 ht)
  have hm0 : K t₀ ≤ f t₀ - b / κ := by
    have := h₀ t ht
    simp only [hK]; linarith
  simp only [hG, intervalIntegral.integral_same, zero_add] at hcmp
  have h6 : Real.exp (κ * (t - t₀)) * K t ≤ f t₀ - b / κ := by
    have h7 : Real.exp (κ * (t - t₀)) * (K t / κ) ≤ (∫ r in t₀..t, K r) + K t / κ := by
      have h8 : Real.exp (κ * (t - t₀)) = Real.exp (κ * t) * Real.exp (-(κ * t₀)) := by
        rw [← Real.exp_add]; ring_nf
      have h9 := mul_le_mul_of_nonneg_left hcmp (Real.exp_pos (-(κ * t₀))).le
      have h10 : Real.exp (-(κ * t₀)) * Real.exp (κ * t₀) = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp (κ * (t - t₀)) * (K t / κ)
          = Real.exp (-(κ * t₀)) * (Real.exp (κ * t) * (K t / κ)) := by rw [h8]; ring
        _ ≤ Real.exp (-(κ * t₀)) * (Real.exp (κ * t₀) * ((∫ r in t₀..t, K r) + K t / κ)) := h9
        _ = (∫ r in t₀..t, K r) + K t / κ := by rw [← mul_assoc, h10, one_mul]
    have h11 := mul_le_mul_of_nonneg_left h7 hκ.le
    have h12 : κ * (Real.exp (κ * (t - t₀)) * (K t / κ)) = Real.exp (κ * (t - t₀)) * K t := by field_simp
    have h13 : κ * ((∫ r in t₀..t, K r) + K t / κ) = κ * (∫ r in t₀..t, K r) + K t := by field_simp
    rw [h12, h13] at h11
    linarith
  have h14 : K t ≤ (f t₀ - b / κ) * Real.exp (-κ * (t - t₀)) := by
    have h15 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (-κ * (t - t₀))).le
    have h16 : Real.exp (-κ * (t - t₀)) * Real.exp (κ * (t - t₀)) = 1 := by rw [← Real.exp_add]; simp
    rw [← mul_assoc, h16, one_mul] at h15
    linarith
  rw [hKt] at h14
  linarith

end ShearStability.Abstract
