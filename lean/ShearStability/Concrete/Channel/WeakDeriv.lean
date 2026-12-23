-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-!
# Weak derivatives on the interval `(-1, 1)`
-/

@[expose] public section

namespace ShearStability.Channel

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

/-- Lebesgue measure on `(-1, 1)`. -/
noncomputable abbrev lineMeasure : Measure ℝ := volume.restrict (Ioo (-1) 1)

theorem integral_line_eq (f : ℝ → ℂ) : ∫ y, f y ∂lineMeasure = ∫ y in (-1 : ℝ)..1, f y := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]

theorem intervalIntegrable_of_line {g : ℝ → ℂ} (hg : Integrable g lineMeasure) {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) : IntervalIntegrable g volume s t := by
  have h : IntegrableOn g (Icc (-1) 1) := by rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  rw [intervalIntegrable_iff]
  refine h.mono_set (uIoc_subset_uIcc.trans ?_)
  exact (ordConnected_Icc.uIcc_subset hs ht)

/-- The antiderivative of a smooth function is smooth. -/
theorem exists_antideriv {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (fun y => ∫ t in (-1 : ℝ)..y, χ t) ∧ ∀ y, HasDerivAt (fun y => ∫ t in (-1 : ℝ)..y, χ t) (χ y) y := by
  have hder : ∀ y, HasDerivAt (fun y => ∫ t in (-1 : ℝ)..y, χ t) (χ y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hχ.continuous.intervalIntegrable _ _)
      hχ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hχ.continuous.continuousAt
  refine ⟨contDiff_infty_iff_deriv.2 ⟨fun y => (hder y).differentiableAt, ?_⟩, hder⟩
  rwa [show deriv (fun y => ∫ t in (-1 : ℝ)..y, χ t) = χ from funext fun y => (hder y).deriv]

/-- Fubini on the triangle: integration by parts for an antiderivative of an integrable function. -/
theorem integral_mul_antideriv {g χ : ℝ → ℂ} (hg : Integrable g lineMeasure) (hχ : Continuous χ) :
    ∫ y, g y * (∫ t in (-1 : ℝ)..y, χ t) ∂lineMeasure = ∫ t, (∫ y in t..1, g y) * χ t ∂lineMeasure := by
  have hχ' : Integrable χ lineMeasure := (hχ.integrableOn_Icc (a := -1) (b := 1)).mono_set Ioo_subset_Icc_self
  let k : ℝ × ℝ → ℂ := {q : ℝ × ℝ | q.2 < q.1}.indicator fun q => g q.1 * χ q.2
  have hset : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} := measurableSet_lt measurable_snd measurable_fst
  have hk : Integrable k (lineMeasure.prod lineMeasure) := (hg.mul_prod hχ').indicator hset
  have hswap := integral_integral_swap (f := fun y t => k (y, t)) hk
  have hleft : ∀ y ∈ Ioo (-1 : ℝ) 1, ∫ t, k (y, t) ∂lineMeasure = g y * ∫ t in (-1 : ℝ)..y, χ t := fun y hy => by
    have : (fun t => k (y, t)) = (Iio y).indicator fun t => g y * χ t := by
      funext t; simp only [k, indicator, mem_setOf_eq, mem_Iio]
    rw [this, setIntegral_indicator measurableSet_Iio, integral_const_mul, intervalIntegral.integral_of_le hy.1.le,
      integral_Ioc_eq_integral_Ioo]
    congr 3
    ext t; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hy.2⟩, h.2⟩⟩
  have hright : ∀ t ∈ Ioo (-1 : ℝ) 1, ∫ y, k (y, t) ∂lineMeasure = (∫ y in t..1, g y) * χ t := fun t ht => by
    have : (fun y => k (y, t)) = (Ioi t).indicator fun y => g y * χ t := by
      funext y; simp only [k, indicator, mem_setOf_eq, mem_Ioi]
    rw [this, setIntegral_indicator measurableSet_Ioi, integral_mul_const, intervalIntegral.integral_of_le ht.2.le,
      integral_Ioc_eq_integral_Ioo]
    congr 3
    ext y; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ht.1.trans h.1, h.2⟩, h.1⟩⟩
  rw [setIntegral_congr_fun measurableSet_Ioo fun y hy => (hleft y hy).symm,
    setIntegral_congr_fun measurableSet_Ioo fun t ht => (hright t ht).symm]
  exact hswap

/-- A function `f` with weak derivative `g` on `[-1, 1]`, tested up to the ends, is the antiderivative of `g` that vanishes at both ends. -/
theorem ae_eq_neg_integral {f g : ℝ → ℂ} (hf : Integrable f lineMeasure) (hg : Integrable g lineMeasure)
    (h : ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → ∫ y, (g y * ψ y + f y * deriv ψ y) ∂lineMeasure = 0) :
    (∫ y in (-1 : ℝ)..1, g y = 0) ∧ ∀ᵐ y ∂lineMeasure, f y = -∫ t in y..1, g t := by
  have htot : ∫ y in (-1 : ℝ)..1, g y = 0 := by
    rw [← integral_line_eq]
    simpa using h (fun _ => 1) contDiff_const
  have hG : ContinuousOn (fun y => ∫ t in y..1, g t) (Icc (-1) 1) := by
    have h1 : ContinuousOn (fun y => ∫ t in (1 : ℝ)..y, g t) (Icc (-1) 1) := by
      have := intervalIntegral.continuousOn_primitive_interval' (f := g) (μ := volume) (a := 1) (b₁ := -1) (b₂ := 1)
        (intervalIntegrable_of_line hg (by simp) (by simp)) (by simp)
      rwa [uIcc_of_le (by norm_num)] at this
    refine h1.neg.congr fun y _ => ?_
    simp only [Pi.neg_apply]
    rw [intervalIntegral.integral_symm]
  have hGint : Integrable (fun y => ∫ t in y..1, g t) lineMeasure :=
    (hG.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  refine ⟨htot, ?_⟩
  have key : ∀ᵐ y ∂volume, y ∈ Ioo (-1 : ℝ) 1 → f y + ∫ t in y..1, g t = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (IntegrableOn.locallyIntegrableOn (hf.add hGint)) fun χ hχ _ hsupp => ?_
    have hout : ∀ x, x ∉ Ioo (-1 : ℝ) 1 → χ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hx' => hx (hsupp hx')
    have hχ' : ContDiff ℝ ∞ fun y => (χ y : ℂ) := Complex.ofRealCLM.contDiff.comp hχ
    obtain ⟨hψ, hder⟩ := exists_antideriv hχ'
    have h0 := h _ hψ
    simp only [fun y => (hder y).deriv] at h0
    have hbdd : ∀ {u : ℝ → ℂ}, Integrable u lineMeasure → ∀ {v : ℝ → ℂ}, Continuous v →
        Integrable (fun y => u y * v y) lineMeasure := fun {u} hu {v} hv => by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hv.continuousOn
      exact hu.mul_bdd hv.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => hC y (Ioo_subset_Icc_self hy)))
    rw [integral_add (hbdd hg hψ.continuous) (hbdd hf hχ'.continuous), integral_mul_antideriv hg hχ'.continuous,
      ← integral_add (hbdd hGint hχ'.continuous) (hbdd hf hχ'.continuous)] at h0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-1) 1) fun x hx => by rw [hout x hx, zero_smul], ← h0]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Complex.real_smul]
    ring
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [key] with y hy hy'
  exact eq_neg_of_add_eq_zero_left (hy hy')

/-- An integrable function on `(-1, 1)` that is orthogonal to the smooth functions vanishes. -/
theorem ae_eq_zero_of_weak {f : ℝ → ℂ} (hf : Integrable f lineMeasure)
    (h : ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → ∫ y, f y * ψ y ∂lineMeasure = 0) : ∀ᵐ y ∂lineMeasure, f y = 0 := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (IntegrableOn.locallyIntegrableOn hf)
    fun χ hχ _ hsupp => ?_
  have hout : ∀ x, x ∉ Ioo (-1 : ℝ) 1 → χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hx' => hx (hsupp hx')
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-1) 1) fun x hx => by rw [hout x hx, zero_smul],
    ← h (fun y => (χ y : ℂ)) (Complex.ofRealCLM.contDiff.comp hχ)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Complex.real_smul]
  ring

end ShearStability.Channel
