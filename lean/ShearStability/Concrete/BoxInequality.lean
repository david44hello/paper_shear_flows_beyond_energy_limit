-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

/-!
# Poincaré's inequality on a small box

The mean square oscillation of a function on a product of two spaces is bounded by those in each factor. On an interval it
is bounded by the integral of the squared derivative. Together they give Poincaré's inequality on a box, with integrals in
`ℝ≥0∞`.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem ennreal_add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  norm_cast
  calc (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := add_sq_le
    _ = _ := by ring

section Measure

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Cauchy-Schwarz inequality with the constant function. -/
theorem sq_lintegral_le (μ : Measure α) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ a, f a ∂μ) ^ 2 ≤ μ univ * ∫⁻ a, f a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two (f := fun _ => 1) (g := f)
    aemeasurable_const hf
  simp only [Pi.mul_apply, one_mul, lintegral_const, ENNReal.rpow_ofNat, one_pow] at h
  have hsq : ∀ c : ℝ≥0∞, (c ^ (1 / 2 : ℝ)) ^ 2 = c := fun c => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc (∫⁻ a, f a ∂μ) ^ 2 ≤ (μ univ ^ (1 / 2 : ℝ) * (∫⁻ a, f a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, hsq, hsq]

/-- The double integral of the squared differences. -/
noncomputable def oscillation (μ : Measure α) (f : α → E) : ℝ≥0∞ := ∫⁻ a, ∫⁻ b, ‖f a - f b‖ₑ ^ 2 ∂μ ∂μ

/-- The square integral is bounded by the mean value and the oscillation. -/
theorem measure_mul_lintegral_sq_le [CompleteSpace E] (μ : Measure α) [IsFiniteMeasure μ] {f : α → E} (hf : Integrable f μ) :
    μ univ * ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ ≤ 2 * ‖∫ a, f a ∂μ‖ₑ ^ 2 + 2 * oscillation μ f := by
  rcases eq_or_ne (μ univ) 0 with h0 | h0
  · simp [h0]
  have hpoint : ∀ a, μ univ ^ 2 * ‖f a‖ₑ ^ 2 ≤
      2 * ‖∫ b, f b ∂μ‖ₑ ^ 2 + 2 * (μ univ * ∫⁻ b, ‖f a - f b‖ₑ ^ 2 ∂μ) := by
    intro a
    have hint : ∫ b, (f a - f b) ∂μ = μ.real univ • f a - ∫ b, f b ∂μ := by
      rw [integral_sub (integrable_const _) hf, integral_const]
    have hnorm : μ univ * ‖f a‖ₑ ≤ ‖∫ b, f b ∂μ‖ₑ + ∫⁻ b, ‖f a - f b‖ₑ ∂μ := by
      have heq : μ univ * ‖f a‖ₑ = ‖μ.real univ • f a‖ₑ := by
        rw [enorm_smul, Real.enorm_eq_ofReal measureReal_nonneg, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hsum : μ.real univ • f a = ∫ b, f b ∂μ + ∫ b, (f a - f b) ∂μ := by rw [hint]; abel
      rw [heq, hsum]
      exact (enorm_add_le _ _).trans (by gcongr; exact enorm_integral_le_lintegral_enorm _)
    calc μ univ ^ 2 * ‖f a‖ₑ ^ 2 = (μ univ * ‖f a‖ₑ) ^ 2 := by ring
      _ ≤ (‖∫ b, f b ∂μ‖ₑ + ∫⁻ b, ‖f a - f b‖ₑ ∂μ) ^ 2 := by gcongr
      _ ≤ 2 * ‖∫ b, f b ∂μ‖ₑ ^ 2 + 2 * (∫⁻ b, ‖f a - f b‖ₑ ∂μ) ^ 2 := ennreal_add_sq_le _ _
      _ ≤ _ := by
        gcongr
        exact sq_lintegral_le μ (aestronglyMeasurable_const.sub hf.1).enorm
  have hsq : AEMeasurable (fun a => ‖f a‖ₑ ^ 2) μ := hf.1.enorm.pow_const 2
  have htotal := lintegral_mono (μ := μ) hpoint
  rw [lintegral_const_mul'' _ hsq, lintegral_add_left measurable_const, lintegral_const,
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ (measure_ne_top _ _)] at htotal
  refine (ENNReal.mul_le_mul_iff_right h0 (measure_ne_top μ univ)).1 ?_
  calc μ univ * (μ univ * ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ) = μ univ ^ 2 * ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ := by ring
    _ ≤ _ := htotal
    _ = _ := by rw [oscillation]; ring

omit [NormedSpace ℝ E] in
/-- The oscillation on a product is bounded by the oscillations in the factors. -/
theorem oscillation_prod_le [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (μ : Measure α)
    (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α × β → E} (hf : Measurable f) :
    oscillation (μ.prod ν) f ≤ 2 * ν univ * ∫⁻ b, oscillation μ (fun a => f (a, b)) ∂ν +
      2 * μ univ * ∫⁻ a, oscillation ν (fun b => f (a, b)) ∂μ := by
  have hle : ∀ p q : α × β, ‖f p - f q‖ₑ ^ 2 ≤
      2 * ‖f p - f (q.1, p.2)‖ₑ ^ 2 + 2 * ‖f (q.1, p.2) - f q‖ₑ ^ 2 := by
    intro p q
    calc ‖f p - f q‖ₑ ^ 2 = ‖(f p - f (q.1, p.2)) + (f (q.1, p.2) - f q)‖ₑ ^ 2 := by abel_nf
      _ ≤ (‖f p - f (q.1, p.2)‖ₑ + ‖f (q.1, p.2) - f q‖ₑ) ^ 2 := by gcongr; exact enorm_add_le _ _
      _ ≤ _ := ennreal_add_sq_le _ _
  have hfirst : ∫⁻ p, ∫⁻ q, ‖f p - f (q.1, p.2)‖ₑ ^ 2 ∂μ.prod ν ∂μ.prod ν =
      ν univ * ∫⁻ b, oscillation μ (fun a => f (a, b)) ∂ν := by
    have hinner : ∀ p, ∫⁻ q, ‖f p - f (q.1, p.2)‖ₑ ^ 2 ∂μ.prod ν =
        ν univ * ∫⁻ a, ‖f p - f (a, p.2)‖ₑ ^ 2 ∂μ := by
      intro p
      rw [lintegral_prod_symm _ (by fun_prop)]
      change ∫⁻ _ : β, (∫⁻ a, ‖f p - f (a, p.2)‖ₑ ^ 2 ∂μ) ∂ν = _
      rw [lintegral_const, mul_comm]
    have hmeas : Measurable fun p : α × β => ∫⁻ a, ‖f p - f (a, p.2)‖ₑ ^ 2 ∂μ :=
      Measurable.lintegral_prod_right' (f := fun r : (α × β) × α => ‖f r.1 - f (r.2, r.1.2)‖ₑ ^ 2) (by fun_prop)
    simp_rw [hinner]
    rw [lintegral_const_mul _ hmeas, lintegral_prod_symm _ hmeas.aemeasurable]
    rfl
  have hsecond : ∫⁻ p, ∫⁻ q, ‖f (q.1, p.2) - f q‖ₑ ^ 2 ∂μ.prod ν ∂μ.prod ν =
      μ univ * ∫⁻ a, oscillation ν (fun b => f (a, b)) ∂μ := by
    have hinner : ∀ p : α × β, ∫⁻ q, ‖f (q.1, p.2) - f q‖ₑ ^ 2 ∂μ.prod ν =
        ∫⁻ a, ∫⁻ b, ‖f (a, p.2) - f (a, b)‖ₑ ^ 2 ∂ν ∂μ := fun p => lintegral_prod _ (by fun_prop)
    have hmeas₁ : Measurable fun r : β × α => ∫⁻ b, ‖f (r.2, r.1) - f (r.2, b)‖ₑ ^ 2 ∂ν :=
      Measurable.lintegral_prod_right' (f := fun r : (β × α) × β => ‖f (r.1.2, r.1.1) - f (r.1.2, r.2)‖ₑ ^ 2)
        (by fun_prop)
    have hmeas₂ : Measurable fun c : β => ∫⁻ a, ∫⁻ b, ‖f (a, c) - f (a, b)‖ₑ ^ 2 ∂ν ∂μ :=
      hmeas₁.lintegral_prod_right'
    simp_rw [hinner]
    rw [lintegral_prod (fun p : α × β => ∫⁻ a, ∫⁻ b, ‖f (a, p.2) - f (a, b)‖ₑ ^ 2 ∂ν ∂μ)
      (hmeas₂.comp measurable_snd).aemeasurable]
    change ∫⁻ _ : α, (∫⁻ c, ∫⁻ a, ∫⁻ b, ‖f (a, c) - f (a, b)‖ₑ ^ 2 ∂ν ∂μ ∂ν) ∂μ = _
    rw [lintegral_const, mul_comm, lintegral_lintegral_swap hmeas₁.aemeasurable]
    rfl
  calc oscillation (μ.prod ν) f
      ≤ ∫⁻ p, ∫⁻ q, (2 * ‖f p - f (q.1, p.2)‖ₑ ^ 2 + 2 * ‖f (q.1, p.2) - f q‖ₑ ^ 2) ∂μ.prod ν ∂μ.prod ν :=
        lintegral_mono fun p => lintegral_mono fun q => hle p q
    _ = 2 * (∫⁻ p, ∫⁻ q, ‖f p - f (q.1, p.2)‖ₑ ^ 2 ∂μ.prod ν ∂μ.prod ν) +
        2 * ∫⁻ p, ∫⁻ q, ‖f (q.1, p.2) - f q‖ₑ ^ 2 ∂μ.prod ν ∂μ.prod ν := by
      have hinner : ∀ p, ∫⁻ q, (2 * ‖f p - f (q.1, p.2)‖ₑ ^ 2 + 2 * ‖f (q.1, p.2) - f q‖ₑ ^ 2) ∂μ.prod ν =
          2 * (∫⁻ q, ‖f p - f (q.1, p.2)‖ₑ ^ 2 ∂μ.prod ν) + 2 * ∫⁻ q, ‖f (q.1, p.2) - f q‖ₑ ^ 2 ∂μ.prod ν := by
        intro p
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      have hmeas : Measurable fun p : α × β => ∫⁻ q, ‖f p - f (q.1, p.2)‖ₑ ^ 2 ∂μ.prod ν :=
        Measurable.lintegral_prod_right'
          (f := fun r : (α × β) × (α × β) => ‖f r.1 - f (r.2.1, r.1.2)‖ₑ ^ 2) (by fun_prop)
      simp_rw [hinner]
      rw [lintegral_add_left (hmeas.const_mul 2), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ = _ := by rw [hfirst, hsecond]; ring

omit [NormedSpace ℝ E] in
/-- If the oscillation in both variables is controlled by a density, then so is the oscillation on the product. -/
theorem oscillation_prod_le_density [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (μ : Measure α)
    (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α × β → E} (hf : Measurable f)
    {W : α × β → ℝ≥0∞} (hW : Measurable W) {c d : ℝ≥0∞}
    (hfst : ∀ b, oscillation μ (fun a => f (a, b)) ≤ c * μ univ * ∫⁻ a, W (a, b) ∂μ)
    (hsnd : ∀ a, oscillation ν (fun b => f (a, b)) ≤ d * ν univ * ∫⁻ b, W (a, b) ∂ν) :
    oscillation (μ.prod ν) f ≤ (2 * c + 2 * d) * (μ.prod ν) univ * ∫⁻ p, W p ∂μ.prod ν := by
  have h₁ : ∫⁻ b, oscillation μ (fun a => f (a, b)) ∂ν ≤ c * μ univ * ∫⁻ p, W p ∂μ.prod ν := by
    rw [lintegral_prod_symm _ hW.aemeasurable, ← lintegral_const_mul _ hW.lintegral_prod_left']
    exact lintegral_mono hfst
  have h₂ : ∫⁻ a, oscillation ν (fun b => f (a, b)) ∂μ ≤ d * ν univ * ∫⁻ p, W p ∂μ.prod ν := by
    rw [lintegral_prod _ hW.aemeasurable, ← lintegral_const_mul _ hW.lintegral_prod_right']
    exact lintegral_mono hsnd
  calc oscillation (μ.prod ν) f ≤ _ := oscillation_prod_le μ ν hf
    _ ≤ 2 * ν univ * (c * μ univ * ∫⁻ p, W p ∂μ.prod ν) + 2 * μ univ * (d * ν univ * ∫⁻ p, W p ∂μ.prod ν) := by
      gcongr
    _ = _ := by rw [← univ_prod_univ, Measure.prod_prod]; ring

end Measure

section Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The squared difference of two values is bounded by the integral of the squared derivative. -/
theorem enorm_sub_sq_le {g : ℝ → E} (hg : ContDiff ℝ 1 g) {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖g s - g t‖ₑ ^ 2 ≤ ENNReal.ofReal (b - a) * ∫⁻ r in Ioc a b, ‖deriv g r‖ₑ ^ 2 := by
  wlog hst : t ≤ s generalizing s t
  · rw [← neg_sub, enorm_neg]
    exact this ht hs (le_of_not_ge hst)
  have hcont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  calc ‖g s - g t‖ₑ ^ 2 ≤ (∫⁻ r in Icc t s, ‖deriv g r‖ₑ) ^ 2 := by
        gcongr
        exact enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hg.contDiffOn hst
    _ ≤ (∫⁻ r in Icc a b, ‖deriv g r‖ₑ) ^ 2 := by
        gcongr
        exacts [ht.1, hs.2]
    _ ≤ volume.restrict (Icc a b) univ * ∫⁻ r in Icc a b, ‖deriv g r‖ₑ ^ 2 :=
        sq_lintegral_le _ hcont.enorm.aemeasurable
    _ = _ := by rw [Measure.restrict_apply_univ, Real.volume_Icc, restrict_Ioc_eq_restrict_Icc]

/-- The oscillation on an interval of length at most `h`. -/
theorem oscillation_interval_le {g : ℝ → E} (hg : ContDiff ℝ 1 g) {a b : ℝ} {h : ℝ≥0∞}
    (hab : ENNReal.ofReal (b - a) ≤ h) :
    oscillation (volume.restrict (Ioc a b)) g ≤
      h ^ 2 * volume.restrict (Ioc a b) univ * ∫⁻ r in Ioc a b, ‖deriv g r‖ₑ ^ 2 := by
  have hconst : oscillation (volume.restrict (Ioc a b)) g ≤ ∫⁻ _ in Ioc a b, ∫⁻ _ in Ioc a b,
      ENNReal.ofReal (b - a) * ∫⁻ r in Ioc a b, ‖deriv g r‖ₑ ^ 2 :=
    setLIntegral_mono measurable_const fun s hs => setLIntegral_mono measurable_const fun t ht =>
      enorm_sub_sq_le hg (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self ht)
  refine hconst.trans ?_
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
  calc _ = ENNReal.ofReal (b - a) ^ 2 * ENNReal.ofReal (b - a) * ∫⁻ r in Ioc a b, ‖deriv g r‖ₑ ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- Poincaré's inequality on `(-1, 1)` for a function that vanishes at `-1`. -/
theorem lintegral_sq_le_of_eq_zero {g : ℝ → E} (hg : ContDiff ℝ 1 g) (h0 : g (-1) = 0) :
    ∫⁻ r in Ioc (-1 : ℝ) 1, ‖g r‖ₑ ^ 2 ≤ 4 * ∫⁻ r in Ioc (-1 : ℝ) 1, ‖deriv g r‖ₑ ^ 2 := by
  have hconst : ∫⁻ r in Ioc (-1 : ℝ) 1, ‖g r‖ₑ ^ 2 ≤ ∫⁻ _ in Ioc (-1 : ℝ) 1,
      ENNReal.ofReal (1 - -1) * ∫⁻ r in Ioc (-1 : ℝ) 1, ‖deriv g r‖ₑ ^ 2 := by
    refine setLIntegral_mono measurable_const fun s hs => ?_
    have h := enorm_sub_sq_le hg (Ioc_subset_Icc_self hs) (left_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
    rwa [h0, sub_zero] at h
  refine hconst.trans (le_of_eq ?_)
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, mul_right_comm]
  congr 1
  rw [← ENNReal.ofReal_mul (by norm_num)]
  norm_num

end Interval

section Box

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem volume_restrict_outerBox (I J K : Set ℝ) :
    (volume : Measure (ℝ × ℝ × ℝ)).restrict (I ×ˢ J ×ˢ K) =
      (volume.restrict I).prod ((volume.restrict J).prod (volume.restrict K)) := by
  rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]

/-- A density that bounds the squares of all three partial derivatives. -/
structure DerivBound (F : ℝ × ℝ × ℝ → E) (W : ℝ × ℝ × ℝ → ℝ≥0∞) : Prop where
  contDiff : ContDiff ℝ 1 F
  measurable : Measurable W
  first : ∀ x y z, ‖deriv (fun s => F (s, y, z)) x‖ₑ ^ 2 ≤ W (x, y, z)
  second : ∀ x y z, ‖deriv (fun s => F (x, s, z)) y‖ₑ ^ 2 ≤ W (x, y, z)
  third : ∀ x y z, ‖deriv (fun s => F (x, y, s)) z‖ₑ ^ 2 ≤ W (x, y, z)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem oscillation_box_le {F : ℝ × ℝ × ℝ → E} {W : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : DerivBound F W)
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} {h : ℝ≥0∞} (h₁ : ENNReal.ofReal (b₁ - a₁) ≤ h) (h₂ : ENNReal.ofReal (b₂ - a₂) ≤ h)
    (h₃ : ENNReal.ofReal (b₃ - a₃) ≤ h) :
    oscillation (volume.restrict (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ ×ˢ Ioc a₃ b₃)) F ≤
      10 * h ^ 2 * volume (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ ×ˢ Ioc a₃ b₃) *
        ∫⁻ p in Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ ×ˢ Ioc a₃ b₃, W p := by
  have hsm := hF.contDiff
  have hW := hF.measurable
  have hcont := hsm.continuous
  have hinner : ∀ x, oscillation ((volume.restrict (Ioc a₂ b₂)).prod (volume.restrict (Ioc a₃ b₃)))
      (fun q => F (x, q)) ≤ (2 * h ^ 2 + 2 * h ^ 2) *
        ((volume.restrict (Ioc a₂ b₂)).prod (volume.restrict (Ioc a₃ b₃))) univ *
        ∫⁻ q, W (x, q) ∂(volume.restrict (Ioc a₂ b₂)).prod (volume.restrict (Ioc a₃ b₃)) := by
    intro x
    refine oscillation_prod_le_density _ _ (hcont.measurable.comp measurable_prodMk_left)
      (hW.comp measurable_prodMk_left) ?_ ?_
    · intro z
      refine (oscillation_interval_le (g := fun s => F (x, s, z)) (by fun_prop) h₂).trans ?_
      gcongr with r
      exact hF.second x r z
    · intro y
      refine (oscillation_interval_le (g := fun s => F (x, y, s)) (by fun_prop) h₃).trans ?_
      gcongr with r
      exact hF.third x y r
  have houter := oscillation_prod_le_density (volume.restrict (Ioc a₁ b₁))
    ((volume.restrict (Ioc a₂ b₂)).prod (volume.restrict (Ioc a₃ b₃))) hcont.measurable hW (c := h ^ 2) (by
      intro q
      refine (oscillation_interval_le (g := fun s => F (s, q)) (by fun_prop) h₁).trans ?_
      gcongr with r
      exact hF.first r q.1 q.2) hinner
  rw [← volume_restrict_outerBox, Measure.restrict_apply_univ] at houter
  refine houter.trans (le_of_eq ?_)
  ring

/-- Poincaré's inequality on a box whose sides are at most `h`. -/
theorem lintegral_box_sq_le [CompleteSpace E] {F : ℝ × ℝ × ℝ → E} {W : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : DerivBound F W)
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} {h : ℝ≥0∞} (h₁ : ENNReal.ofReal (b₁ - a₁) ≤ h) (h₂ : ENNReal.ofReal (b₂ - a₂) ≤ h)
    (h₃ : ENNReal.ofReal (b₃ - a₃) ≤ h) (hpos : volume (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ ×ˢ Ioc a₃ b₃) ≠ 0) :
    ∫⁻ p in Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ ×ˢ Ioc a₃ b₃, ‖F p‖ₑ ^ 2 ≤
      2 * (volume (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ ×ˢ Ioc a₃ b₃))⁻¹ *
          ‖∫ p in Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ ×ˢ Ioc a₃ b₃, F p‖ₑ ^ 2 +
        20 * h ^ 2 * ∫⁻ p in Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ ×ˢ Ioc a₃ b₃, W p := by
  have hsub : Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ ×ˢ Ioc a₃ b₃ ⊆ Icc a₁ b₁ ×ˢ Icc a₂ b₂ ×ˢ Icc a₃ b₃ :=
    prod_mono Ioc_subset_Icc_self (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hcompact : IsCompact (Icc a₁ b₁ ×ˢ Icc a₂ b₂ ×ˢ Icc a₃ b₃) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hint : IntegrableOn F (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ ×ˢ Ioc a₃ b₃) :=
    (hF.contDiff.continuous.continuousOn.integrableOn_compact hcompact).mono_set hsub
  have hfin : volume (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ ×ˢ Ioc a₃ b₃) ≠ ⊤ :=
    ((measure_mono hsub).trans_lt hcompact.measure_lt_top).ne
  have hosc := oscillation_box_le hF h₁ h₂ h₃
  generalize Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ ×ˢ Ioc a₃ b₃ = Q at *
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hmean := measure_mul_lintegral_sq_le (volume.restrict Q) hint
  rw [Measure.restrict_apply_univ] at hmean
  refine (ENNReal.mul_le_mul_iff_right hpos hfin).1 (hmean.trans ?_)
  calc 2 * ‖∫ p in Q, F p‖ₑ ^ 2 + 2 * oscillation (volume.restrict Q) F
      ≤ 2 * ‖∫ p in Q, F p‖ₑ ^ 2 + 2 * (10 * h ^ 2 * volume Q * ∫⁻ p in Q, W p) := by gcongr
    _ = (volume Q * (volume Q)⁻¹) * (2 * ‖∫ p in Q, F p‖ₑ ^ 2) + volume Q * (20 * h ^ 2 * ∫⁻ p in Q, W p) := by
      rw [ENNReal.mul_inv_cancel hpos hfin]; ring
    _ = _ := by ring

omit [SecondCountableTopology E] in
/-- Poincaré's inequality across the strip `-1 < y ≤ 1` for a field that vanishes at `y = -1`. -/
theorem lintegral_strip_sq_le {F : ℝ × ℝ × ℝ → E} {W : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : DerivBound F W) (I K : Set ℝ)
    (h0 : ∀ x z, F (x, -1, z) = 0) :
    ∫⁻ p in I ×ˢ Ioc (-1 : ℝ) 1 ×ˢ K, ‖F p‖ₑ ^ 2 ≤ 4 * ∫⁻ p in I ×ˢ Ioc (-1 : ℝ) 1 ×ˢ K, W p := by
  have hsm := hF.contDiff
  have hcont := hsm.continuous
  have hW := hF.measurable
  have hF2 : Measurable fun p => ‖F p‖ₑ ^ 2 := by fun_prop
  rw [volume_restrict_outerBox, lintegral_prod _ hF2.aemeasurable, lintegral_prod _ hW.aemeasurable,
    ← lintegral_const_mul _ hW.lintegral_prod_right']
  refine lintegral_mono fun x => ?_
  have hFx : Measurable fun q : ℝ × ℝ => ‖F (x, q)‖ₑ ^ 2 := hF2.comp measurable_prodMk_left
  have hWx : Measurable fun q : ℝ × ℝ => W (x, q) := hW.comp measurable_prodMk_left
  change ∫⁻ q, ‖F (x, q)‖ₑ ^ 2 ∂_ ≤ 4 * ∫⁻ q, W (x, q) ∂_
  rw [lintegral_prod_symm _ hFx.aemeasurable, lintegral_prod_symm _ hWx.aemeasurable,
    ← lintegral_const_mul _ hWx.lintegral_prod_left']
  refine lintegral_mono fun z => ?_
  refine (lintegral_sq_le_of_eq_zero (g := fun s => F (x, s, z)) (by fun_prop) (h0 x z)).trans ?_
  gcongr with r
  exact hF.second x r z

end Box

end ShearStability
