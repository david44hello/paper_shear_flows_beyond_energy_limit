-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

/-!
# One place during one unit of time

`a` are the amplitudes of the critical fields at the place, `d` is the distance to the critical disturbances of constant amplitude. The local
momentum `J₀` and the functionals `J₁` do not see the critical disturbances themselves, so they are `O(d)`. But their rates of change see
`|a|²` and `a`. So `d` cannot be small compared with `a` during a whole unit of time, whatever the size of `a`.
-/

@[expose] public section

namespace ShearStability.Periods

open MeasureTheory Set Filter Topology

/-! ## Elementary domination and integrability -/

private lemma abs_mul_le_sum_squares (x y : ℝ) :
    |x * y| ≤ x ^ 2 + y ^ 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y,
    sq_nonneg x, sq_nonneg y]

private lemma square_le_twice_squares_of_abs_le
    {x y z : ℝ} (h : |x| ≤ y + z) :
    x ^ 2 ≤ 2 * y ^ 2 + 2 * z ^ 2 := by
  have hsum : 0 ≤ y + z := (abs_nonneg x).trans h
  have hprod : 0 ≤ (y + z - |x|) * (y + z + |x|) :=
    mul_nonneg (sub_nonneg.mpr h) (add_nonneg hsum (abs_nonneg x))
  nlinarith [sq_nonneg (y - z), sq_abs x]

private lemma integrable_of_integrable_square
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ) :
    Integrable f μ := by
  refine (hf₂.add (integrable_const (1 : ℝ))).mono' hf ?_
  filter_upwards [] with x
  simp only [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x), sq_nonneg (f x)]

private lemma integrable_product_of_integrable_squares
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hg₂ : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ := by
  refine (hf₂.add hg₂).mono' (hf.mul hg) ?_
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs, Pi.add_apply] using
    abs_mul_le_sum_squares (f x) (g x)

private lemma integral_const_eq_mul_integral_one
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (c : ℝ) :
    (∫ _ : α, c ∂μ) = c * (∫ _ : α, (1 : ℝ) ∂μ) := by
  calc
    (∫ _ : α, c ∂μ) = ∫ _ : α, c * (1 : ℝ) ∂μ := by
      simp only [mul_one]
    _ = c * (∫ _ : α, (1 : ℝ) ∂μ) := by
      rw [integral_const_mul]

/-! ## A good-point principle -/

private lemma exists_good_point_of_integral_lt
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f : α → ℝ} {B : ℝ}
    (hmem : ∀ᵐ x ∂μ, x ∈ s)
    (hf : Integrable f μ)
    (hB : Integrable (fun _ : α => B) μ)
    (hlt : (∫ x, f x ∂μ) < ∫ _ : α, B ∂μ) :
    ∃ x ∈ s, f x < B := by
  classical
  by_contra h
  have hge : ∀ᵐ x ∂μ, B ≤ f x := by
    filter_upwards [hmem] with x hx
    exact le_of_not_gt (fun hfx => h ⟨x, hx, hfx⟩)
  exact (not_le_of_gt hlt) (integral_mono_ae hB hf hge)

private lemma exists_good_point_of_square_integral_lt
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set α} {d : α → ℝ} {B : ℝ}
    (hmem : ∀ᵐ x ∂μ, x ∈ s)
    (hd₂ : Integrable (fun x => d x ^ 2) μ)
    (hB : 0 ≤ B)
    (hbound :
      (∫ x, d x ^ 2 ∂μ) < B ^ 2 * (∫ _ : α, (1 : ℝ) ∂μ)) :
    ∃ x ∈ s, |d x| < B := by
  have hlt : (∫ x, d x ^ 2 ∂μ) < ∫ _ : α, B ^ 2 ∂μ := by
    calc
      (∫ x, d x ^ 2 ∂μ) <
          B ^ 2 * (∫ _ : α, (1 : ℝ) ∂μ) := hbound
      _ = ∫ _ : α, B ^ 2 ∂μ :=
        (integral_const_eq_mul_integral_one (B ^ 2)).symm
  obtain ⟨x, hx, hgood⟩ :=
    exists_good_point_of_integral_lt hmem hd₂ (integrable_const (B ^ 2)) hlt
  refine ⟨x, hx, ?_⟩
  by_contra h
  have hle : B ≤ |d x| := le_of_not_gt h
  have hprod : 0 ≤ (|d x| - B) * (|d x| + B) :=
    mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (abs_nonneg (d x)) hB)
  nlinarith [sq_abs (d x)]

/-! ## Closed-interval mass, restriction, and good points -/

private lemma integral_one_Icc
    (u v : ℝ) (huv : u ≤ v) :
    (∫ _ in Icc u v, (1 : ℝ)) = v - u := by
  calc
    (∫ _ in Icc u v, (1 : ℝ)) =
        ∫ _ in Ioc u v, (1 : ℝ) :=
      integral_Icc_eq_integral_Ioc
    _ = ∫ _ in u..v, (1 : ℝ) :=
      (intervalIntegral.integral_of_le huv).symm
    _ = v - u := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]

private lemma square_integral_mono_Icc
    {f : ℝ → ℝ} {s t u v : ℝ}
    (hf : IntegrableOn (fun x => f x ^ 2) (Icc u v))
    (hs : u ≤ s) (ht : t ≤ v) :
    (∫ x in Icc s t, f x ^ 2) ≤ ∫ x in Icc u v, f x ^ 2 := by
  apply setIntegral_mono_set hf
  · exact Eventually.of_forall (fun x => sq_nonneg (f x))
  · exact Eventually.of_forall
      (fun x hx => ⟨hs.trans hx.1, hx.2.trans ht⟩)

private lemma exists_good_point_on_Icc
    {d : ℝ → ℝ} {u v B : ℝ}
    (huv : u ≤ v)
    (hd₂ : IntegrableOn (fun x => d x ^ 2) (Icc u v))
    (hB : 0 ≤ B)
    (hbound : (∫ x in Icc u v, d x ^ 2) < B ^ 2 * (v - u)) :
    ∃ x ∈ Icc u v, |d x| < B := by
  apply exists_good_point_of_square_integral_lt
    (μ := volume.restrict (Icc u v))
    (ae_restrict_mem measurableSet_Icc) hd₂ hB
  simpa only [integral_one_Icc u v huv] using hbound

/-! ## Integral Young inequalities -/

private lemma integral_scaled_product_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hg₂ : Integrable (fun x => g x ^ 2) μ)
    («λ» : ℝ) :
    2 * «λ» * (∫ x, f x * g x ∂μ) ≤
      «λ» ^ 2 * (∫ x, f x ^ 2 ∂μ) + ∫ x, g x ^ 2 ∂μ := by
  have hfg : Integrable (fun x => f x * g x) μ :=
    integrable_product_of_integrable_squares hf hg hf₂ hg₂
  calc
    2 * «λ» * (∫ x, f x * g x ∂μ) =
        ∫ x, (2 * «λ») * (f x * g x) ∂μ := by
      rw [integral_const_mul]
    _ ≤ ∫ x, «λ» ^ 2 * f x ^ 2 + g x ^ 2 ∂μ := by
      apply integral_mono_ae (hfg.const_mul (2 * «λ»))
        ((hf₂.const_mul («λ» ^ 2)).add hg₂)
      filter_upwards [] with x
      change 2 * «λ» * (f x * g x) ≤ «λ» ^ 2 * f x ^ 2 + g x ^ 2
      nlinarith [sq_nonneg («λ» * f x - g x)]
    _ = «λ» ^ 2 * (∫ x, f x ^ 2 ∂μ) + ∫ x, g x ^ 2 ∂μ := by
      rw [integral_add (hf₂.const_mul («λ» ^ 2)) hg₂, integral_const_mul]

private lemma integral_product_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hg₂ : Integrable (fun x => g x ^ 2) μ) :
    2 * (∫ x, f x * g x ∂μ) ≤
      (∫ x, f x ^ 2 ∂μ) + ∫ x, g x ^ 2 ∂μ := by
  simpa using integral_scaled_product_le hf hg hf₂ hg₂ 1

/-! ## Integral bounds from square-integral bounds -/

private lemma integral_le_of_square_integral_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ)
    {P : ℝ} (hP : 0 ≤ P)
    (hmass : (∫ _ : α, (1 : ℝ) ∂μ) ≤ 1)
    (hbound : (∫ x, f x ^ 2 ∂μ) ≤ P ^ 2) :
    (∫ x, f x ∂μ) ≤ P := by
  have hOne : AEStronglyMeasurable (fun _ : α => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).aestronglyMeasurable
  have hOne₂ : Integrable (fun _ : α => (1 : ℝ) ^ 2) μ :=
    integrable_const _
  have hYoung :=
    integral_scaled_product_le hOne hf hOne₂ hf₂ (∫ x, f x ∂μ)
  simp only [one_mul, one_pow] at hYoung
  have hscaled :
      (∫ x, f x ∂μ) ^ 2 * (∫ _ : α, (1 : ℝ) ∂μ) ≤
        (∫ x, f x ∂μ) ^ 2 := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hmass (sq_nonneg (∫ x, f x ∂μ))
  by_contra h
  have hdiff : 0 < (∫ x, f x ∂μ) - P :=
    sub_pos.mpr (lt_of_not_ge h)
  have hsum : 0 < (∫ x, f x ∂μ) + P := by
    linarith
  have hpos :
      0 < ((∫ x, f x ∂μ) - P) * ((∫ x, f x ∂μ) + P) :=
    mul_pos hdiff hsum
  nlinarith [hYoung, hscaled, hbound]

/-- A length-sensitive version for a positive square-energy scale. -/
private lemma integral_le_of_square_bound_and_mass_le_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ)
    {P L : ℝ} (hP : 0 < P) (hL : 0 < L)
    (hmass : (∫ _ : α, (1 : ℝ) ∂μ) ≤ L ^ 2)
    (hbound : (∫ x, f x ^ 2 ∂μ) ≤ P ^ 2) :
    (∫ x, f x ∂μ) ≤ L * P := by
  have hc : Integrable (fun _ : α => P) μ :=
    integrable_const P
  have hc₂ : Integrable (fun _ : α => P ^ 2) μ :=
    integrable_const _
  have hYoung :=
    integral_scaled_product_le hf hc.aestronglyMeasurable hf₂ hc₂ L
  change
    2 * L * (∫ x, f x * P ∂μ) ≤
      L ^ 2 * (∫ x, f x ^ 2 ∂μ) + ∫ _ : α, P ^ 2 ∂μ at hYoung
  have hprod :
      (∫ x, f x * P ∂μ) = P * (∫ x, f x ∂μ) := by
    calc
      (∫ x, f x * P ∂μ) = ∫ x, P * f x ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => mul_comm (f x) P)
      _ = P * (∫ x, f x ∂μ) := by
        rw [integral_const_mul]
  rw [hprod, integral_const_eq_mul_integral_one (P ^ 2)] at hYoung
  have hfscaled :=
    mul_le_mul_of_nonneg_left hbound (sq_nonneg L)
  have hmassscaled :=
    mul_le_mul_of_nonneg_left hmass (sq_nonneg P)
  by_contra h
  have hpos :
      0 < (2 * L * P) * ((∫ x, f x ∂μ) - L * P) :=
    mul_pos (by positivity) (sub_pos.mpr (lt_of_not_ge h))
  nlinarith [hYoung, hfscaled, hmassscaled]

private lemma integral_product_le_of_square_bounds
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hg₂ : Integrable (fun x => g x ^ 2) μ)
    {P ε : ℝ} (hε : 0 < ε)
    (hfbound : (∫ x, f x ^ 2 ∂μ) ≤ P ^ 2)
    (hgbound : (∫ x, g x ^ 2 ∂μ) ≤ ε ^ 2 * P ^ 2) :
    (∫ x, f x * g x ∂μ) ≤ ε * P ^ 2 := by
  have hYoung := integral_scaled_product_le hf hg hf₂ hg₂ ε
  have hscaled :
      ε ^ 2 * (∫ x, f x ^ 2 ∂μ) ≤ ε ^ 2 * P ^ 2 :=
    mul_le_mul_of_nonneg_left hfbound (sq_nonneg ε)
  by_contra h
  have hpos :
      0 < (2 * ε) * ((∫ x, f x * g x ∂μ) - ε * P ^ 2) :=
    mul_pos (by positivity) (sub_pos.mpr (lt_of_not_ge h))
  nlinarith [hYoung, hscaled, hgbound]

private lemma four_integral_bounds_of_square_bounds
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hg₂ : Integrable (fun x => g x ^ 2) μ)
    {P ε : ℝ} (hP : 0 ≤ P) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hmass : (∫ _ : α, (1 : ℝ) ∂μ) ≤ 1)
    (hfbound : (∫ x, f x ^ 2 ∂μ) ≤ P ^ 2)
    (hgbound : (∫ x, g x ^ 2 ∂μ) ≤ ε ^ 2 * P ^ 2) :
    (∫ x, f x ∂μ) ≤ P ∧
      (∫ x, g x ∂μ) ≤ ε * P ∧
      (∫ x, f x * g x ∂μ) ≤ ε * P ^ 2 ∧
      (∫ x, g x ^ 2 ∂μ) ≤ ε * P ^ 2 := by
  refine ⟨integral_le_of_square_integral_le hf hf₂ hP hmass hfbound,
    ?_, integral_product_le_of_square_bounds hf hg hf₂ hg₂ hε hfbound hgbound,
    ?_⟩
  · exact integral_le_of_square_integral_le hg hg₂
      (mul_nonneg hε.le hP) hmass (by simpa only [mul_pow] using hgbound)
  · have hεsq : ε ^ 2 ≤ ε := by
      nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
    exact hgbound.trans (mul_le_mul_of_nonneg_right hεsq (sq_nonneg P))

/-! ## Integrating the scalar rate inequality -/

private lemma integral_rate_upper_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g n : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hg₂ : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hn : Integrable n μ)
    {C c₂ δ : ℝ}
    (hpoint : ∀ᵐ x ∂μ,
      n x ≤ -c₂ * f x ^ 2 +
        C * (δ * f x + g x + f x * g x + g x ^ 2)) :
    (∫ x, n x ∂μ) ≤
      -c₂ * (∫ x, f x ^ 2 ∂μ) +
        C * (δ * (∫ x, f x ∂μ) + (∫ x, g x ∂μ) +
          (∫ x, f x * g x ∂μ) + ∫ x, g x ^ 2 ∂μ) := by
  have hsum :
      Integrable (fun x => δ * f x + g x + f x * g x + g x ^ 2) μ :=
    (((hf.const_mul δ).add hg).add hfg).add hg₂
  have hadd₁ :
      (∫ x, δ * f x + g x ∂μ) =
        (∫ x, δ * f x ∂μ) + ∫ x, g x ∂μ :=
    integral_add (hf.const_mul δ) hg
  have hadd₂ :
      (∫ x, δ * f x + g x + f x * g x ∂μ) =
        (∫ x, δ * f x + g x ∂μ) + ∫ x, f x * g x ∂μ :=
    integral_add ((hf.const_mul δ).add hg) hfg
  have hadd₃ :
      (∫ x, δ * f x + g x + f x * g x + g x ^ 2 ∂μ) =
        (∫ x, δ * f x + g x + f x * g x ∂μ) + ∫ x, g x ^ 2 ∂μ :=
    integral_add (((hf.const_mul δ).add hg).add hfg) hg₂
  have hsplit :
      (∫ x, δ * f x + g x + f x * g x + g x ^ 2 ∂μ) =
        δ * (∫ x, f x ∂μ) + (∫ x, g x ∂μ) +
          (∫ x, f x * g x ∂μ) + ∫ x, g x ^ 2 ∂μ := by
    rw [hadd₃, hadd₂, hadd₁, integral_const_mul]
  calc
    (∫ x, n x ∂μ) ≤
        ∫ x, -c₂ * f x ^ 2 +
          C * (δ * f x + g x + f x * g x + g x ^ 2) ∂μ :=
      integral_mono_ae hn
        ((hf₂.const_mul (-c₂)).add (hsum.const_mul C)) hpoint
    _ = -c₂ * (∫ x, f x ^ 2 ∂μ) +
        C * (δ * (∫ x, f x ∂μ) + (∫ x, g x ∂μ) +
          (∫ x, f x * g x ∂μ) + ∫ x, g x ^ 2 ∂μ) := by
      rw [integral_add (hf₂.const_mul (-c₂)) (hsum.const_mul C),
        integral_const_mul, integral_const_mul, hsplit]

/-! ## Squaring and integrating the pointwise amplitude estimate -/

private lemma integral_square_le_of_pointwise_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f g : α → ℝ}
    (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hg₂ : Integrable (fun x => g x ^ 2) μ)
    {C b P ε : ℝ}
    (hmass : (∫ _ : α, (1 : ℝ) ∂μ) ≤ 1)
    (hgbound : (∫ x, g x ^ 2 ∂μ) ≤ ε ^ 2 * P ^ 2)
    (hpoint : ∀ᵐ x ∂μ, |f x| ≤ C * g x + b * P) :
    (∫ x, f x ^ 2 ∂μ) ≤
      (2 * C ^ 2 * ε ^ 2 + 2 * b ^ 2) * P ^ 2 := by
  have hdom : ∀ᵐ x ∂μ,
      f x ^ 2 ≤ (2 * C ^ 2) * g x ^ 2 + 2 * b ^ 2 * P ^ 2 := by
    filter_upwards [hpoint] with x hx
    have hsq := square_le_twice_squares_of_abs_le hx
    nlinarith [hsq]
  have hInt :
      Integrable (fun x => (2 * C ^ 2) * g x ^ 2 + 2 * b ^ 2 * P ^ 2) μ :=
    (hg₂.const_mul (2 * C ^ 2)).add (integrable_const (2 * b ^ 2 * P ^ 2))
  have hmain :
      (∫ x, f x ^ 2 ∂μ) ≤
        (2 * C ^ 2) * (∫ x, g x ^ 2 ∂μ) +
          (2 * b ^ 2 * P ^ 2) * (∫ _ : α, (1 : ℝ) ∂μ) := by
    calc
      (∫ x, f x ^ 2 ∂μ) ≤
          ∫ x, (2 * C ^ 2) * g x ^ 2 + 2 * b ^ 2 * P ^ 2 ∂μ :=
        integral_mono_ae hf₂ hInt hdom
      _ = (2 * C ^ 2) * (∫ x, g x ^ 2 ∂μ) +
          (2 * b ^ 2 * P ^ 2) * (∫ _ : α, (1 : ℝ) ∂μ) := by
        rw [integral_add (hg₂.const_mul (2 * C ^ 2))
          (integrable_const (2 * b ^ 2 * P ^ 2)),
          integral_const_mul,
          integral_const_eq_mul_integral_one (2 * b ^ 2 * P ^ 2)]
  have hfirst :
      (2 * C ^ 2) * (∫ x, g x ^ 2 ∂μ) ≤
        (2 * C ^ 2) * (ε ^ 2 * P ^ 2) :=
    mul_le_mul_of_nonneg_left hgbound (by positivity)
  have hsecond :
      (2 * b ^ 2 * P ^ 2) * (∫ _ : α, (1 : ℝ) ∂μ) ≤
        2 * b ^ 2 * P ^ 2 := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 2 * b ^ 2 * P ^ 2)
  calc
    (∫ x, f x ^ 2 ∂μ) ≤
        (2 * C ^ 2) * (∫ x, g x ^ 2 ∂μ) +
          (2 * b ^ 2 * P ^ 2) * (∫ _ : α, (1 : ℝ) ∂μ) := hmain
    _ ≤ (2 * C ^ 2) * (ε ^ 2 * P ^ 2) + 2 * b ^ 2 * P ^ 2 :=
      add_le_add hfirst hsecond
    _ = (2 * C ^ 2 * ε ^ 2 + 2 * b ^ 2) * P ^ 2 := by ring

/-! ## Algebra for the amplitude estimate and final absorption -/

private lemma amplitude_small_of_energy_inequality
    {P ε δ C c₂ : ℝ}
    (hP : 0 ≤ P) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hc₂ : 0 < c₂)
    (hδε : δ ≤ ε)
    (hsmall : 2 * C * ε ≤ c₂ / 2)
    (henergy :
      c₂ * P ^ 2 ≤
        6 * C * ε * P +
          C * (δ * P + ε * P + 2 * ε * P ^ 2)) :
    P ≤ 16 * C / c₂ * ε := by
  by_cases hzero : P = 0
  · subst P
    positivity
  have hPpos : 0 < P := by
    by_contra h
    exact hzero (le_antisymm (le_of_not_gt h) hP)
  have hδP : C * (δ * P) ≤ C * (ε * P) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hδε hP) hC
  have hquad :
      (2 * C * ε) * P ^ 2 ≤ (c₂ / 2) * P ^ 2 :=
    mul_le_mul_of_nonneg_right hsmall (sq_nonneg P)
  have hmul :
      (c₂ * P) * P ≤ (16 * C * ε) * P := by
    nlinarith [henergy, hδP, hquad]
  have hlinear : c₂ * P ≤ 16 * C * ε := by
    by_contra h
    have hpos : 0 < (c₂ * P - 16 * C * ε) * P :=
      mul_pos (sub_pos.mpr (lt_of_not_ge h)) hPpos
    nlinarith [hmul]
  calc
    P ≤ (16 * C * ε) / c₂ := by
      apply (le_div_iff₀ hc₂).2
      nlinarith [hlinear]
    _ = 16 * C / c₂ * ε := by ring

/-! ## The large-interval estimate after choosing good endpoints -/

private lemma amplitude_small_of_rate_bounds
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f g n : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hg₂ : Integrable (fun x => g x ^ 2) μ)
    (hn : Integrable n μ)
    {P ε δ C c₂ : ℝ}
    (hP : 0 ≤ P) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hC : 0 ≤ C) (hc₂ : 0 < c₂)
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
    (hmass : (∫ _ : α, (1 : ℝ) ∂μ) ≤ 1)
    (henergy : (∫ x, f x ^ 2 ∂μ) = P ^ 2)
    (hgbound : (∫ x, g x ^ 2 ∂μ) ≤ ε ^ 2 * P ^ 2)
    (hlower : -6 * C * ε * P ≤ ∫ x, n x ∂μ)
    (hpoint : ∀ᵐ x ∂μ,
      n x ≤ -c₂ * f x ^ 2 +
        C * (δ * f x + g x + f x * g x + g x ^ 2))
    (hsmall : 2 * C * ε ≤ c₂ / 2) :
    P ≤ 16 * C / c₂ * ε := by
  have hfInt : Integrable f μ :=
    integrable_of_integrable_square hf hf₂
  have hgInt : Integrable g μ :=
    integrable_of_integrable_square hg hg₂
  have hfg : Integrable (fun x => f x * g x) μ :=
    integrable_product_of_integrable_squares hf hg hf₂ hg₂
  have hupper :=
    integral_rate_upper_bound hfInt hgInt hf₂ hg₂ hfg hn hpoint
  obtain ⟨ha, hd, had, hd₂⟩ :=
    four_integral_bounds_of_square_bounds hf hg hf₂ hg₂
      hP hε hε₁ hmass (le_of_eq henergy) hgbound
  have hδf :
      δ * (∫ x, f x ∂μ) ≤ δ * P :=
    mul_le_mul_of_nonneg_left ha hδ
  have herr :
      C * (δ * (∫ x, f x ∂μ) + (∫ x, g x ∂μ) +
        (∫ x, f x * g x ∂μ) + ∫ x, g x ^ 2 ∂μ) ≤
      C * (δ * P + ε * P + ε * P ^ 2 + ε * P ^ 2) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add hδf hd) had) hd₂) hC
  have hraw :
      c₂ * P ^ 2 ≤
        6 * C * ε * P +
          C * (δ * P + ε * P + 2 * ε * P ^ 2) := by
    rw [henergy] at hupper
    nlinarith [hupper, hlower, herr]
  exact amplitude_small_of_energy_inequality
    hP hε.le hC hc₂ hδε hsmall hraw

private lemma contraction_coefficient_lt_one
    {C ε b : ℝ}
    (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 4)
    (hε : 2 * C ^ 2 * ε ^ 2 ≤ 1 / 4) :
    2 * C ^ 2 * ε ^ 2 + 2 * b ^ 2 < 1 := by
  have hb₂ : b ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    nlinarith
  nlinarith

private lemma energy_eq_zero_of_contraction
    {E q : ℝ} (hE : 0 ≤ E) (hq : q < 1) (hcontract : E ≤ q * E) :
    E = 0 := by
  apply le_antisymm ?_ hE
  by_contra h
  have hpos : 0 < E := lt_of_not_ge h
  have hstrict : q * E < E := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hq hpos
  exact (not_lt_of_ge hcontract) hstrict

private lemma energy_eq_zero_of_pointwise_control
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f g : α → ℝ}
    (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hg₂ : Integrable (fun x => g x ^ 2) μ)
    {C b P ε : ℝ}
    (hmass : (∫ _ : α, (1 : ℝ) ∂μ) ≤ 1)
    (henergy : (∫ x, f x ^ 2 ∂μ) = P ^ 2)
    (hgbound : (∫ x, g x ^ 2 ∂μ) ≤ ε ^ 2 * P ^ 2)
    (hpoint : ∀ᵐ x ∂μ, |f x| ≤ C * g x + b * P)
    (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 4)
    (hε : 2 * C ^ 2 * ε ^ 2 ≤ 1 / 4) :
    (∫ x, f x ^ 2 ∂μ) = 0 := by
  have hcontract :
      (∫ x, f x ^ 2 ∂μ) ≤
        (2 * C ^ 2 * ε ^ 2 + 2 * b ^ 2) * (∫ x, f x ^ 2 ∂μ) := by
    calc
      (∫ x, f x ^ 2 ∂μ) ≤
          (2 * C ^ 2 * ε ^ 2 + 2 * b ^ 2) * P ^ 2 :=
        integral_square_le_of_pointwise_bound hf₂ hg₂ hmass hgbound hpoint
      _ = (2 * C ^ 2 * ε ^ 2 + 2 * b ^ 2) *
          (∫ x, f x ^ 2 ∂μ) := by
        rw [henergy]
  exact energy_eq_zero_of_contraction
    (integral_nonneg (fun x => sq_nonneg (f x)))
    (contraction_coefficient_lt_one hb₀ hb hε) hcontract

private lemma middle_energy_eq_zero_of_isEmpty
    {ι : Type*} [Fintype ι] [IsEmpty ι] (a : ℝ → ι → ℂ) :
    ∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖a t‖ ^ 2 = 0 := by
  have ha : a = fun _ => (0 : ι → ℂ) := by
    funext t i
    exact isEmptyElim i
  simp [ha]

/-! ## Data for the remaining analytic estimate -/

private structure AmplitudeSystem
    (ι : Type*) [Fintype ι] (C c₂ δ : ℝ) where
  a : ℝ → ι → ℂ
  d : ℝ → ℝ
  a_sq : IntegrableOn (fun t => ‖a t‖ ^ 2) (Icc 0 1)
  a_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 1))
  d_sq : IntegrableOn (fun t => d t ^ 2) (Icc 0 1)
  d_meas : AEStronglyMeasurable d (volume.restrict (Icc 0 1))
  d_nonneg : ∀ t, 0 ≤ d t
  J₀ : ℝ → ℝ
  N₀ : ℝ → ℝ
  J₁ : ι → ℝ → ℂ
  N₁ : ι → ℝ → ℂ
  J₂ : ι → ℝ → ℂ
  N₂ : ι → ℝ → ℂ
  N₀_int : IntervalIntegrable N₀ volume 0 1
  N₁_int : ∀ i, IntervalIntegrable (N₁ i) volume 0 1
  N₂_int : ∀ i, IntervalIntegrable (N₂ i) volume 0 1
  J₀_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc s 1,
    J₀ t - J₀ s = ∫ r in s..t, N₀ r
  J₁_eq : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc s 1,
    J₁ i t - J₁ i s = ∫ r in s..t, N₁ i r
  J₂_eq : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc s 1,
    J₂ i t - J₂ i s = ∫ r in s..t, N₂ i r
  J₀_bound : ∀ t, |J₀ t| ≤ C * d t
  J₁_bound : ∀ i t, ‖J₁ i t‖ ≤ C * d t
  J₂_bound : ∀ i t, ‖J₂ i t - a t i‖ ≤ C * d t
  N₀_bound : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
    N₀ t ≤ -c₂ * ‖a t‖ ^ 2 +
      C * (δ * ‖a t‖ + d t + ‖a t‖ * d t + d t ^ 2)
  N₁_bound : ∀ i, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
    ‖N₁ i t - a t i‖ ≤
      C * (δ * ‖a t‖ + ‖a t‖ ^ 2 + d t + ‖a t‖ * d t + d t ^ 2)
  N₂_bound : ∀ i, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
    ‖N₂ i t‖ ≤
      C * (‖a t‖ + ‖a t‖ ^ 2 + d t + ‖a t‖ * d t + d t ^ 2)

/-! ## Integrability of the system's lower-order terms -/

private lemma system_amplitude_integrable
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ) :
    IntegrableOn (fun t => ‖S.a t‖) (Icc (0 : ℝ) 1) := by
  exact integrable_of_integrable_square S.a_meas.norm S.a_sq

private lemma system_distance_integrable
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ) :
    IntegrableOn S.d (Icc (0 : ℝ) 1) := by
  exact integrable_of_integrable_square S.d_meas S.d_sq

private lemma system_product_integrable
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ) :
    IntegrableOn (fun t => ‖S.a t‖ * S.d t) (Icc (0 : ℝ) 1) := by
  exact integrable_product_of_integrable_squares
    S.a_meas.norm S.d_meas S.a_sq S.d_sq

private lemma system_coordinate_integrable
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ) (i : ι) :
    IntegrableOn (fun t => S.a t i) (Icc (0 : ℝ) 1) := by
  refine (system_amplitude_integrable S).mono'
    ((continuous_apply i).comp_aestronglyMeasurable S.a_meas) ?_
  exact Eventually.of_forall (fun t => norm_le_pi_norm (S.a t) i)

private lemma system_N₀_error_integrable
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ) :
    IntegrableOn
      (fun t => C * (δ * ‖S.a t‖ + S.d t + ‖S.a t‖ * S.d t + S.d t ^ 2))
      (Icc (0 : ℝ) 1) := by
  have hsum :
      IntegrableOn
        (fun t => δ * ‖S.a t‖ + S.d t + ‖S.a t‖ * S.d t + S.d t ^ 2)
        (Icc (0 : ℝ) 1) :=
    ((((system_amplitude_integrable S).const_mul δ).add
      (system_distance_integrable S)).add
      (system_product_integrable S)).add S.d_sq
  exact hsum.const_mul C

private lemma system_N₁_error_integrable
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ) :
    IntegrableOn
      (fun t => C *
        (δ * ‖S.a t‖ + ‖S.a t‖ ^ 2 + S.d t + ‖S.a t‖ * S.d t + S.d t ^ 2))
      (Icc (0 : ℝ) 1) := by
  have hsum :
      IntegrableOn
        (fun t =>
          δ * ‖S.a t‖ + ‖S.a t‖ ^ 2 + S.d t + ‖S.a t‖ * S.d t + S.d t ^ 2)
        (Icc (0 : ℝ) 1) :=
    (((((system_amplitude_integrable S).const_mul δ).add S.a_sq).add
      (system_distance_integrable S)).add
      (system_product_integrable S)).add S.d_sq
  exact hsum.const_mul C

private lemma system_N₂_error_integrable
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ) :
    IntegrableOn
      (fun t => C *
        (‖S.a t‖ + ‖S.a t‖ ^ 2 + S.d t + ‖S.a t‖ * S.d t + S.d t ^ 2))
      (Icc (0 : ℝ) 1) := by
  have hsum :
      IntegrableOn
        (fun t =>
          ‖S.a t‖ + ‖S.a t‖ ^ 2 + S.d t + ‖S.a t‖ * S.d t + S.d t ^ 2)
        (Icc (0 : ℝ) 1) :=
    ((((system_amplitude_integrable S).add S.a_sq).add
      (system_distance_integrable S)).add
      (system_product_integrable S)).add S.d_sq
  exact hsum.const_mul C

/-! ## Good endpoints surrounding the middle interval -/

private lemma system_exists_good_endpoints
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ)
    {ε N : ℝ} (hε : 0 < ε) (hN : 0 < N)
    (hsmall :
      (∫ r in Icc (0 : ℝ) 1, S.d r ^ 2) ≤ ε ^ 2 * N ^ 2) :
    ∃ s ∈ Icc (0 : ℝ) (1 / 8),
      ∃ t ∈ Icc (7 / 8 : ℝ) 1,
        S.d s ≤ 3 * ε * N ∧ S.d t ≤ 3 * ε * N := by
  have hB : 0 ≤ 3 * ε * N := by positivity
  have hpos : 0 < ε ^ 2 * N ^ 2 :=
    mul_pos (sq_pos_of_pos hε) (sq_pos_of_pos hN)
  have hleftSub : Icc (0 : ℝ) (1 / 8) ⊆ Icc (0 : ℝ) 1 := by
    intro r hr
    exact ⟨hr.1, hr.2.trans (by norm_num)⟩
  have hrightSub : Icc (7 / 8 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    intro r hr
    exact ⟨le_trans (by norm_num) hr.1, hr.2⟩
  have hleft :
      (∫ r in Icc (0 : ℝ) (1 / 8), S.d r ^ 2) ≤ ε ^ 2 * N ^ 2 :=
    (square_integral_mono_Icc (s := 0) (t := 1 / 8)
      S.d_sq (by norm_num) (by norm_num)).trans hsmall
  have hright :
      (∫ r in Icc (7 / 8 : ℝ) 1, S.d r ^ 2) ≤ ε ^ 2 * N ^ 2 :=
    (square_integral_mono_Icc (s := 7 / 8) (t := 1)
      S.d_sq (by norm_num) (by norm_num)).trans hsmall
  obtain ⟨s, hs, hds⟩ :=
    exists_good_point_on_Icc
      (d := S.d) (u := 0) (v := 1 / 8) (B := 3 * ε * N)
      (by norm_num) (S.d_sq.mono_set hleftSub) hB (by
        nlinarith [hleft, hpos])
  obtain ⟨t, ht, hdt⟩ :=
    exists_good_point_on_Icc
      (d := S.d) (u := 7 / 8) (v := 1) (B := 3 * ε * N)
      (by norm_num) (S.d_sq.mono_set hrightSub) hB (by
        nlinarith [hright, hpos])
  refine ⟨s, hs, t, ht, ?_, ?_⟩
  · exact (le_abs_self (S.d s)).trans hds.le
  · exact (le_abs_self (S.d t)).trans hdt.le

/-! ## Endpoint estimates from the integral identities -/

private lemma system_J₀_integral_lower_bound
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc s 1) :
    -C * (S.d t + S.d s) ≤ ∫ r in s..t, S.N₀ r := by
  rw [← S.J₀_eq s hs t ht]
  have hleft := (abs_le.mp (S.J₀_bound t)).1
  have hright := (abs_le.mp (S.J₀_bound s)).2
  nlinarith

private lemma system_J₁_integral_bound
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ)
    (i : ι) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc s 1) :
    ‖∫ r in s..t, S.N₁ i r‖ ≤ C * (S.d t + S.d s) := by
  rw [← S.J₁_eq i s hs t ht]
  calc
    ‖S.J₁ i t - S.J₁ i s‖ ≤ ‖S.J₁ i t‖ + ‖S.J₁ i s‖ :=
      norm_sub_le _ _
    _ ≤ C * S.d t + C * S.d s :=
      add_le_add (S.J₁_bound i t) (S.J₁_bound i s)
    _ = C * (S.d t + S.d s) := by ring

private lemma system_amplitude_difference_bound
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ)
    (i : ι) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc s 1) :
    ‖S.a t i - S.a s i‖ ≤
      C * (S.d t + S.d s) + ‖∫ r in s..t, S.N₂ i r‖ := by
  have hdecomp :
      S.a t i - S.a s i =
        (S.a t i - S.J₂ i t) +
          (S.J₂ i t - S.J₂ i s) + (S.J₂ i s - S.a s i) := by
    abel
  have htbound : ‖S.a t i - S.J₂ i t‖ ≤ C * S.d t := by
    calc
      ‖S.a t i - S.J₂ i t‖ = ‖S.J₂ i t - S.a t i‖ := norm_sub_rev _ _
      _ ≤ C * S.d t := S.J₂_bound i t
  calc
    ‖S.a t i - S.a s i‖ ≤
        ‖S.a t i - S.J₂ i t‖ +
          ‖S.J₂ i t - S.J₂ i s‖ + ‖S.J₂ i s - S.a s i‖ := by
      rw [hdecomp]
      exact (norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C * S.d t + ‖S.J₂ i t - S.J₂ i s‖ + C * S.d s :=
      add_le_add (add_le_add htbound le_rfl) (S.J₂_bound i s)
    _ = C * (S.d t + S.d s) + ‖∫ r in s..t, S.N₂ i r‖ := by
      rw [S.J₂_eq i s hs t ht]
      ring

/-! ## Mean and rate bounds on arbitrary subintervals -/

private lemma system_coordinate_mean_bound
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ)
    (i : ι) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc s 1) :
    ‖∫ r in Icc s t, S.a r i‖ ≤
      C * (S.d t + S.d s) +
        ∫ r in Icc s t,
          C * (δ * ‖S.a r‖ + ‖S.a r‖ ^ 2 + S.d r +
            ‖S.a r‖ * S.d r + S.d r ^ 2) := by
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := by
    intro r hr
    exact ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have ha : IntegrableOn (fun r => S.a r i) (Icc s t) :=
    (system_coordinate_integrable S i).mono_set hsub
  have hNFull : IntegrableOn (S.N₁ i) (Icc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by norm_num : (0 : ℝ) ≤ 1)).mp (S.N₁_int i)
  have hN : IntegrableOn (S.N₁ i) (Icc s t) :=
    hNFull.mono_set hsub
  have herror :
      ‖∫ r in Icc s t, S.N₁ i r - S.a r i‖ ≤
        ∫ r in Icc s t,
          C * (δ * ‖S.a r‖ + ‖S.a r‖ ^ 2 + S.d r +
            ‖S.a r‖ * S.d r + S.d r ^ 2) := by
    apply norm_integral_le_of_norm_le
      ((system_N₁_error_integrable S).mono_set hsub)
    exact (ae_mono (Measure.restrict_mono hsub le_rfl)) (S.N₁_bound i)
  have hIntegral :
      (∫ r in s..t, S.N₁ i r) = ∫ r in Icc s t, S.N₁ i r := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]
  have hJ :
      ‖∫ r in Icc s t, S.N₁ i r‖ ≤ C * (S.d t + S.d s) := by
    rw [← hIntegral]
    exact system_J₁_integral_bound S i hs ht
  calc
    ‖∫ r in Icc s t, S.a r i‖ =
        ‖(∫ r in Icc s t, S.N₁ i r) -
          ∫ r in Icc s t, S.N₁ i r - S.a r i‖ := by
      rw [integral_sub hN ha]
      congr 1 <;> abel
    _ ≤ ‖∫ r in Icc s t, S.N₁ i r‖ +
        ‖∫ r in Icc s t, S.N₁ i r - S.a r i‖ :=
      norm_sub_le _ _
    _ ≤ C * (S.d t + S.d s) +
        ∫ r in Icc s t,
          C * (δ * ‖S.a r‖ + ‖S.a r‖ ^ 2 + S.d r +
            ‖S.a r‖ * S.d r + S.d r ^ 2) :=
      add_le_add hJ herror

private lemma system_N₂_integral_upper_bound
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ)
    (i : ι) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc s 1) :
    ‖∫ r in s..t, S.N₂ i r‖ ≤
      ∫ r in Icc s t,
        C * (‖S.a r‖ + ‖S.a r‖ ^ 2 + S.d r +
          ‖S.a r‖ * S.d r + S.d r ^ 2) := by
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := by
    intro r hr
    exact ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have hIntegral :
      (∫ r in s..t, S.N₂ i r) = ∫ r in Icc s t, S.N₂ i r := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]
  rw [hIntegral]
  apply norm_integral_le_of_norm_le
    ((system_N₂_error_integrable S).mono_set hsub)
  exact (ae_mono (Measure.restrict_mono hsub le_rfl)) (S.N₂_bound i)

/-! ## Applying the scalar estimate on a good large interval -/

private lemma system_amplitude_small_on_interval
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ)
    (hC : 0 < C) (hc₂ : 0 < c₂)
    {ε P s t : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδε : δ ≤ ε)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc s 1)
    (hP : 0 ≤ P)
    (henergy : (∫ r in Icc s t, ‖S.a r‖ ^ 2) = P ^ 2)
    (hgbound : (∫ r in Icc s t, S.d r ^ 2) ≤ ε ^ 2 * P ^ 2)
    (hds : S.d s ≤ 3 * ε * P) (hdt : S.d t ≤ 3 * ε * P)
    (hsmall : 2 * C * ε ≤ c₂ / 2) :
    P ≤ 16 * C / c₂ * ε := by
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := by
    intro r hr
    exact ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have hf :
      AEStronglyMeasurable (fun r => ‖S.a r‖) (volume.restrict (Icc s t)) :=
    ((system_amplitude_integrable S).mono_set hsub).aestronglyMeasurable
  have hg :
      AEStronglyMeasurable S.d (volume.restrict (Icc s t)) :=
    ((system_distance_integrable S).mono_set hsub).aestronglyMeasurable
  have hnFull : IntegrableOn S.N₀ (Icc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by norm_num : (0 : ℝ) ≤ 1)).mp S.N₀_int
  have hn : IntegrableOn S.N₀ (Icc s t) :=
    hnFull.mono_set hsub
  have hmass : (∫ _ in Icc s t, (1 : ℝ)) ≤ 1 := by
    rw [integral_one_Icc s t ht.1]
    linarith [hs.1, ht.2]
  have hpoint : ∀ᵐ r ∂volume.restrict (Icc s t),
      S.N₀ r ≤ -c₂ * ‖S.a r‖ ^ 2 +
        C * (δ * ‖S.a r‖ + S.d r + ‖S.a r‖ * S.d r + S.d r ^ 2) :=
    (ae_mono (Measure.restrict_mono hsub le_rfl)) S.N₀_bound
  have hJ := system_J₀_integral_lower_bound S hs ht
  have hIntegral :
      (∫ r in s..t, S.N₀ r) = ∫ r in Icc s t, S.N₀ r := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]
  rw [hIntegral] at hJ
  have hsum : S.d t + S.d s ≤ 6 * ε * P := by
    linarith
  have hsumC := mul_le_mul_of_nonneg_left hsum hC.le
  have hlower :
      -6 * C * ε * P ≤ ∫ r in Icc s t, S.N₀ r := by
    nlinarith [hJ, hsumC]
  exact amplitude_small_of_rate_bounds
    hf hg (S.a_sq.mono_set hsub) (S.d_sq.mono_set hsub) hn
    hP hε hε₁ hC.le hc₂ hδ hδε hmass henergy hgbound
    hlower hpoint hsmall

/-! ## Recovering a point from a mean and an oscillation estimate -/

private lemma norm_mul_length_le_mean_add_oscillation
    {f : ℝ → ℂ} {u v : ℝ}
    (hf : IntegrableOn f (Icc u v)) (huv : u ≤ v) (z : ℂ) :
    (v - u) * ‖z‖ ≤
      ‖∫ x in Icc u v, f x‖ + ∫ x in Icc u v, ‖z - f x‖ := by
  have hz : IntegrableOn (fun _ : ℝ => z) (Icc u v) :=
    integrable_const z
  have hmass : (volume.restrict (Icc u v)).real univ = v - u := by
    simpa only [integral_const, smul_eq_mul, mul_one] using
      integral_one_Icc u v huv
  calc
    (v - u) * ‖z‖ = ‖∫ _ in Icc u v, z‖ := by
      rw [integral_const, hmass, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr huv)]
    _ = ‖(∫ x in Icc u v, f x) +
        ∫ x in Icc u v, z - f x‖ := by
      rw [integral_sub hz hf]
      congr 1 <;> abel
    _ ≤ ‖∫ x in Icc u v, f x‖ +
        ‖∫ x in Icc u v, z - f x‖ :=
      norm_add_le _ _
    _ ≤ ‖∫ x in Icc u v, f x‖ +
        ∫ x in Icc u v, ‖z - f x‖ :=
      add_le_add le_rfl (norm_integral_le_integral_norm _)

private lemma norm_le_of_interval_mean_and_oscillation
    {f : ℝ → ℂ} {g : ℝ → ℝ} {u v : ℝ} {z : ℂ}
    (hf : IntegrableOn f (Icc u v))
    (hg : IntegrableOn g (Icc u v))
    (huv : u < v)
    {C A B D : ℝ} (hC : 0 ≤ C)
    (hmean : ‖∫ x in Icc u v, f x‖ ≤ A * (v - u))
    (hgmean : (∫ x in Icc u v, g x) ≤ B * (v - u))
    (hosc : ∀ x ∈ Icc u v, ‖z - f x‖ ≤ D + C * g x) :
    ‖z‖ ≤ A + D + C * B := by
  have hz : IntegrableOn (fun _ : ℝ => z) (Icc u v) :=
    integrable_const z
  have hDom : IntegrableOn (fun x => D + C * g x) (Icc u v) :=
    (integrable_const D).add (hg.const_mul C)
  have hoscInt :
      (∫ x in Icc u v, ‖z - f x‖) ≤
        D * (v - u) + C * (∫ x in Icc u v, g x) := by
    calc
      (∫ x in Icc u v, ‖z - f x‖) ≤
          ∫ x in Icc u v, D + C * g x := by
        apply integral_mono_ae (hz.sub hf).norm hDom
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact hosc x hx
      _ = D * (v - u) + C * (∫ x in Icc u v, g x) := by
        rw [integral_add (integrable_const D) (hg.const_mul C),
          integral_const_eq_mul_integral_one D,
          integral_one_Icc u v huv.le, integral_const_mul]
  have hmass := norm_mul_length_le_mean_add_oscillation hf huv.le z
  have hscaled := mul_le_mul_of_nonneg_left hgmean hC
  by_contra h
  have hpos : 0 < (‖z‖ - (A + D + C * B)) * (v - u) :=
    mul_pos (sub_pos.mpr (lt_of_not_ge h)) (sub_pos.mpr huv)
  nlinarith [hmass, hmean, hoscInt, hscaled]

/-! ## Geometry of one-sided short windows -/

private lemma exists_one_sided_endpoint_windows
    {s t r ℓ : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 8))
    (ht : t ∈ Icc (7 / 8 : ℝ) 1)
    (hr : r ∈ Icc s t)
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 8) :
    ∃ p q : ℝ,
      Icc p (p + ℓ / 4) ⊆ Icc s t ∧
      Icc q (q + ℓ / 4) ⊆ Icc s t ∧
      ∀ u ∈ Icc p (p + ℓ / 4),
        ∀ v ∈ Icc q (q + ℓ / 4),
          ℓ / 2 ≤ v - u ∧ v - u ≤ ℓ ∧
          ∀ x ∈ Icc u v, |r - x| ≤ 2 * ℓ := by
  by_cases hrhalf : r ≤ 1 / 2
  · refine ⟨r + ℓ / 4, r + ℓ, ?_, ?_, ?_⟩
    · intro x hx
      constructor
      · linarith [hx.1, hr.1]
      · linarith [hx.2, ht.1]
    · intro x hx
      constructor
      · linarith [hx.1, hr.1]
      · linarith [hx.2, ht.1]
    · intro u hu v hv
      refine ⟨?_, ?_, ?_⟩
      · linarith [hu.2, hv.1]
      · linarith [hu.1, hv.2]
      · intro x hx
        apply abs_le.mpr
        constructor <;> linarith [hu.1, hv.2, hx.1, hx.2]
  · have hrhalf' : 1 / 2 < r := lt_of_not_ge hrhalf
    refine ⟨r - 5 * ℓ / 4, r - ℓ / 2, ?_, ?_, ?_⟩
    · intro x hx
      constructor
      · linarith [hx.1, hs.2]
      · linarith [hx.2, hr.2]
    · intro x hx
      constructor
      · linarith [hx.1, hs.2]
      · linarith [hx.2, hr.2]
    · intro u hu v hv
      refine ⟨?_, ?_, ?_⟩
      · linarith [hu.2, hv.1]
      · linarith [hu.1, hv.2]
      · intro x hx
        apply abs_le.mpr
        constructor <;> linarith [hu.1, hv.2, hx.1, hx.2]

/-! ## Good points from the first-moment bound -/

private lemma system_exists_distance_good_point
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ)
    {s t u v ε P : ℝ}
    (houter : Icc s t ⊆ Icc (0 : ℝ) 1)
    (hsub : Icc u v ⊆ Icc s t)
    (huv : u < v) (hε : 0 < ε) (hP : 0 < P)
    (hgbound : (∫ x in Icc s t, S.d x ^ 2) ≤ ε ^ 2 * P ^ 2) :
    ∃ x ∈ Icc u v, S.d x < 2 * ε * P / (v - u) := by
  have hu : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
  have hv : v ∈ Icc u v := ⟨huv.le, le_rfl⟩
  have hsub01 : Icc u v ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact houter (hsub hx)
  have hu01 := hsub01 hu
  have hv01 := hsub01 hv
  have hd₂ : IntegrableOn (fun x => S.d x ^ 2) (Icc u v) :=
    S.d_sq.mono_set hsub01
  have hd : IntegrableOn S.d (Icc u v) :=
    (system_distance_integrable S).mono_set hsub01
  have hsq :
      (∫ x in Icc u v, S.d x ^ 2) ≤ ε ^ 2 * P ^ 2 :=
    (square_integral_mono_Icc
      (s := u) (t := v) (S.d_sq.mono_set houter)
      (hsub hu).1 (hsub hv).2).trans hgbound
  have hmass : (∫ _ in Icc u v, (1 : ℝ)) ≤ 1 := by
    rw [integral_one_Icc u v huv.le]
    linarith [hu01.1, hv01.2]
  have hlinear : (∫ x in Icc u v, S.d x) ≤ ε * P :=
    integral_le_of_square_integral_le hd.aestronglyMeasurable hd₂
      (mul_nonneg hε.le hP.le) hmass
      (by simpa only [mul_pow] using hsq)
  have hcancel :
      (2 * ε * P / (v - u)) * (v - u) = 2 * ε * P :=
    div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr huv))
  have hlt :
      (∫ x in Icc u v, S.d x) <
        ∫ _ in Icc u v, (2 * ε * P / (v - u)) := by
    rw [integral_const_eq_mul_integral_one,
      integral_one_Icc u v huv.le, hcancel]
    have hpos : 0 < ε * P := mul_pos hε hP
    linarith
  exact exists_good_point_of_integral_lt
    (ae_restrict_mem measurableSet_Icc) hd (integrable_const _) hlt

/-! ## Selecting both good endpoints in a short window -/

private lemma system_exists_good_short_window
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ)
    {s t r ℓ ε P : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 8))
    (ht : t ∈ Icc (7 / 8 : ℝ) 1)
    (hr : r ∈ Icc s t)
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 8)
    (hε : 0 < ε) (hP : 0 < P)
    (hgbound : (∫ x in Icc s t, S.d x ^ 2) ≤ ε ^ 2 * P ^ 2) :
    ∃ u v : ℝ, u < v ∧ Icc u v ⊆ Icc s t ∧
      ℓ / 2 ≤ v - u ∧ v - u ≤ ℓ ∧
      S.d u ≤ 8 * ε * P / ℓ ∧
      S.d v ≤ 8 * ε * P / ℓ ∧
      ∀ x ∈ Icc u v, |r - x| ≤ 2 * ℓ := by
  have houter : Icc s t ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
  obtain ⟨p, q, hpSub, hqSub, hgeometry⟩ :=
    exists_one_sided_endpoint_windows hs ht hr hℓ hℓ₁
  have hp : p < p + ℓ / 4 := by linarith
  have hq : q < q + ℓ / 4 := by linarith
  obtain ⟨u, hu, hdu⟩ :=
    system_exists_distance_good_point S houter hpSub hp hε hP hgbound
  obtain ⟨v, hv, hdv⟩ :=
    system_exists_distance_good_point S houter hqSub hq hε hP hgbound
  have hscale (b : ℝ) :
      2 * ε * P / (b + ℓ / 4 - b) = 8 * ε * P / ℓ := by
    have hlen : b + ℓ / 4 - b = ℓ / 4 := by ring
    rw [hlen]
    field_simp [ne_of_gt hℓ] <;> ring
  rw [hscale p] at hdu
  rw [hscale q] at hdv
  have hgeom := hgeometry u hu v hv
  refine ⟨u, v, ?_, ?_, hgeom.1, hgeom.2.1, hdu.le, hdv.le, hgeom.2.2⟩
  · linarith [hgeom.1]
  · intro x hx
    exact ⟨(hpSub hu).1.trans hx.1, hx.2.trans (hqSub hv).2⟩

/-! ## The zero-energy case -/

private lemma system_zero_energy_window_control
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ)
    {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc s 1)
    (ha0 : (∫ y in Icc s t, ‖S.a y‖ ^ 2) = 0)
    (hd0 : (∫ y in Icc s t, S.d y ^ 2) = 0) :
    (∫ y in Icc s t, S.d y) = 0 ∧
      (∀ i : ι, (∫ y in Icc s t, S.a y i) = 0) ∧
      ∀ (i : ι) (r : ℝ), r ∈ Icc s t →
        ∀ x ∈ Icc s t,
          ‖S.a r i - S.a x i‖ ≤ C * S.d r + C * S.d x := by
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := by
    intro y hy
    exact ⟨hs.1.trans hy.1, hy.2.trans ht.2⟩
  have ha₂ae : ∀ᵐ y ∂volume.restrict (Icc s t), ‖S.a y‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun y => sq_nonneg ‖S.a y‖) (S.a_sq.mono_set hsub)).mp ha0
  have hd₂ae : ∀ᵐ y ∂volume.restrict (Icc s t), S.d y ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun y => sq_nonneg (S.d y)) (S.d_sq.mono_set hsub)).mp hd0
  have haae : ∀ᵐ y ∂volume.restrict (Icc s t), S.a y = 0 := by
    filter_upwards [ha₂ae] with y hy
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy)
  have hdae : ∀ᵐ y ∂volume.restrict (Icc s t), S.d y = 0 := by
    filter_upwards [hd₂ae] with y hy
    exact sq_eq_zero_iff.mp hy
  have hNzero (i : ι) :
      ∀ᵐ y ∂volume.restrict (Icc s t), S.N₂ i y = 0 := by
    have hNb :=
      (ae_mono (Measure.restrict_mono hsub le_rfl)) (S.N₂_bound i)
    filter_upwards [hNb, haae, hdae] with y hy hay hdy
    apply norm_eq_zero.mp
    apply le_antisymm ?_ (norm_nonneg _)
    simpa [hay, hdy] using hy
  have hJ (i : ι) (r : ℝ) (hr : r ∈ Icc s t) :
      S.J₂ i r = S.J₂ i s := by
    have hsrsub : Icc s r ⊆ Icc s t := by
      intro y hy
      exact ⟨hy.1, hy.2.trans hr.2⟩
    have hint : (∫ y in s..r, S.N₂ i y) = 0 := by
      rw [intervalIntegral.integral_of_le hr.1,
        ← integral_Icc_eq_integral_Ioc]
      have hzero :=
        (ae_mono (Measure.restrict_mono hsrsub le_rfl)) (hNzero i)
      simpa using integral_congr_ae hzero
    have heq := S.J₂_eq i s hs r ⟨hr.1, hr.2.trans ht.2⟩
    rw [hint] at heq
    exact sub_eq_zero.mp heq
  refine ⟨?_, ?_, ?_⟩
  · simpa using integral_congr_ae hdae
  · intro i
    have hcoord : ∀ᵐ y ∂volume.restrict (Icc s t), S.a y i = 0 := by
      filter_upwards [haae] with y hy
      exact congrFun hy i
    simpa using integral_congr_ae hcoord
  · intro i r hr x hx
    have hdecomp :
        S.a r i - S.a x i =
          (S.a r i - S.J₂ i r) + (S.J₂ i x - S.a x i) := by
      rw [hJ i r hr, hJ i x hx]
      abel
    have hrbound : ‖S.a r i - S.J₂ i r‖ ≤ C * S.d r := by
      rw [norm_sub_rev]
      exact S.J₂_bound i r
    calc
      ‖S.a r i - S.a x i‖ =
          ‖(S.a r i - S.J₂ i r) + (S.J₂ i x - S.a x i)‖ :=
        congrArg norm hdecomp
      _ ≤ ‖S.a r i - S.J₂ i r‖ + ‖S.J₂ i x - S.a x i‖ :=
        norm_add_le _ _
      _ ≤ C * S.d r + C * S.d x :=
        add_le_add hrbound (S.J₂_bound i x)

/-! ## Uniform error bounds on subintervals -/

private lemma system_subinterval_integral_bounds
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ)
    {s t u v ε P : ℝ}
    (houter : Icc s t ⊆ Icc (0 : ℝ) 1)
    (hsub : Icc u v ⊆ Icc s t)
    (huv : u ≤ v)
    (hP : 0 ≤ P) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (henergy : (∫ x in Icc s t, ‖S.a x‖ ^ 2) = P ^ 2)
    (hgbound : (∫ x in Icc s t, S.d x ^ 2) ≤ ε ^ 2 * P ^ 2) :
    (∫ x in Icc u v, ‖S.a x‖) ≤ P ∧
      (∫ x in Icc u v, S.d x) ≤ ε * P ∧
      (∫ x in Icc u v, ‖S.a x‖ * S.d x) ≤ ε * P ^ 2 ∧
      (∫ x in Icc u v, S.d x ^ 2) ≤ ε * P ^ 2 ∧
      (∫ x in Icc u v, ‖S.a x‖ ^ 2) ≤ P ^ 2 := by
  have hu : u ∈ Icc u v := ⟨le_rfl, huv⟩
  have hv : v ∈ Icc u v := ⟨huv, le_rfl⟩
  have hsub01 : Icc u v ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact houter (hsub hx)
  have ha₂ :
      (∫ x in Icc u v, ‖S.a x‖ ^ 2) ≤ P ^ 2 :=
    (square_integral_mono_Icc
      (f := fun x => ‖S.a x‖) (S.a_sq.mono_set houter)
      (hsub hu).1 (hsub hv).2).trans (le_of_eq henergy)
  have hd₂ :
      (∫ x in Icc u v, S.d x ^ 2) ≤ ε ^ 2 * P ^ 2 :=
    (square_integral_mono_Icc (S.d_sq.mono_set houter)
      (hsub hu).1 (hsub hv).2).trans hgbound
  have hmass : (∫ _ in Icc u v, (1 : ℝ)) ≤ 1 := by
    rw [integral_one_Icc u v huv]
    linarith [(hsub01 hu).1, (hsub01 hv).2]
  obtain ⟨ha, hd, had, hdd⟩ :=
    four_integral_bounds_of_square_bounds
      ((system_amplitude_integrable S).mono_set hsub01).aestronglyMeasurable
      ((system_distance_integrable S).mono_set hsub01).aestronglyMeasurable
      (S.a_sq.mono_set hsub01) (S.d_sq.mono_set hsub01)
      hP hε hε₁ hmass ha₂ hd₂
  exact ⟨ha, hd, had, hdd, ha₂⟩

private lemma system_subinterval_error_bounds
    {ι : Type*} [Fintype ι] {C c₂ δ : ℝ}
    (S : AmplitudeSystem ι C c₂ δ) (hC : 0 ≤ C)
    {s t u v ε P : ℝ}
    (houter : Icc s t ⊆ Icc (0 : ℝ) 1)
    (hsub : Icc u v ⊆ Icc s t)
    (huv : u ≤ v)
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
    (hP : 0 ≤ P) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (henergy : (∫ x in Icc s t, ‖S.a x‖ ^ 2) = P ^ 2)
    (hgbound : (∫ x in Icc s t, S.d x ^ 2) ≤ ε ^ 2 * P ^ 2)
    (hPsmall : P ≤ 16 * C / c₂ * ε) :
    (∫ x in Icc u v,
      C * (δ * ‖S.a x‖ + ‖S.a x‖ ^ 2 + S.d x +
        ‖S.a x‖ * S.d x + S.d x ^ 2)) ≤
      C * (2 + 3 * (16 * C / c₂)) * ε * P ∧
    (∫ x in Icc u v,
      C * (‖S.a x‖ + ‖S.a x‖ ^ 2 + S.d x +
        ‖S.a x‖ * S.d x + S.d x ^ 2)) ≤
      C * (∫ x in Icc u v, ‖S.a x‖) +
        C * (2 + 3 * (16 * C / c₂)) * ε * P := by
  have hsub01 : Icc u v ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact houter (hsub hx)
  have hf : IntegrableOn (fun x => ‖S.a x‖) (Icc u v) :=
    (system_amplitude_integrable S).mono_set hsub01
  have hf₂ : IntegrableOn (fun x => ‖S.a x‖ ^ 2) (Icc u v) :=
    S.a_sq.mono_set hsub01
  have hg : IntegrableOn S.d (Icc u v) :=
    (system_distance_integrable S).mono_set hsub01
  have hg₂ : IntegrableOn (fun x => S.d x ^ 2) (Icc u v) :=
    S.d_sq.mono_set hsub01
  have hfg : IntegrableOn (fun x => ‖S.a x‖ * S.d x) (Icc u v) :=
    (system_product_integrable S).mono_set hsub01
  obtain ⟨ha, hd, had, hd₂, ha₂⟩ :=
    system_subinterval_integral_bounds S houter hsub huv
      hP hε hε₁ henergy hgbound
  let B : ℝ := 16 * C / c₂
  have hPsmall' : P ≤ B * ε := hPsmall
  have hP₂ : P ^ 2 ≤ B * ε * P := by
    nlinarith only [mul_le_mul_of_nonneg_right hPsmall' hP]
  have hεP₂ : ε * P ^ 2 ≤ P ^ 2 := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hε₁ (sq_nonneg P)
  have hnonlinear :
      (∫ x in Icc u v, ‖S.a x‖ ^ 2) +
        (∫ x in Icc u v, S.d x) +
        (∫ x in Icc u v, ‖S.a x‖ * S.d x) +
        (∫ x in Icc u v, S.d x ^ 2) ≤
      (1 + 3 * B) * ε * P := by
    nlinarith only [ha₂, hd, had, hd₂, hεP₂, hP₂]
  have hδa :
      δ * (∫ x in Icc u v, ‖S.a x‖) ≤ ε * P :=
    (mul_le_mul_of_nonneg_left ha hδ).trans
      (mul_le_mul_of_nonneg_right hδε hP)
  have hsplit (b : ℝ) :
      (∫ x in Icc u v,
        C * (b * ‖S.a x‖ + ‖S.a x‖ ^ 2 + S.d x +
          ‖S.a x‖ * S.d x + S.d x ^ 2)) =
      C * (b * (∫ x in Icc u v, ‖S.a x‖) +
        (∫ x in Icc u v, ‖S.a x‖ ^ 2) +
        (∫ x in Icc u v, S.d x) +
        (∫ x in Icc u v, ‖S.a x‖ * S.d x) +
        (∫ x in Icc u v, S.d x ^ 2)) := by
    have hadd₁ :
        (∫ x in Icc u v, b * ‖S.a x‖ + ‖S.a x‖ ^ 2) =
          (∫ x in Icc u v, b * ‖S.a x‖) +
            ∫ x in Icc u v, ‖S.a x‖ ^ 2 :=
      integral_add (hf.const_mul b) hf₂
    have hadd₂ :
        (∫ x in Icc u v, b * ‖S.a x‖ + ‖S.a x‖ ^ 2 + S.d x) =
          (∫ x in Icc u v, b * ‖S.a x‖ + ‖S.a x‖ ^ 2) +
            ∫ x in Icc u v, S.d x :=
      integral_add ((hf.const_mul b).add hf₂) hg
    have hadd₃ :
        (∫ x in Icc u v,
          b * ‖S.a x‖ + ‖S.a x‖ ^ 2 + S.d x + ‖S.a x‖ * S.d x) =
          (∫ x in Icc u v, b * ‖S.a x‖ + ‖S.a x‖ ^ 2 + S.d x) +
            ∫ x in Icc u v, ‖S.a x‖ * S.d x :=
      integral_add (((hf.const_mul b).add hf₂).add hg) hfg
    have hadd₄ :
        (∫ x in Icc u v,
          b * ‖S.a x‖ + ‖S.a x‖ ^ 2 + S.d x +
            ‖S.a x‖ * S.d x + S.d x ^ 2) =
          (∫ x in Icc u v,
            b * ‖S.a x‖ + ‖S.a x‖ ^ 2 + S.d x + ‖S.a x‖ * S.d x) +
            ∫ x in Icc u v, S.d x ^ 2 :=
      integral_add ((((hf.const_mul b).add hf₂).add hg).add hfg) hg₂
    rw [integral_const_mul, hadd₄, hadd₃, hadd₂, hadd₁, integral_const_mul]
  constructor
  · calc
      (∫ x in Icc u v,
        C * (δ * ‖S.a x‖ + ‖S.a x‖ ^ 2 + S.d x +
          ‖S.a x‖ * S.d x + S.d x ^ 2)) =
          C * (δ * (∫ x in Icc u v, ‖S.a x‖) +
            (∫ x in Icc u v, ‖S.a x‖ ^ 2) +
            (∫ x in Icc u v, S.d x) +
            (∫ x in Icc u v, ‖S.a x‖ * S.d x) +
            (∫ x in Icc u v, S.d x ^ 2)) := hsplit δ
      _ ≤ C * ((2 + 3 * B) * ε * P) := by
        apply mul_le_mul_of_nonneg_left ?_ hC
        nlinarith only [hδa, hnonlinear]
      _ = C * (2 + 3 * (16 * C / c₂)) * ε * P := by
        dsimp [B]
        ring
  · calc
      (∫ x in Icc u v,
        C * (‖S.a x‖ + ‖S.a x‖ ^ 2 + S.d x +
          ‖S.a x‖ * S.d x + S.d x ^ 2)) =
          C * ((∫ x in Icc u v, ‖S.a x‖) +
            (∫ x in Icc u v, ‖S.a x‖ ^ 2) +
            (∫ x in Icc u v, S.d x) +
            (∫ x in Icc u v, ‖S.a x‖ * S.d x) +
            (∫ x in Icc u v, S.d x ^ 2)) := by
        simpa only [one_mul] using hsplit 1
      _ ≤ C * ((∫ x in Icc u v, ‖S.a x‖) +
          (2 + 3 * B) * ε * P) := by
        apply mul_le_mul_of_nonneg_left ?_ hC
        have hεP : 0 ≤ ε * P := mul_nonneg hε.le hP
        nlinarith only [hnonlinear, hεP]
      _ = C * (∫ x in Icc u v, ‖S.a x‖) +
          C * (2 + 3 * (16 * C / c₂)) * ε * P := by
        dsimp [B]
        ring

/-! ## Analytic bounds once the short-window endpoints are supplied -/

private lemma system_short_window_coordinate_bounds
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {C c₂ ℓ : ℝ}
    (hC : 0 < C) (hc₂ : 0 < c₂)
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 8)
    (hscale : 128 * C ^ 2 * ℓ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (δ ε : ℝ), 0 ≤ δ → δ ≤ ε → 0 < ε → ε ≤ 1 →
        ∀ (S : AmplitudeSystem ι C c₂ δ) (s t P : ℝ),
          s ∈ Icc (0 : ℝ) (1 / 8) →
          t ∈ Icc (7 / 8 : ℝ) 1 →
          0 < P →
          (∫ r in Icc s t, ‖S.a r‖ ^ 2) = P ^ 2 →
          (∫ r in Icc s t, S.d r ^ 2) ≤ ε ^ 2 * P ^ 2 →
          P ≤ 16 * C / c₂ * ε →
          ∀ (r u v : ℝ), r ∈ Icc s t →
            u < v → Icc u v ⊆ Icc s t →
            ℓ / 2 ≤ v - u → v - u ≤ ℓ →
            S.d u ≤ 8 * ε * P / ℓ →
            S.d v ≤ 8 * ε * P / ℓ →
            (∀ x ∈ Icc u v, |r - x| ≤ 2 * ℓ) →
            ∀ i : ι,
              ‖∫ x in Icc u v, S.a x i‖ ≤ K * ε * P * (v - u) ∧
              ∀ x ∈ Icc u v,
                ‖S.a r i - S.a x i‖ ≤
                  C * S.d r + C * S.d x + (1 / 8 + K * ε) * P := by
  let B : ℝ := 16 * C / c₂
  let E : ℝ := C * (2 + 3 * B)
  let M : ℝ := 16 * C / ℓ + E
  let K : ℝ := E + (2 / ℓ) * M
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hE : 0 ≤ E := by
    dsimp [E]
    positivity
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hEK : E ≤ K := by
    dsimp [K]
    exact le_add_of_nonneg_right (by positivity)
  have hMK : (2 / ℓ) * M ≤ K := by
    dsimp [K]
    exact le_add_of_nonneg_left hE
  let L : ℝ := Real.sqrt (2 * ℓ)
  have hL : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hLsq : L ^ 2 = 2 * ℓ := Real.sq_sqrt (by positivity)
  have hrootSq : (C * L) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [mul_pow, hLsq]
    nlinarith only [hscale]
  have hroot : C * L ≤ 1 / 8 := by
    by_contra h
    have hgt : (1 / 8 : ℝ) < C * L := lt_of_not_ge h
    have hprod :
        0 < (C * L - 1 / 8) * (C * L + 1 / 8) :=
      mul_pos (sub_pos.mpr hgt) (by positivity)
    nlinarith only [hrootSq, hprod]
  refine ⟨K, hK, ?_⟩
  intro δ ε hδ hδε hε hε₁ S s t P hs ht hP henergy hgbound hPsmall
    r u v hr huv hsub hlen hlen₁ hdu hdv hnear i
  have houter : Icc s t ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
  have hsub01 : Icc u v ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact houter (hsub hx)
  have hu01 : u ∈ Icc (0 : ℝ) 1 :=
    hsub01 ⟨le_rfl, huv.le⟩
  have hv01 : v ∈ Icc (0 : ℝ) 1 :=
    hsub01 ⟨huv.le, le_rfl⟩
  have herrorUV :
      (∫ x in Icc u v,
        C * (δ * ‖S.a x‖ + ‖S.a x‖ ^ 2 + S.d x +
          ‖S.a x‖ * S.d x + S.d x ^ 2)) ≤ E * ε * P :=
    (system_subinterval_error_bounds S hC.le houter hsub huv.le
      hδ hδε hP.le hε hε₁ henergy hgbound hPsmall).1
  have hendpoint :
      C * (S.d v + S.d u) ≤ (16 * C / ℓ) * ε * P := by
    calc
      C * (S.d v + S.d u) ≤
          C * (8 * ε * P / ℓ + 8 * ε * P / ℓ) :=
        mul_le_mul_of_nonneg_left (add_le_add hdv hdu) hC.le
      _ = (16 * C / ℓ) * ε * P := by ring
  have hmean :=
    system_coordinate_mean_bound S i hu01 ⟨huv.le, hv01.2⟩
  have hmeanRaw :
      ‖∫ x in Icc u v, S.a x i‖ ≤ M * ε * P := by
    dsimp [M]
    nlinarith only [hmean, hendpoint, herrorUV]
  have hnormalized : 1 ≤ (2 / ℓ) * (v - u) := by
    calc
      (1 : ℝ) = ℓ / ℓ := (div_self (ne_of_gt hℓ)).symm
      _ ≤ (2 * (v - u)) / ℓ :=
        div_le_div_of_nonneg_right (by linarith only [hlen]) hℓ.le
      _ = (2 / ℓ) * (v - u) := by ring
  have hmeanScale : M * ε * P ≤ K * ε * P * (v - u) := by
    calc
      M * ε * P = (M * ε * P) * 1 := (mul_one _).symm
      _ ≤ (M * ε * P) * ((2 / ℓ) * (v - u)) :=
        mul_le_mul_of_nonneg_left hnormalized (by positivity)
      _ = ((2 / ℓ) * M) * ε * P * (v - u) := by ring
      _ ≤ K * ε * P * (v - u) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hMK hε.le) hP.le)
          (sub_nonneg.mpr huv.le)
  have hordered (w z : ℝ)
      (hw : w ∈ Icc s t) (hz : z ∈ Icc s t)
      (hwz : w ≤ z) (hshort : z - w ≤ 2 * ℓ) :
      ‖S.a z i - S.a w i‖ ≤
        C * S.d z + C * S.d w + (1 / 8 + E * ε) * P := by
    have hseg : Icc w z ⊆ Icc s t := by
      intro x hx
      exact ⟨hw.1.trans hx.1, hx.2.trans hz.2⟩
    have hseg01 : Icc w z ⊆ Icc (0 : ℝ) 1 := by
      intro x hx
      exact houter (hseg hx)
    have hw01 : w ∈ Icc (0 : ℝ) 1 := houter hw
    have hz01 : z ∈ Icc (0 : ℝ) 1 := houter hz
    have haSeg : IntegrableOn (fun x => ‖S.a x‖) (Icc w z) :=
      (system_amplitude_integrable S).mono_set hseg01
    have ha₂Seg :
        (∫ x in Icc w z, ‖S.a x‖ ^ 2) ≤ P ^ 2 :=
      (square_integral_mono_Icc
        (f := fun x => ‖S.a x‖) (S.a_sq.mono_set houter)
        hw.1 hz.2).trans (le_of_eq henergy)
    have hmassSeg : (∫ _ in Icc w z, (1 : ℝ)) ≤ L ^ 2 := by
      rw [integral_one_Icc w z hwz, hLsq]
      exact hshort
    have hlinear : (∫ x in Icc w z, ‖S.a x‖) ≤ L * P :=
      integral_le_of_square_bound_and_mass_le_sq
        haSeg.aestronglyMeasurable (S.a_sq.mono_set hseg01)
        hP hL hmassSeg ha₂Seg
    have hClinear :
        C * (∫ x in Icc w z, ‖S.a x‖) ≤ (1 / 8 : ℝ) * P := by
      calc
        C * (∫ x in Icc w z, ‖S.a x‖) ≤ C * (L * P) :=
          mul_le_mul_of_nonneg_left hlinear hC.le
        _ = (C * L) * P := by ring
        _ ≤ (1 / 8 : ℝ) * P :=
          mul_le_mul_of_nonneg_right hroot hP.le
    have herrorSeg :
        (∫ x in Icc w z,
          C * (‖S.a x‖ + ‖S.a x‖ ^ 2 + S.d x +
            ‖S.a x‖ * S.d x + S.d x ^ 2)) ≤
          C * (∫ x in Icc w z, ‖S.a x‖) + E * ε * P :=
      (system_subinterval_error_bounds S hC.le houter hseg hwz
        hδ hδε hP.le hε hε₁ henergy hgbound hPsmall).2
    have hdiff :=
      system_amplitude_difference_bound S i hw01 ⟨hwz, hz01.2⟩
    have hN₂ :=
      system_N₂_integral_upper_bound S i hw01 ⟨hwz, hz01.2⟩
    nlinarith only [hdiff, hN₂, herrorSeg, hClinear]
  have hEKscale : E * ε * P ≤ K * ε * P :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hEK hε.le) hP.le
  refine ⟨hmeanRaw.trans hmeanScale, ?_⟩
  intro x hx
  rcases le_total r x with hrx | hxr
  · have hshort : x - r ≤ 2 * ℓ := by
      linarith only [(abs_le.mp (hnear x hx)).1]
    have hraw := hordered r x hr (hsub hx) hrx hshort
    rw [norm_sub_rev] at hraw
    nlinarith only [hraw, hEKscale]
  · have hshort : r - x ≤ 2 * ℓ :=
      (abs_le.mp (hnear x hx)).2
    have hraw := hordered x r (hsub hx) hr hxr hshort
    nlinarith only [hraw, hEKscale]

/-! ## The remaining positive-energy short-window construction -/

private lemma system_short_window_estimates_positive
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {C c₂ : ℝ} (hC : 0 < C) (hc₂ : 0 < c₂) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (δ ε : ℝ), 0 ≤ δ → δ ≤ ε → 0 < ε → ε ≤ 1 →
        ∀ (S : AmplitudeSystem ι C c₂ δ) (s t P : ℝ),
          s ∈ Icc (0 : ℝ) (1 / 8) →
          t ∈ Icc (7 / 8 : ℝ) 1 →
          0 < P →
          (∫ r in Icc s t, ‖S.a r‖ ^ 2) = P ^ 2 →
          (∫ r in Icc s t, S.d r ^ 2) ≤ ε ^ 2 * P ^ 2 →
          P ≤ 16 * C / c₂ * ε →
          ∀ r ∈ Icc s t,
            ∃ u v : ℝ, u < v ∧ Icc u v ⊆ Icc s t ∧
              (∫ x in Icc u v, S.d x) ≤ K * ε * P * (v - u) ∧
              ∀ i : ι,
                ‖∫ x in Icc u v, S.a x i‖ ≤ K * ε * P * (v - u) ∧
                ∀ x ∈ Icc u v,
                  ‖S.a r i - S.a x i‖ ≤
                    C * S.d r + C * S.d x + (1 / 8 + K * ε) * P := by
  let ℓ : ℝ := min (1 / 8) (1 / (128 * (C ^ 2 + 1)))
  have hℓ : 0 < ℓ := by
    dsimp [ℓ]
    positivity
  have hℓ₁ : ℓ ≤ 1 / 8 := min_le_left _ _
  have hscale : 128 * C ^ 2 * ℓ ≤ 1 := by
    have hupper : ℓ ≤ 1 / (128 * (C ^ 2 + 1)) := min_le_right _ _
    have hmul : ℓ * (128 * (C ^ 2 + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 128 * (C ^ 2 + 1))).mp hupper
    nlinarith [hℓ.le]
  obtain ⟨K, hK, hfixed⟩ :=
    system_short_window_coordinate_bounds (ι := ι) hC hc₂ hℓ hℓ₁ hscale
  have hfrac : 0 ≤ 2 / ℓ := by positivity
  refine ⟨K + 2 / ℓ, add_nonneg hK hfrac, ?_⟩
  intro δ ε hδ hδε hε hε₁ S s t P hs ht hP henergy hgbound hPsmall r hr
  obtain ⟨u, v, huv, hsub, hlen, hlen₁, hdu, hdv, hnear⟩ :=
    system_exists_good_short_window S hs ht hr hℓ hℓ₁ hε hP hgbound
  have houter : Icc s t ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
  have hsub01 : Icc u v ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact houter (hsub hx)
  have hu : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
  have hv : v ∈ Icc u v := ⟨huv.le, le_rfl⟩
  have hd₂ : IntegrableOn (fun x => S.d x ^ 2) (Icc u v) :=
    S.d_sq.mono_set hsub01
  have hd : IntegrableOn S.d (Icc u v) :=
    (system_distance_integrable S).mono_set hsub01
  have hsq :
      (∫ x in Icc u v, S.d x ^ 2) ≤ ε ^ 2 * P ^ 2 :=
    (square_integral_mono_Icc
      (s := u) (t := v) (S.d_sq.mono_set houter)
      (hsub hu).1 (hsub hv).2).trans hgbound
  have hmass : (∫ _ in Icc u v, (1 : ℝ)) ≤ 1 := by
    rw [integral_one_Icc u v huv.le]
    linarith [(hsub01 hu).1, (hsub01 hv).2]
  have hdlinear : (∫ x in Icc u v, S.d x) ≤ ε * P :=
    integral_le_of_square_integral_le hd.aestronglyMeasurable hd₂
      (mul_nonneg hε.le hP.le) hmass
      (by simpa only [mul_pow] using hsq)
  have hnormalized : 1 ≤ (2 / ℓ) * (v - u) := by
    calc
      (1 : ℝ) = ℓ / ℓ := (div_self (ne_of_gt hℓ)).symm
      _ ≤ (2 * (v - u)) / ℓ :=
        div_le_div_of_nonneg_right (by linarith [hlen]) hℓ.le
      _ = (2 / ℓ) * (v - u) := by ring
  have hnormalized' : 1 ≤ (K + 2 / ℓ) * (v - u) := by
    have hKlen : 0 ≤ K * (v - u) :=
      mul_nonneg hK (sub_nonneg.mpr huv.le)
    nlinarith [hnormalized, hKlen]
  have hdscale : ε * P ≤ (K + 2 / ℓ) * ε * P * (v - u) := by
    calc
      ε * P = (ε * P) * 1 := (mul_one _).symm
      _ ≤ (ε * P) * ((K + 2 / ℓ) * (v - u)) :=
        mul_le_mul_of_nonneg_left hnormalized' (mul_nonneg hε.le hP.le)
      _ = (K + 2 / ℓ) * ε * P * (v - u) := by ring
  have hcoords :=
    hfixed δ ε hδ hδε hε hε₁ S s t P hs ht hP
      henergy hgbound hPsmall r u v hr huv hsub hlen hlen₁ hdu hdv hnear
  have hinc : K ≤ K + 2 / ℓ := le_add_of_nonneg_right hfrac
  have hcoeff : K * ε * P ≤ (K + 2 / ℓ) * ε * P :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hinc hε.le) hP.le
  refine ⟨u, v, huv, hsub, hdlinear.trans hdscale, ?_⟩
  intro i
  obtain ⟨hmean, hosc⟩ := hcoords i
  refine ⟨?_, ?_⟩
  · exact hmean.trans
      (mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr huv.le))
  · intro x hx
    nlinarith [hosc x hx, hcoeff]

/-! ## The remaining short-window construction -/

private lemma system_short_window_estimates
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {C c₂ : ℝ} (hC : 0 < C) (hc₂ : 0 < c₂) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (δ ε : ℝ), 0 ≤ δ → δ ≤ ε → 0 < ε → ε ≤ 1 →
        ∀ (S : AmplitudeSystem ι C c₂ δ) (s t P : ℝ),
          s ∈ Icc (0 : ℝ) (1 / 8) →
          t ∈ Icc (7 / 8 : ℝ) 1 →
          0 ≤ P →
          (∫ r in Icc s t, ‖S.a r‖ ^ 2) = P ^ 2 →
          (∫ r in Icc s t, S.d r ^ 2) ≤ ε ^ 2 * P ^ 2 →
          P ≤ 16 * C / c₂ * ε →
          ∀ r ∈ Icc s t,
            ∃ u v : ℝ, u < v ∧ Icc u v ⊆ Icc s t ∧
              (∫ x in Icc u v, S.d x) ≤ K * ε * P * (v - u) ∧
              ∀ i : ι,
                ‖∫ x in Icc u v, S.a x i‖ ≤ K * ε * P * (v - u) ∧
                ∀ x ∈ Icc u v,
                  ‖S.a r i - S.a x i‖ ≤
                    C * S.d r + C * S.d x + (1 / 8 + K * ε) * P := by
  obtain ⟨K, hK, hpositive⟩ :=
    system_short_window_estimates_positive (ι := ι) hC hc₂
  refine ⟨K, hK, ?_⟩
  intro δ ε hδ hδε hε hε₁ S s t P hs ht hP henergy hgbound hPsmall r hr
  by_cases hPzero : P = 0
  · have hst : s < t := by
      linarith [hs.2, ht.1]
    have hs01 : s ∈ Icc (0 : ℝ) 1 :=
      ⟨hs.1, hs.2.trans (by norm_num)⟩
    have htst : t ∈ Icc s 1 := ⟨hst.le, ht.2⟩
    have ha0 : (∫ y in Icc s t, ‖S.a y‖ ^ 2) = 0 := by
      simpa only [hPzero, zero_pow (by norm_num : 2 ≠ 0)] using henergy
    have hd0 : (∫ y in Icc s t, S.d y ^ 2) = 0 := by
      apply le_antisymm
      · simpa [hPzero] using hgbound
      · exact integral_nonneg (fun y => sq_nonneg (S.d y))
    obtain ⟨hdmean, hamean, hosc⟩ :=
      system_zero_energy_window_control S hs01 htst ha0 hd0
    refine ⟨s, t, hst, (fun _ hx => hx), ?_, ?_⟩
    · simp [hPzero, hdmean]
    · intro i
      refine ⟨?_, ?_⟩
      · simp [hPzero, hamean i]
      · intro x hx
        simpa only [hPzero, mul_zero, add_zero] using hosc i r hr x hx
  · have hPpos : 0 < P := lt_of_le_of_ne hP (Ne.symm hPzero)
    exact hpositive δ ε hδ hδε hε hε₁ S s t P hs ht hPpos
      henergy hgbound hPsmall r hr

/-! ## The short-interval mean and oscillation estimate -/

private lemma system_short_interval_control
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {C c₂ : ℝ} (hC : 0 < C) (hc₂ : 0 < c₂) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (δ ε : ℝ), 0 ≤ δ → δ ≤ ε → 0 < ε → ε ≤ 1 →
        ∀ (S : AmplitudeSystem ι C c₂ δ) (s t P : ℝ),
          s ∈ Icc (0 : ℝ) (1 / 8) →
          t ∈ Icc (7 / 8 : ℝ) 1 →
          0 ≤ P →
          (∫ r in Icc s t, ‖S.a r‖ ^ 2) = P ^ 2 →
          (∫ r in Icc s t, S.d r ^ 2) ≤ ε ^ 2 * P ^ 2 →
          P ≤ 16 * C / c₂ * ε →
          ∀ r ∈ Icc s t,
            ‖S.a r‖ ≤ C * S.d r + (1 / 8 + K * ε) * P := by
  obtain ⟨K, hK, hwindow⟩ :=
    system_short_window_estimates (ι := ι) hC hc₂
  have hCK : 0 ≤ (C + 2) * K :=
    mul_nonneg (by linarith) hK
  refine ⟨(C + 2) * K, hCK, ?_⟩
  intro δ ε hδ hδε hε hε₁ S s t P hs ht hP henergy hgbound hPsmall r hr
  obtain ⟨u, v, huv, hsub, hdmean, hcoord⟩ :=
    hwindow δ ε hδ hδε hε hε₁ S s t P hs ht hP
      henergy hgbound hPsmall r hr
  have hsub01 : Icc u v ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    have hxt := hsub hx
    exact ⟨hs.1.trans hxt.1, hxt.2.trans ht.2⟩
  have hd : 0 ≤ S.d r := S.d_nonneg r
  have hR :
      0 ≤ C * S.d r + (1 / 8 + (C + 2) * K * ε) * P := by
    positivity
  have hbound : ∀ i : ι,
      ‖S.a r i‖ ≤ C * S.d r + (1 / 8 + (C + 2) * K * ε) * P := by
    intro i
    obtain ⟨hmean, hosc⟩ := hcoord i
    have hosc' : ∀ x ∈ Icc u v,
        ‖S.a r i - S.a x i‖ ≤
          (C * S.d r + (1 / 8 + K * ε) * P) + C * S.d x := by
      intro x hx
      nlinarith [hosc x hx]
    have hi := norm_le_of_interval_mean_and_oscillation
      (z := S.a r i)
      ((system_coordinate_integrable S i).mono_set hsub01)
      ((system_distance_integrable S).mono_set hsub01)
      huv hC.le hmean hdmean hosc'
    calc
      ‖S.a r i‖ ≤
          K * ε * P + (C * S.d r + (1 / 8 + K * ε) * P) +
            C * (K * ε * P) := hi
      _ = C * S.d r + (1 / 8 + (C + 2) * K * ε) * P := by ring
  exact (pi_norm_le_iff_of_nonneg hR).2 hbound

/--
The remaining analytic core: good endpoints, the large-interval amplitude
estimate, and short-interval control give a strict energy contraction.
-/
private theorem amplitude_energy_contraction
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {C c₂ : ℝ} (hC : 0 < C) (hc₂ : 0 < c₂) :
    ∃ ε > 0, ∀ δ, 0 ≤ δ → δ ≤ ε →
      ∀ S : AmplitudeSystem ι C c₂ δ,
        (∫ t in Icc (0 : ℝ) 1, S.d t ^ 2) ≤
          ε ^ 2 * ∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖S.a t‖ ^ 2 →
        (∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖S.a t‖ ^ 2) ≤
          (1 / 2 : ℝ) * ∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖S.a t‖ ^ 2 := by
  obtain ⟨K, hK, hshort⟩ :=
    system_short_interval_control (ι := ι) hC hc₂
  let ε : ℝ :=
    min 1 (min (c₂ / (4 * C))
      (min (1 / (8 * (K + 1))) (1 / (4 * (C + 1)))))
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεc : ε ≤ c₂ / (4 * C) := by
    calc
      ε ≤ min (c₂ / (4 * C))
          (min (1 / (8 * (K + 1))) (1 / (4 * (C + 1)))) :=
        min_le_right _ _
      _ ≤ c₂ / (4 * C) := min_le_left _ _
  have hεtail :
      ε ≤ min (1 / (8 * (K + 1))) (1 / (4 * (C + 1))) := by
    calc
      ε ≤ min (c₂ / (4 * C))
          (min (1 / (8 * (K + 1))) (1 / (4 * (C + 1)))) :=
        min_le_right _ _
      _ ≤ min (1 / (8 * (K + 1))) (1 / (4 * (C + 1))) :=
        min_le_right _ _
  have hεK : ε ≤ 1 / (8 * (K + 1)) :=
    hεtail.trans (min_le_left _ _)
  have hεC : ε ≤ 1 / (4 * (C + 1)) :=
    hεtail.trans (min_le_right _ _)
  have hsmall : 2 * C * ε ≤ c₂ / 2 := by
    have hmul : ε * (4 * C) ≤ c₂ :=
      (le_div_iff₀ (by positivity : 0 < 4 * C)).mp hεc
    nlinarith
  have hb₀ : 0 ≤ (1 / 8 : ℝ) + K * ε := by
    positivity
  have hb : (1 / 8 : ℝ) + K * ε ≤ 1 / 4 := by
    have hmul : ε * (8 * (K + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 8 * (K + 1))).mp hεK
    nlinarith [hε.le]
  have hCe : C * ε ≤ 1 / 4 := by
    have hmul : ε * (4 * (C + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 4 * (C + 1))).mp hεC
    nlinarith [hε.le]
  have hεquad : 2 * C ^ 2 * ε ^ 2 ≤ 1 / 4 := by
    have hsq : (C * ε) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      have hprod :
          0 ≤ ((1 / 4 : ℝ) - C * ε) * ((1 / 4 : ℝ) + C * ε) :=
        mul_nonneg (sub_nonneg.mpr hCe)
          (add_nonneg (by norm_num) (mul_nonneg hC.le hε.le))
      nlinarith
    nlinarith [hsq]
  refine ⟨ε, hε, ?_⟩
  intro δ hδ hδε S hdist
  have hE₀ :
      0 ≤ ∫ r in Icc (1 / 4 : ℝ) (3 / 4), ‖S.a r‖ ^ 2 :=
    integral_nonneg (fun r => sq_nonneg ‖S.a r‖)
  by_cases hzero :
      (∫ r in Icc (1 / 4 : ℝ) (3 / 4), ‖S.a r‖ ^ 2) = 0
  · rw [hzero]
    norm_num
  have hEpos :
      0 < ∫ r in Icc (1 / 4 : ℝ) (3 / 4), ‖S.a r‖ ^ 2 := by
    by_contra h
    exact hzero (le_antisymm (le_of_not_gt h) hE₀)
  let N : ℝ :=
    Real.sqrt (∫ r in Icc (1 / 4 : ℝ) (3 / 4), ‖S.a r‖ ^ 2)
  have hN : 0 < N := Real.sqrt_pos.mpr hEpos
  have hNenergy :
      N ^ 2 = ∫ r in Icc (1 / 4 : ℝ) (3 / 4), ‖S.a r‖ ^ 2 :=
    Real.sq_sqrt hE₀
  have hdistN :
      (∫ r in Icc (0 : ℝ) 1, S.d r ^ 2) ≤ ε ^ 2 * N ^ 2 := by
    rw [hNenergy]
    exact hdist
  obtain ⟨s, hs, t, ht, hds, hdt⟩ :=
    system_exists_good_endpoints S hε hN hdistN
  have hst : s ≤ t := by
    linarith [hs.2, ht.1]
  have hs01 : s ∈ Icc (0 : ℝ) 1 :=
    ⟨hs.1, hs.2.trans (by norm_num)⟩
  have ht01 : t ∈ Icc s 1 := ⟨hst, ht.2⟩
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := by
    intro r hr
    exact ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have hOuter₀ : 0 ≤ ∫ r in Icc s t, ‖S.a r‖ ^ 2 :=
    integral_nonneg (fun r => sq_nonneg ‖S.a r‖)
  let P : ℝ := Real.sqrt (∫ r in Icc s t, ‖S.a r‖ ^ 2)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hPenergy :
      (∫ r in Icc s t, ‖S.a r‖ ^ 2) = P ^ 2 :=
    (Real.sq_sqrt hOuter₀).symm
  have hmiddle :
      (∫ r in Icc (1 / 4 : ℝ) (3 / 4), ‖S.a r‖ ^ 2) ≤
        ∫ r in Icc s t, ‖S.a r‖ ^ 2 := by
    apply square_integral_mono_Icc (f := fun r => ‖S.a r‖)
      (S.a_sq.mono_set hsub)
    · linarith [hs.2]
    · linarith [ht.1]
  have hNP : N ≤ P := Real.sqrt_le_sqrt hmiddle
  have hmiddleP :
      (∫ r in Icc (1 / 4 : ℝ) (3 / 4), ‖S.a r‖ ^ 2) ≤ P ^ 2 := by
    rw [← hPenergy]
    exact hmiddle
  have hdistP :
      (∫ r in Icc (0 : ℝ) 1, S.d r ^ 2) ≤ ε ^ 2 * P ^ 2 :=
    hdist.trans (mul_le_mul_of_nonneg_left hmiddleP (sq_nonneg ε))
  have hgbound :
      (∫ r in Icc s t, S.d r ^ 2) ≤ ε ^ 2 * P ^ 2 :=
    (square_integral_mono_Icc S.d_sq hs.1 ht.2).trans hdistP
  have hscale : 3 * ε * N ≤ 3 * ε * P :=
    mul_le_mul_of_nonneg_left hNP (by positivity)
  have hPsmall : P ≤ 16 * C / c₂ * ε :=
    system_amplitude_small_on_interval S hC hc₂
      hδ hε hε₁ hδε hs01 ht01 hP hPenergy hgbound
      (hds.trans hscale) (hdt.trans hscale) hsmall
  have hpointwise :
      ∀ r ∈ Icc s t,
        ‖S.a r‖ ≤ C * S.d r + (1 / 8 + K * ε) * P :=
    hshort δ ε hδ hδε hε hε₁ S s t P hs ht hP
      hPenergy hgbound hPsmall
  have hpoint : ∀ᵐ r ∂volume.restrict (Icc s t),
      |‖S.a r‖| ≤ C * S.d r + (1 / 8 + K * ε) * P := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simpa only [abs_norm] using hpointwise r hr
  have hmass : (∫ _ in Icc s t, (1 : ℝ)) ≤ 1 := by
    rw [integral_one_Icc s t hst]
    linarith [hs.1, ht.2]
  have hOuterZero :
      (∫ r in Icc s t, ‖S.a r‖ ^ 2) = 0 :=
    energy_eq_zero_of_pointwise_control
      (S.a_sq.mono_set hsub) (S.d_sq.mono_set hsub)
      hmass hPenergy hgbound hpoint hb₀ hb hεquad
  nlinarith [hmiddle, hOuterZero]

/-- If the distance to the critical disturbances is small compared with the amplitude, in the square mean over one unit of time, the amplitude
is zero. -/
theorem amplitude_eq_zero {ι : Type*} [Fintype ι] {C c₂ : ℝ} (hC : 0 < C) (hc₂ : 0 < c₂) :
    ∃ ε > 0, ∀ δ, 0 ≤ δ → δ ≤ ε → ∀ (a : ℝ → ι → ℂ) (d : ℝ → ℝ),
      IntegrableOn (fun t => ‖a t‖ ^ 2) (Icc 0 1) → AEStronglyMeasurable a (volume.restrict (Icc 0 1)) →
      IntegrableOn (fun t => d t ^ 2) (Icc 0 1) → AEStronglyMeasurable d (volume.restrict (Icc 0 1)) → (∀ t, 0 ≤ d t) →
      ∀ (J₀ N₀ : ℝ → ℝ) (J₁ N₁ J₂ N₂ : ι → ℝ → ℂ),
        IntervalIntegrable N₀ volume 0 1 → (∀ i, IntervalIntegrable (N₁ i) volume 0 1) →
        (∀ i, IntervalIntegrable (N₂ i) volume 0 1) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc s 1, J₀ t - J₀ s = ∫ r in s..t, N₀ r) →
        (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc s 1, J₁ i t - J₁ i s = ∫ r in s..t, N₁ i r) →
        (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc s 1, J₂ i t - J₂ i s = ∫ r in s..t, N₂ i r) →
        (∀ t, |J₀ t| ≤ C * d t) → (∀ i t, ‖J₁ i t‖ ≤ C * d t) → (∀ i t, ‖J₂ i t - a t i‖ ≤ C * d t) →
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
          N₀ t ≤ -c₂ * ‖a t‖ ^ 2 + C * (δ * ‖a t‖ + d t + ‖a t‖ * d t + d t ^ 2)) →
        (∀ i, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
          ‖N₁ i t - a t i‖ ≤ C * (δ * ‖a t‖ + ‖a t‖ ^ 2 + d t + ‖a t‖ * d t + d t ^ 2)) →
        (∀ i, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
          ‖N₂ i t‖ ≤ C * (‖a t‖ + ‖a t‖ ^ 2 + d t + ‖a t‖ * d t + d t ^ 2)) →
        ∫ t in Icc (0 : ℝ) 1, d t ^ 2 ≤ ε ^ 2 * ∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖a t‖ ^ 2 →
        ∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖a t‖ ^ 2 = 0 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · letI := hι
    refine ⟨1, by norm_num, ?_⟩
    intro δ hδ hδε a d
    intros
    exact middle_energy_eq_zero_of_isEmpty a
  · letI := hι
    obtain ⟨ε, hε, hcontract⟩ :=
      amplitude_energy_contraction (ι := ι) hC hc₂
    refine ⟨ε, hε, ?_⟩
    intro δ hδ hδε a d haSq haMeas hdSq hdMeas hdNonneg
      J₀ N₀ J₁ N₁ J₂ N₂ hN₀int hN₁int hN₂int
      hJ₀eq hJ₁eq hJ₂eq hJ₀bound hJ₁bound hJ₂bound
      hN₀bound hN₁bound hN₂bound hsmall
    let S : AmplitudeSystem ι C c₂ δ :=
      { a := a
        d := d
        a_sq := haSq
        a_meas := haMeas
        d_sq := hdSq
        d_meas := hdMeas
        d_nonneg := hdNonneg
        J₀ := J₀
        N₀ := N₀
        J₁ := J₁
        N₁ := N₁
        J₂ := J₂
        N₂ := N₂
        N₀_int := hN₀int
        N₁_int := hN₁int
        N₂_int := hN₂int
        J₀_eq := hJ₀eq
        J₁_eq := hJ₁eq
        J₂_eq := hJ₂eq
        J₀_bound := hJ₀bound
        J₁_bound := hJ₁bound
        J₂_bound := hJ₂bound
        N₀_bound := hN₀bound
        N₁_bound := hN₁bound
        N₂_bound := hN₂bound }
    have henergy :
        (∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖a t‖ ^ 2) ≤
          (1 / 2 : ℝ) * ∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖a t‖ ^ 2 :=
      hcontract δ hδ hδε S hsmall
    have hnonneg :
        0 ≤ ∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖a t‖ ^ 2 :=
      integral_nonneg (fun t => sq_nonneg ‖a t‖)
    exact energy_eq_zero_of_contraction hnonneg (by norm_num) henergy

end ShearStability.Periods
