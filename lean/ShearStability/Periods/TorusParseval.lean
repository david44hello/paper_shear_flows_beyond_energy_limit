-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-!
# Parseval's identity for a form, on the box of two periods
-/

@[expose] public section

namespace ShearStability.Periods

open MeasureTheory Set Filter Topology

/-- The Fourier coefficient of a function with values in a Hilbert space and with periods `P₁`, `P₂`. -/
noncomputable def boxCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (P₁ P₂ : ℝ) (f : ℝ × ℝ → E) (n : ℤ × ℤ) : E :=
  ((P₁ * P₂)⁻¹ : ℝ) • ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
    Complex.exp (-(Complex.I * (2 * Real.pi * n.1 / P₁ * h.1 + 2 * Real.pi * n.2 / P₂ * h.2 : ℝ))) • f h

private noncomputable def boxWeight (P₁ P₂ : ℝ) (n : ℤ × ℤ)
    (h : ℝ × ℝ) : ℂ :=
  Complex.exp (-(Complex.I *
    (2 * Real.pi * n.1 / P₁ * h.1 +
      2 * Real.pi * n.2 / P₂ * h.2 : ℝ)))

private theorem boxWeight_zero (P₁ P₂ : ℝ) (n : ℤ × ℤ) :
    boxWeight P₁ P₂ n 0 = 1 := by
  simp [boxWeight]

private theorem norm_boxWeight (P₁ P₂ : ℝ) (n : ℤ × ℤ)
    (h : ℝ × ℝ) :
    ‖boxWeight P₁ P₂ n h‖ = 1 := by
  simp [boxWeight, Complex.norm_exp, Complex.mul_re]

private theorem continuous_boxWeight (P₁ P₂ : ℝ) (n : ℤ × ℤ) :
    Continuous (boxWeight P₁ P₂ n) := by
  unfold boxWeight
  fun_prop

private theorem boxWeight_ne_zero (P₁ P₂ : ℝ) (n : ℤ × ℤ)
    (h : ℝ × ℝ) :
    boxWeight P₁ P₂ n h ≠ 0 := by
  exact Complex.exp_ne_zero _

private theorem boxWeight_zero_index (P₁ P₂ : ℝ) (h : ℝ × ℝ) :
    boxWeight P₁ P₂ (0, 0) h = 1 := by
  simp [boxWeight]

private theorem boxWeight_add (P₁ P₂ : ℝ) (n : ℤ × ℤ)
    (h k : ℝ × ℝ) :
    boxWeight P₁ P₂ n (h + k) =
      boxWeight P₁ P₂ n h * boxWeight P₁ P₂ n k := by
  unfold boxWeight
  change Complex.exp (-(Complex.I *
    (2 * Real.pi * n.1 / P₁ * (h.1 + k.1) +
      2 * Real.pi * n.2 / P₂ * (h.2 + k.2) : ℝ))) = _
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem boxWeight_add_index (P₁ P₂ : ℝ) (m n : ℤ × ℤ)
    (h : ℝ × ℝ) :
    boxWeight P₁ P₂ (m + n) h =
      boxWeight P₁ P₂ m h * boxWeight P₁ P₂ n h := by
  unfold boxWeight
  change Complex.exp (-(Complex.I *
    (2 * Real.pi * ((m.1 + n.1 : ℤ) : ℝ) / P₁ * h.1 +
      2 * Real.pi * ((m.2 + n.2 : ℤ) : ℝ) / P₂ * h.2 : ℝ))) = _
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem boxWeight_neg_mul (P₁ P₂ : ℝ) (n : ℤ × ℤ)
    (h : ℝ × ℝ) :
    boxWeight P₁ P₂ (-n) h * boxWeight P₁ P₂ n h = 1 := by
  rw [← boxWeight_add_index, neg_add_cancel]
  exact boxWeight_zero_index P₁ P₂ h

private theorem boxWeight_conj (P₁ P₂ : ℝ) (n : ℤ × ℤ)
    (h : ℝ × ℝ) :
    (starRingEnd ℂ) (boxWeight P₁ P₂ n h) =
      boxWeight P₁ P₂ (-n) h := by
  rw [show (-n : ℤ × ℤ) = (-n.1, -n.2) from rfl]
  unfold boxWeight
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private theorem boxWeight_translate (P₁ P₂ : ℝ) (n : ℤ × ℤ)
    (h s : ℝ × ℝ) :
    boxWeight P₁ P₂ n s =
      boxWeight P₁ P₂ (-n) h * boxWeight P₁ P₂ n (h + s) := by
  rw [boxWeight_add, ← mul_assoc, boxWeight_neg_mul, one_mul]

private theorem exp_neg_I_two_pi_int (n : ℤ) :
    Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) : ℝ))) = 1 := by
  have he :
      -(Complex.I * (2 * Real.pi * (n : ℝ) : ℝ)) =
        ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he]
  exact Complex.exp_int_mul_two_pi_mul_I (-n)

private theorem boxWeight_period_fst (P₁ P₂ : ℝ) (h₁ : P₁ ≠ 0)
    (n : ℤ × ℤ) :
    boxWeight P₁ P₂ n (P₁, 0) = 1 := by
  change Complex.exp (-(Complex.I *
    (2 * Real.pi * (n.1 : ℝ) / P₁ * P₁ +
      2 * Real.pi * (n.2 : ℝ) / P₂ * 0 : ℝ))) = 1
  rw [mul_zero, add_zero, div_mul_cancel₀ _ h₁]
  exact exp_neg_I_two_pi_int n.1

private theorem boxWeight_period_snd (P₁ P₂ : ℝ) (h₂ : P₂ ≠ 0)
    (n : ℤ × ℤ) :
    boxWeight P₁ P₂ n (0, P₂) = 1 := by
  change Complex.exp (-(Complex.I *
    (2 * Real.pi * (n.1 : ℝ) / P₁ * 0 +
      2 * Real.pi * (n.2 : ℝ) / P₂ * P₂ : ℝ))) = 1
  rw [mul_zero, zero_add, div_mul_cancel₀ _ h₂]
  exact exp_neg_I_two_pi_int n.2

private theorem box_subset_closed (P₁ P₂ : ℝ) :
    Ioc (0 : ℝ) P₁ ×ˢ Ioc (0 : ℝ) P₂ ⊆
      Icc (0 : ℝ) P₁ ×ˢ Icc (0 : ℝ) P₂ := by
  intro h hh
  exact ⟨⟨le_of_lt hh.1.1, hh.1.2⟩,
    ⟨le_of_lt hh.2.1, hh.2.2⟩⟩

/-- Continuous functions are integrable on the half-open box, without a separability
assumption on their codomain. -/
private theorem integrableOn_box
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (P₁ P₂ : ℝ) (g : ℝ × ℝ → F) (hg : Continuous g) :
    IntegrableOn g (Ioc 0 P₁ ×ˢ Ioc 0 P₂) := by
  have hi : IntegrableOn g (Icc (0 : ℝ) P₁ ×ˢ Icc (0 : ℝ) P₂) :=
    ContinuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) hg.continuousOn
  exact hi.mono_set (box_subset_closed P₁ P₂)

section Auxiliary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem boxCoeff_eq_weight (P₁ P₂ : ℝ) (f : ℝ × ℝ → E)
    (n : ℤ × ℤ) :
    boxCoeff P₁ P₂ f n =
      ((P₁ * P₂)⁻¹ : ℝ) •
        ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, boxWeight P₁ P₂ n h • f h := by
  rfl

private theorem norm_boxWeight_smul (P₁ P₂ : ℝ) (n : ℤ × ℤ)
    (h : ℝ × ℝ) (v : E) :
    ‖boxWeight P₁ P₂ n h • v‖ = ‖v‖ := by
  rw [norm_smul, norm_boxWeight, one_mul]

private theorem boxCoeff_zero_index (P₁ P₂ : ℝ) (f : ℝ × ℝ → E) :
    boxCoeff P₁ P₂ f (0, 0) =
      ((P₁ * P₂)⁻¹ : ℝ) • ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, f h := by
  simp [boxCoeff]

private theorem integrableOn_weighted_box [CompleteSpace E]
    (P₁ P₂ : ℝ) (f : ℝ × ℝ → E) (hf : Continuous f)
    (n : ℤ × ℤ) :
    IntegrableOn (fun h => boxWeight P₁ P₂ n h • f h)
      (Ioc 0 P₁ ×ˢ Ioc 0 P₂) := by
  exact integrableOn_box P₁ P₂ _
    ((continuous_boxWeight P₁ P₂ n).smul hf)

/-- Continuous complex-linear maps commute with the normalized box coefficients. -/
private theorem boxCoeff_map [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) (hf : Continuous f) (n : ℤ × ℤ) :
    boxCoeff P₁ P₂ (fun h => L (f h)) n =
      L (boxCoeff P₁ P₂ f n) := by
  calc
    boxCoeff P₁ P₂ (fun h => L (f h)) n =
        ((P₁ * P₂)⁻¹ : ℝ) •
          ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
            L (boxWeight P₁ P₂ n h • f h) := by
      rw [boxCoeff_eq_weight]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with h
      exact (L.map_smul _ _).symm
    _ = ((P₁ * P₂)⁻¹ : ℝ) •
        L (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
          boxWeight P₁ P₂ n h • f h) := by
      rw [L.integral_comp_comm (integrableOn_weighted_box P₁ P₂ f hf n)]
    _ = L (boxCoeff P₁ P₂ f n) := by
      rw [boxCoeff_eq_weight]
      exact ((L.restrictScalars ℝ).map_smul _ _).symm

private theorem boxCoeff_add [CompleteSpace E]
    (P₁ P₂ : ℝ) (f g : ℝ × ℝ → E)
    (hf : Continuous f) (hg : Continuous g) (n : ℤ × ℤ) :
    boxCoeff P₁ P₂ (fun h => f h + g h) n =
      boxCoeff P₁ P₂ f n + boxCoeff P₁ P₂ g n := by
  simp only [boxCoeff_eq_weight, smul_add]
  rw [integral_add
    (integrableOn_weighted_box P₁ P₂ f hf n)
    (integrableOn_weighted_box P₁ P₂ g hg n), smul_add]

/-- Shift-invariance of the weighted integral gives the translation rule for
the normalized coefficient. -/
private theorem boxCoeff_translate_of_integral_eq [CompleteSpace E]
    (P₁ P₂ : ℝ) (f : ℝ × ℝ → E) (n : ℤ × ℤ) (h : ℝ × ℝ)
    (htranslate :
      (∫ s in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
        boxWeight P₁ P₂ n (h + s) • f (h + s)) =
      ∫ s in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
        boxWeight P₁ P₂ n s • f s) :
    boxCoeff P₁ P₂ (fun s => f (h + s)) n =
      boxWeight P₁ P₂ (-n) h • boxCoeff P₁ P₂ f n := by
  calc
    boxCoeff P₁ P₂ (fun s => f (h + s)) n =
        ((P₁ * P₂)⁻¹ : ℝ) •
          ∫ s in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
            boxWeight P₁ P₂ (-n) h •
              (boxWeight P₁ P₂ n (h + s) • f (h + s)) := by
      rw [boxCoeff_eq_weight]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with s
      rw [← mul_smul, ← boxWeight_translate]
    _ = ((P₁ * P₂)⁻¹ : ℝ) •
        (boxWeight P₁ P₂ (-n) h •
          ∫ s in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
            boxWeight P₁ P₂ n s • f s) := by
      rw [integral_smul, htranslate]
    _ = boxWeight P₁ P₂ (-n) h • boxCoeff P₁ P₂ f n := by
      rw [boxCoeff_eq_weight]
      exact smul_comm _ _ _

/-- A bound on the closed box also bounds the half-open integration box. -/
private theorem exists_box_bound (P₁ P₂ : ℝ) (f : ℝ × ℝ → E)
    (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ h ∈ Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖f h‖ ≤ M := by
  have hc : IsCompact (Icc (0 : ℝ) P₁ ×ˢ Icc (0 : ℝ) P₂) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := (hc.image hf.norm).bddAbove
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro h hh
  apply le_trans ?_ (le_max_left M 0)
  apply hM
  exact ⟨h,
    ⟨⟨le_of_lt hh.1.1, hh.1.2⟩,
      ⟨le_of_lt hh.2.1, hh.2.2⟩⟩,
    rfl⟩

/-- Compact sets of integration points and shifts give a uniform bound. -/
private theorem exists_compact_translate_bound (f : ℝ × ℝ → E)
    (hf : Continuous f) {K L : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hL : IsCompact L) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ h ∈ K, ∀ s ∈ L, ‖f (h + s)‖ ≤ M := by
  have hc : IsCompact
      ((fun z : (ℝ × ℝ) × (ℝ × ℝ) => ‖f (z.1 + z.2)‖) '' (K ×ˢ L)) :=
    (hK.prod hL).image
      ((hf.comp (continuous_fst.add continuous_snd)).norm)
  obtain ⟨M, hM⟩ := hc.bddAbove
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro h hh s hs
  apply le_trans ?_ (le_max_left M 0)
  apply hM
  exact ⟨(h, s), ⟨hh, hs⟩, rfl⟩

private theorem norm_form_le (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (x y : E) :
    ‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ := by
  calc
    ‖B x y‖ ≤ ‖B x‖ * ‖y‖ := (B x).le_opNorm y
    _ ≤ (‖B‖ * ‖x‖) * ‖y‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y)

private theorem norm_form_self_le (B : E →L⋆[ℂ] E →L[ℂ] ℂ)
    (x : E) :
    ‖B x x‖ ≤ ‖B‖ * ‖x‖ ^ 2 := by
  simpa only [pow_two, mul_assoc] using norm_form_le B x x

private theorem norm_form_le_of_norm_le
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) {M : ℝ} (hM : 0 ≤ M)
    {x y : E} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖B x y‖ ≤ ‖B‖ * M ^ 2 := by
  calc
    ‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ := norm_form_le B x y
    _ = ‖B‖ * (‖x‖ * ‖y‖) := mul_assoc _ _ _
    _ ≤ ‖B‖ * (M * M) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hx hy (norm_nonneg y) hM) (norm_nonneg B)
    _ = ‖B‖ * M ^ 2 := by rw [pow_two]

private theorem norm_weighted_form_le_of_norm_le
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (n : ℤ × ℤ) (h : ℝ × ℝ) {M : ℝ} (hM : 0 ≤ M)
    {x y : E} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖boxWeight P₁ P₂ n h * B x y‖ ≤ ‖B‖ * M ^ 2 := by
  rw [norm_mul, norm_boxWeight, one_mul]
  exact norm_form_le_of_norm_le B hM hx hy

/-- The summability step for a form only needs square-summability of the vectors. -/
private theorem summable_form_of_summable_sq
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (c : ℤ × ℤ → E)
    (hc : Summable (fun n => ‖c n‖ ^ 2)) :
    Summable (fun n => B (c n) (c n)) := by
  exact (hc.mul_left ‖B‖).of_norm_bounded
    (fun n => norm_form_self_le B (c n))

private theorem continuous_form_comp
    {X : Type*} [TopologicalSpace X]
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) {u v : X → E}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => B (u x) (v x)) := by
  exact (B.continuous.comp hu).clm_apply hv

private theorem continuous_boxCorrelation_integrand
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ)
    (f : ℝ × ℝ → E) (hf : Continuous f) :
    Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      B (f z.1) (f (z.1 + z.2))) := by
  exact continuous_form_comp B (hf.comp continuous_fst)
    (hf.comp (continuous_fst.add continuous_snd))

private theorem continuous_weighted_boxCorrelation_integrand
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) (hf : Continuous f) (n : ℤ × ℤ) :
    Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      boxWeight P₁ P₂ n z.2 * B (f z.1) (f (z.1 + z.2))) := by
  exact ((continuous_boxWeight P₁ P₂ n).comp continuous_snd).mul
    (continuous_boxCorrelation_integrand B f hf)

private theorem integrableOn_boxCorrelation_integrand
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) (hf : Continuous f) (s : ℝ × ℝ) :
    IntegrableOn (fun h => B (f h) (f (h + s)))
      (Ioc 0 P₁ ×ˢ Ioc 0 P₂) := by
  exact integrableOn_box P₁ P₂ _
    (continuous_form_comp B hf
      (hf.comp (continuous_id.add continuous_const)))

/-- Joint integrability on the two boxes supplies the hypothesis needed by Fubini. -/
private theorem integrableOn_weighted_boxCorrelation_integrand
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) (hf : Continuous f) (n : ℤ × ℤ) :
    IntegrableOn
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        boxWeight P₁ P₂ n z.2 * B (f z.1) (f (z.1 + z.2)))
      ((Ioc 0 P₁ ×ˢ Ioc 0 P₂) ×ˢ (Ioc 0 P₁ ×ˢ Ioc 0 P₂)) := by
  have hK : IsCompact (Icc (0 : ℝ) P₁ ×ˢ Icc (0 : ℝ) P₂) :=
    isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        boxWeight P₁ P₂ n z.2 * B (f z.1) (f (z.1 + z.2)))
      ((Icc (0 : ℝ) P₁ ×ˢ Icc (0 : ℝ) P₂) ×ˢ
        (Icc (0 : ℝ) P₁ ×ˢ Icc (0 : ℝ) P₂)) :=
    ContinuousOn.integrableOn_compact (hK.prod hK)
      (continuous_weighted_boxCorrelation_integrand B P₁ P₂ f hf n).continuousOn
  apply hi.mono_set
  intro z hz
  exact ⟨box_subset_closed P₁ P₂ hz.1, box_subset_closed P₁ P₂ hz.2⟩

/-- A local uniform bound sufficient for parameter-dependent integration. -/
private theorem exists_boxCorrelation_integrand_bound
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) (hf : Continuous f)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ h ∈ Ioc 0 P₁ ×ˢ Ioc 0 P₂, ∀ s ∈ K,
        ‖B (f h) (f (h + s))‖ ≤ C := by
  obtain ⟨M, hM_nonneg, hM⟩ := exists_box_bound P₁ P₂ f hf
  obtain ⟨N, hN_nonneg, hN⟩ :=
    exists_compact_translate_bound f hf
      (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc (0 : ℝ) P₁ ×ˢ Icc (0 : ℝ) P₂)) hK
  refine ⟨‖B‖ * (max M N) ^ 2,
    mul_nonneg (norm_nonneg B) (sq_nonneg _), ?_⟩
  intro h hh s hs
  have hh' : h ∈ Icc (0 : ℝ) P₁ ×ˢ Icc (0 : ℝ) P₂ :=
    ⟨⟨le_of_lt hh.1.1, hh.1.2⟩,
      ⟨le_of_lt hh.2.1, hh.2.2⟩⟩
  exact norm_form_le_of_norm_le B
    (hM_nonneg.trans (le_max_left M N))
    ((hM h hh).trans (le_max_left M N))
    ((hN h hh' s hs).trans (le_max_right M N))

private theorem boxWeight_smul_form_right
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (n : ℤ × ℤ) (h : ℝ × ℝ) (x y : E) :
    boxWeight P₁ P₂ n h • B x y =
      B x (boxWeight P₁ P₂ n h • y) := by
  rw [map_smul]

private theorem boxCoeff_form_right [CompleteSpace E]
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) (hf : Continuous f) (x : E) (n : ℤ × ℤ) :
    boxCoeff P₁ P₂ (fun h => B x (f h)) n =
      B x (boxCoeff P₁ P₂ f n) := by
  exact boxCoeff_map (B x) P₁ P₂ f hf n

/-- The conjugate-linear argument also commutes with the Bochner integral. -/
private theorem integral_form_left [CompleteSpace E]
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) (hf : Continuous f) (y : E) :
    (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, B (f h) y) =
      B (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, f h) y := by
  have hσ : ∀ (r : ℝ) (z : ℂ),
      (starRingEnd ℂ) (r • z) = r • (starRingEnd ℂ) z := by
    intro r z
    change (starRingEnd ℂ) ((r : ℂ) * z) =
      (r : ℂ) * (starRingEnd ℂ) z
    simp
  have hBi :
      IntegrableOn (fun h => B (f h)) (Ioc 0 P₁ ×ˢ Ioc 0 P₂) :=
    integrableOn_box P₁ P₂ _ (B.continuous.comp hf)
  rw [← ContinuousLinearMap.integral_apply hBi y]
  rw [ContinuousLinearMap.integral_comp_commSL hσ B
    (integrableOn_box P₁ P₂ f hf)]

private theorem form_real_smul_left
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (a : ℝ) (x y : E) :
    a • B x y = B (a • x) y := by
  change (a : ℂ) • B x y = B ((a : ℂ) • x) y
  simp only [map_smulₛₗ, ContinuousLinearMap.smul_apply, Complex.conj_ofReal]

/-- Conjugate linearity reverses the Fourier index in the first argument. -/
private theorem boxCoeff_form_left [CompleteSpace E]
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) (hf : Continuous f) (y : E) (n : ℤ × ℤ) :
    boxCoeff P₁ P₂ (fun h => B (f h) y) (-n) =
      B (boxCoeff P₁ P₂ f n) y := by
  rw [boxCoeff_eq_weight]
  calc
    ((P₁ * P₂)⁻¹ : ℝ) •
        (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
          boxWeight P₁ P₂ (-n) h • B (f h) y) =
      ((P₁ * P₂)⁻¹ : ℝ) •
        ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
          B (boxWeight P₁ P₂ n h • f h) y := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with h
      simp only [map_smulₛₗ, ContinuousLinearMap.smul_apply, boxWeight_conj]
    _ = ((P₁ * P₂)⁻¹ : ℝ) •
        B (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
          boxWeight P₁ P₂ n h • f h) y := by
      exact congrArg (fun z : ℂ => ((P₁ * P₂)⁻¹ : ℝ) • z)
        (integral_form_left B P₁ P₂
          (fun h : ℝ × ℝ => boxWeight P₁ P₂ n h • f h)
          ((continuous_boxWeight P₁ P₂ n).smul hf) y)
    _ = B (boxCoeff P₁ P₂ f n) y := by
      rw [boxCoeff_eq_weight, ← form_real_smul_left]

private noncomputable def boxCorrelation
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) (s : ℝ × ℝ) : ℂ :=
  ((P₁ * P₂)⁻¹ : ℝ) •
    ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, B (f h) (f (h + s))

private theorem boxCorrelation_zero
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) :
    boxCorrelation B P₁ P₂ f 0 =
      ((P₁ * P₂)⁻¹ : ℝ) •
        ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, B (f h) (f h) := by
  simp [boxCorrelation]

private theorem boxCorrelation_periodic
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) (p : ℝ × ℝ)
    (hp : ∀ h, f (h + p) = f h) (s : ℝ × ℝ) :
    boxCorrelation B P₁ P₂ f (s + p) =
      boxCorrelation B P₁ P₂ f s := by
  simp only [boxCorrelation, ← add_assoc, hp]

/-- Compact neighborhoods of the shift parameter give a dominating constant. -/
private theorem continuous_boxCorrelation
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) (hf : Continuous f) :
    Continuous (boxCorrelation B P₁ P₂ f) := by
  have hi : Continuous (fun s : ℝ × ℝ =>
      ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, B (f h) (f (h + s))) := by
    rw [continuous_iff_continuousAt]
    intro s₀
    rcases exists_compact_mem_nhds s₀ with ⟨U, hU_compact, hU_nhds⟩
    obtain ⟨C, hC_nonneg, hC⟩ :=
      exists_boxCorrelation_integrand_bound B P₁ P₂ f hf hU_compact
    apply continuousAt_of_dominated (bound := fun _ : ℝ × ℝ => C)
    · filter_upwards [] with s
      exact (continuous_form_comp B hf
        (hf.comp (continuous_id.add continuous_const))).aestronglyMeasurable
    · filter_upwards [hU_nhds] with s hs
      filter_upwards [ae_restrict_mem
        (measurableSet_Ioc.prod measurableSet_Ioc)] with h hh
      exact hC h hh s hs
    · exact integrableOn_box P₁ P₂ (fun _ => C) continuous_const
    · filter_upwards [] with h
      have hh : Continuous (fun s : ℝ × ℝ => B (f h) (f (h + s))) :=
        continuous_form_comp B continuous_const
          (hf.comp (continuous_const.add continuous_id))
      exact hh.continuousAt
  exact
    (show Continuous (fun _ : ℝ × ℝ => ((P₁ * P₂)⁻¹ : ℝ)) from
      continuous_const).smul hi

private theorem integrableOn_boxCorrelation
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) (hf : Continuous f) :
    IntegrableOn (boxCorrelation B P₁ P₂ f) (Ioc 0 P₁ ×ˢ Ioc 0 P₂) := by
  exact integrableOn_box P₁ P₂ _
    (continuous_boxCorrelation B P₁ P₂ f hf)

private theorem integrableOn_weighted_boxCorrelation
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) (hf : Continuous f) (n : ℤ × ℤ) :
    IntegrableOn
      (fun s => boxWeight P₁ P₂ n s * boxCorrelation B P₁ P₂ f s)
      (Ioc 0 P₁ ×ˢ Ioc 0 P₂) := by
  exact integrableOn_box P₁ P₂ _
    ((continuous_boxWeight P₁ P₂ n).mul
      (continuous_boxCorrelation B P₁ P₂ f hf))

/-- Fubini and the coefficient translation rule compute the correlation coefficient. -/
private theorem boxCoeff_boxCorrelation_of_translate [CompleteSpace E]
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) (hf : Continuous f) (n : ℤ × ℤ)
    (htranslate : ∀ h : ℝ × ℝ,
      boxCoeff P₁ P₂ (fun s => f (h + s)) n =
        boxWeight P₁ P₂ (-n) h • boxCoeff P₁ P₂ f n) :
    boxCoeff P₁ P₂ (boxCorrelation B P₁ P₂ f) n =
      B (boxCoeff P₁ P₂ f n) (boxCoeff P₁ P₂ f n) := by
  let Q : Set (ℝ × ℝ) := Ioc 0 P₁ ×ˢ Ioc 0 P₂
  let a : ℝ := (P₁ * P₂)⁻¹
  let c : E := boxCoeff P₁ P₂ f n
  have hi : Integrable
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        boxWeight P₁ P₂ n z.2 • B (f z.1) (f (z.1 + z.2)))
      ((volume.restrict Q).prod (volume.restrict Q)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_weighted_boxCorrelation_integrand B P₁ P₂ f hf n
  have hswap :
      (∫ s in Q, ∫ h in Q,
        boxWeight P₁ P₂ n s • B (f h) (f (h + s))) =
      ∫ h in Q, ∫ s in Q,
        boxWeight P₁ P₂ n s • B (f h) (f (h + s)) :=
    (integral_integral_swap hi).symm
  have hpoint (s : ℝ × ℝ) :
      boxWeight P₁ P₂ n s • boxCorrelation B P₁ P₂ f s =
        a • ∫ h in Q,
          boxWeight P₁ P₂ n s • B (f h) (f (h + s)) := by
    change boxWeight P₁ P₂ n s •
      (a • ∫ h in Q, B (f h) (f (h + s))) = _
    rw [integral_smul, smul_comm]
  calc
    boxCoeff P₁ P₂ (boxCorrelation B P₁ P₂ f) n =
        a • ∫ s in Q, a • ∫ h in Q,
          boxWeight P₁ P₂ n s • B (f h) (f (h + s)) := by
      rw [boxCoeff_eq_weight]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with s
      exact hpoint s
    _ = a • (a • ∫ s in Q, ∫ h in Q,
        boxWeight P₁ P₂ n s • B (f h) (f (h + s))) := by
      rw [integral_smul]
    _ = a • (a • ∫ h in Q, ∫ s in Q,
        boxWeight P₁ P₂ n s • B (f h) (f (h + s))) := by
      rw [hswap]
    _ = a • ∫ h in Q,
        boxCoeff P₁ P₂ (fun s => B (f h) (f (h + s))) n := by
      simp only [boxCoeff_eq_weight, integral_smul, a, Q]
    _ = a • ∫ h in Q,
        B (f h) (boxCoeff P₁ P₂ (fun s => f (h + s)) n) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with h
      exact boxCoeff_form_right B P₁ P₂ (fun s => f (h + s))
        (hf.comp (continuous_const.add continuous_id)) (f h) n
    _ = a • ∫ h in Q,
        B (f h) (boxWeight P₁ P₂ (-n) h • c) := by
      simp only [htranslate, c]
    _ = a • ∫ h in Q,
        boxWeight P₁ P₂ (-n) h • B (f h) c := by
      simp only [map_smul]
    _ = boxCoeff P₁ P₂ (fun h => B (f h) c) (-n) := by
      rfl
    _ = B c c := by
      exact boxCoeff_form_left B P₁ P₂ f hf c n

theorem integral_Ioc_translate_of_periodic [CompleteSpace E]
    {P : ℝ} (hP : 0 < P) (u : ℝ → E)
    (hp : Function.Periodic u P) (a : ℝ) :
    (∫ x in Ioc 0 P, u (a + x)) = ∫ x in Ioc 0 P, u x := by
  calc
    (∫ x in Ioc 0 P, u (a + x)) =
        ∫ x in 0..P, u (a + x) :=
      (intervalIntegral.integral_of_le hP.le).symm
    _ = ∫ x in a..a + P, u x := by
      simpa only [add_zero] using
        (intervalIntegral.integral_comp_add_left
          (f := u) (a := 0) (b := P) a)
    _ = ∫ x in 0..P, u x := by
      simpa only [zero_add] using hp.intervalIntegral_add_eq a 0
    _ = ∫ x in Ioc 0 P, u x :=
      intervalIntegral.integral_of_le hP.le

private theorem integral_box_eq_iterated [CompleteSpace E]
    (P₁ P₂ : ℝ) (g : ℝ × ℝ → E) (hg : Continuous g) :
    (∫ s in Ioc 0 P₁ ×ˢ Ioc 0 P₂, g s) =
      ∫ x in Ioc 0 P₁, ∫ y in Ioc 0 P₂, g (x, y) := by
  have hi : Integrable g
      ((volume.restrict (Ioc 0 P₁)).prod
        (volume.restrict (Ioc 0 P₂))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_box P₁ P₂ g hg
  have heq := integral_prod g hi
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at heq
  exact heq

private theorem integral_box_eq_iterated_symm [CompleteSpace E]
    (P₁ P₂ : ℝ) (g : ℝ × ℝ → E) (hg : Continuous g) :
    (∫ s in Ioc 0 P₁ ×ˢ Ioc 0 P₂, g s) =
      ∫ y in Ioc 0 P₂, ∫ x in Ioc 0 P₁, g (x, y) := by
  have hi : Integrable g
      ((volume.restrict (Ioc 0 P₁)).prod
        (volume.restrict (Ioc 0 P₂))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_box P₁ P₂ g hg
  have heq := integral_prod_symm g hi
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at heq
  exact heq

/-- The integration lemma needed for translation, with the Fourier weight removed. -/
theorem integral_box_translate_of_periodic [CompleteSpace E]
    {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂)
    (g : ℝ × ℝ → E) (hg : Continuous g)
    (hp₁ : ∀ s, g (s + (P₁, 0)) = g s)
    (hp₂ : ∀ s, g (s + (0, P₂)) = g s)
    (h : ℝ × ℝ) :
    (∫ s in Ioc 0 P₁ ×ˢ Ioc 0 P₂, g (h + s)) =
      ∫ s in Ioc 0 P₁ ×ˢ Ioc 0 P₂, g s := by
  calc
    (∫ s in Ioc 0 P₁ ×ˢ Ioc 0 P₂, g (h + s)) =
        ∫ x in Ioc 0 P₁, ∫ y in Ioc 0 P₂,
          g (h.1 + x, h.2 + y) := by
      exact integral_box_eq_iterated P₁ P₂
        (fun s => g (h + s))
        (hg.comp (continuous_const.add continuous_id))
    _ = ∫ x in Ioc 0 P₁, ∫ y in Ioc 0 P₂,
        g (h.1 + x, y) := by
      apply integral_congr_ae
      filter_upwards [] with x
      refine integral_Ioc_translate_of_periodic h₂
        (fun y => g (h.1 + x, y)) ?_ h.2
      intro y
      have hp := hp₂ (h.1 + x, y)
      change g ((h.1 + x) + 0, y + P₂) = g (h.1 + x, y) at hp
      simpa only [add_zero] using hp
    _ = ∫ y in Ioc 0 P₂, ∫ x in Ioc 0 P₁,
        g (h.1 + x, y) := by
      apply integral_integral_swap
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact integrableOn_box P₁ P₂
        (fun z : ℝ × ℝ => g (h.1 + z.1, z.2))
        (hg.comp
          ((continuous_const.add continuous_fst).prodMk continuous_snd))
    _ = ∫ y in Ioc 0 P₂, ∫ x in Ioc 0 P₁, g (x, y) := by
      apply integral_congr_ae
      filter_upwards [] with y
      refine integral_Ioc_translate_of_periodic h₁
        (fun x => g (x, y)) ?_ h.1
      intro x
      have hp := hp₁ (x, y)
      change g (x + P₁, y + 0) = g (x, y) at hp
      simpa only [add_zero] using hp
    _ = ∫ s in Ioc 0 P₁ ×ˢ Ioc 0 P₂, g s :=
      (integral_box_eq_iterated_symm P₁ P₂ g hg).symm

/-- The weighted periodic integrand has a shift-invariant integral over a period box. -/
private theorem integral_weighted_box_translate [CompleteSpace E]
    {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂)
    (f : ℝ × ℝ → E) (hf : Continuous f)
    (hp₁ : ∀ h, f (h + (P₁, 0)) = f h)
    (hp₂ : ∀ h, f (h + (0, P₂)) = f h)
    (n : ℤ × ℤ) (h : ℝ × ℝ) :
    (∫ s in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
      boxWeight P₁ P₂ n (h + s) • f (h + s)) =
    ∫ s in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
      boxWeight P₁ P₂ n s • f s := by
  refine integral_box_translate_of_periodic h₁ h₂
    (fun s => boxWeight P₁ P₂ n s • f s)
    ((continuous_boxWeight P₁ P₂ n).smul hf) ?_ ?_ h
  · intro s
    rw [boxWeight_add, boxWeight_period_fst P₁ P₂ (ne_of_gt h₁) n,
      mul_one, hp₁]
  · intro s
    rw [boxWeight_add, boxWeight_period_snd P₁ P₂ (ne_of_gt h₂) n,
      mul_one, hp₂]

private theorem normalized_integral_box_const [CompleteSpace E]
    {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂) (v : E) :
    ((P₁ * P₂)⁻¹ : ℝ) •
      (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, v) = v := by
  rw [integral_box_eq_iterated P₁ P₂ (fun _ => v) continuous_const]
  have hi : (∫ y in Ioc (0 : ℝ) P₂, v) = P₂ • v := by
    rw [← intervalIntegral.integral_of_le h₂.le]
    simp
  rw [hi, ← intervalIntegral.integral_of_le h₁.le]
  simp only [intervalIntegral.integral_const, sub_zero, smul_smul]
  rw [inv_mul_cancel₀ (mul_ne_zero (ne_of_gt h₁) (ne_of_gt h₂)), one_smul]

private theorem exp_neg_I_half_period (P k : ℝ)
    (hP : P ≠ 0) (hk : k ≠ 0) :
    Complex.exp
      (-(Complex.I * (2 * Real.pi * k / P * (-P / (2 * k)) : ℝ))) =
      -1 := by
  have ht :
      2 * Real.pi * k / P * (-P / (2 * k)) = -Real.pi := by
    field_simp [hP, hk] <;> ring
  rw [ht]
  have he :
      -(Complex.I * ((-Real.pi : ℝ) : ℂ)) =
        (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_pi_mul_I]

private theorem exists_boxWeight_eq_neg_one
    {P₁ P₂ : ℝ} (h₁ : P₁ ≠ 0) (h₂ : P₂ ≠ 0)
    (n : ℤ × ℤ) (hn : n ≠ 0) :
    ∃ h : ℝ × ℝ, boxWeight P₁ P₂ n h = -1 := by
  by_cases hn₁ : n.1 = 0
  · have hn₂ : n.2 ≠ 0 := by
      intro h
      apply hn
      exact Prod.ext hn₁ h
    refine ⟨(0, -P₂ / (2 * (n.2 : ℝ))), ?_⟩
    change Complex.exp (-(Complex.I *
      (2 * Real.pi * (n.1 : ℝ) / P₁ * 0 +
        2 * Real.pi * (n.2 : ℝ) / P₂ *
          (-P₂ / (2 * (n.2 : ℝ))) : ℝ))) = -1
    simp only [mul_zero, zero_add]
    exact exp_neg_I_half_period P₂ (n.2 : ℝ) h₂ (by exact_mod_cast hn₂)
  · refine ⟨(-P₁ / (2 * (n.1 : ℝ)), 0), ?_⟩
    change Complex.exp (-(Complex.I *
      (2 * Real.pi * (n.1 : ℝ) / P₁ *
          (-P₁ / (2 * (n.1 : ℝ))) +
        2 * Real.pi * (n.2 : ℝ) / P₂ * 0 : ℝ))) = -1
    simp only [mul_zero, add_zero]
    exact exp_neg_I_half_period P₁ (n.1 : ℝ) h₁ (by exact_mod_cast hn₁)

/-- Translation by a point where a nontrivial character is `-1` makes its integral vanish. -/
private theorem integral_boxWeight_eq_zero
    {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂)
    (n : ℤ × ℤ) (hn : n ≠ 0) :
    (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, boxWeight P₁ P₂ n h) = 0 := by
  obtain ⟨h, hh⟩ :=
    exists_boxWeight_eq_neg_one (ne_of_gt h₁) (ne_of_gt h₂) n hn
  have ht := integral_box_translate_of_periodic h₁ h₂
    (boxWeight P₁ P₂ n) (continuous_boxWeight P₁ P₂ n)
    (fun s => by
      rw [boxWeight_add,
        boxWeight_period_fst P₁ P₂ (ne_of_gt h₁) n, mul_one])
    (fun s => by
      rw [boxWeight_add,
        boxWeight_period_snd P₁ P₂ (ne_of_gt h₂) n, mul_one])
    h
  simp only [boxWeight_add, integral_const_mul, hh] at ht
  linear_combination -(1 / 2 : ℂ) * ht

/-- Orthogonality, expressed as the coefficient of a single vector-valued mode. -/
private theorem boxCoeff_mode [CompleteSpace E]
    {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂)
    (m n : ℤ × ℤ) (v : E) :
    boxCoeff P₁ P₂ (fun h => boxWeight P₁ P₂ (-m) h • v) n =
      if n = m then v else 0 := by
  classical
  rw [boxCoeff_eq_weight]
  simp only [smul_smul, ← boxWeight_add_index]
  split_ifs with hnm
  · subst n
    simp only [add_neg_cancel]
    change ((P₁ * P₂)⁻¹ : ℝ) •
      (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
        boxWeight P₁ P₂ (0, 0) h • v) = v
    simp only [boxWeight_zero_index, one_smul]
    exact normalized_integral_box_const h₁ h₂ v
  · have hne : n + -m ≠ 0 := by
      intro h
      apply hnm
      exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)
    rw [integral_smul_const, integral_boxWeight_eq_zero h₁ h₂ (n + -m) hne]
    simp

private noncomputable def boxFourierSum
    (P₁ P₂ : ℝ) (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → E)
    (h : ℝ × ℝ) : E :=
  ∑ n ∈ s, boxWeight P₁ P₂ (-n) h • c n

private theorem continuous_boxFourierSum
    (P₁ P₂ : ℝ) (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → E) :
    Continuous (boxFourierSum P₁ P₂ s c) := by
  unfold boxFourierSum boxWeight
  fun_prop

private theorem boxCoeff_boxFourierSum [CompleteSpace E]
    {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂)
    (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → E) (n : ℤ × ℤ) :
    boxCoeff P₁ P₂ (boxFourierSum P₁ P₂ s c) n =
      if n ∈ s then c n else 0 := by
  classical
  unfold boxFourierSum
  rw [boxCoeff_eq_weight]
  simp only [Finset.smul_sum]
  rw [integral_finset_sum s (fun m _ =>
    integrableOn_weighted_box P₁ P₂
      (fun h => boxWeight P₁ P₂ (-m) h • c m)
      ((continuous_boxWeight P₁ P₂ (-m)).smul continuous_const) n)]
  rw [Finset.smul_sum]
  change (∑ m ∈ s,
    boxCoeff P₁ P₂ (fun h => boxWeight P₁ P₂ (-m) h • c m) n) = _
  simp_rw [boxCoeff_mode h₁ h₂]
  simp [eq_comm]

/-- Pairing with a finite Fourier sum only uses the corresponding coefficients. -/
private theorem integral_form_boxFourierSum [CompleteSpace E]
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (P₁ P₂ : ℝ)
    (f : ℝ × ℝ → E) (hf : Continuous f)
    (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → E) :
    ((P₁ * P₂)⁻¹ : ℝ) •
      (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
        B (f h) (boxFourierSum P₁ P₂ s c h)) =
      ∑ n ∈ s, B (boxCoeff P₁ P₂ f n) (c n) := by
  classical
  have hi (n : ℤ × ℤ) :
      IntegrableOn
        (fun h : ℝ × ℝ =>
          boxWeight P₁ P₂ (-n) h • B (f h) (c n))
        (Ioc 0 P₁ ×ˢ Ioc 0 P₂) := by
    exact integrableOn_box P₁ P₂ _
      ((continuous_boxWeight P₁ P₂ (-n)).smul
        (continuous_form_comp B hf continuous_const))
  unfold boxFourierSum
  simp only [map_sum, map_smul]
  rw [integral_finset_sum s (fun n _ => hi n)]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  change boxCoeff P₁ P₂ (fun h => B (f h) (c n)) (-n) = _
  exact boxCoeff_form_left B P₁ P₂ f hf (c n) n

/-- Rescaling of an integral over a box. -/
private theorem integral_box_rescale {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂) (F : ℝ × ℝ → ℂ) (hF : Continuous F) :
    ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, F h = (P₁ * P₂ : ℝ) • ∫ h in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, F (P₁ * h.1, P₂ * h.2) := by
  have hF' : Continuous fun h : ℝ × ℝ => F (P₁ * h.1, P₂ * h.2) := hF.comp (by fun_prop)
  rw [Measure.volume_eq_prod, setIntegral_prod _ (integrableOn_box P₁ P₂ F hF), setIntegral_prod _ (integrableOn_box 1 1 _ hF')]
  have e₂ : ∀ x, ∫ y in Ioc 0 P₂, F (x, y) = P₂ • ∫ y in Ioc (0 : ℝ) 1, F (x, P₂ * y) := fun x => by
    rw [← intervalIntegral.integral_of_le h₂.le, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.smul_integral_comp_mul_left (fun y => F (x, y)), mul_zero, mul_one]
  simp only [e₂]
  rw [integral_smul, ← intervalIntegral.integral_of_le h₁.le, ← intervalIntegral.integral_of_le zero_le_one, mul_comm P₁ P₂, mul_smul,
    intervalIntegral.smul_integral_comp_mul_left (fun x => ∫ y in Ioc (0 : ℝ) 1, F (x, P₂ * y)), mul_zero, mul_one]

/-- The quotient and change-of-variables part of scalar reconstruction. -/
private theorem exists_boxCoeff_torus_model
    {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂)
    (g : ℝ × ℝ → ℂ) (hg : Continuous g)
    (hp₁ : ∀ h, g (h + (P₁, 0)) = g h)
    (hp₂ : ∀ h, g (h + (0, P₂)) = g h) :
    ∃ G : C(UnitAddTorus (Fin 2), ℂ),
      G 0 = g 0 ∧
      ∀ n : Fin 2 → ℤ,
        UnitAddTorus.mFourierCoeff G n =
          boxCoeff P₁ P₂ g (n 0, n 1) := by
  let π₀ : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun x i => (x i : UnitAddCircle)
  have hπ : IsOpenQuotientMap π₀ := IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  let g₀ : C(Fin 2 → ℝ, ℂ) := ⟨fun x => g (P₁ * x 0, P₂ * x 1), hg.comp (by fun_prop)⟩
  have hfac : ∀ x y, π₀ x = π₀ y → g₀ x = g₀ y := by
    intro x y hxy
    have hint : ∀ i, ∃ n : ℤ, x i = y i + n := fun i => by
      have h := congrFun hxy i
      have h0 : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]; exact h
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
      exact ⟨n, by rw [zsmul_eq_mul, mul_one] at hn; linarith⟩
    obtain ⟨n, hn⟩ := hint 0
    obtain ⟨m, hm⟩ := hint 1
    have q₁ := Function.Periodic.zsmul (f := g) (c := (P₁, 0)) hp₁ n (P₁ * y 0, P₂ * y 1)
    have q₂ := Function.Periodic.zsmul (f := g) (c := (0, P₂)) hp₂ m ((P₁ * y 0, P₂ * y 1) + n • (P₁, 0))
    change g (P₁ * x 0, P₂ * x 1) = g (P₁ * y 0, P₂ * y 1)
    rw [← q₁, ← q₂, hn, hm]
    congr 1
    ext <;> simp <;> ring
  let πc : C(Fin 2 → ℝ, UnitAddTorus (Fin 2)) := ⟨π₀, hπ.continuous⟩
  have hq : IsQuotientMap πc := hπ.isQuotientMap
  have hfac' : Function.FactorsThrough g₀ πc := fun x y h => hfac x y h
  let G : C(UnitAddTorus (Fin 2), ℂ) := hq.lift g₀ hfac'
  have hG : ∀ x, G (π₀ x) = g (P₁ * x 0, P₂ * x 1) := fun x =>
    congrArg (fun f : C(Fin 2 → ℝ, ℂ) => f x) (hq.lift_comp g₀ hfac')
  refine ⟨G, ?_, fun n => ?_⟩
  · have h := hG 0
    have e : π₀ 0 = 0 := by
      funext i
      simp [π₀]
    rw [e] at h
    exact h.trans (congrArg g (by ext <;> simp))
  · rw [UnitAddTorus.mFourierCoeff_eq_integral G n 0]
    let F : ℝ × ℝ → ℂ := fun h => Complex.exp (-(Complex.I * (2 * Real.pi * n 0 / P₁ * h.1 + 2 * Real.pi * n 1 / P₂ * h.2 : ℝ))) • g h
    have hF : Continuous F := by
      simp only [F, smul_eq_mul]
      exact Continuous.mul (by fun_prop) hg
    have hP₁ : (P₁ : ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
    have hP₂ : (P₂ : ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
    have hset : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin 2 → ℝ) i) ((0 : Fin 2 → ℝ) i + 1)} =
        MeasurableEquiv.finTwoArrow ⁻¹' (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
      ext x
      simp [Fin.forall_fin_two, MeasurableEquiv.finTwoArrow]
    have hpt : ∀ x : Fin 2 → ℝ, UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) • G (fun i => (x i : UnitAddCircle)) =
        (fun h : ℝ × ℝ => F (P₁ * h.1, P₂ * h.2)) (MeasurableEquiv.finTwoArrow x) := fun x => by
      have hGx : G (fun i => (x i : UnitAddCircle)) = g (P₁ * x 0, P₂ * x 1) := hG x
      rw [hGx]
      change _ = F (P₁ * x 0, P₂ * x 1)
      simp only [F]
      congr 1
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, fourier_coe_apply, ← Complex.exp_add, Pi.neg_apply]
      congr 1
      push_cast
      field_simp
      ring
    rw [hset]
    simp only [hpt]
    rw [(volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
      (fun h : ℝ × ℝ => F (P₁ * h.1, P₂ * h.2))]
    rw [boxCoeff, integral_box_rescale h₁ h₂ F hF, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- Scalar Fourier reconstruction at zero for the normalized box coefficients. -/
private theorem hasSum_boxCoeff_apply_zero
    {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂)
    (g : ℝ × ℝ → ℂ) (hg : Continuous g)
    (hp₁ : ∀ h, g (h + (P₁, 0)) = g h)
    (hp₂ : ∀ h, g (h + (0, P₂)) = g h)
    (hs : Summable (boxCoeff P₁ P₂ g)) :
    HasSum (boxCoeff P₁ P₂ g) (g 0) := by
  obtain ⟨G, hzero, hcoeff⟩ :=
    exists_boxCoeff_torus_model h₁ h₂ g hg hp₁ hp₂
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun n => (n 0, n 1)
      invFun := fun z i => if i = 0 then z.1 else z.2
      left_inv := by
        intro n
        funext i
        fin_cases i <;> simp
      right_inv := by
        intro z
        simp }
  have hsG : Summable (UnitAddTorus.mFourierCoeff G) := by
    have hh : Summable
        (fun n : Fin 2 → ℤ => boxCoeff P₁ P₂ g (n 0, n 1)) :=
      hs.comp_injective e.injective
    have hfun :
        UnitAddTorus.mFourierCoeff G =
          (fun n : Fin 2 → ℤ => boxCoeff P₁ P₂ g (n 0, n 1)) :=
      funext hcoeff
    rw [hfun]
    exact hh
  have hz (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourier n (0 : UnitAddTorus (Fin 2)) = 1 := by
    simp [UnitAddTorus.mFourier, fourier_eval_zero]
  have hseries :=
    UnitAddTorus.hasSum_mFourier_series_apply_of_summable
      (f := G) hsG (0 : UnitAddTorus (Fin 2))
  have ht : HasSum
      (fun n : Fin 2 → ℤ => boxCoeff P₁ P₂ g (e n)) (g 0) := by
    change HasSum
      (fun n : Fin 2 → ℤ => boxCoeff P₁ P₂ g (n 0, n 1)) (g 0)
    simpa only [hcoeff, hz, smul_eq_mul, mul_one, hzero] using hseries
  exact e.hasSum_iff.mp ht

end Auxiliary

/-- The squared-error identity underlying the finite Bessel inequality.
The mode coefficients and the two pairings are supplied by
`boxCoeff_boxFourierSum` and `integral_form_boxFourierSum`. -/
private theorem boxFourierSum_residual_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂)
    (f : ℝ × ℝ → E) (hf : Continuous f) (s : Finset (ℤ × ℤ)) :
    (P₁ * P₂)⁻¹ *
        (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
          ‖f h - boxFourierSum P₁ P₂ s (boxCoeff P₁ P₂ f) h‖ ^ 2) =
      (P₁ * P₂)⁻¹ *
          (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖f h‖ ^ 2) -
        ∑ n ∈ s, ‖boxCoeff P₁ P₂ f n‖ ^ 2 := by
  classical
  let c : ℤ × ℤ → E := boxCoeff P₁ P₂ f
  let p : ℝ × ℝ → E := boxFourierSum P₁ P₂ s c
  let a : ℝ := (P₁ * P₂)⁻¹
  let Q : Set (ℝ × ℝ) := Ioc 0 P₁ ×ˢ Ioc 0 P₂
  have hp : Continuous p :=
    continuous_boxFourierSum P₁ P₂ s c
  have hself (x : E) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
    exact inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hpair (u : ℝ × ℝ → E) (hu : Continuous u) :
      a * (∫ h in Q, (inner ℂ (u h) (p h)).re) =
        ∑ n ∈ s, (inner ℂ (boxCoeff P₁ P₂ u n) (c n)).re := by
    have h :=
      integral_form_boxFourierSum (innerSL ℂ) P₁ P₂ u hu s c
    have hr := congrArg (Complex.reCLM : ℂ → ℝ) h
    simp only [map_smul, map_sum, innerSL_apply_apply, smul_eq_mul] at hr
    have hi : IntegrableOn
        (fun h => inner ℂ (u h) (p h)) Q :=
      integrableOn_box P₁ P₂ _
        (continuous_form_comp (innerSL ℂ) hu hp)
    have hire :
        (∫ h in Q, inner ℂ (u h) (p h)).re =
          ∫ h in Q, (inner ℂ (u h) (p h)).re := by
      exact (Complex.reCLM.integral_comp_comm hi).symm
    change a * (∫ h in Q, inner ℂ (u h) (p h)).re =
      ∑ n ∈ s, (inner ℂ (boxCoeff P₁ P₂ u n) (c n)).re at hr
    rw [hire] at hr
    exact hr
  have hcross :
      a * (∫ h in Q, (inner ℂ (f h) (p h)).re) =
        ∑ n ∈ s, ‖c n‖ ^ 2 := by
    simpa only [c, hself] using (hpair f hf)
  have hpcoeff (n : ℤ × ℤ) (hn : n ∈ s) :
      boxCoeff P₁ P₂ p n = c n := by
    change boxCoeff P₁ P₂ (boxFourierSum P₁ P₂ s c) n = c n
    rw [boxCoeff_boxFourierSum h₁ h₂, if_pos hn]
  have henergy :
      a * (∫ h in Q, ‖p h‖ ^ 2) =
        ∑ n ∈ s, ‖c n‖ ^ 2 := by
    calc
      a * (∫ h in Q, ‖p h‖ ^ 2) =
          ∑ n ∈ s, (inner ℂ (boxCoeff P₁ P₂ p n) (c n)).re := by
        simpa only [hself] using (hpair p hp)
      _ = ∑ n ∈ s, ‖c n‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [hpcoeff n hn, hself]
  have hpoint (x y : E) :
      ‖x - y‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * (inner ℂ x y).re + ‖y‖ ^ 2 := by
    have hh : (inner ℂ (x - y) (x - y)).re = ‖x - y‖ ^ 2 :=
      hself (x - y)
    have hs := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) x y)
    simp only [Complex.conj_re] at hs
    simp only [inner_sub_left, inner_sub_right, Complex.sub_re, hself] at hh
    linarith
  have hfi : IntegrableOn (fun h => ‖f h‖ ^ 2) Q :=
    integrableOn_box P₁ P₂ _ (hf.norm.pow 2)
  have hpi : IntegrableOn (fun h => ‖p h‖ ^ 2) Q :=
    integrableOn_box P₁ P₂ _ (hp.norm.pow 2)
  have hci : IntegrableOn
      (fun h => (inner ℂ (f h) (p h)).re) Q :=
    integrableOn_box P₁ P₂ _ (by fun_prop)
  have hexp :
      (∫ h in Q, ‖f h - p h‖ ^ 2) =
        (∫ h in Q, ‖f h‖ ^ 2) -
          2 * (∫ h in Q, (inner ℂ (f h) (p h)).re) +
          (∫ h in Q, ‖p h‖ ^ 2) := by
    calc
      (∫ h in Q, ‖f h - p h‖ ^ 2) =
          ∫ h in Q,
            ‖f h‖ ^ 2 - 2 * (inner ℂ (f h) (p h)).re + ‖p h‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [] with h
        exact hpoint (f h) (p h)
      _ = (∫ h in Q, ‖f h‖ ^ 2 -
            2 * (inner ℂ (f h) (p h)).re) +
          (∫ h in Q, ‖p h‖ ^ 2) := by
        exact integral_add (hfi.sub (hci.const_mul 2)) hpi
      _ = ((∫ h in Q, ‖f h‖ ^ 2) -
            (∫ h in Q, 2 * (inner ℂ (f h) (p h)).re)) +
          (∫ h in Q, ‖p h‖ ^ 2) := by
        exact congrArg
          (fun t : ℝ => t + (∫ h in Q, ‖p h‖ ^ 2))
          (integral_sub hfi (hci.const_mul 2))
      _ = _ := by
        rw [integral_const_mul]
  change a * (∫ h in Q, ‖f h - p h‖ ^ 2) =
    a * (∫ h in Q, ‖f h‖ ^ 2) - ∑ n ∈ s, ‖c n‖ ^ 2
  rw [hexp]
  nlinarith only [hcross, henergy]

/-- The finite Bessel inequality; periodicity of the function is not needed here. -/
private theorem sum_sq_boxCoeff_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂)
    (f : ℝ × ℝ → E) (hf : Continuous f) (s : Finset (ℤ × ℤ)) :
    (∑ n ∈ s, ‖boxCoeff P₁ P₂ f n‖ ^ 2) ≤
      (P₁ * P₂)⁻¹ *
        ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖f h‖ ^ 2 := by
  have hn :
      0 ≤ (P₁ * P₂)⁻¹ *
        (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂,
          ‖f h - boxFourierSum P₁ P₂ s (boxCoeff P₁ P₂ f) h‖ ^ 2) :=
    mul_nonneg
      (inv_nonneg.mpr (mul_nonneg h₁.le h₂.le))
      (integral_nonneg (fun h => sq_nonneg _))
  rw [boxFourierSum_residual_identity h₁ h₂ f hf s] at hn
  linarith

/-- The vector-valued Bessel estimate gives square-summability of the coefficients. -/
private theorem summable_sq_boxCoeff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂)
    (f : ℝ × ℝ → E) (hf : Continuous f)
    (hp₁ : ∀ h, f (h + (P₁, 0)) = f h)
    (hp₂ : ∀ h, f (h + (0, P₂)) = f h) :
    Summable (fun n : ℤ × ℤ => ‖boxCoeff P₁ P₂ f n‖ ^ 2) := by
  exact summable_of_sum_le (fun n => sq_nonneg ‖boxCoeff P₁ P₂ f n‖)
    (fun s => sum_sq_boxCoeff_le h₁ h₂ f hf s)

/-- Parseval's identity: the mean value of `B(f, f)` is the sum of `B` over the Fourier coefficients. -/
theorem hasSum_form_boxCoeff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂) (f : ℝ × ℝ → E) (hf : Continuous f)
    (hp₁ : ∀ h, f (h + (P₁, 0)) = f h) (hp₂ : ∀ h, f (h + (0, P₂)) = f h) :
    HasSum (fun n : ℤ × ℤ => B (boxCoeff P₁ P₂ f n) (boxCoeff P₁ P₂ f n))
      (((P₁ * P₂)⁻¹ : ℝ) • ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, B (f h) (f h)) := by
  have htranslate (n : ℤ × ℤ) (h : ℝ × ℝ) :
      boxCoeff P₁ P₂ (fun s => f (h + s)) n =
        boxWeight P₁ P₂ (-n) h • boxCoeff P₁ P₂ f n :=
    boxCoeff_translate_of_integral_eq P₁ P₂ f n h
      (integral_weighted_box_translate h₁ h₂ f hf hp₁ hp₂ n h)
  have hcoeff (n : ℤ × ℤ) :
      boxCoeff P₁ P₂ (boxCorrelation B P₁ P₂ f) n =
        B (boxCoeff P₁ P₂ f n) (boxCoeff P₁ P₂ f n) :=
    boxCoeff_boxCorrelation_of_translate B P₁ P₂ f hf n (htranslate n)
  have hcoeff_fun :
      boxCoeff P₁ P₂ (boxCorrelation B P₁ P₂ f) =
        (fun n : ℤ × ℤ => B (boxCoeff P₁ P₂ f n) (boxCoeff P₁ P₂ f n)) :=
    funext hcoeff
  have hsum :
      Summable (fun n : ℤ × ℤ =>
        B (boxCoeff P₁ P₂ f n) (boxCoeff P₁ P₂ f n)) :=
    summable_form_of_summable_sq B (boxCoeff P₁ P₂ f)
      (summable_sq_boxCoeff h₁ h₂ f hf hp₁ hp₂)
  have hsumΦ : Summable (boxCoeff P₁ P₂ (boxCorrelation B P₁ P₂ f)) := by
    rw [hcoeff_fun]
    exact hsum
  have hseries :=
    hasSum_boxCoeff_apply_zero h₁ h₂ (boxCorrelation B P₁ P₂ f)
      (continuous_boxCorrelation B P₁ P₂ f hf)
      (fun s => boxCorrelation_periodic B P₁ P₂ f (P₁, 0) hp₁ s)
      (fun s => boxCorrelation_periodic B P₁ P₂ f (0, P₂) hp₂ s)
      hsumΦ
  rw [hcoeff_fun] at hseries
  rw [← boxCorrelation_zero B P₁ P₂ f]
  exact hseries

end ShearStability.Periods
