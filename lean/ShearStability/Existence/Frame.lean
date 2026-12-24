-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Existence.Basic
public import ShearStability.Existence.Injective
public import ShearStability.Existence.Work
public import ShearStability.Existence.Dense
public import ShearStability.Concrete.System

/-!
# The energy system of a flow has a frame
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- For a test pair the nonlinear term is a bounded bilinear form on `H`. -/
theorem exists_form_conv {D : Domain} (hper : D.IsPeriodic) (φ : spaceV D) :
    ∃ B : spaceH D →L[ℝ] spaceH D →L[ℝ] ℝ, φ ∈ testV D → ∀ h : spaceH D, convPair D φ h = B h h := by
  by_cases hφ : φ ∈ testV D
  · obtain ⟨ψ, hψ, -, h₂⟩ := hφ
    replace h₂ : (φ : Pair D).snd =ᵐ[D.boxMeasure] gradient ψ := h₂
    obtain ⟨B, hB⟩ := exists_convection_eq_form hper hψ
    refine ⟨B.bilinearComp (spaceH D).subtypeL (spaceH D).subtypeL, fun _ h => ?_⟩
    rw [convPair_eq h₂, hB]
    rfl
  · exact ⟨0, fun h => absurd h hφ⟩

theorem convection_add {D : Domain} (hper : D.IsPeriodic) {φ ψ : Point → Vec} (hφ : IsTestField D φ) (hψ : IsTestField D ψ) (f : L2Vec D) :
    convection D (φ + ψ) f = convection D φ f + convection D ψ f := by
  unfold convection
  rw [← integral_add (integrable_convectionDensity hper hφ f) (integrable_convectionDensity hper hψ f)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [ShearFlow.convectionDensity, gradient_add hφ.smooth hψ.smooth, Pi.add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem convection_smul {D : Domain} {φ : Point → Vec} (hφ : IsTestField D φ) (c : ℝ) (f : L2Vec D) :
    convection D (c • φ) f = c * convection D φ f := by
  unfold convection
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [ShearFlow.convectionDensity, gradient_smul hφ.smooth, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring

theorem convPair_add {D : Domain} (hper : D.IsPeriodic) {φ ψ : spaceV D} (hφ : φ ∈ testV D) (hψ : ψ ∈ testV D) (f : L2Vec D) :
    convPair D (φ + ψ : spaceV D) f = convPair D φ f + convPair D ψ f := by
  obtain ⟨φ', hφ', -, h₁⟩ := hφ
  obtain ⟨ψ', hψ', -, h₂⟩ := hψ
  replace h₁ : (φ : Pair D).snd =ᵐ[D.boxMeasure] gradient φ' := h₁
  replace h₂ : (ψ : Pair D).snd =ᵐ[D.boxMeasure] gradient ψ' := h₂
  have h₃ : ((φ + ψ : spaceV D) : Pair D).snd =ᵐ[D.boxMeasure] gradient (φ' + ψ') := by
    rw [gradient_add hφ'.smooth hψ'.smooth]
    exact (Lp.coeFn_add _ _).trans (h₁.add h₂)
  rw [convPair_eq h₁, convPair_eq h₂, convPair_eq h₃, convection_add hper hφ' hψ']

theorem convPair_smul {D : Domain} (c : ℝ) {φ : spaceV D} (hφ : φ ∈ testV D) (f : L2Vec D) :
    convPair D (c • φ : spaceV D) f = c * convPair D φ f := by
  obtain ⟨φ', hφ', -, h₁⟩ := hφ
  replace h₁ : (φ : Pair D).snd =ᵐ[D.boxMeasure] gradient φ' := h₁
  have h₃ : ((c • φ : spaceV D) : Pair D).snd =ᵐ[D.boxMeasure] gradient (c • φ') := by
    rw [gradient_smul hφ'.smooth]
    exact (Lp.coeFn_smul _ _).trans (h₁.const_smul c)
  rw [convPair_eq h₁, convPair_eq h₃, convection_smul hφ']

theorem convPair_self {D : Domain} (hD : D.PosPeriods) (hper : D.IsPeriodic) {φ : spaceV D} (hφ : φ ∈ testV D) :
    convPair D φ (φ : Pair D).fst = 0 := by
  obtain ⟨φ', hφ', h₁, h₂⟩ := hφ
  replace h₁ : (φ : Pair D).fst =ᵐ[D.boxMeasure] φ' := h₁
  replace h₂ : (φ : Pair D).snd =ᵐ[D.boxMeasure] gradient φ' := h₂
  rw [convPair_eq h₂, ← convection_self hD hper hφ']
  refine integral_congr_ae ?_
  filter_upwards [h₁] with p hp
  simp only [hp]

/-! ## Density -/

/-- A uniformly small pair is small in the norm. -/
theorem norm_pair_le {D : Domain} (hper : D.IsPeriodic) : ∃ C, 0 ≤ C ∧ ∀ (w : Pair D) (δ : ℝ), 0 ≤ δ → (∀ᵐ p ∂D.boxMeasure, ‖w.fst p‖ ≤ δ) →
    (∀ᵐ p ∂D.boxMeasure, ‖w.snd p‖ ≤ δ) → ‖w‖ ≤ C * δ := by
  have := isFiniteMeasure_boxMeasure hper
  refine ⟨2 * (measureUnivNNReal D.boxMeasure : ℝ) ^ (2 : ENNReal).toReal⁻¹, by positivity, fun w δ hδ h₁ h₂ => ?_⟩
  have e₁ := Lp.norm_le_of_ae_bound hδ h₁
  have e₂ := Lp.norm_le_of_ae_bound hδ h₂
  have e₃ : ‖w‖ ^ 2 = ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 w
  have e₄ : ‖w‖ ≤ ‖w.fst‖ + ‖w.snd‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [norm_nonneg w.fst, norm_nonneg w.snd]
  linarith

/-- With a uniformly small gradient the nonlinear term is small. -/
theorem abs_convPair_le {D : Domain} (w : Pair D) {δ : ℝ} (h : ∀ᵐ p ∂D.boxMeasure, ‖w.snd p‖ ≤ δ) (f : L2Vec D) :
    |convPair D w f| ≤ 9 * δ * ‖f‖ ^ 2 := by
  have h1 : ∫ p, ‖f p‖ * ‖f p‖ ∂D.boxMeasure ≤ ‖f‖ * ‖f‖ := IsBilinearDensity.integral_norm_mul_norm_le f f
  have h2 : Integrable (fun p => 9 * δ * (‖f p‖ * ‖f p‖)) D.boxMeasure := (IsBilinearDensity.integrable_norm_mul_norm f f).const_mul _
  by_cases hδ : 0 ≤ δ
  · have h3 : ‖convPair D w f‖ ≤ ∫ p, 9 * δ * (‖f p‖ * ‖f p‖) ∂D.boxMeasure := by
      refine norm_integral_le_of_norm_le h2 ?_
      filter_upwards [h] with p hp
      have h4 : ∀ l i : Fin 3, |f p i * f p l * w.snd p (l, i)| ≤ ‖f p‖ * ‖f p‖ * δ := fun l i => by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (abs_component_le _ _) (abs_component_le _ _) (abs_nonneg _) (norm_nonneg _))
          ((abs_component_le _ _).trans hp) (abs_nonneg _) (by positivity)
      calc ‖∑ l, ∑ i, f p i * f p l * w.snd p (l, i)‖ ≤ ∑ l, ∑ i, |f p i * f p l * w.snd p (l, i)| :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => norm_sum_le _ _)
        _ ≤ ∑ _l : Fin 3, ∑ _i : Fin 3, ‖f p‖ * ‖f p‖ * δ := Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => h4 l i
        _ = 9 * δ * (‖f p‖ * ‖f p‖) := by simp; ring
    rw [integral_const_mul] at h3
    rw [← Real.norm_eq_abs]
    calc ‖convPair D w f‖ ≤ 9 * δ * ∫ p, ‖f p‖ * ‖f p‖ ∂D.boxMeasure := h3
      _ ≤ 9 * δ * (‖f‖ * ‖f‖) := by gcongr
      _ = 9 * δ * ‖f‖ ^ 2 := by ring
  · have h3 : ∀ᵐ p ∂D.boxMeasure, False := by
      filter_upwards [h] with p hp
      exact hδ ((norm_nonneg _).trans hp)
    have h4 : D.boxMeasure = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      simpa [ae_iff] using h3
    have h5 : ‖f‖ = 0 := by
      rw [norm_eq_zero]
      refine Lp.ext ?_
      filter_upwards [h3] with p hp using hp.elim
    have h6 : convPair D w f = 0 := by simp [convPair, h4]
    rw [h6, h5]
    simp

/-- The energy system of a flow in a periodic channel or pipe has everything that the construction of solutions uses. -/
theorem exists_frame (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) : Nonempty (Existence.Frame (F.system hF hper)) := by
  choose form hform using exists_form_conv (D := F.domain) hper
  obtain ⟨ψ, hψ, hdense⟩ := exists_dense_tests F.domain hper
  choose w hw h₁ h₂ using fun i => (hψ i).exists_pair hper
  obtain ⟨C, hC, hnorm⟩ := norm_pair_le (D := F.domain) hper
  refine ⟨{
    injective := injective_embVH hF.periods hper
    form := form
    conv_eq := fun φ hφ h => hform φ hφ h
    conv_add := fun φ hφ ψ hψ h => convPair_add hper hφ hψ h
    conv_smul := fun c φ hφ h => convPair_smul c hφ h
    conv_self := fun φ hφ => convPair_self hF.periods hper hφ
    d := fun i => ⟨w i, testPairs_le_spaceV _ (hw i)⟩
    d_mem := hw
    d_dense := ?_ }⟩
  rintro φ ⟨χ, hχ, g₁, g₂⟩ ε hε
  replace g₁ : (φ : Pair F.domain).fst =ᵐ[F.domain.boxMeasure] χ := g₁
  replace g₂ : (φ : Pair F.domain).snd =ᵐ[F.domain.boxMeasure] gradient χ := g₂
  have hδ : 0 < ε / (C + 9) := by positivity
  obtain ⟨i, hi⟩ := hdense χ hχ (ε / (C + 9)) hδ
  have e₁ : ∀ᵐ p ∂F.domain.boxMeasure, ‖((φ : Pair F.domain) - w i).fst p‖ ≤ ε / (C + 9) := by
    have e₀ : ((φ : Pair F.domain) - w i).fst =ᵐ[F.domain.boxMeasure] _ := Lp.coeFn_sub (φ : Pair F.domain).fst (w i).fst
    filter_upwards [F.domain.ae_mem_cell, e₀, g₁, h₁ i] with p hp q₀ q₁ q₂
    rw [q₀, Pi.sub_apply, q₁, q₂]
    exact (hi p hp).1
  have e₂ : ∀ᵐ p ∂F.domain.boxMeasure, ‖((φ : Pair F.domain) - w i).snd p‖ ≤ ε / (C + 9) := by
    have e₀ : ((φ : Pair F.domain) - w i).snd =ᵐ[F.domain.boxMeasure] _ := Lp.coeFn_sub (φ : Pair F.domain).snd (w i).snd
    filter_upwards [F.domain.ae_mem_cell, e₀, g₂, h₂ i] with p hp q₀ q₁ q₂
    rw [q₀, Pi.sub_apply, q₁, q₂]
    exact (hi p hp).2
  refine ⟨i, (hnorm _ _ hδ.le e₁ e₂).trans ?_, fun h => (abs_convPair_le _ e₂ _).trans ?_⟩
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

end ShearStability
