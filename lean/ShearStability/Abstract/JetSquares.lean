-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.JetFamily
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Sums of squares with coefficients that depend analytically on one parameter
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

/-- A sum of weighted squares of linear forms. -/
noncomputable def sqForm {p n : ℕ} (w : Fin p → ℝ) (c : Fin p → Fin n → ℂ) (v : EuclideanSpace ℂ (Fin n)) : ℝ := ∑ l, w l * ‖∑ i, c l i * v i‖ ^ 2

/-- The matrix of the form. -/
noncomputable def sqMat {p n : ℕ} (w : Fin p → ℝ) (c : Fin p → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i k => ∑ l, (w l : ℂ) * (conj (c l i) * c l k)

theorem matForm_sqMat {p n : ℕ} (w : Fin p → ℝ) (c : Fin p → Fin n → ℂ) (v : EuclideanSpace ℂ (Fin n)) : matForm (sqMat w c) v = sqForm w c v := by
  have h : ∀ l, ((w l * ‖∑ i, c l i * v i‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ k, conj (v i) * ((w l : ℂ) * (conj (c l i) * c l k)) * v k := fun l => by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul]; ring
  have h2 : ((sqForm w c v : ℝ) : ℂ) = ∑ i, ∑ k, conj (v i) * sqMat w c i k * v k := by
    rw [sqForm, Complex.ofReal_sum]
    simp only [h, sqMat, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [matForm, ← h2, Complex.ofReal_re]

theorem finite_of_squares {X : Type*} [MeasurableSpace X] {μ : Measure X} {p n : ℕ} {T : Type*} [AddCommGroup T] [Module ℂ T]
    (j : T →ₗ[ℂ] X → EuclideanSpace ℂ (Fin n)) (hj : ∀ t, MemLp (j t) 2 μ) {z : X → EuclideanSpace ℂ (Fin n)} (hz : MemLp z 2 μ)
    (w : ℝ → Fin p → ℝ) (c : ℝ → Fin p → Fin n → ℂ) (hw : ∀ l, ∀ b > 0, AnalyticAt ℝ (fun b => w b l) b) (hc : ∀ l i, ∀ b > 0, AnalyticAt ℝ (fun b => c b l i) b)
    (hnonneg : ∀ b > 0, ∀ t, 0 ≤ ∫ x, sqForm (w b) (c b) (j t x) ∂μ)
    (hgap : ∀ b > 0, ∃ ε > 0, ∀ t, ∫ x, inner ℂ (z x) (j t x) ∂μ = 0 → ε * ∫ x, ‖j t x‖ ^ 2 ∂μ ≤ ∫ x, sqForm (w b) (c b) (j t x) ∂μ)
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hfar : ∀ b > 0, b < b₁ ∨ b₂ < b → ∃ ε > 0, ∀ t, ε * ∫ x, ‖j t x‖ ^ 2 ∂μ ≤ ∫ x, sqForm (w b) (c b) (j t x) ∂μ) :
    {b : ℝ | 0 < b ∧ ¬ ∃ ε > 0, ∀ t, ε * ∫ x, ‖j t x‖ ^ 2 ∂μ ≤ ∫ x, sqForm (w b) (c b) (j t x) ∂μ}.Finite := by
  have e : ∀ b v, sqForm (w b) (c b) v = matForm (sqMat (w b) (c b)) v := fun b v => (matForm_sqMat _ _ v).symm
  simp only [e] at hnonneg hgap hfar ⊢
  refine finite_of_jets j hj hz (fun b => sqMat (w b) (c b)) (fun i k b hb => ?_) (fun b => ?_) hnonneg hgap hb₁ hfar
  · have h1 : ∀ l, AnalyticAt ℝ (fun b => ((w b l : ℝ) : ℂ)) b := fun l => (Complex.ofRealCLM.analyticAt _).comp (hw l b hb)
    have h2 : ∀ l i, AnalyticAt ℝ (fun b => conj (c b l i)) b := fun l i => (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hc l i b hb)
    exact Finset.univ.analyticAt_fun_sum fun l _ => (h1 l).mul ((h2 l i).mul (hc l k b hb))
  · ext i k
    rw [Matrix.conjTranspose_apply]
    simp only [sqMat, star_sum, star_mul']
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [mul_comm]

end ShearStability
