-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.System

/-!
# The nonlinear term does no work
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

private def convectionSquare (φ : Point → Vec) (p : Point) : ℝ :=
  φ p 0 * φ p 0 + φ p 1 * φ p 1 + φ p 2 * φ p 2

private def convectionFlux (φ : Point → Vec) (l : Fin 3) (p : Point) : ℝ :=
  φ p l * convectionSquare φ p

private theorem convection_fun_add (f g : Point → ℝ) :
    f + g = (fun x => f x + g x) := by
  funext x
  simp only [Pi.add_apply]

private theorem convection_fun_mul (f g : Point → ℝ) :
    f * g = (fun x => f x * g x) := by
  funext x
  simp only [Pi.mul_apply]

private theorem differentiableAt_add_for_convection {f g : Point → ℝ}
    {p : Point} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun x => f x + g x) p := by
  simpa only [convection_fun_add] using hf.add hg

private theorem differentiableAt_mul_for_convection {f g : Point → ℝ}
    {p : Point} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun x => f x * g x) p := by
  simpa only [convection_fun_mul] using hf.mul hg

private theorem partialD_add_for_convection (j : Fin 3) {f g : Point → ℝ}
    {p : Point} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialD j (fun x => f x + g x) p = partialD j f p + partialD j g p := by
  have h := congrArg (fun L : Point →L[ℝ] ℝ => L (axis j))
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  rw [convection_fun_add f g] at h
  simpa [partialD] using h

private theorem partialD_mul_for_convection (j : Fin 3) {f g : Point → ℝ}
    {p : Point} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialD j (fun x => f x * g x) p =
      f p * partialD j g p + g p * partialD j f p := by
  have h := congrArg (fun L : Point →L[ℝ] ℝ => L (axis j))
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [convection_fun_mul f g] at h
  simpa [partialD, add_comm, mul_comm] using h

private theorem contDiff_convectionSquare {φ : Point → Vec}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ 1 (convectionSquare φ) := by
  exact (((contDiff_component hφ 0).mul (contDiff_component hφ 0)).add
    ((contDiff_component hφ 1).mul (contDiff_component hφ 1))).add
    ((contDiff_component hφ 2).mul (contDiff_component hφ 2))

private theorem contDiff_convectionFlux {φ : Point → Vec}
    (hφ : ContDiff ℝ ∞ φ) (l : Fin 3) :
    ContDiff ℝ 1 (convectionFlux φ l) := by
  exact (contDiff_component hφ l).mul (contDiff_convectionSquare hφ)

private theorem partialD_convectionSquare {φ : Point → Vec}
    (hφ : ContDiff ℝ ∞ φ) (j : Fin 3) (p : Point) :
    partialD j (convectionSquare φ) p =
      2 * (φ p 0 * partialD j (fun x => φ x 0) p
        + φ p 1 * partialD j (fun x => φ x 1) p
        + φ p 2 * partialD j (fun x => φ x 2) p) := by
  have h0 := differentiableAt_component hφ 0 p
  have h1 := differentiableAt_component hφ 1 p
  have h2 := differentiableAt_component hφ 2 p
  have h00 := differentiableAt_mul_for_convection h0 h0
  have h11 := differentiableAt_mul_for_convection h1 h1
  have h22 := differentiableAt_mul_for_convection h2 h2
  change partialD j
    (fun x => φ x 0 * φ x 0 + φ x 1 * φ x 1 + φ x 2 * φ x 2) p = _
  rw [partialD_add_for_convection j
    (differentiableAt_add_for_convection h00 h11) h22]
  rw [partialD_add_for_convection j h00 h11]
  rw [partialD_mul_for_convection j h0 h0,
    partialD_mul_for_convection j h1 h1,
    partialD_mul_for_convection j h2 h2]
  ring

private theorem partialD_convectionFlux {φ : Point → Vec}
    (hφ : ContDiff ℝ ∞ φ) (j l : Fin 3) (p : Point) :
    partialD j (convectionFlux φ l) p =
      φ p l * (2 * (φ p 0 * partialD j (fun x => φ x 0) p
        + φ p 1 * partialD j (fun x => φ x 1) p
        + φ p 2 * partialD j (fun x => φ x 2) p))
      + convectionSquare φ p * partialD j (fun x => φ x l) p := by
  have hs : DifferentiableAt ℝ (convectionSquare φ) p :=
    ((contDiff_convectionSquare hφ).differentiable (by norm_num)).differentiableAt
  change partialD j (fun x => φ x l * convectionSquare φ x) p = _
  rw [partialD_mul_for_convection j (differentiableAt_component hφ l p) hs,
    partialD_convectionSquare hφ]

private theorem repeatsScalar_convectionFlux {D : Domain} (hper : D.IsPeriodic)
    {φ : Point → Vec} (hrep : D.Repeats φ) (l : Fin 3) :
    D.RepeatsScalar (convectionFlux φ l) := by
  cases D with
  | channel Lx Lz =>
      rcases hrep with ⟨hx, hz⟩
      constructor
      · intro p
        simp only [convectionFlux, convectionSquare, hx p]
      · intro p
        simp only [convectionFlux, convectionSquare, hz p]
  | pipe Lx =>
      intro p
      simp only [convectionFlux, convectionSquare, hrep p]
  | infiniteChannel =>
      exact False.elim hper
  | infinitePipe =>
      exact False.elim hper

private theorem zero_near_walls_convectionFlux {D : Domain} {φ : Point → Vec}
    (hφ : IsTestField D φ) (l : Fin 3) :
    ∃ ρ < 1, ∀ p, ρ ≤ D.height p → convectionFlux φ l p = 0 := by
  obtain ⟨ρ, hρ, hzero⟩ := hφ.zero_near_walls
  refine ⟨ρ, hρ, ?_⟩
  intro p hp
  simp [convectionFlux, convectionSquare, hzero p hp]

private theorem integrable_partialD_convectionFlux {D : Domain} (hper : D.IsPeriodic)
    {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) (j : Fin 3) :
    Integrable (partialD j (convectionFlux φ j)) D.boxMeasure := by
  letI : IsFiniteMeasure D.boxMeasure := isFiniteMeasure_boxMeasure hper
  exact (memLp_of_continuous hper
    (continuous_partialD (contDiff_convectionFlux hφ j) j)).integrable (by norm_num)

private theorem convection_twice_eq_flux_sum {D : Domain} {φ : Point → Vec}
    (hφ : IsTestField D φ) (p : Point) :
    2 * ShearFlow.convectionDensity φ (φ p) p =
      ∑ j : Fin 3, partialD j (convectionFlux φ j) p := by
  have hdiv := hφ.divergence_eq_zero p
  simp only [divergence, Fin.sum_univ_three] at hdiv
  simp only [ShearFlow.convectionDensity, Fin.sum_univ_three, gradient_apply,
    partialD_convectionFlux hφ.smooth]
  linear_combination -(convectionSquare φ p) * hdiv

/-- For a test field the nonlinear term tested with the field itself is zero. -/
theorem convection_self {D : Domain} (hD : D.PosPeriods) (hper : D.IsPeriodic) {φ : Point → Vec} (hφ : IsTestField D φ) :
    ∫ p, ShearFlow.convectionDensity φ (φ p) p ∂D.boxMeasure = 0 := by
  have hzero :
      (∫ p, ∑ j : Fin 3, partialD j (convectionFlux φ j) p ∂D.boxMeasure) = 0 := by
    rw [integral_finset_sum _
      (fun j _ => integrable_partialD_convectionFlux hper hφ.smooth j)]
    apply Finset.sum_eq_zero
    intro j hj
    exact integral_partialD_eq_zero D hD hper
      (contDiff_convectionFlux hφ.smooth j)
      (repeatsScalar_convectionFlux hper hφ.repeats j)
      (zero_near_walls_convectionFlux hφ j) j
  have htwice :
      (∫ p, (2 : ℝ) * ShearFlow.convectionDensity φ (φ p) p ∂D.boxMeasure) = 0 := by
    calc
      _ = ∫ p, ∑ j : Fin 3, partialD j (convectionFlux φ j) p ∂D.boxMeasure := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall
          (fun p => convection_twice_eq_flux_sum hφ p)
      _ = 0 := hzero
  rw [integral_const_mul] at htwice
  linarith

end ShearStability
