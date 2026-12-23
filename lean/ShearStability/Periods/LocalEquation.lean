-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.WindowPlace
public import ShearStability.Periods.PlaceTest
public import ShearStability.Periods.TestBounds

/-!
# The equation of a solution, seen from one place
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

namespace LocalEq

/-- The right side of the equation of a solution in the domain `D`. -/
noncomputable def boxRhs (F : ShearFlow) {D : Domain} (ν : ℝ) (Φ : Point → Vec) (f : L2Vec D) (G : L2Mat D) : ℝ :=
  ∫ p, (F.withDomain D).linearDensity ν (f p) (G p) (Φ p) (gradient Φ p) p ∂D.boxMeasure
    + ∫ p, ShearFlow.convectionDensity Φ (f p) p ∂D.boxMeasure

theorem test_equation (F : ShearFlow) (hF : F.Admissible) {D : Domain} (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe) {ν : ℝ}
    {u : ℝ → L2Vec D} {G : ℝ → L2Mat D} (hu : (F.withDomain D).IsLerayHopf ν u G) {Φ : Point → Vec} (hΦ : IsTestField D Φ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => boxRhs F ν Φ (u r) (G r)) volume s t ∧
      ∫ p, inner ℝ (u t p) (Φ p) ∂D.boxMeasure - ∫ p, inner ℝ (u s p) (Φ p) ∂D.boxMeasure =
        ∫ r in s..t, boxRhs F ν Φ (u r) (G r) := by
  have hF' := admissible_withDomain F hF hD hk
  have hsplit : (fun r => rhs (F.withDomain D) ν Φ (u r) (G r)) = fun r => boxRhs F ν Φ (u r) (G r) :=
    funext fun r => rhs_split (F.withDomain D) hF' ν hΦ (u r) (G r)
  have h₁ := intervalIntegrable_rhs (F.withDomain D) hF' hu hΦ hs hst
  have h₂ : ∫ p, inner ℝ (u t p) (Φ p) ∂D.boxMeasure - ∫ p, inner ℝ (u s p) (Φ p) ∂D.boxMeasure =
      ∫ r in s..t, (fun r => rhs (F.withDomain D) ν Φ (u r) (G r)) r := hu.equation Φ hΦ s t hs hst
  exact ⟨hsplit ▸ h₁, h₂.trans (congrArg (fun f : ℝ → ℝ => ∫ r in s..t, f r) hsplit)⟩

/-- Two real equations are one complex equation. -/
theorem complex_equation {N₁ N₂ P₁ P₂ : ℝ → ℝ} {s t : ℝ} (h₁ : IntervalIntegrable N₁ volume s t)
    (h₂ : IntervalIntegrable N₂ volume s t) (e₁ : P₁ t - P₁ s = ∫ r in s..t, N₁ r) (e₂ : P₂ t - P₂ s = ∫ r in s..t, N₂ r) :
    IntervalIntegrable (fun r => (N₁ r : ℂ) + (N₂ r : ℂ) * Complex.I) volume s t ∧
      ((P₁ t : ℂ) + (P₂ t : ℂ) * Complex.I) - ((P₁ s : ℂ) + (P₂ s : ℂ) * Complex.I) =
        ∫ r in s..t, ((N₁ r : ℂ) + (N₂ r : ℂ) * Complex.I) := by
  have hi₁ : IntervalIntegrable (fun r => (N₁ r : ℂ)) volume s t := ⟨Integrable.ofReal h₁.1, Integrable.ofReal h₁.2⟩
  have hi₂ : IntervalIntegrable (fun r => (N₂ r : ℂ) * Complex.I) volume s t :=
    ⟨(Integrable.ofReal h₂.1).mul_const _, (Integrable.ofReal h₂.2).mul_const _⟩
  refine ⟨hi₁.add hi₂, ?_⟩
  rw [intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, ← e₁, ← e₂]
  push_cast
  ring

end LocalEq

/-- A solution satisfies the disturbance equations at every place, tested with the local test fields. -/
theorem local_equation (F : ShearFlow) (hF : F.Admissible) {D : Domain} (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe) {ν : ℝ}
    {u : ℝ → L2Vec D} {G : ℝ → L2Mat D} (hu : (F.withDomain D).IsLerayHopf ν u G) {L : ℝ} {φ : Point → CVec}
    (hφ : IsLocalTest F.domain L φ) (h : ℝ × ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => linTest F ν φ (placeL hD hk L h (WithLp.toLp 2 (u r, G r))).fst
        (placeL hD hk L h (WithLp.toLp 2 (u r, G r))).snd
        + convTest F.domain φ (placeL hD hk L h (WithLp.toLp 2 (u r, G r))).fst (placeL hD hk L h (WithLp.toLp 2 (u r, G r))).fst)
        volume s t ∧
      pairTest F.domain φ (placeL hD hk L h (WithLp.toLp 2 (u t, G t))).fst
          - pairTest F.domain φ (placeL hD hk L h (WithLp.toLp 2 (u s, G s))).fst =
        ∫ r in s..t, (linTest F ν φ (placeL hD hk L h (WithLp.toLp 2 (u r, G r))).fst
          (placeL hD hk L h (WithLp.toLp 2 (u r, G r))).snd
          + convTest F.domain φ (placeL hD hk L h (WithLp.toLp 2 (u r, G r))).fst
            (placeL hD hk L h (WithLp.toLp 2 (u r, G r))).fst) := by
  obtain ⟨Φ₁, Φ₂, h₁, h₂, hrep⟩ := LocalEq.exists_testFields F hF hD hk hφ h
  obtain ⟨hi₁, e₁⟩ := LocalEq.test_equation F hF hD hk hu h₁ hs hst
  obtain ⟨hi₂, e₂⟩ := LocalEq.test_equation F hF hD hk hu h₂ hs hst
  have hright : ∀ r, linTest F ν φ (placeL hD hk L h (WithLp.toLp 2 (u r, G r))).fst
        (placeL hD hk L h (WithLp.toLp 2 (u r, G r))).snd
        + convTest F.domain φ (placeL hD hk L h (WithLp.toLp 2 (u r, G r))).fst (placeL hD hk L h (WithLp.toLp 2 (u r, G r))).fst =
      (LocalEq.boxRhs F ν Φ₁ (u r) (G r) : ℂ) + (LocalEq.boxRhs F ν Φ₂ (u r) (G r) : ℂ) * Complex.I := fun r => by
    obtain ⟨-, hlin, hconv⟩ := hrep (WithLp.toLp 2 (u r, G r))
    have halg : ∀ a b c d : ℂ, a + b * Complex.I + (c + d * Complex.I) = (a + c) + (b + d) * Complex.I := fun _ _ _ _ => by ring
    rw [hlin ν, hconv, LocalEq.boxRhs, LocalEq.boxRhs, Complex.ofReal_add, Complex.ofReal_add]
    exact halg _ _ _ _
  have hleft : ∀ r, pairTest F.domain φ (placeL hD hk L h (WithLp.toLp 2 (u r, G r))).fst =
      (∫ p, inner ℝ (u r p) (Φ₁ p) ∂D.boxMeasure : ℝ) + (∫ p, inner ℝ (u r p) (Φ₂ p) ∂D.boxMeasure : ℝ) * Complex.I :=
    fun r => (hrep (WithLp.toLp 2 (u r, G r))).1
  simp only [hright, hleft]
  exact LocalEq.complex_equation (P₁ := fun r => ∫ p, inner ℝ (u r p) (Φ₁ p) ∂D.boxMeasure)
    (P₂ := fun r => ∫ p, inner ℝ (u r p) (Φ₂ p) ∂D.boxMeasure) hi₁ hi₂ e₁ e₂

end ShearStability
