-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# The energy method in two Hilbert spaces

`H` is the space of finite energy, `V` the space of finite dissipation, with a compact embedding. The linearized operator
at viscosity `ν` is the form `-ν dir - prod + skw`: `dir` is the Dirichlet form, `prod` the symmetric production form,
`skw` the skew part. The nonlinear term is used only through `conv φ h`, for test fields `φ`. The flows of the paper are
instances (`Concrete/System.lean`).
-/

@[expose] public section

namespace ShearStability.Abstract

open MeasureTheory Set Filter Topology

/-- The data of the energy method. -/
structure EnergySystem (H V : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] where
  emb : V →L[ℝ] H
  emb_dense : DenseRange emb
  emb_compact : IsCompactOperator emb
  dir : V →L[ℝ] V →L[ℝ] ℝ
  dir_symm : ∀ u w, dir u w = dir w u
  dir_coercive : ∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ dir u u
  prod : V →L[ℝ] V →L[ℝ] ℝ
  prod_symm : ∀ u w, prod u w = prod w u
  prod_bound : ∃ C, ∀ u w, |prod u w| ≤ C * ‖emb u‖ * ‖emb w‖
  prod_neg : ∃ u, prod u u < 0
  skw : V →L[ℝ] V →L[ℝ] ℝ
  skw_skew : ∀ u w, skw u w = -skw w u
  skw_bound : ∃ C, ∀ u w, |skw u w| ≤ C * ‖u‖ * ‖emb w‖
  test : Submodule ℝ V
  test_dense : Dense (test : Set V)
  conv : V → H → ℝ
  conv_continuous : ∀ φ ∈ test, Continuous (conv φ)
  conv_bound : ∀ φ ∈ test, ∃ C, ∀ h, |conv φ h| ≤ C * ‖h‖ ^ 2
  /-- The shifted profile of Hopf: a mean flow `g` in the direction of the stream whose shear cancels the production up
  to a small multiple of the dissipation. -/
  exists_shift : ∀ c > 0, ∃ g ∈ test, (∀ u, prod g u = 0) ∧ (∀ u, skw u g = 0) ∧
    (∀ (u : V) (a : ℝ), conv g (emb u + a • emb g) = conv g (emb u)) ∧ ∀ u, |prod u u - conv g (emb u)| ≤ c * dir u u

namespace EnergySystem

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (E : EnergySystem H V)

/-- `G_ν(u) = ν dir(u,u) + prod(u,u)`. -/
def energy (ν : ℝ) (u : V) : ℝ := ν * E.dir u u + E.prod u u

/-- The linearized operator as a form. -/
def lin (ν : ℝ) (u φ : V) : ℝ := -ν * E.dir u φ - E.prod u φ + E.skw u φ

/-- `ν_E`. -/
noncomputable def nuE : ℝ := sSup {r | ∃ u : V, u ≠ 0 ∧ r = -E.prod u u / E.dir u u}

/-- The critical fields. -/
def critical : Set V := {u | E.energy E.nuE u = 0}

/-- A critical field that is an eigenvector of the skew part, written in real terms. -/
def HasNeutral : Prop :=
  ∃ θ : ℝ, ∃ k₁ ∈ E.critical, ∃ k₂ ∈ E.critical, (k₁ ≠ 0 ∨ k₂ ≠ 0) ∧
    ∀ φ, E.skw k₁ φ = -θ * inner ℝ (E.emb k₂) (E.emb φ) ∧ E.skw k₂ φ = θ * inner ℝ (E.emb k₁) (E.emb φ)

/-- Leray-Hopf solutions: `u` with values in `H`, `w` its representative in `V` for almost all times. -/
structure IsSolution (ν : ℝ) (u : ℝ → H) (w : ℝ → V) : Prop where
  weakly_continuous : ∀ h : H, ContinuousOn (fun t => inner ℝ (u t) h) (Ici 0)
  bounded : ∀ T, ∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C
  initial : Tendsto u (𝓝[>] 0) (𝓝 (u 0))
  lift : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), E.emb (w t) = u t
  square_integrable : ∀ T, MemLp w 2 (volume.restrict (Ioc 0 T))
  equation : ∀ φ ∈ E.test, ∀ s t, 0 ≤ s → s ≤ t →
    inner ℝ (u t) (E.emb φ) - inner ℝ (u s) (E.emb φ) = ∫ r in s..t, (E.lin ν (w r) φ + E.conv φ (u r))
  energy_initial : ∀ t, 0 ≤ t → ‖u t‖ ^ 2 + 2 * ∫ r in (0 : ℝ)..t, E.energy ν (w r) ≤ ‖u 0‖ ^ 2
  energy : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∀ t, s ≤ t →
    ‖u t‖ ^ 2 + 2 * ∫ r in s..t, E.energy ν (w r) ≤ ‖u s‖ ^ 2

/-- Lyapunov stability of zero. -/
def LyapunovStable (ν : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ u w, E.IsSolution ν u w → ‖u 0‖ < δ → ∀ t, 0 ≤ t → ‖u t‖ < ε

/-- Lyapunov stable, and every solution tends to zero. -/
def Stable (ν : ℝ) : Prop := E.LyapunovStable ν ∧ ∀ u w, E.IsSolution ν u w → Tendsto u atTop (𝓝 0)

/-- A quadratic form on `H` given by finitely many test fields: `h ↦ Σ σ_i ⟨h, φ_i⟩²`. -/
structure TestForm where
  n : ℕ
  coef : Fin n → ℝ
  field : Fin n → V
  mem : ∀ i, field i ∈ E.test

/-- The value of the form. -/
def TestForm.val {E : EnergySystem H V} (Q : E.TestForm) (h : H) : ℝ :=
  ∑ i, Q.coef i * inner ℝ h (E.emb (Q.field i)) ^ 2

/-- Its derivative along the linearized flow. -/
def TestForm.rate {E : EnergySystem H V} (Q : E.TestForm) (ν : ℝ) (u : V) : ℝ :=
  2 * ∑ i, Q.coef i * inner ℝ (E.emb u) (E.emb (Q.field i)) * E.lin ν u (Q.field i)

/-- The part of its derivative that comes from the nonlinear term. -/
def TestForm.cubic {E : EnergySystem H V} (Q : E.TestForm) (h : H) : ℝ :=
  2 * ∑ i, Q.coef i * inner ℝ h (E.emb (Q.field i)) * E.conv (Q.field i) h

/-- The complex number `z` is an eigenvalue of the linearized operator, written in real terms. -/
def IsEigenvalue (ν : ℝ) (z : ℂ) : Prop :=
  ∃ w₁ w₂ : V, (w₁ ≠ 0 ∨ w₂ ≠ 0) ∧ ∀ φ,
    E.lin ν w₁ φ = z.re * inner ℝ (E.emb w₁) (E.emb φ) - z.im * inner ℝ (E.emb w₂) (E.emb φ) ∧
    E.lin ν w₂ φ = z.im * inner ℝ (E.emb w₁) (E.emb φ) + z.re * inner ℝ (E.emb w₂) (E.emb φ)

/-- `z` is in the resolvent set of the linearized operator, written in real terms. -/
def IsRegular (ν : ℝ) (z : ℂ) : Prop :=
  ∀ h₁ h₂ : H, ∃! w : V × V, ∀ φ,
    z.re * inner ℝ (E.emb w.1) (E.emb φ) - z.im * inner ℝ (E.emb w.2) (E.emb φ) - E.lin ν w.1 φ
      = inner ℝ h₁ (E.emb φ) ∧
    z.im * inner ℝ (E.emb w.1) (E.emb φ) + z.re * inner ℝ (E.emb w.2) (E.emb φ) - E.lin ν w.2 φ
      = inner ℝ h₂ (E.emb φ)

end EnergySystem

end ShearStability.Abstract
