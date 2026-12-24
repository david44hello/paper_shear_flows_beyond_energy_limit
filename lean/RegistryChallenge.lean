-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Global stability of three-dimensional shear flows beyond the energy limit

The compared statements of the paper *Global stability of three-dimensional shear flows beyond the energy limit* by Dave Goel: Theorems 1, 2, 3, 5,
6 and 7, Proposition 1, and the facts of Sections 2, 4 and 5 that go with them, with the numbers of version 3. Theorem 4 of the paper is not formalized. The file imports Mathlib only.

* First come the definitions: points, velocity fields and gradients, the channel and the pipe with and without periods, test fields, the spaces `H` and
  `V`, base flows, Leray-Hopf solutions, global stability, the energy limit, linear stability, single wavevectors, and the three classical flows.
* Then come the theorems with open proofs. The library `ShearStability` proves them. No theorem has a result of other authors as a hypothesis.

A point is `(x, y, z)`: `x` runs along the stream. In the channel `y` is the direction normal to the walls and `z` the spanwise direction. In the pipe
`(y, z)` are Cartesian coordinates of the cross-section, so no field needs a condition at the axis. Velocity fields have the Cartesian components
`0, 1, 2`. The Reynolds number is `R = 1/ν`.

Outside the range for which a definition is meant, Lean still gives a value: a supremum of real numbers that does not exist is `0`, and so are the
integral of a function that is not integrable, the derivative of a function that is not differentiable, and a quotient by zero. All periods in the theorems are positive. Only in Proposition 1 and in the bounds for `R^*` after it they are arbitrary, because they play no role there. For admissible flows `energy_method` shows that `ν_E` is positive and attained in a periodic channel or pipe, and `least_energy_limit` shows that `ν^*` is positive and that some choice of positive periods has the energy limit `R^* = 1/ν^*`. The integrals exist, because the fields are square integrable, and the profile, its derivative and the test fields are bounded.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ## Points, fields and derivatives -/

/-- A point `(x, y, z)`. -/
abbrev Point : Type := ℝ × ℝ × ℝ

/-- A velocity `(u, v, w)`. -/
abbrev Vec : Type := EuclideanSpace ℝ (Fin 3)

/-- A velocity gradient. The entry `(j, i)` is the derivative of component `i` in direction `j`. -/
abbrev Mat : Type := EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- The three coordinate directions. -/
def axis : Fin 3 → Point := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]

/-- The partial derivative of a real function in direction `j`, at a point where the function is differentiable. -/
noncomputable def partialD (j : Fin 3) (f : Point → ℝ) (p : Point) : ℝ := fderiv ℝ f p (axis j)

/-- The divergence of a velocity field. -/
noncomputable def divergence (φ : Point → Vec) (p : Point) : ℝ := ∑ j, partialD j (fun x => φ x j) p

/-- The gradient of a velocity field. -/
noncomputable def gradient (φ : Point → Vec) (p : Point) : Mat :=
  WithLp.toLp 2 fun ji => partialD ji.1 (fun x => φ x ji.2) p

/-! ## Domains -/

/-- The four domains: the channel `|y| < 1` with periods `Lx` and `Lz`, the pipe `y² + z² < 1` with period `Lx`, and both
without periods. -/
inductive Domain : Type
  | channel (Lx Lz : ℝ)
  | pipe (Lx : ℝ)
  | infiniteChannel
  | infinitePipe

namespace Domain

/-- All periods are positive. -/
def PosPeriods : Domain → Prop
  | channel Lx Lz => 0 < Lx ∧ 0 < Lz
  | pipe Lx => 0 < Lx
  | infiniteChannel => True
  | infinitePipe => True

/-- The domain is a channel or a pipe with periods. -/
def IsPeriodic : Domain → Prop
  | channel _ _ => True
  | pipe _ => True
  | infiniteChannel => False
  | infinitePipe => False

/-- The domain is a pipe. -/
def IsPipe : Domain → Prop
  | channel _ _ => False
  | pipe _ => True
  | infiniteChannel => False
  | infinitePipe => True

/-- The distance from the middle plane of the channel or from the axis of the pipe. The walls are at distance `1`. -/
noncomputable def height : Domain → Point → ℝ
  | channel _ _, p => |p.2.1|
  | pipe _, p => √(p.2.1 ^ 2 + p.2.2 ^ 2)
  | infiniteChannel, p => |p.2.1|
  | infinitePipe, p => √(p.2.1 ^ 2 + p.2.2 ^ 2)

/-- One box of periods, for positive periods (otherwise it is empty). Without periods it is the whole flow region. -/
def cell : Domain → Set Point
  | channel Lx Lz => {p | p.1 ∈ Ioo 0 Lx ∧ |p.2.1| < 1 ∧ p.2.2 ∈ Ioo 0 Lz}
  | pipe Lx => {p | p.1 ∈ Ioo 0 Lx ∧ p.2.1 ^ 2 + p.2.2 ^ 2 < 1}
  | infiniteChannel => {p | |p.2.1| < 1}
  | infinitePipe => {p | p.2.1 ^ 2 + p.2.2 ^ 2 < 1}

/-- A field has the periods of the domain. Without periods it has compact support instead. -/
def Repeats : Domain → (Point → Vec) → Prop
  | channel Lx Lz, φ => (∀ p, φ (p + (Lx, 0, 0)) = φ p) ∧ ∀ p, φ (p + (0, 0, Lz)) = φ p
  | pipe Lx, φ => ∀ p, φ (p + (Lx, 0, 0)) = φ p
  | infiniteChannel, φ => HasCompactSupport φ
  | infinitePipe, φ => HasCompactSupport φ

/-- Lebesgue measure on one box of periods. All norms and products are integrals over the box, not averages. -/
noncomputable def boxMeasure (D : Domain) : Measure Point := volume.restrict D.cell

end Domain

/-- Test fields: smooth, divergence free, with the periods of the domain, and zero near the walls. -/
structure IsTestField (D : Domain) (φ : Point → Vec) : Prop where
  smooth : ContDiff ℝ ∞ φ
  repeats : D.Repeats φ
  divergence_eq_zero : ∀ p, divergence φ p = 0
  zero_near_walls : ∃ ρ < 1, ∀ p, ρ ≤ D.height p → φ p = 0

/-! ## The spaces `H` and `V` -/

/-- Square integrable velocity fields on the box. -/
abbrev L2Vec (D : Domain) : Type := Lp Vec 2 D.boxMeasure

/-- Square integrable velocity gradients on the box. -/
abbrev L2Mat (D : Domain) : Type := Lp Mat 2 D.boxMeasure

/-- Pairs of a velocity field and a matrix field, with the norm of `H¹`. In `V` the second one is the gradient of the first one. -/
abbrev Pair (D : Domain) : Type := WithLp 2 (L2Vec D × L2Mat D)

/-- `H`: the closure of the test fields in `L²`. By a standard fact, not proved here, these are the divergence-free `L²` fields with the periods of the domain
whose normal component vanishes at the walls. -/
noncomputable def spaceH (D : Domain) : Submodule ℝ (L2Vec D) :=
  (Submodule.span ℝ {f : L2Vec D | ∃ φ, IsTestField D φ ∧ f =ᵐ[D.boxMeasure] φ}).topologicalClosure

/-- `V`: the closure of the test fields in `H¹`, as pairs `(u, ∇u)`. By a standard fact, not proved here, these are the divergence-free `H¹` fields with the
periods of the domain that vanish at the walls. -/
noncomputable def spaceV (D : Domain) : Submodule ℝ (Pair D) :=
  (Submodule.span ℝ {w : Pair D | ∃ φ, IsTestField D φ ∧ w.fst =ᵐ[D.boxMeasure] φ ∧
    w.snd =ᵐ[D.boxMeasure] gradient φ}).topologicalClosure

/-! ## Base flows -/

/-- A parallel base flow. In the channel `profile` is `U` as a function of `y`. In the pipe it is `U` as a function of
`r² = y² + z²`. `rotation` is the rotation number `q`. -/
structure ShearFlow : Type where
  domain : Domain
  profile : ℝ → ℝ
  rotation : ℝ

namespace ShearFlow

/-- The base flow `U` as a function of the point. -/
noncomputable def base (F : ShearFlow) (p : Point) : ℝ :=
  match F.domain with
  | .channel _ _ => F.profile p.2.1
  | .infiniteChannel => F.profile p.2.1
  | .pipe _ => F.profile (p.2.1 ^ 2 + p.2.2 ^ 2)
  | .infinitePipe => F.profile (p.2.1 ^ 2 + p.2.2 ^ 2)

/-- The assumptions of Section 2: positive periods, a smooth profile, `U'` not identically zero, no rotation in the pipe. -/
structure Admissible (F : ShearFlow) : Prop where
  periods : F.domain.PosPeriods
  smooth_channel : ¬ F.domain.IsPipe → ContDiffOn ℝ ∞ F.profile (Icc (-1) 1)
  smooth_pipe : F.domain.IsPipe → ContDiffOn ℝ ∞ F.profile (Icc 0 1)
  shear_channel : ¬ F.domain.IsPipe → ∃ y ∈ Ioo (-1 : ℝ) 1, deriv F.profile y ≠ 0
  shear_pipe : F.domain.IsPipe → ∃ s ∈ Ioo (0 : ℝ) 1, deriv F.profile s ≠ 0
  no_rotation_pipe : F.domain.IsPipe → F.rotation = 0

/-- The shear production density `U' f_x f_n`, where `f_n` is the component normal to the wall: `f_x (f · ∇U)`. -/
noncomputable def productionDensity (F : ShearFlow) (f : Vec) (p : Point) : ℝ :=
  f 0 * ∑ j, f j * partialD j F.base p

/-- `⟨U' u, v⟩`, the integral over the box. -/
noncomputable def production (F : ShearFlow) (f : L2Vec F.domain) : ℝ :=
  ∫ p, F.productionDensity (f p) p ∂F.domain.boxMeasure

/-- `G_ν(u) = ν ‖∇u‖² + ⟨U' u, v⟩`. -/
noncomputable def energyForm (F : ShearFlow) (ν : ℝ) (w : Pair F.domain) : ℝ :=
  ν * ‖w.snd‖ ^ 2 + F.production w.fst

/-- The right side of the linearized equation, tested with a field `g` of gradient `D`, for a disturbance `f` of gradient
`G`: `-ν ∇f : ∇g - U ∂_x f · g - U' f_n g_x + q (f_y g_x - f_x g_y)`. -/
noncomputable def linearDensity (F : ShearFlow) (ν : ℝ) (f : Vec) (G : Mat) (g : Vec) (D : Mat) (p : Point) : ℝ :=
  -ν * ∑ ji, G ji * D ji - F.base p * ∑ i, G (0, i) * g i - (∑ j, f j * partialD j F.base p) * g 0
    + F.rotation * (f 1 * g 0 - f 0 * g 1)

/-- The linearized operator `L_ν` as a form: `⟨L_ν w, φ⟩`. -/
noncomputable def linearForm (F : ShearFlow) (ν : ℝ) (w φ : Pair F.domain) : ℝ :=
  ∫ p, F.linearDensity ν (w.fst p) (w.snd p) (φ.fst p) (φ.snd p) p ∂F.domain.boxMeasure

/-- The skew part `A` of the linearized operator as a form:
`⟨A w, φ⟩ = -⟨U ∂_x f + (U'/2 - q)(f_n e_x - f_x e_n), g⟩`, in the pipe for `q = 0`. -/
noncomputable def skewForm (F : ShearFlow) (w φ : Pair F.domain) : ℝ :=
  ∫ p, (-F.base p * ∑ i, w.snd p (0, i) * φ.fst p i
    - ((∑ j, w.fst p j * partialD j F.base p) * φ.fst p 0 - w.fst p 0 * ∑ j, φ.fst p j * partialD j F.base p) / 2
    + F.rotation * (w.fst p 1 * φ.fst p 0 - w.fst p 0 * φ.fst p 1)) ∂F.domain.boxMeasure

/-! ## Leray-Hopf solutions and global stability -/

/-- The nonlinear term tested with `φ`: `u_i u_l ∂_l φ_i`. -/
noncomputable def convectionDensity (φ : Point → Vec) (f : Vec) (p : Point) : ℝ :=
  ∑ l, ∑ i, f i * f l * gradient φ p (l, i)

/-- Leray-Hopf solutions of the disturbance equations at viscosity `ν = 1/R`, for all times `t ≥ 0`. For almost every `t`, `G t` is
the gradient of `u t`. The solution is weakly continuous and locally bounded in `H`, locally square integrable in `V`, takes its initial
value strongly, satisfies the equations tested with test fields, and satisfies the energy inequality from `s = 0` and from
almost every `s > 0`. -/
structure IsLerayHopf (F : ShearFlow) (ν : ℝ) (u : ℝ → L2Vec F.domain) (G : ℝ → L2Mat F.domain) : Prop where
  mem_H : ∀ t, 0 ≤ t → u t ∈ spaceH F.domain
  weakly_continuous : ∀ g : L2Vec F.domain, ContinuousOn (fun t => inner ℝ (u t) g) (Ici 0)
  bounded : ∀ T, ∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C
  initial : Tendsto u (𝓝[>] 0) (𝓝 (u 0))
  mem_V : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), WithLp.toLp 2 (u t, G t) ∈ spaceV F.domain
  gradient_L2 : ∀ T, MemLp G 2 (volume.restrict (Ioc 0 T))
  equation : ∀ φ, IsTestField F.domain φ → ∀ s t, 0 ≤ s → s ≤ t →
    ∫ p, inner ℝ (u t p) (φ p) ∂F.domain.boxMeasure - ∫ p, inner ℝ (u s p) (φ p) ∂F.domain.boxMeasure =
      ∫ r in s..t, ∫ p, (F.linearDensity ν (u r p) (G r p) (φ p) (gradient φ p) p
        + convectionDensity φ (u r p) p) ∂F.domain.boxMeasure
  energy_initial : ∀ t, 0 ≤ t →
    ‖u t‖ ^ 2 + 2 * ∫ r in (0 : ℝ)..t, F.energyForm ν (WithLp.toLp 2 (u r, G r)) ≤ ‖u 0‖ ^ 2
  energy : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∀ t, s ≤ t →
    ‖u t‖ ^ 2 + 2 * ∫ r in s..t, F.energyForm ν (WithLp.toLp 2 (u r, G r)) ≤ ‖u s‖ ^ 2

/-- The laminar state is globally stable at viscosity `ν`: it is Lyapunov stable in `H`, and every solution tends to
zero. -/
def GloballyStable (F : ShearFlow) (ν : ℝ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ u G, F.IsLerayHopf ν u G → ‖u 0‖ < δ → ∀ t, 0 ≤ t → ‖u t‖ < ε) ∧
    ∀ u G, F.IsLerayHopf ν u G → Tendsto u atTop (𝓝 0)

/-- `R_G`, the limit of global stability. It is `⊤` if the flow is globally stable at every Reynolds number. -/
noncomputable def globalLimit (F : ShearFlow) : EReal :=
  sSup {R : EReal | ∀ R' : ℝ, 0 < R' → (R' : EReal) < R → F.GloballyStable (1 / R')}

/-- Every initial state in `H` has a Leray-Hopf solution at viscosity `ν`. The paper cites this. For every admissible flow in a
periodic channel or pipe and every `ν > 0` it is proved in `leray_hopf_existence`. -/
def LerayHopfExistence (F : ShearFlow) (ν : ℝ) : Prop :=
  ∀ u₀ ∈ spaceH F.domain, ∃ u G, F.IsLerayHopf ν u G ∧ u 0 = u₀

/-! ## The energy limit -/

/-- `ν_E`, the supremum of `-⟨U' u, v⟩ / ‖∇u‖²` over the nonzero fields of `V`. For an admissible flow in a
periodic domain it is a positive maximum (`energy_method`). -/
noncomputable def criticalViscosity (F : ShearFlow) : ℝ :=
  sSup {r | ∃ w ∈ spaceV F.domain, w ≠ 0 ∧ r = -F.production w.fst / ‖w.snd‖ ^ 2}

/-- `R_E = 1 / ν_E`, the energy limit. -/
noncomputable def energyLimit (F : ShearFlow) : ℝ := 1 / F.criticalViscosity

/-- `K`, the critical fields of the energy method: the fields of `V` with `G_{ν_E} = 0`. -/
def criticalFields (F : ShearFlow) : Set (Pair F.domain) :=
  {w | w ∈ spaceV F.domain ∧ F.energyForm F.criticalViscosity w = 0}

/-- `K` contains an eigenvector of `A`. The eigenvector is the complex field `w₁ + i w₂` with `w₁, w₂ ∈ K`, not both zero,
and the eigenvalue is `i θ`: `A w₁ = -θ w₂` and `A w₂ = θ w₁`, tested with all fields of `V`. (`A` is skew, so its
eigenvalues are imaginary.) -/
def HasCriticalEigenvector (F : ShearFlow) : Prop :=
  ∃ θ : ℝ, ∃ w₁ ∈ F.criticalFields, ∃ w₂ ∈ F.criticalFields, (w₁ ≠ 0 ∨ w₂ ≠ 0) ∧
    ∀ φ ∈ spaceV F.domain, F.skewForm w₁ φ = -θ * inner ℝ w₂.fst φ.fst ∧ F.skewForm w₂ φ = θ * inner ℝ w₁.fst φ.fst

/-! ## Linear stability -/

/-- The resolvent set of `L_ν` on the complexification of `H`: all `μ + i ω` such that `(μ + i ω) f - L_ν f = h` has
exactly one solution `f = w₁ + i w₂` in the complexification of `V`, for every right side `h = h₁ + i h₂`. -/
def resolventSet (F : ShearFlow) (ν : ℝ) : Set ℂ :=
  {z | ∀ h₁ ∈ spaceH F.domain, ∀ h₂ ∈ spaceH F.domain,
    ∃! w : Pair F.domain × Pair F.domain, w.1 ∈ spaceV F.domain ∧ w.2 ∈ spaceV F.domain ∧
      ∀ φ ∈ spaceV F.domain,
        z.re * inner ℝ w.1.fst φ.fst - z.im * inner ℝ w.2.fst φ.fst - F.linearForm ν w.1 φ = inner ℝ h₁ φ.fst ∧
        z.im * inner ℝ w.1.fst φ.fst + z.re * inner ℝ w.2.fst φ.fst - F.linearForm ν w.2 φ = inner ℝ h₂ φ.fst}

/-- The spectrum of the linearized operator. -/
def linearSpectrum (F : ShearFlow) (ν : ℝ) : Set ℂ := (F.resolventSet ν)ᶜ

/-- `R_L`, the limit of linear stability. It is `⊤` if the flow is linearly stable at every Reynolds number. -/
noncomputable def linearLimit (F : ShearFlow) : EReal :=
  sSup {R : EReal | ∀ R' : ℝ, 0 < R' → (R' : EReal) < R → ∀ z ∈ F.linearSpectrum (1 / R'), z.re < 0}

/-! ## The hypotheses of Theorems 2 and 3 -/

/-- `U' ≠ 0` at one wall at least. The derivative at a wall is one-sided. -/
def ShearAtWall (F : ShearFlow) : Prop :=
  (¬ F.domain.IsPipe ∧
    (derivWithin F.profile (Icc (-1) 1) (-1) ≠ 0 ∨ derivWithin F.profile (Icc (-1) 1) 1 ≠ 0)) ∨
  (F.domain.IsPipe ∧ derivWithin F.profile (Icc 0 1) 1 ≠ 0)

/-- `U'/2 - q` is not identically zero. In the pipe `U'(r) = 2 r P'(r²)` for the profile `P`, and `q = 0`. -/
def TiltNonzero (F : ShearFlow) : Prop :=
  (¬ F.domain.IsPipe ∧ ∃ y ∈ Ioo (-1 : ℝ) 1, deriv F.profile y / 2 - F.rotation ≠ 0) ∨
  (F.domain.IsPipe ∧ ∃ s ∈ Ioo (0 : ℝ) 1, deriv F.profile s ≠ 0)

/-- A field that does not depend on `x`: its derivative along the stream is zero almost everywhere. -/
def StreamwiseIndependent (F : ShearFlow) (w : Pair F.domain) : Prop :=
  ∀ᵐ p ∂F.domain.boxMeasure, ∀ i, w.snd p (0, i) = 0

end ShearFlow

/-! ## Single wavevectors and the condition (H) of Theorem 5 -/

/-- A complex velocity. -/
abbrev CVec : Type := EuclideanSpace ℂ (Fin 3)

/-- A complex velocity gradient, with the entry `(j, i)` for the derivative of component `i` in direction `j`. -/
abbrev CMat : Type := EuclideanSpace ℂ (Fin 3 × Fin 3)

/-- The partial derivative of a complex function in direction `j`, at a point where the function is differentiable. -/
noncomputable def partialDC (j : Fin 3) (f : Point → ℂ) (p : Point) : ℂ := fderiv ℝ f p (axis j)

/-- The gradient of a complex velocity field. -/
noncomputable def gradientC (φ : Point → CVec) (p : Point) : CMat :=
  WithLp.toLp 2 fun ji => partialDC ji.1 (fun x => φ x ji.2) p

/-- The rotation of the cross-section by the angle `ϑ`, on points. -/
noncomputable def rotatePoint (ϑ : ℝ) (p : Point) : Point :=
  (p.1, Real.cos ϑ * p.2.1 - Real.sin ϑ * p.2.2, Real.sin ϑ * p.2.1 + Real.cos ϑ * p.2.2)

/-- The rotation of the cross-section by the angle `ϑ`, on complex velocities. -/
noncomputable def rotateVec (ϑ : ℝ) (f : CVec) : CVec :=
  WithLp.toLp 2 ![f 0, Real.cos ϑ * f 1 - Real.sin ϑ * f 2, Real.sin ϑ * f 1 + Real.cos ϑ * f 2]

namespace Domain

/-- The wavevectors: `(a, b)` with real `a`, `b` in the channel, `(a, m)` with real `a` and an integer `m` in the pipe. -/
def IsWavevector (D : Domain) (k : ℝ × ℝ) : Prop := D.IsPipe → ∃ m : ℤ, k.2 = m

/-- The field `f(y) exp(i(a x + b z))` in the channel, and `f(r) exp(i(a x + m ϑ))` in the pipe, where `f` has cylindrical components. A shift along `x`
multiplies it by a phase factor. So does a shift along `z` in the channel, and in the pipe a rotation of the cross-section that also turns the vector. -/
def HasWavevector (D : Domain) (k : ℝ × ℝ) (φ : Point → CVec) : Prop :=
  (∀ h p, φ (p + (h, 0, 0)) = Complex.exp (Complex.I * (k.1 * h : ℝ)) • φ p) ∧
    (¬ D.IsPipe → ∀ h p, φ (p + (0, 0, h)) = Complex.exp (Complex.I * (k.2 * h : ℝ)) • φ p) ∧
    (D.IsPipe → ∀ ϑ p, φ (rotatePoint ϑ p) = Complex.exp (Complex.I * (k.2 * ϑ : ℝ)) • rotateVec ϑ (φ p))

/-- A piece of the domain of length one in `x`, and in `z` for the channel. The quadratic expressions below do not change under a shift or a
rotation, if the fields have one wavevector. For them the integral over this piece is the integral over the cross-section. -/
def unitCell (D : Domain) : Set Point := {p | p.1 ∈ Ioo 0 1 ∧ D.height p < 1 ∧ (¬ D.IsPipe → p.2.2 ∈ Ioo 0 1)}

/-- Lebesgue measure on this piece. -/
noncomputable def unitMeasure (D : Domain) : Measure Point := volume.restrict D.unitCell

end Domain

/-- Smooth, divergence-free complex fields with the wavevector `k` that vanish near the walls. -/
structure IsWaveField (D : Domain) (k : ℝ × ℝ) (φ : Point → CVec) : Prop where
  smooth : ContDiff ℝ ∞ φ
  wavevector : D.HasWavevector k φ
  divergence_eq_zero : ∀ p, ∑ j, gradientC φ p (j, j) = 0
  zero_near_walls : ∃ ρ < 1, ∀ p, ρ ≤ D.height p → φ p = 0

/-- Pairs of a complex field and a matrix field on the piece of length one. In `V_k` the second one is the gradient of the first one. -/
abbrev WavePair (D : Domain) : Type := WithLp 2 (Lp CVec 2 D.unitMeasure × Lp CMat 2 D.unitMeasure)

/-- `V_k`: the closure in `H¹` of the smooth divergence-free fields with the wavevector `k` that vanish near the walls. By a standard fact, not proved here,
these are the divergence-free `H¹` fields with the wavevector `k` that vanish at the walls. -/
noncomputable def spaceVk (D : Domain) (k : ℝ × ℝ) : Submodule ℂ (WavePair D) :=
  (Submodule.span ℂ {w : WavePair D | ∃ φ, IsWaveField D k φ ∧ w.fst =ᵐ[D.unitMeasure] φ ∧
    w.snd =ᵐ[D.unitMeasure] gradientC φ}).topologicalClosure

namespace ShearFlow

/-- The production `⟨U' u, v⟩` of a complex field, polarized: `(f_x conj(g · ∇U) + (f · ∇U) conj(g_x)) / 2`. -/
noncomputable def waveProduction (F : ShearFlow) (f g : Lp CVec 2 F.domain.unitMeasure) : ℂ :=
  ∫ p, (f p 0 * ∑ j, (starRingEnd ℂ) (g p j) * (partialD j F.base p : ℂ)
    + (starRingEnd ℂ) (g p 0) * ∑ j, f p j * (partialD j F.base p : ℂ)) / 2 ∂F.domain.unitMeasure

/-- `n(k)`, the supremum of `-⟨U' u, v⟩ / ‖∇u‖²` over the nonzero fields with the wavevector `k`. -/
noncomputable def waveViscosity (F : ShearFlow) (k : ℝ × ℝ) : ℝ :=
  sSup {r | ∃ w ∈ spaceVk F.domain k, w ≠ 0 ∧ r = -(F.waveProduction w.fst w.fst).re / ‖w.snd‖ ^ 2}

/-- `ν^*`, the supremum of `n(k)` over all wavevectors `k ≠ 0`. -/
noncomputable def supViscosity (F : ShearFlow) : ℝ :=
  sSup {r | ∃ k, F.domain.IsWavevector k ∧ k ≠ 0 ∧ r = F.waveViscosity k}

/-- `R^* = 1 / ν^*`. For an admissible flow it is the smallest energy limit over all periods (`least_energy_limit`). -/
noncomputable def leastEnergyLimit (F : ShearFlow) : ℝ := 1 / F.supViscosity

/-- The critical wavevectors: those where `n(k) = ν^*`. -/
def criticalWavevectors (F : ShearFlow) : Set (ℝ × ℝ) :=
  {k | F.domain.IsWavevector k ∧ k ≠ 0 ∧ F.waveViscosity k = F.supViscosity}

/-- The condition (H) of the paper: the maximum `ν^*` is attained, at finitely many wavevectors `k ≠ 0`, and at each of them it is a simple eigenvalue: all solutions
of the critical equation with this wavevector are multiples of one field. (In the first two versions of the paper this was (H1).) -/
def HypothesisH1 (F : ShearFlow) : Prop :=
  F.criticalWavevectors.Nonempty ∧ F.criticalWavevectors.Finite ∧ ∀ k ∈ F.criticalWavevectors,
    ∃ f ∈ spaceVk F.domain k, f ≠ 0 ∧ ∀ w ∈ spaceVk F.domain k,
      (∀ φ ∈ spaceVk F.domain k, (F.supViscosity : ℂ) * inner ℂ φ.snd w.snd + F.waveProduction w.fst φ.fst = 0) ↔
        ∃ c : ℂ, w = c • f

/-- The same profile and rotation in another domain. -/
def withDomain (F : ShearFlow) (D : Domain) : ShearFlow := ⟨D, F.profile, F.rotation⟩

end ShearFlow

/-- Plane Couette flow `U = y` with periods `Lx`, `Lz` and rotation number `q`. -/
def couette (Lx Lz q : ℝ) : ShearFlow := ⟨.channel Lx Lz, fun y => y, q⟩

/-- Plane Poiseuille flow `U = 1 - y²`. -/
def poiseuille (Lx Lz q : ℝ) : ShearFlow := ⟨.channel Lx Lz, fun y => 1 - y ^ 2, q⟩

/-- Pipe flow `U = 1 - r²`. -/
def pipeFlow (Lx : ℝ) : ShearFlow := ⟨.pipe Lx, fun s => 1 - s, 0⟩

/-- The field of Section 2 that can be checked by hand. -/
noncomputable def handField (p : Point) : Vec :=
  WithLp.toLp 2 ![-2 * (1 - p.2.1 ^ 2) * Real.cos (3 * p.2.2 / 2), (1 - p.2.1 ^ 2) ^ 2 * Real.cos (3 * p.2.2 / 2),
    8 / 3 * p.2.1 * (1 - p.2.1 ^ 2) * Real.sin (3 * p.2.2 / 2)]

/-- The boxes of Theorem 6: `L_x / π` and `R_c`. -/
noncomputable def couetteTable : Fin 4 → ℝ × ℝ := ![(1.75, 24.25), (2, 23.63), (3, 22.07), (4, 21.50)]

/-- The lengths of Theorem 7: `a₀ = 2 π / L_x` and `R_c`. -/
noncomputable def pipeTable : Fin 5 → ℝ × ℝ := ![(5 / 2, 87.3), (1, 82.7), (5 / 8, 82.3), (1 / 2, 82.2), (5 / 16, 82.0)]

/-! ## The statements -/

/-- **Existence of solutions** (cited in the paper). For every flow of Section 2 (`ShearFlow.Admissible`) in a periodic channel or pipe, every initial
state in `H` has a Leray-Hopf solution for all times, at every viscosity `ν > 0`. -/
theorem leray_hopf_existence (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) (ν : ℝ) (hν : 0 < ν) :
    F.LerayHopfExistence ν := by
  sorry

/-- **Theorem 1.** For every flow of Section 2 in a periodic channel or pipe: `R_G = R_E` if and only if `R_L = R_E`, and
`R_L = R_E` if and only if `K` contains an eigenvector of `A`. -/
theorem thm_iff (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) :
    (F.globalLimit = F.energyLimit ↔ F.linearLimit = F.energyLimit) ∧
      (F.linearLimit = F.energyLimit ↔ F.HasCriticalEigenvector) := by
  sorry

/-- The energy method, for every flow of Section 2 in a periodic channel or pipe: `ν_E` is positive and attained, `G_ν(u) ≥ (ν - ν_E) ‖∇u‖²` on `V`, the
critical fields form a linear space of finite dimension, and `R_E ≤ R_G` and `R_E ≤ R_L`. -/
theorem energy_method (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) :
    0 < F.criticalViscosity ∧ (∃ w ∈ F.criticalFields, w ≠ 0) ∧
      (∀ ν, ∀ w ∈ spaceV F.domain, (ν - F.criticalViscosity) * ‖w.snd‖ ^ 2 ≤ F.energyForm ν w) ∧
      (∃ K : Submodule ℝ (Pair F.domain), (K : Set (Pair F.domain)) = F.criticalFields ∧ FiniteDimensional ℝ K) ∧
      (F.energyLimit : EReal) ≤ F.globalLimit ∧ (F.energyLimit : EReal) ≤ F.linearLimit := by
  sorry

/-- **Theorem 2.** Take a flow of Section 2 in a periodic channel or pipe. If `U' ≠ 0` at one wall at least and `U'/2 - q` is not identically zero, then
`R_G > R_E`, for every choice of the periods. -/
theorem thm_shear (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) (hwall : F.ShearAtWall)
    (htilt : F.TiltNonzero) : (F.energyLimit : EReal) < F.globalLimit := by
  sorry

/-- Theorem 2 for pipe flow. -/
theorem thm_shear_pipe (Lx : ℝ) (hLx : 0 < Lx) :
    ((pipeFlow Lx).energyLimit : EReal) < (pipeFlow Lx).globalLimit := by
  sorry

/-- Theorem 2 for plane Couette flow at every rotation number `q ≠ 1/2`. -/
theorem thm_shear_couette (Lx Lz q : ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz) (hq : q ≠ 1 / 2) :
    ((couette Lx Lz q).energyLimit : EReal) < (couette Lx Lz q).globalLimit := by
  sorry

/-- Theorem 2 for plane Poiseuille flow, at every rotation number. -/
theorem thm_shear_poiseuille (Lx Lz q : ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz) :
    ((poiseuille Lx Lz q).energyLimit : EReal) < (poiseuille Lx Lz q).globalLimit := by
  sorry

/-- Theorem 2 for every flow without rotation in a periodic channel whose profile is smooth on `[-1, 1]` and has a nonzero slope at a wall. -/
theorem thm_shear_channel (Lx Lz : ℝ) (U : ℝ → ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz)
    (hU : ContDiffOn ℝ ∞ U (Icc (-1) 1))
    (hwall : derivWithin U (Icc (-1) 1) (-1) ≠ 0 ∨ derivWithin U (Icc (-1) 1) 1 ≠ 0) :
    ((⟨.channel Lx Lz, U, 0⟩ : ShearFlow).energyLimit : EReal) <
      (⟨.channel Lx Lz, U, 0⟩ : ShearFlow).globalLimit := by
  sorry

/-- **Theorem 3.** Rotating plane Couette flow with any periods. For `q ≠ 1/2`, `R_G > R_E`. For `q = 1/2`, `R_G = R_E` if and only if `K`
contains a nonzero field that does not depend on `x`. -/
theorem thm_rot (Lx Lz : ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz) :
    (∀ q ≠ 1 / 2, ((couette Lx Lz q).energyLimit : EReal) < (couette Lx Lz q).globalLimit) ∧
      ((couette Lx Lz (1 / 2)).globalLimit = (couette Lx Lz (1 / 2)).energyLimit ↔
        ∃ w ∈ (couette Lx Lz (1 / 2)).criticalFields, w ≠ 0 ∧ (couette Lx Lz (1 / 2)).StreamwiseIndependent w) := by
  sorry

/-- For every flow of Section 2, `R^*` is the smallest energy limit over all periods, and the energy limit of the infinite channel or pipe. In detail: `ν^*`
is positive, no domain of the same kind (channel or pipe) with positive periods and the same profile and rotation has a smaller energy limit, some choice of the periods gives
exactly this one, and so does the domain without periods. -/
theorem least_energy_limit (F : ShearFlow) (hF : F.Admissible) :
    0 < F.supViscosity ∧
      (∀ D : Domain, D.PosPeriods → (D.IsPipe ↔ F.domain.IsPipe) → F.leastEnergyLimit ≤ (F.withDomain D).energyLimit) ∧
      (∃ D : Domain, D.IsPeriodic ∧ D.PosPeriods ∧ (D.IsPipe ↔ F.domain.IsPipe) ∧
        (F.withDomain D).energyLimit = F.leastEnergyLimit) ∧
      ∀ D : Domain, ¬ D.IsPeriodic → (D.IsPipe ↔ F.domain.IsPipe) → (F.withDomain D).energyLimit = F.leastEnergyLimit := by
  sorry

/-- **Theorem 5.** Take a flow of Section 2 with `U` and `q` as in Theorem 2, and assume (H) (`HypothesisH1`). There are a margin `δ > 0` and a rate `rate > 0`,
depending on `U` and `q` only, such that for `0 < R ≤ R^* + δ` and for all periods, and also in the infinite channel or pipe, every solution decays like
`‖u(t)‖ ≤ 2 exp(-rate t) ‖u(0)‖`, whatever its size. So `R_G ≥ R^* + δ` for all periods. The periods of `F.domain` play no role in `R^*`, `δ` and `rate`,
only whether `F.domain` is a channel or a pipe. -/
theorem thm_periods (F : ShearFlow) (hF : F.Admissible) (hwall : F.ShearAtWall) (htilt : F.TiltNonzero)
    (h : F.HypothesisH1) :
    ∃ δ > 0, ∃ rate > 0, ∀ D : Domain, D.PosPeriods → (D.IsPipe ↔ F.domain.IsPipe) →
      (∀ R, 0 < R → R ≤ F.leastEnergyLimit + δ → ∀ u G, (F.withDomain D).IsLerayHopf (1 / R) u G →
        ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * Real.exp (-rate * t) * ‖u 0‖) ∧
      ((F.leastEnergyLimit + δ : ℝ) : EReal) ≤ (F.withDomain D).globalLimit := by
  sorry

/-- **Proposition 1**, plane Couette flow: (H) holds, at every rotation number. -/
theorem prop_H1_couette (Lx Lz q : ℝ) : (couette Lx Lz q).HypothesisH1 := by
  sorry

/-- The bounds that the paper gives after Proposition 1 for plane Couette flow, `20.66 < R^* < 20.67`. And every critical wavevector has the form `(0, b)`. -/
theorem prop_H1_couette_numbers (Lx Lz q : ℝ) :
    20.66 < (couette Lx Lz q).leastEnergyLimit ∧ (couette Lx Lz q).leastEnergyLimit < 20.67 ∧
      ∀ k ∈ (couette Lx Lz q).criticalWavevectors, k.1 = 0 := by
  sorry

/-- **Theorem 5 for plane Couette flow**, without further hypotheses, at every rotation number `q ≠ 1/2`, for all periods and in the infinite
channel. -/
theorem thm_periods_couette (q : ℝ) (hq : q ≠ 1 / 2) :
    ∃ δ > 0, ∃ rate > 0, ∀ D : Domain, D.PosPeriods → ¬ D.IsPipe →
      (∀ R, 0 < R → R ≤ (couette 1 1 q).leastEnergyLimit + δ →
        ∀ u G, ((couette 1 1 q).withDomain D).IsLerayHopf (1 / R) u G →
          ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * Real.exp (-rate * t) * ‖u 0‖) ∧
      (((couette 1 1 q).leastEnergyLimit + δ : ℝ) : EReal) ≤ ((couette 1 1 q).withDomain D).globalLimit := by
  sorry

/-- **Proposition 1**, plane Poiseuille flow: (H) holds, at every rotation number. -/
theorem prop_H1_poiseuille (Lx Lz q : ℝ) : (poiseuille Lx Lz q).HypothesisH1 := by
  sorry

/-- The bounds that the paper gives after Proposition 1 for plane Poiseuille flow, `49.60 < R^* < 49.70`. And every critical wavevector has the form
`(0, b)`. -/
theorem prop_H1_poiseuille_numbers (Lx Lz q : ℝ) :
    49.60 < (poiseuille Lx Lz q).leastEnergyLimit ∧ (poiseuille Lx Lz q).leastEnergyLimit < 49.70 ∧
      ∀ k ∈ (poiseuille Lx Lz q).criticalWavevectors, k.1 = 0 := by
  sorry

/-- **Theorem 5 for plane Poiseuille flow**, without further hypotheses, at every rotation number, for all periods and in the infinite channel. -/
theorem thm_periods_poiseuille (q : ℝ) :
    ∃ δ > 0, ∃ rate > 0, ∀ D : Domain, D.PosPeriods → ¬ D.IsPipe →
      (∀ R, 0 < R → R ≤ (poiseuille 1 1 q).leastEnergyLimit + δ →
        ∀ u G, ((poiseuille 1 1 q).withDomain D).IsLerayHopf (1 / R) u G →
          ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * Real.exp (-rate * t) * ‖u 0‖) ∧
      (((poiseuille 1 1 q).leastEnergyLimit + δ : ℝ) : EReal) ≤ ((poiseuille 1 1 q).withDomain D).globalLimit := by
  sorry

/-- **Proposition 1**, pipe flow: (H) holds. -/
theorem prop_H1_pipe (Lx : ℝ) : (pipeFlow Lx).HypothesisH1 := by
  sorry

/-- The bounds that the paper gives after Proposition 1 for pipe flow, `81.40 < R^* < 81.55`. And every critical wavevector has the form
`(a, ±1)`. -/
theorem prop_H1_pipe_numbers (Lx : ℝ) : 81.40 < (pipeFlow Lx).leastEnergyLimit ∧ (pipeFlow Lx).leastEnergyLimit < 81.55 ∧
    ∀ k ∈ (pipeFlow Lx).criticalWavevectors, k.2 = 1 ∨ k.2 = -1 := by
  sorry

/-- **Theorem 5 for pipe flow**, without further hypotheses, for all periods and in the infinite pipe. -/
theorem thm_periods_pipe :
    ∃ δ > 0, ∃ rate > 0, ∀ D : Domain, D.PosPeriods → D.IsPipe →
      (∀ R, 0 < R → R ≤ (pipeFlow 1).leastEnergyLimit + δ →
        ∀ u G, ((pipeFlow 1).withDomain D).IsLerayHopf (1 / R) u G →
          ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * Real.exp (-rate * t) * ‖u 0‖) ∧
      (((pipeFlow 1).leastEnergyLimit + δ : ℝ) : EReal) ≤ ((pipeFlow 1).withDomain D).globalLimit := by
  sorry

/-- **Theorem 6.** Plane Couette flow without rotation, with spanwise period `1.2 π` and streamwise period `1.75 π`, `2 π`, `3 π` or `4 π`, is
globally stable for every `0 < R ≤ R_c`, with `R_c = 24.25`, `23.63`, `22.07`, `21.50`. -/
theorem thm_numbers (i : Fin 4) (R : ℝ) (hR : 0 < R) (hRc : R ≤ (couetteTable i).2) :
    (couette ((couetteTable i).1 * Real.pi) (1.2 * Real.pi) 0).GloballyStable (1 / R) := by
  sorry

/-- The bounds of Theorem 6 lie beyond the energy limit: in these boxes `R_E < 20.7315`, so the range of global stability is larger than the
range of the energy method by the factors `1.169`, `1.139`, `1.064`, `1.037` at least. -/
theorem numbers_beyond_energy_limit (i : Fin 4) :
    0 < (couette ((couetteTable i).1 * Real.pi) (1.2 * Real.pi) 0).energyLimit ∧
      (couette ((couetteTable i).1 * Real.pi) (1.2 * Real.pi) 0).energyLimit < 20.7315 ∧
      ![1.169, 1.139, 1.064, 1.037] i * (couette ((couetteTable i).1 * Real.pi) (1.2 * Real.pi) 0).energyLimit
        < (couetteTable i).2 := by
  sorry

/-- **Theorem 7.** Pipe flow `U = 1 - r²` with the period `L_x = 2 π / a₀`, `a₀ = 5/2`, `1`, `5/8`, `1/2` or `5/16`, is globally stable for every `0 < R ≤ R_c`, with
`R_c = 87.3`, `82.7`, `82.3`, `82.2`, `82.0`. -/
theorem thm_pipe (i : Fin 5) (R : ℝ) (hR : 0 < R) (hRc : R ≤ (pipeTable i).2) : (pipeFlow (2 * Real.pi / (pipeTable i).1)).GloballyStable (1 / R) := by
  sorry

/-- The bounds of Theorem 7 lie beyond the energy limit: for these five lengths `R_E` is less than `82.88`, `81.545`, `81.634`, `81.545` and `81.591`, so
the range of global stability is larger than the range of the energy method by the factors `1.053`, `1.014`, `1.008`, `1.008`, `1.005` at least. -/
theorem pipe_beyond_energy_limit (i : Fin 5) :
    0 < (pipeFlow (2 * Real.pi / (pipeTable i).1)).energyLimit ∧
      (pipeFlow (2 * Real.pi / (pipeTable i).1)).energyLimit < ![82.88, 81.545, 81.634, 81.545, 81.591] i ∧
      ![1.053, 1.014, 1.008, 1.008, 1.005] i * (pipeFlow (2 * Real.pi / (pipeTable i).1)).energyLimit < (pipeTable i).2 := by
  sorry

/-- The field is divergence free, zero at both walls, and in every box whose spanwise period is a positive multiple of `4π/3` it has
the averages `-⟨u v⟩ = 16/35` and `⟨|∇u|²⟩ = 604/63`. So for `R > 0` the number `-⟨u v⟩ - ⟨|∇u|²⟩ / R`, production minus dissipation in plane Couette
flow, is positive if and only if `R > 755/36`. By the energy identity, which is not stated here, this number is the initial rate of change of the energy
`⟨|u|²⟩ / 2`. -/
theorem hand_field (Lx : ℝ) (hLx : 0 < Lx) (n : ℕ) (hn : 0 < n) :
    (∀ p, divergence handField p = 0) ∧ (∀ p : Point, |p.2.1| = 1 → handField p = 0) ∧
      ((∀ p, handField (p + (Lx, 0, 0)) = handField p) ∧
        ∀ p, handField (p + (0, 0, n * (4 * Real.pi / 3))) = handField p) ∧
      -(⨍ p in (Domain.channel Lx (n * (4 * Real.pi / 3))).cell, handField p 0 * handField p 1) = 16 / 35 ∧
      (⨍ p in (Domain.channel Lx (n * (4 * Real.pi / 3))).cell, ‖gradient handField p‖ ^ 2) = 604 / 63 ∧
      ∀ R : ℝ, 0 < R →
        (0 < -(⨍ p in (Domain.channel Lx (n * (4 * Real.pi / 3))).cell, handField p 0 * handField p 1) -
          1 / R * ⨍ p in (Domain.channel Lx (n * (4 * Real.pi / 3))).cell, ‖gradient handField p‖ ^ 2 ↔
          755 / 36 < R) := by
  sorry

end ShearStability
