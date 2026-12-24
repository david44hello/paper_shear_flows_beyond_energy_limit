-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.Setup
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Galerkin approximations of an energy system
-/

@[expose] public section

namespace ShearStability.Existence

open MeasureTheory Set Filter Topology

open Abstract

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- What the construction of solutions uses besides the energy system: the embedding is injective, the nonlinear term is bilinear for each test field, linear in the test field and
without work, and there is a sequence of test fields that is dense also for the bounds of the nonlinear term. -/
structure Frame (E : EnergySystem H V) where
  injective : Function.Injective E.emb
  form : V → H →L[ℝ] H →L[ℝ] ℝ
  conv_eq : ∀ φ ∈ E.test, ∀ h, E.conv φ h = form φ h h
  conv_add : ∀ φ ∈ E.test, ∀ ψ ∈ E.test, ∀ h, E.conv (φ + ψ) h = E.conv φ h + E.conv ψ h
  conv_smul : ∀ c : ℝ, ∀ φ ∈ E.test, ∀ h, E.conv (c • φ) h = c * E.conv φ h
  conv_self : ∀ φ ∈ E.test, E.conv φ (E.emb φ) = 0
  d : ℕ → V
  d_mem : ∀ i, d i ∈ E.test
  d_dense : ∀ φ ∈ E.test, ∀ ε > 0, ∃ i, ‖φ - d i‖ ≤ ε ∧ ∀ h, |E.conv (φ - d i) h| ≤ ε * ‖h‖ ^ 2

variable {E : EnergySystem H V}

/-- A sequence of approximate solutions with the initial state `u₀`. -/
structure Approx (G : Frame E) (ν : ℝ) (u₀ : H) (v : ℕ → ℝ → V) : Prop where
  continuous : ∀ n, ContinuousOn (v n) (Ici 0)
  equation : ∀ i, ∀ᶠ n in atTop, ∀ s t, 0 ≤ s → s ≤ t → inner ℝ (E.emb (v n t)) (E.emb (G.d i)) - inner ℝ (E.emb (v n s)) (E.emb (G.d i)) =
    ∫ r in s..t, (E.lin ν (v n r) (G.d i) + E.conv (G.d i) (E.emb (v n r)))
  energy : ∀ n, ∀ s t, 0 ≤ s → s ≤ t → ‖E.emb (v n t)‖ ^ 2 + 2 * ∫ r in s..t, E.energy ν (v n r) = ‖E.emb (v n s)‖ ^ 2
  initial_le : ∀ n, ‖E.emb (v n 0)‖ ≤ ‖u₀‖
  initial : Tendsto (fun n => E.emb (v n 0)) atTop (𝓝 u₀)

/-- The path `u` is the weak limit of the approximations at every time. -/
structure IsPath (E : EnergySystem H V) (u₀ : H) (v : ℕ → ℝ → V) (u : ℝ → H) : Prop where
  weak : ∀ t, 0 ≤ t → ∀ h : H, Tendsto (fun k => inner ℝ (E.emb (v k t)) h) atTop (𝓝 (inner ℝ (u t) h))
  start : u 0 = u₀
  weakly_continuous : ∀ h : H, ContinuousOn (fun t => inner ℝ (u t) h) (Ici 0)
  bounded : ∀ T, ∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C

theorem Approx.subseq {G : Frame E} {ν : ℝ} {u₀ : H} {v : ℕ → ℝ → V} (h : Approx G ν u₀ v) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Approx G ν u₀ fun k => v (φ k) :=
  ⟨fun n => h.continuous _, fun i => hφ.tendsto_atTop.eventually (h.equation i), fun n => h.energy _, fun n => h.initial_le _, h.initial.comp hφ.tendsto_atTop⟩

theorem IsPath.subseq {u₀ : H} {v : ℕ → ℝ → V} {u : ℝ → H} (h : IsPath E u₀ v u) {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsPath E u₀ (fun k => v (φ k)) u :=
  ⟨fun t ht g => (h.weak t ht g).comp hφ.tendsto_atTop, h.start, h.weakly_continuous, h.bounded⟩

/-- The images of the test sequence are total in `H`. -/
theorem Frame.dense_span (G : Frame E) : Dense (Submodule.span ℝ (range fun i => E.emb (G.d i)) : Set H) := by
  have h1 : Dense (range G.d) := by
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨φ, hφ, hx⟩ := Metric.dense_iff.1 E.test_dense x (r / 2) (by positivity)
    obtain ⟨i, hi, -⟩ := G.d_dense φ hx (r / 3) (by positivity)
    refine ⟨G.d i, ?_, mem_range_self i⟩
    rw [Metric.mem_ball] at hφ ⊢
    have h2 : dist (G.d i) φ ≤ r / 3 := by rw [dist_comm, dist_eq_norm]; exact hi
    calc dist (G.d i) x ≤ dist (G.d i) φ + dist φ x := dist_triangle _ _ _
      _ < r := by linarith
  have h3 : Dense (range fun i => E.emb (G.d i)) := E.emb_dense.comp h1 E.emb.continuous
  exact h3.mono Submodule.subset_span

end ShearStability.Existence
