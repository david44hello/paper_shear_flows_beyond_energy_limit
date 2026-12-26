-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Couette.Family
public import ShearStability.Couette.Pairs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Finitely many critical wavevectors
-/

@[expose] public section

namespace ShearStability.Couette

open MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

private theorem critical_lineTest_zero : IsLineTest (0 : ℝ → ℂ) := by
  refine ⟨contDiff_const, 0, by norm_num, ?_⟩
  intro y hy
  rfl

private theorem critical_lineTest_add {v w : ℝ → ℂ}
    (hv : IsLineTest v) (hw : IsLineTest w) :
    IsLineTest (v + w) := by
  refine ⟨hv.smooth.add hw.smooth, ?_⟩
  obtain ⟨ρ, hρ, hvzero⟩ := hv.zero_near_walls
  obtain ⟨σ, hσ, hwzero⟩ := hw.zero_near_walls
  refine ⟨max ρ σ, max_lt_iff.mpr ⟨hρ, hσ⟩, ?_⟩
  intro y hy
  change v y + w y = 0
  rw [hvzero y ((le_max_left ρ σ).trans hy),
    hwzero y ((le_max_right ρ σ).trans hy), add_zero]

private theorem critical_lineTest_smul (c : ℂ) {v : ℝ → ℂ}
    (hv : IsLineTest v) :
    IsLineTest (c • v) := by
  refine ⟨contDiff_const.smul hv.smooth, ?_⟩
  obtain ⟨ρ, hρ, hvzero⟩ := hv.zero_near_walls
  refine ⟨ρ, hρ, ?_⟩
  intro y hy
  change c • v y = 0
  rw [hvzero y hy, smul_zero]

/-- Derivatives remain test functions. A slightly larger wall radius
makes the local vanishing argument apply even at its boundary. -/
private theorem critical_lineTest_deriv {v : ℝ → ℂ}
    (hv : IsLineTest v) :
    IsLineTest (deriv v) := by
  refine ⟨?_, ?_⟩
  · apply ContDiff.deriv'
    simpa using hv.smooth
  · obtain ⟨ρ, hρ, hvzero⟩ := hv.zero_near_walls
    refine ⟨(ρ + 1) / 2, by linarith, ?_⟩
    intro y hy
    have hρy : ρ < |y| := by
      linarith
    have hnear : ∀ᶠ z : ℝ in 𝓝 y, ρ < |z| :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hρy
    have heq : v =ᶠ[𝓝 y] (fun _ : ℝ => (0 : ℂ)) :=
      hnear.mono (fun z hz => hvzero z hz.le)
    simpa using heq.deriv_eq

private theorem critical_lineTest_deriv_add {v w : ℝ → ℂ}
    (hv : IsLineTest v) (hw : IsLineTest w) :
    deriv (v + w) = deriv v + deriv w := by
  funext y
  exact deriv_add
    (hv.smooth.differentiable (by simp)).differentiableAt
    (hw.smooth.differentiable (by simp)).differentiableAt

private theorem critical_lineTest_deriv_smul (c : ℂ) {v : ℝ → ℂ}
    (hv : IsLineTest v) :
    deriv (c • v) = c • deriv v := by
  funext y
  exact deriv_const_smul c
    (hv.smooth.differentiable (by simp)).differentiableAt

/-- The algebraic space of test functions. -/
private def critical_lineTestSubmodule : Submodule ℂ (ℝ → ℂ) where
  carrier := {v | IsLineTest v}
  zero_mem' := critical_lineTest_zero
  add_mem' := by
    intro v w hv hw
    exact critical_lineTest_add hv hw
  smul_mem' := by
    intro c v hv
    exact critical_lineTest_smul c hv

/-- The algebraic space of test pairs, before taking their jets. -/
private def critical_testPairSubmodule :
    Submodule ℂ ((ℝ → ℂ) × (ℝ → ℂ)) :=
  critical_lineTestSubmodule.prod critical_lineTestSubmodule

/-- Evaluation at the middle of the channel on the algebraic test space. -/
private def critical_testPairEval :
    critical_testPairSubmodule →ₗ[ℂ] ℂ where
  toFun p := p.1.1 0
  map_add' p q := rfl
  map_smul' c p := rfl

private theorem critical_lineTest_zero_of_one_le_abs
    {v : ℝ → ℂ} (hv : IsLineTest v) {y : ℝ}
    (hy : 1 ≤ |y|) :
    v y = 0 := by
  obtain ⟨ρ, hρ, hvzero⟩ := hv.zero_near_walls
  exact hvzero y (hρ.le.trans hy)

private theorem critical_lineTest_support_subset
    {v : ℝ → ℂ} (hv : IsLineTest v) :
    Function.support v ⊆ Icc (-1 : ℝ) 1 := by
  intro y hy
  have hvy : v y ≠ 0 := hy
  by_contra hout
  have habs : 1 ≤ |y| := by
    apply le_of_not_gt
    intro h
    exact hout ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
  exact hvy (critical_lineTest_zero_of_one_le_abs hv habs)

private theorem critical_lineTest_support_subset_Ioo
    {v : ℝ → ℂ} (hv : IsLineTest v) :
    Function.support v ⊆ Ioo (-1 : ℝ) 1 := by
  intro y hy
  have hvy : v y ≠ 0 := hy
  have habs : |y| < 1 := by
    by_contra h
    exact hvy
      (critical_lineTest_zero_of_one_le_abs hv (le_of_not_gt h))
  exact abs_lt.mp habs

/-- Full-line `L²` can also be used for the realization, since all test
functions have compact support. -/
private theorem critical_lineTest_hasCompactSupport
    {v : ℝ → ℂ} (hv : IsLineTest v) :
    HasCompactSupport v := by
  change IsCompact (closure (Function.support v))
  exact (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).of_isClosed_subset
    isClosed_closure
    (closure_minimal (critical_lineTest_support_subset hv) isClosed_Icc)

private theorem critical_lineTest_memLp
    {v : ℝ → ℂ} (hv : IsLineTest v) :
    MemLp v 2 (volume : Measure ℝ) :=
  hv.smooth.continuous.memLp_of_hasCompactSupport
    (critical_lineTest_hasCompactSupport hv)

private theorem critical_lineTest_eq_of_eqOn
    {v w : ℝ → ℂ} (hv : IsLineTest v) (hw : IsLineTest w)
    (h : Set.EqOn v w (Ioo (-1 : ℝ) 1)) :
    v = w := by
  funext y
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1
  · exact h hy
  · have habs : 1 ≤ |y| := by
      apply le_of_not_gt
      intro hlt
      exact hy (abs_lt.mp hlt)
    rw [critical_lineTest_zero_of_one_le_abs hv habs,
      critical_lineTest_zero_of_one_le_abs hw habs]

/-- The five jet components, still represented by actual functions. -/
private noncomputable def critical_testPairRawJet
    (p : critical_testPairSubmodule) : Fin 5 → ℝ → ℂ :=
  fun i =>
    match i.val with
    | 0 => deriv (deriv p.1.1)
    | 1 => deriv p.1.1
    | 2 => p.1.1
    | 3 => deriv p.1.2
    | _ => p.1.2

private theorem critical_testPairRawJet_injective :
    Function.Injective critical_testPairRawJet := by
  intro p q hpq
  apply Subtype.ext
  apply Prod.ext
  · simpa [critical_testPairRawJet] using
      congrArg (fun f : Fin 5 → ℝ → ℂ => f 2) hpq
  · simpa [critical_testPairRawJet] using
      congrArg (fun f : Fin 5 → ℝ → ℂ => f 4) hpq

private theorem critical_testPairRawJet_isLineTest
    (p : critical_testPairSubmodule) (i : Fin 5) :
    IsLineTest (critical_testPairRawJet p i) := by
  fin_cases i
  · exact critical_lineTest_deriv (critical_lineTest_deriv p.2.1)
  · exact critical_lineTest_deriv p.2.1
  · exact p.2.1
  · exact critical_lineTest_deriv p.2.2
  · exact p.2.2

private theorem critical_testPairRawJet_memLp
    (p : critical_testPairSubmodule) (i : Fin 5) :
    MemLp (critical_testPairRawJet p i) 2 (volume : Measure ℝ) :=
  critical_lineTest_memLp (critical_testPairRawJet_isLineTest p i)

/-- Before passing to almost-everywhere classes, the jet is already
a complex-linear map. -/
private noncomputable def critical_testPairRawJetLinear :
    critical_testPairSubmodule →ₗ[ℂ] (Fin 5 → ℝ → ℂ) where
  toFun := critical_testPairRawJet
  map_add' p q := by
    funext i
    fin_cases i
    · change deriv (deriv (p.1.1 + q.1.1)) =
        deriv (deriv p.1.1) + deriv (deriv q.1.1)
      rw [critical_lineTest_deriv_add p.2.1 q.2.1,
        critical_lineTest_deriv_add
          (critical_lineTest_deriv p.2.1)
          (critical_lineTest_deriv q.2.1)]
    · change deriv (p.1.1 + q.1.1) = deriv p.1.1 + deriv q.1.1
      exact critical_lineTest_deriv_add p.2.1 q.2.1
    · rfl
    · change deriv (p.1.2 + q.1.2) = deriv p.1.2 + deriv q.1.2
      exact critical_lineTest_deriv_add p.2.2 q.2.2
    · rfl
  map_smul' c p := by
    funext i
    fin_cases i
    · change deriv (deriv (c • p.1.1)) = c • deriv (deriv p.1.1)
      rw [critical_lineTest_deriv_smul c p.2.1,
        critical_lineTest_deriv_smul c (critical_lineTest_deriv p.2.1)]
    · change deriv (c • p.1.1) = c • deriv p.1.1
      exact critical_lineTest_deriv_smul c p.2.1
    · rfl
    · change deriv (c • p.1.2) = c • deriv p.1.2
      exact critical_lineTest_deriv_smul c p.2.2
    · rfl

private theorem critical_testPairRawJetLinear_injective :
    Function.Injective critical_testPairRawJetLinear :=
  critical_testPairRawJet_injective

/-- The five jet components as full-line `L²` classes. -/
private noncomputable def critical_testPairLpJet
    (p : critical_testPairSubmodule) :
    Fin 5 → Lp ℂ 2 (volume : Measure ℝ) :=
  fun i =>
    (critical_testPairRawJet_memLp p i).toLp (critical_testPairRawJet p i)

private theorem critical_testPairLpJet_ae
    (p : critical_testPairSubmodule) (i : Fin 5) :
    (critical_testPairLpJet p i : ℝ → ℂ) =ᵐ[volume]
      critical_testPairRawJet p i :=
  (critical_testPairRawJet_memLp p i).coeFn_toLp

/-- Passing to `L²` classes preserves the linearity of the jet. -/
private noncomputable def critical_testPairLpJetLinear :
    critical_testPairSubmodule →ₗ[ℂ]
      (Fin 5 → Lp ℂ 2 (volume : Measure ℝ)) where
  toFun := critical_testPairLpJet
  map_add' p q := by
    funext i
    change critical_testPairLpJet (p + q) i =
      critical_testPairLpJet p i + critical_testPairLpJet q i
    apply Lp.ext
    have hraw :
        critical_testPairRawJet (p + q) i =
          critical_testPairRawJet p i + critical_testPairRawJet q i :=
      congrFun (critical_testPairRawJetLinear.map_add p q) i
    filter_upwards [
      critical_testPairLpJet_ae (p + q) i,
      critical_testPairLpJet_ae p i,
      critical_testPairLpJet_ae q i,
      Lp.coeFn_add (critical_testPairLpJet p i)
        (critical_testPairLpJet q i)] with y hsum hp hq hadd
    calc
      (critical_testPairLpJet (p + q) i) y =
          critical_testPairRawJet (p + q) i y := hsum
      _ = critical_testPairRawJet p i y +
          critical_testPairRawJet q i y := congrFun hraw y
      _ = (critical_testPairLpJet p i) y +
          (critical_testPairLpJet q i) y := by rw [hp, hq]
      _ = (critical_testPairLpJet p i +
          critical_testPairLpJet q i) y := hadd.symm
  map_smul' c p := by
    funext i
    change critical_testPairLpJet (c • p) i =
      c • critical_testPairLpJet p i
    apply Lp.ext
    have hraw :
        critical_testPairRawJet (c • p) i =
          c • critical_testPairRawJet p i :=
      congrFun (critical_testPairRawJetLinear.map_smul c p) i
    filter_upwards [
      critical_testPairLpJet_ae (c • p) i,
      critical_testPairLpJet_ae p i,
      Lp.coeFn_smul c (critical_testPairLpJet p i)] with y hcp hp hsmul
    calc
      (critical_testPairLpJet (c • p) i) y =
          critical_testPairRawJet (c • p) i y := hcp
      _ = c • critical_testPairRawJet p i y := congrFun hraw y
      _ = c • (critical_testPairLpJet p i) y := by rw [hp]
      _ = (c • critical_testPairLpJet p i) y := hsmul.symm

/-- Continuity of the representatives makes the `L²` jet injective. -/
private theorem critical_testPairLpJet_injective :
    Function.Injective critical_testPairLpJet := by
  intro p q hpq
  apply critical_testPairRawJet_injective
  funext i
  have hae :
      (critical_testPairLpJet p i : ℝ → ℂ) =ᵐ[volume]
        (critical_testPairLpJet q i : ℝ → ℂ) :=
    Filter.Eventually.of_forall (fun y =>
      congrArg (fun f : Lp ℂ 2 (volume : Measure ℝ) => f y)
        (congrFun hpq i))
  have hraw :
      critical_testPairRawJet p i =ᵐ[volume]
        critical_testPairRawJet q i :=
    (critical_testPairLpJet_ae p i).symm.trans
      (hae.trans (critical_testPairLpJet_ae q i))
  exact
    ((critical_testPairRawJet_isLineTest p i).smooth.continuous.ae_eq_iff_eq
      (μ := (volume : Measure ℝ))
      (critical_testPairRawJet_isLineTest q i).smooth.continuous).mp hraw

/-- The finite Hilbert sum of the five scalar `L²` spaces. -/
private abbrev critical_jetAmbient :=
  PiLp 2 (fun _ : Fin 5 => Lp ℂ 2 (volume : Measure ℝ))

/-- The injective jet map with its Hilbert-space-valued codomain. -/
private noncomputable def critical_testPairHilbertJet :
    critical_testPairSubmodule →ₗ[ℂ] critical_jetAmbient where
  toFun p :=
    (WithLp.equiv 2
      (Fin 5 → Lp ℂ 2 (volume : Measure ℝ))).symm
        (critical_testPairLpJet p)
  map_add' p q := by
    apply (WithLp.equiv 2
      (Fin 5 → Lp ℂ 2 (volume : Measure ℝ))).injective
    change critical_testPairLpJet (p + q) =
      critical_testPairLpJet p + critical_testPairLpJet q
    exact critical_testPairLpJetLinear.map_add p q
  map_smul' c p := by
    apply (WithLp.equiv 2
      (Fin 5 → Lp ℂ 2 (volume : Measure ℝ))).injective
    change critical_testPairLpJet (c • p) =
      c • critical_testPairLpJet p
    exact critical_testPairLpJetLinear.map_smul c p

private theorem critical_testPairHilbertJet_injective :
    Function.Injective critical_testPairHilbertJet := by
  intro p q hpq
  apply critical_testPairLpJet_injective
  exact congrArg
    (WithLp.equiv 2 (Fin 5 → Lp ℂ 2 (volume : Measure ℝ))) hpq

private theorem critical_testPairHilbertJet_norm_sq
    (p : critical_testPairSubmodule) :
    ‖critical_testPairHilbertJet p‖ ^ 2 =
      ∑ i : Fin 5, ‖critical_testPairLpJet p i‖ ^ 2 := by
  exact PiLp.norm_sq_eq_of_L2
    (fun _ : Fin 5 => Lp ℂ 2 (volume : Measure ℝ))
    (critical_testPairHilbertJet p)

/-- The closed subspace generated by test jets. -/
private noncomputable def critical_testPairJetClosure :
    Submodule ℂ critical_jetAmbient :=
  critical_testPairHilbertJet.range.topologicalClosure

private instance critical_testPairJetClosure_completeSpace :
    CompleteSpace critical_testPairJetClosure :=
  (Submodule.isClosed_topologicalClosure
    critical_testPairHilbertJet.range).completeSpace_coe

/-- The jet map, now taking values in its closed range. -/
private noncomputable def critical_testPairClosedJet :
    critical_testPairSubmodule →ₗ[ℂ] critical_testPairJetClosure where
  toFun p :=
    ⟨critical_testPairHilbertJet p,
      critical_testPairHilbertJet.range.le_topologicalClosure ⟨p, rfl⟩⟩
  map_add' p q := by
    apply Subtype.ext
    exact critical_testPairHilbertJet.map_add p q
  map_smul' c p := by
    apply Subtype.ext
    exact critical_testPairHilbertJet.map_smul c p

private theorem critical_testPairClosedJet_injective :
    Function.Injective critical_testPairClosedJet := by
  intro p q hpq
  apply critical_testPairHilbertJet_injective
  exact congrArg
    (fun x : critical_testPairJetClosure => (x : critical_jetAmbient)) hpq

/-- Test pairs are linearly equivalent to their jet submodule. -/
private noncomputable def critical_testPairJetEquiv :
    critical_testPairSubmodule ≃ₗ[ℂ] critical_testPairClosedJet.range :=
  LinearEquiv.ofInjective critical_testPairClosedJet
    critical_testPairClosedJet_injective

/-- Evaluation descends to the algebraic submodule of test jets. -/
private noncomputable def critical_testPairClosedEval :
    critical_testPairClosedJet.range →ₗ[ℂ] ℂ :=
  critical_testPairEval.comp critical_testPairJetEquiv.symm.toLinearMap

private theorem critical_testPairClosedEval_apply
    (p : critical_testPairSubmodule) :
    critical_testPairClosedEval (critical_testPairJetEquiv p) =
      p.1.1 0 := by
  change critical_testPairEval
    (critical_testPairJetEquiv.symm (critical_testPairJetEquiv p)) =
      p.1.1 0
  exact congrArg critical_testPairEval
    (critical_testPairJetEquiv.symm_apply_apply p)

/-- Test jets are dense in the Hilbert space defined by their closure. -/
private theorem critical_testPairClosedJet_dense :
    Dense (critical_testPairClosedJet.range :
      Set critical_testPairJetClosure) := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx :
      (x : critical_jetAmbient) ∈
        closure (critical_testPairHilbertJet.range :
          Set critical_jetAmbient) := x.2
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
  obtain ⟨p, rfl⟩ := hy
  refine ⟨critical_testPairClosedJet p, ⟨p, rfl⟩, ?_⟩
  exact hdist

/-- Compression of an ambient bounded operator to the closed jet space. -/
private noncomputable def critical_jetCompress
    (T : critical_jetAmbient →L[ℂ] critical_jetAmbient) :
    critical_testPairJetClosure →L[ℂ] critical_testPairJetClosure :=
  critical_testPairJetClosure.orthogonalProjectionOnto.comp
    (T.comp critical_testPairJetClosure.subtypeL)

/-- Compression preserves the ambient inner-product pairing. -/
private theorem critical_jetCompress_inner
    (T : critical_jetAmbient →L[ℂ] critical_jetAmbient)
    (x y : critical_testPairJetClosure) :
    inner ℂ x (critical_jetCompress T y) =
      inner ℂ (x : critical_jetAmbient) (T (y : critical_jetAmbient)) := by
  change inner ℂ x
    (critical_testPairJetClosure.orthogonalProjectionOnto
      (T (y : critical_jetAmbient))) = _
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x _

/-- A symmetric ambient operator has a symmetric compression. -/
private theorem critical_jetCompress_symmetric
    (T : critical_jetAmbient →L[ℂ] critical_jetAmbient)
    (hT : ∀ x y : critical_jetAmbient,
      inner ℂ (T x) y = inner ℂ x (T y))
    (x y : critical_testPairJetClosure) :
    inner ℂ (critical_jetCompress T x) y =
      inner ℂ x (critical_jetCompress T y) := by
  change
    inner ℂ (critical_testPairJetClosure.orthogonalProjectionOnto
      (T (x : critical_jetAmbient))) y =
    inner ℂ x (critical_testPairJetClosure.orthogonalProjectionOnto
      (T (y : critical_jetAmbient)))
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hT (x : critical_jetAmbient) (y : critical_jetAmbient)

/-- A bounded coordinate map on the finite Hilbert sum. -/
private noncomputable def critical_jetCoordinate (i : Fin 5) :
    critical_jetAmbient →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : Fin 5 => Lp ℂ 2 (volume : Measure ℝ))).toContinuousLinearMap

/-- The compression of the matrix unit with row `i` and column `j`. -/
private noncomputable def critical_jetUnit (i j : Fin 5) :
    critical_testPairJetClosure →L[ℂ] critical_testPairJetClosure :=
  critical_jetCompress
    ((critical_jetCoordinate i).adjoint.comp (critical_jetCoordinate j))

/-- A polynomial family of operators on a Hilbert space. -/
private noncomputable def familyOf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : Fin 5 → Fin 5 → H →L[ℂ] H) (ν b : ℝ) :
    H →L[ℂ] H :=
  (ν : ℂ) • (T 0 0 + ((2 * b ^ 2 : ℝ) : ℂ) • T 1 1 + ((b ^ 4 : ℝ) : ℂ) • T 2 2 + T 3 3 + ((b ^ 2 : ℝ) : ℂ) • T 4 4) +
    ((b / 2 : ℝ) : ℂ) • (T 2 4 + T 4 2)

private theorem analyticAt_familyOf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : Fin 5 → Fin 5 → H →L[ℂ] H) (ν b : ℝ) :
    AnalyticAt ℝ (familyOf T ν) b := by
  have hs : ∀ (f : ℝ → ℝ), AnalyticAt ℝ f b → ∀ S : H →L[ℂ] H, AnalyticAt ℝ (fun t : ℝ => ((f t : ℝ) : ℂ) • S) b := fun f hf S =>
    ((Complex.ofRealCLM.analyticAt _).comp hf).smul analyticAt_const
  have hi : AnalyticAt ℝ (fun t : ℝ => t) b := analyticAt_id
  have h1 := hs (fun t => 2 * t ^ 2) (analyticAt_const.mul (hi.pow 2)) (T 1 1)
  have h2 := hs (fun t => t ^ 4) (hi.pow 4) (T 2 2)
  have h4 := hs (fun t => t ^ 2) (hi.pow 2) (T 4 4)
  have h5 := hs (fun t => t / 2) (hi.div_const) (T 2 4 + T 4 2)
  have c : ∀ S : H →L[ℂ] H, AnalyticAt ℝ (fun _ : ℝ => S) b := fun S => analyticAt_const
  have hν : AnalyticAt ℝ (fun _ : ℝ => (ν : ℂ)) b := analyticAt_const
  exact (hν.smul (((((c (T 0 0)).add h1).add h2).add (c (T 3 3))).add h4)).add h5

private theorem familyOf_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : Fin 5 → Fin 5 → H →L[ℂ] H}
    (hT : ∀ i j x y, inner ℂ (T i j x) y = inner ℂ x (T j i y)) (ν b : ℝ) (x y : H) :
    inner ℂ (familyOf T ν b x) y = inner ℂ x (familyOf T ν b y) := by
  simp only [familyOf, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, hT]
  ring

private theorem familyOf_self_re {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : Fin 5 → Fin 5 → H →L[ℂ] H) (ν b : ℝ) (x : H) :
    (inner ℂ x (familyOf T ν b x)).re = ν * ((inner ℂ x (T 0 0 x)).re + 2 * b ^ 2 * (inner ℂ x (T 1 1 x)).re + b ^ 4 * (inner ℂ x (T 2 2 x)).re +
      (inner ℂ x (T 3 3 x)).re + b ^ 2 * (inner ℂ x (T 4 4 x)).re) + b / 2 * ((inner ℂ x (T 2 4 x)).re + (inner ℂ x (T 4 2 x)).re) := by
  simp only [familyOf, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right,
    Complex.add_re, Complex.re_ofReal_mul]

/-- The polynomial energy operator on the closed jet space. -/
private noncomputable def critical_pairFamily (ν b : ℝ) :
    critical_testPairJetClosure →L[ℂ] critical_testPairJetClosure :=
  familyOf critical_jetUnit ν b

/-- For test functions the interval norm is also the full-line integral. -/
private theorem critical_sqNorm_eq_integral
    {v : ℝ → ℂ} (hv : IsLineTest v) :
    sqNorm v = ∫ y : ℝ, ‖v y‖ ^ 2 := by
  unfold sqNorm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro y hy
  have hvy : v y ≠ 0 := by
    intro hz
    exact hy (by simp [hz])
  have hyI := critical_lineTest_support_subset_Ioo hv hvy
  exact ⟨hyI.1, hyI.2.le⟩

/-- The scalar `L²` norm is the integral of the squared pointwise norm. -/
private theorem critical_Lp_norm_sq_eq_integral
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral
    (μ := μ) (f := f) (p := 2) two_ne_zero
    (Lp.aestronglyMeasurable f)
  have h₁ : ‖f‖ₑ ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
    rw [Lp.enorm_def]
    simpa using h
  have hm : AEStronglyMeasurable (fun y => ‖f y‖ ^ 2) μ :=
    (Lp.aestronglyMeasurable f).norm.pow 2
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun y => by positivity) hm]
  have h₂ : ∀ y, ENNReal.ofReal (‖f y‖ ^ 2) = ‖f y‖ₑ ^ 2 := fun y => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [h₂, ← h₁]
  simp

private theorem critical_testPairLpJet_norm_sq
    (p : critical_testPairSubmodule) (i : Fin 5) :
    ‖critical_testPairLpJet p i‖ ^ 2 =
      sqNorm (critical_testPairRawJet p i) := by
  rw [critical_Lp_norm_sq_eq_integral,
    critical_sqNorm_eq_integral (critical_testPairRawJet_isLineTest p i)]
  exact integral_congr_ae
    ((critical_testPairLpJet_ae p i).mono (fun y hy =>
      congrArg (fun z : ℂ => ‖z‖ ^ 2) hy))

/-- The jet norm is the sum of the five interval squared norms. -/
private theorem critical_testPairHilbertJet_norm_sq_eq
    (p : critical_testPairSubmodule) :
    ‖critical_testPairHilbertJet p‖ ^ 2 =
      sqNorm (deriv (deriv p.1.1)) + sqNorm (deriv p.1.1) +
        sqNorm p.1.1 + sqNorm (deriv p.1.2) + sqNorm p.1.2 := by
  rw [critical_testPairHilbertJet_norm_sq]
  simp_rw [critical_testPairLpJet_norm_sq]
  simp [Fin.sum_univ_succ, critical_testPairRawJet, add_assoc]

private theorem critical_sqNorm_nonneg (v : ℝ → ℂ) :
    0 ≤ sqNorm v := by
  unfold sqNorm
  exact intervalIntegral.integral_nonneg (by norm_num)
    (fun y _ => sq_nonneg ‖v y‖)

/-- The purely scalar part of the jet norm comparison. No regularity
hypotheses are needed for this comparison of the five nonnegative terms. -/
private theorem critical_pairDiss_comparison {b : ℝ} (hb : 0 < b) :
    ∃ m > 0, ∃ C > 0, ∀ (v η : ℝ → ℂ),
      m * (sqNorm (deriv (deriv v)) + sqNorm (deriv v) + sqNorm v +
          sqNorm (deriv η) + sqNorm η) ≤ pairDiss (b ^ 2) v η ∧
      pairDiss (b ^ 2) v η ≤
        C * (sqNorm (deriv (deriv v)) + sqNorm (deriv v) + sqNorm v +
          sqNorm (deriv η) + sqNorm η) := by
  let m : ℝ :=
    min (min 1 (2 * b ^ 2)) (min ((b ^ 2) ^ 2) (b ^ 2))
  let C : ℝ :=
    max (max 1 (2 * b ^ 2)) (max ((b ^ 2) ^ 2) (b ^ 2))
  have hb2 : 0 < b ^ 2 := pow_pos hb 2
  have hm : 0 < m := by
    dsimp only [m]
    exact lt_min
      (lt_min zero_lt_one (mul_pos (by norm_num) hb2))
      (lt_min (pow_pos hb2 2) hb2)
  have hm1 : m ≤ 1 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ 2 * b ^ 2 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hm4 : m ≤ (b ^ 2) ^ 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hmb : m ≤ b ^ 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hC1 : 1 ≤ C :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : 2 * b ^ 2 ≤ C :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hC4 : (b ^ 2) ^ 2 ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hCb : b ^ 2 ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 < C := zero_lt_one.trans_le hC1
  refine ⟨m, hm, C, hC, ?_⟩
  intro v η
  have h0 := critical_sqNorm_nonneg (deriv (deriv v))
  have h1 := critical_sqNorm_nonneg (deriv v)
  have h2 := critical_sqNorm_nonneg v
  have h3 := critical_sqNorm_nonneg (deriv η)
  have h4 := critical_sqNorm_nonneg η
  constructor
  · unfold pairDiss
    nlinarith only [
      mul_le_mul_of_nonneg_right hm1 h0,
      mul_le_mul_of_nonneg_right hm2 h1,
      mul_le_mul_of_nonneg_right hm4 h2,
      mul_le_mul_of_nonneg_right hm1 h3,
      mul_le_mul_of_nonneg_right hmb h4]
  · unfold pairDiss
    nlinarith only [
      mul_le_mul_of_nonneg_right hC1 h0,
      mul_le_mul_of_nonneg_right hC2 h1,
      mul_le_mul_of_nonneg_right hC4 h2,
      mul_le_mul_of_nonneg_right hC1 h3,
      mul_le_mul_of_nonneg_right hCb h4]

/-- The dissipation comparison expressed in the closed jet space. -/
private theorem critical_testPairClosedJet_norm_comparison
    {b : ℝ} (hb : 0 < b) :
    ∃ m > 0, ∃ C > 0, ∀ p : critical_testPairSubmodule,
      m * ‖critical_testPairClosedJet p‖ ^ 2 ≤
          pairDiss (b ^ 2) p.1.1 p.1.2 ∧
        pairDiss (b ^ 2) p.1.1 p.1.2 ≤
          C * ‖critical_testPairClosedJet p‖ ^ 2 := by
  obtain ⟨m, hm, C, hC, hcompare⟩ := critical_pairDiss_comparison hb
  refine ⟨m, hm, C, hC, ?_⟩
  intro p
  change
    m * ‖critical_testPairHilbertJet p‖ ^ 2 ≤
        pairDiss (b ^ 2) p.1.1 p.1.2 ∧
      pairDiss (b ^ 2) p.1.1 p.1.2 ≤
        C * ‖critical_testPairHilbertJet p‖ ^ 2
  rw [critical_testPairHilbertJet_norm_sq_eq]
  exact hcompare p.1.1 p.1.2

private def PairCoercive (ν b : ℝ) : Prop :=
  ∃ ε > 0, ∀ v η, IsLineTest v → IsLineTest η →
    ε * pairDiss (b ^ 2) v η ≤
      ν * pairDiss (b ^ 2) v η + pairProd 0 b v η

/-- The functional-analytic realization needed to apply `finite_not_coercive`.
The norm comparison is required only at positive parameters. -/
private structure PairHilbertModel (ν : ℝ) where
  H : Type
  [instNormedAddCommGroup : NormedAddCommGroup H]
  [instInnerProductSpace : InnerProductSpace ℂ H]
  [instCompleteSpace : CompleteSpace H]
  L : ℝ → H →L[ℂ] H
  analytic : ∀ b > 0, AnalyticAt ℝ L b
  symmetric : ∀ b x y, inner ℂ (L b x) y = inner ℂ x (L b y)
  S : Submodule ℂ H
  dense : Dense (S : Set H)
  ell : S →ₗ[ℂ] ℂ
  jet : ∀ (v η : ℝ → ℂ), IsLineTest v → IsLineTest η → S
  onto : ∀ x : S, ∃ (v η : ℝ → ℂ) (hv : IsLineTest v) (hη : IsLineTest η),
    jet v η hv hη = x
  at_zero : ∀ (v η : ℝ → ℂ) (hv : IsLineTest v) (hη : IsLineTest η),
    ell (jet v η hv hη) = v 0
  energy : ∀ (b : ℝ) (v η : ℝ → ℂ) (hv : IsLineTest v) (hη : IsLineTest η),
    (inner ℂ (jet v η hv hη : H) (L b (jet v η hv hη : H))).re =
      ν * pairDiss (b ^ 2) v η + pairProd 0 b v η
  norm_comparison : ∀ b > 0, ∃ m > 0, ∃ C > 0,
    ∀ (v η : ℝ → ℂ) (hv : IsLineTest v) (hη : IsLineTest η),
      m * ‖(jet v η hv hη : H)‖ ^ 2 ≤ pairDiss (b ^ 2) v η ∧
        pairDiss (b ^ 2) v η ≤ C * ‖(jet v η hv hη : H)‖ ^ 2

attribute [instance] PairHilbertModel.instNormedAddCommGroup
attribute [instance] PairHilbertModel.instInnerProductSpace
attribute [instance] PairHilbertModel.instCompleteSpace

/-- A continuous quadratic inequality extends from a dense submodule. -/
private theorem extend_quadratic_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (S : Submodule ℂ H) (hS : Dense (S : Set H))
    (c : ℝ)
    (h : ∀ x : S,
      c * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (x : H) (T (x : H))).re) :
    ∀ x : H, c * ‖x‖ ^ 2 ≤ (inner ℂ x (T x)).re := by
  have hleft : Continuous (fun x : H => c * ‖x‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  have hright : Continuous (fun x : H => (inner ℂ x (T x)).re) :=
    Complex.continuous_re.comp (continuous_id.inner T.continuous)
  have hclosed :
      IsClosed {x : H | c * ‖x‖ ^ 2 ≤ (inner ℂ x (T x)).re} :=
    isClosed_le hleft hright
  have hsubset :
      (S : Set H) ⊆ {x : H | c * ‖x‖ ^ 2 ≤ (inner ℂ x (T x)).re} := by
    intro x hx
    exact h ⟨x, hx⟩
  have hclosure :
      closure (S : Set H) ⊆
        {x : H | c * ‖x‖ ^ 2 ≤ (inner ℂ x (T x)).re} :=
    closure_minimal hsubset hclosed
  rw [hS.closure_eq] at hclosure
  intro x
  exact hclosure (Set.mem_univ x)

/-- Pair coercivity implies coercivity on the completed Hilbert space. -/
private theorem model_coercive_of_pair
    {ν : ℝ} (R : PairHilbertModel ν) {b : ℝ} (hb : 0 < b)
    (h : PairCoercive ν b) :
    ∃ ε > 0, ∀ x : R.H,
      ε * ‖x‖ ^ 2 ≤ (inner ℂ x (R.L b x)).re := by
  obtain ⟨ε, hε, hbound⟩ := h
  obtain ⟨m, hm, C, hC, hcompare⟩ := R.norm_comparison b hb
  refine ⟨ε * m, mul_pos hε hm, ?_⟩
  apply extend_quadratic_bound (R.L b) R.S R.dense (ε * m)
  intro x
  obtain ⟨v, η, hv, hη, rfl⟩ := R.onto x
  rw [R.energy b v η hv hη]
  calc
    (ε * m) * ‖(R.jet v η hv hη : R.H)‖ ^ 2 =
        ε * (m * ‖(R.jet v η hv hη : R.H)‖ ^ 2) := by ring
    _ ≤ ε * pairDiss (b ^ 2) v η :=
      mul_le_mul_of_nonneg_left (hcompare v η hv hη).1 hε.le
    _ ≤ ν * pairDiss (b ^ 2) v η + pairProd 0 b v η :=
      hbound v η hv hη

/-- Hilbert-space coercivity restricts to pair coercivity. -/
private theorem model_pair_coercive_of_coercive
    {ν : ℝ} (R : PairHilbertModel ν) {b : ℝ} (hb : 0 < b)
    (h : ∃ ε > 0, ∀ x : R.H,
      ε * ‖x‖ ^ 2 ≤ (inner ℂ x (R.L b x)).re) :
    PairCoercive ν b := by
  obtain ⟨ε, hε, hbound⟩ := h
  obtain ⟨m, hm, C, hC, hcompare⟩ := R.norm_comparison b hb
  refine ⟨ε / C, div_pos hε hC, ?_⟩
  intro v η hv hη
  calc
    (ε / C) * pairDiss (b ^ 2) v η ≤
        (ε / C) * (C * ‖(R.jet v η hv hη : R.H)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hcompare v η hv hη).2
        (div_pos hε hC).le
    _ = ε * ‖(R.jet v η hv hη : R.H)‖ ^ 2 := by
      field_simp [ne_of_gt hC] <;> ring
    _ ≤
        (inner ℂ (R.jet v η hv hη : R.H)
          (R.L b (R.jet v η hv hη : R.H))).re :=
      hbound (R.jet v η hv hη : R.H)
    _ = ν * pairDiss (b ^ 2) v η + pairProd 0 b v η :=
      R.energy b v η hv hη

/-- Nonnegativity extends from test pairs by density. -/
private theorem model_nonnegative
    {ν : ℝ} (R : PairHilbertModel ν)
    (hall : ∀ b ≠ 0, ∀ v η, IsLineTest v → IsLineTest η →
      0 ≤ ν * pairDiss (b ^ 2) v η + pairProd 0 b v η) :
    ∀ b > 0, ∀ x : R.H, 0 ≤ (inner ℂ x (R.L b x)).re := by
  intro b hb
  have hs : ∀ x : R.S,
      (0 : ℝ) * ‖(x : R.H)‖ ^ 2 ≤
        (inner ℂ (x : R.H) (R.L b (x : R.H))).re := by
    intro x
    obtain ⟨v, η, hv, hη, rfl⟩ := R.onto x
    rw [zero_mul, R.energy b v η hv hη]
    exact hall b (ne_of_gt hb) v η hv hη
  simpa only [zero_mul] using
    (extend_quadratic_bound (R.L b) R.S R.dense 0 hs)

/-- The node estimate gives the required gap on the kernel of `ell`. -/
private theorem model_gap_node
    {ν : ℝ} (R : PairHilbertModel ν) (hν : 1 / 20.7315 ≤ ν) :
    ∀ b > 0, ∃ ε > 0, ∀ x : R.S, R.ell x = 0 →
      ε * ‖(x : R.H)‖ ^ 2 ≤
        (inner ℂ (x : R.H) (R.L b (x : R.H))).re := by
  intro b hb
  obtain ⟨ε, hε, hnode⟩ := exists_gap_node hν b
  obtain ⟨m, hm, C, hC, hcompare⟩ := R.norm_comparison b hb
  refine ⟨ε * m, mul_pos hε hm, ?_⟩
  intro x hx
  obtain ⟨v, η, hv, hη, rfl⟩ := R.onto x
  have hzero : v 0 = 0 :=
    (R.at_zero v η hv hη).symm.trans hx
  rw [R.energy b v η hv hη]
  calc
    (ε * m) * ‖(R.jet v η hv hη : R.H)‖ ^ 2 =
        ε * (m * ‖(R.jet v η hv hη : R.H)‖ ^ 2) := by ring
    _ ≤ ε * pairDiss (b ^ 2) v η :=
      mul_le_mul_of_nonneg_left (hcompare v η hv hη).1 hε.le
    _ ≤ ν * pairDiss (b ^ 2) v η + pairProd 0 b v η :=
      hnode v η hv hη hzero

private theorem critical_far_square_bounds
    {b : ℝ} (hb : 0 < b) (h : b < 1.1 ∨ 2.1 < b) :
    b ^ 2 ≤ 1.3 ∨ 4.3 ≤ b ^ 2 := by
  rcases h with h | h
  · left
    have hp : 0 ≤ ((1.1 : ℝ) - b) * (1.1 + b) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  · right
    nlinarith [sq_nonneg (b - 2.1)]

/-- Once the Hilbert-space realization is available, the
abstract analytic-family theorem follows from the supplied pair estimates. -/
private theorem finite_critical_of_model
    {ν : ℝ} (R : PairHilbertModel ν) (hν : 1 / 20.7315 ≤ ν)
    (hall : ∀ b ≠ 0, ∀ v η, IsLineTest v → IsLineTest η →
      0 ≤ ν * pairDiss (b ^ 2) v η + pairProd 0 b v η) :
    {b : ℝ | 0 < b ∧ ¬ PairCoercive ν b}.Finite := by
  have hfar :
      ∀ b > 0, b < 1.1 ∨ 2.1 < b →
        ∃ ε > 0, ∀ x : R.H,
          ε * ‖x‖ ^ 2 ≤ (inner ℂ x (R.L b x)).re := by
    intro b hb h
    apply model_coercive_of_pair R hb
    exact exists_gap_far hν (critical_far_square_bounds hb h)
  have hfinite := finite_not_coercive
    (b₁ := (1.1 : ℝ)) (b₂ := (2.1 : ℝ))
    R.L R.analytic R.symmetric
    (model_nonnegative R hall) R.S R.dense R.ell
    (model_gap_node R hν) (by norm_num) hfar
  refine hfinite.subset ?_
  intro b hb
  refine ⟨hb.1, ?_⟩
  intro hc
  exact hb.2 (model_pair_coercive_of_coercive R hb.1 hc)

/-- Pairing a compressed matrix unit amounts to pairing two coordinates. -/
private theorem critical_jetUnit_inner
    (i j : Fin 5) (x y : critical_testPairJetClosure) :
    inner ℂ x (critical_jetUnit i j y) =
      inner ℂ
        (critical_jetCoordinate i (x : critical_jetAmbient))
        (critical_jetCoordinate j (y : critical_jetAmbient)) := by
  unfold critical_jetUnit
  rw [critical_jetCompress_inner, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-- The corresponding formula with the matrix unit in the first argument. -/
private theorem critical_jetUnit_inner_left
    (i j : Fin 5) (x y : critical_testPairJetClosure) :
    inner ℂ (critical_jetUnit i j x) y =
      inner ℂ
        (critical_jetCoordinate j (x : critical_jetAmbient))
        (critical_jetCoordinate i (y : critical_jetAmbient)) := by
  have h := congrArg (fun z : ℂ => conj z)
    (critical_jetUnit_inner i j y x)
  simpa only [inner_conj_symm] using h

/-- Transposing a matrix unit moves it across the inner product. -/
private theorem critical_jetUnit_transpose
    (i j : Fin 5) (x y : critical_testPairJetClosure) :
    inner ℂ (critical_jetUnit i j x) y =
      inner ℂ x (critical_jetUnit j i y) := by
  rw [critical_jetUnit_inner_left, critical_jetUnit_inner]

private theorem critical_jetCoordinate_closedJet
    (p : critical_testPairSubmodule) (i : Fin 5) :
    critical_jetCoordinate i
        (critical_testPairClosedJet p : critical_jetAmbient) =
      critical_testPairLpJet p i := by
  rfl

/-- The diagonal matrix units recover the five squared component norms. -/
private theorem critical_jetUnit_closedJet_self
    (p : critical_testPairSubmodule) (i : Fin 5) :
    (inner ℂ (critical_testPairClosedJet p)
      (critical_jetUnit i i (critical_testPairClosedJet p))).re =
        sqNorm (critical_testPairRawJet p i) := by
  rw [critical_jetUnit_inner, critical_jetCoordinate_closedJet]
  exact
    (norm_sq_eq_re_inner (𝕜 := ℂ) (critical_testPairLpJet p i)).symm.trans
      (critical_testPairLpJet_norm_sq p i)

/-- Symmetry reduces to the transpose identity for matrix units and the
fact that every scalar coefficient is real. -/
private theorem critical_pairFamily_symmetric (ν : ℝ) :
    ∀ (b : ℝ) (x y : critical_testPairJetClosure),
      inner ℂ (critical_pairFamily ν b x) y =
        inner ℂ x (critical_pairFamily ν b y) := by
  intro b x y
  exact familyOf_symm critical_jetUnit_transpose ν b x y

/-- The two off-diagonal matrix units together give the production term. -/
private theorem critical_pairFamily_cross
    (b : ℝ) (p : critical_testPairSubmodule) :
    (b / 2) *
        ((inner ℂ (critical_testPairClosedJet p)
          (critical_jetUnit 2 4 (critical_testPairClosedJet p))).re +
        (inner ℂ (critical_testPairClosedJet p)
          (critical_jetUnit 4 2 (critical_testPairClosedJet p))).re) =
      pairProd 0 b p.1.1 p.1.2 := by
  let f : ℝ → ℂ := fun y => p.1.2 y * conj (p.1.1 y)
  have hcont : Continuous f :=
    p.2.2.smooth.continuous.mul
      (continuous_star.comp p.2.1.smooth.continuous)
  have hsupp : Function.support f ⊆ Icc (-1 : ℝ) 1 := by
    intro y hy
    have hη : p.1.2 y ≠ 0 := by
      intro hz
      exact hy (by simp [f, hz])
    exact critical_lineTest_support_subset p.2.2 hη
  have hcompact : HasCompactSupport f := by
    change IsCompact (closure (Function.support f))
    exact (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).of_isClosed_subset
      isClosed_closure (closure_minimal hsupp isClosed_Icc)
  have hint : Integrable f (volume : Measure ℝ) :=
    hcont.integrable_of_hasCompactSupport hcompact
  have hinner :
      inner ℂ (critical_testPairLpJet p 2) (critical_testPairLpJet p 4) =
        ∫ y : ℝ, f y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [
      critical_testPairLpJet_ae p 2,
      critical_testPairLpJet_ae p 4] with y hv hη
    rw [hv, hη]
    change inner ℂ (p.1.1 y) (p.1.2 y) =
      p.1.2 y * conj (p.1.1 y)
    first
    | rfl
    | exact mul_comm _ _
  have hsym :
      (inner ℂ (critical_testPairLpJet p 4)
        (critical_testPairLpJet p 2)).re =
      (inner ℂ (critical_testPairLpJet p 2)
        (critical_testPairLpJet p 4)).re := by
    calc
      _ = (conj (inner ℂ (critical_testPairLpJet p 2)
          (critical_testPairLpJet p 4))).re := by
        rw [inner_conj_symm]
      _ = _ := by simp only [Complex.conj_re]
  have hinterval :
      (∫ y in (-1 : ℝ)..1, (f y).re) =
        ∫ y : ℝ, (f y).re := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro y hy
    have hη : p.1.2 y ≠ 0 := by
      intro hz
      exact hy (by simp [f, hz])
    have hyI := critical_lineTest_support_subset_Ioo p.2.2 hη
    exact ⟨hyI.1, hyI.2.le⟩
  have hpoint (y : ℝ) :
      ((Complex.I * (0 : ℂ) * deriv p.1.1 y +
          (b : ℂ) * p.1.2 y) * conj (p.1.1 y)).re =
        b * (f y).re := by
    dsimp [f]
    simp [Complex.mul_re, Complex.mul_im] <;> ring
  have hprod :
      pairProd 0 b p.1.1 p.1.2 =
        b * ∫ y : ℝ, (f y).re := by
    unfold pairProd
    change
      (∫ y in (-1 : ℝ)..1,
        ((Complex.I * (0 : ℂ) * deriv p.1.1 y +
          (b : ℂ) * p.1.2 y) * conj (p.1.1 y)).re) =
        b * ∫ y : ℝ, (f y).re
    simp_rw [hpoint]
    rw [intervalIntegral.integral_const_mul, hinterval]
  have hre :
      (∫ y : ℝ, f y).re = ∫ y : ℝ, (f y).re := by
    first
    | exact integral_re hint
    | exact (integral_re hint).symm
  rw [critical_jetUnit_inner, critical_jetUnit_inner]
  simp only [critical_jetCoordinate_closedJet]
  rw [hsym]
  simp only [hinner, hprod, hre]
  ring

/-- The diagonal terms are given by `critical_jetUnit_closedJet_self`;
the remaining off-diagonal pairing is the production integral. -/
private theorem critical_pairFamily_energy (ν : ℝ) :
    ∀ (b : ℝ) (p : critical_testPairSubmodule),
      (inner ℂ (critical_testPairClosedJet p)
        (critical_pairFamily ν b (critical_testPairClosedJet p))).re =
          ν * pairDiss (b ^ 2) p.1.1 p.1.2 +
            pairProd 0 b p.1.1 p.1.2 := by
  intro b p
  have hcross := critical_pairFamily_cross b p
  rw [critical_pairFamily, familyOf_self_re, hcross]
  simp only [critical_jetUnit_closedJet_self]
  have e : ∀ i, sqNorm (critical_testPairRawJet p i) = ![sqNorm (deriv (deriv p.1.1)), sqNorm (deriv p.1.1), sqNorm p.1.1, sqNorm (deriv p.1.2), sqNorm p.1.2] i := by
    intro i
    fin_cases i <;> rfl
  simp only [e, pairDiss, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The remaining operator identities for the explicitly defined polynomial
family: analyticity, symmetry, and its value on test jets. -/
private theorem critical_pairFamily_properties (ν : ℝ) :
    (∀ b > 0, AnalyticAt ℝ (critical_pairFamily ν) b) ∧
    (∀ (b : ℝ) (x y : critical_testPairJetClosure),
      inner ℂ (critical_pairFamily ν b x) y =
        inner ℂ x (critical_pairFamily ν b y)) ∧
    (∀ (b : ℝ) (p : critical_testPairSubmodule),
      (inner ℂ (critical_testPairClosedJet p)
        (critical_pairFamily ν b (critical_testPairClosedJet p))).re =
          ν * pairDiss (b ^ 2) p.1.1 p.1.2 +
            pairProd 0 b p.1.1 p.1.2) := by
  exact ⟨fun b _ => analyticAt_familyOf critical_jetUnit ν b,
    critical_pairFamily_symmetric ν, critical_pairFamily_energy ν⟩

/-- Remaining construction: realize the test jets in complex `L²`,
pass to their closed span, and compress the polynomial matrix family. -/
private theorem exists_pairHilbertModel (ν : ℝ) :
    Nonempty (PairHilbertModel ν) := by
  obtain ⟨hL, hsymm, henergy⟩ := critical_pairFamily_properties ν
  refine ⟨{
    H := critical_testPairJetClosure
    L := critical_pairFamily ν
    analytic := hL
    symmetric := hsymm
    S := critical_testPairClosedJet.range
    dense := critical_testPairClosedJet_dense
    ell := critical_testPairClosedEval
    jet := fun v η hv hη =>
      critical_testPairJetEquiv ⟨(v, η), hv, hη⟩
    onto := ?_
    at_zero := ?_
    energy := ?_
    norm_comparison := ?_
  }⟩
  · intro x
    let p : critical_testPairSubmodule :=
      critical_testPairJetEquiv.symm x
    refine ⟨p.1.1, p.1.2, p.2.1, p.2.2, ?_⟩
    change critical_testPairJetEquiv p = x
    exact critical_testPairJetEquiv.apply_symm_apply x
  · intro v η hv hη
    exact critical_testPairClosedEval_apply ⟨(v, η), hv, hη⟩
  · intro b v η hv hη
    exact henergy b ⟨(v, η), hv, hη⟩
  · intro b hb
    obtain ⟨m, hm, C, hC, hcompare⟩ :=
      critical_testPairClosedJet_norm_comparison hb
    refine ⟨m, hm, C, hC, ?_⟩
    intro v η hv hη
    exact hcompare ⟨(v, η), hv, hη⟩

/-- If the energy form is nonnegative for all fields that do not depend on `x`, it is coercive for all `b > 0` except finitely many. -/
theorem finite_critical {ν : ℝ} (hν : 1 / 20.7315 ≤ ν)
    (hall : ∀ b ≠ 0, ∀ v η, IsLineTest v → IsLineTest η → 0 ≤ ν * pairDiss (b ^ 2) v η + pairProd 0 b v η) :
    {b : ℝ | 0 < b ∧ ¬ ∃ ε > 0, ∀ v η, IsLineTest v → IsLineTest η →
      ε * pairDiss (b ^ 2) v η ≤ ν * pairDiss (b ^ 2) v η + pairProd 0 b v η}.Finite := by
  obtain ⟨R⟩ := exists_pairHilbertModel ν
  exact finite_critical_of_model R hν hall

end ShearStability.Couette
