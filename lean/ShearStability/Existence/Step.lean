-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Existence.Ode
public import ShearStability.Existence.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The Galerkin equation on a space of finite dimension
-/

@[expose] public section

namespace ShearStability.Existence

open MeasureTheory Set Filter Topology

open Abstract

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [TopologicalSpace.SeparableSpace V] {E : EnergySystem H V}

/-- The Galerkin right-hand side, viewed as a linear functional of the test field. -/
private def stepFunctional (G : Frame E) (ν : ℝ)
    {W : Submodule ℝ V} (hW : W ≤ E.test) (u : W) :
    W →ₗ[ℝ] ℝ where
  toFun φ := E.lin ν (u : V) (φ : V) +
    E.conv (φ : V) (E.emb (u : V))
  map_add' φ ψ := by
    change E.lin ν (u : V) ((φ : V) + (ψ : V)) +
      E.conv ((φ : V) + (ψ : V)) (E.emb (u : V)) = _
    rw [G.conv_add (φ : V) (hW φ.property)
      (ψ : V) (hW ψ.property)]
    simp only [EnergySystem.lin, map_add]
    ring
  map_smul' c φ := by
    change E.lin ν (u : V) (c • (φ : V)) +
      E.conv (c • (φ : V)) (E.emb (u : V)) =
        c • (E.lin ν (u : V) (φ : V) +
          E.conv (φ : V) (E.emb (u : V)))
    rw [G.conv_smul c (φ : V) (hW φ.property)]
    simp only [EnergySystem.lin, map_smul, smul_eq_mul]
    ring

/-- Cancellation of the nonlinear and skew terms on the diagonal. -/
private theorem stepFunctional_self (G : Frame E) (ν : ℝ)
    {W : Submodule ℝ V} (hW : W ≤ E.test) (u : W) :
    stepFunctional G ν hW u u = -E.energy ν (u : V) := by
  change E.lin ν (u : V) (u : V) +
    E.conv (u : V) (E.emb (u : V)) = _
  rw [G.conv_self (u : V) (hW u.property)]
  have hskw : E.skw (u : V) (u : V) = 0 := by
    have hs := E.skw_skew (u : V) (u : V)
    linarith
  simp only [EnergySystem.lin, EnergySystem.energy, hskw]
  ring

/-- Every fixed test component of the Galerkin right-hand side is smooth. -/
private theorem stepFunctional_contDiff (G : Frame E) (ν : ℝ)
    {W : Submodule ℝ V} (hW : W ≤ E.test) (φ : W) :
    ContDiff ℝ 1 (fun u : W => stepFunctional G ν hW u φ) := by
  have hsub : ContDiff ℝ 1 (fun u : W => (u : V)) :=
    W.subtypeL.contDiff
  have hemb : ContDiff ℝ 1 (fun u : W => E.emb (u : V)) :=
    E.emb.contDiff.comp hsub
  have hdir :
      ContDiff ℝ 1 (fun u : W => E.dir (u : V) (φ : V)) :=
    (E.dir.contDiff.comp hsub).clm_apply contDiff_const
  have hprod :
      ContDiff ℝ 1 (fun u : W => E.prod (u : V) (φ : V)) :=
    (E.prod.contDiff.comp hsub).clm_apply contDiff_const
  have hskw :
      ContDiff ℝ 1 (fun u : W => E.skw (u : V) (φ : V)) :=
    (E.skw.contDiff.comp hsub).clm_apply contDiff_const
  have hform :
      ContDiff ℝ 1
        (fun u : W =>
          G.form (φ : V) (E.emb (u : V)) (E.emb (u : V))) :=
    ((G.form (φ : V)).contDiff.comp hemb).clm_apply hemb
  have hνdir :
      ContDiff ℝ 1 (fun u : W => -ν * E.dir (u : V) (φ : V)) :=
    contDiff_const.mul hdir
  change ContDiff ℝ 1
    (fun u : W =>
      E.lin ν (u : V) (φ : V) +
        E.conv (φ : V) (E.emb (u : V)))
  simp_rw [G.conv_eq (φ : V) (hW φ.property)]
  unfold EnergySystem.lin
  exact ((hνdir.sub hprod).add hskw).add hform

/-- The one-sided quadratic bound needed for global existence. -/
private theorem stepFunctional_bound (G : Frame E) {ν : ℝ}
    (hν : 0 < ν) {W : Submodule ℝ V} (hW : W ≤ E.test) :
    ∃ C : ℝ, ∀ u : W,
      stepFunctional G ν hW u u ≤ C * ‖E.emb (u : V)‖ ^ 2 := by
  obtain ⟨c, hc, hdir⟩ := E.dir_coercive
  obtain ⟨C, hprod⟩ := E.prod_bound
  refine ⟨C, ?_⟩
  intro u
  have hd : 0 ≤ E.dir (u : V) (u : V) :=
    le_trans (mul_nonneg hc.le (sq_nonneg ‖(u : V)‖))
      (hdir (u : V))
  have hp :
      -E.prod (u : V) (u : V) ≤ C * ‖E.emb (u : V)‖ ^ 2 := by
    calc
      -E.prod (u : V) (u : V) ≤ |E.prod (u : V) (u : V)| :=
        neg_le_abs _
      _ ≤ C * ‖E.emb (u : V)‖ * ‖E.emb (u : V)‖ :=
        hprod (u : V) (u : V)
      _ = C * ‖E.emb (u : V)‖ ^ 2 := by ring
  rw [stepFunctional_self]
  change -(ν * E.dir (u : V) (u : V) + E.prod (u : V) (u : V)) ≤ _
  linarith [mul_nonneg hν.le hd]

/-- Riesz representation preserves smoothness of a finite-dimensional family
of linear functionals. -/
private theorem exists_smooth_riesz
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X]
    (F : X → X →ₗ[ℝ] ℝ)
    (hF : ∀ φ : X, ContDiff ℝ 1 (fun u : X => F u φ)) :
    ∃ f : X → X, ContDiff ℝ 1 f ∧
      ∀ u φ : X, inner ℝ (f u) φ = F u φ := by
  classical
  let b := Module.finBasis ℝ X
  let asCLM (l : X →ₗ[ℝ] ℝ) : X →L[ℝ] ℝ :=
    { toLinearMap := l
      cont := l.continuous_of_finiteDimensional }
  let Fc : X → X →L[ℝ] ℝ := fun u => asCLM (F u)
  let ℓ (i : Fin (Module.finrank ℝ X)) : X →ₗ[ℝ] ℝ :=
    { toFun := fun φ => b.repr φ i
      map_add' := by
        intro φ ψ
        simp
      map_smul' := by
        intro c φ
        simp }
  have hsum (u : X) :
      Fc u = ∑ i, F u (b i) • asCLM (ℓ i) := by
    apply ContinuousLinearMap.ext
    intro φ
    have hh := congrArg (fun z : X => F u z) (b.sum_repr φ)
    simp only [map_sum, map_smul, smul_eq_mul] at hh
    change F u φ = _
    simpa [asCLM, ℓ, smul_eq_mul, mul_comm] using hh.symm
  have hFc : ContDiff ℝ 1 Fc := by
    have hs :
        ∀ s : Finset (Fin (Module.finrank ℝ X)),
          ContDiff ℝ 1
            (fun u : X => ∑ i ∈ s, F u (b i) • asCLM (ℓ i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa only [Finset.sum_empty] using
            (contDiff_const :
              ContDiff ℝ 1 (fun _ : X => (0 : X →L[ℝ] ℝ)))
      | @insert i s hi ih =>
          simpa [Finset.sum_insert, hi] using
            ((hF (b i)).smul
              (contDiff_const :
                ContDiff ℝ 1 (fun _ : X => asCLM (ℓ i)))).add ih
    have heq : Fc = fun u : X => ∑ i, F u (b i) • asCLM (ℓ i) :=
      funext hsum
    rw [heq]
    exact hs Finset.univ
  let R : (X →L[ℝ] ℝ) →L[ℝ] X :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨(fun u => R (Fc u)), R.contDiff.comp hFc, ?_⟩
  intro u φ
  exact InnerProductSpace.toDual_symm_apply

/-- Integrating the pairings and squared norm of a global ODE solution. -/
private theorem exists_inner_ode
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X]
    (F : X → X →ₗ[ℝ] ℝ)
    (hF : ∀ φ : X, ContDiff ℝ 1 (fun u : X => F u φ))
    {C : ℝ} (hC : ∀ u : X, F u u ≤ C * ‖u‖ ^ 2)
    (x₀ : X) :
    ∃ x : ℝ → X, x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧
      (∀ φ : X, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        inner ℝ (x t) φ - inner ℝ (x s) φ =
          ∫ r in s..t, F (x r) φ) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        ‖x t‖ ^ 2 - 2 * ∫ r in s..t, F (x r) (x r) =
          ‖x s‖ ^ 2 := by
  obtain ⟨f, hf, hrep⟩ := exists_smooth_riesz F hF
  have hfC : ∀ u : X, inner ℝ (f u) u ≤ C * ‖u‖ ^ 2 := by
    intro u
    rw [hrep]
    exact hC u
  obtain ⟨x, hx0, hxderiv⟩ := exists_global_ode hf hfC x₀
  have hxcont : ContinuousOn x (Ici 0) := by
    intro r hr
    exact (hxderiv r hr).continuousWithinAt
  have hxright : ∀ r : ℝ, 0 ≤ r →
      HasDerivWithinAt x (f (x r)) (Ioi r) r := by
    intro r hr
    apply (hxderiv r hr).mono
    intro q hq
    exact le_trans hr hq.le
  refine ⟨x, hx0, hxcont, ?_, ?_⟩
  · intro φ s t hs hst
    have hsub : Icc s t ⊆ Ici (0 : ℝ) := by
      intro r hr
      exact le_trans hs hr.1
    have hpcont :
        ContinuousOn (fun r => inner ℝ (x r) φ) (Icc s t) :=
      continuous_inner.comp_continuousOn
        ((hxcont.mono hsub).prodMk continuousOn_const)
    have hFcont :
        ContinuousOn (fun r => F (x r) φ) (Icc s t) :=
      ((hF φ).continuous.comp_continuousOn hxcont).mono hsub
    have hint :
        IntervalIntegrable (fun r => F (x r) φ) volume s t := by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le hst] using hFcont
    have hpderiv : ∀ r ∈ Ioo s t,
        HasDerivWithinAt (fun q => inner ℝ (x q) φ)
          (F (x r) φ) (Ioi r) r := by
      intro r hr
      have hr0 : 0 ≤ r := le_trans hs hr.1.le
      have hc :
          HasDerivWithinAt (fun _ : ℝ => φ) (0 : X) (Ioi r) r :=
        hasDerivWithinAt_const r (Ioi r) φ
      simpa only [inner_zero_right, zero_add, hrep] using
        (hxright r hr0).inner ℝ hc
    exact
      (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
        hst hpcont hpderiv hint).symm
  · intro s t hs hst
    have hsub : Icc s t ⊆ Ici (0 : ℝ) := by
      intro r hr
      exact le_trans hs hr.1
    have hnormcont :
        ContinuousOn (fun r => ‖x r‖ ^ 2) (Icc s t) :=
      (hxcont.mono hsub).norm.pow 2
    have hdiag :
        ContinuousOn (fun r => F (x r) (x r)) (Icc s t) := by
      have hc :
          ContinuousOn (fun r => inner ℝ (f (x r)) (x r))
            (Icc s t) :=
        continuous_inner.comp_continuousOn
          ((hf.continuous.comp_continuousOn
            (hxcont.mono hsub)).prodMk (hxcont.mono hsub))
      simpa only [hrep] using hc
    have htwo :
        ContinuousOn (fun r => 2 * F (x r) (x r)) (Icc s t) :=
      continuousOn_const.mul hdiag
    have hint :
        IntervalIntegrable (fun r => 2 * F (x r) (x r))
          volume s t := by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le hst] using htwo
    have hnormderiv : ∀ r ∈ Ioo s t,
        HasDerivWithinAt (fun q => ‖x q‖ ^ 2)
          (2 * F (x r) (x r)) (Ioi r) r := by
      intro r hr
      have hr0 : 0 ≤ r := le_trans hs hr.1.le
      have hi :
          inner ℝ (x r) (f (x r)) = F (x r) (x r) := by
        rw [real_inner_comm]
        exact hrep _ _
      simpa only [hrep, hi] using (hxright r hr0).norm_sq
    have he :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
        hst hnormcont hnormderiv hint
    rw [intervalIntegral.integral_const_mul] at he
    linarith

/--
Finite-dimensional ODE construction with a possibly non-isometric injective embedding.

The construction takes place in the range of `ι`, equipped with the ambient
inner product. The test functional determines the vector field by Riesz representation.
-/
private theorem exists_embedded_ode
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    (ι : Y →L[ℝ] H) (hι : Function.Injective ι)
    (F : Y → Y →ₗ[ℝ] ℝ)
    (hF : ∀ φ : Y, ContDiff ℝ 1 (fun u : Y => F u φ))
    {C : ℝ} (hC : ∀ u : Y, F u u ≤ C * ‖ι u‖ ^ 2)
    (y₀ : Y) :
    ∃ y : ℝ → Y, y 0 = y₀ ∧ ContinuousOn y (Ici 0) ∧
      (∀ φ : Y, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        inner ℝ (ι (y t)) (ι φ) - inner ℝ (ι (y s)) (ι φ) =
          ∫ r in s..t, F (y r) φ) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        ‖ι (y t)‖ ^ 2 - 2 * ∫ r in s..t, F (y r) (y r) =
          ‖ι (y s)‖ ^ 2 := by
  let X : Submodule ℝ H := LinearMap.range ι.toLinearMap
  letI : FiniteDimensional ℝ X := inferInstance
  let e₀ : Y ≃ₗ[ℝ] X :=
    LinearEquiv.ofInjective ι.toLinearMap hι
  let e : Y ≃L[ℝ] X := e₀.toContinuousLinearEquiv
  have he (u : Y) : ((e u : X) : H) = ι u := by
    rfl
  have hes (u : X) : ι (e.symm u) = (u : H) := by
    calc
      ι (e.symm u) = ((e (e.symm u) : X) : H) := (he _).symm
      _ = (u : H) :=
        congrArg (fun z : X => (z : H)) (e.apply_symm_apply u)
  let L : X → X →ₗ[ℝ] ℝ :=
    fun u => (F (e.symm u)).comp e.symm.toLinearEquiv.toLinearMap
  have hL : ∀ φ : X, ContDiff ℝ 1 (fun u : X => L u φ) := by
    intro φ
    exact (hF (e.symm φ)).comp e.symm.toContinuousLinearMap.contDiff
  have hLC : ∀ u : X, L u u ≤ C * ‖u‖ ^ 2 := by
    intro u
    change F (e.symm u) (e.symm u) ≤ C * ‖u‖ ^ 2
    have hb := hC (e.symm u)
    rw [hes] at hb
    exact hb
  obtain ⟨x, hx0, hxcont, hxeq, hxenergy⟩ :=
    exists_inner_ode L hL hLC (e y₀)
  refine ⟨(fun t => e.symm (x t)), ?_, ?_, ?_, ?_⟩
  · change e.symm (x 0) = y₀
    rw [hx0, e.symm_apply_apply]
  · exact e.symm.continuous.comp_continuousOn hxcont
  · intro φ s t hs hst
    have hp (r : ℝ) :
        inner ℝ (ι (e.symm (x r))) (ι φ) =
          inner ℝ (x r) (e φ) := by
      rw [hes, ← he φ]
      rfl
    simp_rw [hp]
    have hh := hxeq (e φ) s t hs hst
    change inner ℝ (x t) (e φ) - inner ℝ (x s) (e φ) =
      ∫ r in s..t, F (e.symm (x r)) (e.symm (e φ)) at hh
    simpa only [e.symm_apply_apply] using hh
  · intro s t hs hst
    have hn (r : ℝ) : ‖ι (e.symm (x r))‖ = ‖x r‖ := by
      rw [hes]
      rfl
    simp_rw [hn]
    exact hxenergy s t hs hst

/-- On a space `W` of finite dimension of test fields the equation has a solution for all times. -/
theorem exists_step (G : Frame E) {ν : ℝ} (hν : 0 < ν) {W : Submodule ℝ V} [FiniteDimensional ℝ W] (hW : W ≤ E.test) {x₀ : V} (hx : x₀ ∈ W) :
    ∃ v : ℝ → V, v 0 = x₀ ∧ ContinuousOn v (Ici 0) ∧ (∀ t, 0 ≤ t → v t ∈ W) ∧
      (∀ φ ∈ W, ∀ s t, 0 ≤ s → s ≤ t → inner ℝ (E.emb (v t)) (E.emb φ) - inner ℝ (E.emb (v s)) (E.emb φ) = ∫ r in s..t, (E.lin ν (v r) φ + E.conv φ (E.emb (v r)))) ∧
      ∀ s t, 0 ≤ s → s ≤ t → ‖E.emb (v t)‖ ^ 2 + 2 * ∫ r in s..t, E.energy ν (v r) = ‖E.emb (v s)‖ ^ 2 := by
  let ι : W →L[ℝ] H := E.emb.comp W.subtypeL
  have hι : Function.Injective ι := by
    intro u w huw
    apply Subtype.ext
    exact G.injective huw
  obtain ⟨C, hC⟩ := stepFunctional_bound G hν hW
  obtain ⟨y, hy0, hycont, hyeq, hyenergy⟩ :=
    exists_embedded_ode ι hι (stepFunctional G ν hW)
      (stepFunctional_contDiff G ν hW) hC (⟨x₀, hx⟩ : W)
  refine ⟨(fun t => (y t : V)), ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg (fun u : W => (u : V)) hy0
  · exact W.subtypeL.continuous.comp_continuousOn hycont
  · intro t ht
    exact (y t).property
  · intro φ hφ s t hs hst
    exact hyeq ⟨φ, hφ⟩ s t hs hst
  · intro s t hs hst
    have he := hyenergy s t hs hst
    change ‖E.emb (y t : V)‖ ^ 2 -
      2 * (∫ r in s..t, stepFunctional G ν hW (y r) (y r)) =
        ‖E.emb (y s : V)‖ ^ 2 at he
    simpa only [stepFunctional_self, intervalIntegral.integral_neg,
      mul_neg, sub_neg_eq_add] using he

end ShearStability.Existence
