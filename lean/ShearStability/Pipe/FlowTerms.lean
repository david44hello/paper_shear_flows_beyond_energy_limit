-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.NearWave
public import ShearStability.Pipe.Project
public import ShearStability.Numbers.FlowFrame
public import ShearStability.Paper.TheoremTwo

/-!
# The terms of the equations of pipe flow

For a test field `u` and a smooth field `ψ` all terms of the energy system are mean values over the box of the coordinates `x`, `r`, `ϑ` with the weight `max r 0`.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Filter Topology Pipe Fourier Cert Complex
open scoped ContDiff ComplexConjugate Interval

variable {L : ℝ}

/-- The mean value with the weight `r`. -/
noncomputable def tm (L : ℝ) (f : Point → ℝ) : ℝ := meanBox L (2 * Real.pi) fun p => max p.2.1 0 * f p

theorem continuous_weight : Continuous fun p : Point => max p.2.1 0 := (continuous_fst.comp continuous_snd).max continuous_const

theorem tm_add {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) : tm L (fun p => f p + g p) = tm L f + tm L g := by
  have h1 : Continuous fun p : Point => max p.2.1 0 * f p := continuous_weight.mul hf
  have h2 : Continuous fun p : Point => max p.2.1 0 * g p := continuous_weight.mul hg
  simp only [tm, mul_add]
  exact meanBox_add h1 h2

theorem tm_sub {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) : tm L (fun p => f p - g p) = tm L f - tm L g := by
  have h1 : Continuous fun p : Point => max p.2.1 0 * f p := continuous_weight.mul hf
  have h2 : Continuous fun p : Point => max p.2.1 0 * g p := continuous_weight.mul hg
  simp only [tm, mul_sub]
  exact meanBox_sub h1 h2

theorem tm_const_mul (c : ℝ) (f : Point → ℝ) : tm L (fun p => c * f p) = c * tm L f := by
  simp only [tm, mul_left_comm _ c]
  exact meanBox_const_mul c _

/-- The integral over the pipe. -/
theorem integral_tube (hL : 0 < L) {Φ : Point → ℝ} (hΦ : Continuous Φ) : ∫ p, Φ p ∂(Domain.pipe L).boxMeasure = 2 * Real.pi * L * tm L fun p => Φ (tube p) := by
  rw [Domain.boxMeasure, integral_pipe hΦ, tm, meanBox]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- The same with a function that is given in the coordinates. -/
theorem integral_tube' (hL : 0 < L) {Φ Ψ : Point → ℝ} (hΦ : Continuous Φ) (h : ∀ p, Φ (tube p) = Ψ p) : ∫ p, Φ p ∂(Domain.pipe L).boxMeasure = 2 * Real.pi * L * tm L Ψ := by
  rw [integral_tube hL hΦ]; congr 2; exact funext h

variable {u ψ : Point → Vec}

theorem inner_cu (u ψ : Point → Vec) (p : Point) : u (tube p) 0 * ψ (tube p) 0 + u (tube p) 1 * ψ (tube p) 1 + u (tube p) 2 * ψ (tube p) 2 = ∑ i, cu u i p * cu ψ i p := by
  have h := frame_inner p.2.2 (fun j => u (tube p) j) fun j => ψ (tube p) j
  rw [Fin.sum_univ_three (fun j => u (tube p) j * ψ (tube p) j)] at h
  exact h.symm

theorem inner_cg (u ψ : Point → Vec) (p : Point) : ∑ ji, gradient u (tube p) ji * gradient ψ (tube p) ji = ∑ j, ∑ i, cg u j i p * cg ψ j i p := by
  have e : ∀ j, ∑ i, cg u j i p * cg ψ j i p = ∑ k, frame p.2.2 (fun l => gradient u (tube p) (l, k)) j * frame p.2.2 (fun l => gradient ψ (tube p) (l, k)) j := fun j => by
    have e1 : ∀ (w : Point → Vec) i, cg w j i p = frame p.2.2 (fun k => frame p.2.2 (fun l => gradient w (tube p) (l, k)) j) i := fun w i => by
      fin_cases i <;> fin_cases j <;> simp [cg, frame] <;> ring
    simp only [e1]
    exact frame_inner p.2.2 _ _
  simp only [e]
  rw [Finset.sum_comm]
  simp only [frame_inner]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem inner_grad_stream (u ψ : Point → Vec) (p : Point) : gradient u (tube p) (0, 0) * ψ (tube p) 0 + gradient u (tube p) (0, 1) * ψ (tube p) 1 +
    gradient u (tube p) (0, 2) * ψ (tube p) 2 = ∑ i, cg u 0 i p * cu ψ i p := by
  have h := frame_inner p.2.2 (fun k => gradient u (tube p) (0, k)) fun j => ψ (tube p) j
  rw [Fin.sum_univ_three (fun j => gradient u (tube p) (0, j) * ψ (tube p) j)] at h
  exact h.symm

theorem cu_radial (u : Point → Vec) (p : Point) : p.2.1 * cu u 1 p = (tube p).2.1 * u (tube p) 1 + (tube p).2.2 * u (tube p) 2 := by
  simp only [cu, frame, tube, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

/-! ## The system -/

theorem periodic_pipe (L : ℝ) : (pipeFlow L).domain.IsPeriodic := trivial

/-- The energy system of pipe flow with the near-wall fields as test fields. -/
noncomputable def sysP (hL : 0 < L) : Abstract.EnergySystem (spaceH (.pipe L)) (spaceV (.pipe L)) := systemX (pipeFlow L) (pipeFlow_admissible hL) (periodic_pipe L)

/-- A field of `V` is given by a smooth field. -/
structure Rep (v : spaceV (.pipe L)) (u : Point → Vec) : Prop where
  fst : (v : Pair (.pipe L)).fst =ᵐ[(Domain.pipe L).boxMeasure] u
  snd : (v : Pair (.pipe L)).snd =ᵐ[(Domain.pipe L).boxMeasure] gradient u

theorem exists_rep_near (hL : 0 < L) (h : NearWallField (.pipe L) u) : ∃ v ∈ (sysP hL).test, Rep v u := by
  obtain ⟨w, h1, h2, h3⟩ := h.exists_mem (D := .pipe L) hL trivial
  exact ⟨w, h1, h2, h3⟩

theorem rep_of_test {v : spaceV (.pipe L)} (hv : v ∈ testV (.pipe L)) : ∃ u, IsTestField (.pipe L) u ∧ Rep v u := by
  obtain ⟨u, hu, w1, w2⟩ := hv
  exact ⟨u, hu, w1, w2⟩

theorem sys_innerP (hL : 0 < L) (v φ : spaceV (.pipe L)) : inner ℝ ((sysP hL).emb v) ((sysP hL).emb φ) = inner ℝ (v : Pair (.pipe L)).fst (φ : Pair (.pipe L)).fst := rfl

theorem sys_convP (hL : 0 < L) {φ : spaceV (.pipe L)} (h : Rep φ ψ) (f : spaceH (.pipe L)) : (sysP hL).conv φ f = convection (.pipe L) ψ f := convPair_eq h.snd f

theorem inner_tm (hL : 0 < L) {v φ : spaceV (.pipe L)} (cu' : Continuous u) (cψ : Continuous ψ) (hv : Rep v u) (hφ : Rep φ ψ) :
    inner ℝ ((sysP hL).emb v) ((sysP hL).emb φ) = 2 * Real.pi * L * tm L fun p => ∑ i, cu u i p * cu ψ i p := by
  rw [sys_innerP, inner_vec_eq hv.fst hφ.fst]
  have c : ∀ {w : Point → Vec}, Continuous w → ∀ i, Continuous fun p => w p i := fun hw i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hw
  exact integral_tube' hL ((((c cu' 0).mul (c cψ 0)).add ((c cu' 1).mul (c cψ 1))).add ((c cu' 2).mul (c cψ 2))) fun p => inner_cu u ψ p

theorem dir_tm (hL : 0 < L) {v φ : spaceV (.pipe L)} (su : ContDiff ℝ ∞ u) (sψ : ContDiff ℝ ∞ ψ) (hv : Rep v u) (hφ : Rep φ ψ) :
    (sysP hL).dir v φ = 2 * Real.pi * L * tm L fun p => ∑ j, ∑ i, cg u j i p * cg ψ j i p := by
  change inner ℝ (v : Pair (.pipe L)).snd (φ : Pair (.pipe L)).snd = _
  rw [inner_mat_eq hv.snd hφ.snd]
  have c : ∀ {w : Point → Vec}, ContDiff ℝ ∞ w → ∀ ji, Continuous fun p => gradient w p ji := fun hw ji => (EuclideanSpace.proj (𝕜 := ℝ) ji).continuous.comp (continuous_gradient hw)
  exact integral_tube' hL (continuous_finsetSum _ fun ji _ => (c su ji).mul (c sψ ji)) fun p => inner_cg u ψ p

theorem sum_base_pipe (f : Vec) (p : Point) : (∑ j, f j * partialD j (pipeFlow L).base p) = -(2 * (p.2.1 * f 1 + p.2.2 * f 2)) := by
  have hbase : (pipeFlow L).base = fun p : Point => 1 - ds p := rfl
  have h1 : HasFDerivAt (fun p : Point => p.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun p : Point => p.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have hs : HasFDerivAt (fun p : Point => 1 - ds p) _ p := ((h1.pow 2).add (h2.pow 2)).const_sub 1
  simp only [partialD, hbase, hs.fderiv, Fin.sum_univ_three]
  simp [axis]; ring

/-- The linearized equation for smooth fields. -/
theorem lin_tm (hL : 0 < L) (ν : ℝ) {v φ : spaceV (.pipe L)} (su : ContDiff ℝ ∞ u) (sψ : ContDiff ℝ ∞ ψ) (hv : Rep v u) (hφ : Rep φ ψ) :
    (sysP hL).lin ν v φ = 2 * Real.pi * L * tm L fun p => -ν * (∑ j, ∑ i, cg u j i p * cg ψ j i p) - (1 - p.2.1 ^ 2) * (∑ i, cg u 0 i p * cu ψ i p) +
      2 * p.2.1 * (cu u 1 p * cu ψ 0 p) := by
  have h1 : (sysP hL).lin ν v φ = (pipeFlow L).linearForm ν (v : Pair (.pipe L)) (φ : Pair (.pipe L)) :=
    (pipeFlow L).system_lin (pipeFlow_admissible hL) (periodic_pipe L) ν v φ
  have c0 : ∀ {w : Point → Vec}, Continuous w → ∀ i, Continuous fun p => w p i := fun hw i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hw
  have c : ∀ {w : Point → Vec}, ContDiff ℝ ∞ w → ∀ ji, Continuous fun p => gradient w p ji := fun hw ji => (EuclideanSpace.proj (𝕜 := ℝ) ji).continuous.comp (continuous_gradient hw)
  have cu0 := c0 su.continuous
  have cψ0 := c0 sψ.continuous
  have cgu := c su
  have cgψ := c sψ
  have cd : Continuous ds := contDiff_ds.continuous
  have h2 : (pipeFlow L).linearForm ν (v : Pair (.pipe L)) (φ : Pair (.pipe L)) = ∫ p, (-ν * (∑ ji, gradient u p ji * gradient ψ p ji) -
      (1 - ds p) * (gradient u p (0, 0) * ψ p 0 + gradient u p (0, 1) * ψ p 1 + gradient u p (0, 2) * ψ p 2) + 2 * (p.2.1 * u p 1 + p.2.2 * u p 2) * ψ p 0)
        ∂(Domain.pipe L).boxMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hv.fst, hv.snd, hφ.fst, hφ.snd] with p k1 k2 k3 k4
    change -ν * (∑ ji, (v : Pair (.pipe L)).snd p ji * (φ : Pair (.pipe L)).snd p ji) - (1 - ds p) * (∑ i, (v : Pair (.pipe L)).snd p (0, i) * (φ : Pair (.pipe L)).fst p i) -
      (∑ j, (v : Pair (.pipe L)).fst p j * partialD j (pipeFlow L).base p) * (φ : Pair (.pipe L)).fst p 0 + 0 * _ = _
    rw [sum_base_pipe, k1, k2, k3, k4, Fin.sum_univ_three]
    ring
  rw [h1, h2]
  refine integral_tube' hL ?_ fun p => ?_
  · refine ((continuous_const.mul (continuous_finsetSum _ fun ji _ => (cgu ji).mul (cgψ ji))).sub ((continuous_const.sub cd).mul
      ((((cgu _).mul (cψ0 0)).add ((cgu _).mul (cψ0 1))).add ((cgu _).mul (cψ0 2))))).add ((continuous_const.mul (Continuous.add ?_ ?_)).mul (cψ0 0))
    · exact (continuous_fst.comp continuous_snd).mul (cu0 1)
    · exact (continuous_snd.comp continuous_snd).mul (cu0 2)
  · have e1 : ds (tube p) = p.2.1 ^ 2 := ds_tube p.1 p.2.1 p.2.2
    have e2 : ψ (tube p) 0 = cu ψ 0 p := rfl
    rw [inner_cg, inner_grad_stream, e1, ← cu_radial, e2]
    ring

/-- The energy of a test field. -/
theorem energy_tm (hL : 0 < L) (ν : ℝ) {v : spaceV (.pipe L)} (su : ContDiff ℝ ∞ u) (hv : Rep v u) :
    (sysP hL).energy ν v = 2 * Real.pi * L * tm L fun p => ν * (∑ j, ∑ i, cg u j i p ^ 2) + -2 * p.2.1 * (cu u 0 p * cu u 1 p) := by
  have h1 : (sysP hL).energy ν v = ν * (sysP hL).dir v v + (pipeFlow L).production (v : Pair (.pipe L)).fst := by
    have := (pipeFlow L).system_energy (pipeFlow_admissible hL) (periodic_pipe L) ν v
    have e : (sysP hL).dir v v = ‖(v : Pair (.pipe L)).snd‖ ^ 2 := (pipeFlow L).dirV_self v
    rw [e]; exact this
  have c0 : ∀ i, Continuous fun p => u p i := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp su.continuous
  have h2 : (pipeFlow L).production (v : Pair (.pipe L)).fst = 2 * Real.pi * L * tm L fun p => -2 * p.2.1 * (cu u 0 p * cu u 1 p) := by
    have h3 : (pipeFlow L).production (v : Pair (.pipe L)).fst = ∫ p, u p 0 * -(2 * (p.2.1 * u p 1 + p.2.2 * u p 2)) ∂(Domain.pipe L).boxMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hv.fst] with p k1
      change (v : Pair (.pipe L)).fst p 0 * (∑ j, (v : Pair (.pipe L)).fst p j * partialD j (pipeFlow L).base p) = _
      rw [sum_base_pipe, k1]
    rw [h3]
    refine integral_tube' hL ?_ fun p => ?_
    · refine (c0 0).mul (continuous_const.mul (Continuous.add ?_ ?_)).neg
      · exact (continuous_fst.comp continuous_snd).mul (c0 1)
      · exact (continuous_snd.comp continuous_snd).mul (c0 2)
    · have e2 : u (tube p) 0 = cu u 0 p := rfl
      rw [← cu_radial, e2]; ring
  have cc : Continuous fun p => ∑ j, ∑ i, cg u j i p ^ 2 := continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ((contDiff_cg_of_smooth su j i).continuous).pow 2
  have cp : Continuous fun p : Point => -2 * p.2.1 * (cu u 0 p * cu u 1 p) :=
    (continuous_const.mul (continuous_fst.comp continuous_snd)).mul ((contDiff_cu_of_smooth su 0).continuous.mul (contDiff_cu_of_smooth su 1).continuous)
  have cc' : Continuous fun p => ν * ∑ j, ∑ i, cg u j i p ^ 2 := continuous_const.mul cc
  rw [h1, h2, dir_tm hL su su hv hv, tm_add cc' cp, tm_const_mul]
  have e : (fun p => ∑ j, ∑ i, cg u j i p * cg u j i p) = fun p => ∑ j, ∑ i, cg u j i p ^ 2 := by simp only [pow_two]
  rw [e]; ring

end ShearStability.Tube
