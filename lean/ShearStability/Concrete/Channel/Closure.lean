-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import ShearStability.Concrete.Integrals
public import ShearStability.Concrete.Channel.Box
public import ShearStability.Concrete.Channel.ModeSystem

/-!
# Linear conditions on `V`, integration by parts, and the derivatives of waves
-/

@[expose] public section

namespace ShearStability.Channel

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

variable {Lx Lz a b : ℝ}

/-! ## Linear conditions that pass to the closure -/

theorem exists_bound_box {E : Type*} [NormedAddCommGroup E] {A : Point → E} (hA : Continuous A) :
    ∃ C, ∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, ‖A p‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := 0) (b := Lx)).prod
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := 0) (b := Lz)))).exists_bound_of_continuousOn
      hA.continuousOn
  have hmeas : MeasurableSet (Domain.channel Lx Lz).cell := by
    rw [cell_eq]
    exact measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  refine ⟨C, (ae_restrict_iff' hmeas).2 (ae_of_all _ fun p hp => hC p ?_)⟩
  rw [cell_eq] at hp
  exact ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, Ioo_subset_Icc_self hp.2.2⟩

theorem memLp_box {E : Type*} [NormedAddCommGroup E] [SecondCountableTopologyEither Point E] {A : Point → E}
    (hA : Continuous A) : MemLp A 2 (Domain.channel Lx Lz).boxMeasure := by
  obtain ⟨C, hC⟩ := exists_bound_box (Lx := Lx) (Lz := Lz) hA
  exact MemLp.of_bound hA.aestronglyMeasurable C hC

theorem continuous_gradient {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) : Continuous (gradient φ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ji => ?_)
  have h : ContDiff ℝ ∞ fun p => φ p ji.2 := (contDiff_piLp 2).1 hφ ji.2
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

/-- A linear condition with square integrable coefficients that holds for the test fields holds on `V`. -/
theorem integral_eq_zero_of_mem_spaceV {A : Point → Mat} {B : Point → Vec}
    (hA : MemLp A 2 (Domain.channel Lx Lz).boxMeasure) (hB : MemLp B 2 (Domain.channel Lx Lz).boxMeasure)
    (h : ∀ φ, IsTestField (.channel Lx Lz) φ →
      ∫ p, (inner ℝ (gradient φ p) (A p) + inner ℝ (φ p) (B p)) ∂(Domain.channel Lx Lz).boxMeasure = 0)
    {w : Pair (.channel Lx Lz)} (hw : w ∈ spaceV (.channel Lx Lz)) :
    ∫ p, (inner ℝ (w.snd p) (A p) + inner ℝ (w.fst p) (B p)) ∂(Domain.channel Lx Lz).boxMeasure = 0 := by
  have hval : ∀ w : Pair (.channel Lx Lz), inner ℝ w.snd (hA.toLp A) + inner ℝ w.fst (hB.toLp B) =
      ∫ p, (inner ℝ (w.snd p) (A p) + inner ℝ (w.fst p) (B p)) ∂(Domain.channel Lx Lz).boxMeasure := fun w => by
    rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp] with p h1 h2
    rw [h1, h2]
  let ℓ : Pair (.channel Lx Lz) →L[ℝ] ℝ :=
    (innerSL ℝ (hA.toLp A)).comp (WithLp.sndL 2 ℝ _ _) + (innerSL ℝ (hB.toLp B)).comp (WithLp.fstL 2 ℝ _ _)
  have hℓ : ∀ w, ℓ w = inner ℝ w.snd (hA.toLp A) + inner ℝ w.fst (hB.toLp B) := fun w => by
    simp [ℓ, real_inner_comm]
  have hle : spaceV (.channel Lx Lz) ≤ LinearMap.ker (ℓ : Pair (.channel Lx Lz) →ₗ[ℝ] ℝ) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) ℓ.isClosed_ker
    rintro v ⟨φ, hφ, h1, h2⟩
    change ℓ v = 0
    rw [hℓ, hval, ← h φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2]
  rw [← hval, ← hℓ]
  exact hle hw

/-- Integration by parts in `V`. -/
theorem integral_parts (hLx : 0 < Lx) (hLz : 0 < Lz) {ψ : Point → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hrep : (Domain.channel Lx Lz).RepeatsScalar ψ) (j i : Fin 3) {w : Pair (.channel Lx Lz)}
    (hw : w ∈ spaceV (.channel Lx Lz)) :
    ∫ p, (w.snd p (j, i) * ψ p + w.fst p i * partialD j ψ p) ∂(Domain.channel Lx Lz).boxMeasure = 0 := by
  have hψ' : Continuous (partialD j ψ) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hA : Continuous fun p => (EuclideanSpace.single (j, i) (ψ p) : Mat) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ji => by
      by_cases hji : ji = (j, i)
      · subst hji; simpa using hψ.continuous
      · simpa [Pi.single_apply, hji] using continuous_const)
  have hB : Continuous fun p => (EuclideanSpace.single i (partialD j ψ p) : Vec) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
      by_cases hk : k = i
      · subst hk; simpa using hψ'
      · simpa [Pi.single_apply, hk] using continuous_const)
  have := integral_eq_zero_of_mem_spaceV (memLp_box hA) (memLp_box hB) (fun φ hφ => ?_) hw
  · simpa [EuclideanSpace.inner_single_right, mul_comm] using this
  · have hφi : ContDiff ℝ ∞ fun p => φ p i := (contDiff_piLp 2).1 hφ.smooth i
    obtain ⟨ρ, hρ, hzero⟩ := hφ.zero_near_walls
    rw [← integral_partialD_eq_zero (.channel Lx Lz) ⟨hLx, hLz⟩ trivial (ψ := fun p => φ p i * ψ p)
      ((hφi.mul hψ).of_le one_le_infty) ⟨fun p => by beta_reduce; rw [hφ.repeats.1, hrep.1],
        fun p => by beta_reduce; rw [hφ.repeats.2, hrep.2]⟩
      ⟨ρ, hρ, fun p hp => by simp [hzero p hp]⟩ j]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hd1 : DifferentiableAt ℝ (fun p => φ p i) p := (hφi.differentiable (by simp)).differentiableAt
    have hd2 : DifferentiableAt ℝ ψ p := (hψ.differentiable (by simp)).differentiableAt
    simp only [EuclideanSpace.inner_single_right, partialD, fderiv_fun_mul hd1 hd2, gradient]
    simp
    ring

/-! ## Waves -/

/-- The factor of the wave in the derivative of `X(y) exp(i(a x + b z))` in direction `j`. -/
noncomputable def symbol (a b : ℝ) (X : ℝ → ℂ) (j : Fin 3) (y : ℝ) : ℂ :=
  ![Complex.I * a * X y, deriv X y, Complex.I * b * X y] j

theorem hasFDerivAt_wave (a b : ℝ) (p : Point) : HasFDerivAt (wave a b)
    (wave a b p • (Complex.I • (((a : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) +
      ((b : ℂ) • Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))) :
      Point →L[ℝ] ℂ) p := by
  have h1 : HasFDerivAt (fun p : Point => (p.1 : ℂ)) (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) p :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun p : Point => (p.2.2 : ℂ))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
    (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt
  exact (((h1.const_mul (a : ℂ)).add (h2.const_mul (b : ℂ))).const_mul Complex.I).cexp

theorem contDiff_wave (a b : ℝ) : ContDiff ℝ ∞ (wave a b) := by
  unfold wave
  have h1 : ContDiff ℝ ∞ fun p : Point => (p.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : Point => (p.2.2 : ℂ) := Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact (contDiff_const.mul ((contDiff_const.mul h1).add (contDiff_const.mul h2))).cexp

theorem contDiff_mul_wave {X : ℝ → ℂ} (hX : ContDiff ℝ ∞ X) (a b : ℝ) :
    ContDiff ℝ ∞ fun p : Point => (X p.2.1 * wave a b p).re :=
  Complex.reCLM.contDiff.comp ((hX.comp (contDiff_fst.comp contDiff_snd)).mul (contDiff_wave a b))

theorem partialD_mul_wave {X : ℝ → ℂ} (hX : Differentiable ℝ X) (a b : ℝ) (j : Fin 3) (p : Point) :
    partialD j (fun p : Point => (X p.2.1 * wave a b p).re) p = (symbol a b X j p.2.1 * wave a b p).re := by
  have hy : HasFDerivAt (fun p : Point => p.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h1 := (hX p.2.1).hasDerivAt.hasFDerivAt.comp p hy
  have h := Complex.reCLM.hasFDerivAt.comp p (h1.mul (hasFDerivAt_wave a b p))
  rw [partialD, show (fun p : Point => (X p.2.1 * wave a b p).re) = Complex.reCLM ∘ ((X ∘ fun p : Point => p.2.1) * wave a b) from rfl,
    h.fderiv]
  fin_cases j <;> simp [axis, symbol] <;> ring

theorem continuous_symbol {X : ℝ → ℂ} (hX : ContDiff ℝ ∞ X) (a b : ℝ) (j : Fin 3) : Continuous (symbol a b X j) := by
  fin_cases j
  · exact continuous_const.mul hX.continuous
  · exact hX.continuous_deriv (by simp)
  · exact continuous_const.mul hX.continuous

theorem symbol_const_mul {X : ℝ → ℂ} (hX : Differentiable ℝ X) (a b : ℝ) (c : ℂ) (j : Fin 3) (y : ℝ) :
    symbol a b (fun y => c * X y) j y = c * symbol a b X j y := by
  fin_cases j
  · simp [symbol]; ring
  · simp [symbol, deriv_const_mul c (hX y)]
  · simp [symbol]; ring

theorem wave_add_x (hLx : Lx ≠ 0) (m : ℤ) (b : ℝ) (p : Point) :
    wave (2 * Real.pi * m / Lx) b (p + (Lx, 0, 0)) = wave (2 * Real.pi * m / Lx) b p := by
  unfold wave
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨m, ?_⟩
  have : (Lx : ℂ) ≠ 0 := by exact_mod_cast hLx
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  push_cast
  field_simp
  ring

theorem wave_add_z (hLz : Lz ≠ 0) (n : ℤ) (a : ℝ) (p : Point) :
    wave a (2 * Real.pi * n / Lz) (p + (0, 0, Lz)) = wave a (2 * Real.pi * n / Lz) p := by
  unfold wave
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  have : (Lz : ℂ) ≠ 0 := by exact_mod_cast hLz
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  push_cast
  field_simp
  ring

end ShearStability.Channel
