-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.WaveBasics

/-!
# A field with energy form zero satisfies the critical equation
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {F : ShearFlow} {k : ℝ × ℝ}

theorem ShearFlow.waveProduction_eq (F : ShearFlow) (f g : Lp CVec 2 F.domain.unitMeasure) :
    F.waveProduction f g = ∫ p, F.polarC (f p) (g p) p ∂F.domain.unitMeasure := rfl

theorem ShearFlow.waveProduction_conj (F : ShearFlow) (f g : Lp CVec 2 F.domain.unitMeasure) : conj (F.waveProduction f g) = F.waveProduction g f := by
  rw [F.waveProduction_eq, F.waveProduction_eq, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [ShearFlow.polarC, map_div₀, map_add, map_mul, map_sum, Complex.conj_conj, Complex.conj_ofReal, map_ofNat]
  ring

theorem ShearFlow.waveProduction_add_smul (hF : F.Admissible) (f g h : Lp CVec 2 F.domain.unitMeasure) (z : ℂ) :
    F.waveProduction (f + z • g) h = F.waveProduction f h + z * F.waveProduction g h := by
  obtain ⟨K, -, hT⟩ := F.exists_shear hF
  obtain ⟨T₁, -, h₁⟩ := hT f
  obtain ⟨T₂, -, h₂⟩ := hT g
  rw [F.waveProduction_eq, F.waveProduction_eq, F.waveProduction_eq, ← integral_const_mul, ← integral_add (h₁ h).1 ((h₂ h).1.const_mul z)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f (z • g), Lp.coeFn_smul z g] with p e₁ e₂
  rw [e₁, Pi.add_apply, e₂, Pi.smul_apply]
  simp only [ShearFlow.polarC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- The energy form of a field, polarized, as a form on the pairs. -/
noncomputable def pairForm (F : ShearFlow) (ν : ℝ) (f φ : WavePair F.domain) : ℂ := (ν : ℂ) * inner ℂ φ.snd f.snd + F.waveProduction f.fst φ.fst

theorem pairForm_conj (ν : ℝ) (f φ : WavePair F.domain) : conj (pairForm F ν f φ) = pairForm F ν φ f := by
  rw [pairForm, pairForm, map_add, map_mul, Complex.conj_ofReal, F.waveProduction_conj, inner_conj_symm]

theorem pairForm_add_smul (hF : F.Admissible) (ν : ℝ) (f g φ : WavePair F.domain) (z : ℂ) :
    pairForm F ν (f + z • g) φ = pairForm F ν f φ + z * pairForm F ν g φ := by
  have e₁ : (f + z • g).fst = f.fst + z • g.fst := rfl
  have e₂ : (f + z • g).snd = f.snd + z • g.snd := rfl
  rw [pairForm, e₁, e₂, ShearFlow.waveProduction_add_smul hF, inner_add_right, inner_smul_right, pairForm, pairForm]
  ring

theorem pairForm_self (hF : F.Admissible) (ν : ℝ) (f g : WavePair F.domain) (z : ℂ) :
    (pairForm F ν (f + z • g) (f + z • g)).re =
      (pairForm F ν f f).re + 2 * (conj z * pairForm F ν f g).re + ‖z‖ ^ 2 * (pairForm F ν g g).re := by
  have h₁ : ∀ a, pairForm F ν a (f + z • g) = pairForm F ν a f + conj z * pairForm F ν a g := fun a => by
    rw [← pairForm_conj, pairForm_add_smul hF, map_add, map_mul, pairForm_conj, pairForm_conj]
  have h₂ : (z * pairForm F ν g f).re = (conj z * pairForm F ν f g).re := by
    rw [← pairForm_conj ν f g, ← Complex.conj_re, map_mul, Complex.conj_conj]
  have h₃ : (z * (conj z * pairForm F ν g g)).re = ‖z‖ ^ 2 * (pairForm F ν g g).re := by
    rw [← mul_assoc, Complex.mul_conj, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
  rw [pairForm_add_smul hF, h₁, h₁, mul_add, Complex.add_re, Complex.add_re, Complex.add_re, h₂, h₃]
  ring

/-- On `V_k` the energy form at `ν^*` is nonnegative. -/
theorem pairForm_nonneg (hF : F.Admissible) (hk : F.domain.IsWavevector k) (hk0 : k ≠ 0) {f : WavePair F.domain} (hf : f ∈ spaceVk F.domain k) :
    0 ≤ (pairForm F F.supViscosity f f).re := by
  obtain ⟨w, G, hw, h₁, h₂⟩ := exists_isWeakWave_of_mem hf
  have h := waveEnergy_nonneg F hF hk hk0 hw
  rwa [waveEnergy_eq F hF _ h₁ h₂ h₁ h₂] at h

/-- If the energy form at `ν^*` vanishes at a field of `V_k`, the field satisfies the critical equation. -/
theorem pairForm_eq_zero (hF : F.Admissible) (hk : F.domain.IsWavevector k) (hk0 : k ≠ 0) {f φ : WavePair F.domain} (hf : f ∈ spaceVk F.domain k)
    (h0 : (pairForm F F.supViscosity f f).re = 0) (hφ : φ ∈ spaceVk F.domain k) : pairForm F F.supViscosity f φ = 0 := by
  set a := pairForm F F.supViscosity f φ with ha
  set q := (pairForm F F.supViscosity φ φ).re
  have hq : 0 ≤ q := pairForm_nonneg hF hk hk0 hφ
  have key : ∀ t : ℝ, 0 ≤ -(2 * t * ‖a‖ ^ 2) + t ^ 2 * ‖a‖ ^ 2 * q := fun t => by
    have h := pairForm_nonneg hF hk hk0 (Submodule.add_mem _ hf (Submodule.smul_mem _ (-(t : ℂ) * a) hφ))
    rw [pairForm_self hF, h0, ← ha] at h
    have e₁ : (conj (-(t : ℂ) * a) * a).re = -(t * ‖a‖ ^ 2) := by
      have : conj (-(t : ℂ) * a) * a = ((-(t * ‖a‖ ^ 2) : ℝ) : ℂ) := by
        rw [map_mul, map_neg, Complex.conj_ofReal, mul_assoc, mul_comm (conj a), Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      rw [this, Complex.ofReal_re]
    have e₂ : ‖-(t : ℂ) * a‖ ^ 2 = t ^ 2 * ‖a‖ ^ 2 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [e₁, e₂] at h
    linarith
  have h1 := key (1 / (q + 1))
  have hq1 : 0 < q + 1 := by linarith
  have h2 : -(2 * (1 / (q + 1)) * ‖a‖ ^ 2) + (1 / (q + 1)) ^ 2 * ‖a‖ ^ 2 * q = -(‖a‖ ^ 2 * (q + 2) / (q + 1) ^ 2) := by
    field_simp; ring
  rw [h2] at h1
  have h3 : ‖a‖ ^ 2 * (q + 2) / (q + 1) ^ 2 ≤ 0 := by linarith
  have h4 : ‖a‖ ^ 2 * (q + 2) ≤ 0 := by
    by_contra hcon
    exact absurd h3 (not_le.2 (div_pos (not_le.1 hcon) (by positivity)))
  have h5 : ‖a‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖a‖]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _)))

end ShearStability
