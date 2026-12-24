-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.ComponentSum
public import ShearStability.Periods.Average
public import ShearStability.Periods.Cut
public import ShearStability.Periods.NoNeutral
public import ShearStability.Periods.MeanFlow
public import ShearStability.Periods.NearWave
public import ShearStability.Periods.UnitForms

/-!
# The local test fields of Theorem 5
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-- The local test fields. `momentum` sees only the squares of the amplitudes, with a sign. `turning k` sees only the rate of change of the
amplitude at `k`. `amplitude k` sees the amplitude at `k`. -/
structure LocalTests (F : ShearFlow) (fam : CriticalFamily F) (L : ℝ) : Type where
  momentum : Point → CVec
  turning : ℝ × ℝ → Point → CVec
  amplitude : ℝ × ℝ → Point → CVec
  rate : ℝ
  rate_pos : 0 < rate
  momentum_test : IsLocalTest F.domain L momentum
  turning_test : ∀ k ∈ fam.KK, IsLocalTest F.domain L (turning k)
  amplitude_test : ∀ k ∈ fam.KK, IsLocalTest F.domain L (amplitude k)
  momentum_pair : ∀ k ∈ fam.KK, pairTest F.domain momentum (fam.field k) = 0
  momentum_lin : ∀ ν : ℝ, ∀ k ∈ fam.KK, linTest F ν momentum (fam.field k) (fam.grad k) = 0
  momentum_conv : ∀ a : ℝ × ℝ → ℂ, (convTest F.domain momentum (fun p => ∑ k ∈ fam.KK, a k • fam.field k p)
    (fun p => ∑ k ∈ fam.KK, a k • fam.field k p)).re ≤ -rate * ∑ k ∈ fam.KK, ‖a k‖ ^ 2
  turning_pair : ∀ k ∈ fam.KK, ∀ k' ∈ fam.KK, pairTest F.domain (turning k) (fam.field k') = 0
  turning_lin : ∀ k ∈ fam.KK, ∀ k' ∈ fam.KK,
    linTest F F.supViscosity (turning k) (fam.field k') (fam.grad k') = if k' = k then 1 else 0
  amplitude_pair : ∀ k ∈ fam.KK, ∀ k' ∈ fam.KK, pairTest F.domain (amplitude k) (fam.field k') = if k' = k then 1 else 0

/-- A local test field for a smaller window is one for a larger window. -/
theorem IsLocalTest.mono {C : Domain} {L L' : ℝ} {φ : Point → CVec} (h : IsLocalTest C L φ) (hL : L ≤ L') : IsLocalTest C L' φ :=
  ⟨h.smooth, h.divergence_eq_zero, h.zero_near_walls, h.zero_near_ends.imp fun _ hl => ⟨hl.1.trans_le hL, hl.2⟩⟩

theorem memLp_sum_smul {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure Point} (s : Finset ι) (a : ι → ℂ)
    (w : ι → Point → E) (h : ∀ k ∈ s, MemLp (w k) 2 μ) : MemLp (fun p => ∑ k ∈ s, a k • w k p) 2 μ := by
  refine memLp_finset_sum s fun k hk => ?_
  exact (h k hk).const_smul (a k)

/-- A quadratic expression without mixed terms. -/
theorem inner_sum_diag {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (s : Finset ι) (a : ι → ℂ) (W : ι → E) (T : E →L[ℂ] E)
    (h : ∀ k ∈ s, ∀ k' ∈ s, k' ≠ k → inner ℂ (W k') (T (W k)) = 0) :
    inner ℂ (∑ k ∈ s, a k • W k) (T (∑ k ∈ s, a k • W k)) = ∑ k ∈ s, ((‖a k‖ ^ 2 : ℝ) : ℂ) * inner ℂ (W k) (T (W k)) := by
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun k' hk' => ?_
  rw [inner_sum, Finset.sum_eq_single k']
  · rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  · intro k hk hne
    rw [map_smul, inner_smul_left, inner_smul_right, h k hk k' hk' hne.symm, mul_zero, mul_zero]
  · exact fun h => (h hk').elim

/-- A linear functional that is not a multiple of another one takes the value one at a zero of the other one. -/
theorem exists_zero_one {V : Type*} [AddCommGroup V] [Module ℂ V] (P Λ : V →ₗ[ℂ] ℂ) (h : ¬ ∃ z : ℂ, ∀ v, Λ v = z * P v) :
    ∃ v, P v = 0 ∧ Λ v = 1 := by
  by_contra hcon
  push Not at hcon
  have hker : ∀ v, P v = 0 → Λ v = 0 := by
    intro v hv
    by_contra hne
    exact hcon ((Λ v)⁻¹ • v) (by simp [hv]) (by simp [hne])
  apply h
  by_cases hP : ∃ v₀, P v₀ ≠ 0
  · obtain ⟨v₀, hv₀⟩ := hP
    refine ⟨Λ v₀ / P v₀, fun v => ?_⟩
    have h0 := hker (v - (P v / P v₀) • v₀) (by simp [hv₀])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
    rw [h0]; ring
  · push Not at hP
    exact ⟨0, fun v => by rw [hker v (hP v), zero_mul]⟩

variable {F : ShearFlow} (fam : CriticalFamily F)

namespace CriticalFamily

theorem isWavevector {k : ℝ × ℝ} (hk : k ∈ fam.KK) : F.domain.IsWavevector k := ((fam.mem_iff k).1 hk).1

theorem ne_zero {k : ℝ × ℝ} (hk : k ∈ fam.KK) : k ≠ 0 := ((fam.mem_iff k).1 hk).2.1

theorem memLp {k : ℝ × ℝ} (hk : k ∈ fam.KK) (L : ℝ) : MemLp (fam.field k) 2 (F.domain.windowMeasure L) ∧
    MemLp (fam.grad k) 2 (F.domain.windowMeasure L) := (fam.weak k hk).1 L

/-- The conjugate coefficients of the critical equation. -/
noncomputable def coVec (F : ShearFlow) (w : Point → CVec) (p : Point) : CVec :=
  WithLp.toLp 2 fun j => (conj (w p 0) * (partialD j F.base p : ℂ) + if j = 0 then ∑ l, conj (w p l) * (partialD l F.base p : ℂ) else 0) / 2

noncomputable def coMat (ν : ℝ) (G : Point → CMat) (p : Point) : CMat := WithLp.toLp 2 fun ji => ν * conj (G p ji)

theorem conj_energyDensity (F : ShearFlow) (ν : ℝ) (w : Point → CVec) (G : Point → CMat) (f : CVec) (H : CMat) (p : Point) :
    conj (ν * ∑ ji, G p ji * conj (H ji)
      + (w p 0 * ∑ j, conj (f j) * (partialD j F.base p : ℂ) + conj (f 0) * ∑ j, w p j * (partialD j F.base p : ℂ)) / 2) =
    ∑ i, f i * coVec F w p i + ∑ ji, H ji * coMat ν G p ji := by
  simp only [coVec, coMat, map_add, map_mul, map_sum, map_div₀, Complex.conj_ofReal, Complex.conj_conj, map_ofNat,
    Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
  ring

theorem memLp_conj_mul (hF : F.Admissible) {w : Point → CVec} (hw : MemLp w 2 (F.domain.windowMeasure 1)) (i j : Fin 3) :
    MemLp (fun p => conj (w p i) * (partialD j F.base p : ℂ)) 2 (F.domain.windowMeasure 1) := by
  obtain ⟨S, hS0, hS⟩ := F.exists_gradient_bound hF
  have hm : AEStronglyMeasurable (fun p => (partialD j F.base p : ℂ)) (F.domain.windowMeasure 1) :=
    (Complex.continuous_ofReal.comp_continuousOn ((F.continuousOn_partialD_base hF j).mono
      (F.domain.window_subset_region 1))).aestronglyMeasurable (F.domain.isOpen_window 1).measurableSet
  have hc : MemLp (fun p => conj (w p i)) 2 (F.domain.windowMeasure 1) := (memLp_conjVec hw).eval_piLp i
  refine hc.of_le_mul (c := S) (hc.aestronglyMeasurable.mul hm) ?_
  filter_upwards [ae_restrict_mem (F.domain.isOpen_window 1).measurableSet] with p hp
  rw [norm_mul, Complex.norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_right (hS p (F.domain.window_subset_region 1 hp) j) (norm_nonneg _)

theorem memLp_coVec (hF : F.Admissible) {w : Point → CVec} (hw : MemLp w 2 (F.domain.windowMeasure 1)) :
    MemLp (coVec F w) 2 (F.domain.windowMeasure 1) := by
  refine MemLp.of_eval_piLp fun j => ?_
  have h1 : MemLp (fun p => if j = 0 then ∑ l, conj (w p l) * (partialD l F.base p : ℂ) else 0) 2 (F.domain.windowMeasure 1) := by
    split_ifs
    · exact memLp_finset_sum _ fun l _ => memLp_conj_mul hF hw l l
    · exact MemLp.zero
  have h2 := ((memLp_conj_mul hF hw 0 j).add h1).const_mul (2 : ℂ)⁻¹
  refine h2.ae_eq (Eventually.of_forall fun p => ?_)
  simp only [coVec, Pi.add_apply]
  ring

theorem memLp_coMat (ν : ℝ) {G : Point → CMat} (hG : MemLp G 2 (F.domain.windowMeasure 1)) :
    MemLp (coMat ν G) 2 (F.domain.windowMeasure 1) := by
  refine MemLp.of_eval_piLp fun ji => ?_
  exact ((memLp_conjVec hG).eval_piLp ji).const_mul _

/-- A weak wave that satisfies the critical equation has energy form zero. -/
theorem energy_self_eq_zero (hF : F.Admissible) {k : ℝ × ℝ} (hk : k ∈ fam.KK) :
    waveEnergy F F.supViscosity (fam.field k) (fam.grad k) (fam.field k) (fam.grad k) = 0 := by
  have hm := fam.memLp hk 1
  have h := (fam.weak k hk).pairing_eq_zero (memLp_coVec hF hm.1) (memLp_coMat F.supViscosity hm.2) fun ψ hψ => by
    have h0 := congrArg (starRingEnd ℂ) (fam.critical k hk ψ hψ)
    rw [waveEnergy, ← integral_conj, map_zero] at h0
    simpa only [conj_energyDensity] using h0
  have h1 : conj (waveEnergy F F.supViscosity (fam.field k) (fam.grad k) (fam.field k) (fam.grad k)) = 0 := by
    rw [waveEnergy, ← integral_conj]
    simpa only [conj_energyDensity] using h
  simpa using h1

/-- The production of a critical field is minus its dissipation. -/
theorem production_eq (hF : F.Admissible) {k : ℝ × ℝ} (hk : k ∈ fam.KK) :
    ∫ p in F.domain.unitCell, (fam.field k p 0 * ∑ j, conj (fam.field k p j) * (partialD j F.base p : ℂ)).re =
      -F.supViscosity * ∫ p in F.domain.unitCell, ‖fam.grad k p‖ ^ 2 := by
  have hm := fam.memLp hk 1
  have h := congrArg Complex.re (fam.energy_self_eq_zero hF hk)
  have hint : Integrable (fun p => (F.supViscosity : ℂ) * ∑ ji, fam.grad k p ji * conj (fam.grad k p ji)
      + (fam.field k p 0 * ∑ j, conj (fam.field k p j) * (partialD j F.base p : ℂ)
        + conj (fam.field k p 0) * ∑ j, fam.field k p j * (partialD j F.base p : ℂ)) / 2) (volume.restrict F.domain.unitCell) := by
    have h1 := ((integrable_dot (memLp_unit hm.1) (memLp_unit (memLp_coVec hF hm.1))).add
      (integrable_dot (memLp_unit hm.2) (memLp_unit (memLp_coMat F.supViscosity hm.2))))
    have h2 := (Complex.conjCLE.toContinuousLinearMap).integrable_comp h1
    refine h2.congr (Eventually.of_forall fun p => ?_)
    change (starRingEnd ℂ) (_ + _) = _
    rw [← conj_energyDensity, Complex.conj_conj]
  have hre := integral_re (𝕜 := ℂ) hint
  simp only [RCLike.re_eq_complex_re] at hre
  rw [waveEnergy, ← hre, Complex.zero_re] at h
  have hg : Integrable (fun p => ‖fam.grad k p‖ ^ 2) (volume.restrict F.domain.unitCell) := (memLp_unit hm.2).integrable_norm_pow (by norm_num)
  have e : ∀ p, ((F.supViscosity : ℂ) * ∑ ji, fam.grad k p ji * conj (fam.grad k p ji)
      + (fam.field k p 0 * ∑ j, conj (fam.field k p j) * (partialD j F.base p : ℂ)
        + conj (fam.field k p 0) * ∑ j, fam.field k p j * (partialD j F.base p : ℂ)) / 2).re =
      F.supViscosity * ‖fam.grad k p‖ ^ 2 + (fam.field k p 0 * ∑ j, conj (fam.field k p j) * (partialD j F.base p : ℂ)).re := by
    intro p
    have e1 : ∑ ji, fam.grad k p ji * conj (fam.grad k p ji) = ((‖fam.grad k p‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      exact Finset.sum_congr rfl fun ji _ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have e2 : conj (fam.field k p 0) * ∑ j, fam.field k p j * (partialD j F.base p : ℂ) =
        conj (fam.field k p 0 * ∑ j, conj (fam.field k p j) * (partialD j F.base p : ℂ)) := by
      simp only [map_mul, map_sum, Complex.conj_conj, Complex.conj_ofReal]
    rw [e1, e2, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.add_conj]
    congr 1
    have : ((2 * (fam.field k p 0 * ∑ j, conj (fam.field k p j) * (partialD j F.base p : ℂ)).re : ℝ) : ℂ) / 2 =
        (((fam.field k p 0 * ∑ j, conj (fam.field k p j) * (partialD j F.base p : ℂ)).re : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have hint2 : Integrable (fun p => (fam.field k p 0 * ∑ j, conj (fam.field k p j) * (partialD j F.base p : ℂ)).re)
      (volume.restrict F.domain.unitCell) := by
    refine (hint.re.sub (hg.const_mul F.supViscosity)).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, RCLike.re_eq_complex_re, e]
    ring
  simp only [e] at h
  rw [integral_add (hg.const_mul _) hint2, integral_const_mul] at h
  linarith

/-- The dissipation of a critical field over the cross-section is positive. -/
theorem dissipation_pos (hF : F.Admissible) {k : ℝ × ℝ} (hk : k ∈ fam.KK) : 0 < ∫ p in F.domain.unitCell, ‖fam.grad k p‖ ^ 2 := by
  refine lt_of_le_of_ne (integral_nonneg fun p => by positivity) fun h0 => fam.nonzero k hk 1 one_pos ?_
  obtain ⟨-, ψ, hψ, hlim⟩ := fam.weak k hk
  have h1 := ((fam.weak k hk).norm_sq_winOf (one_pos)).2
  rw [← h0, mul_zero] at h1
  have h2 : ‖(winOf F.domain 1 (fam.field k) (fam.grad k)).snd‖ = 0 := by simpa using h1
  have h3 : ‖(winOf F.domain 1 (fam.field k) (fam.grad k)).fst‖ ≤ 2 * ‖(winOf F.domain 1 (fam.field k) (fam.grad k)).snd‖ :=
    le_of_tendsto_of_tendsto (((WithLp.fstL 2 ℂ _ _).continuous.norm.tendsto _).comp (hlim 1))
      ((((WithLp.sndL 2 ℂ _ _).continuous.norm.const_mul 2).tendsto _).comp (hlim 1))
      (Eventually.of_forall fun n => (hψ n).norm_winOf_le 1)
  rw [h2, mul_zero] at h3
  have h4 := norm_eq_zero.1 (le_antisymm h3 (norm_nonneg _))
  have h5 := norm_eq_zero.1 h2
  exact (WithLp.ofLp_injective 2) (Prod.ext h4 h5)

end CriticalFamily

/-- A test field that sees the amplitude at `k`. -/
theorem exists_amplitude_wave {k : ℝ × ℝ} (hk : k ∈ fam.KK) (hF : F.Admissible) :
    ∃ χ, IsWaveField F.domain (-k) χ ∧ unitPair F.domain (fam.field k) χ = 1 := by
  by_contra hcon
  push Not at hcon
  have hz : ∀ χ, IsWaveField F.domain (-k) χ → unitPair F.domain (fam.field k) χ = 0 := by
    intro χ hχ
    by_contra hne
    exact hcon _ (hχ.smul (unitPair F.domain (fam.field k) χ)⁻¹) (by rw [unitPair_smul, inv_mul_cancel₀ hne])
  have hm := fam.memLp hk 1
  have h := (fam.weak k hk).pairing_eq_zero (memLp_conjVec hm.1) (b := 0) MemLp.zero fun ψ hψ => by
    have h0 := congrArg (starRingEnd ℂ) (hz _ hψ.conj)
    rw [unitPair, ← integral_conj, map_zero] at h0
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_)) h0
    simp [mul_comm]
  have h1 : ∫ p in F.domain.unitCell, ‖fam.field k p‖ ^ 2 = 0 := by
    have e : ∀ p, (∑ i, fam.field k p i * (WithLp.toLp 2 fun i => conj (fam.field k p i) : CVec) i
        + ∑ ji, fam.grad k p ji * (0 : Point → CMat) p ji) = ((‖fam.field k p‖ ^ 2 : ℝ) : ℂ) := by
      intro p
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      simp only [Pi.zero_apply, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    simp only [e] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  have h2 : ∀ᵐ p ∂volume.restrict F.domain.unitCell, fam.field k p = 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun p => by positivity) ((memLp_unit hm.1).integrable_norm_pow (by norm_num))).1 h1
    filter_upwards [this] with p hp
    simpa using hp
  have h3 := fam.production_eq hF hk
  have h4 : ∫ p in F.domain.unitCell, (fam.field k p 0 * ∑ j, conj (fam.field k p j) * (partialD j F.base p : ℂ)).re = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [h2] with p hp
    simp [hp]
  rw [h4] at h3
  have h5 := fam.dissipation_pos hF hk
  have h6 := supViscosity_pos F hF
  nlinarith [mul_pos h6 h5]

/-- A test field that sees only the rate of change of the amplitude at `k`. -/
theorem exists_turning_wave (hF : F.Admissible) (hwall : F.ShearAtWall) (htilt : F.TiltNonzero) {k : ℝ × ℝ} (hk : k ∈ fam.KK) :
    ∃ χ, IsWaveField F.domain (-k) χ ∧ unitPair F.domain (fam.field k) χ = 0 ∧
      unitLin F F.supViscosity (fam.field k) (fam.grad k) χ = 1 := by
  have hm := fam.memLp hk 1
  let P : waveSubmodule F.domain (-k) →ₗ[ℂ] ℂ :=
    { toFun := fun χ => unitPair F.domain (fam.field k) χ
      map_add' := fun χ χ' => unitPair_add hm.1 χ.2 χ'.2
      map_smul' := fun c χ => unitPair_smul c _ }
  let Λ : waveSubmodule F.domain (-k) →ₗ[ℂ] ℂ :=
    { toFun := fun χ => unitLin F F.supViscosity (fam.field k) (fam.grad k) χ
      map_add' := fun χ χ' => unitLin_add hF _ hm.1 hm.2 (IsWaveField.smooth χ.2) (IsWaveField.smooth χ'.2)
      map_smul' := fun c χ => unitLin_smul _ c (IsWaveField.smooth χ.2) }
  obtain ⟨χ, h1, h2⟩ := exists_zero_one P Λ fun ⟨z, hz⟩ => fam.nonzero k hk 1 one_pos
    (eq_zero_of_neutral_wave F hF hwall htilt (fam.isWavevector hk) (supViscosity_pos F hF) (z := z) (fam.weak k hk)
      (fam.critical k hk) (fun χ hχ => hz ⟨χ, hχ⟩) 1)
  exact ⟨χ, χ.2, h1, h2⟩

/-- A local test field that sees one critical wavevector only, through a given field. -/
theorem exists_local_single {k : ℝ × ℝ} (hk : k ∈ fam.KK) {χ : Point → CVec} (hχ : IsWaveField F.domain (-k) χ) :
    ∃ L > 0, ∃ φ, IsLocalTest F.domain L φ ∧ average F.domain (-k) φ = χ ∧ ∀ k' ∈ fam.KK, k' ≠ k → average F.domain (-k') φ = 0 := by
  classical
  obtain ⟨L₀, -, φ₀, hφ₀, h₀⟩ := exists_local_of_wave (fam.isWavevector hk).neg (neg_ne_zero.2 (fam.ne_zero hk)) hχ
  obtain ⟨L, hL, φ, hφ, h1, h2⟩ := exists_kill hφ₀ (fam.isWavevector hk).neg (fam.KK.image fun k' => -k') (by
    intro q hq
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hq
    exact (fam.isWavevector hk').neg)
  exact ⟨L, hL, φ, hφ, h1.trans h₀, fun k' hk' hne =>
    h2 _ (Finset.mem_image_of_mem _ hk') fun h => hne (neg_injective h)⟩

/-- The local momentum. -/
theorem exists_momentum (hF : F.Admissible) : ∃ L > 0, ∃ φ, IsLocalTest F.domain L φ ∧ ∃ rate > 0,
    (∀ k ∈ fam.KK, average F.domain (-k) φ = 0) ∧ (∀ k ∈ fam.KK, ∀ k' ∈ fam.KK, k' ≠ k → average F.domain (k' - k) φ = 0) ∧
      ∀ k ∈ fam.KK, (convTest F.domain φ (fam.field k) (fam.field k)).re ≤ -rate := by
  classical
  have hν := supViscosity_pos F hF
  obtain ⟨g, hg, hg12, hflux, hest⟩ := exists_mean_flow F hF (half_pos hν)
  obtain ⟨L₀, -, φ₀, hφ₀, h₀⟩ := exists_local_of_meanFlow hg hg12 hflux
  have h0wave : F.domain.IsWavevector 0 := fun _ => ⟨0, by simp⟩
  obtain ⟨L, hL, φ, hφ, h1, h2⟩ := exists_kill hφ₀ h0wave
    ((fam.KK.image fun k => -k) ∪ (fam.KK ×ˢ fam.KK).image fun x => x.2 - x.1) (by
      intro q hq
      rcases Finset.mem_union.1 hq with hq | hq
      · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hq
        exact (fam.isWavevector hk').neg
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
        exact (fam.isWavevector (Finset.mem_product.1 hx).2).sub (fam.isWavevector (Finset.mem_product.1 hx).1))
  obtain ⟨rate, hrate, hle⟩ : ∃ rate > 0, ∀ k ∈ fam.KK, rate ≤ F.supViscosity / 2 * ∫ p in F.domain.unitCell, ‖fam.grad k p‖ ^ 2 := by
    rcases fam.KK.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨k₀, hk₀, hmin⟩ := fam.KK.exists_min_image (fun k => F.supViscosity / 2 * ∫ p in F.domain.unitCell, ‖fam.grad k p‖ ^ 2) hne
      exact ⟨_, mul_pos (half_pos hν) (fam.dissipation_pos hF hk₀), hmin⟩
  refine ⟨L, hL, φ, hφ, rate, hrate, fun k hk => ?_, fun k hk k' hk' hne => ?_, fun k hk => ?_⟩
  · exact h2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)) (neg_ne_zero.2 (fam.ne_zero hk))
  · exact h2 _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(k, k'), Finset.mem_product.2 ⟨hk, hk'⟩, rfl⟩)) (sub_ne_zero.2 hne)
  · have hw := fam.weak k hk
    rw [convTest_eq hφ (fam.isWavevector hk) (fam.isWavevector hk) hw hw, sub_self, h1, h₀]
    have h3 := (abs_le.1 (hest k (fam.isWavevector hk) _ _ hw)).2
    rw [fam.production_eq hF hk] at h3
    have h4 := hle k hk
    linarith

theorem exists_localTests (F : ShearFlow) (hF : F.Admissible) (hwall : F.ShearAtWall) (htilt : F.TiltNonzero) (fam : CriticalFamily F) :
    ∃ L > 0, Nonempty (LocalTests F fam L) := by
  classical
  choose! χt hχt hχt0 hχt1 using fun k (hk : k ∈ fam.KK) => exists_turning_wave fam hF hwall htilt hk
  choose! χa hχa hχa1 using fun k (hk : k ∈ fam.KK) => exists_amplitude_wave fam hk hF
  choose! Lt hLt φt hφt ht1 ht2 using fun k (hk : k ∈ fam.KK) => exists_local_single fam hk (hχt k hk)
  choose! La hLa φa hφa ha1 ha2 using fun k (hk : k ∈ fam.KK) => exists_local_single fam hk (hχa k hk)
  obtain ⟨Lm, hLm, φm, hφm, rate, hrate, hm1, hm2, hm3⟩ := exists_momentum fam hF
  set L := Lm + ∑ k ∈ fam.KK, (|Lt k| + |La k|) with hL
  have hsum : ∀ k ∈ fam.KK, |Lt k| + |La k| ≤ ∑ k ∈ fam.KK, (|Lt k| + |La k|) := fun k hk =>
    Finset.single_le_sum (f := fun k => |Lt k| + |La k|) (fun _ _ => by positivity) hk
  have hsum0 : 0 ≤ ∑ k ∈ fam.KK, (|Lt k| + |La k|) := Finset.sum_nonneg fun _ _ => by positivity
  have hLt' : ∀ k ∈ fam.KK, Lt k ≤ L := fun k hk => by
    have := hsum k hk; have := le_abs_self (Lt k); have := abs_nonneg (La k); linarith
  have hLa' : ∀ k ∈ fam.KK, La k ≤ L := fun k hk => by
    have := hsum k hk; have := le_abs_self (La k); have := abs_nonneg (Lt k); linarith
  have hLm' : Lm ≤ L := by linarith
  have hmom := hφm.mono hLm'
  refine ⟨L, by positivity, ⟨{
    momentum := φm
    turning := φt
    amplitude := φa
    rate := rate
    rate_pos := hrate
    momentum_test := hmom
    turning_test := fun k hk => (hφt k hk).mono (hLt' k hk)
    amplitude_test := fun k hk => (hφa k hk).mono (hLa' k hk)
    momentum_pair := fun k hk => by
      rw [pairTest_eq hφm (fam.isWavevector hk) (fam.weak k hk), hm1 k hk, unitPair_zero]
    momentum_lin := fun ν k hk => by
      rw [linTest_eq F hF ν hφm (fam.isWavevector hk) (fam.weak k hk), hm1 k hk, unitLin_zero]
    momentum_conv := fun a => ?_
    turning_pair := fun k hk k' hk' => ?_
    turning_lin := fun k hk k' hk' => ?_
    amplitude_pair := fun k hk k' hk' => ?_ }⟩⟩
  · obtain ⟨T, hT⟩ := hmom.exists_convForm
    have hmem := fun k (hk : k ∈ fam.KK) => fam.memLp hk L
    have hs1 : MemLp (fun p => ∑ k ∈ fam.KK, a k • fam.field k p) 2 (F.domain.windowMeasure L) :=
      memLp_sum_smul _ _ _ fun k hk => (hmem k hk).1
    have hs2 : MemLp (fun p => ∑ k ∈ fam.KK, a k • fam.grad k p) 2 (F.domain.windowMeasure L) :=
      memLp_sum_smul _ _ _ fun k hk => (hmem k hk).2
    have hsum' := inner_sum_diag fam.KK a (fun k => winOf F.domain L (fam.field k) (fam.grad k)) T fun k hk k' hk' hne => by
      rw [← hT _ _ _ _ (hmem k hk).1 (hmem k hk).2 (hmem k' hk').1 (hmem k' hk').2,
        convTest_eq hφm (fam.isWavevector hk) (fam.isWavevector hk') (fam.weak k hk) (fam.weak k' hk'), hm2 k hk k' hk' hne, unitConv_zero]
    rw [hT _ _ _ _ hs1 hs2 hs1 hs2, winOf_sum _ _ _ _ (fun k hk => (hmem k hk).1) fun k hk => (hmem k hk).2, hsum', Complex.re_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Complex.re_ofReal_mul, ← hT _ _ _ _ (hmem k hk).1 (hmem k hk).2 (hmem k hk).1 (hmem k hk).2]
    nlinarith [hm3 k hk, sq_nonneg ‖a k‖]
  · rw [pairTest_eq (hφt k hk) (fam.isWavevector hk') (fam.weak k' hk')]
    by_cases h : k' = k
    · subst h; rw [ht1 k' hk, hχt0 k' hk]
    · rw [ht2 k hk k' hk' h, unitPair_zero]
  · rw [linTest_eq F hF _ (hφt k hk) (fam.isWavevector hk') (fam.weak k' hk')]
    by_cases h : k' = k
    · subst h; rw [ht1 k' hk, hχt1 k' hk, if_pos rfl]
    · rw [ht2 k hk k' hk' h, unitLin_zero, if_neg h]
  · rw [pairTest_eq (hφa k hk) (fam.isWavevector hk') (fam.weak k' hk')]
    by_cases h : k' = k
    · subst h; rw [ha1 k' hk, hχa1 k' hk, if_pos rfl]
    · rw [ha2 k hk k' hk' h, unitPair_zero, if_neg h]

end ShearStability
