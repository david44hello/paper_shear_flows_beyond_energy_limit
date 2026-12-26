-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.AverageCovariant

/-!
# Local test fields see a field with one wavevector only through one component
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C : Domain} {k k' : ℝ × ℝ} {L : ℝ} {φ : Point → CVec} {w w' : Point → CVec} {G G' : Point → CMat}

/-- The component of a local test field with the wavevector `k` is a field with this wavevector. -/
theorem isWaveField_average (hφ : IsLocalTest C L φ) (hk : C.IsWavevector k) : IsWaveField C k (average C k φ) where
  smooth := Avg.contDiff_average hφ
  wavevector := hasWavevector_iff.2 (Avg.seen_average hφ hk)
  divergence_eq_zero p := by
    have hi : ∀ j ∈ Finset.univ, IntegrableOn (fun h => conj (phaseOf k h) * C.seenMat h (gradientC φ) p (j, j)) C.allPlaces := fun j _ =>
      Avg.integrableOn_places (R := L + Avg.size p) ((Avg.continuous_matPart hφ (j, j)).comp (by fun_prop : Continuous fun h : ℝ × ℝ => (p, h)))
        fun h hh => by rw [Avg.seenMat_far hφ (Avg.size_le p) hh, PiLp.zero_apply, mul_zero]
    simp only [Avg.gradientC_average_apply hφ]
    rw [← Finset.mul_sum, ← integral_finsetSum _ hi]
    simp only [← Finset.mul_sum, Domain.seenMat, Avg.trace_turnMat, hφ.divergence_eq_zero, mul_zero, integral_zero]
  zero_near_walls := by
    obtain ⟨ρ, hρ, hz⟩ := hφ.zero_near_walls
    refine ⟨ρ, hρ, fun p hp => ?_⟩
    have h₀ : ∀ h, C.seen h φ p = 0 := fun h => by
      rw [Domain.seen, hz _ (by rwa [C.height_move]), Avg.turn_zero]
    simp only [average, h₀, smul_zero, integral_zero]

theorem pairTest_eq (hφ : IsLocalTest C L φ) (hk : C.IsWavevector k) (hw : IsWeakWave C k w G) :
    pairTest C φ w = unitPair C w (average C (-k) φ) := by
  have h := Avg.integral_pairing (k := -k) (α := w) (β := 0) hφ (fun R i => Avg.integrable_component (μ := C.windowMeasure R) (hw.1 R).1 i)
    (fun R ji => integrable_zero _ _ _) (fun h => ?_) (fun h => ?_)
  · simp only [Avg.pairing, Pi.zero_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h
    exact h
  · filter_upwards [hw.seen_ae h] with p hp
    rw [hp.1, Avg.conj_phaseOf, neg_neg]
  · exact Eventually.of_forall fun p => by simp only [Domain.seenMat, Pi.zero_apply, Avg.turnMat_zero, smul_zero]

theorem linTest_eq (F : ShearFlow) (hF : F.Admissible) (ν : ℝ) (hφ : IsLocalTest F.domain L φ) (hk : F.domain.IsWavevector k)
    (hw : IsWeakWave F.domain k w G) : linTest F ν φ w G = unitLin F ν w G (average F.domain (-k) φ) := by
  have h := Avg.integral_pairing (k := -k) (α := fun p => Avg.linCoeff F (w p) (G p) p) (β := fun p => -(ν : ℂ) • G p) hφ
    (fun R => Avg.integrableOn_linCoeff F hF (hw.1 R).1 (hw.1 R).2)
    (fun R ji => (Avg.integrable_component (hw.1 R).2 ji).const_mul _) (fun h => ?_) (fun h => ?_)
  · simp only [linTest, unitLin, Avg.linDensity_eq_pairing]
    exact h
  · filter_upwards [hw.seen_ae h, ae_restrict_mem F.domain.isOpen_region.measurableSet] with p hp hreg
    have h₁ : F.domain.turn (-h) (w (F.domain.move h p)) = phaseOf k h • w p := hp.1
    have h₂ : F.domain.turnMat (-h) (G (F.domain.move h p)) = phaseOf k h • G p := hp.2
    rw [Domain.seen, Avg.turn_linCoeff F hF h _ _ hreg, h₁, h₂, Avg.linCoeff_smul, Avg.conj_phaseOf, neg_neg]
  · filter_upwards [hw.seen_ae h] with p hp
    have h₂ : F.domain.turnMat (-h) (G (F.domain.move h p)) = phaseOf k h • G p := hp.2
    rw [Domain.seenMat, Avg.turnMat_smul, h₂, Avg.conj_phaseOf, neg_neg, smul_comm]

theorem convTest_eq (hφ : IsLocalTest C L φ) (hk : C.IsWavevector k) (hk' : C.IsWavevector k') (hw : IsWeakWave C k w G)
    (hw' : IsWeakWave C k' w' G') : convTest C φ w w' = unitConv C (average C (k' - k) φ) w w' := by
  have h := Avg.integral_pairing (k := k' - k) (α := 0) (β := fun p => Avg.tensor (w p) (w' p)) hφ
    (fun R i => integrable_zero _ _ _) (fun R ji => ?_) (fun h => ?_) (fun h => ?_)
  · have h₀ : ∀ (p : Point) (g : CVec) (H : CMat), Avg.pairing ((0 : Point → CVec) p) (Avg.tensor (w p) (w' p)) g H
        = ∑ l, ∑ i, w p i * conj (w' p l) * H (l, i) := fun p g H => by
      simp only [Avg.pairing, Pi.zero_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Fintype.sum_prod_type]
      rfl
    simp only [h₀] at h
    exact h
  · have h₁ := Avg.memLp_component (hw.1 R).1 ji.2
    have h₂ := Avg.memLp_component (hw'.1 R).1 ji.1
    have h₃ : MemLp (fun p => conj (w' p ji.1)) 2 (C.windowMeasure R) :=
      h₂.of_le (Complex.continuous_conj.comp_aestronglyMeasurable h₂.aestronglyMeasurable) (Eventually.of_forall fun p => by simp)
    exact h₁.integrable_mul h₃
  · exact Eventually.of_forall fun p => by simp only [Domain.seen, Pi.zero_apply, Avg.turn_zero, smul_zero]
  · filter_upwards [hw.seen_ae h, hw'.seen_ae h] with p hp hp'
    have h₁ : C.turn (-h) (w (C.move h p)) = phaseOf k h • w p := hp.1
    have h₂ : C.turn (-h) (w' (C.move h p)) = phaseOf k' h • w' p := hp'.1
    rw [Domain.seenMat, Avg.turnMat_tensor, h₁, h₂, Avg.conj_phaseOf, neg_sub, sub_eq_add_neg, Avg.phaseOf_add_left, ← Avg.conj_phaseOf]
    ext ⟨j, i⟩
    simp only [Avg.tensor, PiLp.smul_apply, smul_eq_mul, map_mul]
    ring

/-- Finitely many components of a local test field can be removed, and one of them is kept. -/
theorem exists_kill (hφ : IsLocalTest C L φ) {κ : ℝ × ℝ} (hκ : C.IsWavevector κ) (S : Finset (ℝ × ℝ))
    (hS : ∀ q ∈ S, C.IsWavevector q) :
    ∃ L' > 0, ∃ φ', IsLocalTest C L' φ' ∧ average C κ φ' = average C κ φ ∧ ∀ q ∈ S, q ≠ κ → average C q φ' = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨max L 1, by positivity, φ, Avg.isLocalTest_mono hφ (le_max_left _ _), rfl, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  | insert q S _ ih =>
    obtain ⟨L₁, hL₁, φ₁, hφ₁, hκ₁, hS₁⟩ := ih fun q' hq' => hS q' (Finset.mem_insert_of_mem hq')
    by_cases hq : q = κ
    · refine ⟨L₁, hL₁, φ₁, hφ₁, hκ₁, fun q' hq' hne => hS₁ q' ?_ hne⟩
      exact (Finset.mem_insert.1 hq').resolve_left fun h => hne (h.trans hq)
    · obtain ⟨L₂, hL₂, φ₂, hφ₂, t, htκ, htq, ht⟩ := Avg.exists_kill_one hφ₁ hq
      refine ⟨L₂, hL₁.trans_le hL₂, φ₂, hφ₂, by rw [ht κ hκ, htκ, one_smul, hκ₁], fun q' hq' hne => ?_⟩
      rw [ht q' (hS q' hq')]
      rcases Finset.mem_insert.1 hq' with rfl | h
      · rw [htq, zero_smul]
      · rw [hS₁ q' h hne, smul_zero]

end ShearStability
