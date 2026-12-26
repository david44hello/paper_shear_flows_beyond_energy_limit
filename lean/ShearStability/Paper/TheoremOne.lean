-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.Main
public import ShearStability.Concrete.Solutions

/-!
# Theorem 1 and the energy method for the flows of the paper
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology

/-! ## From viscosities to Reynolds numbers -/

/-- The largest `R` such that `P (1 / R')` holds for all `0 < R' < R`. -/
noncomputable def limitOf (P : ℝ → Prop) : EReal :=
  sSup {R : EReal | ∀ R' : ℝ, 0 < R' → (R' : EReal) < R → P (1 / R')}

theorem globalLimit_eq (F : ShearFlow) : F.globalLimit = limitOf F.GloballyStable := rfl

theorem linearLimit_eq (F : ShearFlow) : F.linearLimit = limitOf fun ν => ∀ z ∈ F.linearSpectrum ν, z.re < 0 := rfl

theorem le_limitOf {P : ℝ → Prop} {ν₀ : ℝ} (hν₀ : 0 < ν₀) (h : ∀ ν, ν₀ < ν → P ν) :
    ((1 / ν₀ : ℝ) : EReal) ≤ limitOf P := by
  refine le_sSup fun R' hR' hlt => h _ ?_
  have hlt' : R' < 1 / ν₀ := EReal.coe_lt_coe_iff.1 hlt
  exact (lt_one_div hR' hν₀).1 hlt'

theorem lt_limitOf {P : ℝ → Prop} {ν₀ δ : ℝ} (hδ : 0 < δ) (hδν : δ < ν₀) (h : ∀ ν, ν₀ - δ < ν → P ν) :
    ((1 / ν₀ : ℝ) : EReal) < limitOf P := by
  refine lt_of_lt_of_le ?_ (le_limitOf (sub_pos.2 hδν) h)
  exact EReal.coe_lt_coe_iff.2 (one_div_lt_one_div_of_lt (sub_pos.2 hδν) (sub_lt_self _ hδ))

/-- If `P` fails at viscosities as close as one likes to `ν₀`, from below or at `ν₀`, the limit is at most `1 / ν₀`. -/
theorem limitOf_le {P : ℝ → Prop} {ν₀ : ℝ} (hν₀ : 0 < ν₀) (h : ∀ ν₁ < ν₀, ∃ ν, 0 < ν ∧ ν₁ < ν ∧ ν ≤ ν₀ ∧ ¬ P ν) :
    limitOf P ≤ ((1 / ν₀ : ℝ) : EReal) := by
  refine sSup_le fun R hR => le_of_not_gt fun hlt => ?_
  obtain ⟨r, hr₀, hrR⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hr : 1 / ν₀ < r := EReal.coe_lt_coe_iff.1 hr₀
  have hrpos : 0 < r := (one_div_pos.2 hν₀).trans hr
  obtain ⟨ν, hν, hν₁, -, hP⟩ := h (1 / r) ((one_div_lt hν₀ hrpos).1 hr)
  refine hP ?_
  have hlt' : 1 / ν < r := (one_div_lt hrpos hν).1 hν₁
  have hh := hR (1 / ν) (one_div_pos.2 hν) ((EReal.coe_lt_coe_iff.2 hlt').trans hrR)
  rwa [one_div_one_div] at hh

/-! ## The theorems of Section 3 for a flow -/

namespace ShearFlow

variable (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic)

theorem system_linearlyStable (ν : ℝ) :
    (F.system hF hper).LinearlyStable ν ↔ ∀ z ∈ F.linearSpectrum ν, z.re < 0 := by
  refine forall_congr' fun z => ?_
  rw [system_isRegular]
  rfl

include hF hper

theorem criticalViscosity_pos : 0 < F.criticalViscosity := by
  rw [← F.system_nuE hF hper]
  exact (F.system hF hper).nuE_pos

theorem stable_above {ν : ℝ} (hν : F.criticalViscosity < ν) :
    F.GloballyStable ν ∧ ∀ z ∈ F.linearSpectrum ν, z.re < 0 := by
  rw [← F.system_nuE hF hper] at hν
  have h := (F.system hF hper).stable_above hν
  exact ⟨(system_stable hF hper).1 h.1, (F.system_linearlyStable hF hper ν).1 h.2⟩

theorem energyLimit_le_globalLimit : (F.energyLimit : EReal) ≤ F.globalLimit :=
  le_limitOf (F.criticalViscosity_pos hF hper) fun _ hν => (F.stable_above hF hper hν).1

theorem energyLimit_le_linearLimit : (F.energyLimit : EReal) ≤ F.linearLimit :=
  le_limitOf (F.criticalViscosity_pos hF hper) fun _ hν => (F.stable_above hF hper hν).2

theorem linearLimit_le (h : F.HasCriticalEigenvector) : F.linearLimit ≤ F.energyLimit := by
  rw [linearLimit_eq]
  refine limitOf_le (F.criticalViscosity_pos hF hper) fun ν₁ hν₁ =>
    ⟨F.criticalViscosity, F.criticalViscosity_pos hF hper, hν₁, le_rfl, ?_⟩
  have hnot := (F.system hF hper).not_linearlyStable ((F.system_hasNeutral hF hper).2 h)
  rwa [system_nuE, system_linearlyStable] at hnot

theorem globalLimit_le (h : F.HasCriticalEigenvector) (existence : ∀ ν > 0, F.LerayHopfExistence ν) :
    F.globalLimit ≤ F.energyLimit := by
  have hpos := F.criticalViscosity_pos hF hper
  obtain ⟨δ, hδ, hun⟩ := (F.system hF hper).unstable_below ((F.system_hasNeutral hF hper).2 h)
    fun ν hν u₀ => system_existence hF hper (existence ν hν) u₀
  rw [system_nuE] at hun
  refine limitOf_le hpos fun ν₁ hν₁ => ?_
  obtain ⟨ν, hlow, hhigh⟩ := exists_between (max_lt (max_lt hν₁ hpos) (sub_lt_self F.criticalViscosity hδ))
  have h₁ : ν₁ < ν := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hlow
  have h₂ : 0 < ν := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hlow
  have h₃ : F.criticalViscosity - δ < ν := (le_max_right _ _).trans_lt hlow
  exact ⟨ν, h₂, h₁, hhigh.le, fun hstable => hun ν h₂ h₃ hhigh ((system_stable hF hper).2 hstable)⟩

end ShearFlow

/-- The part of Theorem 1 that needs no input: if `K` contains no eigenvector of `A`, the flow is globally stable beyond
the energy limit. -/
theorem thm_iff_beyond_proof (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic)
    (h : ¬ F.HasCriticalEigenvector) :
    (F.energyLimit : EReal) < F.globalLimit ∧ (F.energyLimit : EReal) < F.linearLimit := by
  obtain ⟨δ, hδ, hδν, hst⟩ := (F.system hF hper).stable_beyond fun hn => h ((F.system_hasNeutral hF hper).1 hn)
  rw [F.system_nuE hF hper] at hδν hst
  exact ⟨lt_limitOf hδ hδν fun ν hν => (ShearFlow.system_stable hF hper).1 (hst ν hν).1,
    lt_limitOf hδ hδν fun ν hν => (F.system_linearlyStable hF hper ν).1 (hst ν hν).2⟩

/-- **Theorem 1.** For every flow of Section 2 in a periodic channel or pipe: `R_G = R_E` if and only if `R_L = R_E`, and
`R_L = R_E` if and only if `K` contains an eigenvector of `A`. The existence of Leray-Hopf solutions is an input. It is
needed only to show that a solution leaves the laminar state. -/
theorem thm_iff_proof (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic)
    (existence : ∀ ν > 0, F.LerayHopfExistence ν) :
    (F.globalLimit = F.energyLimit ↔ F.linearLimit = F.energyLimit) ∧
      (F.linearLimit = F.energyLimit ↔ F.HasCriticalEigenvector) := by
  by_cases h : F.HasCriticalEigenvector
  · have hG := le_antisymm (F.globalLimit_le hF hper h existence) (F.energyLimit_le_globalLimit hF hper)
    have hL := le_antisymm (F.linearLimit_le hF hper h) (F.energyLimit_le_linearLimit hF hper)
    exact ⟨iff_of_true hG hL, iff_of_true hL h⟩
  · obtain ⟨hG, hL⟩ := thm_iff_beyond_proof F hF hper h
    exact ⟨iff_of_false hG.ne' hL.ne', iff_of_false hL.ne' h⟩

/-- The energy method (Section 2): `ν_E` is positive and attained, `G_ν(u) ≥ (ν - ν_E) ‖∇u‖²` on `V`, the critical fields form
a linear space of finite dimension, and `R_E ≤ R_G` and `R_E ≤ R_L`. Stability here is for `0 < R < R_E`. -/
theorem energy_method_proof (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) :
    0 < F.criticalViscosity ∧ (∃ w ∈ F.criticalFields, w ≠ 0) ∧
      (∀ ν, ∀ w ∈ spaceV F.domain, (ν - F.criticalViscosity) * ‖w.snd‖ ^ 2 ≤ F.energyForm ν w) ∧
      (∃ K : Submodule ℝ (Pair F.domain), (K : Set (Pair F.domain)) = F.criticalFields ∧ FiniteDimensional ℝ K) ∧
      (F.energyLimit : EReal) ≤ F.globalLimit ∧ (F.energyLimit : EReal) ≤ F.linearLimit := by
  refine ⟨F.criticalViscosity_pos hF hper, ?_, fun ν w hw => ?_, ?_, F.energyLimit_le_globalLimit hF hper,
    F.energyLimit_le_linearLimit hF hper⟩
  · obtain ⟨k, hk, hne⟩ := (F.system hF hper).exists_critical_ne_zero
    exact ⟨k, (F.mem_system_critical hF hper k).1 hk, fun h => hne (Subtype.ext h)⟩
  · have h := (F.system hF hper).energy_nuE_nonneg ⟨w, hw⟩
    rw [F.system_energy, F.system_nuE] at h
    change 0 ≤ F.energyForm F.criticalViscosity w at h
    rw [ShearFlow.energyForm] at h ⊢
    linarith
  · obtain ⟨K, hK, hfin⟩ := (F.system hF hper).exists_criticalSpace
    refine ⟨K.map (spaceV F.domain).subtype, Set.ext fun w => ?_, inferInstance⟩
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact (F.mem_system_critical hF hper k).1 ((hK k).1 hk)
    · exact fun hw => ⟨⟨w, hw.1⟩, (hK _).2 ((F.mem_system_critical hF hper ⟨w, hw.1⟩).2 hw), rfl⟩

end ShearStability
