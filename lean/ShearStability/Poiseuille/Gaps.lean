-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Couette.Reduction
public import ShearStability.Paper.TheoremTwo
public import ShearStability.Periods.Attained
public import ShearStability.Pipe.WaveMode
public import ShearStability.Poiseuille.Trial

/-!
# Plane Poiseuille flow: the critical wavevectors

They have the form `(0, b)` with `3/2 < |b| < 11/4`. Each one is simple, and no three add up to zero.
-/

@[expose] public section

namespace ShearStability.Poiseuille

open MeasureTheory Set Filter Topology Cert Couette
open scoped ContDiff ENNReal ComplexConjugate Interval

/-- Plane Poiseuille flow in the box of side one. -/
noncomputable abbrev flow : ShearFlow := poiseuille 1 1 0

theorem flow_admissible : flow.Admissible := poiseuille_admissible one_pos one_pos 0

theorem production_flow (z : CVec) (p : Point) : (flow.productionC z p).re = -2 * p.2.1 * (z 0 * conj (z 1)).re := by
  have hd : ∀ j, partialD j flow.base p = -2 * p.2.1 * (axis j).2.1 := fun j => by
    have h1 : HasFDerivAt (fun p : Point => p.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have h2 := (h1.pow 2).const_sub 1
    have hbase : flow.base = fun p : Point => 1 - p.2.1 ^ 2 := rfl
    rw [hbase, partialD, h2.fderiv]
    simp
  rw [ShearFlow.productionC, Fin.sum_univ_three, hd, hd, hd]
  simp [axis]
  ring

/-- The energy of a field in terms of its pair. -/
theorem exists_pair_energy {a b : ℝ} (h0 : a ^ 2 + b ^ 2 ≠ 0) {φ : Point → CVec} (hφ : IsWaveField flow.domain (a, b) φ) :
    IsLineTest (fun y => φ (0, y, 0) 1) ∧ ∃ η, IsLineTest η ∧
      (a ^ 2 + b ^ 2) * ∫ p in flow.domain.unitCell, ‖gradientC φ p‖ ^ 2 = pairDiss (a ^ 2 + b ^ 2) (fun y => φ (0, y, 0) 1) η ∧
      ∀ ν, (a ^ 2 + b ^ 2) * (waveEnergy flow ν φ (gradientC φ) φ (gradientC φ)).re =
        ν * pairDiss (a ^ 2 + b ^ 2) (fun y => φ (0, y, 0) 1) η + prodW a b (fun y => φ (0, y, 0) 1) η := by
  obtain ⟨hv, η, hη, h1, h2⟩ := exists_pair_weight (C := flow.domain) (fun h => h) h0 hφ
  refine ⟨hv, η, hη, h1, fun ν => ?_⟩
  rw [waveEnergy_re_eq flow flow_admissible hφ, mul_add, ← h1]
  simp only [production_flow]
  rw [h2 fun y => -2 * y, prodW]
  ring

/-- The energy form at `ν^*` is nonnegative on the pairs of the wavevectors `(0, b)`. -/
theorem nonneg_flow {b : ℝ} (hb : b ≠ 0) {f η : ℝ → ℂ} (hf : IsLineTest f) (hη : IsLineTest η) : 0 ≤ flow.supViscosity * pairDiss (b ^ 2) f η + prodW 0 b f η := by
  obtain ⟨φ, hφ, -, h1, h2⟩ := exists_waveField_weight (C := flow.domain) (fun h => h) hb hf hη
  have h := waveEnergy_nonneg flow flow_admissible (k := (0, b)) (fun h => h.elim) (fun h => hb (congrArg Prod.snd h)) hφ.isWeakWave
  rw [waveEnergy_re_eq flow flow_admissible hφ] at h
  simp only [production_flow] at h
  have h3 := h2 fun y => -2 * y
  have e : prodW 0 b f η = ∫ y in (-1 : ℝ)..1, -2 * y * (b * η y * conj (f y)).re := by simp [prodW]
  rw [e, ← h1, ← h3]
  have := mul_nonneg (sq_nonneg b) h
  linarith

theorem diss_nonneg {f η : ℝ → ℂ} (hf : IsLineTest f) (hη : IsLineTest η) (b : ℝ) : 0 ≤ pairDiss (b ^ 2) f η := by
  rw [diss_split hf hη]; exact add_nonneg (rD_nonneg _ _ _) (rD_nonneg _ _ _)

/-- The critical viscosity is above `1 / 49.72`. -/
theorem supViscosity_gt' : 1 / 49.72 < flow.supViscosity := by
  by_contra hcon
  obtain ⟨f, η, hf, hη, h⟩ := exists_negative_pair
  have h1 := nonneg_flow (b := 51 / 25) (by norm_num) hf hη
  have h2 := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (diss_nonneg hf hη (51 / 25))
  generalize pairDiss ((51 / 25) ^ 2) f η = D at h h1 h2
  generalize prodW 0 (51 / 25) f η = P at h h1
  generalize flow.supViscosity = s at h1 h2
  linarith

theorem supViscosity_gt : 1 / 50 < flow.supViscosity := lt_trans (by norm_num) supViscosity_gt'

/-- The energy form is coercive on the pairs with the wavevector `(a, b)` that satisfy the condition `P`. -/
def PairGap (a b : ℝ) (P : (ℝ → ℂ) → Prop) : Prop :=
  ∃ ε > 0, ∀ f η, IsLineTest f → IsLineTest η → P f →
    ε * pairDiss (a ^ 2 + b ^ 2) f η ≤ flow.supViscosity * pairDiss (a ^ 2 + b ^ 2) f η + prodW a b f η

/-- A gap for the pairs is a gap for the fields. -/
theorem gapOn_of_pairGap {a b : ℝ} (h0 : a ^ 2 + b ^ 2 ≠ 0) {P : (ℝ → ℂ) → Prop} (h : PairGap a b P) :
    flow.GapOn flow.supViscosity (a, b) fun φ => P fun y => φ (0, y, 0) 1 := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun φ hφ hP => ?_⟩
  obtain ⟨hv, η, hη, h1, h2⟩ := exists_pair_energy h0 hφ
  have h3 := h _ η hv hη hP
  rw [← h1, h1, ← h2, ← h1] at h3
  have hs : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) h0.symm
  refine le_of_mul_le_mul_left ?_ hs
  linarith

theorem not_critical {a b : ℝ} (h0 : a ^ 2 + b ^ 2 ≠ 0) (h : PairGap a b fun _ => True) : (a, b) ∉ flow.criticalWavevectors := by
  rw [mem_criticalWavevectors_iff flow flow_admissible (fun h => h.elim), not_not]
  · exact gapOn_of_pairGap h0 h
  · intro h
    rw [Prod.mk_eq_zero] at h
    exact h0 (by rw [h.1, h.2]; ring)

/-- A form that is nonnegative at `ν = 1 / 50` is coercive at `ν^*`. -/
theorem pairGap_zero {b : ℝ} {P : (ℝ → ℂ) → Prop} (h : ∀ f η, IsLineTest f → IsLineTest η → P f → 0 ≤ 1 / 50 * pairDiss (b ^ 2) f η + prodW 0 b f η) : PairGap 0 b P := by
  rw [PairGap, zero_pow two_ne_zero, zero_add]
  exact ⟨_, sub_pos.2 supViscosity_gt, fun f η hf hη hP => by have := h f η hf hη hP; linarith⟩

/-- Critical wavevectors have `a = 0`. -/
theorem fst_eq_zero {k : ℝ × ℝ} (hk : k ∈ flow.criticalWavevectors) : k.1 = 0 := by
  by_contra ha
  obtain ⟨ε, hε, h⟩ := exists_gap_oblique supViscosity_gt (fun b hb f η hf hη => nonneg_flow hb hf hη) ha k.2
  exact not_critical (by positivity) ⟨ε, hε, fun v η hv hη _ => h v η hv hη⟩ hk

theorem snd_ne_zero {k : ℝ × ℝ} (hk : k ∈ flow.criticalWavevectors) : k.2 ≠ 0 := fun h => hk.2.1 (Prod.ext (fst_eq_zero hk) h)

theorem mem_zero {k : ℝ × ℝ} (hk : k ∈ flow.criticalWavevectors) : (0, k.2) ∈ flow.criticalWavevectors := by rwa [← fst_eq_zero hk]

/-- Critical wavevectors have `3/2 < |b| < 11/4`. -/
theorem snd_abs {k : ℝ × ℝ} (hk : k ∈ flow.criticalWavevectors) : 3 / 2 < |k.2| ∧ |k.2| < 11 / 4 := by
  by_contra hcon
  have hs : |k.2| ≤ 3 / 2 ∨ 11 / 4 ≤ |k.2| := by
    by_contra h
    push Not at h
    exact hcon h
  have hb := snd_ne_zero hk
  exact not_critical (by positivity) (pairGap_zero fun f η hf hη _ => far_nonneg hf hη hs) (mem_zero hk)

/-! ## Simple -/

/-- The functional: the mean of the normal velocity. -/
noncomputable def moment (ψ : Point → CVec) : ℂ := ∫ y in (-1 : ℝ)..1, ψ (0, y, 0) 1

/-- It is the restriction of a linear functional. -/
theorem exists_moment : ∃ ℓ : (Point → CVec) →ₗ[ℂ] ℂ, ∀ ψ, Continuous ψ → ℓ ψ = moment ψ := by
  let S : Submodule ℂ (Point → CVec) :=
    { carrier := {ψ | Continuous ψ}
      zero_mem' := continuous_const
      add_mem' := fun h h' => h.add h'
      smul_mem' := fun c _ h => h.const_smul c }
  have hi : ∀ {ψ : Point → CVec}, Continuous ψ → IntervalIntegrable (fun y : ℝ => ψ (0, y, 0) 1) volume (-1) 1 := fun {ψ} h => by
    have h1 : Continuous fun p => ψ p 1 := (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 3)).continuous.comp h
    have h2 : Continuous fun y : ℝ => ((0, y, 0) : Point) := by fun_prop
    exact (h1.comp h2).intervalIntegrable _ _
  let f : S →ₗ[ℂ] ℂ :=
    { toFun := fun ψ => moment ψ.1
      map_add' := fun ψ χ => by
        change ∫ y in (-1 : ℝ)..1, (ψ.1 (0, y, 0) 1 + χ.1 (0, y, 0) 1) = _
        rw [moment, moment, ← intervalIntegral.integral_add (hi ψ.2) (hi χ.2)]
      map_smul' := fun c ψ => by
        change ∫ y in (-1 : ℝ)..1, c * ψ.1 (0, y, 0) 1 = c * moment ψ.1
        rw [moment, ← intervalIntegral.integral_const_mul] }
  obtain ⟨g, hg⟩ := f.exists_extend
  exact ⟨g, fun ψ hψ => congrArg (fun l => l ⟨ψ, hψ⟩) hg⟩

/-- At a critical wavevector the critical field is unique up to a factor. -/
theorem simple_flow {k : ℝ × ℝ} (hk : k ∈ flow.criticalWavevectors) :
    ∃ f ∈ spaceVk flow.domain k, f ≠ 0 ∧ ∀ w ∈ spaceVk flow.domain k,
      (∀ φ ∈ spaceVk flow.domain k, (flow.supViscosity : ℂ) * inner ℂ φ.snd w.snd + flow.waveProduction w.fst φ.fst = 0) ↔ ∃ c : ℂ, w = c • f := by
  obtain ⟨ℓ, hℓ⟩ := exists_moment
  refine simple_of_gap flow flow_admissible hk ℓ ?_
  have hb := snd_ne_zero hk
  obtain ⟨ε, hε, h⟩ := gapOn_of_pairGap (by positivity) (pairGap_zero (b := k.2) (P := fun f => ∫ y in (-1 : ℝ)..1, f y = 0) fun f η hf hη h0 => kernel_nonneg hf hη h0 k.2)
  rw [show k = (0, k.2) from Prod.ext (fst_eq_zero hk) rfl]
  exact ⟨ε, hε, fun ψ hψ h0 => h ψ hψ (by have h1 : ℓ ψ = 0 := h0; rwa [hℓ ψ hψ.smooth.continuous] at h1)⟩

/-- (H2): three numbers with `3/2 < |b| < 11/4` do not add up to zero. -/
theorem hypothesisH2_flow : flow.HypothesisH2 := by
  intro k₁ h₁ k₂ h₂ k₃ h₃ hsum
  obtain ⟨a₁, b₁⟩ := snd_abs h₁
  obtain ⟨a₂, b₂⟩ := snd_abs h₂
  obtain ⟨a₃, b₃⟩ := snd_abs h₃
  have hs : k₁.2 + k₂.2 + k₃.2 = 0 := congrArg Prod.snd hsum
  rcases abs_cases k₁.2 with ⟨c₁, _⟩ | ⟨c₁, _⟩ <;> rcases abs_cases k₂.2 with ⟨c₂, _⟩ | ⟨c₂, _⟩ <;> rcases abs_cases k₃.2 with ⟨c₃, _⟩ | ⟨c₃, _⟩ <;>
    rw [c₁] at a₁ b₁ <;> rw [c₂] at a₂ b₂ <;> rw [c₃] at a₃ b₃ <;> linarith

end ShearStability.Poiseuille
