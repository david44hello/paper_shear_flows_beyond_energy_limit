-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Criterion
public import ShearStability.Near.Chain
public import ShearStability.Near.ExtendWork
public import ShearStability.Near.Stress
public import ShearStability.Near.Cancel
public import ShearStability.Near.Uniform
public import ShearStability.Near.Coupling
public import ShearStability.Existence.LerayHopf

/-!
# Theorem 4 for the full three-dimensional solution class
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {X Z : ℝ}

/-- The viscosity and coupling parameters are chosen independently of the solution. -/
private theorem parameters (n : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ q : ℝ, |q - 1 / 2| < ε →
    ∃ s b : ℝ, 1 / 2 ≤ s ∧ 1 / 2 ≤ b ∧ |s ^ 2 - 1| ≤ 1 / 2 ∧
      (1 - q) * s = b / 2 ∧ q = b / 2 * s ∧ b = 2 * Real.sqrt (q * (1 - q)) ∧ n - δ < b * n := by
  let b : ℝ → ℝ := fun q => 2 * Real.sqrt (q * (1 - q))
  let s : ℝ → ℝ := fun q => 2 * q / b q
  have hb : Continuous b := by unfold b; fun_prop
  have hb₀ : b (1 / 2) = 1 := by
    have h : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 := by norm_num
    unfold b
    rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hs : ContinuousAt s (1 / 2) :=
    (continuousAt_const.mul continuousAt_id).div hb.continuousAt (by rw [hb₀]; norm_num)
  have hs₀ : s (1 / 2) = 1 := by unfold s; rw [hb₀]; norm_num
  have event : ∀ᶠ q in 𝓝 (1 / 2 : ℝ), 0 < q ∧ q < 1 ∧ 1 / 2 < s q ∧ 1 / 2 < b q ∧
      |s q ^ 2 - 1| < 1 / 2 ∧ n - δ < b q * n := by
    refine (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)).and ?_
    refine (gt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)).and ?_
    refine (hs.eventually (lt_mem_nhds (by rw [hs₀]; norm_num : (1 / 2 : ℝ) < s (1 / 2)))).and ?_
    refine (hb.continuousAt.eventually (lt_mem_nhds (by rw [hb₀]; norm_num : (1 / 2 : ℝ) < b (1 / 2)))).and ?_
    exact (((hs.pow 2).sub continuousAt_const).abs.eventually
      (gt_mem_nhds (by rw [hs₀]; norm_num : |s (1 / 2) ^ 2 - 1| < 1 / 2))).and
      ((hb.continuousAt.mul continuousAt_const).eventually
        (lt_mem_nhds (by rw [hb₀]; linarith : n - δ < b (1 / 2) * n)))
  obtain ⟨ε, hε, hq⟩ := Metric.eventually_nhds_iff.mp event
  refine ⟨ε, hε, fun q h => ?_⟩
  obtain ⟨hq₀, hq₁, h₁, h₂, h₃, h₄⟩ := hq (y := q) (by rwa [Real.dist_eq])
  have hbq : 0 < b q := by linarith
  have hsq : b q ^ 2 = 4 * (q * (1 - q)) := by
    unfold b; rw [mul_pow, Real.sq_sqrt (mul_nonneg hq₀.le (sub_nonneg.mpr hq₁.le))]; ring
  refine ⟨s q, b q, h₁.le, h₂.le, h₃.le, ?_, ?_, rfl, h₄⟩
  · unfold s; field_simp; linarith
  · unfold s; field_simp

private theorem projected_balance (hX : 0 < X) (hZ : 0 < Z) (A : Average X Z)
    (M : Split (system hX hZ (1 / 2))) (hp : M.P = A.P) (hj : M.J = A.J) :
    ∃ N, Controlled M N ∧ ∀ q, Balance (system hX hZ q) M.j M.J N := by
  obtain ⟨F, hf, hb, he, hc⟩ := extend_work M
    (fun φ hφ ψ hψ h => convPair_add (D := D X Z) trivial hφ hψ h)
    (fun φ hφ c h => convPair_smul (D := D X Z) c hφ h)
    (by rw [hj]; exact stress_bound hX hZ A)
    (by rw [hj, hp]; exact stress_cancel hX hZ A)
  exact ⟨_, hc, fun q => balance_of_work (E := system hX hZ q) M
    (injective_embVH (D := D X Z) ⟨hX, hZ⟩ trivial) rfl rfl F hf hb he⟩

private theorem rotate (hX : 0 < X) (hZ : 0 < Z) (A : Average X Z)
    (M : Split (system hX hZ (1 / 2))) (hp : M.P = A.P) (hj : M.J = A.J)
    {s b q : ℝ} (hs : 1 / 2 ≤ s) (hb : 1 / 2 ≤ b) (ha : |s ^ 2 - 1| ≤ 1 / 2)
    (h₁ : (1 - q) * s = b / 2) (h₂ : q = b / 2 * s) :
    Rotation (system hX hZ (1 / 2)) (system hX hZ q) M s b where
  scale := hs
  factor := hb
  small := ha
  emb := rfl
  test := rfl
  forms ν v := by
    exact ((couette X Z q).system_energy (couette_admissible hX hZ q) trivial ν v).trans
      ((couette X Z (1 / 2)).system_energy (couette_admissible hX hZ _) trivial ν v).symm
  uncoupled ν v w := by rw [hp]; exact uncoupled hX hZ A q ν v w
  rescale ν v w := by
    rw [Split.W_apply, Split.W_apply, hp, hj]
    exact conjugate hX hZ A (by linarith : 0 < b) h₁ h₂ ν v w

private theorem equal_limits (hX : 0 < X) (hZ : 0 < Z) (q : ℝ) {m : ℝ} (hm : 0 < m)
    (good : ∀ ν > m, (system hX hZ q).Stable ν ∧ (system hX hZ q).LinearlyStable ν)
    (neutral : ¬ (system hX hZ q).LinearlyStable m)
    (bad : ∀ μ < m, ∃ ν, 0 < ν ∧ μ < ν ∧ ν ≤ m ∧ ¬ (system hX hZ q).Stable ν) :
    (couette X Z q).globalLimit = (couette X Z q).linearLimit ∧
    (couette X Z q).linearLimit = ((1 / m : ℝ) : EReal) := by
  have had := couette_admissible hX hZ q
  have hlin : (couette X Z q).linearLimit = ((1 / m : ℝ) : EReal) := by
    rw [linearLimit_eq]
    exact le_antisymm
      (limitOf_le hm fun μ hμ => ⟨m, hm, hμ, le_rfl,
        fun h => neutral (((couette X Z q).system_linearlyStable had trivial m).mpr h)⟩)
      (le_limitOf hm fun ν hν => ((couette X Z q).system_linearlyStable had trivial ν).mp (good ν hν).2)
  refine ⟨?_, hlin⟩
  rw [hlin, globalLimit_eq]
  refine le_antisymm (limitOf_le hm fun μ hμ => ?_)
    (le_limitOf hm fun ν hν => (ShearFlow.system_stable had trivial).mp (good ν hν).1)
  obtain ⟨ν, hν, h₁, h₂, h₃⟩ := bad μ hμ
  exact ⟨ν, hν, h₁, h₂, fun h => h₃ ((ShearFlow.system_stable had trivial).mpr h)⟩

/-- **Theorem 4.** In a periodic plane Couette box in which every critical field is independent of the streamwise coordinate,
the global and linear limits agree near half rotation. The critical fields and the energy limit are independent of rotation. -/
theorem nearhalf (Lx Lz : ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz)
    (hK : ∀ w ∈ (couette Lx Lz (1 / 2)).criticalFields, (couette Lx Lz (1 / 2)).StreamwiseIndependent w) :
    ∃ ε > (0 : ℝ), ∀ q : ℝ, |q - 1 / 2| < ε →
      (couette Lx Lz q).globalLimit = (couette Lx Lz q).linearLimit ∧
      (couette Lx Lz q).linearLimit = (((couette Lx Lz q).energyLimit / (2 * Real.sqrt (q * (1 - q))) : ℝ) : EReal) := by
  let B := system hLx hLz (1 / 2)
  obtain ⟨A⟩ := exists_average hLx hLz
  obtain ⟨M, hp, hj⟩ := split_of_average hLx hLz A
  obtain ⟨N, hN, law⟩ := projected_balance hLx hLz A M hp hj
  have fixed (v : Grad Lx Lz) (hv : v ∈ B.critical) :
      (couette Lx Lz (1 / 2)).StreamwiseIndependent v.val :=
    hK _ (((couette Lx Lz (1 / 2)).mem_system_critical (couette_admissible hLx hLz _) trivial v).mp hv)
  have h₁ : ∀ v ∈ B.critical, M.P v = v := fun v hv => by
    rw [hp]; exact A.fixes hLx hLz v (fixed v hv)
  have h₂ : ∀ v ∈ B.critical, ∀ φ, B.skw v φ = 0 := by
    intro v hv φ
    exact ((couette Lx Lz (1 / 2)).system_skw (couette_admissible hLx hLz _) trivial v φ).trans
      (couette_skewForm_eq_zero (fixed v hv) _)
  obtain ⟨d, hd, r, hr, criterion⟩ := threshold hN h₁ h₂
  obtain ⟨d', hd', absorb⟩ := uniform_ball hLx hLz hr
  obtain ⟨ε, hε, param⟩ := parameters B.nuE (lt_min hd hd')
  refine ⟨ε, hε, fun q hq => ?_⟩
  obtain ⟨s, b, hs, hb, ha, h₃, h₄, h₅, hn⟩ := param q hq
  have had := couette_admissible hLx hLz q
  have hν : B.nuE = (couette Lx Lz q).criticalViscosity :=
    (couette Lx Lz (1 / 2)).system_nuE (couette_admissible hLx hLz _) trivial
  have R := rotate hLx hLz A M hp hj hs hb ha h₃ h₄
  obtain ⟨hgood, hzero, hbad⟩ := criterion R (law q) (by
    change B.nuE - d < b * B.nuE
    linarith [min_le_left d d']) (fun ν h hle => absorb q ν (by
      rw [← hν]
      change b * B.nuE < ν at h
      linarith [min_le_right d d']) (by
      exact hle.trans_eq ((couette Lx Lz q).system_nuE had trivial))) (fun ν h =>
      ShearFlow.system_existence had trivial ((couette Lx Lz q).lerayHopfExistence had trivial h))
  have hb₀ : 0 < b := by linarith
  obtain ⟨heq, hval⟩ := equal_limits hLx hLz q (mul_pos hb₀ B.nuE_pos) hgood hzero hbad
  refine ⟨heq, hval.trans ?_⟩
  rw [← h₅, ShearFlow.energyLimit, ← hν, div_div, mul_comm b]

end ShearStability.Near

end
