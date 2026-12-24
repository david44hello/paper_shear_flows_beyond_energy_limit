-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Paper.TheoremOne
public import ShearStability.Concrete.ModesChannel
public import ShearStability.Concrete.ModesPipe

/-!
# Theorems 2 and 3: no critical field is a neutral wave, except in rotating plane Couette flow at `q = 1/2`
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- A domain with periods is a channel or a pipe. -/
theorem Domain.eq_channel_or_pipe {D : Domain} (hper : D.IsPeriodic) :
    (∃ Lx Lz, D = .channel Lx Lz) ∨ ∃ Lx, D = .pipe Lx := by
  cases D with
  | channel Lx Lz => exact Or.inl ⟨Lx, Lz, rfl⟩
  | pipe Lx => exact Or.inr ⟨Lx, rfl⟩
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

namespace ShearFlow

variable {F : ShearFlow} (hF : F.Admissible) (hper : F.domain.IsPeriodic)

include hF hper in
/-- A critical field solves the critical equation, tested with every field of `V`. -/
theorem criticalFields_equation {w : Pair F.domain} (hw : w ∈ F.criticalFields) {φ : Pair F.domain}
    (hφ : φ ∈ spaceV F.domain) :
    F.criticalViscosity * inner ℝ w.snd φ.snd + F.productionPolar w.fst φ.fst = 0 := by
  have h := (F.system hF hper).critical_equation (k := ⟨w, hw.1⟩) ((F.mem_system_critical hF hper _).2 hw) ⟨φ, hφ⟩
  rw [system_nuE] at h
  have h1 : (F.system hF hper).dir ⟨w, hw.1⟩ ⟨φ, hφ⟩ = inner ℝ w.snd φ.snd := rfl
  have h2 : (F.system hF hper).prod ⟨w, hw.1⟩ ⟨φ, hφ⟩ = F.productionPolar w.fst φ.fst :=
    F.prodForm_apply hF hper w.fst φ.fst
  rwa [h1, h2] at h

include hF hper in
theorem isNeutral_of_critical {θ : ℝ} {w₁ w₂ : Pair F.domain} (h₁ : w₁ ∈ F.criticalFields) (h₂ : w₂ ∈ F.criticalFields)
    (h : ∀ φ ∈ spaceV F.domain, F.skewForm w₁ φ = -θ * inner ℝ w₂.fst φ.fst ∧
      F.skewForm w₂ φ = θ * inner ℝ w₁.fst φ.fst) : F.IsNeutral F.criticalViscosity θ w₁ w₂ where
  mem₁ := h₁.1
  mem₂ := h₂.1
  critical₁ _ hφ := criticalFields_equation hF hper h₁ hφ
  critical₂ _ hφ := criticalFields_equation hF hper h₂ hφ
  skew₁ φ hφ := (h φ hφ).1
  skew₂ φ hφ := (h φ hφ).2

include hF hper in
theorem zero_mem_criticalFields : (0 : Pair F.domain) ∈ F.criticalFields := by
  refine (F.mem_system_critical hF hper 0).1 ?_
  change (F.system hF hper).energy _ 0 = 0
  simp [Abstract.EnergySystem.energy]

include hF hper in
/-- Under the hypotheses of Theorem 2 no critical field is an eigenvector of `A`. -/
theorem not_hasCriticalEigenvector (hwall : F.ShearAtWall) (htilt : F.TiltNonzero) : ¬ F.HasCriticalEigenvector := by
  rintro ⟨θ, w₁, h₁, w₂, h₂, hne, h⟩
  have hn := isNeutral_of_critical hF hper h₁ h₂ h
  have hν := F.criticalViscosity_pos hF hper
  have hzero : w₁ = 0 ∧ w₂ = 0 := by
    rcases Domain.eq_channel_or_pipe hper with ⟨Lx, Lz, hdom⟩ | ⟨Lx, hdom⟩
    · exact channel_neutral_eq_zero F hF Lx Lz hdom hwall htilt hν hn
    · exact pipe_neutral_eq_zero F hF Lx hdom hwall htilt hν hn
  exact hne.elim (fun h0 => h0 hzero.1) (fun h0 => h0 hzero.2)

end ShearFlow

/-- Theorem 2. -/
theorem thm_shear_proof (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) (hwall : F.ShearAtWall)
    (htilt : F.TiltNonzero) : (F.energyLimit : EReal) < F.globalLimit :=
  (thm_iff_beyond_proof F hF hper (ShearFlow.not_hasCriticalEigenvector hF hper hwall htilt)).1

/-! ## The named flows -/

theorem hasDerivAt_poiseuille (y : ℝ) : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * y)) y := by
  simpa using (hasDerivAt_pow 2 y).const_sub 1

theorem hasDerivAt_pipe (s : ℝ) : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
  simpa using (hasDerivAt_id s).const_sub 1

theorem derivWithin_Icc {f : ℝ → ℝ} {a b x f' : ℝ} (hab : a < b) (hx : x ∈ Icc a b) (h : HasDerivAt f f' x) :
    derivWithin f (Icc a b) x = f' :=
  h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)

theorem couette_admissible {Lx Lz : ℝ} (hLx : 0 < Lx) (hLz : 0 < Lz) (q : ℝ) : (couette Lx Lz q).Admissible where
  periods := ⟨hLx, hLz⟩
  smooth_channel _ := contDiffOn_id
  smooth_pipe h := h.elim
  shear_channel _ := ⟨0, by norm_num, by change deriv (fun y : ℝ => y) 0 ≠ 0; simp⟩
  shear_pipe h := h.elim
  no_rotation_pipe h := h.elim

theorem poiseuille_admissible {Lx Lz : ℝ} (hLx : 0 < Lx) (hLz : 0 < Lz) (q : ℝ) :
    (poiseuille Lx Lz q).Admissible where
  periods := ⟨hLx, hLz⟩
  smooth_channel _ := (contDiff_const.sub (contDiff_id.pow 2)).contDiffOn
  smooth_pipe h := h.elim
  shear_channel _ := ⟨1 / 2, by norm_num, by
    change deriv (fun y : ℝ => 1 - y ^ 2) (1 / 2) ≠ 0
    rw [(hasDerivAt_poiseuille _).deriv]; norm_num⟩
  shear_pipe h := h.elim
  no_rotation_pipe h := h.elim

theorem pipeFlow_admissible {Lx : ℝ} (hLx : 0 < Lx) : (pipeFlow Lx).Admissible where
  periods := hLx
  smooth_channel h := (h trivial).elim
  smooth_pipe _ := (contDiff_const.sub contDiff_id).contDiffOn
  shear_channel h := (h trivial).elim
  shear_pipe _ := ⟨1 / 2, by norm_num, by
    change deriv (fun s : ℝ => 1 - s) (1 / 2) ≠ 0
    rw [(hasDerivAt_pipe _).deriv]; norm_num⟩
  no_rotation_pipe _ := rfl

theorem couette_shearAtWall (Lx Lz q : ℝ) : (couette Lx Lz q).ShearAtWall := by
  refine Or.inl ⟨fun h => h, Or.inl ?_⟩
  change derivWithin (fun y : ℝ => y) (Icc (-1) 1) (-1) ≠ 0
  rw [derivWithin_Icc (by norm_num) (by norm_num) (hasDerivAt_id' (-1 : ℝ))]
  exact one_ne_zero

theorem couette_tiltNonzero (Lx Lz : ℝ) {q : ℝ} (hq : q ≠ 1 / 2) : (couette Lx Lz q).TiltNonzero := by
  refine Or.inl ⟨fun h => h, 0, by norm_num, ?_⟩
  change deriv (fun y : ℝ => y) 0 / 2 - q ≠ 0
  rw [(hasDerivAt_id' (0 : ℝ)).deriv]
  exact fun h => hq (by linarith)

theorem thm_shear_couette_proof (Lx Lz q : ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz) (hq : q ≠ 1 / 2) :
    ((couette Lx Lz q).energyLimit : EReal) < (couette Lx Lz q).globalLimit :=
  thm_shear_proof _ (couette_admissible hLx hLz q) trivial (couette_shearAtWall Lx Lz q)
    (couette_tiltNonzero Lx Lz hq)

theorem thm_shear_poiseuille_proof (Lx Lz q : ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz) :
    ((poiseuille Lx Lz q).energyLimit : EReal) < (poiseuille Lx Lz q).globalLimit := by
  refine thm_shear_proof _ (poiseuille_admissible hLx hLz q) trivial (Or.inl ⟨fun h => h, Or.inl ?_⟩)
    (Or.inl ⟨fun h => h, ?_⟩)
  · change derivWithin (fun y : ℝ => 1 - y ^ 2) (Icc (-1) 1) (-1) ≠ 0
    rw [derivWithin_Icc (by norm_num) (by norm_num) (hasDerivAt_poiseuille _)]
    norm_num
  · have hd : ∀ y : ℝ, deriv (poiseuille Lx Lz q).profile y / 2 - (poiseuille Lx Lz q).rotation = -y - q := by
      intro y
      change deriv (fun y : ℝ => 1 - y ^ 2) y / 2 - q = _
      rw [(hasDerivAt_poiseuille _).deriv]; ring
    rcases eq_or_ne q 0 with h | h
    · exact ⟨1 / 2, by norm_num, by rw [hd, h]; norm_num⟩
    · exact ⟨0, by norm_num, by rw [hd]; simpa using h⟩

theorem thm_shear_pipe_proof (Lx : ℝ) (hLx : 0 < Lx) :
    ((pipeFlow Lx).energyLimit : EReal) < (pipeFlow Lx).globalLimit := by
  refine thm_shear_proof _ (pipeFlow_admissible hLx) trivial (Or.inr ⟨trivial, ?_⟩)
    (Or.inr ⟨trivial, (pipeFlow_admissible hLx).shear_pipe trivial⟩)
  change derivWithin (fun s : ℝ => 1 - s) (Icc 0 1) 1 ≠ 0
  rw [derivWithin_Icc (by norm_num) (by norm_num) (hasDerivAt_pipe _)]
  norm_num

theorem thm_shear_channel_proof (Lx Lz : ℝ) (U : ℝ → ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz)
    (hU : ContDiffOn ℝ ∞ U (Icc (-1) 1))
    (hwall : derivWithin U (Icc (-1) 1) (-1) ≠ 0 ∨ derivWithin U (Icc (-1) 1) 1 ≠ 0) :
    ((⟨.channel Lx Lz, U, 0⟩ : ShearFlow).energyLimit : EReal) <
      (⟨.channel Lx Lz, U, 0⟩ : ShearFlow).globalLimit := by
  have hex : ∃ y ∈ Ioo (-1 : ℝ) 1, deriv U y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hcont : ContinuousOn (derivWithin U (Icc (-1) 1)) (Icc (-1) 1) :=
      hU.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)
    have hzero : ∀ y ∈ Icc (-1 : ℝ) 1, derivWithin U (Icc (-1) 1) y = 0 := by
      have hEq : EqOn (derivWithin U (Icc (-1) 1)) (fun _ => 0) (Ioo (-1) 1) := fun y hy => by
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
        exact hcon y hy
      have hcl := hEq.of_subset_closure hcont continuousOn_const Ioo_subset_Icc_self
        (by rw [closure_Ioo (by norm_num)])
      exact fun y hy => hcl hy
    exact hwall.elim (fun h => h (hzero _ (by norm_num))) (fun h => h (hzero _ (by norm_num)))
  refine thm_shear_proof _ ?_ trivial (Or.inl ⟨fun h => h, hwall⟩) (Or.inl ⟨fun h => h, ?_⟩)
  · exact ⟨⟨hLx, hLz⟩, fun _ => hU, fun h => h.elim, fun _ => hex, fun h => h.elim, fun h => h.elim⟩
  · obtain ⟨y, hy, h⟩ := hex
    refine ⟨y, hy, ?_⟩
    change deriv U y / 2 - 0 ≠ 0
    rw [sub_zero]
    exact div_ne_zero h two_ne_zero

/-! ## Rotating plane Couette flow -/

/-- At `q = 1/2` the skew part of the operator of plane Couette flow is only the transport along the stream. -/
theorem couette_skewForm_eq_zero {Lx Lz : ℝ} {w : Pair (couette Lx Lz (1 / 2)).domain}
    (hw : (couette Lx Lz (1 / 2)).StreamwiseIndependent w) (φ : Pair (couette Lx Lz (1 / 2)).domain) :
    (couette Lx Lz (1 / 2)).skewForm w φ = 0 := by
  have hbase : (couette Lx Lz (1 / 2)).base = fun p : Point => p.2.1 := rfl
  have hd : ∀ (j : Fin 3) (p : Point), partialD j (fun p : Point => p.2.1) p = if j = 1 then 1 else 0 := by
    intro j p
    have h1 : HasFDerivAt (fun p : Point => p.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    rw [partialD, h1.fderiv]
    fin_cases j <;> simp [axis]
  unfold ShearFlow.skewForm
  rw [hbase]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hw] with p hp
  have hq : (couette Lx Lz (1 / 2)).rotation = 1 / 2 := rfl
  simp only [hp, hd, hq, Fin.sum_univ_three]
  simp
  ring

/-- Theorem 3. -/
theorem thm_rot_proof (Lx Lz : ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz) :
    (∀ q ≠ 1 / 2, ((couette Lx Lz q).energyLimit : EReal) < (couette Lx Lz q).globalLimit) ∧
      ((∀ ν > 0, (couette Lx Lz (1 / 2)).LerayHopfExistence ν) →
        ((couette Lx Lz (1 / 2)).globalLimit = (couette Lx Lz (1 / 2)).energyLimit ↔
          ∃ w ∈ (couette Lx Lz (1 / 2)).criticalFields, w ≠ 0 ∧
            (couette Lx Lz (1 / 2)).StreamwiseIndependent w)) := by
  refine ⟨fun q hq => thm_shear_couette_proof Lx Lz q hLx hLz hq, fun existence => ?_⟩
  have hF := couette_admissible hLx hLz (1 / 2)
  have hper : (couette Lx Lz (1 / 2)).domain.IsPeriodic := trivial
  have hiff := thm_iff_proof _ hF hper existence
  rw [hiff.1, hiff.2]
  constructor
  · rintro ⟨θ, w₁, h₁, w₂, h₂, hne, h⟩
    have hs := channel_neutral_streamwise _ hF Lx Lz rfl (couette_shearAtWall Lx Lz _)
      (ShearFlow.criticalViscosity_pos _ hF hper) (ShearFlow.isNeutral_of_critical hF hper h₁ h₂ h)
    exact hne.elim (fun h0 => ⟨w₁, h₁, h0, hs.1⟩) (fun h0 => ⟨w₂, h₂, h0, hs.2⟩)
  · rintro ⟨w, hw, hne, hs⟩
    have hs0 : (couette Lx Lz (1 / 2)).StreamwiseIndependent 0 := by
      have h0 : (0 : Pair (couette Lx Lz (1 / 2)).domain).snd = 0 := rfl
      unfold ShearFlow.StreamwiseIndependent
      rw [h0]
      filter_upwards [Lp.coeFn_zero Mat 2 (couette Lx Lz (1 / 2)).domain.boxMeasure] with p hp i
      rw [hp]; rfl
    refine ⟨0, w, hw, 0, ShearFlow.zero_mem_criticalFields hF hper, Or.inl hne, fun φ _ => ?_⟩
    rw [couette_skewForm_eq_zero hs, couette_skewForm_eq_zero hs0]
    simp

end ShearStability
