-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Wave
public import ShearStability.Concrete.BaseFlow
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Functions that do not change under the shifts depend only on the cross-section
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ENNReal

section Invariant

variable {A Y : Type*} [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd₂ A] [MeasurableSpace Y]
  {μ : Measure A} [SFinite μ] [μ.IsAddLeftInvariant] {ν : Measure Y} [SFinite ν]

/-- A function on a product that is invariant, almost everywhere, under each shift of the first factor is a function of the
second factor. -/
theorem exists_eq_snd {E : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] (hμ : μ ≠ 0) {g : A × Y → E}
    (hg : AEStronglyMeasurable g (μ.prod ν)) (hinv : ∀ a, ∀ᵐ p ∂μ.prod ν, g (p.1 + a, p.2) = g p) :
    ∃ c : Y → E, StronglyMeasurable c ∧ ∀ᵐ p ∂μ.prod ν, g p = c p.2 := by
  have : (ae μ).NeBot := ae_neBot.2 hμ
  set g' := hg.mk g with hg'
  have hsm : StronglyMeasurable g' := hg.stronglyMeasurable_mk
  have hae : ∀ᵐ p ∂μ.prod ν, g p = g' p := hg.ae_eq_mk
  have hinv' : ∀ a, ∀ᵐ p ∂μ.prod ν, g' (p.1 + a, p.2) = g' p := by
    intro a
    have hS : MeasurePreserving (fun p : A × Y => (p.1 + a, p.2)) (μ.prod ν) (μ.prod ν) :=
      (measurePreserving_add_right μ a).prod (MeasurePreserving.id ν)
    filter_upwards [hinv a, hae, hS.quasiMeasurePreserving.ae hae] with p h₁ h₂ h₃
    rw [← h₃, h₁, h₂]
  have hset : MeasurableSet {q : (A × Y) × A | g' (q.1.1 + q.2, q.1.2) = g' q.1} :=
    (hsm.comp_measurable (by fun_prop : Measurable fun q : (A × Y) × A => (q.1.1 + q.2, q.1.2))).measurableSet_eq_fun
      (hsm.comp_measurable measurable_fst)
  have h₁ : ∀ᵐ p ∂μ.prod ν, ∀ᵐ a ∂μ, g' (p.1 + a, p.2) = g' p :=
    (Measure.ae_ae_comm (p := fun (p : A × Y) (a : A) => g' (p.1 + a, p.2) = g' p) hset).2 (ae_of_all _ hinv')
  obtain ⟨x₀, hx₀⟩ := (Measure.ae_ae_of_ae_prod h₁).exists
  refine ⟨fun y => g' (x₀, y), hsm.comp_measurable measurable_prodMk_left, ?_⟩
  have h₂ : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, g' (x, y) = g' (x₀, y) := by
    filter_upwards [hx₀] with y hy
    filter_upwards [(measurePreserving_add_left μ (-x₀)).quasiMeasurePreserving.ae hy] with x hx
    simpa using hx
  have hset' : MeasurableSet {p : A × Y | g' p = g' (x₀, p.2)} :=
    hsm.measurableSet_eq_fun (hsm.comp_measurable (by fun_prop : Measurable fun p : A × Y => (x₀, p.2)))
  have h₃ : ∀ᵐ p ∂μ.prod ν, g' p = g' (x₀, p.2) :=
    (Measure.ae_prod_iff_ae_ae hset').2 ((Measure.ae_ae_comm (p := fun x y => g' (x, y) = g' (x₀, y)) hset').2 h₂)
  filter_upwards [hae, h₃] with p h₄ h₅
  rw [h₄, h₅]

end Invariant

/-! ## The flow region as a product of the long directions and the cross-section -/

/-- The coordinates `φ` split the flow region of `C` into the long directions and the cross-section. -/
structure IsChart (C : Domain) {A Y : Type*} [AddCommGroup A] [MeasurableSpace A] [MeasurableSpace Y] (μ : Measure A) (ν : Measure Y)
    (φ : A × Y ≃ᵐ Point) : Prop where
  preserving : MeasurePreserving φ (μ.prod ν) (volume.restrict {p | C.height p < 1})
  shift : ∀ a, ∃ h, ∀ q, φ (q.1 + a, q.2) = C.move h (φ q)
  window : ∀ L > 0, ∃ S, MeasurableSet S ∧ μ S = ENNReal.ofReal (C.windowVol L / C.turnVol) ∧
    ∀ q, C.height (φ q) < 1 → (φ q ∈ C.window L ↔ q.1 ∈ S)
  unit : ∃ S, MeasurableSet S ∧ μ S = 1 ∧ ∀ q, C.height (φ q) < 1 → (φ q ∈ C.unitCell ↔ q.1 ∈ S)

theorem Domain.measurableSet_region (C : Domain) : MeasurableSet {p | C.height p < 1} := C.isOpen_region.measurableSet

theorem Domain.wave_isOpen_window (C : Domain) (L : ℝ) : IsOpen (C.window L) := by
  have h₁ : IsOpen {p : Point | |p.1| < L} := isOpen_lt (by fun_prop) continuous_const
  have h₂ : IsOpen {p : Point | |p.2.2| < L} := isOpen_lt (by fun_prop) continuous_const
  have h₃ := C.isOpen_region
  by_cases hC : C.IsPipe
  · convert h₁.inter h₃ using 1
    ext p
    simp [Domain.window, Domain.region, hC]
  · convert h₁.inter (h₃.inter h₂) using 1
    ext p
    simp [Domain.window, Domain.region, hC]

theorem Domain.measurableSet_window (C : Domain) (L : ℝ) : MeasurableSet (C.window L) := (C.wave_isOpen_window L).measurableSet

theorem Domain.isOpen_unitCell (C : Domain) : IsOpen C.unitCell := by
  have h₁ : IsOpen {p : Point | p.1 ∈ Ioo 0 1} := isOpen_Ioo.preimage (by fun_prop)
  have h₂ : IsOpen {p : Point | p.2.2 ∈ Ioo 0 1} := isOpen_Ioo.preimage (by fun_prop)
  have h₃ := C.isOpen_region
  by_cases hC : C.IsPipe
  · convert h₁.inter h₃ using 1
    ext p
    simp [Domain.unitCell, Domain.region, hC]
  · convert h₁.inter (h₃.inter h₂) using 1
    ext p
    simp [Domain.unitCell, Domain.region, hC]

theorem Domain.wave_measurableSet_unitCell (C : Domain) : MeasurableSet C.unitCell := C.isOpen_unitCell.measurableSet

theorem Domain.wave_window_subset_region (C : Domain) (L : ℝ) : C.window L ⊆ {p | C.height p < 1} := fun _ hp => hp.2.1

theorem Domain.unitCell_subset_region (C : Domain) : C.unitCell ⊆ {p | C.height p < 1} := fun _ hp => hp.2.1

namespace IsChart

variable {C : Domain} {A Y : Type*} [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd₂ A] [MeasurableSpace Y]
  {μ : Measure A} [SFinite μ] [μ.IsAddLeftInvariant] {ν : Measure Y} [SFinite ν] {φ : A × Y ≃ᵐ Point}

omit [MeasurableAdd₂ A] [μ.IsAddLeftInvariant] in
/-- The chart on a part of the flow region. -/
theorem restrict (hφ : IsChart C μ ν φ) {W : Set Point} (hW : MeasurableSet W) (hsub : W ⊆ {p | C.height p < 1}) {S : Set A}
    (hS : ∀ q, C.height (φ q) < 1 → (φ q ∈ W ↔ q.1 ∈ S)) :
    MeasurePreserving φ ((μ.restrict S).prod ν) (volume.restrict W) := by
  have h₁ := hφ.preserving.restrict_preimage hW
  rw [Measure.restrict_restrict_of_subset hsub] at h₁
  have h₂ : (μ.restrict S).prod ν = (μ.prod ν).restrict (φ ⁻¹' W) := by
    rw [← Measure.restrict_univ (μ := ν), Measure.prod_restrict, Measure.restrict_univ]
    refine Measure.restrict_congr_set ?_
    have h₃ : ∀ᵐ q ∂μ.prod ν, C.height (φ q) < 1 :=
      hφ.preserving.quasiMeasurePreserving.ae (ae_restrict_mem C.measurableSet_region)
    filter_upwards [h₃] with q hq
    exact propext (by simpa using (hS q hq).symm)
  rwa [h₂]

/-- The profile of an invariant function on the cross-section. -/
theorem exists_profile (hφ : IsChart C μ ν φ) (hμ : μ ≠ 0) {E : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    {g : Point → E} (hg : AEStronglyMeasurable g (volume.restrict {p | C.height p < 1}))
    (hinv : ∀ h, ∀ᵐ p ∂volume.restrict {p | C.height p < 1}, g (C.move h p) = g p) :
    ∃ c : Y → E, StronglyMeasurable c ∧ ∀ᵐ q ∂μ.prod ν, g (φ q) = c q.2 := by
  refine exists_eq_snd hμ (g := fun q => g (φ q)) (hg.comp_measurePreserving hφ.preserving) fun a => ?_
  obtain ⟨h, hh⟩ := hφ.shift a
  filter_upwards [hφ.preserving.quasiMeasurePreserving.ae (hinv h)] with q hq
  rw [hh, hq]

theorem integral_eq (hφ : IsChart C μ ν φ) {L : ℝ} (hL : 0 < L) (hpos : 0 < C.windowVol L / C.turnVol) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : Point → E} (hg : AEStronglyMeasurable g (volume.restrict {p | C.height p < 1}))
    (hinv : ∀ h, ∀ᵐ p ∂volume.restrict {p | C.height p < 1}, g (C.move h p) = g p) (hint : IntegrableOn g (C.window L)) :
    IntegrableOn g C.unitCell ∧ ∫ p in C.window L, g p = (C.windowVol L / C.turnVol) • ∫ p in C.unitCell, g p := by
  obtain ⟨S, hS, hμS, hSw⟩ := hφ.window L hL
  obtain ⟨T, hT, hμT, hTu⟩ := hφ.unit
  have hμ : μ ≠ 0 := fun h => by simp [h] at hμT
  obtain ⟨c, hc, hgc⟩ := hφ.exists_profile hμ hg hinv
  have hw := hφ.restrict (C.measurableSet_window L) (C.wave_window_subset_region L) hSw
  have hu := hφ.restrict C.wave_measurableSet_unitCell C.unitCell_subset_region hTu
  have hae : ∀ S', ∀ᵐ q ∂(μ.restrict S').prod ν, g (φ q) = c q.2 := fun S' =>
    (Measure.absolutelyContinuous_of_le (Measure.prod_mono Measure.restrict_le_self le_rfl)).ae_le hgc
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simp [hμS]⟩
  have : IsFiniteMeasure (μ.restrict T) := ⟨by simp [hμT]⟩
  have hS0 : μ.restrict S ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, hμS, ENNReal.ofReal_eq_zero, not_le]
    exact hpos
  have h₁ : Integrable (fun q => g (φ q)) ((μ.restrict S).prod ν) :=
    (hw.integrable_comp_emb φ.measurableEmbedding).2 hint
  have h₂ : Integrable c ν := ((integrable_congr (hae S)).1 h₁).of_comp_snd hS0
  have h₃ : Integrable (fun q => g (φ q)) ((μ.restrict T).prod ν) :=
    (integrable_congr (hae T)).2 (h₂.comp_snd _)
  refine ⟨(hu.integrable_comp_emb φ.measurableEmbedding).1 h₃, ?_⟩
  rw [← hw.integral_comp φ.measurableEmbedding, ← hu.integral_comp φ.measurableEmbedding, integral_congr_ae (hae S),
    integral_congr_ae (hae T), integral_fun_snd, integral_fun_snd]
  simp [Measure.real, hμS, hμT, ENNReal.toReal_ofReal hpos.le]

theorem lintegral_eq (hφ : IsChart C μ ν φ) {L : ℝ} (hL : 0 < L) {g : Point → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict {p | C.height p < 1}))
    (hinv : ∀ h, ∀ᵐ p ∂volume.restrict {p | C.height p < 1}, g (C.move h p) = g p) :
    ∫⁻ p in C.window L, g p = ENNReal.ofReal (C.windowVol L / C.turnVol) * ∫⁻ p in C.unitCell, g p := by
  obtain ⟨S, hS, hμS, hSw⟩ := hφ.window L hL
  obtain ⟨T, hT, hμT, hTu⟩ := hφ.unit
  have hμ : μ ≠ 0 := fun h => by simp [h] at hμT
  obtain ⟨c, hc, hgc⟩ := hφ.exists_profile hμ hg.aestronglyMeasurable hinv
  have hw := hφ.restrict (C.measurableSet_window L) (C.wave_window_subset_region L) hSw
  have hu := hφ.restrict C.wave_measurableSet_unitCell C.unitCell_subset_region hTu
  have hae : ∀ S', ∀ᵐ q ∂(μ.restrict S').prod ν, g (φ q) = c q.2 := fun S' =>
    (Measure.absolutelyContinuous_of_le (Measure.prod_mono Measure.restrict_le_self le_rfl)).ae_le hgc
  have hkey : ∀ S', ∫⁻ q, g (φ q) ∂(μ.restrict S').prod ν = μ S' * ∫⁻ y, c y ∂ν := by
    intro S'
    rw [lintegral_congr_ae (hae S'), lintegral_prod _ (by fun_prop)]
    simp [mul_comm]
  rw [← hw.lintegral_comp_emb φ.measurableEmbedding, ← hu.lintegral_comp_emb φ.measurableEmbedding, hkey, hkey, hμS, hμT, one_mul]

end IsChart

/-! ## The charts of the channel and of the pipe -/

/-- The coordinates `((x, z), y)`. -/
def channelChart : (ℝ × ℝ) × ℝ ≃ᵐ Point :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm)

theorem channelChart_apply (q : (ℝ × ℝ) × ℝ) : channelChart q = (q.1.1, q.2, q.1.2) := rfl

theorem measurePreserving_channelChart : MeasurePreserving channelChart volume volume :=
  ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp volume_preserving_prodAssoc

theorem isChart_channel : IsChart .infiniteChannel volume (volume.restrict {y : ℝ | |y| < 1}) channelChart where
  preserving := by
    have hset : MeasurableSet {y : ℝ | |y| < 1} := measurableSet_lt (by fun_prop) measurable_const
    have h := measurePreserving_channelChart.restrict_preimage (Domain.measurableSet_region .infiniteChannel)
    have h₁ : (volume : Measure (ℝ × ℝ)).prod (volume.restrict {y : ℝ | |y| < 1}) =
        (volume : Measure ((ℝ × ℝ) × ℝ)).restrict (channelChart ⁻¹' {p | Domain.infiniteChannel.height p < 1}) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure (ℝ × ℝ))), Measure.prod_restrict]
      change volume.restrict _ = _
      congr 1
      ext q
      simp [Domain.height, channelChart_apply]
    rwa [h₁]
  shift a := ⟨a, fun q => by
    simp only [channelChart_apply, Domain.move, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, add_zero]⟩
  window L hL := by
    refine ⟨Ioo (-L) L ×ˢ Ioo (-L) L, measurableSet_Ioo.prod measurableSet_Ioo, ?_, fun q hq => ?_⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith)]
      congr 1
      simp only [Domain.windowVol, Domain.turnVol]
      ring
    · rw [channelChart_apply] at hq
      simp only [Domain.window, mem_setOf_eq, hq, true_and, Domain.IsPipe, not_false_eq_true, true_implies, channelChart_apply,
        mem_prod, mem_Ioo, abs_lt]
  unit := by
    refine ⟨Ioo 0 1 ×ˢ Ioo 0 1, measurableSet_Ioo.prod measurableSet_Ioo, ?_, fun q hq => ?_⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
      simp
    · rw [channelChart_apply] at hq
      simp only [Domain.unitCell, mem_setOf_eq, hq, true_and, Domain.IsPipe, not_false_eq_true, true_implies, channelChart_apply,
        mem_prod]

instance isAddLeftInvariant_volume_prod : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

theorem rotatePoint_zero (p : Point) : rotatePoint 0 p = p := by
  simp [rotatePoint]

theorem isChart_pipe : IsChart .infinitePipe volume (volume.restrict {q : ℝ × ℝ | √(q.1 ^ 2 + q.2 ^ 2) < 1})
    (MeasurableEquiv.refl Point) where
  preserving := by
    have h₁ : (volume : Measure ℝ).prod (volume.restrict {q : ℝ × ℝ | √(q.1 ^ 2 + q.2 ^ 2) < 1}) =
        (volume : Measure Point).restrict {p | Domain.infinitePipe.height p < 1} := by
      rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
      change volume.restrict _ = _
      congr 1
      ext q
      simp [Domain.height]
    rw [h₁]
    exact MeasurePreserving.id _
  shift a := ⟨(a, 0), fun q => by
    simp [Domain.move, rotatePoint_zero, Prod.ext_iff]⟩
  window L hL := by
    refine ⟨Ioo (-L) L, measurableSet_Ioo, ?_, fun q hq => ?_⟩
    · rw [Real.volume_Ioo]
      congr 1
      simp only [Domain.windowVol, Domain.turnVol]
      field_simp
      ring
    · simp only [MeasurableEquiv.refl_apply] at hq
      simp only [Domain.window, mem_setOf_eq, hq, true_and, Domain.IsPipe, not_true_eq_false, false_implies, and_true,
        MeasurableEquiv.refl_apply, mem_Ioo, abs_lt]
  unit := by
    refine ⟨Ioo 0 1, measurableSet_Ioo, ?_, fun q hq => ?_⟩
    · simp
    · simp only [MeasurableEquiv.refl_apply] at hq
      simp only [Domain.unitCell, mem_setOf_eq, hq, true_and, Domain.IsPipe, not_true_eq_false, false_implies, and_true,
        MeasurableEquiv.refl_apply]

theorem Domain.turnVol_pos (C : Domain) : 0 < C.turnVol := by
  cases C <;> simp only [Domain.turnVol] <;> positivity

theorem Domain.wave_windowVol_pos (C : Domain) {L : ℝ} (hL : 0 < L) : 0 < C.windowVol L := by
  cases C <;> simp only [Domain.windowVol] <;> positivity

theorem Domain.ratio_pos (C : Domain) {L : ℝ} (hL : 0 < L) : 0 < C.windowVol L / C.turnVol :=
  div_pos (C.wave_windowVol_pos hL) C.turnVol_pos

/-- The integral of an invariant function over the window is a multiple of the integral over the cross-section. -/
theorem setIntegral_window_eq (C : Domain) {L : ℝ} (hL : 0 < L) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Point → E} (hg : AEStronglyMeasurable g (volume.restrict {p | C.height p < 1}))
    (hinv : ∀ h, ∀ᵐ p ∂volume.restrict {p | C.height p < 1}, g (C.move h p) = g p) (hint : IntegrableOn g (C.window L)) :
    IntegrableOn g C.unitCell ∧ ∫ p in C.window L, g p = (C.windowVol L / C.turnVol) • ∫ p in C.unitCell, g p := by
  cases C with
  | channel Lx Lz => exact isChart_channel.integral_eq hL (Domain.ratio_pos .infiniteChannel hL) hg hinv hint
  | infiniteChannel => exact isChart_channel.integral_eq hL (Domain.ratio_pos .infiniteChannel hL) hg hinv hint
  | pipe Lx => exact isChart_pipe.integral_eq hL (Domain.ratio_pos .infinitePipe hL) hg hinv hint
  | infinitePipe => exact isChart_pipe.integral_eq hL (Domain.ratio_pos .infinitePipe hL) hg hinv hint

/-- The same for integrals in `ℝ≥0∞`. -/
theorem setLIntegral_window_eq (C : Domain) {L : ℝ} (hL : 0 < L) {g : Point → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict {p | C.height p < 1}))
    (hinv : ∀ h, ∀ᵐ p ∂volume.restrict {p | C.height p < 1}, g (C.move h p) = g p) :
    ∫⁻ p in C.window L, g p = ENNReal.ofReal (C.windowVol L / C.turnVol) * ∫⁻ p in C.unitCell, g p := by
  cases C with
  | channel Lx Lz => exact isChart_channel.lintegral_eq hL hg hinv
  | infiniteChannel => exact isChart_channel.lintegral_eq hL hg hinv
  | pipe Lx => exact isChart_pipe.lintegral_eq hL hg hinv
  | infinitePipe => exact isChart_pipe.lintegral_eq hL hg hinv

end ShearStability
