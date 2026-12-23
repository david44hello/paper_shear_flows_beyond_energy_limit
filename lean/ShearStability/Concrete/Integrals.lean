-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Defs.All
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration by parts on one box of periods
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- A real function has the periods of the domain. Without periods it has compact support instead. -/
def Domain.RepeatsScalar : Domain → (Point → ℝ) → Prop
  | .channel Lx Lz, ψ => (∀ p, ψ (p + (Lx, 0, 0)) = ψ p) ∧ ∀ p, ψ (p + (0, 0, Lz)) = ψ p
  | .pipe Lx, ψ => ∀ p, ψ (p + (Lx, 0, 0)) = ψ p
  | .infiniteChannel, ψ => HasCompactSupport ψ
  | .infinitePipe, ψ => HasCompactSupport ψ

theorem Domain.isOpen_cell (D : Domain) : IsOpen D.cell := by
  have hy : Continuous fun p : Point => |p.2.1| := by fun_prop
  have hr : Continuous fun p : Point => p.2.1 ^ 2 + p.2.2 ^ 2 := by fun_prop
  have hx : Continuous fun p : Point => p.1 := by fun_prop
  have hz : Continuous fun p : Point => p.2.2 := by fun_prop
  cases D with
  | channel Lx Lz =>
    exact (isOpen_Ioo.preimage hx).inter ((isOpen_lt hy continuous_const).inter (isOpen_Ioo.preimage hz))
  | pipe Lx => exact (isOpen_Ioo.preimage hx).inter (isOpen_lt hr continuous_const)
  | infiniteChannel => exact isOpen_lt hy continuous_const
  | infinitePipe => exact isOpen_lt hr continuous_const

theorem Domain.measurableSet_cell (D : Domain) : MeasurableSet D.cell := D.isOpen_cell.measurableSet

/-- A box of periods lies in a compact set. -/
theorem Domain.exists_isCompact_cell_subset (D : Domain) (hper : D.IsPeriodic) :
    ∃ K : Set Point, IsCompact K ∧ D.cell ⊆ K := by
  cases D with
  | channel Lx Lz =>
    refine ⟨Icc 0 Lx ×ˢ Icc (-1) 1 ×ˢ Icc 0 Lz, isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), ?_⟩
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    exact ⟨Ioo_subset_Icc_self hx, abs_le.1 hy.le, Ioo_subset_Icc_self hz⟩
  | pipe Lx =>
    refine ⟨Icc 0 Lx ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1, isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), ?_⟩
    rintro ⟨x, y, z⟩ ⟨hx, hyz⟩
    simp only at hyz
    refine ⟨Ioo_subset_Icc_self hx, abs_le.1 ?_, abs_le.1 ?_⟩
    · exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg z])
    · exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg y])
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

theorem Domain.volume_cell_lt_top (D : Domain) (hper : D.IsPeriodic) : volume D.cell < ⊤ := by
  obtain ⟨K, hK, hsub⟩ := D.exists_isCompact_cell_subset hper
  exact (measure_mono hsub).trans_lt hK.measure_lt_top

/-- An integral over a product vanishes if the inner integrals vanish. -/
theorem integral_prod_eq_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {κ : Measure β}
    [SFinite μ] [SFinite κ] {f : α × β → ℝ} (hf : ∀ x, ∫ y, f (x, y) ∂κ = 0) : ∫ p, f p ∂μ.prod κ = 0 := by
  by_cases hint : Integrable f (μ.prod κ)
  · rw [integral_prod _ hint]
    simp [hf]
  · exact integral_undef hint

/-- The same with the other order of integration. -/
theorem integral_prod_eq_zero' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {κ : Measure β}
    [SFinite μ] [SFinite κ] {f : α × β → ℝ} (hf : ∀ y, ∫ x, f (x, y) ∂μ = 0) : ∫ p, f p ∂μ.prod κ = 0 := by
  by_cases hint : Integrable f (μ.prod κ)
  · rw [integral_prod_symm _ hint]
    simp [hf]
  · exact integral_undef hint

theorem continuous_partialD {ψ : Point → ℝ} (hψ : ContDiff ℝ 1 ψ) (j : Fin 3) : Continuous (partialD j ψ) :=
  (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The fundamental theorem of calculus along a coordinate line. -/
theorem integral_line_eq_zero {ψ : Point → ℝ} (hψ : ContDiff ℝ 1 ψ) (j : Fin 3) {line : ℝ → Point}
    (hline : ∀ t, HasDerivAt line (axis j) t) {a b : ℝ} (hab : a ≤ b) (hends : ψ (line b) = ψ (line a)) :
    ∫ t in Ioo a b, partialD j ψ (line t) = 0 := by
  have hcont : Continuous line := continuous_iff_continuousAt.2 fun t => (hline t).continuousAt
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun t => ψ (line t)) (partialD j ψ (line t)) t := fun t _ =>
    ((hψ.differentiable one_ne_zero (line t)).hasFDerivAt).comp_hasDerivAt t (hline t)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_partialD hψ j).comp hcont).intervalIntegrable a b), hends, sub_self]

/-- The product of three intervals. -/
def box (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) : Set Point := Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂

theorem volume_restrict_box (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) : (volume : Measure Point).restrict (box a₀ b₀ a₁ b₁ a₂ b₂) =
    (volume.restrict (Ioo a₀ b₀)).prod ((volume.restrict (Ioo a₁ b₁)).prod (volume.restrict (Ioo a₂ b₂))) := by
  rw [box, Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_restrict, Measure.prod_restrict]

/-- The integral of a derivative over a box vanishes if the values on opposite faces agree. -/
theorem integral_box_partialD_eq_zero {ψ : Point → ℝ} (hψ : ContDiff ℝ 1 ψ) {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} (h₀ : a₀ ≤ b₀)
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (hx : ∀ y z, ψ (b₀, y, z) = ψ (a₀, y, z)) (hy : ∀ x z, ψ (x, b₁, z) = ψ (x, a₁, z))
    (hz : ∀ x y, ψ (x, y, b₂) = ψ (x, y, a₂)) (j : Fin 3) :
    ∫ p in box a₀ b₀ a₁ b₁ a₂ b₂, partialD j ψ p = 0 := by
  rw [volume_restrict_box]
  fin_cases j
  · refine integral_prod_eq_zero' fun q => ?_
    exact integral_line_eq_zero hψ 0 (line := fun t => (t, q))
      (fun t => (hasDerivAt_id t).prodMk (hasDerivAt_const t q)) h₀ (hx q.1 q.2)
  · refine integral_prod_eq_zero fun x => integral_prod_eq_zero' fun z => ?_
    exact integral_line_eq_zero hψ 1 (line := fun t => (x, t, z))
      (fun t => (hasDerivAt_const t x).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))) h₁ (hy x z)
  · refine integral_prod_eq_zero fun x => integral_prod_eq_zero fun y => ?_
    exact integral_line_eq_zero hψ 2 (line := fun t => (x, y, t))
      (fun t => (hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))) h₂ (hz x y)

theorem partialD_eq_zero_of_eventuallyEq {ψ : Point → ℝ} {p : Point} (h : ψ =ᶠ[𝓝 p] fun _ => 0) (j : Fin 3) :
    partialD j ψ p = 0 := by
  rw [partialD, h.fderiv_eq]
  simp

/-- The integral of a derivative over one box vanishes. -/
theorem integral_partialD_eq_zero (D : Domain) (hD : D.PosPeriods) (hper : D.IsPeriodic) {ψ : Point → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hrep : D.RepeatsScalar ψ) (hwall : ∃ ρ < 1, ∀ p, ρ ≤ D.height p → ψ p = 0) (j : Fin 3) :
    ∫ p, partialD j ψ p ∂D.boxMeasure = 0 := by
  obtain ⟨ρ, hρ, hzero⟩ := hwall
  cases D with
  | channel Lx Lz =>
    have hcell : (Domain.channel Lx Lz).cell = box 0 Lx (-1) 1 0 Lz := by
      ext ⟨x, y, z⟩
      simp [Domain.cell, box, abs_lt]
    rw [Domain.boxMeasure, hcell]
    refine integral_box_partialD_eq_zero hψ hD.1.le (by norm_num) hD.2.le (fun y z => ?_) (fun x z => ?_)
      (fun x y => ?_) j
    · simpa using hrep.1 (0, y, z)
    · rw [hzero (x, 1, z) (by simpa [Domain.height] using hρ.le),
        hzero (x, -1, z) (by simpa [Domain.height] using hρ.le)]
    · simpa using hrep.2 (x, y, 0)
  | pipe Lx =>
    have hsub : (Domain.pipe Lx).cell ⊆ box 0 Lx (-1) 1 (-1) 1 := by
      rintro ⟨x, y, z⟩ ⟨hx, hyz⟩
      simp only at hyz
      refine ⟨hx, abs_lt.1 ?_, abs_lt.1 ?_⟩
      · exact (sq_lt_one_iff_abs_lt_one y).1 (by nlinarith [sq_nonneg z])
      · exact (sq_lt_one_iff_abs_lt_one z).1 (by nlinarith [sq_nonneg y])
    have hbox : MeasurableSet (box 0 Lx (-1) 1 (-1) 1) :=
      measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
    have hout : ∀ p ∈ box 0 Lx (-1) 1 (-1) 1 \ (Domain.pipe Lx).cell, partialD j ψ p = 0 := by
      rintro p ⟨hp, hnot⟩
      refine partialD_eq_zero_of_eventuallyEq ?_ j
      have hge : 1 ≤ p.2.1 ^ 2 + p.2.2 ^ 2 := by
        by_contra hlt
        exact hnot ⟨hp.1, not_le.1 hlt⟩
      have hheight : ρ < (Domain.pipe Lx).height p := hρ.trans_le (Real.one_le_sqrt.2 hge)
      have hcont : Continuous (Domain.pipe Lx).height := by
        change Continuous fun p : Point => √(p.2.1 ^ 2 + p.2.2 ^ 2)
        fun_prop
      filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hheight] with q hq using hzero q (le_of_lt hq)
    have hface : ∀ p : Point, 1 ≤ p.2.1 ^ 2 + p.2.2 ^ 2 → ψ p = 0 := fun p hp =>
      hzero p (hρ.le.trans (Real.one_le_sqrt.2 hp))
    rw [Domain.boxMeasure, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hbox hsub hout]
    refine integral_box_partialD_eq_zero hψ hD.le (by norm_num) (by norm_num) (fun y z => ?_) (fun x z => ?_)
      (fun x y => ?_) j
    · simpa using hrep (0, y, z)
    · rw [hface (x, 1, z) (by simp [sq_nonneg]), hface (x, -1, z) (by simp [sq_nonneg])]
    · rw [hface (x, y, 1) (by simp [sq_nonneg]), hface (x, y, -1) (by simp [sq_nonneg])]
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

end ShearStability
