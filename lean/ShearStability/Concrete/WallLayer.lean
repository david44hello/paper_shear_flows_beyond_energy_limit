-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Compactness
public import ShearStability.Concrete.WallCutoff

/-!
# The square integral of a field over a thin layer at the walls

A field that vanishes at the walls has the square integral `O(δ²) ‖∇φ‖²` over the layer in which the square of the
height is at least `1 - δ`. In the pipe the layer is the union of a part with `|y| ≥ 1/2` and a part with `|z| ≥ 1/2`.
In each part the wall is reached along the coordinate line, so no polar coordinates are needed.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function that vanishes at a point of an interval of length `δ`. -/
theorem lintegral_short_interval_le {g : ℝ → E} (hg : ContDiff ℝ 1 g) {a b c δ : ℝ} (hab : b - a = δ)
    (hc : c ∈ Icc a b) (h0 : g c = 0) (hsub : Ioc a b ⊆ Ioc (-1 : ℝ) 1) :
    ∫⁻ r in Icc a b, ‖g r‖ₑ ^ 2 ≤ ENNReal.ofReal δ ^ 2 * ∫⁻ r in Ioc (-1 : ℝ) 1, ‖deriv g r‖ₑ ^ 2 := by
  have hconst : ∫⁻ r in Icc a b, ‖g r‖ₑ ^ 2 ≤ ∫⁻ _ in Icc a b,
      ENNReal.ofReal δ * ∫⁻ r in Ioc (-1 : ℝ) 1, ‖deriv g r‖ₑ ^ 2 := by
    refine setLIntegral_mono measurable_const fun s hs => ?_
    have h := enorm_sub_sq_le hg hs hc
    rw [h0, sub_zero, hab] at h
    exact h.trans (by gcongr)
  refine hconst.trans (le_of_eq ?_)
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, hab]
  ring

/-- The part of a coordinate line in the layer. The line meets the wall at `b` and `-b`. -/
theorem lintegral_line_layer_le {g : ℝ → E} (hg : ContDiff ℝ 1 g) {b δ : ℝ} (hb1 : b ≤ 1) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 2) (h₁ : g b = 0) (h₂ : g (-b) = 0) {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : ∀ s ∈ S, 1 / 2 ≤ |s| ∧ |s| ≤ b ∧ b ^ 2 - δ ≤ s ^ 2) :
    ∫⁻ r in Ioc (-1 : ℝ) 1, S.indicator (fun r => ‖g r‖ₑ ^ 2) r
      ≤ 2 * ENNReal.ofReal δ ^ 2 * ∫⁻ r in Ioc (-1 : ℝ) 1, ‖deriv g r‖ₑ ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp
  have hb : 1 / 2 ≤ b := (hsub s₀ hs₀).1.trans (hsub s₀ hs₀).2.1
  have hcover : S ⊆ Icc (b - δ) b ∪ Icc (-b) (-b + δ) := by
    intro s hs
    obtain ⟨k₁, k₂, k₃⟩ := hsub s hs
    have hdist : b - |s| ≤ δ := by
      have hsq : (b - |s|) * (b + |s|) ≤ δ := by
        have := sq_abs s
        nlinarith
      nlinarith
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h] at k₂ hdist
      exact Or.inl ⟨by linarith, k₂⟩
    · rw [abs_of_nonpos h] at k₂ hdist
      exact Or.inr ⟨by linarith, by linarith⟩
  calc ∫⁻ r in Ioc (-1 : ℝ) 1, S.indicator (fun r => ‖g r‖ₑ ^ 2) r
      ≤ ∫⁻ r, S.indicator (fun r => ‖g r‖ₑ ^ 2) r := setLIntegral_le_lintegral _ _
    _ = ∫⁻ r in S, ‖g r‖ₑ ^ 2 := lintegral_indicator hS _
    _ ≤ ∫⁻ r in Icc (b - δ) b ∪ Icc (-b) (-b + δ), ‖g r‖ₑ ^ 2 := lintegral_mono_set hcover
    _ ≤ (∫⁻ r in Icc (b - δ) b, ‖g r‖ₑ ^ 2) + ∫⁻ r in Icc (-b) (-b + δ), ‖g r‖ₑ ^ 2 := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal δ ^ 2 * (∫⁻ r in Ioc (-1 : ℝ) 1, ‖deriv g r‖ₑ ^ 2)
        + ENNReal.ofReal δ ^ 2 * ∫⁻ r in Ioc (-1 : ℝ) 1, ‖deriv g r‖ₑ ^ 2 := by
      refine add_le_add ?_ ?_
      · exact lintegral_short_interval_le hg (by ring) ⟨by linarith, le_rfl⟩ h₁
          (Ioc_subset_Ioc (by linarith) hb1)
      · exact lintegral_short_interval_le hg (by ring) ⟨le_rfl, by linarith⟩ h₂
          (Ioc_subset_Ioc (by linarith) (by linarith))
    _ = _ := by ring

end Line

section Slices

variable {G W : Point → ℝ≥0∞} {c : ℝ≥0∞}

/-- An inequality on all lines in the direction `y` holds on the box. -/
theorem lintegral_le_of_slices_y (hG : Measurable G) (hW : Measurable W) (I J K : Set ℝ)
    (h : ∀ x z, ∫⁻ y in J, G (x, y, z) ≤ c * ∫⁻ y in J, W (x, y, z)) :
    ∫⁻ p in I ×ˢ J ×ˢ K, G p ≤ c * ∫⁻ p in I ×ˢ J ×ˢ K, W p := by
  rw [volume_restrict_outerBox, lintegral_prod _ hG.aemeasurable, lintegral_prod _ hW.aemeasurable,
    ← lintegral_const_mul _ hW.lintegral_prod_right']
  refine lintegral_mono fun x => ?_
  have hGx : Measurable fun q : ℝ × ℝ => G (x, q) := hG.comp measurable_prodMk_left
  have hWx : Measurable fun q : ℝ × ℝ => W (x, q) := hW.comp measurable_prodMk_left
  change ∫⁻ q, G (x, q) ∂_ ≤ c * ∫⁻ q, W (x, q) ∂_
  rw [lintegral_prod_symm _ hGx.aemeasurable, lintegral_prod_symm _ hWx.aemeasurable,
    ← lintegral_const_mul _ hWx.lintegral_prod_left']
  exact lintegral_mono fun z => h x z

/-- An inequality on all lines in the direction `z` holds on the box. -/
theorem lintegral_le_of_slices_z (hG : Measurable G) (hW : Measurable W) (I J K : Set ℝ)
    (h : ∀ x y, ∫⁻ z in K, G (x, y, z) ≤ c * ∫⁻ z in K, W (x, y, z)) :
    ∫⁻ p in I ×ˢ J ×ˢ K, G p ≤ c * ∫⁻ p in I ×ˢ J ×ˢ K, W p := by
  rw [volume_restrict_outerBox, lintegral_prod _ hG.aemeasurable, lintegral_prod _ hW.aemeasurable,
    ← lintegral_const_mul _ hW.lintegral_prod_right']
  refine lintegral_mono fun x => ?_
  have hGx : Measurable fun q : ℝ × ℝ => G (x, q) := hG.comp measurable_prodMk_left
  have hWx : Measurable fun q : ℝ × ℝ => W (x, q) := hW.comp measurable_prodMk_left
  change ∫⁻ q, G (x, q) ∂_ ≤ c * ∫⁻ q, W (x, q) ∂_
  rw [lintegral_prod _ hGx.aemeasurable, lintegral_prod _ hWx.aemeasurable,
    ← lintegral_const_mul _ hWx.lintegral_prod_right']
  exact lintegral_mono fun y => h x y

end Slices

/-! ## The layer -/

/-- The points of the box in the layer at the walls. -/
def Domain.layer (D : Domain) (δ : ℝ) : Set Point := {p | p ∈ D.cell ∧ 1 - δ ≤ D.wallSq (D.wallCoord p)}

theorem Domain.measurableSet_layer (D : Domain) (δ : ℝ) : MeasurableSet (D.layer δ) :=
  D.measurableSet_cell.inter
    (isClosed_le continuous_const (D.contDiff_wallSq.continuous.comp D.contDiff_wallCoord.continuous)).measurableSet

theorem WallField.eq_zero_of_wallSq {D : Domain} {φ : Point → Vec} (hφ : WallField D φ) {p : Point}
    (hp : 1 ≤ D.wallSq (D.wallCoord p)) : φ p = 0 :=
  hφ.eq_zero (not_lt.1 fun h => absurd ((D.mem_region_iff p).1 h) (not_lt.2 hp))

/-- The layer in the channel. -/
theorem lintegral_layer_channel_le {Lx Lz δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {φ : Point → Vec}
    (hφ : WallField (.channel Lx Lz) φ) : ∫⁻ p in (Domain.channel Lx Lz).layer δ, ‖φ p‖ₑ ^ 2 ≤
      4 * ENNReal.ofReal δ ^ 2 * ∫⁻ p in Ioc 0 Lx ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc 0 Lz, ‖gradient φ p‖ₑ ^ 2 := by
  borelize Vec
  have hB := derivBound_gradient hφ.smooth
  have hcont := hφ.smooth.continuous
  have hF : Measurable fun p => ‖φ p‖ₑ ^ 2 := by fun_prop
  have hA := (Domain.channel Lx Lz).measurableSet_layer δ
  have hsub : (Domain.channel Lx Lz).layer δ ⊆ Ioc 0 Lx ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc 0 Lz := by
    rintro p ⟨⟨k₁, k₂, k₃⟩, -⟩
    exact ⟨Ioo_subset_Ioc_self k₁, Ioo_subset_Ioc_self (abs_lt.1 k₂), Ioo_subset_Ioc_self k₃⟩
  rw [← inter_eq_left.2 hsub, ← Measure.restrict_restrict hA, ← lintegral_indicator hA]
  refine lintegral_le_of_slices_y (hF.indicator hA) hB.measurable _ _ _ fun x z => ?_
  have hline : ContDiff ℝ 1 fun s => φ (x, s, z) := hφ.smooth.comp (by fun_prop)
  have h := lintegral_line_layer_le hline (b := 1) le_rfl hδ hδ' (hφ.eq_zero_of_wallSq (by simp [Domain.wallSq,
    Domain.wallCoord])) (hφ.eq_zero_of_wallSq (by simp [Domain.wallSq, Domain.wallCoord]))
    (S := (fun s => ((x, s, z) : Point)) ⁻¹' (Domain.channel Lx Lz).layer δ) (hA.preimage (by fun_prop)) (by
      rintro s ⟨⟨-, k₂, -⟩, k₄⟩
      change |s| < 1 at k₂
      change 1 - δ ≤ s ^ 2 at k₄
      refine ⟨?_, k₂.le, by linarith⟩
      by_contra hlt
      have := sq_abs s
      nlinarith [abs_nonneg s])
  refine h.trans ?_
  exact mul_le_mul' (by gcongr; norm_num) (lintegral_mono fun r => hB.second x r z)

/-- A point of the layer in the pipe has a large coordinate `y` or a large coordinate `z`. -/
theorem lintegral_layer_pipe_le {Lx δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {φ : Point → Vec}
    (hφ : WallField (.pipe Lx) φ) : ∫⁻ p in (Domain.pipe Lx).layer δ, ‖φ p‖ₑ ^ 2 ≤
      4 * ENNReal.ofReal δ ^ 2 * ∫⁻ p in Ioc 0 Lx ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1, ‖gradient φ p‖ₑ ^ 2 := by
  borelize Vec
  have hB := derivBound_gradient hφ.smooth
  have hcont := hφ.smooth.continuous
  have hF : Measurable fun p => ‖φ p‖ₑ ^ 2 := by fun_prop
  have hA := (Domain.pipe Lx).measurableSet_layer δ
  have hsub : (Domain.pipe Lx).layer δ ⊆ Ioc 0 Lx ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1 := by
    rintro p ⟨⟨k₁, k₂⟩, -⟩
    refine ⟨Ioo_subset_Ioc_self k₁, Ioo_subset_Ioc_self (abs_lt.1 ?_), Ioo_subset_Ioc_self (abs_lt.1 ?_)⟩
    · exact (sq_lt_one_iff_abs_lt_one _).1 (by nlinarith [sq_nonneg p.2.2])
    · exact (sq_lt_one_iff_abs_lt_one _).1 (by nlinarith [sq_nonneg p.2.1])
  have hAy : MeasurableSet ((Domain.pipe Lx).layer δ ∩ {p | 1 / 2 ≤ |p.2.1|}) :=
    hA.inter (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hAz : MeasurableSet ((Domain.pipe Lx).layer δ ∩ {p | 1 / 2 ≤ |p.2.2|}) :=
    hA.inter (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hwall : ∀ {t : ℝ}, 0 ≤ 1 - t ^ 2 → 1 ≤ √(1 - t ^ 2) ^ 2 + t ^ 2 := fun ht => by
    rw [Real.sq_sqrt ht]
    linarith
  have hroot : ∀ t : ℝ, √(1 - t ^ 2) ≤ 1 := fun t => Real.sqrt_le_one.2 (by linarith [sq_nonneg t])
  have hcover : (Domain.pipe Lx).layer δ ⊆ ((Domain.pipe Lx).layer δ ∩ {p | 1 / 2 ≤ |p.2.1|}) ∪
      ((Domain.pipe Lx).layer δ ∩ {p | 1 / 2 ≤ |p.2.2|}) := by
    intro p hp
    by_contra hnot
    have k₁ : |p.2.1| < 1 / 2 := not_le.1 fun h => hnot (Or.inl ⟨hp, h⟩)
    have k₂ : |p.2.2| < 1 / 2 := not_le.1 fun h => hnot (Or.inr ⟨hp, h⟩)
    have k₃ : 1 - δ ≤ p.2.1 ^ 2 + p.2.2 ^ 2 := hp.2
    rw [← sq_abs p.2.1, ← sq_abs p.2.2] at k₃
    nlinarith [abs_nonneg p.2.1, abs_nonneg p.2.2]
  -- The estimate on a line that meets the wall.
  have hslice : ∀ (g : ℝ → Vec) (t : ℝ) (S : Set ℝ), ContDiff ℝ 1 g → MeasurableSet S →
      (0 ≤ 1 - t ^ 2 → g √(1 - t ^ 2) = 0 ∧ g (-√(1 - t ^ 2)) = 0) →
      (∀ s ∈ S, 1 / 2 ≤ |s| ∧ s ^ 2 + t ^ 2 < 1 ∧ 1 - δ ≤ s ^ 2 + t ^ 2) →
      ∫⁻ r in Ioc (-1 : ℝ) 1, S.indicator (fun r => ‖g r‖ₑ ^ 2) r
        ≤ 2 * ENNReal.ofReal δ ^ 2 * ∫⁻ r in Ioc (-1 : ℝ) 1, ‖deriv g r‖ₑ ^ 2 := by
    intro g t S hg hS h0 hmem
    by_cases ht : 0 ≤ 1 - t ^ 2
    · refine lintegral_line_layer_le hg (hroot t) hδ hδ' (h0 ht).1 (h0 ht).2 hS fun s hs => ?_
      obtain ⟨k₁, k₂, k₃⟩ := hmem s hs
      refine ⟨k₁, Real.abs_le_sqrt (by linarith), ?_⟩
      rw [Real.sq_sqrt ht]
      linarith
    · have hempty : S = ∅ := eq_empty_of_forall_notMem fun s hs => ht (by
        nlinarith [(hmem s hs).2.1, sq_nonneg s])
      simp [hempty]
  have hy : ∫⁻ p in (Domain.pipe Lx).layer δ ∩ {p | 1 / 2 ≤ |p.2.1|}, ‖φ p‖ₑ ^ 2 ≤ 2 * ENNReal.ofReal δ ^ 2 *
      ∫⁻ p in Ioc 0 Lx ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1, ‖gradient φ p‖ₑ ^ 2 := by
    rw [← inter_eq_left.2 (inter_subset_left.trans hsub), ← Measure.restrict_restrict hAy, ← lintegral_indicator hAy]
    refine lintegral_le_of_slices_y (hF.indicator hAy) hB.measurable _ _ _ fun x z => ?_
    refine (hslice (fun s => φ (x, s, z)) z
      ((fun s => ((x, s, z) : Point)) ⁻¹' ((Domain.pipe Lx).layer δ ∩ {p | 1 / 2 ≤ |p.2.1|}))
      (hφ.smooth.comp (by fun_prop)) (hAy.preimage (by fun_prop)) (fun hz => ⟨?_, ?_⟩) ?_).trans ?_
    · exact hφ.eq_zero_of_wallSq (hwall hz)
    · refine hφ.eq_zero_of_wallSq ?_
      change 1 ≤ (-√(1 - z ^ 2)) ^ 2 + z ^ 2
      rw [neg_sq]
      exact hwall hz
    · rintro s ⟨⟨⟨-, k₂⟩, k₃⟩, k₁⟩
      exact ⟨k₁, k₂, k₃⟩
    · exact mul_le_mul' le_rfl (lintegral_mono fun r => hB.second x r z)
  have hz : ∫⁻ p in (Domain.pipe Lx).layer δ ∩ {p | 1 / 2 ≤ |p.2.2|}, ‖φ p‖ₑ ^ 2 ≤ 2 * ENNReal.ofReal δ ^ 2 *
      ∫⁻ p in Ioc 0 Lx ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1, ‖gradient φ p‖ₑ ^ 2 := by
    rw [← inter_eq_left.2 (inter_subset_left.trans hsub), ← Measure.restrict_restrict hAz, ← lintegral_indicator hAz]
    refine lintegral_le_of_slices_z (hF.indicator hAz) hB.measurable _ _ _ fun x y => ?_
    refine (hslice (fun s => φ (x, y, s)) y
      ((fun s => ((x, y, s) : Point)) ⁻¹' ((Domain.pipe Lx).layer δ ∩ {p | 1 / 2 ≤ |p.2.2|}))
      (hφ.smooth.comp (by fun_prop)) (hAz.preimage (by fun_prop)) (fun hy => ⟨?_, ?_⟩) ?_).trans ?_
    · refine hφ.eq_zero_of_wallSq ?_
      change 1 ≤ y ^ 2 + √(1 - y ^ 2) ^ 2
      rw [add_comm]
      exact hwall hy
    · refine hφ.eq_zero_of_wallSq ?_
      change 1 ≤ y ^ 2 + (-√(1 - y ^ 2)) ^ 2
      rw [neg_sq, add_comm]
      exact hwall hy
    · rintro s ⟨⟨⟨-, k₂⟩, k₃⟩, k₁⟩
      change y ^ 2 + s ^ 2 < 1 at k₂
      change 1 - δ ≤ y ^ 2 + s ^ 2 at k₃
      exact ⟨k₁, by linarith, by linarith⟩
    · exact mul_le_mul' le_rfl (lintegral_mono fun r => hB.third x y r)
  calc _ ≤ _ := lintegral_mono_set hcover
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ _ := add_le_add hy hz
    _ = _ := by ring

/-- The square integral over the layer is at most `4 δ² ‖∇φ‖²`. -/
theorem lintegral_layer_le (D : Domain) (hper : D.IsPeriodic) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {w : Pair D} {φ : Point → Vec} (hφ : WallField D φ) (hw : w.snd =ᵐ[D.boxMeasure] gradient φ) :
    ∫⁻ p in D.layer δ, ‖φ p‖ₑ ^ 2 ≤ 4 * ENNReal.ofReal δ ^ 2 * ‖w.snd‖ₑ ^ 2 := by
  have hne : ∀ c : ℝ, ∀ᵐ x : ℝ, x ≠ c := fun c => by simp [ae_iff]
  have hfst : ∀ c : ℝ, ∀ᵐ p : Point, p.1 ≠ c := fun c => Measure.quasiMeasurePreserving_fst.ae (hne c)
  have hsnd : ∀ c : ℝ, ∀ᵐ p : Point, p.2.2 ≠ c := fun c =>
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (hne c))
  cases D with
  | channel Lx Lz =>
    refine (lintegral_layer_channel_le hδ hδ' hφ).trans ?_
    gcongr
    refine lintegral_gradient_le ?_ hφ hw
    filter_upwards [hfst Lx, hsnd Lz] with p hp₁ hp₃ hp hcell
    by_contra hlt
    exact hcell ⟨⟨hp.1.1, lt_of_le_of_ne hp.1.2 hp₁⟩, not_le.1 hlt, ⟨hp.2.2.1, lt_of_le_of_ne hp.2.2.2 hp₃⟩⟩
  | pipe Lx =>
    refine (lintegral_layer_pipe_le hδ hδ' hφ).trans ?_
    gcongr
    refine lintegral_gradient_le ?_ hφ hw
    filter_upwards [hfst Lx] with p hp₁ hp hcell
    by_contra hlt
    exact hcell ⟨⟨hp.1.1, lt_of_le_of_ne hp.1.2 hp₁⟩, sqrt_lt_one_iff.1 (not_le.1 hlt)⟩
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

end ShearStability
