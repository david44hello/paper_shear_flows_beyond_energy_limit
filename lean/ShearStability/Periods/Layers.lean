-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.FreeTest
public import ShearStability.Periods.Motion
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.ToIntervalMod

/-!
# How often a window covers the box of periods

The window, moved to the place `h` and folded into the box of periods, covers every point of the box finitely often. The number of layers over a
point, summed over all places, does not depend on the point: it is the volume of the window in the long directions.
-/

@[expose] public section

namespace ShearStability.Layers

open MeasureTheory Set Filter Topology LocalEq
open scoped ContDiff ENNReal

variable {C D : Domain} {ι : Type} {v : ι → Point}

/-! ## Unfolding for functions with values in `[0, ∞]` -/

theorem countable_index (T : Tiling D v) : Countable ι := by
  have h : (⋃ k : ℕ, {n | v n ∈ Metric.closedBall (0 : Point) k}) = univ := by
    refine eq_univ_of_forall fun n => ?_
    obtain ⟨k, hk⟩ := exists_nat_ge ‖v n‖
    exact mem_iUnion.2 ⟨k, by simpa using hk⟩
  rw [← countable_univ_iff, ← h]
  exact countable_iUnion fun k => (T.finite _ (isCompact_closedBall 0 k)).countable

theorem lintegral_unfold (T : Tiling D v) {A : Point → ℝ≥0∞} (hA : Measurable A) :
    ∫⁻ q in D.region, A q = ∫⁻ p in D.cell, ∑' n, A (p + v n) := by
  have := countable_index T
  have := isAddRightInvariant_volume
  let U : ι → Set Point := fun n => {q | q - v n ∈ D.cell}
  have hU : ∀ n, MeasurableSet (U n) := fun n => D.measurableSet_cell.preimage (measurable_id.sub_const (v n))
  have hpre : ∀ n, (fun p : Point => p + v n) ⁻¹' U n = D.cell := fun n => by
    ext p
    simp [U]
  have hdisj : Pairwise (Function.onFun Disjoint U) := fun m n hmn => by
    refine Set.disjoint_left.2 fun q hm hn => hmn (T.inj ?_)
    have h₁ := T.wrap_add _ hm m
    have h₂ := T.wrap_add _ hn n
    rw [sub_add_cancel] at h₁ h₂
    exact sub_right_injective (h₁.symm.trans h₂)
  have hae : D.region =ᵐ[volume] ⋃ n, U n := by
    filter_upwards [T.cover] with q hq
    refine propext ⟨fun h => mem_iUnion.2 (hq h), fun h => ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 h
    exact mem_region_of_sub_mem_cell T hn
  have hshift : ∀ n, Measurable fun p => A (p + v n) := fun n => hA.comp (measurable_id.add_const (v n))
  rw [setLIntegral_congr hae, lintegral_iUnion hU hdisj, lintegral_tsum fun n => (hshift n).aemeasurable]
  refine tsum_congr fun n => ?_
  rw [← (measurePreserving_add_right volume (v n)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (v n)), hpre n]

/-! ## The motion and the box -/

theorem continuous_move_uncurry (C : Domain) : Continuous fun x : (ℝ × ℝ) × Point => C.move x.1 x.2 := by
  have h₁ : Continuous fun x : (ℝ × ℝ) × Point => x.2 + ((x.1.1, 0, x.1.2) : Point) := by fun_prop
  have h₂ : Continuous fun x : (ℝ × ℝ) × Point => rotatePoint x.1.2 (x.2 + ((x.1.1, 0, 0) : Point)) := by
    unfold rotatePoint
    fun_prop
  cases C
  · exact h₁
  · exact h₂
  · exact h₁
  · exact h₂

theorem measurable_wrap (D : Domain) : Measurable D.wrap := by
  cases D with
  | channel Lx Lz =>
    exact ((measurable_fst.div_const Lx).fract.mul_const Lx).prodMk (measurable_snd.fst.prodMk
      ((measurable_snd.snd.div_const Lz).fract.mul_const Lz))
  | pipe Lx => exact ((measurable_fst.div_const Lx).fract.mul_const Lx).prodMk measurable_snd
  | infiniteChannel => exact measurable_id
  | infinitePipe => exact measurable_id

theorem measurable_fold (C D : Domain) (h : ℝ × ℝ) : Measurable fun p => D.wrap (C.move h p) :=
  (measurable_wrap D).comp (LocalEq.continuous_move C h).measurable

theorem measurable_fold_uncurry (C D : Domain) : Measurable fun x : (ℝ × ℝ) × Point => D.wrap (C.move x.1 x.2) :=
  (measurable_wrap D).comp (continuous_move_uncurry C).measurable

theorem measurableSet_window (C : Domain) (L : ℝ) : MeasurableSet (C.window L) := by
  have h₁ : MeasurableSet {p : Point | |p.1| < L} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h₂ : MeasurableSet C.region := C.isOpen_region.measurableSet
  have h₃ : MeasurableSet {p : Point | |p.2.2| < L} := measurableSet_lt (by fun_prop) (by fun_prop)
  by_cases hC : C.IsPipe
  · convert h₁.inter h₂ using 1
    ext p
    simp [Domain.window, Domain.region, hC]
  · convert h₁.inter (h₂.inter h₃) using 1
    ext p
    simp [Domain.window, Domain.region, hC]

theorem window_subset (C : Domain) (L : ℝ) : C.window L ⊆ Metric.closedBall 0 (max L 1) := by
  rintro p ⟨h₁, h₂, h₃⟩
  have h : |p.2.1| ≤ 1 ∧ |p.2.2| ≤ max L 1 := by
    by_cases hC : C.IsPipe
    · obtain ⟨ha, hb⟩ := abs_le_height_pipe hC p
      exact ⟨ha.trans h₂.le, (hb.trans h₂.le).trans (le_max_right _ _)⟩
    · rw [← abs_le_height_channel hC p]
      exact ⟨h₂.le, (h₃ hC).le.trans (le_max_left _ _)⟩
  rw [mem_closedBall_zero_iff]
  exact max_le (h₁.le.trans (le_max_left _ _)) (max_le (h.1.trans (le_max_right _ _)) h.2)

/-- The point `q` in the window of the place `h`. -/
theorem move_neg_mem_window (C : Domain) (L : ℝ) (h : ℝ × ℝ) (q : Point) : C.move (-h) q ∈ C.window L ↔
    |q.1 - h.1| < L ∧ C.height q < 1 ∧ (¬ C.IsPipe → |q.2.2 - h.2| < L) := by
  rw [Domain.window, mem_setOf_eq, LocalEq.height_move]
  cases C <;> simp [Domain.move, Domain.IsPipe, rotatePoint, sub_eq_add_neg]

/-! ## The number of layers -/

/-- The number of points of the window at the place `h` that are folded onto the point `p` of the box. -/
noncomputable def layer (C : Domain) (L : ℝ) (v : ι → Point) (h : ℝ × ℝ) (p : Point) : ℝ≥0∞ :=
  ∑' n, (C.window L).indicator (fun _ => 1) (C.move (-h) (p + v n))

theorem measurable_layer [Countable ι] (C : Domain) (L : ℝ) (v : ι → Point) :
    Measurable fun x : (ℝ × ℝ) × Point => layer C L v x.1 x.2 := by
  refine Measurable.ennreal_tsum fun n => ?_
  refine (measurable_const.indicator (measurableSet_window C L)).comp ?_
  exact ((continuous_move_uncurry C).comp
    ((by fun_prop : Continuous fun x : (ℝ × ℝ) × Point => ((-x.1, x.2 + v n) : (ℝ × ℝ) × Point)))).measurable

/-- An integral over the window at the place `h` as an integral over the box. -/
theorem lintegral_window (T : Tiling D v) (hk : D.IsPipe ↔ C.IsPipe) (L : ℝ) (h : ℝ × ℝ) {g : Point → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p in C.window L, g (D.wrap (C.move h p)) = ∫⁻ p in D.cell, g p * layer C L v h p := by
  classical
  let A : Point → ℝ≥0∞ := fun q => (C.window L).indicator (fun _ => 1) (C.move (-h) q) * g (D.wrap q)
  have hA : Measurable A := ((measurable_const.indicator (measurableSet_window C L)).comp
    (LocalEq.continuous_move C (-h)).measurable).mul (hg.comp (measurable_wrap D))
  have h₁ : ∫⁻ p in C.window L, g (D.wrap (C.move h p)) = ∫⁻ q, A q := by
    rw [← (measurePreserving_move C h).lintegral_comp hA, ← lintegral_indicator (measurableSet_window C L)]
    refine lintegral_congr fun p => ?_
    simp only [A, move_neg_move, indicator_apply]
    split_ifs <;> simp
  have h₂ : ∫⁻ q, A q = ∫⁻ q in D.region, A q := by
    rw [← lintegral_indicator D.isOpen_region.measurableSet]
    refine lintegral_congr fun q => ?_
    by_cases hq : q ∈ D.region
    · rw [indicator_of_mem hq]
    · rw [indicator_of_notMem hq]
      have hq' : C.move (-h) q ∉ C.window L := fun hw => hq (by
        rw [Domain.region, mem_setOf_eq, ← height_eq hk]
        exact ((move_neg_mem_window C L h q).1 hw).2.1)
      simp only [A, indicator_of_notMem hq', zero_mul]
  rw [h₁, h₂, lintegral_unfold T hA]
  refine setLIntegral_congr_fun D.measurableSet_cell fun p hp => ?_
  simp only [A, T.wrap_add p hp]
  rw [ENNReal.tsum_mul_right, mul_comm]
  rfl

/-- The number of layers is bounded as long as the place stays in a compact set. -/
theorem exists_layer_le (T : Tiling D v) (C : Domain) (L : ℝ) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ h ∈ K, ∀ p ∈ D.cell, layer C L v h p ≤ N := by
  classical
  have hB := (hK.prod (isCompact_closedBall (0 : Point) (max L 1))).image (continuous_move_uncurry C)
  refine ⟨(T.finite_cell _ hB).toFinset.card, fun h hh p hp => ?_⟩
  rw [layer, tsum_eq_sum (s := (T.finite_cell _ hB).toFinset) fun n hn => ?_]
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun n _ => ?_).trans_eq (by simp)
    exact indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le
  · refine indicator_of_notMem (fun hw => hn ((T.finite_cell _ hB).mem_toFinset.2 ⟨p, hp, ?_⟩)) _
    exact ⟨(h, C.move (-h) (p + v n)), ⟨hh, window_subset C L hw⟩, move_move_neg C h _⟩

/-! ## The sum over all places -/

theorem sum_line {c : ℝ} (hc : 0 < c) (x L : ℝ) :
    ∑' m : ℤ, volume (Ioc 0 c ∩ {t : ℝ | |x + m * c - t| < L}) = ENNReal.ofReal (2 * L) := by
  have h₁ : ∀ m : ℤ, volume (Ioc 0 c ∩ {t : ℝ | |x + m * c - t| < L})
      = volume (Ioc ((0 : ℝ) + (-m : ℤ) • c) (0 + ((-m : ℤ) + 1) • c) ∩ Ioo (x - L) (x + L)) := fun m => by
    rw [← measure_preimage_add_right volume (m * c : ℝ) (Ioc 0 c ∩ {t : ℝ | |x + m * c - t| < L})]
    congr 1
    ext t
    simp only [mem_preimage, mem_inter_iff, mem_Ioc, mem_setOf_eq, mem_Ioo, zsmul_eq_mul, abs_lt]
    push_cast
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have h₂ := (Equiv.neg ℤ).tsum_eq fun m : ℤ => volume (Ioc ((0 : ℝ) + m • c) (0 + (m + 1) • c) ∩ Ioo (x - L) (x + L))
  simp only [Equiv.neg_apply] at h₂
  rw [tsum_congr h₁, h₂, ← measure_iUnion ?_ fun m => measurableSet_Ioc.inter measurableSet_Ioo, ← iUnion_inter,
    iUnion_Ioc_add_zsmul hc, univ_inter, Real.volume_Ioo]
  · congr 1
    ring
  · exact fun m n hmn => (Set.pairwise_disjoint_Ioc_add_zsmul (0 : ℝ) c hmn).mono inter_subset_left inter_subset_left

theorem volume_line (x L : ℝ) : volume {t : ℝ | |x - t| < L} = ENNReal.ofReal (2 * L) := by
  have h : {t : ℝ | |x - t| < L} = Ioo (x - L) (x + L) := by
    ext t
    simp only [mem_setOf_eq, mem_Ioo, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h, Real.volume_Ioo]
  congr 1
  ring

theorem lintegral_layer [Countable ι] (C D : Domain) (L : ℝ) (v : ι → Point) (p : Point) :
    ∫⁻ h in D.places, layer C L v h p = ∑' n, volume ({h | C.move (-h) (p + v n) ∈ C.window L} ∩ D.places) := by
  have hset : ∀ n, MeasurableSet {h : ℝ × ℝ | C.move (-h) (p + v n) ∈ C.window L} := fun n =>
    (measurableSet_window C L).preimage ((continuous_move_uncurry C).comp
      (by fun_prop : Continuous fun h : ℝ × ℝ => ((-h, p + v n) : (ℝ × ℝ) × Point))).measurable
  simp only [layer]
  rw [lintegral_tsum fun n => ?_]
  · refine tsum_congr fun n => ?_
    rw [← Measure.restrict_apply (hset n), ← lintegral_indicator_one (hset n)]
    rfl
  · exact (measurable_const.indicator (hset n)).aemeasurable

theorem tsum_volume_prod (A B : ℤ → Set ℝ) :
    ∑' n : ℤ × ℤ, volume (A n.1 ×ˢ B n.2) = (∑' m, volume (A m)) * ∑' n, volume (B n) := by
  simp only [Measure.volume_eq_prod, Measure.prod_prod]
  rw [ENNReal.tsum_prod (f := fun m n => volume (A m) * volume (B n))]
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

/-- The box of periods has translates such that every point lies in windows of the same total measure. -/
theorem exists_tiling_layer (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) {L : ℝ} (hL : 0 < L) :
    ∃ (ι : Type) (v : ι → Point), Tiling D v ∧
      ∀ p ∈ D.cell, ∫⁻ h in D.places, layer C L v h p = ENNReal.ofReal (C.windowVol L) := by
  have h2 : 0 ≤ 2 * L := by linarith
  have hch : ¬ C.IsPipe → ENNReal.ofReal (C.windowVol L) = ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * L) := fun h => by
    rw [← ENNReal.ofReal_mul h2]
    revert h
    cases C <;> simp [Domain.windowVol, Domain.IsPipe, sq]
  have hpi : C.IsPipe → ENNReal.ofReal (C.windowVol L) = ENNReal.ofReal (2 * L) * volume (Ioc 0 (2 * Real.pi)) := fun h => by
    rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul h2]
    revert h
    cases C <;> simp [Domain.windowVol, Domain.IsPipe]
  have hheight : ∀ {ι : Type} {v : ι → Point} (_ : Tiling D v) (p : Point) (_ : p ∈ D.cell) n, C.height (p + v n) < 1 :=
    fun T p hp n => by
      rw [height_eq hk, T.height_add]
      exact D.cell_subset_region hp
  cases D with
  | channel Lx Lz =>
    have hC : ¬ C.IsPipe := fun h => hk.2 h
    have T := tiling_channel hD.1 hD.2
    refine ⟨_, _, T, fun p hp => ?_⟩
    rw [lintegral_layer, hch hC]
    refine Eq.trans ?_ (congrArg₂ (· * ·) (sum_line hD.1 p.1 L) (sum_line hD.2 p.2.2 L))
    rw [← tsum_volume_prod]
    refine tsum_congr fun n => congrArg volume ?_
    ext h
    simp only [mem_inter_iff, mem_setOf_eq, move_neg_mem_window, hheight T p hp n, hC, Domain.places, mem_prod, true_and,
      not_false_eq_true, true_implies, Prod.fst_add, Prod.snd_add]
    tauto
  | pipe Lx =>
    have hC : C.IsPipe := hk.1 trivial
    have T := tiling_pipe hD
    refine ⟨_, _, T, fun p hp => ?_⟩
    rw [lintegral_layer, hpi hC, ← sum_line hD p.1 L, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [← Measure.prod_prod, ← Measure.volume_eq_prod]
    refine congrArg volume ?_
    ext h
    simp only [mem_inter_iff, mem_setOf_eq, move_neg_mem_window, hheight T p hp n, hC, Domain.places, mem_prod, true_and,
      not_true_eq_false, false_implies, and_true, Prod.fst_add]
    tauto
  | infiniteChannel =>
    have hC : ¬ C.IsPipe := fun h => hk.2 h
    have T : Tiling .infiniteChannel fun _ : Unit => (0 : Point) := tiling_infinite (fun _ => rfl) (fun _ hp => hp) fun _ h => h
    refine ⟨_, _, T, fun p hp => ?_⟩
    rw [lintegral_layer, hch hC]
    have hp' : C.height p < 1 := by simpa using hheight T p hp ()
    refine Eq.trans ?_ (congrArg₂ (· * ·) (volume_line p.1 L) (volume_line p.2.2 L))
    rw [← Measure.prod_prod, ← Measure.volume_eq_prod, tsum_fintype, Fintype.sum_unique]
    refine congrArg volume ?_
    ext h
    simp only [mem_inter_iff, mem_setOf_eq, move_neg_mem_window, hp', hC, Domain.places, mem_prod, true_and,
      not_false_eq_true, true_implies, mem_univ, and_true, add_zero]
  | infinitePipe =>
    have hC : C.IsPipe := hk.1 trivial
    have T : Tiling .infinitePipe fun _ : Unit => (0 : Point) :=
      tiling_infinite (fun _ => rfl) (fun _ hp => sqrt_lt_one_iff.1 hp) fun _ h => h
    refine ⟨_, _, T, fun p hp => ?_⟩
    have hp' : C.height p < 1 := by simpa using hheight T p hp ()
    rw [lintegral_layer, hpi hC, ← volume_line p.1 L, ← Measure.prod_prod, ← Measure.volume_eq_prod, tsum_fintype,
      Fintype.sum_unique]
    refine congrArg volume ?_
    ext h
    simp only [mem_inter_iff, mem_setOf_eq, move_neg_mem_window, hp', hC, Domain.places, mem_prod, true_and,
      not_true_eq_false, false_implies, and_true, mem_univ, add_zero]

/-- Every point of the domain is seen from places of the same measure. -/
theorem lintegral_places (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) {L : ℝ} (hL : 0 < L) {g : Point → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ h in D.places, ∫⁻ p in C.window L, g (D.wrap (C.move h p)) = ENNReal.ofReal (C.windowVol L) * ∫⁻ p in D.cell, g p := by
  obtain ⟨ι, v, T, hv⟩ := exists_tiling_layer hD hk hL
  have := countable_index T
  have hm : Measurable (Function.uncurry fun (h : ℝ × ℝ) (p : Point) => g p * layer C L v h p) :=
    (hg.comp measurable_snd).mul (measurable_layer C L v)
  simp only [lintegral_window T hk L _ hg]
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul _ hg]
  refine setLIntegral_congr_fun D.measurableSet_cell fun p hp => ?_
  change ∫⁻ h in D.places, g p * layer C L v h p = _
  have hmp : Measurable fun h => layer C L v h p := (measurable_layer C L v).comp (measurable_id.prodMk measurable_const)
  rw [lintegral_const_mul _ hmp, hv p hp, mul_comm]

/-- The points of the windows of all places, folded into the box, fill it uniformly. -/
theorem measurePreserving_fold (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) {L : ℝ} (hL : 0 < L) :
    MeasurePreserving (fun x : (ℝ × ℝ) × Point => D.wrap (C.move x.1 x.2)) ((volume.restrict D.places).prod (C.windowMeasure L))
      (ENNReal.ofReal (C.windowVol L) • D.boxMeasure) := by
  have : SFinite (C.windowMeasure L) := inferInstanceAs (SFinite (volume.restrict _))
  refine ⟨measurable_fold_uncurry C D, Measure.ext_of_lintegral _ fun g hg => ?_⟩
  have hm : Measurable fun x : (ℝ × ℝ) × Point => g (D.wrap (C.move x.1 x.2)) := hg.comp (measurable_fold_uncurry C D)
  rw [lintegral_map hg (measurable_fold_uncurry C D), lintegral_prod _ hm.aemeasurable, lintegral_smul_measure]
  exact lintegral_places hD hk hL hg

/-- The integral of a real function over the windows of all places. -/
theorem integral_places (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) {L : ℝ} (hL : 0 < L) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : Point → E} (hg : IntegrableOn g D.cell) :
    IntegrableOn (fun h => ∫ p in C.window L, g (D.wrap (C.move h p))) D.places ∧
      ∫ h in D.places, ∫ p in C.window L, g (D.wrap (C.move h p)) = C.windowVol L • ∫ p in D.cell, g p := by
  have : SFinite (C.windowMeasure L) := inferInstanceAs (SFinite (volume.restrict _))
  have hmp := measurePreserving_fold hD hk hL
  have hV : 0 ≤ C.windowVol L := by
    have := Real.pi_pos
    cases C <;> simp only [Domain.windowVol] <;> positivity
  have hint : Integrable g (ENNReal.ofReal (C.windowVol L) • D.boxMeasure) := Integrable.smul_measure hg ENNReal.ofReal_ne_top
  have hcomp : Integrable (fun x : (ℝ × ℝ) × Point => g (D.wrap (C.move x.1 x.2)))
      ((volume.restrict D.places).prod (C.windowMeasure L)) := hmp.integrable_comp_of_integrable hint
  refine ⟨hcomp.integral_prod_left, ?_⟩
  refine (integral_prod _ hcomp).symm.trans ?_
  have h := integral_map hmp.measurable.aemeasurable (f := g) (by rw [hmp.map_eq]; exact hint.aestronglyMeasurable)
  rw [← h, hmp.map_eq, integral_smul_measure, ENNReal.toReal_ofReal hV]
  rfl

end ShearStability.Layers
