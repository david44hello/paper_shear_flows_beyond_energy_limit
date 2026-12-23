-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Existence.WeakLimit
public import ShearStability.Concrete.WeakMeasurable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic

/-!
# The limit as a path in the smaller space
-/

@[expose] public section

namespace ShearStability.Existence

open MeasureTheory Set Filter Topology

/-- The supporting affine inequality for a nonnegative symmetric quadratic form. -/
private theorem quadratic_supporting_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : V →L[ℝ] V →L[ℝ] ℝ)
    (hSymm : ∀ x y, Q x y = Q y x)
    (hPos : ∀ x, 0 ≤ Q x x) (x y : V) :
    2 * Q x y - Q y y ≤ Q x x := by
  have h := hPos (x - y)
  simp only [map_sub, ContinuousLinearMap.sub_apply] at h
  rw [hSymm y x] at h
  linarith

/-- Integrating the supporting affine inequality. -/
private theorem quadratic_integral_supporting_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : V →L[ℝ] V →L[ℝ] ℝ)
    (hSymm : ∀ x y, Q x y = Q y x)
    (hPos : ∀ x, 0 ≤ Q x x)
    {f g : ℝ → V} {s t : ℝ} (hst : s ≤ t)
    (hff : IntervalIntegrable (fun r => Q (f r) (f r)) volume s t)
    (hfg : IntervalIntegrable (fun r => Q (f r) (g r)) volume s t)
    (hgg : IntervalIntegrable (fun r => Q (g r) (g r)) volume s t) :
    2 * (∫ r in s..t, Q (f r) (g r)) -
        (∫ r in s..t, Q (g r) (g r)) ≤
      ∫ r in s..t, Q (f r) (f r) := by
  have hi :
      (∫ r in s..t, 2 * Q (f r) (g r) - Q (g r) (g r)) ≤
        ∫ r in s..t, Q (f r) (f r) := by
    apply intervalIntegral.integral_mono_on hst
      ((hfg.const_mul 2).sub hgg) hff
    intro r hr
    exact quadratic_supporting_bound Q hSymm hPos (f r) (g r)
  simpa only [
    intervalIntegral.integral_sub (hfg.const_mul 2) hgg,
    intervalIntegral.integral_const_mul
  ] using hi

/-- A convergent supporting sequence and frequent upper bounds control the limit. -/
private theorem le_of_supporting_tendsto_of_frequently_le
    {a b : ℕ → ℝ} {c l : ℝ}
    (hb : Tendsto b atTop (𝓝 c))
    (hab : ∀ k, 2 * b k - c ≤ a k)
    (ha : ∀ ε > 0, ∃ᶠ k in atTop, a k ≤ l + ε) :
    c ≤ l := by
  by_contra h
  have hlc : l < c := lt_of_not_ge h
  let ε : ℝ := (c - l) / 4
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  have hb' : ∀ᶠ k in atTop, c - ε < b k :=
    (tendsto_order.1 hb).1 (c - ε) (by linarith)
  obtain ⟨k, hka, hkb⟩ := ((ha ε hε).and_eventually hb').exists
  have hk := hab k
  dsimp [ε] at hka hkb
  linarith

/-- A continuous path is locally square integrable on positive times. -/
private theorem continuousOn_memLp_two
    {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    {f : ℝ → V} (hf : ContinuousOn f (Ici 0)) (T : ℝ) :
    MemLp f 2 (volume.restrict (Ioc 0 T)) := by
  have hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 T)) :=
    ShearStability.aestronglyMeasurable_of_weaklyContinuousOn
      (fun h : V => hf.inner continuousOn_const) T
  apply (memLp_two_iff_integrable_sq_norm hm).2
  by_cases hT : 0 ≤ T
  · have hc : ContinuousOn (fun r => ‖f r‖ ^ 2) (uIcc (0 : ℝ) T) := by
      apply (hf.norm.pow 2).mono
      rw [uIcc_of_le hT]
      intro r hr
      exact hr.1
    have hi : IntervalIntegrable (fun r => ‖f r‖ ^ 2) volume 0 T :=
      hc.intervalIntegrable
    exact hi.1
  · have hE : Ioc (0 : ℝ) T = ∅ := by
      ext r
      simp only [mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨hr0, hrT⟩
      linarith
    simp [hE]

/-- A continuous bilinear form applied to two square-integrable functions is integrable. -/
private theorem bilinear_integrable_of_memLp_two
    {V α : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace α] {μ : Measure α}
    (Q : V →L[ℝ] V →L[ℝ] ℝ)
    {f g : α → V} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun r => Q (f r) (g r)) μ := by
  have hff : Integrable (fun r => ‖f r‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hgg : Integrable (fun r => ‖g r‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hQ : Continuous (fun z : V × V => Q z.1 z.2) := by
    fun_prop
  have hm : AEStronglyMeasurable (fun r => Q (f r) (g r)) μ :=
    hQ.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  apply ((hff.add hgg).const_mul ‖Q‖).mono' hm
  filter_upwards [] with r
  calc
    ‖Q (f r) (g r)‖ ≤ ‖Q (f r)‖ * ‖g r‖ :=
      (Q (f r)).le_opNorm (g r)
    _ ≤ (‖Q‖ * ‖f r‖) * ‖g r‖ :=
      mul_le_mul_of_nonneg_right (Q.le_opNorm (f r)) (norm_nonneg _)
    _ = ‖Q‖ * (‖f r‖ * ‖g r‖) := by ring
    _ ≤ ‖Q‖ * (‖f r‖ ^ 2 + ‖g r‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg Q)
      nlinarith [sq_nonneg (‖f r‖ - ‖g r‖)]

/-- Local square integrability gives interval integrability of bilinear pairings. -/
private theorem bilinear_intervalIntegrable_of_local_memLp_two
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : V →L[ℝ] V →L[ℝ] ℝ)
    {f g : ℝ → V}
    (hf : ∀ T, MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hg : ∀ T, MemLp g 2 (volume.restrict (Ioc 0 T)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => Q (f r) (g r)) volume s t := by
  have hi : IntegrableOn (fun r => Q (f r) (g r)) (Ioc 0 t) volume :=
    bilinear_integrable_of_memLp_two Q (hf t) (hg t)
  constructor
  · apply hi.mono_set
    intro r hr
    exact ⟨lt_of_le_of_lt hs hr.1, hr.2⟩
  · have hE : Ioc t s = ∅ := by
      ext r
      simp only [mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨htr, hrs⟩
      linarith
    simp [hE]

/-- The square of the `L²` norm is the integral of the squared pointwise norm. -/
private theorem norm_toLp_two_sq
    {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {f : α → V} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ r, ‖f r‖ ^ 2 ∂μ := by
  calc
    ‖hf.toLp f‖ ^ 2 = inner ℝ (hf.toLp f) (hf.toLp f) := by
      rw [real_inner_self_eq_norm_sq]
    _ = ∫ r, inner ℝ ((hf.toLp f) r) ((hf.toLp f) r) ∂μ :=
      L2.inner_def _ _
    _ = ∫ r, ‖f r‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with r hr
      simp only [hr, real_inner_self_eq_norm_sq]

/-- Weak continuity and local boundedness give local square integrability. -/
private theorem weaklyContinuousOn_memLp_two_of_bound
    {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {u : ℝ → H}
    (hu : ∀ h : H, ContinuousOn (fun t => inner ℝ (u t) h) (Ici 0))
    (hub : ∀ T, ∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C)
    (T : ℝ) :
    MemLp u 2 (volume.restrict (Ioc 0 T)) := by
  have hm : AEStronglyMeasurable u (volume.restrict (Ioc 0 T)) :=
    ShearStability.aestronglyMeasurable_of_weaklyContinuousOn hu T
  obtain ⟨C, hC⟩ := hub T
  have hmsq : AEStronglyMeasurable (fun r => ‖u r‖ ^ 2)
      (volume.restrict (Ioc 0 T)) :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hm
  apply (memLp_two_iff_integrable_sq_norm hm).2
  refine (integrable_const (C ^ 2) :
    Integrable (fun _ : ℝ => C ^ 2) (volume.restrict (Ioc 0 T))).mono' hmsq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hb : ‖u r‖ ≤ C := hC r ⟨le_of_lt hr.1, hr.2⟩
  have hC0 : 0 ≤ C := (norm_nonneg (u r)).trans hb
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖u r‖)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb)
    (add_nonneg hC0 (norm_nonneg (u r)))]

/-- A positive weight on `(0, ∞)`, constant on the intervals `(n, n + 1]`. It makes all paths with the mean bounds `m` uniformly square integrable. -/
private noncomputable def weight (m : ℕ → ℝ) (r : ℝ) : ℝ := (√(2 ^ ⌈r⌉₊ * (|m ⌈r⌉₊| + 1)))⁻¹

private theorem weight_pos (m : ℕ → ℝ) (r : ℝ) : 0 < weight m r := by
  unfold weight
  positivity

private theorem weight_le_one (m : ℕ → ℝ) (r : ℝ) : weight m r ≤ 1 := by
  unfold weight
  refine inv_le_one_of_one_le₀ ?_
  rw [Real.one_le_sqrt]
  nlinarith [one_le_pow₀ (n := ⌈r⌉₊) (one_le_two (α := ℝ)), abs_nonneg (m ⌈r⌉₊)]

private theorem weight_sq (m : ℕ → ℝ) (n : ℕ) {r : ℝ} (hr : r ∈ Ioc (n : ℝ) (n + 1)) :
    weight m r ^ 2 = (2 ^ (n + 1) * (|m (n + 1)| + 1))⁻¹ := by
  have h : ⌈r⌉₊ = n + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero n)]
    exact ⟨by simpa using hr.1, by push_cast; exact hr.2⟩
  unfold weight
  rw [h, inv_pow, Real.sq_sqrt (by positivity)]

private theorem measurable_weight (m : ℕ → ℝ) : Measurable (weight m) :=
  (measurable_from_nat (f := fun n : ℕ => (√(2 ^ n * (|m n| + 1)))⁻¹)).comp Nat.measurable_ceil

private theorem weight_inv_le (m : ℕ → ℝ) (T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ r ≤ T, (weight m r)⁻¹ ≤ C := by
  refine ⟨∑ j ∈ Finset.range (⌈T⌉₊ + 1), √(2 ^ j * (|m j| + 1)), by positivity, fun r hr => ?_⟩
  unfold weight
  rw [inv_inv]
  exact Finset.single_le_sum (f := fun j => √(2 ^ j * (|m j| + 1))) (fun j _ => Real.sqrt_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.ceil_mono hr)))

private theorem weighted_integral_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ → ℝ} {v : ℝ → V}
    (hv : ∀ T, MemLp v 2 (volume.restrict (Ioc 0 T))) (hK : ∀ n : ℕ, ∫ r in (0 : ℝ)..n, ‖v r‖ ^ 2 ≤ m n) :
    IntegrableOn (fun r => ‖weight m r • v r‖ ^ 2) (Ioi 0) ∧ ∫ r in Ioi (0 : ℝ), ‖weight m r • v r‖ ^ 2 ≤ 1 := by
  have h1 : ∀ T, MemLp (fun r => weight m r • v r) 2 (volume.restrict (Ioc 0 T)) := fun T =>
    (hv T).mono ((measurable_weight m).aestronglyMeasurable.smul (hv T).aestronglyMeasurable) (Eventually.of_forall fun r => by
      rw [norm_smul, Real.norm_of_nonneg (weight_pos m r).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one m r))
  have h2 : ∀ T, IntegrableOn (fun r => ‖weight m r • v r‖ ^ 2) (Ioc 0 T) := fun T =>
    (memLp_two_iff_integrable_sq_norm (h1 T).aestronglyMeasurable).1 (h1 T)
  have h2' : ∀ T, IntegrableOn (fun r => ‖v r‖ ^ 2) (Ioc 0 T) := fun T =>
    (memLp_two_iff_integrable_sq_norm (hv T).aestronglyMeasurable).1 (hv T)
  have h3 : ∀ n : ℕ, ∫ r in (0 : ℝ)..n, ‖weight m r • v r‖ ^ 2 ≤ 1 - (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have i1 : IntervalIntegrable (fun r => ‖weight m r • v r‖ ^ 2) volume 0 n :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).2 (h2 n)
      have i2 : IntervalIntegrable (fun r => ‖weight m r • v r‖ ^ 2) volume n (n + 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 ((h2 (n + 1)).mono_set fun r hr => ⟨hn.trans_lt hr.1, hr.2⟩)
      have e1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
      have e2 : ∫ r in (n : ℝ)..(n + 1), ‖weight m r • v r‖ ^ 2 ≤ (1 / 2) ^ (n + 1) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        have e3 : ∫ r in Ioc (n : ℝ) (n + 1), ‖weight m r • v r‖ ^ 2 =
            (2 ^ (n + 1) * (|m (n + 1)| + 1))⁻¹ * ∫ r in Ioc (n : ℝ) (n + 1), ‖v r‖ ^ 2 := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
          change ‖weight m r • v r‖ ^ 2 = _ * ‖v r‖ ^ 2
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, weight_sq m n hr]
        have e4 : ∫ r in Ioc (n : ℝ) (n + 1), ‖v r‖ ^ 2 ≤ |m (n + 1)| + 1 := by
          have e5 := hK (n + 1)
          rw [intervalIntegral.integral_of_le (by positivity)] at e5
          have hsub : Ioc (n : ℝ) (n + 1) ⊆ Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) := fun r hr => ⟨hn.trans_lt hr.1, by push_cast; exact hr.2⟩
          calc ∫ r in Ioc (n : ℝ) (n + 1), ‖v r‖ ^ 2 ≤ ∫ r in Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ), ‖v r‖ ^ 2 :=
                setIntegral_mono_set (h2' _) (Eventually.of_forall fun r => by positivity)
                  hsub.eventuallyLE
            _ ≤ m (n + 1) := e5
            _ ≤ |m (n + 1)| + 1 := by linarith [le_abs_self (m (n + 1))]
        rw [e3]
        calc _ ≤ (2 ^ (n + 1) * (|m (n + 1)| + 1))⁻¹ * (|m (n + 1)| + 1) := by gcongr
          _ = (1 / 2) ^ (n + 1) := by
            rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, one_div, inv_pow]
      push_cast
      rw [← e1]
      have e6 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n * (1 / 2) := pow_succ _ _
      linarith
  have h4 : ∀ n : ℕ, ∫ r in (0 : ℝ)..n, ‖weight m r • v r‖ ^ 2 ≤ 1 := fun n => by
    have e1 := h3 n
    have e2 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith
  have h5 : IntegrableOn (fun r => ‖weight m r • v r‖ ^ 2) (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := fun n : ℕ => (n : ℝ)) (l := atTop) 1 0 (fun n => h2 n) tendsto_natCast_atTop_atTop
      (Eventually.of_forall fun n => by simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using h4 n)
  exact ⟨h5, le_of_tendsto' (intervalIntegral_tendsto_integral_Ioi 0 h5 tendsto_natCast_atTop_atTop) h4⟩

/-- One subsequence and one limit for all bounded intervals of time: weak compactness in the weighted space. -/
private theorem exists_weighted_limit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V] {v : ℕ → ℝ → V} {M : ℝ → ℝ} (hvm : ∀ k, AEStronglyMeasurable (v k) (volume.restrict (Ioi 0)))
    (hvlp : ∀ k T, MemLp (v k) 2 (volume.restrict (Ioc 0 T))) (hK : ∀ T, 0 ≤ T → ∀ k, ∫ r in (0 : ℝ)..T, ‖v k r‖ ^ 2 ≤ M T) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℝ → V, (∀ T, MemLp w 2 (volume.restrict (Ioc 0 T))) ∧
      ∀ (h : ℝ → V) (s t : ℝ), 0 ≤ s → MemLp h 2 (volume.restrict (Ioc s t)) →
        Tendsto (fun k => ∫ r in Ioc s t, inner ℝ (v (φ k) r) (h r)) atTop (𝓝 (∫ r in Ioc s t, inner ℝ (w r) (h r))) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ, ∀ n : ℕ, m n = M n := ⟨fun n => M n, fun _ => rfl⟩
  have h1 := fun k => weighted_integral_le (m := m) (hvlp k) fun n => (hK n (Nat.cast_nonneg n) k).trans_eq (hm n).symm
  have h2 : ∀ k, MemLp (fun r => weight m r • v k r) 2 (volume.restrict (Ioi 0)) := fun k =>
    (memLp_two_iff_integrable_sq_norm ((measurable_weight m).aestronglyMeasurable.smul (hvm k))).2 (h1 k).1
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨φ, hφ, W, hW⟩ := exists_weak_subseq (x := fun k => (h2 k).toLp (fun r => weight m r • v k r)) (C := 1) fun k => by
    have e1 := (norm_toLp_two_sq (h2 k)).trans_le (h1 k).2
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e1
  have hbig : ∀ (g : ℝ → V) (s t : ℝ), MemLp g 2 (volume.restrict (Ioc s t)) → MemLp (fun r => (weight m r)⁻¹ • g r) 2 (volume.restrict (Ioc s t)) := by
    intro g s t hg
    obtain ⟨C, hC0, hC⟩ := weight_inv_le m t
    have hwi : AEStronglyMeasurable (fun r => (weight m r)⁻¹) (volume.restrict (Ioc s t)) := (measurable_weight m).inv.aestronglyMeasurable
    refine hg.of_le_mul (c := C) (hwi.smul hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (weight_pos m r).le]
    exact mul_le_mul_of_nonneg_right (hC r hr.2) (norm_nonneg _)
  refine ⟨φ, hφ, fun r => (weight m r)⁻¹ • W r, fun T => ?_, fun h s t hs hh => ?_⟩
  · have hW2 : MemLp (fun r => W r) 2 (volume.restrict (Ioc 0 T)) := (Lp.memLp W).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
    exact hbig _ _ _ hW2
  · have hsub : Ioc s t ∩ Ioi 0 = Ioc s t := inter_eq_left.2 fun r hr => hs.trans_lt hr.1
    have hg : MemLp ((Ioc s t).indicator fun r => (weight m r)⁻¹ • h r) 2 (volume.restrict (Ioi 0)) := by
      rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet, Measure.restrict_restrict measurableSet_Ioc, hsub]
      exact hbig _ _ _ hh
    have e1 : ∀ (f : Lp V 2 (volume.restrict (Ioi (0 : ℝ)))) (g : ℝ → V), f =ᵐ[volume.restrict (Ioi 0)] g →
        inner ℝ f (hg.toLp _) = ∫ r in Ioc s t, inner ℝ (g r) ((weight m r)⁻¹ • h r) := fun f g hfg => by
      rw [L2.inner_def]
      calc ∫ r in Ioi 0, inner ℝ (f r) ((hg.toLp _) r) =
          ∫ r in Ioi 0, (Ioc s t).indicator (fun r => inner ℝ (g r) ((weight m r)⁻¹ • h r)) r := by
            refine integral_congr_ae ?_
            filter_upwards [hfg, hg.coeFn_toLp] with r e2 e3
            rw [e2, e3]
            by_cases hr : r ∈ Ioc s t
            · rw [indicator_of_mem hr, indicator_of_mem hr]
            · rw [indicator_of_notMem hr, indicator_of_notMem hr, inner_zero_right]
        _ = _ := by rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hsub]
    have e2 := hW (hg.toLp _)
    have e3 : ∀ k, inner ℝ ((h2 (φ k)).toLp (fun r => weight m r • v (φ k) r)) (hg.toLp _) = ∫ r in Ioc s t, inner ℝ (v (φ k) r) (h r) := fun k => by
      rw [e1 _ _ (h2 (φ k)).coeFn_toLp]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [real_inner_smul_left, real_inner_smul_right]
      rw [← mul_assoc, inv_mul_cancel₀ (weight_pos m r).ne', one_mul]
    have e4 : inner ℝ W (hg.toLp _) = ∫ r in Ioc s t, inner ℝ ((weight m r)⁻¹ • W r) (h r) := by
      rw [e1 W W (ae_eq_refl _)]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [real_inner_smul_left, real_inner_smul_right]
    rw [← e4]
    simpa only [e3] using e2

/-- The compactness and identification step. -/
private theorem exists_lift_pairing_limits
    {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {A : V →L[ℝ] H} {M : ℝ → ℝ}
    {v : ℕ → ℝ → V} {u : ℝ → H}
    (hv : ∀ k, ContinuousOn (v k) (Ici 0))
    (hvlp : ∀ k T, MemLp (v k) 2 (volume.restrict (Ioc 0 T)))
    (hK : ∀ T, 0 ≤ T → ∀ k,
      ∫ r in (0 : ℝ)..T, ‖v k r‖ ^ 2 ≤ M T)
    (hs : ∀ T, 0 ≤ T →
      Tendsto (fun k => ∫ r in (0 : ℝ)..T, ‖A (v k r) - u r‖ ^ 2)
        atTop (𝓝 0))
    (hu : ∀ h : H, ContinuousOn (fun t => inner ℝ (u t) h) (Ici 0))
    (hub : ∀ T, ∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℝ → V,
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), A (w t) = u t) ∧
      (∀ T, MemLp w 2 (volume.restrict (Ioc 0 T))) ∧
      (∀ L : V →L[ℝ] ℝ, ∀ s t, 0 ≤ s → s ≤ t →
        Tendsto (fun k => ∫ r in s..t, L (v (φ k) r))
          atTop (𝓝 (∫ r in s..t, L (w r)))) ∧
      ∀ Q : V →L[ℝ] V →L[ℝ] ℝ, ∀ s t, 0 ≤ s → s ≤ t →
        Tendsto (fun k => ∫ r in s..t, Q (v (φ k) r) (w r))
          atTop (𝓝 (∫ r in s..t, Q (w r) (w r))) := by
  obtain ⟨φ, hφ, w, hw, hP⟩ := exists_weighted_limit
    (fun k => ((hv k).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hvlp hK
  have hulp : ∀ T, MemLp u 2 (volume.restrict (Ioc 0 T)) := fun T => weaklyContinuousOn_memLp_two_of_bound hu hub T
  let R : (V →L[ℝ] ℝ) →L[ℝ] V := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hR : ∀ (L : V →L[ℝ] ℝ) (x : V), inner ℝ x (R L) = L x := fun L x => by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hI : ∀ {n : ℕ} {f g : ℝ → H}, MemLp f 2 (volume.restrict (Ioc (0 : ℝ) n)) → MemLp g 2 (volume.restrict (Ioc (0 : ℝ) n)) →
      Integrable (fun r => inner ℝ (f r) (g r)) (volume.restrict (Ioc (0 : ℝ) n)) := fun {n f g} hf hg => by
    refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with r e1 e2
    rw [e1, e2]
  have hE : ∀ {n : ℕ} {f g : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) n))) (hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) n))),
      inner ℝ (hf.toLp f) (hg.toLp g) = ∫ r in Ioc (0 : ℝ) n, inner ℝ (f r) (g r) := fun {n f g} hf hg => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with r e1 e2
    rw [e1, e2]
  refine ⟨φ, hφ, w, ?_, hw, fun L s t hs0 hst => ?_, fun Q s t hs0 hst => ?_⟩
  · have key : ∀ n : ℕ, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) n), A (w r) = u r := by
      intro n
      have hAw : MemLp (fun r => A (w r)) 2 (volume.restrict (Ioc (0 : ℝ) n)) := A.comp_memLp' (hw n)
      have hAv : ∀ k, MemLp (fun r => A (v k r)) 2 (volume.restrict (Ioc (0 : ℝ) n)) := fun k => A.comp_memLp' (hvlp k n)
      have hz : MemLp (fun r => A (w r) - u r) 2 (volume.restrict (Ioc (0 : ℝ) n)) := hAw.sub (hulp n)
      have ha : ∀ k, MemLp (fun r => A (v k r) - u r) 2 (volume.restrict (Ioc (0 : ℝ) n)) := fun k => (hAv k).sub (hulp n)
      have h1 : Tendsto (fun k => (ha (φ k)).toLp (fun r => A (v (φ k) r) - u r)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h2 : Tendsto (fun k => ‖(ha (φ k)).toLp (fun r => A (v (φ k) r) - u r)‖ ^ 2) atTop (𝓝 0) := by
          refine ((hs n (Nat.cast_nonneg n)).comp hφ.tendsto_atTop).congr fun k => ?_
          rw [norm_toLp_two_sq (ha (φ k)), Function.comp_apply, intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
        have h3 := h2.sqrt
        simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h3
      have h4 : Tendsto (fun k => inner ℝ ((ha (φ k)).toLp (fun r => A (v (φ k) r) - u r)) (hz.toLp (fun r => A (w r) - u r))) atTop (𝓝 0) := by
        simpa only [inner_zero_left] using h1.inner (tendsto_const_nhds (x := hz.toLp (fun r => A (w r) - u r)))
      simp only [hE] at h4
      have h5 := hP (fun r => ContinuousLinearMap.adjoint A (A (w r) - u r)) 0 n le_rfl ((ContinuousLinearMap.adjoint A).comp_memLp' hz)
      simp only [ContinuousLinearMap.adjoint_inner_right] at h5
      have h6 : ∀ f : ℝ → H, MemLp f 2 (volume.restrict (Ioc (0 : ℝ) n)) → ∫ r in Ioc (0 : ℝ) n, inner ℝ (f r - u r) (A (w r) - u r) =
          (∫ r in Ioc (0 : ℝ) n, inner ℝ (f r) (A (w r) - u r)) - ∫ r in Ioc (0 : ℝ) n, inner ℝ (u r) (A (w r) - u r) := fun f hf => by
        rw [← integral_sub (hI hf hz) (hI (hulp n) hz)]
        simp only [inner_sub_left]
      have h7 : Tendsto (fun k => ∫ r in Ioc (0 : ℝ) n, inner ℝ (A (v (φ k) r) - u r) (A (w r) - u r)) atTop
          (𝓝 (∫ r in Ioc (0 : ℝ) n, inner ℝ (A (w r) - u r) (A (w r) - u r))) := by
        rw [h6 _ hAw]
        exact (h5.sub_const _).congr fun k => (h6 _ (hAv (φ k))).symm
      have h8 := tendsto_nhds_unique h7 h4
      simp only [real_inner_self_eq_norm_sq] at h8
      have h9 := (integral_eq_zero_iff_of_nonneg (fun r => sq_nonneg ‖A (w r) - u r‖)
        ((memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).1 hz)).1 h8
      filter_upwards [h9] with r hr
      exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hr))
    have hU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (0 : ℝ) n := by
      ext r
      simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      exact ⟨fun h => (exists_nat_ge r).imp fun n hn => ⟨h, hn⟩, fun ⟨n, h, _⟩ => h⟩
    rw [hU, ae_restrict_iUnion_iff]
    exact key
  · simp only [intervalIntegral.integral_of_le hst]
    simpa only [hR] using hP (fun _ => R L) s t hs0 (memLp_const _)
  · simp only [intervalIntegral.integral_of_le hst]
    have hsub : Ioc s t ⊆ Ioc 0 t := fun r hr => ⟨hs0.trans_lt hr.1, hr.2⟩
    have h1 : MemLp (fun r => R (Q.flip (w r))) 2 (volume.restrict (Ioc s t)) :=
      (R.comp Q.flip).comp_memLp' ((hw t).mono_measure (Measure.restrict_mono hsub le_rfl))
    simpa only [hR, ContinuousLinearMap.flip_apply] using hP _ s t hs0 h1

/--
The analytic compactness and identification step.

The last clause records convergence against the limit path through an arbitrary
continuous bilinear form. It does not require symmetry or nonnegativity.
-/
private theorem exists_lift_pairing
    {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {A : V →L[ℝ] H} {M : ℝ → ℝ}
    {v : ℕ → ℝ → V} {u : ℝ → H}
    (hv : ∀ k, ContinuousOn (v k) (Ici 0))
    (hK : ∀ T, 0 ≤ T → ∀ k,
      ∫ r in (0 : ℝ)..T, ‖v k r‖ ^ 2 ≤ M T)
    (hs : ∀ T, 0 ≤ T →
      Tendsto (fun k => ∫ r in (0 : ℝ)..T, ‖A (v k r) - u r‖ ^ 2)
        atTop (𝓝 0))
    (hu : ∀ h : H, ContinuousOn (fun t => inner ℝ (u t) h) (Ici 0))
    (hub : ∀ T, ∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℝ → V,
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), A (w t) = u t) ∧
      (∀ T, MemLp w 2 (volume.restrict (Ioc 0 T))) ∧
      (∀ L : V →L[ℝ] ℝ, ∀ s t, 0 ≤ s → s ≤ t →
        Tendsto (fun k => ∫ r in s..t, L (v (φ k) r))
          atTop (𝓝 (∫ r in s..t, L (w r)))) ∧
      ∀ Q : V →L[ℝ] V →L[ℝ] ℝ, ∀ s t, 0 ≤ s → s ≤ t →
        (∀ k, IntervalIntegrable
          (fun r => Q (v (φ k) r) (v (φ k) r)) volume s t) ∧
        IntervalIntegrable (fun r => Q (w r) (w r)) volume s t ∧
        (∀ k, IntervalIntegrable
          (fun r => Q (v (φ k) r) (w r)) volume s t) ∧
        Tendsto (fun k => ∫ r in s..t, Q (v (φ k) r) (w r))
          atTop (𝓝 (∫ r in s..t, Q (w r) (w r))) := by
  have hvlp : ∀ k T, MemLp (v k) 2 (volume.restrict (Ioc 0 T)) :=
    fun k T => continuousOn_memLp_two (hv k) T
  obtain ⟨φ, hφ, w, hwA, hwLp, hwL, hwQ⟩ :=
    exists_lift_pairing_limits hv hvlp hK hs hu hub
  refine ⟨φ, hφ, w, hwA, hwLp, hwL, ?_⟩
  intro Q s t hs0 hst
  refine ⟨?_, ?_, ?_, hwQ Q s t hs0 hst⟩
  · intro k
    exact bilinear_intervalIntegrable_of_local_memLp_two Q
      (hvlp (φ k)) (hvlp (φ k)) hs0 hst
  · exact bilinear_intervalIntegrable_of_local_memLp_two Q
      hwLp hwLp hs0 hst
  · intro k
    exact bilinear_intervalIntegrable_of_local_memLp_two Q
      (hvlp (φ k)) hwLp hs0 hst

/-- Paths that are bounded in the mean in `V`: a subsequence converges weakly in the mean to a path `w` in `V`, and nonnegative quadratic forms do not increase in the limit. -/
theorem exists_lift {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {A : V →L[ℝ] H} {M : ℝ → ℝ} {v : ℕ → ℝ → V} {u : ℝ → H}
    (hv : ∀ k, ContinuousOn (v k) (Ici 0)) (hK : ∀ T, 0 ≤ T → ∀ k, ∫ r in (0 : ℝ)..T, ‖v k r‖ ^ 2 ≤ M T)
    (hs : ∀ T, 0 ≤ T → Tendsto (fun k => ∫ r in (0 : ℝ)..T, ‖A (v k r) - u r‖ ^ 2) atTop (𝓝 0))
    (hu : ∀ h : H, ContinuousOn (fun t => inner ℝ (u t) h) (Ici 0)) (hub : ∀ T, ∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℝ → V, (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), A (w t) = u t) ∧ (∀ T, MemLp w 2 (volume.restrict (Ioc 0 T))) ∧
      (∀ L : V →L[ℝ] ℝ, ∀ s t, 0 ≤ s → s ≤ t → Tendsto (fun k => ∫ r in s..t, L (v (φ k) r)) atTop (𝓝 (∫ r in s..t, L (w r)))) ∧
      ∀ Q : V →L[ℝ] V →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) → (∀ x, 0 ≤ Q x x) → ∀ s t, 0 ≤ s → s ≤ t → ∀ l : ℝ,
        (∀ ε > 0, ∃ᶠ k in atTop, ∫ r in s..t, Q (v (φ k) r) (v (φ k) r) ≤ l + ε) → ∫ r in s..t, Q (w r) (w r) ≤ l := by
  obtain ⟨φ, hφ, w, hwA, hwLp, hwL, hwQ⟩ :=
    exists_lift_pairing hv hK hs hu hub
  refine ⟨φ, hφ, w, hwA, hwLp, hwL, ?_⟩
  intro Q hSymm hPos s t hs0 hst l hl
  obtain ⟨hvv, hww, hvw, hconv⟩ := hwQ Q s t hs0 hst
  exact le_of_supporting_tendsto_of_frequently_le hconv
    (fun k =>
      quadratic_integral_supporting_bound Q hSymm hPos hst
        (hvv k) (hvw k) hww)
    hl

end ShearStability.Existence
