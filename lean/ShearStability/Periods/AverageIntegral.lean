-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Motion
public import ShearStability.Periods.LocalMotion
public import ShearStability.Periods.UnitForms
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Integrals over all places

Smooth dependence on a parameter, invariance under a shift of the place, and the integral of a function over the flow region as an integral over
all places and the piece of length one.
-/

@[expose] public section

namespace ShearStability.Avg

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-! ## Integrals of smooth functions over a compact set of places -/

section Parametric

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] {K : Set (ℝ × ℝ)}

theorem integrable_of_compact {f : ℝ × ℝ → G} (hf : Continuous f) (hK : IsCompact K) (hν : ∀ᵐ h ∂ν, h ∈ K) : Integrable f ν := by
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable c (hν.mono fun h hh => hc h hh)

theorem hasFDerivAt_integral {g : Point × (ℝ × ℝ) → G} (hg : ContDiff ℝ 1 g) (hK : IsCompact K) (hν : ∀ᵐ h ∂ν, h ∈ K) (p : Point) :
    HasFDerivAt (fun q => ∫ h, g (q, h) ∂ν) (∫ h, (fderiv ℝ g (p, h)).comp (ContinuousLinearMap.inl ℝ Point (ℝ × ℝ)) ∂ν) p := by
  have hd : Continuous fun q : Point × (ℝ × ℝ) => (fderiv ℝ g q).comp (ContinuousLinearMap.inl ℝ Point (ℝ × ℝ)) :=
    (hg.continuous_fderiv one_ne_zero).clm_comp continuous_const
  obtain ⟨c, hc⟩ := ((isCompact_closedBall p 1).prod hK).exists_bound_of_continuousOn hd.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun q h => g (q, h))
    (F' := fun q h => (fderiv ℝ g (q, h)).comp (ContinuousLinearMap.inl ℝ Point (ℝ × ℝ))) (bound := fun _ => c)
    (Metric.closedBall_mem_nhds p one_pos) (Eventually.of_forall fun q => ?_) ?_ ?_ ?_ (integrable_const c) ?_
  · exact (hg.continuous.comp (by fun_prop : Continuous fun h : ℝ × ℝ => (q, h))).aestronglyMeasurable
  · exact integrable_of_compact (hg.continuous.comp (by fun_prop : Continuous fun h : ℝ × ℝ => (p, h))) hK hν
  · exact (hd.comp (by fun_prop : Continuous fun h : ℝ × ℝ => (p, h))).aestronglyMeasurable
  · exact hν.mono fun h hh q hq => hc (q, h) ⟨hq, hh⟩
  · refine Eventually.of_forall fun h q _ => ?_
    exact ((hg.differentiable one_ne_zero (q, h)).hasFDerivAt).comp q (hasFDerivAt_prodMk_left q h)

theorem contDiff_integral_nat (n : ℕ) : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : Point × (ℝ × ℝ) → G},
    ContDiff ℝ ∞ g → IsCompact K → (∀ᵐ h ∂ν, h ∈ K) → ContDiff ℝ n fun q => ∫ h, g (q, h) ∂ν := by
  induction n with
  | zero =>
    intro G _ _ g hg hK hν
    refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun p => ?_)
    exact (hasFDerivAt_integral (hg.of_le (by exact_mod_cast le_top)) hK hν p).continuousAt
  | succ n ih =>
    intro G _ _ g hg hK hν
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨_, ?_, fun p => hasFDerivAt_integral (hg.of_le (by exact_mod_cast le_top)) hK hν p⟩
    exact ih (g := fun q => (fderiv ℝ g q).comp (ContinuousLinearMap.inl ℝ Point (ℝ × ℝ)))
      ((hg.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const) hK hν

theorem contDiff_integral {g : Point × (ℝ × ℝ) → G} (hg : ContDiff ℝ ∞ g) (hK : IsCompact K) (hν : ∀ᵐ h ∂ν, h ∈ K) :
    ContDiff ℝ ∞ fun q => ∫ h, g (q, h) ∂ν := contDiff_infty.2 fun n => contDiff_integral_nat n hg hK hν

end Parametric

/-! ## Functions of the place that vanish far away -/

/-- The place `h` is far away, at distance `R` at least. -/
def Far (C : Domain) (R : ℝ) (h : ℝ × ℝ) : Prop := R ≤ |h.1| ∨ ¬ C.IsPipe ∧ R ≤ |h.2|

/-- The places that are not far away. -/
def near (C : Domain) (R : ℝ) : Set (ℝ × ℝ) := C.allPlaces ∩ {h | ¬ Far C R h}

theorem mem_allPlaces {C : Domain} {h : ℝ × ℝ} : h ∈ C.allPlaces ↔ (C.IsPipe → h.2 ∈ Ioc 0 (2 * Real.pi)) := by
  cases C <;> simp [Domain.allPlaces, Domain.IsPipe]

theorem measurableSet_allPlaces (C : Domain) : MeasurableSet C.allPlaces := by
  cases C <;> first | exact MeasurableSet.univ | exact MeasurableSet.univ.prod measurableSet_Ioc

theorem measurableSet_near (C : Domain) (R : ℝ) : MeasurableSet (near C R) := by
  refine (measurableSet_allPlaces C).inter (MeasurableSet.compl ?_)
  have h₁ : MeasurableSet {h : ℝ × ℝ | R ≤ |h.1|} := measurableSet_le (by fun_prop) (by fun_prop)
  have h₂ : MeasurableSet {h : ℝ × ℝ | R ≤ |h.2|} := measurableSet_le (by fun_prop) (by fun_prop)
  exact h₁.union ((MeasurableSet.const _).inter h₂)

/-- A compact set of places that contains all near ones. -/
def frame (R : ℝ) : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-(|R| + 2 * Real.pi)) (|R| + 2 * Real.pi)

theorem isCompact_frame (R : ℝ) : IsCompact (frame R) := isCompact_Icc.prod isCompact_Icc

theorem near_subset (C : Domain) (R : ℝ) : near C R ⊆ frame R := by
  rintro h ⟨h₁, h₂⟩
  rw [mem_allPlaces] at h₁
  simp only [Far, mem_setOf_eq, not_or, not_le, not_and] at h₂
  have hπ := Real.pi_pos
  refine ⟨abs_le.1 h₂.1.le, ?_⟩
  by_cases hC : C.IsPipe
  · exact ⟨by linarith [(h₁ hC).1, abs_nonneg R], by linarith [(h₁ hC).2, abs_nonneg R]⟩
  · have := abs_lt.1 (h₂.2 hC)
    exact ⟨by linarith [le_abs_self R], by linarith [le_abs_self R]⟩

theorem ae_mem_frame (C : Domain) (R : ℝ) : ∀ᵐ h ∂volume.restrict (near C R), h ∈ frame R :=
  (ae_restrict_mem (measurableSet_near C R)).mono fun _ hh => near_subset C R hh

instance (C : Domain) (R : ℝ) : IsFiniteMeasure (volume.restrict (near C R)) :=
  ⟨by simpa using (measure_mono (near_subset C R)).trans_lt (isCompact_frame R).measure_lt_top⟩

section FarZero

variable {C : Domain} {E : Type*} [NormedAddCommGroup E] {R : ℝ} {f : ℝ × ℝ → E}

theorem setIntegral_eq_near [NormedSpace ℝ E] (h0 : ∀ h, Far C R h → f h = 0) : ∫ h in C.allPlaces, f h = ∫ h in near C R, f h := by
  refine setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_allPlaces C) inter_subset_left fun h hh => h0 h ?_
  by_contra hn
  exact hh.2 ⟨hh.1, hn⟩

theorem integrableOn_places (hf : Continuous f) (h0 : ∀ h, Far C R h → f h = 0) : IntegrableOn f C.allPlaces := by
  have h₁ : IntegrableOn f (near C R) := by
    obtain ⟨c, hc⟩ := (isCompact_frame R).exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable c ((ae_mem_frame C R).mono fun h hh => hc h hh)
  refine h₁.of_forall_diff_eq_zero (measurableSet_allPlaces C) fun h hh => h0 h ?_
  by_contra hn
  exact hh.2 ⟨hh.1, hn⟩

/-- A shift of the place does not change the integral. In the pipe the function has the period `2π` in the angle. -/
theorem setIntegral_places_add [NormedSpace ℝ E] [CompleteSpace E] (hf : Continuous f) (h0 : ∀ h, Far C R h → f h = 0)
    (hper : C.IsPipe → ∀ a b, f (a, b + 2 * Real.pi) = f (a, b)) (c : ℝ × ℝ) :
    ∫ h in C.allPlaces, f (h + c) = ∫ h in C.allPlaces, f h := by
  by_cases hC : C.IsPipe
  · have hS : C.allPlaces = univ ×ˢ Ioc 0 (2 * Real.pi) := by
      cases C <;> first | exact hC.elim | rfl
    have hcont : Continuous fun h => f (h + c) := hf.comp (by fun_prop)
    have h0' : ∀ h, Far C (R + |c.1|) h → f (h + c) = 0 := fun h hh => h0 _ <| by
      rcases hh with hh | hh
      · refine Or.inl ?_
        have := abs_sub_abs_le_abs_sub h.1 (-c.1)
        rw [abs_neg, sub_neg_eq_add] at this
        change R ≤ |h.1 + c.1|
        linarith
      · exact (hh.1 hC).elim
    have hi := integrableOn_places hf h0
    have hi' := integrableOn_places hcont h0'
    rw [hS] at hi hi' ⊢
    rw [Measure.volume_eq_prod] at hi hi' ⊢
    rw [setIntegral_prod _ hi, setIntegral_prod _ hi']
    have hinner : ∀ a, ∫ b in Ioc 0 (2 * Real.pi), f ((a, b) + c) = ∫ b in Ioc 0 (2 * Real.pi), f (a + c.1, b) := fun a => by
      have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      rw [← intervalIntegral.integral_of_le hπ, ← intervalIntegral.integral_of_le hπ]
      change ∫ b in (0 : ℝ)..2 * Real.pi, (fun b => f (a + c.1, b)) (b + c.2) = _
      rw [intervalIntegral.integral_comp_add_right (fun b => f (a + c.1, b))]
      have hp : Function.Periodic (fun b => f (a + c.1, b)) (2 * Real.pi) := fun b => hper hC _ _
      have := hp.intervalIntegral_add_eq c.2 0
      rw [zero_add] at this
      rw [zero_add, add_comm (2 * Real.pi) c.2]
      exact this
    simp only [hinner, Measure.restrict_univ]
    exact integral_add_right_eq_self (fun a => ∫ b in Ioc 0 (2 * Real.pi), f (a, b)) c.1
  · have hS : C.allPlaces = univ := by
      cases C <;> first | exact (hC trivial).elim | rfl
    have : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
      inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant
    rw [hS, Measure.restrict_univ]
    exact integral_add_right_eq_self f c

end FarZero

/-! ## The places from which a point is seen in the piece of length one -/

theorem turnVol_pos (C : Domain) : 0 < C.turnVol := by
  cases C <;> simp [Domain.turnVol, Real.pi_pos]

theorem move_fst (C : Domain) (h : ℝ × ℝ) (p : Point) : (C.move h p).1 = p.1 + h.1 := by
  cases C <;> simp [Domain.move, rotatePoint]

theorem move_snd_snd {C : Domain} (hC : ¬ C.IsPipe) (h : ℝ × ℝ) (p : Point) : (C.move h p).2.2 = p.2.2 + h.2 := by
  cases C <;> first | exact (hC trivial).elim | simp [Domain.move]

theorem continuous_move_uncurry (C : Domain) : Continuous fun q : Point × (ℝ × ℝ) => C.move q.2 q.1 := by
  cases C <;> simp only [Domain.move, rotatePoint] <;> fun_prop

/-- The places `h` for which `move (-h) q` lies in the piece of length one. -/
theorem volume_places_unitCell (C : Domain) {q : Point} (hq : q ∈ C.region) :
    volume.restrict C.allPlaces {h | C.move (-h) q ∈ C.unitCell} = ENNReal.ofReal C.turnVol := by
  have hreg : ∀ h, C.height (C.move (-h) q) < 1 := fun h => by rw [C.height_move]; exact hq
  have hx : ∀ x a : ℝ, x + -a ∈ Ioo (0 : ℝ) 1 ↔ a ∈ Ioo (x - 1) x := fun x a => by
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  by_cases hC : C.IsPipe
  · have hS : C.allPlaces = univ ×ˢ Ioc 0 (2 * Real.pi) := by
      cases C <;> first | exact hC.elim | rfl
    have hV : C.turnVol = 2 * Real.pi := by
      cases C <;> first | exact hC.elim | rfl
    have hset : {h | C.move (-h) q ∈ C.unitCell} = Ioo (q.1 - 1) q.1 ×ˢ univ := by
      ext h
      simp only [Domain.unitCell, mem_setOf_eq, hreg, hC, not_true_eq_false, false_implies, and_true, move_fst, Prod.fst_neg, hx,
        mem_prod, mem_univ]
    rw [hset, hS, Measure.restrict_apply (measurableSet_Ioo.prod MeasurableSet.univ), prod_inter_prod, inter_univ, univ_inter,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioc, hV]
    simp
  · have hS : C.allPlaces = univ := by
      cases C <;> first | exact (hC trivial).elim | rfl
    have hV : C.turnVol = 1 := by
      cases C <;> first | exact (hC trivial).elim | rfl
    have hset : {h | C.move (-h) q ∈ C.unitCell} = Ioo (q.1 - 1) q.1 ×ˢ Ioo (q.2.2 - 1) q.2.2 := by
      ext h
      simp only [Domain.unitCell, mem_setOf_eq, hreg, hC, not_false_eq_true, true_implies, true_and, move_fst, move_snd_snd hC,
        Prod.fst_neg, Prod.snd_neg, hx, mem_prod]
    rw [hset, hS, Measure.restrict_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, hV]
    simp

/-- An integral over the flow region is an integral over all places and the piece of length one. -/
theorem integral_places_unitCell (C : Domain) {f : Point → ℂ} (hf : IntegrableOn f C.region) :
    ∫ h in C.allPlaces, ∫ p in C.unitCell, f (C.move h p) = C.turnVol * ∫ p in C.region, f p := by
  let A : Set ((ℝ × ℝ) × Point) := {z | C.move (-z.1) z.2 ∈ C.unitCell}
  have hA : MeasurableSet A := by
    refine measurableSet_preimage ?_ C.measurableSet_unitCell
    exact ((continuous_move_uncurry C).comp (by fun_prop : Continuous fun z : (ℝ × ℝ) × Point => (z.2, -z.1))).measurable
  have h₁ : ∀ h, ∫ p in C.unitCell, f (C.move h p) = ∫ q in C.region, A.indicator (fun z => f z.2) (h, q) := fun h => by
    have hsub : C.unitCell ⊆ C.region := fun p hp => hp.2.1
    rw [LocalEq.setIntegral_move C h]
    nth_rewrite 1 [← inter_eq_self_of_subset_right hsub]
    rw [← setIntegral_indicator C.measurableSet_unitCell]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have : (h, C.move h p) ∈ A ↔ p ∈ C.unitCell := by
      change C.move (-h) (C.move h p) ∈ C.unitCell ↔ _
      rw [LocalEq.move_neg_move]
    by_cases hp : p ∈ C.unitCell
    · simp only [indicator_of_mem hp, indicator_of_mem (this.2 hp)]
    · simp only [indicator_of_notMem hp, indicator_of_notMem (fun hm => hp (this.1 hm))]
  simp only [h₁]
  have hvol : ∀ᵐ q ∂volume.restrict C.region, volume.restrict C.allPlaces {h | (h, q) ∈ A} = ENNReal.ofReal C.turnVol :=
    (ae_restrict_mem C.isOpen_region.measurableSet).mono fun q hq => volume_places_unitCell C hq
  have hslice : ∀ q, MeasurableSet {h | (h, q) ∈ A} := fun q => measurable_prodMk_right hA
  have hmeas : AEStronglyMeasurable (A.indicator fun z => f z.2) ((volume.restrict C.allPlaces).prod (volume.restrict C.region)) :=
    (hf.aestronglyMeasurable.comp_snd).indicator hA
  have hind : ∀ q h, A.indicator (fun z => f z.2) (h, q) = {h | (h, q) ∈ A}.indicator (fun _ => f q) h := fun q h => rfl
  have hint : Integrable (A.indicator fun z => f z.2) ((volume.restrict C.allPlaces).prod (volume.restrict C.region)) := by
    refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
    · filter_upwards [hvol] with q hq
      simp only [hind]
      refine (integrable_indicator_iff (hslice q)).2 (integrableOn_const ?_)
      rw [hq]
      exact ENNReal.ofReal_ne_top
    · refine (hf.norm.const_mul C.turnVol).congr ?_
      filter_upwards [hvol] with q hq
      simp only [hind, norm_indicator_eq_indicator_norm]
      rw [integral_indicator (hslice q), setIntegral_const, measureReal_def, hq, ENNReal.toReal_ofReal (turnVol_pos C).le, smul_eq_mul]
  rw [integral_integral_swap (f := fun h q => A.indicator (fun z => f z.2) (h, q)) hint, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hvol] with q hq
  simp only [hind]
  rw [integral_indicator (hslice q), setIntegral_const, measureReal_def, hq, ENNReal.toReal_ofReal (turnVol_pos C).le, Complex.real_smul]

end ShearStability.Avg
