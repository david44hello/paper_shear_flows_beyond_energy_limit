-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Wave
public import ShearStability.Periods.Pullback
public import ShearStability.Concrete.Forms

/-!
# A disturbance of a domain, seen from its places
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C D : Domain}

/-- Seeing a disturbance from a place is a bounded linear map into the window. -/
theorem exists_place (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) (L : ℝ) (h : ℝ × ℝ) :
    ∃ R : Pair D →L[ℝ] WinPair C L, ∀ w,
      (R w).fst =ᵐ[C.windowMeasure L] C.seen h (fun p => toC (w.fst (D.wrap p))) ∧
      (R w).snd =ᵐ[C.windowMeasure L] C.seenMat h (fun p => toCMat (w.snd (D.wrap p))) :=
  Layers.exists_place hD hk L h

/-- The disturbance `w`, seen from the place `h` in the window. -/
noncomputable def placeL (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) (L : ℝ) (h : ℝ × ℝ) : Pair D →L[ℝ] WinPair C L :=
  (exists_place hD hk L h).choose

theorem placeL_ae (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) (L : ℝ) (h : ℝ × ℝ) (w : Pair D) :
    (placeL hD hk L h w).fst =ᵐ[C.windowMeasure L] C.seen h (fun p => toC (w.fst (D.wrap p))) ∧
      (placeL hD hk L h w).snd =ᵐ[C.windowMeasure L] C.seenMat h (fun p => toCMat (w.snd (D.wrap p))) :=
  (exists_place hD hk L h).choose_spec w

/-- Every point of the domain is seen from places of the same measure. -/
theorem lintegral_places (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) {L : ℝ} (hL : 0 < L) {g : Point → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ h in D.places, ∫⁻ p in C.window L, g (D.wrap (C.move h p)) = ENNReal.ofReal (C.windowVol L) * ∫⁻ p in D.cell, g p :=
  Layers.lintegral_places hD hk hL hg

/-! ## The norms -/

namespace Layers

theorem placeL_enorm_ae (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) (L : ℝ) (h : ℝ × ℝ) (w : Pair D) :
    (∀ᵐ p ∂C.windowMeasure L, ‖(placeL hD hk L h w).fst p‖ = ‖w.fst (D.wrap (C.move h p))‖) ∧
      ∀ᵐ p ∂C.windowMeasure L, ‖(placeL hD hk L h w).snd p‖ = ‖w.snd (D.wrap (C.move h p))‖ := by
  obtain ⟨h₁, h₂⟩ := placeL_ae hD hk L h w
  refine ⟨h₁.mono fun p hp => ?_, h₂.mono fun p hp => ?_⟩
  · rw [hp, Domain.seen, Domain.norm_turn, Layers.norm_toC]
  · rw [hp, Domain.seenMat, Domain.norm_turnMat, Layers.norm_toCMat]

/-- An `L²` norm in the windows, summed over all places. -/
theorem lintegral_places_enorm (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) {L : ℝ} (hL : 0 < L) {E E' : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup E'] (f : Lp E 2 D.boxMeasure) (R : ℝ × ℝ → Lp E' 2 (C.windowMeasure L))
    (hR : ∀ h, ∀ᵐ p ∂C.windowMeasure L, ‖R h p‖ = ‖f (D.wrap (C.move h p))‖) :
    ∫⁻ h in D.places, ‖R h‖ₑ ^ 2 = ENNReal.ofReal (C.windowVol L) * ‖f‖ₑ ^ 2 := by
  have hm : Measurable fun q => ‖f q‖ₑ ^ 2 := (Lp.stronglyMeasurable f).enorm.pow_const 2
  rw [enorm_sq_eq_lintegral f]
  refine Eq.trans ?_ (lintegral_places hD hk hL hm)
  refine lintegral_congr fun h => ?_
  rw [enorm_sq_eq_lintegral]
  exact lintegral_congr_ae ((hR h).mono fun p hp => by simp only [← ofReal_norm_eq_enorm, hp])

theorem enorm_sq_pair {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] (w : WithLp 2 (A × B)) :
    ‖w‖ₑ ^ 2 = ‖w.fst‖ₑ ^ 2 + ‖w.snd‖ₑ ^ 2 := by
  simp only [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2]

end Layers

/-- The energies in the windows add up to the energy of the disturbance. -/
theorem lintegral_placeL (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) {L : ℝ} (hL : 0 < L) (w : Pair D) :
    ∫⁻ h in D.places, ‖placeL hD hk L h w‖ₑ ^ 2 = ENNReal.ofReal (C.windowVol L) * ‖w‖ₑ ^ 2 := by
  have hu : Measurable fun x : (ℝ × ℝ) × Point => ‖w.fst (D.wrap (C.move x.1 x.2))‖ₑ ^ 2 :=
    ((Lp.stronglyMeasurable w.fst).enorm.pow_const 2).comp (Layers.measurable_fold_uncurry C D)
  have hf : Measurable fun h => ∫⁻ p in C.window L, ‖w.fst (D.wrap (C.move h p))‖ₑ ^ 2 := hu.lintegral_prod_right'
  have hfst : ∀ h, ‖(placeL hD hk L h w).fst‖ₑ ^ 2 = ∫⁻ p in C.window L, ‖w.fst (D.wrap (C.move h p))‖ₑ ^ 2 := fun h => by
    rw [enorm_sq_eq_lintegral]
    exact lintegral_congr_ae ((Layers.placeL_enorm_ae hD hk L h w).1.mono fun p hp => by simp only [← ofReal_norm_eq_enorm, hp])
  simp only [Layers.enorm_sq_pair]
  rw [lintegral_add_left (by simpa only [hfst] using hf), mul_add,
    Layers.lintegral_places_enorm hD hk hL w.fst _ fun h => (Layers.placeL_enorm_ae hD hk L h w).1,
    Layers.lintegral_places_enorm hD hk hL w.snd _ fun h => (Layers.placeL_enorm_ae hD hk L h w).2]

/-! ## Test fields -/

namespace Layers

theorem placeL_ae_of_test (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) (L : ℝ) (h : ℝ × ℝ) {φ : Point → Vec}
    (hφ : IsTestField D φ) {w : Pair D} (hw : w.fst =ᵐ[D.boxMeasure] φ) (hw' : w.snd =ᵐ[D.boxMeasure] gradient φ) :
    (placeL hD hk L h w).fst =ᵐ[C.windowMeasure L] C.seen h (fun p => toC (φ p)) ∧
      (placeL hD hk L h w).snd =ᵐ[C.windowMeasure L] C.seenMat h (fun p => toCMat (gradient φ p)) := by
  obtain ⟨K, hK⟩ := Layers.exists_map_le hD hk L (isCompact_singleton (x := h))
  have hq := Layers.quasiMeasurePreserving_of_le (Layers.measurable_fold C D h) (hK h rfl)
  obtain ⟨h₁, h₂⟩ := placeL_ae hD hk L h w
  refine ⟨?_, ?_⟩
  · filter_upwards [h₁, hq.ae hw] with p hp hp'
    rw [hp, Domain.seen, Domain.seen, hp', (Layers.test_wrap hD hφ.repeats _).1]
  · filter_upwards [h₂, hq.ae hw'] with p hp hp'
    rw [hp, Domain.seenMat, Domain.seenMat, hp', (Layers.test_wrap hD hφ.repeats _).2]

theorem exists_norm_placeL_le (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) (L : ℝ) {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h ∈ S, ∀ w, ‖placeL hD hk L h w‖ ≤ K * ‖w‖ := by
  obtain ⟨K, hK⟩ := Layers.exists_map_le hD hk L hS
  refine ⟨K, K.2, fun h hh w => le_of_sq_le_sq ?_ (by positivity)⟩
  obtain ⟨h₁, h₂⟩ := Layers.placeL_enorm_ae hD hk L h w
  have h₃ := Layers.norm_le_of_fold (Layers.measurable_fold C D h) (hK h hh) h₁
  have h₄ := Layers.norm_le_of_fold (Layers.measurable_fold C D h) (hK h hh) h₂
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, mul_add, ← mul_pow, ← mul_pow]
  gcongr

end Layers

/-- A disturbance of the space `V` seen from `h` depends continuously on `h`. -/
theorem continuous_placeL (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) (L : ℝ) {w : Pair D} (hw : w ∈ spaceV D) :
    Continuous fun h => placeL hD hk L h w := by
  let S : Submodule ℝ (Pair D) :=
    { carrier := {w | Continuous fun h => placeL hD hk L h w}
      add_mem' := fun {w w'} h₁ h₂ => by simpa only [mem_setOf_eq, map_add] using Continuous.fun_add h₁ h₂
      zero_mem' := by simpa only [mem_setOf_eq, map_zero] using continuous_const
      smul_mem' := fun c w h => by simpa only [mem_setOf_eq, map_smul] using Continuous.fun_const_smul h c }
  have hclosed : IsClosed (S : Set (Pair D)) := by
    refine isClosed_of_closure_subset fun w hw => continuous_iff_continuousAt.2 fun h₀ =>
      continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨K, hK0, hK⟩ := Layers.exists_norm_placeL_le (C := C) hD hk L (isCompact_closedBall h₀ 1)
    obtain ⟨w', hw', hdist⟩ := Metric.mem_closure_iff.1 hw (ε / (K + 1)) (by positivity)
    refine ⟨_, Metric.closedBall_mem_nhds h₀ one_pos, fun h => placeL hD hk L h w', (show Continuous _ from hw').continuousAt,
      fun h hh => hεu ?_⟩
    rw [dist_eq_norm, ← map_sub]
    refine (hK h hh _).trans_lt ?_
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hdist
    nlinarith [norm_nonneg (w - w')]
  have htest : testPairs D ≤ S := by
    rintro w ⟨φ, hφ, h₁, h₂⟩
    have hφ' := hφ.smooth.continuous
    have hc₁ := Layers.continuous_of_ae (Layers.continuous_seen C (Layers.continuous_toC.comp hφ'))
      fun h => (Layers.placeL_ae_of_test (C := C) hD hk L h hφ h₁ h₂).1
    have hc₂ := Layers.continuous_of_ae (Layers.continuous_seenMat C (Layers.continuous_toCMat.comp (continuous_gradient hφ.smooth)))
      fun h => (Layers.placeL_ae_of_test (C := C) hD hk L h hφ h₁ h₂).2
    exact (WithLp.prod_continuous_toLp 2 _ _).comp (hc₁.prodMk hc₂)
  rw [spaceV_eq_closure] at hw
  exact Submodule.topologicalClosure_minimal _ htest hclosed hw

/-- For a test field the window shows the field itself. -/
theorem placeL_of_test (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) (L : ℝ) (h : ℝ × ℝ) {φ : Point → Vec}
    (hφ : IsTestField D φ) {w : Pair D} (hw : w.fst =ᵐ[D.boxMeasure] φ) (hw' : w.snd =ᵐ[D.boxMeasure] gradient φ) :
    placeL hD hk L h w = winOf C L (C.seen h fun p => toC (φ p)) (C.seenMat h (gradientC fun p => toC (φ p))) := by
  obtain ⟨h₁, h₂⟩ := Layers.placeL_ae_of_test (C := C) hD hk L h hφ hw hw'
  rw [funext (Layers.gradientC_toC hφ.smooth)]
  have hslice : Continuous fun p : Point => ((h, p) : (ℝ × ℝ) × Point) := continuous_const.prodMk continuous_id
  have m₁ : MemLp (C.seen h fun p => toC (φ p)) 2 (C.windowMeasure L) :=
    Layers.memLp_window C L ((Layers.continuous_seen C (Layers.continuous_toC.comp hφ.smooth.continuous)).comp hslice)
  have m₂ : MemLp (C.seenMat h fun p => toCMat (gradient φ p)) 2 (C.windowMeasure L) :=
    Layers.memLp_window C L ((Layers.continuous_seenMat C (Layers.continuous_toCMat.comp (continuous_gradient hφ.smooth))).comp hslice)
  rw [winOf, dif_pos ⟨m₁, m₂⟩]
  exact (WithLp.ofLp_injective 2) (Prod.ext (Lp.ext (h₁.trans m₁.coeFn_toLp.symm)) (Lp.ext (h₂.trans m₂.coeFn_toLp.symm)))

/-! ## The energy form -/

namespace Layers

theorem wallCoord_eq (hk : D.IsPipe ↔ C.IsPipe) : C.wallCoord = D.wallCoord := by
  cases C <;> cases D <;> first | rfl | simp [Domain.IsPipe] at hk

theorem base_withDomain (F : ShearFlow) (hk : D.IsPipe ↔ F.domain.IsPipe) : (F.withDomain D).base = F.base := by
  rw [ShearFlow.base_eq, ShearFlow.base_eq, wallCoord_eq hk]
  rfl

theorem admissible_withDomain (F : ShearFlow) (hF : F.Admissible) (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe) :
    (F.withDomain D).Admissible where
  periods := hD
  smooth_channel := fun h => hF.smooth_channel fun h' => h (hk.2 h')
  smooth_pipe := fun h => hF.smooth_pipe (hk.1 h)
  shear_channel := fun h => hF.shear_channel fun h' => h (hk.2 h')
  shear_pipe := fun h => hF.shear_pipe (hk.1 h)
  no_rotation_pipe := fun h => hF.no_rotation_pipe (hk.1 h)

theorem wallCoord_wrap (D : Domain) (q : Point) : D.wallCoord (D.wrap q) = D.wallCoord q := by cases D <;> rfl

theorem partialD_wallCoord_wrap (D : Domain) (q : Point) (j : Fin 3) :
    partialD j D.wallCoord (D.wrap q) = partialD j D.wallCoord q := by
  cases D with
  | channel Lx Lz => exact (partialD_snd_fst j _).trans (partialD_snd_fst j q).symm
  | pipe Lx => exact (partialD_radius_sq j _).trans (partialD_radius_sq j q).symm
  | infiniteChannel => rfl
  | infinitePipe => rfl

theorem partialD_base_wrap (F : ShearFlow) (hF : F.Admissible) (hk : D.IsPipe ↔ F.domain.IsPipe) {q : Point}
    (hq : q ∈ F.domain.region) (j : Fin 3) : partialD j F.base (D.wrap q) = partialD j F.base q := by
  have hw : F.domain.wallCoord (D.wrap q) = F.domain.wallCoord q := by rw [wallCoord_eq hk, wallCoord_wrap]
  have hq' : D.wrap q ∈ F.domain.region := by
    rw [Domain.region, mem_setOf_eq, LocalEq.height_eq_of_wallCoord F.domain hw]
    exact hq
  rw [F.partialD_base hF hq, F.partialD_base hF hq', hw, wallCoord_eq hk, partialD_wallCoord_wrap]

theorem conj_turn_toC (C : Domain) (h : ℝ × ℝ) (f : Vec) (j : Fin 3) : conj (C.turn h (toC f) j) = C.turn h (toC f) j := by
  rw [Domain.turn_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [toC]

theorem turn_zero_component (C : Domain) (h : ℝ × ℝ) (f : CVec) : C.turn h f 0 = f 0 := by
  cases C <;> simp [Domain.turn, rotateVec]

/-- The production density does not change if a field is seen from another place. -/
theorem production_seen (F : ShearFlow) (hF : F.Admissible) (hk : D.IsPipe ↔ F.domain.IsPipe) (h : ℝ × ℝ) (f : Vec) {p : Point}
    (hp : p ∈ F.domain.region) :
    (F.domain.turn (-h) (toC f) 0 * ∑ j, conj (F.domain.turn (-h) (toC f) j) * (partialD j F.base p : ℂ)).re
      = (F.withDomain D).productionDensity f (D.wrap (F.domain.move h p)) := by
  have hq := LocalEq.mem_region_move F.domain h hp
  have h₁ := LocalEq.sum_turn_base F hF (-h) (toC f) hq
  rw [LocalEq.move_neg_move] at h₁
  simp only [conj_turn_toC]
  rw [h₁, turn_zero_component, ShearFlow.productionDensity, base_withDomain F hk]
  simp only [partialD_base_wrap F hF hk hq]
  rw [← Complex.ofReal_re (f 0 * ∑ j, f j * partialD j F.base (F.domain.move h p))]
  push_cast
  rfl

theorem integrable_production (F : ShearFlow) (hF : F.Admissible) (f : L2Vec F.domain) :
    Integrable (fun p => F.productionDensity (f p) p) F.domain.boxMeasure := by
  obtain ⟨B, -, hB⟩ := F.isBilinearDensity_symm hF
  refine (hB.integrable f f).congr (Eventually.of_forall fun p => ?_)
  simp only [ShearFlow.symmDensity, ShearFlow.shear, ShearFlow.productionDensity]
  ring

/-- Squares of norms: from `[0, ∞]` to real numbers. -/
theorem integral_norm_sq {X E E' : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] [NormedAddCommGroup E']
    {u : X → E} (hu : AEStronglyMeasurable u μ) {V : ℝ} (hV : 0 ≤ V) {f : E'}
    (h : ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ = ENNReal.ofReal V * ‖f‖ₑ ^ 2) :
    Integrable (fun x => ‖u x‖ ^ 2) μ ∧ ∫ x, ‖u x‖ ^ 2 ∂μ = V * ‖f‖ ^ 2 := by
  have he : ∀ x, ENNReal.ofReal (‖u x‖ ^ 2) = ‖u x‖ₑ ^ 2 := fun x => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  have hm : AEStronglyMeasurable (fun x => ‖u x‖ ^ 2) μ := hu.norm.pow 2
  have hr : ENNReal.ofReal V * ‖f‖ₑ ^ 2 = ENNReal.ofReal (V * ‖f‖ ^ 2) := by
    rw [ENNReal.ofReal_mul hV, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  have h0 : 0 ≤ᵐ[μ] fun x => ‖u x‖ ^ 2 := Eventually.of_forall fun x => by positivity
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal h0]
    simp only [he]
    rw [h, hr]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
    simp only [he]
    rw [h, hr, ENNReal.toReal_ofReal (by positivity)]

theorem windowVol_nonneg (C : Domain) {L : ℝ} (hL : 0 < L) : 0 ≤ C.windowVol L := by
  have := Real.pi_pos
  cases C <;> simp only [Domain.windowVol] <;> positivity

end Layers

/-- The energy form of a disturbance is the sum of the energy forms in the windows. -/
theorem integral_winEnergy_placeL (F : ShearFlow) (hF : F.Admissible) (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe)
    {L : ℝ} (hL : 0 < L) (ν : ℝ) {w : Pair D} (hw : w ∈ spaceV D) :
    Integrable (fun h => winEnergy F L ν (placeL hD hk L h w)) (volume.restrict D.places) ∧
      ∫ h in D.places, winEnergy F L ν (placeL hD hk L h w) = F.domain.windowVol L * (F.withDomain D).energyForm ν w := by
  have hint : IntegrableOn (fun q => (F.withDomain D).productionDensity (w.fst q) q) D.cell :=
    Layers.integrable_production (F.withDomain D) (Layers.admissible_withDomain F hF hD hk) w.fst
  obtain ⟨i₁, e₁⟩ := Layers.integral_places hD hk hL hint
  have hprod : ∀ h, ∫ p in F.domain.window L, ((placeL hD hk L h w).fst p 0 *
      ∑ j, conj ((placeL hD hk L h w).fst p j) * (partialD j F.base p : ℂ)).re =
        ∫ p in F.domain.window L, (F.withDomain D).productionDensity (w.fst (D.wrap (F.domain.move h p))) (D.wrap (F.domain.move h p)) :=
    fun h => integral_congr_ae (by
      filter_upwards [(placeL_ae hD hk L h w).1, Layers.ae_mem_window F.domain L] with p hp hp'
      simp only [hp, Domain.seen]
      exact Layers.production_seen F hF hk h _ hp'.2.1)
  have hc : Continuous fun h => (placeL hD hk L h w).snd :=
    (WithLp.sndL 2 ℝ (Lp CVec 2 (F.domain.windowMeasure L)) (Lp CMat 2 (F.domain.windowMeasure L))).continuous.comp
      (continuous_placeL hD hk L hw)
  obtain ⟨i₂, e₂⟩ := Layers.integral_norm_sq (μ := volume.restrict D.places) hc.aestronglyMeasurable
    (Layers.windowVol_nonneg F.domain hL) (Layers.lintegral_places_enorm hD hk hL w.snd _ fun h => (Layers.placeL_enorm_ae hD hk L h w).2)
  simp only [winEnergy, hprod]
  refine ⟨(i₂.const_mul ν).add i₁, ?_⟩
  rw [integral_add (i₂.const_mul ν) i₁, integral_const_mul, e₁, e₂, smul_eq_mul]
  change _ = F.domain.windowVol L * (ν * ‖w.snd‖ ^ 2 + ∫ q in D.cell, (F.withDomain D).productionDensity (w.fst q) q)
  ring

end ShearStability
