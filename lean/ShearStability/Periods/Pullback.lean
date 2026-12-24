-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Layers

/-!
# Square integrable fields of the box, seen in a window

If a map covers the box only finitely often, the composition with it is a bounded map between the spaces `L²`. This is applied to the map that moves
the window to a place and folds it into the box.
-/

@[expose] public section

namespace ShearStability.Layers

open MeasureTheory Set Filter Topology LocalEq
open scoped ContDiff ENNReal NNReal

/-! ## Composition with a map -/

section Fold

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {μ ν : Measure Point} {Φ : Point → Point} {K : ℝ≥0}

theorem quasiMeasurePreserving_of_le (hΦ : Measurable Φ) (hK : Measure.map Φ μ ≤ ((K ^ 2 : ℝ≥0) : ℝ≥0∞) • ν) :
    MeasureTheory.QuasiMeasurePreserving Φ μ ν := ⟨hΦ, Measure.absolutelyContinuous_of_le_smul hK⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ E'] in
theorem norm_le_of_fold (hΦ : Measurable Φ) (hK : Measure.map Φ μ ≤ ((K ^ 2 : ℝ≥0) : ℝ≥0∞) • ν) {f : Lp E 2 ν} {F : Lp E' 2 μ}
    (h : ∀ᵐ p ∂μ, ‖F p‖ = ‖f (Φ p)‖) : ‖F‖ ≤ K * ‖f‖ := by
  have hm : Measurable fun q => ‖f q‖ₑ ^ 2 := (Lp.stronglyMeasurable f).enorm.pow_const 2
  have h₁ : ‖F‖ₑ ^ 2 ≤ ((K ^ 2 : ℝ≥0) : ℝ≥0∞) * ‖f‖ₑ ^ 2 := by
    calc ‖F‖ₑ ^ 2 = ∫⁻ p, ‖f (Φ p)‖ₑ ^ 2 ∂μ := by
          rw [enorm_sq_eq_lintegral]
          exact lintegral_congr_ae (h.mono fun p hp => by simp only [← ofReal_norm_eq_enorm, hp])
      _ = ∫⁻ q, ‖f q‖ₑ ^ 2 ∂(Measure.map Φ μ) := (lintegral_map hm hΦ).symm
      _ ≤ ∫⁻ q, ‖f q‖ₑ ^ 2 ∂(((K ^ 2 : ℝ≥0) : ℝ≥0∞) • ν) := lintegral_mono' hK le_rfl
      _ = ((K ^ 2 : ℝ≥0) : ℝ≥0∞) * ‖f‖ₑ ^ 2 := by rw [lintegral_smul_measure, ← enorm_sq_eq_lintegral, smul_eq_mul]
  have h₂ : ‖F‖ ^ 2 ≤ K ^ 2 * ‖f‖ ^ 2 := by
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm] at h₁
    exact_mod_cast h₁
  exact le_of_sq_le_sq (by rwa [mul_pow]) (by positivity)

/-- The composition with `Φ`, followed by a linear isometry of the values. -/
theorem exists_pullback (hΦ : Measurable Φ) (hK : Measure.map Φ μ ≤ ((K ^ 2 : ℝ≥0) : ℝ≥0∞) • ν) (A : E →L[ℝ] E')
    (hA : ∀ e, ‖A e‖ = ‖e‖) : ∃ R : Lp E 2 ν →L[ℝ] Lp E' 2 μ, ∀ f, R f =ᵐ[μ] fun p => A (f (Φ p)) := by
  have hq := quasiMeasurePreserving_of_le hΦ hK
  have hmem : ∀ f : Lp E 2 ν, MemLp (fun p => A (f (Φ p))) 2 μ := fun f =>
    A.comp_memLp' (((Lp.memLp f).of_measure_le_smul ENNReal.coe_ne_top hK).comp_of_map hΦ.aemeasurable)
  let R₀ : Lp E 2 ν →ₗ[ℝ] Lp E' 2 μ :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp, hq.ae (Lp.coeFn_add f g),
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)] with p h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, map_add]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp, hq.ae (Lp.coeFn_smul c f),
          Lp.coeFn_smul c ((hmem f).toLp _)] with p h1 h2 h4 h5
        rw [h1, RingHom.id_apply, h5, Pi.smul_apply, h2, h4, Pi.smul_apply, map_smul] }
  refine ⟨R₀.mkContinuous K fun f => norm_le_of_fold hΦ hK ?_, fun f => (hmem f).coeFn_toLp⟩
  filter_upwards [(hmem f).coeFn_toLp] with p hp
  exact (congrArg norm hp).trans (hA _)

end Fold

variable {C D : Domain} {L : ℝ}

/-- The window covers the box finitely often, uniformly for the places of a compact set. -/
theorem exists_map_le (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) (L : ℝ) {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    ∃ K : ℝ≥0, ∀ h ∈ S, Measure.map (fun p => D.wrap (C.move h p)) (C.windowMeasure L) ≤ ((K ^ 2 : ℝ≥0) : ℝ≥0∞) • D.boxMeasure := by
  obtain ⟨ι, v, T⟩ := exists_tiling hD
  obtain ⟨N, hN⟩ := exists_layer_le T C L hS
  refine ⟨N, fun h hh => Measure.le_iff.2 fun s hs => ?_⟩
  have hm : Measurable (s.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hs
  have h₁ : Measure.map (fun p => D.wrap (C.move h p)) (C.windowMeasure L) s
      = ∫⁻ p in C.window L, s.indicator (fun _ => 1) (D.wrap (C.move h p)) := by
    rw [Measure.map_apply (measurable_fold C D h) hs, ← lintegral_indicator_one (measurable_fold C D h hs)]
    rfl
  have h₂ : D.boxMeasure s = ∫⁻ p in D.cell, s.indicator (fun _ => 1) p := (lintegral_indicator_one hs).symm
  have h₃ : (N : ℝ≥0∞) ≤ (((N : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast Nat.le_self_pow two_ne_zero N
  rw [h₁, lintegral_window T hk L h hm, Measure.smul_apply, smul_eq_mul, h₂, ← lintegral_const_mul _ hm]
  refine setLIntegral_mono (hm.const_mul _) fun p hp => ?_
  rw [mul_comm]
  gcongr
  exact (hN h hh p hp).trans h₃

/-! ## The values -/

theorem norm_toC (f : Vec) : ‖toC f‖ = ‖f‖ := by
  simp [toC, EuclideanSpace.norm_eq]

theorem norm_toCMat (G : Mat) : ‖toCMat G‖ = ‖G‖ := by
  simp [toCMat, EuclideanSpace.norm_eq]

theorem turnMat_add (C : Domain) (h : ℝ × ℝ) (G H : CMat) : C.turnMat h (G + H) = C.turnMat h G + C.turnMat h H := by
  ext ⟨j, i⟩
  simp only [Domain.turnMat_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem turnMat_smul (C : Domain) (h : ℝ × ℝ) (c : ℝ) (G : CMat) : C.turnMat h (c • G) = c • C.turnMat h G := by
  ext ⟨j, i⟩
  simp only [Domain.turnMat_apply, PiLp.smul_apply, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem turn_smul_real (C : Domain) (h : ℝ × ℝ) (c : ℝ) (f : CVec) : C.turn h (c • f) = c • C.turn h f := by
  ext i
  simp only [Domain.turn_apply, PiLp.smul_apply, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A real velocity as a complex one, turned. -/
noncomputable def turnL (C : Domain) (h : ℝ × ℝ) : Vec →L[ℝ] CVec := LinearMap.toContinuousLinearMap
  { toFun := fun f => C.turn h (toC f)
    map_add' := fun f g => by
      rw [← Domain.turn_add]
      congr 1
      ext i
      simp [toC]
    map_smul' := fun c f => by
      rw [RingHom.id_apply, ← turn_smul_real]
      congr 1
      ext i
      simp [toC] }

theorem turnL_apply (C : Domain) (h : ℝ × ℝ) (f : Vec) : turnL C h f = C.turn h (toC f) := rfl

/-- A real gradient as a complex one, turned. -/
noncomputable def turnMatL (C : Domain) (h : ℝ × ℝ) : Mat →L[ℝ] CMat := LinearMap.toContinuousLinearMap
  { toFun := fun f => C.turnMat h (toCMat f)
    map_add' := fun f g => by
      rw [← turnMat_add]
      congr 1
      ext i
      simp [toCMat]
    map_smul' := fun c f => by
      rw [RingHom.id_apply, ← turnMat_smul]
      congr 1
      ext i
      simp [toCMat] }

theorem turnMatL_apply (C : Domain) (h : ℝ × ℝ) (f : Mat) : turnMatL C h f = C.turnMat h (toCMat f) := rfl

/-- Seeing a disturbance from a place is a bounded linear map into the window. -/
theorem exists_place (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) (L : ℝ) (h : ℝ × ℝ) :
    ∃ R : Pair D →L[ℝ] WinPair C L, ∀ w,
      (R w).fst =ᵐ[C.windowMeasure L] C.seen h (fun p => toC (w.fst (D.wrap p))) ∧
      (R w).snd =ᵐ[C.windowMeasure L] C.seenMat h (fun p => toCMat (w.snd (D.wrap p))) := by
  obtain ⟨K, hK⟩ := exists_map_le hD hk L (isCompact_singleton (x := h))
  have hK := hK h rfl
  obtain ⟨R₁, h₁⟩ := exists_pullback (measurable_fold C D h) hK (turnL C (-h)) fun f => by
    rw [turnL_apply, Domain.norm_turn, norm_toC]
  obtain ⟨R₂, h₂⟩ := exists_pullback (measurable_fold C D h) hK (turnMatL C (-h)) fun f => by
    rw [turnMatL_apply, Domain.norm_turnMat, norm_toCMat]
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Lp CVec 2 (C.windowMeasure L)) (Lp CMat 2 (C.windowMeasure L))
  exact ⟨e.symm.toContinuousLinearMap.comp ((R₁.comp (WithLp.fstL 2 ℝ (L2Vec D) (L2Mat D))).prod
    (R₂.comp (WithLp.sndL 2 ℝ (L2Vec D) (L2Mat D)))), fun w => ⟨h₁ w.fst, h₂ w.snd⟩⟩

/-! ## Continuous fields in the window -/

theorem isFiniteMeasure_window (C : Domain) (L : ℝ) : IsFiniteMeasure (C.windowMeasure L) := by
  refine ⟨?_⟩
  rw [Domain.windowMeasure, Measure.restrict_apply_univ]
  exact (measure_mono (window_subset C L)).trans_lt (isCompact_closedBall _ _).measure_lt_top

theorem ae_mem_window (C : Domain) (L : ℝ) : ∀ᵐ p ∂C.windowMeasure L, p ∈ C.window L := ae_restrict_mem (measurableSet_window C L)

theorem memLp_window {E : Type*} [NormedAddCommGroup E] [SecondCountableTopologyEither Point E] (C : Domain) (L : ℝ) {f : Point → E}
    (hf : Continuous f) : MemLp f 2 (C.windowMeasure L) := by
  have := isFiniteMeasure_window C L
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Point) (max L 1)).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable B ?_
  filter_upwards [ae_mem_window C L] with p hp using hB p (window_subset C L hp)

/-- A continuous family of fields is a continuous family in `L²` of the window. -/
theorem continuous_of_ae {E : Type*} [NormedAddCommGroup E] {H : Type*} [TopologicalSpace H] {Ψ : H → Point → E}
    (hΨ : Continuous fun x : H × Point => Ψ x.1 x.2) {f : H → Lp E 2 (C.windowMeasure L)}
    (hf : ∀ h, f h =ᵐ[C.windowMeasure L] Ψ h) : Continuous f := by
  have := isFiniteMeasure_window C L
  refine continuous_iff_continuousAt.2 fun h₀ => Metric.continuousAt_iff'.2 fun ε hε => ?_
  set M : ℝ := (measureUnivNNReal (C.windowMeasure L) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ with hM
  have hM0 : 0 ≤ M := by positivity
  have hδ : 0 < ε / (M + 1) := by positivity
  have hev : ∀ᶠ h in 𝓝 h₀, ∀ p ∈ Metric.closedBall (0 : Point) (max L 1), ‖Ψ h p - Ψ h₀ p‖ < ε / (M + 1) := by
    refine (isCompact_closedBall (0 : Point) (max L 1)).eventually_forall_of_forall_eventually fun p _ => ?_
    have hc : Continuous fun x : H × Point => ‖Ψ x.1 x.2 - Ψ h₀ x.2‖ :=
      (hΨ.sub (hΨ.comp (continuous_const.prodMk continuous_snd))).norm
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [hev] with h hh
  have hb : ∀ᵐ p ∂C.windowMeasure L, ‖(f h - f h₀) p‖ ≤ ε / (M + 1) := by
    filter_upwards [ae_mem_window C L, hf h, hf h₀, Lp.coeFn_sub (f h) (f h₀)] with p h1 h2 h3 h4
    rw [h4, Pi.sub_apply, h2, h3]
    exact (hh p (window_subset C L h1)).le
  rw [dist_eq_norm]
  refine (Lp.norm_le_of_ae_bound hδ.le hb).trans_lt ?_
  change M * (ε / (M + 1)) < ε
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

theorem continuous_entry (C : Domain) (i j : Fin 3) : Continuous fun h : ℝ × ℝ => C.entry h i j := by
  have hrot : Continuous fun h : ℝ × ℝ => rotEntry h.2 i j := by
    fin_cases i <;> fin_cases j <;> simp [rotEntry] <;> fun_prop
  cases C
  · exact continuous_const
  · exact hrot
  · exact continuous_const
  · exact hrot

theorem continuous_toC : Continuous toC := by
  unfold toC
  fun_prop

theorem continuous_toCMat : Continuous toCMat := by
  unfold toCMat
  fun_prop

theorem continuous_seen (C : Domain) {φ : Point → CVec} (hφ : Continuous φ) :
    Continuous fun x : (ℝ × ℝ) × Point => C.seen x.1 φ x.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi (f := fun (x : (ℝ × ℝ) × Point) i => C.seen x.1 φ x.2 i) fun i => ?_)
  simp only [seen_apply]
  refine continuous_finset_sum _ fun j _ => ?_
  exact (Complex.continuous_ofReal.comp ((continuous_entry C j i).comp continuous_fst)).mul
    ((EuclideanSpace.proj j : CVec →L[ℂ] ℂ).continuous.comp (hφ.comp (continuous_move_uncurry C)))

theorem continuous_seenMat (C : Domain) {G : Point → CMat} (hG : Continuous G) :
    Continuous fun x : (ℝ × ℝ) × Point => C.seenMat x.1 G x.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi (f := fun (x : (ℝ × ℝ) × Point) ji => C.seenMat x.1 G x.2 ji) ?_)
  rintro ⟨j, i⟩
  simp only [Domain.seenMat, Domain.turnMat_apply, Domain.entry_neg]
  refine continuous_finset_sum _ fun j' _ => continuous_finset_sum _ fun i' _ => ?_
  exact (Complex.continuous_ofReal.comp (((continuous_entry C j' j).comp continuous_fst).mul
    ((continuous_entry C i' i).comp continuous_fst))).mul
      ((EuclideanSpace.proj (j', i') : CMat →L[ℂ] ℂ).continuous.comp (hG.comp (continuous_move_uncurry C)))

/-! ## Periodic fields -/

theorem fract_mul_eq {c : ℝ} (hc : 0 < c) (x : ℝ) : Int.fract (x / c) * c = x - ⌊x / c⌋ * c := by
  rw [Int.fract, sub_mul, div_mul_cancel₀ _ hc.ne']

theorem apply_wrap_pipe {X : Type*} {f : Point → X} {Lx : ℝ} (hx : 0 < Lx) (h : ∀ p, f (p + (Lx, 0, 0)) = f p) (q : Point) :
    f (Int.fract (q.1 / Lx) * Lx, q.2) = f q := by
  have hper : Function.Periodic (fun x => f (x, q.2)) Lx := fun x => by
    have h' := h (x, q.2)
    rwa [Prod.mk_add_mk, show q.2 + ((0, 0) : ℝ × ℝ) = q.2 from add_zero _] at h'
  rw [fract_mul_eq hx]
  exact hper.sub_int_mul_eq _

theorem apply_wrap_channel {X : Type*} {f : Point → X} {Lx Lz : ℝ} (hx : 0 < Lx) (hz : 0 < Lz) (h : ∀ p, f (p + (Lx, 0, 0)) = f p)
    (h' : ∀ p, f (p + (0, 0, Lz)) = f p) (q : Point) :
    f (Int.fract (q.1 / Lx) * Lx, q.2.1, Int.fract (q.2.2 / Lz) * Lz) = f q := by
  have hper : Function.Periodic (fun z => f (q.1, q.2.1, z)) Lz := fun z => by simpa using h' (q.1, q.2.1, z)
  refine (apply_wrap_pipe hx h (q.1, q.2.1, Int.fract (q.2.2 / Lz) * Lz)).trans ?_
  rw [fract_mul_eq hz]
  exact hper.sub_int_mul_eq _

theorem gradient_add_period {φ : Point → Vec} {a : Point} (h : ∀ p, φ (p + a) = φ p) (p : Point) : gradient φ (p + a) = gradient φ p := by
  rw [← gradient_translate, funext h]

/-- A test field and its gradient do not change if a point is moved into the box of periods. -/
theorem test_wrap (hD : D.PosPeriods) {φ : Point → Vec} (hφ : D.Repeats φ) (q : Point) :
    φ (D.wrap q) = φ q ∧ gradient φ (D.wrap q) = gradient φ q := by
  cases D with
  | channel Lx Lz => exact ⟨apply_wrap_channel hD.1 hD.2 hφ.1 hφ.2 q,
      apply_wrap_channel hD.1 hD.2 (gradient_add_period hφ.1) (gradient_add_period hφ.2) q⟩
  | pipe Lx => exact ⟨apply_wrap_pipe hD hφ q, apply_wrap_pipe hD (gradient_add_period hφ) q⟩
  | infiniteChannel => exact ⟨rfl, rfl⟩
  | infinitePipe => exact ⟨rfl, rfl⟩

theorem gradientC_toC {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) (p : Point) : gradientC (fun p => toC (φ p)) p = toCMat (gradient φ p) := by
  ext ⟨j, i⟩
  have hd := ((contDiff_component hφ i).differentiable one_ne_zero p).hasFDerivAt
  have h : HasFDerivAt (fun x => (φ x i : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (fun x => φ x i) p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p hd
  change fderiv ℝ (fun x => (φ x i : ℂ)) p (axis j) = _
  rw [h.fderiv]
  rfl

end ShearStability.Layers
