-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Wave
public import ShearStability.Periods.WideMeasure

/-!
# Elementary facts on fields with one wavevector, and the critical fields under (H)
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C : Domain} {k k' : ℝ × ℝ}

theorem memLp_window_of_continuous (C : Domain) (L : ℝ) {E : Type*} [NormedAddCommGroup E] [SecondCountableTopologyEither Point E]
    {f : Point → E} (hf : Continuous f) : MemLp f 2 (C.windowMeasure L) :=
  memLp_window C L hf

theorem IsWaveField.zero (C : Domain) (k : ℝ × ℝ) : IsWaveField C k 0 := isWaveField_zero C k

theorem IsWaveField.add {φ ψ : Point → CVec} (hφ : IsWaveField C k φ) (hψ : IsWaveField C k ψ) : IsWaveField C k (φ + ψ) :=
  hφ.add_aux hψ

theorem IsWaveField.smul {φ : Point → CVec} (c : ℂ) (hφ : IsWaveField C k φ) : IsWaveField C k (c • φ) := hφ.smul_aux c

/-- The complex conjugate field has the opposite wavevector. -/
theorem IsWaveField.conj {φ : Point → CVec} (hφ : IsWaveField C k φ) :
    IsWaveField C (-k) fun p => WithLp.toLp 2 fun i => (starRingEnd ℂ) (φ p i) :=
  hφ.conj_aux

/-- Seen from another place a field with one wavevector changes by a phase factor only. -/
theorem IsWaveField.seen_eq {ψ : Point → CVec} (hψ : IsWaveField C k ψ) (h : ℝ × ℝ) (p : Point) :
    C.seen h ψ p = phaseOf k h • ψ p ∧ C.seenMat h (gradientC ψ) p = phaseOf k h • gradientC ψ p :=
  hψ.seen_eq_aux h p

theorem IsWaveField.isWeakWave {ψ : Point → CVec} (hψ : IsWaveField C k ψ) : IsWeakWave C k ψ (gradientC ψ) :=
  ⟨fun L => hψ.isSquare_window L, fun _ => ψ, fun _ => hψ, fun _ => tendsto_const_nhds⟩

theorem IsWeakWave.add {w w' : Point → CVec} {G G' : Point → CMat} (h : IsWeakWave C k w G) (h' : IsWeakWave C k w' G') :
    IsWeakWave C k (w + w') (G + G') := by
  obtain ⟨hm, ψ, hψ, ht⟩ := h
  obtain ⟨hm', ψ', hψ', ht'⟩ := h'
  refine ⟨fun L => IsSquare.add (hm L) (hm' L), fun n => ψ n + ψ' n, fun n => (hψ n).add (hψ' n), fun L => ?_⟩
  have h₁ := (ht L).add (ht' L)
  simp only [winOf_eq_pairOf] at h₁ ⊢
  rw [pairOf_add (hm L) (hm' L)]
  refine h₁.congr fun n => ?_
  rw [wave_gradientC_add (hψ n).differentiable (hψ' n).differentiable,
    pairOf_add ((hψ n).isSquare_window L) ((hψ' n).isSquare_window L)]

theorem IsWeakWave.smul {w : Point → CVec} {G : Point → CMat} (c : ℂ) (h : IsWeakWave C k w G) :
    IsWeakWave C k (c • w) (c • G) := by
  obtain ⟨hm, ψ, hψ, ht⟩ := h
  refine ⟨fun L => IsSquare.smul c (hm L), fun n => c • ψ n, fun n => (hψ n).smul c, fun L => ?_⟩
  have h₁ := (ht L).const_smul c
  simp only [winOf_eq_pairOf] at h₁ ⊢
  rw [pairOf_smul c (hm L)]
  refine h₁.congr fun n => ?_
  rw [wave_gradientC_smul (hψ n).differentiable, pairOf_smul c ((hψ n).isSquare_window L)]

theorem IsWeakWave.seen_ae {w : Point → CVec} {G : Point → CMat} (hw : IsWeakWave C k w G) (h : ℝ × ℝ) :
    ∀ᵐ p ∂volume.restrict {p | C.height p < 1}, C.seen h w p = phaseOf k h • w p ∧ C.seenMat h G p = phaseOf k h • G p := by
  obtain ⟨hm, ψ, hψ, ht⟩ := hw
  refine C.ae_region_of_window fun n => ?_
  set L : ℝ := n + |h.1| + |h.2| with hL
  obtain ⟨s, -, hs⟩ := exists_subseq_ae (fun j => (hψ j).isSquare_window L) (hm L) (ht L)
  have hs' : ∀ᵐ p : Point, p ∈ C.window L → Tendsto (fun j => ψ (s j) p) atTop (𝓝 (w p)) ∧
      Tendsto (fun j => gradientC (ψ (s j)) p) atTop (𝓝 (G p)) := (ae_restrict_iff' (C.measurableSet_window L)).1 hs
  rw [ae_restrict_iff' (C.measurableSet_window _)]
  filter_upwards [hs', (C.measurePreserving_move h).quasiMeasurePreserving.ae hs'] with p h₁ h₂ hp
  have hsub : C.window n ⊆ C.window L := C.window_mono (by linarith [abs_nonneg h.1, abs_nonneg h.2])
  obtain ⟨a₁, a₂⟩ := h₁ (hsub hp)
  obtain ⟨b₁, b₂⟩ := h₂ (C.move_mem_window h hp)
  constructor
  · refine tendsto_nhds_unique (((C.continuous_turn (-h)).tendsto _).comp b₁) ((a₁.const_smul (phaseOf k h)).congr fun j => ?_)
    exact ((hψ (s j)).seen_eq h p).1.symm
  · refine tendsto_nhds_unique (((C.continuous_turnMat (-h)).tendsto _).comp b₂) ((a₂.const_smul (phaseOf k h)).congr fun j => ?_)
    exact ((hψ (s j)).seen_eq h p).2.symm

/-- The integral of an invariant function over the window is a multiple of the integral over the cross-section. -/
theorem integral_window_eq_unit (C : Domain) {L : ℝ} (hL : 0 < L) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Point → E} (hg : LocallyIntegrableOn g {p | C.height p < 1}) (hinv : ∀ h, ∀ᵐ p ∂volume.restrict {p | C.height p < 1}, g (C.move h p) = g p)
    (hint : IntegrableOn g (C.window L)) :
    IntegrableOn g C.unitCell ∧ ∫ p in C.window L, g p = (C.windowVol L / C.turnVol) • ∫ p in C.unitCell, g p :=
  setIntegral_window_eq C hL hg.aestronglyMeasurable hinv hint

/-! ## The norms of weak waves -/

/-- A field that is square integrable in every window is measurable in the flow region. -/
theorem aestronglyMeasurable_region {E : Type*} [NormedAddCommGroup E] {f : Point → E} (hf : ∀ L, MemLp f 2 (C.windowMeasure L)) :
    AEStronglyMeasurable f (volume.restrict {p | C.height p < 1}) := by
  have h : {p | C.height p < 1} = ⋃ n : ℕ, C.window n :=
    Subset.antisymm (fun p hp => mem_iUnion.2 (C.exists_mem_window hp)) (iUnion_subset fun n => C.wave_window_subset_region n)
  rw [h, aestronglyMeasurable_iUnion_iff]
  exact fun n => (hf n).aestronglyMeasurable

theorem IsWeakWave.isSquare_unit {w : Point → CVec} {G : Point → CMat} (hw : IsWeakWave C k w G) : IsSquare C.unitMeasure w G :=
  IsSquare.mono C.unitMeasure_le (hw.1 2)

theorem integral_norm_sq_window {E : Type*} [NormedAddCommGroup E] {f : Point → E} (hf : ∀ L, MemLp f 2 (C.windowMeasure L))
    (hinv : ∀ h, ∀ᵐ p ∂volume.restrict {p | C.height p < 1}, ‖f (C.move h p)‖ = ‖f p‖) {L : ℝ} (hL : 0 < L) :
    ∫ p in C.window L, ‖f p‖ ^ 2 = C.windowVol L / C.turnVol * ∫ p in C.unitCell, ‖f p‖ ^ 2 := by
  refine (setIntegral_window_eq C hL ((aestronglyMeasurable_region hf).norm.pow 2) (fun h => ?_) ?_).2
  · filter_upwards [hinv h] with p hp
    simp only [Pi.pow_apply, hp]
  · exact (memLp_two_iff_integrable_sq_norm (hf L).aestronglyMeasurable).1 (hf L)

/-- The norm in the window and over the cross-section. -/
theorem IsWeakWave.norm_sq_winOf {w : Point → CVec} {G : Point → CMat} (hw : IsWeakWave C k w G) {L : ℝ} (hL : 0 < L) :
    ‖(winOf C L w G).fst‖ ^ 2 = C.windowVol L / C.turnVol * ∫ p in C.unitCell, ‖w p‖ ^ 2 ∧
      ‖(winOf C L w G).snd‖ ^ 2 = C.windowVol L / C.turnVol * ∫ p in C.unitCell, ‖G p‖ ^ 2 := by
  have hs : ∀ h, ∀ᵐ p ∂volume.restrict {p | C.height p < 1}, ‖w (C.move h p)‖ = ‖w p‖ ∧ ‖G (C.move h p)‖ = ‖G p‖ := by
    intro h
    filter_upwards [hw.seen_ae h] with p hp
    have k₁ := congrArg norm hp.1
    have k₂ := congrArg norm hp.2
    rw [norm_smul, wave_norm_phaseOf, one_mul, Domain.seen, C.wave_norm_turn] at k₁
    rw [norm_smul, wave_norm_phaseOf, one_mul, Domain.seenMat, C.wave_norm_turnMat] at k₂
    exact ⟨k₁, k₂⟩
  constructor
  · rw [← integral_norm_sq_window (fun L => (hw.1 L).1) (fun h => (hs h).mono fun p hp => hp.1) hL]
    exact norm_sq_pairOf_fst (hw.1 L)
  · rw [← integral_norm_sq_window (fun L => (hw.1 L).2) (fun h => (hs h).mono fun p hp => hp.2) hL]
    exact norm_sq_pairOf_snd (hw.1 L)

/-- A weak wave that vanishes over the cross-section vanishes in every window. -/
theorem IsWeakWave.winOf_eq_zero_iff {w : Point → CVec} {G : Point → CMat} (hw : IsWeakWave C k w G) {L : ℝ} (hL : 0 < L) :
    winOf C L w G = 0 ↔ pairOf C.unitMeasure w G = 0 := by
  obtain ⟨h₁, h₂⟩ := hw.norm_sq_winOf hL
  have k₁ : ‖(pairOf C.unitMeasure w G).fst‖ ^ 2 = ∫ p in C.unitCell, ‖w p‖ ^ 2 := norm_sq_pairOf_fst hw.isSquare_unit
  have k₂ : ‖(pairOf C.unitMeasure w G).snd‖ ^ 2 = ∫ p in C.unitCell, ‖G p‖ ^ 2 := norm_sq_pairOf_snd hw.isSquare_unit
  rw [← k₁] at h₁
  rw [← k₂] at h₂
  have hr := (C.ratio_pos hL).ne'
  constructor
  · intro h
    have z₁ : ‖(winOf C L w G).fst‖ ^ 2 = 0 := by rw [h]; simp
    have z₂ : ‖(winOf C L w G).snd‖ ^ 2 = 0 := by rw [h]; simp
    rw [h₁] at z₁
    rw [h₂] at z₂
    exact eq_zero_of_norm_sq ((mul_eq_zero.1 z₁).resolve_left hr) ((mul_eq_zero.1 z₂).resolve_left hr)
  · intro h
    refine eq_zero_of_norm_sq (h₁.trans ?_) (h₂.trans ?_)
    · rw [h]; simp
    · rw [h]; simp

/-! ## The energy form of weak waves -/

theorem ShearFlow.waveProduction_self_re (F : ShearFlow) (hF : F.Admissible) (f : Lp CVec 2 F.domain.unitMeasure) :
    (F.waveProduction f f).re = ∫ p, (F.productionC (f p) p).re ∂F.domain.unitMeasure := by
  obtain ⟨K, -, hT⟩ := F.exists_shear hF
  obtain ⟨T, -, hT⟩ := hT f
  have h := integral_re (hT f).1
  refine h.symm.trans (integral_congr_ae (ae_of_all _ fun p => ?_))
  exact F.polarC_self_re (f p) p

/-- The real part of the energy form. -/
theorem waveEnergy_self_re (F : ShearFlow) (hF : F.Admissible) (ν : ℝ) {f : WavePair F.domain} {w : Point → CVec}
    {G : Point → CMat} (h₁ : f.fst =ᵐ[F.domain.unitMeasure] w) (h₂ : f.snd =ᵐ[F.domain.unitMeasure] G) :
    (waveEnergy F ν w G w G).re = ν * ‖f.snd‖ ^ 2 + (F.waveProduction f.fst f.fst).re := by
  rw [waveEnergy_eq F hF ν h₁ h₂ h₁ h₂, Complex.add_re, Complex.re_ofReal_mul]
  congr 2
  exact inner_self_eq_norm_sq (𝕜 := ℂ) f.snd

/-- The energy form in the window and over the cross-section. -/
theorem IsWeakWave.winEnergy_eq (F : ShearFlow) (hF : F.Admissible) {w : Point → CVec} {G : Point → CMat}
    (hw : IsWeakWave F.domain k w G) {L : ℝ} (hL : 0 < L) (ν : ℝ) :
    winEnergy F L ν (winOf F.domain L w G) = F.domain.windowVol L / F.domain.turnVol * (waveEnergy F ν w G w G).re := by
  obtain ⟨K, -, hbd⟩ := F.exists_partialD_bound hF
  have hsq := hw.isSquare_unit
  have hinv : ∀ h, ∀ᵐ p ∂volume.restrict {p | F.domain.height p < 1},
      (F.productionC (w (F.domain.move h p)) (F.domain.move h p)).re = (F.productionC (w p) p).re := by
    intro h
    filter_upwards [hw.seen_ae h, ae_restrict_mem F.domain.measurableSet_region] with p hp hreg
    have h₁ : w (F.domain.move h p) = F.domain.turn h (phaseOf k h • w p) := by
      rw [← hp.1, Domain.seen, F.domain.wave_turn_turn_neg]
    rw [h₁, F.productionC_move hF h _ hreg, F.productionC_smul, wave_norm_phaseOf]
    simp
  have hmeas : AEStronglyMeasurable (fun p => (F.productionC (w p) p).re) (volume.restrict {p | F.domain.height p < 1}) :=
    Complex.continuous_re.comp_aestronglyMeasurable
      (F.aestronglyMeasurable_productionC (aestronglyMeasurable_region fun L => (hw.1 L).1))
  have hint : IntegrableOn (fun p => (F.productionC (w p) p).re) (F.domain.window L) := by
    have h₁ : Integrable (fun p => ‖w p‖ ^ 2) (F.domain.windowMeasure L) :=
      (memLp_two_iff_integrable_sq_norm (hw.1 L).1.aestronglyMeasurable).1 (hw.1 L).1
    refine (h₁.const_mul (3 * K)).mono' (hmeas.mono_measure (Measure.restrict_mono (F.domain.wave_window_subset_region L) le_rfl)) ?_
    filter_upwards [ae_restrict_mem (F.domain.measurableSet_window L)] with p hp
    exact (Complex.abs_re_le_norm _).trans (F.norm_productionC_le (hbd p hp.2.1) (w p))
  have h₁ := (setIntegral_window_eq F.domain hL hmeas hinv hint).2
  have h₂ : ∫ p in F.domain.window L, ((winOf F.domain L w G).fst p 0 *
      ∑ j, conj ((winOf F.domain L w G).fst p j) * (partialD j F.base p : ℂ)).re =
        ∫ p in F.domain.window L, (F.productionC (w p) p).re := by
    refine integral_congr_ae ?_
    filter_upwards [pairOf_fst_ae (hw.1 L)] with p hp
    change (winOf F.domain L w G).fst p = w p at hp
    rw [hp]
    rfl
  have h₃ : (F.waveProduction (pairOf F.domain.unitMeasure w G).fst (pairOf F.domain.unitMeasure w G).fst).re =
      ∫ p in F.domain.unitCell, (F.productionC (w p) p).re := by
    rw [F.waveProduction_self_re hF]
    refine integral_congr_ae ?_
    filter_upwards [pairOf_fst_ae hsq] with p hp
    rw [hp]
  have h₄ : ‖(pairOf F.domain.unitMeasure w G).snd‖ ^ 2 = ∫ p in F.domain.unitCell, ‖G p‖ ^ 2 := norm_sq_pairOf_snd hsq
  rw [winEnergy, h₂, h₁, (hw.norm_sq_winOf hL).2, waveEnergy_self_re F hF ν (pairOf_fst_ae hsq) (pairOf_snd_ae hsq), h₃, h₄,
    smul_eq_mul]
  ring

/-! ## The space `V_k` -/

theorem IsWaveField.mem_spaceVk {ψ : Point → CVec} (hψ : IsWaveField C k ψ) : pairOf C.unitMeasure ψ (gradientC ψ) ∈ spaceVk C k :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨ψ, hψ, pairOf_fst_ae hψ.isSquare_unit, pairOf_snd_ae hψ.isSquare_unit⟩)

/-- The elements of `V_k` are limits of smooth fields. -/
theorem exists_seq_of_mem {f : WavePair C} (hf : f ∈ spaceVk C k) : ∃ ψ : ℕ → Point → CVec, (∀ n, IsWaveField C k (ψ n)) ∧
    Tendsto (fun n => pairOf C.unitMeasure (ψ n) (gradientC (ψ n))) atTop (𝓝 f) := by
  have hspan : ∀ g ∈ Submodule.span ℂ {w : WavePair C | ∃ φ, IsWaveField C k φ ∧ w.fst =ᵐ[C.unitMeasure] φ ∧
      w.snd =ᵐ[C.unitMeasure] gradientC φ}, ∃ ψ, IsWaveField C k ψ ∧ pairOf C.unitMeasure ψ (gradientC ψ) = g := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨φ, hφ, h₁, h₂⟩ := hg
      exact ⟨φ, hφ, (eq_pairOf h₁ h₂).2.symm⟩
    | zero =>
      refine ⟨0, isWaveField_zero C k, ?_⟩
      have h := pairOf_smul 0 (isWaveField_zero C k).isSquare_unit
      rwa [zero_smul, zero_smul, zero_smul, ← wave_gradientC_zero] at h
    | add g g' _ _ hg hg' =>
      obtain ⟨φ, hφ, rfl⟩ := hg
      obtain ⟨φ', hφ', rfl⟩ := hg'
      refine ⟨φ + φ', hφ.add hφ', ?_⟩
      rw [wave_gradientC_add hφ.differentiable hφ'.differentiable, pairOf_add hφ.isSquare_unit hφ'.isSquare_unit]
    | smul c g _ hg =>
      obtain ⟨φ, hφ, rfl⟩ := hg
      refine ⟨c • φ, hφ.smul c, ?_⟩
      rw [wave_gradientC_smul hφ.differentiable, pairOf_smul c hφ.isSquare_unit]
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (show f ∈ closure _ from hf)
  choose ψ hψ hψu using fun n => hspan (u n) (hu n)
  exact ⟨ψ, hψ, by simpa only [hψu] using hlim⟩

/-- A sequence of smooth fields that converges over the cross-section converges in all windows. -/
theorem exists_wide_limit {f : WavePair C} {ψ : ℕ → Point → CVec} (hψ : ∀ n, IsWaveField C k (ψ n))
    (hlim : Tendsto (fun n => pairOf C.unitMeasure (ψ n) (gradientC (ψ n))) atTop (𝓝 f)) :
    ∃ w G, IsSquare C.wideMeasure w G ∧
      Tendsto (fun n => pairOf C.wideMeasure (ψ n) (gradientC (ψ n))) atTop (𝓝 (pairOf C.wideMeasure w G)) := by
  have hdist : ∀ m n, dist (pairOf C.wideMeasure (ψ m) (gradientC (ψ m))) (pairOf C.wideMeasure (ψ n) (gradientC (ψ n))) =
      dist (pairOf C.unitMeasure (ψ m) (gradientC (ψ m))) (pairOf C.unitMeasure (ψ n) (gradientC (ψ n))) := by
    intro m n
    have h := ((hψ m).sub_aux (hψ n)).norm_wide
    rw [(hψ m).gradientC_sub (hψ n), pairOf_sub (hψ m).isSquare_wide (hψ n).isSquare_wide,
      pairOf_sub (hψ m).isSquare_unit (hψ n).isSquare_unit] at h
    rw [dist_eq_norm, dist_eq_norm, h]
  have hcauchy : CauchySeq fun n => pairOf C.wideMeasure (ψ n) (gradientC (ψ n)) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
    exact ⟨N, fun m hm n hn => (hdist m n).trans_lt (hN m hm n hn)⟩
  obtain ⟨W, hW⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨h₁, h₂⟩ := eq_pairOf (f := W) (w := W.fst) (G := W.snd) .rfl .rfl
  exact ⟨W.fst, W.snd, h₁, by rwa [← h₂]⟩

/-- The elements of `V_k` are the restrictions of the weak waves to the piece of length one. -/
theorem exists_isWeakWave_of_mem {f : WavePair C} (hf : f ∈ spaceVk C k) :
    ∃ w G, IsWeakWave C k w G ∧ f.fst =ᵐ[C.unitMeasure] w ∧ f.snd =ᵐ[C.unitMeasure] G := by
  obtain ⟨ψ, hψ, hlim⟩ := exists_seq_of_mem hf
  obtain ⟨w, G, hsq, hwide⟩ := exists_wide_limit hψ hlim
  have hweak : IsWeakWave C k w G := by
    refine ⟨fun L => ?_, ψ, hψ, fun L => ?_⟩
    · obtain ⟨c, hc, hle⟩ := C.exists_window_le_wide L
      exact hsq.of_le_smul hc hle
    · obtain ⟨c, hc, hle⟩ := C.exists_window_le_wide L
      exact tendsto_pairOf_of_le hc hle (fun n => (hψ n).isSquare_wide) hsq hwide
  have hunit : f = pairOf C.unitMeasure w G := by
    refine tendsto_nhds_unique hlim ?_
    exact tendsto_pairOf_mono C.unitMeasure_le (fun n => (hψ n).isSquare_window 2) (hweak.1 2) (by
      obtain ⟨c, hc, hle⟩ := C.exists_window_le_wide 2
      exact tendsto_pairOf_of_le hc hle (fun n => (hψ n).isSquare_wide) hsq hwide)
  refine ⟨w, G, hweak, ?_, ?_⟩
  · rw [hunit]
    exact pairOf_fst_ae hweak.isSquare_unit
  · rw [hunit]
    exact pairOf_snd_ae hweak.isSquare_unit

theorem IsWeakWave.pairOf_mem {w : Point → CVec} {G : Point → CMat} (hw : IsWeakWave C k w G) :
    pairOf C.unitMeasure w G ∈ spaceVk C k := by
  obtain ⟨hm, ψ, hψ, ht⟩ := hw
  have hlim : Tendsto (fun n => pairOf C.unitMeasure (ψ n) (gradientC (ψ n))) atTop (𝓝 (pairOf C.unitMeasure w G)) :=
    tendsto_pairOf_mono C.unitMeasure_le (fun n => (hψ n).isSquare_window 2) (hm 2) (ht 2)
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim (.of_forall fun n => (hψ n).mem_spaceVk)

theorem IsWeakWave.exists_mem {w : Point → CVec} {G : Point → CMat} (hw : IsWeakWave C k w G) :
    ∃ f ∈ spaceVk C k, f.fst =ᵐ[C.unitMeasure] w ∧ f.snd =ᵐ[C.unitMeasure] G :=
  ⟨_, hw.pairOf_mem, pairOf_fst_ae hw.isSquare_unit, pairOf_snd_ae hw.isSquare_unit⟩

/-- Poincaré's inequality on `V_k`. -/
theorem norm_fst_le_of_mem {f : WavePair C} (hf : f ∈ spaceVk C k) : ‖f.fst‖ ≤ 2 * ‖f.snd‖ := by
  obtain ⟨ψ, hψ, hlim⟩ := exists_seq_of_mem hf
  exact le_of_tendsto_of_tendsto' ((continuous_pair_fst.tendsto _).comp hlim).norm
    (((continuous_pair_snd.tendsto _).comp hlim).norm.const_mul 2) fun n => (hψ n).norm_unit_le

theorem norm_snd_pos_of_mem {f : WavePair C} (hf : f ∈ spaceVk C k) (h0 : f ≠ 0) : 0 < ‖f.snd‖ := by
  refine lt_of_le_of_ne (norm_nonneg _) fun h => h0 ?_
  have h₁ := norm_fst_le_of_mem hf
  rw [← h, mul_zero] at h₁
  refine eq_zero_of_norm_sq ?_ ?_
  · rw [le_antisymm h₁ (norm_nonneg _)]; simp
  · rw [← h]; simp

/-! ## The energy limit for one wavevector -/

/-- All quotients in the definition of `n(k)` have a common bound. -/
theorem ShearFlow.exists_quotient_bound (F : ShearFlow) (hF : F.Admissible) : ∃ M, 0 ≤ M ∧ ∀ k, ∀ w ∈ spaceVk F.domain k,
    -(F.waveProduction w.fst w.fst).re / ‖w.snd‖ ^ 2 ≤ M := by
  obtain ⟨K, hK, hT⟩ := F.exists_shear hF
  refine ⟨4 * K, by positivity, fun k w hw => ?_⟩
  obtain ⟨T, hTn, hT⟩ := hT w.fst
  have h₁ : ‖F.waveProduction w.fst w.fst‖ ≤ ‖w.fst‖ * (K * ‖w.fst‖) := by
    rw [(hT w.fst).2]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hTn (norm_nonneg _))
  have h₂ := norm_fst_le_of_mem hw
  have h₃ : -(F.waveProduction w.fst w.fst).re ≤ ‖F.waveProduction w.fst w.fst‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have h₄ : ‖w.fst‖ ^ 2 ≤ (2 * ‖w.snd‖) ^ 2 := by gcongr
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  nlinarith

theorem ShearFlow.quotient_le_waveViscosity (F : ShearFlow) (hF : F.Admissible) {w : WavePair F.domain}
    (hw : w ∈ spaceVk F.domain k) (h0 : w ≠ 0) : -(F.waveProduction w.fst w.fst).re / ‖w.snd‖ ^ 2 ≤ F.waveViscosity k := by
  obtain ⟨M, -, hM⟩ := F.exists_quotient_bound hF
  refine le_csSup ⟨M, ?_⟩ ⟨w, hw, h0, rfl⟩
  rintro r ⟨v, hv, -, rfl⟩
  exact hM k v hv

theorem ShearFlow.waveViscosity_le_supViscosity (F : ShearFlow) (hF : F.Admissible) (hk : F.domain.IsWavevector k) (hk0 : k ≠ 0) :
    F.waveViscosity k ≤ F.supViscosity := by
  obtain ⟨M, hM0, hM⟩ := F.exists_quotient_bound hF
  refine le_csSup ⟨M, ?_⟩ ⟨k, hk, hk0, rfl⟩
  rintro r ⟨l, -, -, rfl⟩
  refine Real.sSup_le ?_ hM0
  rintro r ⟨v, hv, -, rfl⟩
  exact hM l v hv

/-- At the viscosity `ν^*` the energy form is nonnegative for every wavevector `k ≠ 0`. -/
theorem waveEnergy_nonneg (F : ShearFlow) (hF : F.Admissible) (hk : F.domain.IsWavevector k) (hk0 : k ≠ 0) {w : Point → CVec}
    {G : Point → CMat} (hw : IsWeakWave F.domain k w G) : 0 ≤ (waveEnergy F F.supViscosity w G w G).re := by
  obtain ⟨f, hf, h₁, h₂⟩ := hw.exists_mem
  rw [waveEnergy_self_re F hF _ h₁ h₂]
  by_cases h0 : f = 0
  · obtain ⟨K, -, hT⟩ := F.exists_shear hF
    obtain ⟨T, -, hT⟩ := hT f.fst
    rw [(hT f.fst).2, h0]
    simp
  · have hpos := norm_snd_pos_of_mem hf h0
    have h := (F.quotient_le_waveViscosity hF hf h0).trans (F.waveViscosity_le_supViscosity hF hk hk0)
    rw [div_le_iff₀ (by positivity)] at h
    linarith

/-- A field with energy form zero at a wavevector `k ≠ 0` belongs to a critical wavevector, or it is zero. -/
theorem mem_criticalWavevectors_of_waveEnergy (F : ShearFlow) (hF : F.Admissible) (hk : F.domain.IsWavevector k) (hk0 : k ≠ 0)
    {w : Point → CVec} {G : Point → CMat} (hw : IsWeakWave F.domain k w G) (h0 : (waveEnergy F F.supViscosity w G w G).re = 0)
    (hne : winOf F.domain 1 w G ≠ 0) : k ∈ F.criticalWavevectors := by
  have hf := hw.pairOf_mem
  rw [waveEnergy_self_re F hF _ (pairOf_fst_ae hw.isSquare_unit) (pairOf_snd_ae hw.isSquare_unit)] at h0
  have hf0 : pairOf F.domain.unitMeasure w G ≠ 0 := fun h => hne ((hw.winOf_eq_zero_iff one_pos).2 h)
  have hpos := norm_snd_pos_of_mem hf hf0
  refine ⟨hk, hk0, le_antisymm (F.waveViscosity_le_supViscosity hF hk hk0) ?_⟩
  refine le_trans (le_of_eq ?_) (F.quotient_le_waveViscosity hF hf hf0)
  rw [eq_div_iff (by positivity)]
  linarith

/-! ## The critical family -/

/-- Windows of length zero contain nothing. -/
theorem winPair_eq_zero {L : ℝ} (hL : L ≤ 0) (f : WinPair C L) : f = 0 := by
  have h : ∀ᵐ p ∂C.windowMeasure L, False := by
    filter_upwards [ae_restrict_mem (C.measurableSet_window L)] with p hp
    linarith [hp.1, abs_nonneg p.1]
  refine eq_zero_of_norm_sq ?_ ?_
  · rw [norm_sq_eq_integral]
    exact integral_eq_zero_of_ae (h.mono fun _ hp => hp.elim)
  · rw [norm_sq_eq_integral]
    exact integral_eq_zero_of_ae (h.mono fun _ hp => hp.elim)

/-- The critical equation for smooth fields implies the critical equation on `V_k`. -/
theorem critical_of_smooth (F : ShearFlow) (hF : F.Admissible) (ν : ℝ) {w : Point → CVec} {G : Point → CMat}
    (hw : IsWeakWave F.domain k w G) (h : ∀ ψ, IsWaveField F.domain k ψ → waveEnergy F ν w G ψ (gradientC ψ) = 0)
    {φ : WavePair F.domain} (hφ : φ ∈ spaceVk F.domain k) :
    (ν : ℂ) * inner ℂ φ.snd (pairOf F.domain.unitMeasure w G).snd +
      F.waveProduction (pairOf F.domain.unitMeasure w G).fst φ.fst = 0 := by
  obtain ⟨ψ, hψ, hlim⟩ := exists_seq_of_mem hφ
  obtain ⟨K, -, hT⟩ := F.exists_shear hF
  obtain ⟨T, -, hT⟩ := hT (pairOf F.domain.unitMeasure w G).fst
  have hcont : Continuous fun φ : WavePair F.domain =>
      (ν : ℂ) * inner ℂ φ.snd (pairOf F.domain.unitMeasure w G).snd + inner ℂ φ.fst T :=
    (continuous_const.mul (continuous_pair_snd.inner continuous_const)).add (continuous_pair_fst.inner continuous_const)
  rw [(hT φ.fst).2]
  refine tendsto_nhds_unique ((hcont.tendsto _).comp hlim) ?_
  refine tendsto_const_nhds.congr fun n => ?_
  have h₁ := h (ψ n) (hψ n)
  rw [waveEnergy_eq F hF ν (pairOf_fst_ae hw.isSquare_unit) (pairOf_snd_ae hw.isSquare_unit)
    (pairOf_fst_ae (hψ n).isSquare_unit) (pairOf_snd_ae (hψ n).isSquare_unit), (hT _).2] at h₁
  exact h₁.symm

/-- The critical field of one critical wavevector. -/
theorem exists_critical_field (F : ShearFlow) (hF : F.Admissible) (h₁ : F.HypothesisH1) (hk : k ∈ F.criticalWavevectors) :
    ∃ w G, IsWeakWave F.domain k w G ∧ (∀ L > 0, winOf F.domain L w G ≠ 0) ∧
      (∀ ψ, IsWaveField F.domain k ψ → waveEnergy F F.supViscosity w G ψ (gradientC ψ) = 0) ∧
      ∀ w' G', IsWeakWave F.domain k w' G' →
        (∀ ψ, IsWaveField F.domain k ψ → waveEnergy F F.supViscosity w' G' ψ (gradientC ψ) = 0) →
          ∃ c : ℂ, ∀ L, winOf F.domain L w' G' = c • winOf F.domain L w G := by
  obtain ⟨f, hf, hf0, hiff⟩ := h₁.2.2 k hk
  obtain ⟨w, G, hw, hfw, hfG⟩ := exists_isWeakWave_of_mem hf
  have hfp : f = pairOf F.domain.unitMeasure w G := (eq_pairOf hfw hfG).2
  refine ⟨w, G, hw, fun L hL h => hf0 ?_, fun ψ hψ => ?_, fun w' G' hw' hcrit => ?_⟩
  · rw [hfp]
    exact (hw.winOf_eq_zero_iff hL).1 h
  · have h := (hiff f hf).2 ⟨1, (one_smul ℂ f).symm⟩ _ hψ.mem_spaceVk
    rwa [← waveEnergy_eq F hF F.supViscosity hfw hfG (pairOf_fst_ae hψ.isSquare_unit) (pairOf_snd_ae hψ.isSquare_unit)] at h
  · obtain ⟨c, hc⟩ := (hiff _ hw'.pairOf_mem).1 fun φ hφ => critical_of_smooth F hF _ hw' hcrit hφ
    refine ⟨c, fun L => ?_⟩
    rcases le_or_gt L 0 with hL | hL
    · exact (winPair_eq_zero hL _).trans (winPair_eq_zero hL _).symm
    have hd := hw'.add (hw.smul (-c))
    have hzero : pairOf F.domain.unitMeasure (w' + (-c) • w) (G' + (-c) • G) = 0 := by
      rw [pairOf_add hw'.isSquare_unit (hw.smul (-c)).isSquare_unit, pairOf_smul _ hw.isSquare_unit, hc, hfp, neg_smul,
        add_neg_cancel]
    have hwin := (hd.winOf_eq_zero_iff hL).2 hzero
    rw [winOf_eq_pairOf, pairOf_add (hw'.1 L) ((hw.smul (-c)).1 L), pairOf_smul _ (hw.1 L), neg_smul, add_neg_eq_zero] at hwin
    exact hwin

/-- (H) gives the critical family. -/
theorem exists_criticalFamily (F : ShearFlow) (hF : F.Admissible) (h₁ : F.HypothesisH1) : Nonempty (CriticalFamily F) := by
  classical
  have h : ∀ k : ℝ × ℝ, ∃ q : (Point → CVec) × (Point → CMat), k ∈ F.criticalWavevectors →
      IsWeakWave F.domain k q.1 q.2 ∧ (∀ L > 0, winOf F.domain L q.1 q.2 ≠ 0) ∧
      (∀ ψ, IsWaveField F.domain k ψ → waveEnergy F F.supViscosity q.1 q.2 ψ (gradientC ψ) = 0) ∧
      ∀ w' G', IsWeakWave F.domain k w' G' →
        (∀ ψ, IsWaveField F.domain k ψ → waveEnergy F F.supViscosity w' G' ψ (gradientC ψ) = 0) →
          ∃ c : ℂ, ∀ L, winOf F.domain L w' G' = c • winOf F.domain L q.1 q.2 := by
    intro k
    by_cases hk : k ∈ F.criticalWavevectors
    · obtain ⟨w, G, hq⟩ := exists_critical_field F hF h₁ hk
      exact ⟨(w, G), fun _ => hq⟩
    · exact ⟨(0, 0), fun hk' => absurd hk' hk⟩
  choose q hq using h
  have hmem : ∀ k, k ∈ h₁.2.1.toFinset ↔ k ∈ F.criticalWavevectors := fun k => h₁.2.1.mem_toFinset
  exact ⟨{
    KK := h₁.2.1.toFinset
    mem_iff := hmem
    field := fun k => (q k).1
    grad := fun k => (q k).2
    weak := fun k hk => (hq k ((hmem k).1 hk)).1
    nonzero := fun k hk => (hq k ((hmem k).1 hk)).2.1
    critical := fun k hk => (hq k ((hmem k).1 hk)).2.2.1
    simple := fun k hk => (hq k ((hmem k).1 hk)).2.2.2 }⟩

end ShearStability
