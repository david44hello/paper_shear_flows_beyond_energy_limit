-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.NeutralDensity
public import ShearStability.Periods.WindowPlace
public import ShearStability.Periods.Components
public import Mathlib.MeasureTheory.Function.Floor

/-!
# From the cross-section to the box of periods

A field with the wavevector `k` of a domain with periods satisfies an equation, tested with all test fields of the domain, if it satisfies it over
the cross-section, tested with the smooth fields with the wavevector `-k`.
-/

@[expose] public section

namespace ShearStability.NoNeutral

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C D : Domain}

/-! ## The shifts by multiples of the periods -/

/-- The places that are multiples of the periods. -/
noncomputable def shift : Domain → ℤ × ℤ → ℝ × ℝ
  | .channel Lx Lz, m => (m.1 * Lx, m.2 * Lz)
  | .pipe Lx, m => (m.1 * Lx, 0)
  | .infiniteChannel, _ => 0
  | .infinitePipe, _ => 0

theorem fract_mul_eq {c : ℝ} (hc : 0 < c) (x : ℝ) : Int.fract (x / c) * c = x + ((-⌊x / c⌋ : ℤ) : ℝ) * c := by
  have h : x / c * c = x := div_mul_cancel₀ x hc.ne'
  rw [Int.fract, sub_mul, h]
  push_cast
  ring

theorem exists_wrap_eq (hD : D.PosPeriods) (hper : D.IsPeriodic) (hk : D.IsPipe ↔ C.IsPipe) (q : Point) :
    ∃ m, D.wrap q = C.move (shift D m) q := by
  cases D with
  | channel Lx Lz =>
    refine ⟨(-⌊q.1 / Lx⌋, -⌊q.2.2 / Lz⌋), ?_⟩
    have h1 : (Domain.channel Lx Lz).wrap q = q + (((-⌊q.1 / Lx⌋ : ℤ) : ℝ) * Lx, 0, ((-⌊q.2.2 / Lz⌋ : ℤ) : ℝ) * Lz) := by
      rw [Domain.wrap, fract_mul_eq hD.1, fract_mul_eq hD.2]
      ext <;> simp
    cases C with
    | channel _ _ => exact h1
    | infiniteChannel => exact h1
    | pipe _ => exact (hk.2 trivial).elim
    | infinitePipe => exact (hk.2 trivial).elim
  | pipe Lx =>
    refine ⟨(-⌊q.1 / Lx⌋, 0), ?_⟩
    have h1 : (Domain.pipe Lx).wrap q = rotatePoint 0 (q + (((-⌊q.1 / Lx⌋ : ℤ) : ℝ) * Lx, 0, 0)) := by
      rw [LocalEq.rotatePoint_zero, Domain.wrap, fract_mul_eq hD]
      ext <;> simp
    cases C with
    | channel _ _ => exact (hk.1 trivial).elim
    | infiniteChannel => exact (hk.1 trivial).elim
    | pipe _ => exact h1
    | infinitePipe => exact h1
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

theorem phase_shift (hD : D.PosPeriods) (hper : D.IsPeriodic) (n m : ℤ × ℤ) : phaseOf (D.latticeVector n) (shift D m) = 1 := by
  cases D with
  | channel Lx Lz =>
    have h1 : (Lx : ℂ) ≠ 0 := by exact_mod_cast hD.1.ne'
    have h2 : (Lz : ℂ) ≠ 0 := by exact_mod_cast hD.2.ne'
    rw [phaseOf, ← Complex.exp_int_mul_two_pi_mul_I (n.1 * m.1 + n.2 * m.2)]
    congr 1
    simp only [Domain.latticeVector, Domain.period₁, Domain.period₂, shift]
    push_cast
    field_simp
  | pipe Lx =>
    have h1 : (Lx : ℂ) ≠ 0 := by exact_mod_cast (show Lx ≠ 0 from ne_of_gt hD)
    rw [phaseOf, ← Complex.exp_int_mul_two_pi_mul_I (n.1 * m.1)]
    congr 1
    simp only [Domain.latticeVector, Domain.period₁, Domain.period₂, shift]
    push_cast
    field_simp
    ring
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

theorem shift_period {φ : Point → Vec} {c : Point} (h : ∀ p, φ (p + c) = φ p) (m : ℤ) (p : Point) : φ (p + m • c) = φ p :=
  (show Function.Periodic φ c from h).zsmul m p

theorem seen_shift (hper : D.IsPeriodic) (hk : D.IsPipe ↔ C.IsPipe) {φ : Point → Vec} (hφ : D.Repeats φ) (m : ℤ × ℤ) :
    (C.seen (shift D m) fun p => toC (φ p)) = fun p => toC (φ p) := by
  funext p
  cases D with
  | channel Lx Lz =>
    have h1 : φ (p + ((m.1 : ℝ) * Lx, 0, (m.2 : ℝ) * Lz)) = φ p := by
      have e : p + ((m.1 : ℝ) * Lx, 0, (m.2 : ℝ) * Lz) = (p + m.1 • ((Lx, 0, 0) : Point)) + m.2 • ((0, 0, Lz) : Point) := by
        ext <;> simp
      rw [e, shift_period hφ.2, shift_period hφ.1]
    cases C with
    | channel _ _ => exact congrArg toC h1
    | infiniteChannel => exact congrArg toC h1
    | pipe _ => exact (hk.2 trivial).elim
    | infinitePipe => exact (hk.2 trivial).elim
  | pipe Lx =>
    have h1 : φ (p + ((m.1 : ℝ) * Lx, 0, 0)) = φ p := by
      have e : p + ((m.1 : ℝ) * Lx, 0, 0) = p + m.1 • ((Lx, 0, 0) : Point) := by
        ext <;> simp
      rw [e, shift_period hφ]
    have h2 : rotateVec (-0) (toC (φ (rotatePoint 0 (p + ((m.1 : ℝ) * Lx, 0, 0))))) = toC (φ p) := by
      rw [neg_zero, LocalEq.rotateVec_zero, LocalEq.rotatePoint_zero, h1]
    cases C with
    | channel _ _ => exact (hk.1 trivial).elim
    | infiniteChannel => exact (hk.1 trivial).elim
    | pipe _ => exact h2
    | infinitePipe => exact h2
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

/-! ## The average over the places -/

theorem measurable_wrap (D : Domain) : Measurable D.wrap := by
  have key : ∀ c : ℝ, Measurable fun x : ℝ => Int.fract (x / c) * c := fun c =>
    (measurable_fract.comp (measurable_id.div_const c)).mul_const c
  cases D with
  | channel Lx Lz =>
    exact ((key Lx).comp measurable_fst).prodMk (measurable_snd.fst.prodMk ((key Lz).comp measurable_snd.snd))
  | pipe Lx => exact ((key Lx).comp measurable_fst).prodMk measurable_snd
  | infiniteChannel => exact measurable_id
  | infinitePipe => exact measurable_id

theorem continuous_move_uncurry (C : Domain) : Continuous fun x : (ℝ × ℝ) × Point => C.move x.1 x.2 := by
  cases C <;> simp only [Domain.move, rotatePoint] <;> fun_prop

theorem integral_places (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) {L : ℝ} (hL : 0 < L) {g : Point → ℂ}
    (hg : Integrable g D.boxMeasure) :
    ∫ h in D.places, ∫ p in C.window L, g (D.wrap (C.move h p)) = (ENNReal.ofReal (C.windowVol L)).toReal • ∫ p in D.cell, g p := by
  let Ψ : (ℝ × ℝ) × Point → Point := fun x => D.wrap (C.move x.1 x.2)
  have hΨ : Measurable Ψ := (measurable_wrap D).comp (continuous_move_uncurry C).measurable
  have hmap : Measure.map Ψ ((volume.restrict D.places).prod (C.windowMeasure L)) = ENNReal.ofReal (C.windowVol L) • D.boxMeasure := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf hΨ, lintegral_prod (fun x => f (Ψ x)) (hf.comp hΨ).aemeasurable, lintegral_smul_measure]
    exact lintegral_places hD hk hL hf
  have hg' : Integrable g (Measure.map Ψ ((volume.restrict D.places).prod (C.windowMeasure L))) := by
    rw [hmap]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have hi := (integrable_map_measure hg'.aestronglyMeasurable hΨ.aemeasurable).1 hg'
  have h1 := integral_map hΨ.aemeasurable hg'.aestronglyMeasurable
  rw [hmap, integral_smul_measure, integral_prod (fun x => g (Ψ x)) hi] at h1
  exact h1.symm

theorem windowVol_pos (C : Domain) {L : ℝ} (hL : 0 < L) : 0 < C.windowVol L := by
  have := Real.pi_pos
  cases C <;> simp only [Domain.windowVol] <;> positivity

theorem places_eq (hper : D.IsPeriodic) : D.places = Ioc 0 D.period₁ ×ˢ Ioc 0 D.period₂ := by
  cases D with
  | channel Lx Lz => rfl
  | pipe Lx => rfl
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

theorem period_pos (hD : D.PosPeriods) (hper : D.IsPeriodic) : 0 < D.period₁ ∧ 0 < D.period₂ := by
  cases D with
  | channel Lx Lz => exact hD
  | pipe Lx => exact ⟨hD, by simp only [Domain.period₂]; positivity⟩
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

theorem contDiff_toC {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ fun p => toC (φ p) :=
  (contDiff_piLp 2).2 fun i => Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 hφ i)

/-! ## The equation on the box -/

variable {F : ShearFlow} {k : ℝ × ℝ} {w : Point → CVec} {G : Point → CMat}

/-- The integrals over the window, averaged over the places, vanish. -/
theorem average_eq_zero (hF : F.Admissible) (hD : D.PosPeriods) (hper : D.IsPeriodic) (hk : D.IsPipe ↔ F.domain.IsPipe) {n : ℤ × ℤ}
    (hn : D.latticeVector n = k) (hw : IsWeakWave F.domain k w G) (m : Weights)
    (h0 : ∀ χ, IsWaveField F.domain (-k) χ → ∫ p in F.domain.unitCell, dens F m (w p) (G p) (χ p) (gradientC χ p) p = 0)
    {φ : Point → Vec} (hφ : IsTestField D φ) {L : ℝ} (hL : 0 < L) :
    ∫ h in D.places, ∫ p in F.domain.window L, dens F m (w (F.domain.move h p)) (G (F.domain.move h p)) (toC (φ (F.domain.move h p)))
      (gradientC (fun p => toC (φ p)) (F.domain.move h p)) (F.domain.move h p) = 0 := by
  have hΦ := contDiff_toC hφ.smooth
  obtain ⟨hP₁, hP₂⟩ := period_pos hD hper
  have hneg : D.latticeVector (-n) = -k := by
    rw [← hn]
    simp only [Domain.latticeVector, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    ext <;> simp [neg_div]
  obtain ⟨χ, hχ, hcoef⟩ := exists_component hD hper hk hφ (-n)
  rw [hneg] at hχ
  obtain ⟨ℓ, hℓ⟩ := exists_densForm hF m (hw.1 L).1 (hw.1 L).2
  have h1 : ℓ (winOf F.domain L χ (gradientC χ)) = 0 := by
    rw [hℓ _ _ (memLp_window_of_continuous _ _ hχ.smooth.continuous) (memLp_gradientC hχ.smooth)]
    exact window_eq_zero hF hw hχ (h0 χ hχ) hL
  have h2 : ∀ h, ℓ (testWin F.domain L φ h) = phaseOf (-k) h * ∫ p in F.domain.window L, dens F m (w (F.domain.move h p))
      (G (F.domain.move h p)) (toC (φ (F.domain.move h p))) (gradientC (fun p => toC (φ p)) (F.domain.move h p)) (F.domain.move h p) := by
    intro h
    have hs : ContDiff ℝ ∞ (F.domain.seen h fun p => toC (φ p)) := contDiff_seen hΦ
    have hg : F.domain.seenMat h (gradientC fun p => toC (φ p)) = gradientC (F.domain.seen h fun p => toC (φ p)) :=
      funext fun p => (gradientC_seen hΦ p).symm
    rw [testWin, hℓ _ _ (memLp_window_of_continuous _ _ hs.continuous) (by rw [hg]; exact memLp_gradientC hs), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (F.domain.window_subset_region L)
      (dens_move (m := m) hF hw h (fun p => toC (φ p)) (gradientC fun p => toC (φ p)))] with p hp
    rw [hp, ← mul_assoc, mul_comm (phaseOf (-k) h), phase_mul_neg, one_mul]
  have hcont : Continuous fun h : ℝ × ℝ => Complex.exp (-(Complex.I * (2 * Real.pi * ((-n).1 : ℤ) / D.period₁ * h.1
      + 2 * Real.pi * ((-n).2 : ℤ) / D.period₂ * h.2 : ℝ))) • testWin F.domain L φ h :=
    (by fun_prop : Continuous fun h : ℝ × ℝ => Complex.exp (-(Complex.I * (2 * Real.pi * ((-n).1 : ℤ) / D.period₁ * h.1
      + 2 * Real.pi * ((-n).2 : ℤ) / D.period₂ * h.2 : ℝ)))).smul (continuous_testWin hD hper hk L hφ)
  have hint : IntegrableOn (fun h : ℝ × ℝ => Complex.exp (-(Complex.I * (2 * Real.pi * ((-n).1 : ℤ) / D.period₁ * h.1
      + 2 * Real.pi * ((-n).2 : ℤ) / D.period₂ * h.2 : ℝ))) • testWin F.domain L φ h) (Ioc 0 D.period₁ ×ˢ Ioc 0 D.period₂) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have h3 : ((D.period₁ * D.period₂)⁻¹ : ℝ) • ∫ h in D.places, ∫ p in F.domain.window L, dens F m (w (F.domain.move h p))
      (G (F.domain.move h p)) (toC (φ (F.domain.move h p))) (gradientC (fun p => toC (φ p)) (F.domain.move h p)) (F.domain.move h p) = 0 := by
    rw [← h1, ← hcoef L, Periods.boxCoeff, ContinuousLinearMap.map_smul_of_tower, places_eq hper]
    refine congrArg _ (Eq.trans ?_ (ContinuousLinearMap.integral_comp_comm ℓ hint))
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp only [map_smul, smul_eq_mul, h2]
    rw [← mul_assoc]
    have e : Complex.exp (-(Complex.I * (2 * Real.pi * ((-n).1 : ℤ) / D.period₁ * h.1 + 2 * Real.pi * ((-n).2 : ℤ) / D.period₂ * h.2 : ℝ)))
        * phaseOf (-k) h = 1 := by
      rw [← hneg, phaseOf, ← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      simp only [Domain.latticeVector]
      ring
    rw [e, one_mul]
  exact (smul_eq_zero.1 h3).resolve_left (by positivity)

/-- The equation on the box of periods, tested with the real test fields. -/
theorem box_eq_zero (hF : F.Admissible) (hD : D.PosPeriods) (hper : D.IsPeriodic) (hk : D.IsPipe ↔ F.domain.IsPipe) {n : ℤ × ℤ}
    (hn : D.latticeVector n = k) {L : ℝ} (hL : D.cell ⊆ F.domain.window L) (hw : IsWeakWave F.domain k w G) (m : Weights)
    (h0 : ∀ χ, IsWaveField F.domain (-k) χ → ∫ p in F.domain.unitCell, dens F m (w p) (G p) (χ p) (gradientC χ p) p = 0)
    {φ : Point → Vec} (hφ : IsTestField D φ) :
    ∫ p in D.cell, dens F m (w p) (G p) (toC (φ p)) (gradientC (fun p => toC (φ p)) p) p = 0 := by
  have hΦ := contDiff_toC hφ.smooth
  set g : Point → ℂ := fun p => dens F m (w p) (G p) (toC (φ p)) (gradientC (fun p => toC (φ p)) p) p with hg
  have hint : Integrable g D.boxMeasure :=
    (integrable_dens hF (hw.1 L).1 (hw.1 L).2 (memLp_window_of_continuous _ _ hΦ.continuous) (memLp_gradientC hΦ)).mono_measure
      (Measure.restrict_mono hL le_rfl)
  have hper' : ∀ᵐ q : Point, q ∈ F.domain.region → g (D.wrap q) = g q := by
    have h1 : ∀ l : ℤ × ℤ, ∀ᵐ q : Point, q ∈ F.domain.region → g (F.domain.move (shift D l) q) = g q := fun l => by
      rw [← ae_restrict_iff' F.domain.isOpen_region.measurableSet]
      filter_upwards [dens_move (m := m) hF hw (shift D l) (fun p => toC (φ p)) (gradientC fun p => toC (φ p))] with q hq
      rw [← hn, phase_shift hD hper, one_mul, ← gradientC_seen hΦ, seen_shift hper hk hφ.repeats] at hq
      exact hq
    filter_upwards [ae_all_iff.2 h1] with q hq hreg
    obtain ⟨l, hl⟩ := exists_wrap_eq hD hper hk q
    rw [hl]
    exact hq l hreg
  have h2 := integral_places hD hk one_pos hint
  have h3 : ∫ h in D.places, ∫ p in F.domain.window 1, g (D.wrap (F.domain.move h p)) = 0 := by
    rw [← average_eq_zero hF hD hper hk hn hw m h0 hφ one_pos]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    refine integral_congr_ae ?_
    have h4 := (LocalEq.measurePreserving_move F.domain h).quasiMeasurePreserving.ae hper'
    filter_upwards [ae_restrict_of_ae h4, ae_restrict_mem (F.domain.isOpen_window 1).measurableSet] with p hp hmem
    exact hp (LocalEq.mem_region_move F.domain h (F.domain.window_subset_region 1 hmem))
  rw [h3] at h2
  refine (smul_eq_zero.1 h2.symm).resolve_left ?_
  rw [ENNReal.toReal_ofReal (windowVol_pos _ one_pos).le]
  exact (windowVol_pos _ one_pos).ne'

end ShearStability.NoNeutral
