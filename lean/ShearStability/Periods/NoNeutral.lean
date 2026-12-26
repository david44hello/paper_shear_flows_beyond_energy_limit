-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Components
public import ShearStability.Concrete.ModesChannel
public import ShearStability.Concrete.ModesPipe
public import ShearStability.Periods.NeutralPair

/-!
# No critical field with a single wavevector is an eigenvector of the skew part
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

namespace NoNeutral

/-! ## The equations over the cross-section -/

variable {F : ShearFlow} {k : ℝ × ℝ} {w : Point → CVec} {G : Point → CMat}

/-- The complex conjugate field. -/
noncomputable def conjField (χ : Point → CVec) (p : Point) : CVec := WithLp.toLp 2 fun i => (starRingEnd ℂ) (χ p i)

theorem gradientC_conjField {χ : Point → CVec} (hχ : ContDiff ℝ ∞ χ) (p : Point) (ji : Fin 3 × Fin 3) :
    gradientC (conjField χ) p ji = (starRingEnd ℂ) (gradientC χ p ji) := by
  have h1 : DifferentiableAt ℝ (fun x => χ x ji.2) p := (((contDiff_piLp 2).1 hχ ji.2).differentiable (by simp)) p
  have h2 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := χ p ji.2)).comp p h1.hasFDerivAt
  change fderiv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ fun x => χ x ji.2) p (axis ji.1) = _
  rw [h2.fderiv]
  rfl

theorem unit_crit {ν : ℝ} (hcrit : ∀ ψ, IsWaveField F.domain k ψ → waveEnergy F ν w G ψ (gradientC ψ) = 0) {χ : Point → CVec}
    (hχ : IsWaveField F.domain (-k) χ) : ∫ p in F.domain.unitCell, dens F (critW ν) (w p) (G p) (χ p) (gradientC χ p) p = 0 := by
  have hψ : IsWaveField F.domain k (conjField χ) := by
    have h := hχ.conj
    rw [neg_neg] at h
    exact h
  rw [← hcrit _ hψ, waveEnergy]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [gradientC_conjField hχ.smooth, conjField, Complex.conj_conj, dens, critW]
  push_cast
  ring

theorem integrable_dens_unit (hF : F.Admissible) (hw : IsWeakWave F.domain k w G) (m : Weights) {χ : Point → CVec} (hχ : ContDiff ℝ ∞ χ) :
    Integrable (fun p => dens F m (w p) (G p) (χ p) (gradientC χ p) p) (volume.restrict F.domain.unitCell) :=
  (integrable_dens hF (hw.1 1).1 (hw.1 1).2 (memLp_window_of_continuous _ _ hχ.continuous) (memLp_gradientC hχ)).mono_measure
    (Measure.restrict_mono F.domain.unitCell_subset_window le_rfl)

theorem unit_skew (hF : F.Admissible) (hw : IsWeakWave F.domain k w G) {ν : ℝ} {z : ℂ}
    (hcrit : ∀ ψ, IsWaveField F.domain k ψ → waveEnergy F ν w G ψ (gradientC ψ) = 0)
    (hneu : ∀ χ, IsWaveField F.domain (-k) χ → unitLin F ν w G χ = z * unitPair F.domain w χ) {χ : Point → CVec}
    (hχ : IsWaveField F.domain (-k) χ) : ∫ p in F.domain.unitCell, dens F (skewW z) (w p) (G p) (χ p) (gradientC χ p) p = 0 := by
  have h1 := integrable_unitLin hF ν (hw.1 1).1 (hw.1 1).2 hχ.smooth
  have h2 : Integrable (fun p => z * ∑ i, w p i * χ p i) (volume.restrict F.domain.unitCell) :=
    (integrable_dot (memLp_unit (hw.1 1).1) (memLp_unit (memLp_window_of_continuous _ _ hχ.smooth.continuous))).const_mul z
  have h3 := integral_add (h1.sub h2) (integrable_dens_unit hF hw (critW ν) hχ.smooth)
  have h4 := integral_sub h1 h2
  rw [integral_const_mul] at h4
  have h5 := hneu χ hχ
  rw [unitLin, unitPair] at h5
  simp only [Pi.sub_apply] at h3
  rw [h4, h5, sub_self, unit_crit hcrit hχ, add_zero] at h3
  rw [← h3]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [dens, critW, skewW]
  push_cast
  ring

/-! ## The flow in the box of periods -/

variable {D : Domain}

theorem box_base (hk : D.IsPipe ↔ F.domain.IsPipe) : (F.withDomain D).base = F.base := by
  obtain ⟨C, P, q⟩ := F
  cases D <;> cases C <;> first | rfl | exact absurd hk (by simp [Domain.IsPipe])

theorem box_admissible (hF : F.Admissible) (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe) : (F.withDomain D).Admissible where
  periods := hD
  smooth_channel h := hF.smooth_channel fun h' => h (hk.2 h')
  smooth_pipe h := hF.smooth_pipe (hk.1 h)
  shear_channel h := hF.shear_channel fun h' => h (hk.2 h')
  shear_pipe h := hF.shear_pipe (hk.1 h)
  no_rotation_pipe h := hF.no_rotation_pipe (hk.1 h)

theorem box_shearAtWall (h : F.ShearAtWall) (hk : D.IsPipe ↔ F.domain.IsPipe) : (F.withDomain D).ShearAtWall :=
  h.imp (fun h => ⟨fun h' => h.1 (hk.1 h'), h.2⟩) fun h => ⟨hk.2 h.1, h.2⟩

theorem box_tiltNonzero (h : F.TiltNonzero) (hk : D.IsPipe ↔ F.domain.IsPipe) : (F.withDomain D).TiltNonzero :=
  h.imp (fun h => ⟨fun h' => h.1 (hk.1 h'), h.2⟩) fun h => ⟨hk.2 h.1, h.2⟩

theorem box_dens (hk : D.IsPipe ↔ F.domain.IsPipe) (m : Weights) (f : CVec) (H : CMat) (x : CVec) (y : CMat) (p : Point) :
    dens (F.withDomain D) m f H x y p = dens F m f H x y p := by
  simp only [dens, box_base hk]
  rfl

theorem channel_or_pipe (hper : D.IsPeriodic) : (∃ Lx Lz, D = .channel Lx Lz) ∨ ∃ Lx, D = .pipe Lx := by
  cases D with
  | channel Lx Lz => exact Or.inl ⟨Lx, Lz, rfl⟩
  | pipe Lx => exact Or.inr ⟨Lx, rfl⟩
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

/-- Theorem 2 for the domains with periods, in one statement. -/
theorem pair_eq_zero {E : ShearFlow} (hE : E.Admissible) (hper : E.domain.IsPeriodic) (hwall : E.ShearAtWall) (htilt : E.TiltNonzero)
    {ν θ : ℝ} (hν : 0 < ν) {w₁ w₂ : Pair E.domain} (h : E.IsNeutral ν θ w₁ w₂) : w₁ = 0 ∧ w₂ = 0 := by
  rcases channel_or_pipe hper with ⟨Lx, Lz, hdom⟩ | ⟨Lx, hdom⟩
  · exact channel_neutral_eq_zero E hE Lx Lz hdom hwall htilt hν h
  · exact pipe_neutral_eq_zero E hE Lx hdom hwall htilt hν h

theorem eq_zero_of_parts {ι : Type*} [Fintype ι] {f : EuclideanSpace ℂ ι} (h1 : partL Complex.reCLM f = 0)
    (h2 : partL Complex.imCLM f = 0) : f = 0 := by
  ext i
  exact Complex.ext (congrArg (fun v : EuclideanSpace ℝ ι => v i) h1) (congrArg (fun v : EuclideanSpace ℝ ι => v i) h2)

theorem ae_zero_of_pair_zero {v₁ v₂ : Pair D} (z₁ : v₁ = 0) (z₂ : v₂ = 0) (e₁ : v₁.fst =ᵐ[D.boxMeasure] fun p => partL Complex.reCLM (w p))
    (e₁' : v₁.snd =ᵐ[D.boxMeasure] fun p => partL Complex.reCLM (G p)) (e₂ : v₂.fst =ᵐ[D.boxMeasure] fun p => partL Complex.imCLM (w p))
    (e₂' : v₂.snd =ᵐ[D.boxMeasure] fun p => partL Complex.imCLM (G p)) : ∀ᵐ p ∂D.boxMeasure, w p = 0 ∧ G p = 0 := by
  subst z₁ z₂
  have o₁ : ((0 : Pair D).fst : Point → Vec) =ᵐ[D.boxMeasure] 0 := Lp.coeFn_zero _ _ _
  have o₂ : ((0 : Pair D).snd : Point → Mat) =ᵐ[D.boxMeasure] 0 := Lp.coeFn_zero _ _ _
  filter_upwards [e₁, e₁', e₂, e₂', o₁, o₂] with p a1 a2 a3 a4 b1 b2
  exact ⟨eq_zero_of_parts (a1.symm.trans b1) (a3.symm.trans b1), eq_zero_of_parts (a2.symm.trans b2) (a4.symm.trans b2)⟩

/-- A weak wave that vanishes over the cross-section vanishes in every window. -/
theorem winOf_eq_zero {C : Domain} (hw : IsWeakWave C k w G) (h0 : ∀ᵐ p ∂volume.restrict C.unitCell, w p = 0 ∧ G p = 0) (L : ℝ) :
    winOf C L w G = 0 := by
  rcases le_or_gt L 0 with hL | hL
  · have hempty : C.window L = ∅ := by
      ext p
      simp only [mem_empty_iff_false, iff_false]
      exact fun hp => absurd (hp.1.trans_le hL) (not_lt.2 (abs_nonneg _))
    have hzero : C.windowMeasure L = 0 := by rw [Domain.windowMeasure, hempty, Measure.restrict_empty]
    have hall : ∀ P : Point → Prop, ∀ᵐ p ∂C.windowMeasure L, P p := fun P => by
      rw [hzero, ae_zero]
      exact eventually_bot
    exact winPair_ext (hall _) (hall _)
  · obtain ⟨h1, h2⟩ := hw.norm_sq_winOf hL
    have i1 : ∫ p in C.unitCell, ‖w p‖ ^ 2 = 0 := integral_eq_zero_of_ae (h0.mono fun p hp => by simp [hp.1])
    have i2 : ∫ p in C.unitCell, ‖G p‖ ^ 2 = 0 := integral_eq_zero_of_ae (h0.mono fun p hp => by simp [hp.2])
    rw [i1, mul_zero] at h1
    rw [i2, mul_zero] at h2
    have h3 : ‖winOf C L w G‖ ^ 2 = 0 := by rw [WithLp.prod_norm_sq_eq_of_L2, h1, h2, add_zero]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)

/-- The proof of `eq_zero_of_neutral_wave`: the field is a neutral pair on a box of periods, and there it is zero. -/
theorem winOf_eq_zero_of_neutral (F : ShearFlow) (hF : F.Admissible) (hwall : F.ShearAtWall) (htilt : F.TiltNonzero) {k : ℝ × ℝ}
    (hk : F.domain.IsWavevector k) {ν : ℝ} (hν : 0 < ν) {z : ℂ} {w : Point → CVec} {G : Point → CMat}
    (hw : IsWeakWave F.domain k w G)
    (hcrit : ∀ ψ, IsWaveField F.domain k ψ → waveEnergy F ν w G ψ (gradientC ψ) = 0)
    (hneu : ∀ χ, IsWaveField F.domain (-k) χ → unitLin F ν w G χ = z * unitPair F.domain w χ) :
    ∀ L, winOf F.domain L w G = 0 := by
  obtain ⟨D, hD, hper, hkind, hunit, ⟨n, hn⟩, ⟨L', -, hL'⟩, htest⟩ := exists_waveBox F.domain hk
  have hE := box_admissible hF hD hkind
  obtain ⟨w₁, m₁, e₁, e₁'⟩ := exists_part Complex.reCLM hL' hw fun ψ hψ => ⟨(htest ψ hψ).1, fun p => by
    ext ji
    exact (gradient_rePart hψ.smooth p ji).1⟩
  obtain ⟨w₂, m₂, e₂, e₂'⟩ := exists_part Complex.imCLM hL' hw fun ψ hψ => ⟨(htest ψ hψ).2, fun p => by
    ext ji
    exact (gradient_rePart hψ.smooth p ji).2⟩
  have hint : ∀ m φ, IsTestField D φ → Integrable (fun p => dens (F.withDomain D) m (w p) (G p) (toC (φ p))
      (gradientC (fun p => toC (φ p)) p) p) D.boxMeasure := fun m φ hφ => by
    simp only [box_dens hkind]
    have hΦ := contDiff_toC hφ.smooth
    exact (integrable_dens hF (hw.1 L').1 (hw.1 L').2 (memLp_window_of_continuous _ _ hΦ.continuous) (memLp_gradientC hΦ)).mono_measure
      (Measure.restrict_mono hL' le_rfl)
  have hc : ∀ φ, IsTestField D φ → ∫ p in D.cell, dens (F.withDomain D) (critW ν) (w p) (G p) (toC (φ p))
      (gradientC (fun p => toC (φ p)) p) p = 0 := fun φ hφ => by
    simp only [box_dens hkind]
    exact box_eq_zero hF hD hper hkind hn hL' hw _ (fun χ hχ => unit_crit hcrit hχ) hφ
  have hs : ∀ φ, IsTestField D φ → ∫ p in D.cell, dens (F.withDomain D) (skewW z) (w p) (G p) (toC (φ p))
      (gradientC (fun p => toC (φ p)) p) p = 0 := fun φ hφ => by
    simp only [box_dens hkind]
    exact box_eq_zero hF hD hper hkind hn hL' hw _ (fun χ hχ => unit_skew hF hw hcrit hneu hχ) hφ
  have hneutral : (F.withDomain D).IsNeutral ν z.im w₁ w₂ :=
    isNeutral_of_box (E := F.withDomain D) hE hper m₁ m₂ e₁ e₁' e₂ e₂' hint hc hs
  obtain ⟨z₁, z₂⟩ := pair_eq_zero hE hper (box_shearAtWall hwall hkind) (box_tiltNonzero htilt hkind) hν hneutral
  have h0 := ae_zero_of_pair_zero (D := D) z₁ z₂ e₁ e₁' e₂ e₂'
  exact winOf_eq_zero hw (ae_mono (Measure.restrict_mono hunit le_rfl) h0)

end NoNeutral

/-- Theorem 2 for a single real wavevector: a critical field is not an eigenvector of the linearized operator. -/
theorem eq_zero_of_neutral_wave (F : ShearFlow) (hF : F.Admissible) (hwall : F.ShearAtWall) (htilt : F.TiltNonzero) {k : ℝ × ℝ}
    (hk : F.domain.IsWavevector k) {ν : ℝ} (hν : 0 < ν) {z : ℂ} {w : Point → CVec} {G : Point → CMat}
    (hw : IsWeakWave F.domain k w G)
    (hcrit : ∀ ψ, IsWaveField F.domain k ψ → waveEnergy F ν w G ψ (gradientC ψ) = 0)
    (hneu : ∀ χ, IsWaveField F.domain (-k) χ → unitLin F ν w G χ = z * unitPair F.domain w χ) :
    ∀ L, winOf F.domain L w G = 0 :=
  NoNeutral.winOf_eq_zero_of_neutral F hF hwall htilt hk hν hw hcrit hneu

end ShearStability
