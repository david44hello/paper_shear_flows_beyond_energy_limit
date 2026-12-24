-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.TestForms
public import ShearStability.Periods.WavePoincare
public import ShearStability.Concrete.Shift

/-!
# Tools for the mean flow without net flux

The piece of length one is the box of a domain with the periods one. The estimate of a field over the thin layer at the walls needs no periods of
the field, so it holds for the real and the imaginary part of every smooth field that vanishes near the walls.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

namespace MeanFlowAux

/-! ## The piece of length one as a box -/

/-- The domain of the same kind with the periods one. -/
def unitBox : Domain → Domain
  | .channel _ _ => .channel 1 1
  | .infiniteChannel => .channel 1 1
  | .pipe _ => .pipe 1
  | .infinitePipe => .pipe 1

variable (C : Domain)

theorem unitBox_isPeriodic : (unitBox C).IsPeriodic := by cases C <;> trivial

theorem unitBox_height : (unitBox C).height = C.height := by cases C <;> rfl

theorem unitBox_wallCoord : (unitBox C).wallCoord = C.wallCoord := by cases C <;> rfl

theorem unitBox_wallSq : (unitBox C).wallSq = C.wallSq := by cases C <;> rfl

theorem unitBox_profileInterval : (unitBox C).profileInterval = C.profileInterval := by cases C <;> rfl

theorem unitBox_meanFlow (Q : ℝ → ℝ) : (unitBox C).meanFlow Q = C.meanFlow Q := by cases C <;> rfl

theorem unitBox_cell : (unitBox C).cell = C.unitCell := by
  cases C <;> ext p <;> simp [unitBox, Domain.cell, Domain.unitCell, Domain.height, Domain.IsPipe, sqrt_lt_one_iff]

theorem unitBox_boxMeasure : (unitBox C).boxMeasure = volume.restrict C.unitCell := by
  rw [Domain.boxMeasure, unitBox_cell]

theorem isOpen_unitCell : IsOpen C.unitCell := unitBox_cell C ▸ (unitBox C).isOpen_cell

theorem unitCell_subset_region : C.unitCell ⊆ C.region := fun _ hp => hp.2.1

theorem unitCell_subset_window : C.unitCell ⊆ C.window 1 := fun p hp =>
  ⟨abs_lt.2 ⟨by linarith [hp.1.1], hp.1.2⟩, hp.2.1, fun h => abs_lt.2 ⟨by linarith [(hp.2.2 h).1], (hp.2.2 h).2⟩⟩

instance isFiniteMeasure_unitCell : IsFiniteMeasure ((volume : Measure Point).restrict C.unitCell) :=
  unitBox_boxMeasure C ▸ isFiniteMeasure_boxMeasure (unitBox_isPeriodic C)

theorem ae_mem_unitCell : ∀ᵐ p ∂(volume : Measure Point).restrict C.unitCell, p ∈ C.unitCell :=
  ae_restrict_mem (isOpen_unitCell C).measurableSet

theorem windowMeasure_restrict : (C.windowMeasure 1).restrict C.unitCell = volume.restrict C.unitCell := by
  rw [Domain.windowMeasure, Measure.restrict_restrict (isOpen_unitCell C).measurableSet, inter_eq_left.2 (unitCell_subset_window C)]

variable {C}

theorem memLp_unitCell {E : Type*} [NormedAddCommGroup E] [SecondCountableTopologyEither Point E] {f : Point → E} (hf : Continuous f) :
    MemLp f 2 (volume.restrict C.unitCell) :=
  unitBox_boxMeasure C ▸ memLp_of_continuous (unitBox_isPeriodic C) hf

theorem memLp_window {E : Type*} [NormedAddCommGroup E] [SecondCountableTopologyEither Point E] {f : Point → E} (hf : Continuous f)
    (L : ℝ) : MemLp f 2 (C.windowMeasure L) := by
  set K : Set Point := Icc (-L) L ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-(max L 1)) (max L 1) with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : C.window L ⊆ K := fun p hp => by
    have h := C.window_subset_box L hp
    exact ⟨Ioc_subset_Icc_self h.1, Ioc_subset_Icc_self h.2.1, Ioc_subset_Icc_self h.2.2⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hfin : IsFiniteMeasure (C.windowMeasure L) :=
    ⟨by rw [Domain.windowMeasure, Measure.restrict_apply_univ]; exact (measure_mono hsub).trans_lt hK.measure_lt_top⟩
  refine MemLp.of_bound hf.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem (C.isOpen_window L).measurableSet] with p hp using hM p (hsub hp)

/-! ## Real and imaginary parts -/

/-- The real part of a complex field. -/
noncomputable def reF (ψ : Point → CVec) (p : Point) : Vec := WithLp.toLp 2 fun i => (ψ p i).re

/-- The imaginary part of a complex field. -/
noncomputable def imF (ψ : Point → CVec) (p : Point) : Vec := WithLp.toLp 2 fun i => (ψ p i).im

section Parts

variable {ψ : Point → CVec}

theorem hasFDerivAt_component (hψ : ContDiff ℝ ∞ ψ) (p : Point) (i : Fin 3) :
    HasFDerivAt (fun x => ψ x i) (fderiv ℝ (fun x => ψ x i) p) p :=
  (((contDiff_piLp 2).1 hψ i).differentiable (by simp) p).hasFDerivAt

theorem gradient_reF (hψ : ContDiff ℝ ∞ ψ) (p : Point) (ji : Fin 3 × Fin 3) :
    gradient (reF ψ) p ji = (gradientC ψ p ji).re := by
  have h : HasFDerivAt (fun x => (ψ x ji.2).re) (Complex.reCLM.comp (fderiv ℝ (fun x => ψ x ji.2) p)) p :=
    Complex.reCLM.hasFDerivAt.comp p (hasFDerivAt_component hψ p ji.2)
  change fderiv ℝ (fun x => (ψ x ji.2).re) p (axis ji.1) = _
  rw [h.fderiv]
  rfl

theorem gradient_imF (hψ : ContDiff ℝ ∞ ψ) (p : Point) (ji : Fin 3 × Fin 3) :
    gradient (imF ψ) p ji = (gradientC ψ p ji).im := by
  have h : HasFDerivAt (fun x => (ψ x ji.2).im) (Complex.imCLM.comp (fderiv ℝ (fun x => ψ x ji.2) p)) p :=
    Complex.imCLM.hasFDerivAt.comp p (hasFDerivAt_component hψ p ji.2)
  change fderiv ℝ (fun x => (ψ x ji.2).im) p (axis ji.1) = _
  rw [h.fderiv]
  rfl

theorem contDiff_reF (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (reF ψ) :=
  contDiff_euclidean.2 fun i => Complex.reCLM.contDiff.comp ((contDiff_piLp 2).1 hψ i)

theorem contDiff_imF (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (imF ψ) :=
  contDiff_euclidean.2 fun i => Complex.imCLM.contDiff.comp ((contDiff_piLp 2).1 hψ i)

/-- The square of the norm is the sum of the squares for the real and the imaginary part. -/
theorem enorm_sq_parts {ι : Type*} [Fintype ι] (z : EuclideanSpace ℂ ι) (x y : EuclideanSpace ℝ ι) (hx : ∀ i, x i = (z i).re)
    (hy : ∀ i, y i = (z i).im) : ‖z‖ₑ ^ 2 = ‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2 := by
  rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx, hy, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-! ## The layer at the walls -/

/-- The estimate of `lintegral_layer_le`, written with integrals only. -/
theorem lintegral_layer_real_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ)
    (hz : ∃ ρ < 1, ∀ p, ρ ≤ C.height p → φ p = 0) :
    ∫⁻ p in (unitBox C).layer δ, ‖φ p‖ₑ ^ 2 ≤ 4 * ENNReal.ofReal δ ^ 2 * ∫⁻ p in C.unitCell, ‖gradient φ p‖ₑ ^ 2 := by
  have hwall : WallField (unitBox C) φ := ⟨hφ.of_le (by exact_mod_cast le_top), by rwa [unitBox_height]⟩
  have hmem : MemLp (gradient φ) 2 (unitBox C).boxMeasure := memLp_of_continuous (unitBox_isPeriodic C) (continuous_gradient hφ)
  let w : Pair (unitBox C) := WithLp.toLp 2 (0, hmem.toLp _)
  have hw : w.snd =ᵐ[(unitBox C).boxMeasure] gradient φ := hmem.coeFn_toLp
  refine (lintegral_layer_le (unitBox C) (unitBox_isPeriodic C) hδ hδ' hwall hw).trans (le_of_eq ?_)
  rw [enorm_sq_eq_lintegral, ← unitBox_boxMeasure]
  congr 1
  exact lintegral_congr_ae (hw.mono fun p hp => by simp only [hp])

/-- The square integral of a smooth complex field over the layer at the walls. -/
theorem lintegral_layer_complex_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hψ : ContDiff ℝ ∞ ψ)
    (hz : ∃ ρ < 1, ∀ p, ρ ≤ C.height p → ψ p = 0) :
    ∫⁻ p in (unitBox C).layer δ, ‖ψ p‖ₑ ^ 2 ≤ 4 * ENNReal.ofReal δ ^ 2 * ∫⁻ p in C.unitCell, ‖gradientC ψ p‖ₑ ^ 2 := by
  obtain ⟨ρ, hρ, h0⟩ := hz
  have hre := lintegral_layer_real_le (C := C) hδ hδ' (contDiff_reF hψ)
    ⟨ρ, hρ, fun p hp => by ext i; simp [reF, h0 p hp]⟩
  have him := lintegral_layer_real_le (C := C) hδ hδ' (contDiff_imF hψ)
    ⟨ρ, hρ, fun p hp => by ext i; simp [imF, h0 p hp]⟩
  have m1 : Measurable fun p => ‖reF ψ p‖ₑ ^ 2 := (contDiff_reF hψ).continuous.enorm.measurable.pow_const 2
  have m2 : Measurable fun p => ‖gradient (reF ψ) p‖ₑ ^ 2 := (continuous_gradient (contDiff_reF hψ)).enorm.measurable.pow_const 2
  have e1 : ∀ p, ‖ψ p‖ₑ ^ 2 = ‖reF ψ p‖ₑ ^ 2 + ‖imF ψ p‖ₑ ^ 2 := fun p =>
    enorm_sq_parts (ψ p) (reF ψ p) (imF ψ p) (fun _ => rfl) (fun _ => rfl)
  have e2 : ∀ p, ‖gradientC ψ p‖ₑ ^ 2 = ‖gradient (reF ψ) p‖ₑ ^ 2 + ‖gradient (imF ψ) p‖ₑ ^ 2 := fun p =>
    enorm_sq_parts _ _ _ (gradient_reF hψ p) (gradient_imF hψ p)
  simp only [e1, e2]
  rw [lintegral_add_left m1, lintegral_add_left m2, mul_add]
  exact add_le_add hre him

end Parts

/-! ## Quadratic densities with a bounded matrix -/

section Quad

variable {μ : Measure Point} {m : Point → Fin 3 → Fin 3 → ℂ}

/-- The density `∑ f_i conj(f_l) m_{li}`. -/
noncomputable def quadDensity (m : Point → Fin 3 → Fin 3 → ℂ) (f : CVec) (p : Point) : ℂ := ∑ l, ∑ i, f i * conj (f l) * m p l i

theorem quadDensity_eq_inner (f : CVec) (p : Point) :
    quadDensity m f p = inner ℂ f (WithLp.toLp 2 fun l => ∑ i, f i * m p l i : CVec) := by
  rw [quadDensity, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RCLike.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The integral of such a density is a continuous function on `L²`. -/
theorem exists_quadForm (hm : ∀ l i, AEStronglyMeasurable (fun p => m p l i) μ) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ᵐ p ∂μ, ∀ l i, ‖m p l i‖ ≤ S) :
    (∀ f : Lp CVec 2 μ, Integrable (fun p => quadDensity m (f p) p) μ) ∧
      Continuous fun f : Lp CVec 2 μ => ∫ p, quadDensity m (f p) p ∂μ := by
  obtain ⟨T, hT⟩ := exists_matrixOperator hm hS0 hS
  have hae : ∀ f : Lp CVec 2 μ, (fun p => inner ℂ (f p) (T f p)) =ᵐ[μ] fun p => quadDensity m (f p) p := fun f => by
    filter_upwards [hT f] with p hp
    rw [hp, quadDensity_eq_inner]
  refine ⟨fun f => (L2.integrable_inner (𝕜 := ℂ) f (T f)).congr (hae f), ?_⟩
  have h : (fun f : Lp CVec 2 μ => ∫ p, quadDensity m (f p) p ∂μ) = fun f => inner ℂ f (T f) := by
    funext f
    rw [L2.inner_def]
    exact (integral_congr_ae (hae f)).symm
  rw [h]
  exact continuous_id.inner T.continuous

end Quad

/-- The square of the norm in `L²`. -/
theorem norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure Point} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂μ := by
  have h : ((‖f‖ ^ 2 : ℝ) : ℂ) = ((∫ p, ‖f p‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, Complex.ofReal_pow]
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
    rw [L2.inner_def] at h1
    refine h1.symm.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f p)
    simpa using h2
  exact_mod_cast h

/-- A closed inequality between a quadratic density and the dissipation passes from smooth fields to weak waves. -/
theorem weak_of_smooth {k : ℝ × ℝ} {m m' : Point → Fin 3 → Fin 3 → ℂ} {S c : ℝ} (hS0 : 0 ≤ S)
    (hm : ∀ l i, AEStronglyMeasurable (fun p => m p l i) (volume.restrict C.unitCell))
    (hm' : ∀ l i, AEStronglyMeasurable (fun p => m' p l i) (volume.restrict C.unitCell))
    (hS : ∀ᵐ p ∂volume.restrict C.unitCell, ∀ l i, ‖m p l i‖ ≤ S)
    (hS' : ∀ᵐ p ∂volume.restrict C.unitCell, ∀ l i, ‖m' p l i‖ ≤ S)
    (h : ∀ ψ, IsWaveField C k ψ → |(∫ p in C.unitCell, quadDensity m (ψ p) p).re - (∫ p in C.unitCell, quadDensity m' (ψ p) p).re|
      ≤ c * ∫ p in C.unitCell, ‖gradientC ψ p‖ ^ 2)
    {w : Point → CVec} {G : Point → CMat} (hw : IsWeakWave C k w G) :
    Integrable (fun p => quadDensity m' (w p) p) (volume.restrict C.unitCell) ∧
    |(∫ p in C.unitCell, quadDensity m (w p) p).re - (∫ p in C.unitCell, quadDensity m' (w p) p).re|
      ≤ c * ∫ p in C.unitCell, ‖G p‖ ^ 2 := by
  obtain ⟨hmem, ψ, hψ, hlim⟩ := hw
  rw [← windowMeasure_restrict C] at hm hm' hS hS'
  rw [← windowMeasure_restrict C]
  simp only [← windowMeasure_restrict C] at h
  obtain ⟨-, hc⟩ := exists_quadForm hm hS0 hS
  obtain ⟨hi', hc'⟩ := exists_quadForm hm' hS0 hS'
  let R₁ := LpToLpRestrictCLM Point CVec ℂ (C.windowMeasure 1) 2 C.unitCell
  let R₂ := LpToLpRestrictCLM Point CMat ℂ (C.windowMeasure 1) 2 C.unitCell
  have hR₁ : ∀ v H, MemLp v 2 (C.windowMeasure 1) → MemLp H 2 (C.windowMeasure 1) →
      R₁ (winOf C 1 v H).fst =ᵐ[(C.windowMeasure 1).restrict C.unitCell] v := fun v H hv hH =>
    (LpToLpRestrictCLM_coeFn ℂ _ _).trans (ae_restrict_of_ae (winOf_ae hv hH).1)
  have hR₂ : ∀ v H, MemLp v 2 (C.windowMeasure 1) → MemLp H 2 (C.windowMeasure 1) →
      R₂ (winOf C 1 v H).snd =ᵐ[(C.windowMeasure 1).restrict C.unitCell] H := fun v H hv hH =>
    (LpToLpRestrictCLM_coeFn ℂ _ _).trans (ae_restrict_of_ae (winOf_ae hv hH).2)
  -- The three integrals as functions on the pairs in the window.
  have hquad : ∀ (n : Point → Fin 3 → Fin 3 → ℂ) v H, MemLp v 2 (C.windowMeasure 1) → MemLp H 2 (C.windowMeasure 1) →
      (fun p => quadDensity n (R₁ (winOf C 1 v H).fst p) p) =ᵐ[(C.windowMeasure 1).restrict C.unitCell] fun p => quadDensity n (v p) p :=
    fun n v H hv hH => (hR₁ v H hv hH).mono fun p hp => by simp only [hp]
  have hnorm : ∀ v H, MemLp v 2 (C.windowMeasure 1) → MemLp H 2 (C.windowMeasure 1) →
      ‖R₂ (winOf C 1 v H).snd‖ ^ 2 = ∫ p in C.unitCell, ‖H p‖ ^ 2 ∂C.windowMeasure 1 := fun v H hv hH => by
    rw [norm_sq_eq_integral]
    exact integral_congr_ae ((hR₂ v H hv hH).mono fun p hp => by simp only [hp])
  let P : WinPair C 1 → Prop := fun W =>
    |(∫ p in C.unitCell, quadDensity m (R₁ W.fst p) p ∂C.windowMeasure 1).re
      - (∫ p in C.unitCell, quadDensity m' (R₁ W.fst p) p ∂C.windowMeasure 1).re| ≤ c * ‖R₂ W.snd‖ ^ 2
  have hfst : Continuous fun W : WinPair C 1 => R₁ W.fst := R₁.continuous.comp (WithLp.fstL 2 ℂ _ _).continuous
  have hsnd : Continuous fun W : WinPair C 1 => R₂ W.snd := R₂.continuous.comp (WithLp.sndL 2 ℂ _ _).continuous
  have hclosed : IsClosed {W | P W} :=
    isClosed_le ((Complex.continuous_re.comp (hc.comp hfst)).sub (Complex.continuous_re.comp (hc'.comp hfst))).abs
      (continuous_const.mul (hsnd.norm.pow 2))
  have hP : P (winOf C 1 w G) := by
    refine hclosed.mem_of_tendsto (hlim 1) (Eventually.of_forall fun n => ?_)
    have h1 := memLp_window (C := C) (hψ n).smooth.continuous 1
    have h2 := memLp_window (C := C) (continuous_gradientC (hψ n).smooth) 1
    change |_ - _| ≤ _
    rw [integral_congr_ae (hquad m _ _ h1 h2), integral_congr_ae (hquad m' _ _ h1 h2), hnorm _ _ h1 h2]
    exact h (ψ n) (hψ n)
  refine ⟨(hi' _).congr (hquad m' _ _ (hmem 1).1 (hmem 1).2), ?_⟩
  change |_ - _| ≤ _ at hP
  rwa [integral_congr_ae (hquad m _ _ (hmem 1).1 (hmem 1).2), integral_congr_ae (hquad m' _ _ (hmem 1).1 (hmem 1).2),
    hnorm _ _ (hmem 1).1 (hmem 1).2] at hP

end MeanFlowAux

end ShearStability
