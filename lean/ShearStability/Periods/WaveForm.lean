-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.SquarePair
public import ShearStability.Periods.WaveSmooth

/-!
# The production of a complex field as a bounded form, and its invariance under the motions
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

namespace ShearFlow

/-- The derivatives of the base flow are bounded between the walls. -/
theorem exists_partialD_bound (F : ShearFlow) (hF : F.Admissible) :
    ∃ K, 0 ≤ K ∧ ∀ p, F.domain.height p < 1 → ∀ j, |partialD j F.base p| ≤ K := by
  have hP := F.contDiffOn_profile hF
  obtain ⟨C₁, h₁⟩ := F.domain.isCompact_profileInterval.exists_bound_of_continuousOn
    (hP.continuousOn_derivWithin F.domain.uniqueDiffOn_profileInterval (by simp))
  refine ⟨max (C₁ * 4) 0, le_max_right _ _, fun p hp j => ?_⟩
  have hs := F.domain.mapsTo_wallCoord hp
  rw [F.partialD_base hF hp, abs_mul]
  refine le_trans ?_ (le_max_left _ _)
  exact mul_le_mul (h₁ _ hs) (F.domain.abs_partialD_wallCoord_le hp j) (abs_nonneg _) ((norm_nonneg _).trans (h₁ _ hs))

/-- The production density `f_x conj(f · ∇U)`. -/
noncomputable def productionC (F : ShearFlow) (f : CVec) (p : Point) : ℂ := f 0 * ∑ j, conj (f j) * (partialD j F.base p : ℂ)

/-- `f · ∇U` with the derivative of the profile as a factor. -/
theorem sum_conj_partialD (F : ShearFlow) (hF : F.Admissible) (f : CVec) {p : Point} (hp : F.domain.height p < 1) :
    ∑ j, conj (f j) * (partialD j F.base p : ℂ) =
      ((derivWithin F.profile F.domain.profileInterval (F.domain.wallCoord p) : ℝ) : ℂ) *
        ∑ j, conj (f j) * (partialD j F.domain.wallCoord p : ℂ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F.partialD_base hF hp]
  push_cast
  ring

end ShearFlow

theorem sum_conj_channel (f : CVec) (p : Point) :
    ∑ j, conj (f j) * (partialD j (fun p : Point => p.2.1) p : ℂ) = conj (f 1) := by
  simp only [partialD_snd_fst, Fin.sum_univ_three]
  simp [axis]

theorem sum_conj_pipe (f : CVec) (p : Point) :
    ∑ j, conj (f j) * (partialD j (fun p : Point => p.2.1 ^ 2 + p.2.2 ^ 2) p : ℂ) =
      2 * p.2.1 * conj (f 1) + 2 * p.2.2 * conj (f 2) := by
  simp only [partialD_radius_sq, Fin.sum_univ_three]
  simp [axis]
  ring

theorem sum_conj_rotate (f : CVec) (ϑ : ℝ) (p : Point) :
    2 * ((rotatePoint ϑ p).2.1 : ℂ) * conj (rotateVec ϑ f 1) + 2 * ((rotatePoint ϑ p).2.2 : ℂ) * conj (rotateVec ϑ f 2) =
      2 * p.2.1 * conj (f 1) + 2 * p.2.2 * conj (f 2) := by
  have h := cos_sq_add_sin_sq_complex ϑ
  simp only [rotatePoint, rotateVec_apply_one, rotateVec_apply_two, map_sub, map_add, map_mul, Complex.conj_ofReal,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination (2 * (p.2.1 : ℂ) * conj (f 1) + 2 * (p.2.2 : ℂ) * conj (f 2)) * h

/-- The production density does not change if the point and the velocity are moved together. -/
theorem Domain.sum_conj_move (C : Domain) (h : ℝ × ℝ) (f : CVec) (p : Point) :
    ∑ j, conj (C.turn h f j) * (partialD j C.wallCoord (C.move h p) : ℂ) = ∑ j, conj (f j) * (partialD j C.wallCoord p : ℂ) := by
  cases C with
  | channel Lx Lz => exact (sum_conj_channel _ _).trans (sum_conj_channel _ _).symm
  | infiniteChannel => exact (sum_conj_channel _ _).trans (sum_conj_channel _ _).symm
  | pipe Lx =>
    refine (sum_conj_pipe _ _).trans (Eq.trans ?_ (sum_conj_pipe _ _).symm)
    refine (sum_conj_rotate f h.2 (p + (h.1, 0, 0))).trans ?_
    simp
  | infinitePipe =>
    refine (sum_conj_pipe _ _).trans (Eq.trans ?_ (sum_conj_pipe _ _).symm)
    refine (sum_conj_rotate f h.2 (p + (h.1, 0, 0))).trans ?_
    simp

theorem Domain.turn_apply_zero (C : Domain) (h : ℝ × ℝ) (f : CVec) : C.turn h f 0 = f 0 := by
  cases C <;> rfl

theorem Domain.wave_turn_turn_neg (C : Domain) (h : ℝ × ℝ) (f : CVec) : C.turn h (C.turn (-h) f) = f := by
  have h₁ := wave_rotateVec_neg_rotateVec (-h.2) f
  rw [neg_neg] at h₁
  cases C with
  | channel Lx Lz => rfl
  | infiniteChannel => rfl
  | pipe Lx => exact h₁
  | infinitePipe => exact h₁

theorem ShearFlow.productionC_move (F : ShearFlow) (hF : F.Admissible) (h : ℝ × ℝ) (f : CVec) {p : Point}
    (hp : F.domain.height p < 1) : F.productionC (F.domain.turn h f) (F.domain.move h p) = F.productionC f p := by
  rw [productionC, productionC, F.sum_conj_partialD hF _ hp,
    F.sum_conj_partialD hF _ (show F.domain.height (F.domain.move h p) < 1 by rwa [F.domain.wave_height_move]), F.domain.sum_conj_move,
    F.domain.wave_wallCoord_move, F.domain.turn_apply_zero]

theorem ShearFlow.productionC_smul (F : ShearFlow) (c : ℂ) (f : CVec) (p : Point) :
    F.productionC (c • f) p = (‖c‖ ^ 2 : ℝ) * F.productionC f p := by
  have h : c * conj c = (‖c‖ ^ 2 : ℝ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [productionC, PiLp.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
  linear_combination (f 0 * ∑ j, conj (f j) * (partialD j F.base p : ℂ)) * h

theorem norm_component_le {ι : Type*} [Fintype ι] (f : EuclideanSpace ℂ ι) (i : ι) : ‖f i‖ ≤ ‖f‖ := PiLp.norm_apply_le f i

theorem ShearFlow.norm_productionC_le (F : ShearFlow) {K : ℝ} {p : Point} (hK : ∀ j, |partialD j F.base p| ≤ K) (f : CVec) :
    ‖F.productionC f p‖ ≤ 3 * K * ‖f‖ ^ 2 := by
  have h₁ : ‖∑ j, conj (f j) * (partialD j F.base p : ℂ)‖ ≤ ∑ _j : Fin 3, ‖f‖ * K := by
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (norm_component_le f j) (hK j) (abs_nonneg _) (norm_nonneg _)
  rw [productionC, norm_mul]
  calc _ ≤ ‖f‖ * ∑ _j : Fin 3, ‖f‖ * K := mul_le_mul (norm_component_le f 0) h₁ (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem aestronglyMeasurable_apply {ι : Type*} [Fintype ι] {μ : Measure Point} {f : Point → EuclideanSpace ℂ ι}
    (hf : AEStronglyMeasurable f μ) (i : ι) : AEStronglyMeasurable (fun p => f p i) μ :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_aestronglyMeasurable hf

theorem ShearFlow.aestronglyMeasurable_partialD (F : ShearFlow) (μ : Measure Point) (j : Fin 3) :
    AEStronglyMeasurable (fun p => (partialD j F.base p : ℂ)) μ :=
  (Complex.measurable_ofReal.comp (measurable_fderiv_apply_const ℝ F.base (axis j))).aestronglyMeasurable

theorem ShearFlow.aestronglyMeasurable_productionC (F : ShearFlow) {μ : Measure Point} {w : Point → CVec}
    (hw : AEStronglyMeasurable w μ) : AEStronglyMeasurable (fun p => F.productionC (w p) p) μ := by
  refine (aestronglyMeasurable_apply hw 0).mul (Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_)
  exact (Complex.continuous_conj.comp_aestronglyMeasurable (aestronglyMeasurable_apply hw j)).mul
    (F.aestronglyMeasurable_partialD μ j)

/-! ## The polarized production as an inner product -/

/-- The density of the polarized production. -/
noncomputable def ShearFlow.polarC (F : ShearFlow) (f g : CVec) (p : Point) : ℂ :=
  (f 0 * ∑ j, conj (g j) * (partialD j F.base p : ℂ) + conj (g 0) * ∑ j, f j * (partialD j F.base p : ℂ)) / 2

/-- The velocity `(f_x ∇U + (f · ∇U) e_x) / 2`. -/
noncomputable def ShearFlow.shearC (F : ShearFlow) (f : CVec) (p : Point) : CVec :=
  WithLp.toLp 2 fun j => (f 0 * (partialD j F.base p : ℂ) + if j = 0 then ∑ l, f l * (partialD l F.base p : ℂ) else 0) / 2

theorem ShearFlow.polarC_eq_inner (F : ShearFlow) (f g : CVec) (p : Point) : F.polarC f g p = inner ℂ g (F.shearC f p) := by
  rw [PiLp.inner_apply]
  simp only [polarC, shearC, RCLike.inner_apply, Fin.sum_univ_three, Fin.isValue, if_true, one_ne_zero, if_false, Fin.reduceEq]
  ring

theorem ShearFlow.polarC_self_re (F : ShearFlow) (f : CVec) (p : Point) : (F.polarC f f p).re = (F.productionC f p).re := by
  have h : conj (f 0) * ∑ j, f j * (partialD j F.base p : ℂ) = conj (F.productionC f p) := by
    simp only [productionC, map_mul, map_sum, Complex.conj_conj, Complex.conj_ofReal]
  rw [polarC, h]
  change ((F.productionC f p + conj (F.productionC f p)) / 2).re = _
  rw [Complex.add_conj]
  simp

theorem ShearFlow.norm_shearC_le (F : ShearFlow) {K : ℝ} {p : Point} (hK : ∀ j, |partialD j F.base p| ≤ K) (f : CVec) :
    ‖F.shearC f p‖ ≤ 6 * K * ‖f‖ := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hterm : ∀ i j, ‖f i * (partialD j F.base p : ℂ)‖ ≤ K * ‖f‖ := fun i j => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (hK j) (norm_component_le f i) (norm_nonneg _) hK0
  have hsum : ‖∑ l, f l * (partialD l F.base p : ℂ)‖ ≤ 3 * (K * ‖f‖) := by
    refine (norm_sum_le_of_le _ fun l _ => hterm l l).trans ?_
    simp
  have hKf : 0 ≤ K * ‖f‖ := mul_nonneg hK0 (norm_nonneg _)
  have hcomp : ∀ j, ‖F.shearC f p j‖ ≤ 2 * (K * ‖f‖) := fun j => by
    change ‖(f 0 * (partialD j F.base p : ℂ) + if j = 0 then ∑ l, f l * (partialD l F.base p : ℂ) else 0) / 2‖ ≤ _
    rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos]
    refine (norm_add_le _ _).trans ?_
    have h₁ : ‖(if j = 0 then ∑ l, f l * (partialD l F.base p : ℂ) else 0 : ℂ)‖ ≤ 3 * (K * ‖f‖) := by
      split_ifs
      · exact hsum
      · rw [norm_zero]; positivity
    linarith [hterm 0 j]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ j, ‖F.shearC f p j‖ ^ 2 ≤ ∑ _j : Fin 3, (2 * (K * ‖f‖)) ^ 2 :=
        Finset.sum_le_sum fun j _ => by gcongr; exact hcomp j
    _ ≤ (6 * K * ‖f‖) ^ 2 := by simp; nlinarith [sq_nonneg (K * ‖f‖)]

theorem ShearFlow.aestronglyMeasurable_shearC (F : ShearFlow) {μ : Measure Point} {w : Point → CVec}
    (hw : AEStronglyMeasurable w μ) : AEStronglyMeasurable (fun p => F.shearC (w p) p) μ := by
  have h₁ : ∀ i j, AEStronglyMeasurable (fun p => w p i * (partialD j F.base p : ℂ)) μ := fun i j =>
    (aestronglyMeasurable_apply hw i).mul (F.aestronglyMeasurable_partialD μ j)
  have h₂ : ∀ j : Fin 3, AEStronglyMeasurable
      (fun p => (w p 0 * (partialD j F.base p : ℂ) + if j = 0 then ∑ l, w p l * (partialD l F.base p : ℂ) else 0) / 2) μ := by
    intro j
    have h₃ : AEStronglyMeasurable (fun p => (if j = 0 then ∑ l, w p l * (partialD l F.base p : ℂ) else 0 : ℂ)) μ := by
      split_ifs
      · exact Finset.aestronglyMeasurable_fun_sum _ fun l _ => h₁ l l
      · exact aestronglyMeasurable_const
    exact (((h₁ 0 j).add h₃).mul_const (2⁻¹ : ℂ)).congr (ae_of_all _ fun p => (div_eq_mul_inv _ _).symm)
  have h₅ : AEMeasurable (fun p => fun j : Fin 3 =>
      (w p 0 * (partialD j F.base p : ℂ) + if j = 0 then ∑ l, w p l * (partialD l F.base p : ℂ) else 0) / 2) μ :=
    aemeasurable_pi_lambda fun j => (h₂ j).aemeasurable
  exact (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable h₅.aestronglyMeasurable

theorem Domain.ae_unitMeasure (C : Domain) : ∀ᵐ p ∂C.unitMeasure, C.height p < 1 := by
  filter_upwards [ae_restrict_mem C.wave_measurableSet_unitCell] with p hp using hp.2.1

/-- The production is a bounded sesquilinear form. -/
theorem ShearFlow.exists_shear (F : ShearFlow) (hF : F.Admissible) : ∃ K, 0 ≤ K ∧ ∀ f : Lp CVec 2 F.domain.unitMeasure,
    ∃ T : Lp CVec 2 F.domain.unitMeasure, ‖T‖ ≤ K * ‖f‖ ∧ ∀ g : Lp CVec 2 F.domain.unitMeasure,
      Integrable (fun p => F.polarC (f p) (g p) p) F.domain.unitMeasure ∧ F.waveProduction f g = inner ℂ g T := by
  obtain ⟨K, hK, hbd⟩ := F.exists_partialD_bound hF
  refine ⟨6 * K, by positivity, fun f => ?_⟩
  have hae : ∀ᵐ p ∂F.domain.unitMeasure, ‖F.shearC (f p) p‖ ≤ 6 * K * ‖f p‖ := by
    filter_upwards [F.domain.ae_unitMeasure] with p hp using F.norm_shearC_le (hbd p hp) _
  have hmem : MemLp (fun p => F.shearC (f p) p) 2 F.domain.unitMeasure :=
    (Lp.memLp f).of_le_mul (F.aestronglyMeasurable_shearC (Lp.aestronglyMeasurable f)) hae
  refine ⟨hmem.toLp _, ?_, fun g => ?_⟩
  · refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hae, hmem.coeFn_toLp] with p h₁ h₂
    rwa [h₂]
  · have hcongr : (fun p => F.polarC (f p) (g p) p) =ᵐ[F.domain.unitMeasure] fun p => inner ℂ (g p) (hmem.toLp _ p) := by
      filter_upwards [hmem.coeFn_toLp] with p hp
      rw [hp, F.polarC_eq_inner]
    refine ⟨(integrable_congr hcongr).2 (L2.integrable_inner g (hmem.toLp _)), ?_⟩
    rw [L2.inner_def]
    exact integral_congr_ae hcongr

/-- The energy form over the cross-section in terms of the elements of `L²`. -/
theorem waveEnergy_eq (F : ShearFlow) (hF : F.Admissible) (ν : ℝ) {f g : WavePair F.domain} {w w' : Point → CVec}
    {G G' : Point → CMat} (h₁ : f.fst =ᵐ[F.domain.unitMeasure] w) (h₂ : f.snd =ᵐ[F.domain.unitMeasure] G)
    (h₃ : g.fst =ᵐ[F.domain.unitMeasure] w') (h₄ : g.snd =ᵐ[F.domain.unitMeasure] G') :
    waveEnergy F ν w G w' G' = ν * inner ℂ g.snd f.snd + F.waveProduction f.fst g.fst := by
  obtain ⟨K, -, hT⟩ := F.exists_shear hF
  obtain ⟨T, -, hT⟩ := hT f.fst
  have hint := (hT g.fst).1
  have hint' : Integrable (fun p => (ν : ℂ) * inner ℂ (g.snd p) (f.snd p)) F.domain.unitMeasure :=
    (L2.integrable_inner g.snd f.snd).const_mul _
  rw [L2.inner_def, ← integral_const_mul]
  change _ = _ + ∫ p, F.polarC (f.fst p) (g.fst p) p ∂F.domain.unitMeasure
  rw [← integral_add hint' hint]
  refine integral_congr_ae ?_
  filter_upwards [h₁, h₂, h₃, h₄] with p k₁ k₂ k₃ k₄
  rw [k₁, k₂, k₃, k₄, PiLp.inner_apply]
  rfl

end ShearStability
