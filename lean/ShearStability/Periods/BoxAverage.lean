-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.AverageCovariant
public import ShearStability.Periods.TorusParseval

/-!
# The average of a periodic field over a box of places

The integral of `exp (-i k · h) φ (· + h)` over a box of periods is a field with the wavevector `k`. It is also the Fourier coefficient of the field in
the window as a function of the place.
-/

@[expose] public section

namespace ShearStability.BoxAvg

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-- The integral of a family of classes in `L²` is the class of the integrals. -/
theorem integral_ae_eq {ι : Type} [Fintype ι] {μ : Measure Point} [IsFiniteMeasure μ] {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] {K₁ : Set Point}
    {K₂ : Set (ℝ × ℝ)} (hK₁ : IsCompact K₁) (hμ : ∀ᵐ p ∂μ, p ∈ K₁) (hK₂ : IsCompact K₂) (hν : ∀ᵐ h ∂ν, h ∈ K₂)
    {g : Point × (ℝ × ℝ) → EuclideanSpace ℂ ι} (hg : Continuous g) {T : ℝ × ℝ → Lp (EuclideanSpace ℂ ι) 2 μ} (hT : Integrable T ν)
    (hTg : ∀ h, T h =ᵐ[μ] fun p => g (p, h)) : (∫ h, T h ∂ν : Lp (EuclideanSpace ℂ ι) 2 μ) =ᵐ[μ] fun p => ∫ h, g (p, h) ∂ν := by
  obtain ⟨M, hM⟩ := (hK₁.prod hK₂).exists_bound_of_continuousOn hg.continuousOn
  have hbound : ∀ᵐ p ∂μ, ‖∫ h, g (p, h) ∂ν‖ ≤ M * ν.real univ := hμ.mono fun p hp =>
    norm_integral_le_of_norm_le_const (hν.mono fun h hh => hM (p, h) ⟨hp, hh⟩)
  have hmeas : AEStronglyMeasurable (fun p => ∫ h, g (p, h) ∂ν) μ := hg.aestronglyMeasurable.integral_prod_right'
  have hmem : MemLp (fun p => ∫ h, g (p, h) ∂ν) 2 μ := MemLp.of_bound hmeas _ hbound
  have key : (∫ h, T h ∂ν : Lp (EuclideanSpace ℂ ι) 2 μ) = hmem.toLp _ := by
    refine ext_inner_left ℂ fun f => ?_
    have h1 : inner ℂ f (∫ h, T h ∂ν) = ∫ h, inner ℂ f (T h) ∂ν := (integral_inner hT f).symm
    have h2 : ∀ h, inner ℂ f (T h) = ∫ p, inner ℂ (f p) (g (p, h)) ∂μ := fun h => by
      rw [L2.inner_def]
      exact integral_congr_ae ((hTg h).mono fun p hp => by simp only [hp])
    have hf1 : Integrable (fun p => ‖f p‖) μ := ((Lp.memLp f).integrable (by norm_num)).norm
    have hprod : Integrable (Function.uncurry fun (h : ℝ × ℝ) (p : Point) => inner ℂ (f p) (g (p, h))) (ν.prod μ) := by
      have hb : Integrable (fun z : (ℝ × ℝ) × Point => (1 : ℝ) * (‖f z.2‖ * M)) (ν.prod μ) :=
        (integrable_const (1 : ℝ)).mul_prod (hf1.mul_const M)
      refine hb.mono' ?_ ?_
      · exact ((Lp.aestronglyMeasurable f).comp_snd).inner (hg.comp continuous_swap).aestronglyMeasurable
      · have hν' : ∀ᵐ z ∂(ν.prod μ), z.1 ∈ K₂ := Measure.quasiMeasurePreserving_fst.ae hν
        have hμ' : ∀ᵐ z ∂(ν.prod μ), z.2 ∈ K₁ := Measure.quasiMeasurePreserving_snd.ae hμ
        filter_upwards [hν', hμ'] with z hz₁ hz₂
        rw [one_mul]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM (z.2, z.1) ⟨hz₂, hz₁⟩) (norm_nonneg _))
    rw [h1]
    simp only [h2]
    rw [integral_integral_swap hprod, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp, hμ] with p hp hpK
    rw [hp]
    refine integral_inner ?_ (f p)
    exact Avg.integrable_of_compact (hg.comp (by fun_prop : Continuous fun h : ℝ × ℝ => (p, h))) hK₂ hν
  rw [key]
  exact hmem.coeFn_toLp

variable {C : Domain} {k : ℝ × ℝ} {P₁ P₂ : ℝ} {φ : Point → CVec}

/-- The box of places. -/
def box (P₁ P₂ : ℝ) : Set (ℝ × ℝ) := Ioc 0 P₁ ×ˢ Ioc 0 P₂

theorem ae_mem_box (P₁ P₂ : ℝ) : ∀ᵐ h ∂volume.restrict (box P₁ P₂), h ∈ Icc 0 P₁ ×ˢ Icc 0 P₂ :=
  (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun _ hh => ⟨Ioc_subset_Icc_self hh.1, Ioc_subset_Icc_self hh.2⟩

theorem isCompact_frame (P₁ P₂ : ℝ) : IsCompact (Icc (0 : ℝ) P₁ ×ˢ Icc (0 : ℝ) P₂) := isCompact_Icc.prod isCompact_Icc

instance (P₁ P₂ : ℝ) : IsFiniteMeasure (volume.restrict (box P₁ P₂)) := by
  have h : box P₁ P₂ ⊆ Icc (0 : ℝ) P₁ ×ˢ Icc (0 : ℝ) P₂ := Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  exact ⟨by simpa using (measure_mono h).trans_lt (isCompact_frame P₁ P₂).measure_lt_top⟩

/-- The component of a periodic field with the wavevector `k`. -/
noncomputable def boxField (C : Domain) (k : ℝ × ℝ) (P₁ P₂ : ℝ) (φ : Point → CVec) (p : Point) : CVec :=
  ((P₁ * P₂)⁻¹ : ℝ) • ∫ h in box P₁ P₂, Avg.integrand C k φ (p, h)

theorem contDiff_boxField (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (boxField C k P₁ P₂ φ) :=
  ContDiff.const_smul _ (Avg.contDiff_integral (Avg.contDiff_integrand hφ) (isCompact_frame P₁ P₂) (ae_mem_box P₁ P₂))

theorem integrable_integrand (hφ : ContDiff ℝ ∞ φ) (p : Point) :
    Integrable (fun h => Avg.integrand C k φ (p, h)) (volume.restrict (box P₁ P₂)) :=
  Avg.integrable_of_compact ((Avg.contDiff_integrand hφ).continuous.comp (by fun_prop : Continuous fun h : ℝ × ℝ => (p, h)))
    (isCompact_frame P₁ P₂) (ae_mem_box P₁ P₂)

theorem boxField_apply (hφ : ContDiff ℝ ∞ φ) (p : Point) (i : Fin 3) :
    boxField C k P₁ P₂ φ p i = (((P₁ * P₂)⁻¹ : ℝ) : ℂ) * ∫ h in box P₁ P₂, Avg.integrand C k φ (p, h) i := by
  have h := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℂ) i : CVec →L[ℂ] ℂ) (integrable_integrand (C := C) (k := k) (P₁ := P₁) (P₂ := P₂) hφ p)
  rw [boxField, PiLp.smul_apply, Complex.real_smul]
  exact congrArg _ h.symm

/-- The gradient of the component is the component of the gradient. -/
theorem gradientC_boxField_apply (hφ : ContDiff ℝ ∞ φ) (p : Point) (ji : Fin 3 × Fin 3) :
    gradientC (boxField C k P₁ P₂ φ) p ji =
      (((P₁ * P₂)⁻¹ : ℝ) : ℂ) * ∫ h in box P₁ P₂, conj (phaseOf k h) * C.seenMat h (gradientC φ) p ji := by
  obtain ⟨j, i⟩ := ji
  let g : Point × (ℝ × ℝ) → ℂ := fun q => Avg.integrand C k φ q i
  have hg : ContDiff ℝ ∞ g := (contDiff_piLp 2).1 (Avg.contDiff_integrand hφ) i
  have h₂ := Avg.hasFDerivAt_integral (ν := volume.restrict (box P₁ P₂)) (hg.of_le (by exact_mod_cast le_top)) (isCompact_frame P₁ P₂)
    (ae_mem_box P₁ P₂) p
  have hcont : Continuous fun h : ℝ × ℝ => (fderiv ℝ g (p, h)).comp (ContinuousLinearMap.inl ℝ Point (ℝ × ℝ)) :=
    ((hg.continuous_fderiv (by simp)).comp (by fun_prop : Continuous fun h : ℝ × ℝ => (p, h))).clm_comp continuous_const
  have hslice : ∀ h, (fderiv ℝ g (p, h)).comp (ContinuousLinearMap.inl ℝ Point (ℝ × ℝ)) (axis j)
      = conj (phaseOf k h) * C.seenMat h (gradientC φ) p (j, i) := fun h => by
    have h₃ : HasFDerivAt (fun q => g (q, h)) ((fderiv ℝ g (p, h)).comp (ContinuousLinearMap.inl ℝ Point (ℝ × ℝ))) p :=
      HasFDerivAt.comp (g := g) (f := fun q => (q, h)) p (hg.differentiable (by simp) (p, h)).hasFDerivAt (hasFDerivAt_prodMk_left p h)
    have h₄ : DifferentiableAt ℝ (fun q => C.seen h φ q i) p :=
      (((contDiff_piLp 2).1 (contDiff_seen (C := C) (h := h) hφ) i).differentiable (by simp)) p
    rw [← gradientC_seen hφ, ← h₃.fderiv]
    change fderiv ℝ (fun q => conj (phaseOf k h) * C.seen h φ q i) p (axis j) = _
    rw [fderiv_const_mul h₄]
    rfl
  have h₁ : (fun q => boxField C k P₁ P₂ φ q i) = fun q => (((P₁ * P₂)⁻¹ : ℝ) : ℂ) * ∫ h in box P₁ P₂, g (q, h) :=
    funext fun q => boxField_apply hφ q i
  change fderiv ℝ (fun q => boxField C k P₁ P₂ φ q i) p (axis j) = _
  rw [h₁, (h₂.const_mul _).fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.integral_apply (Avg.integrable_of_compact hcont (isCompact_frame P₁ P₂) (ae_mem_box P₁ P₂))]
  simp only [hslice]

/-- The field `φ` has the periods `P₁`, `P₂`, as a function of the place. -/
def SeenPeriodic (C : Domain) (P₁ P₂ : ℝ) (φ : Point → CVec) : Prop :=
  ∀ h p, C.seen (h + (P₁, 0)) φ p = C.seen h φ p ∧ C.seen (h + (0, P₂)) φ p = C.seen h φ p

/-- The component has the wavevector `k`, if `k` belongs to the periods. -/
theorem seen_boxField (hφ : ContDiff ℝ ∞ φ) (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hper : SeenPeriodic C P₁ P₂ φ) (hk₁ : phaseOf k (P₁, 0) = 1)
    (hk₂ : phaseOf k (0, P₂) = 1) (c : ℝ × ℝ) (p : Point) :
    C.seen c (boxField C k P₁ P₂ φ) p = phaseOf k c • boxField C k P₁ P₂ φ p := by
  have hG : Continuous fun h : ℝ × ℝ => Avg.integrand C k φ (p, h) :=
    (Avg.contDiff_integrand hφ).continuous.comp (by fun_prop : Continuous fun h : ℝ × ℝ => (p, h))
  have hp₁ : ∀ s, Avg.integrand C k φ (p, s + (P₁, 0)) = Avg.integrand C k φ (p, s) := fun s => by
    rw [Avg.integrand, Avg.integrand, phaseOf_add, hk₁, mul_one, (hper s p).1]
  have hp₂ : ∀ s, Avg.integrand C k φ (p, s + (0, P₂)) = Avg.integrand C k φ (p, s) := fun s => by
    rw [Avg.integrand, Avg.integrand, phaseOf_add, hk₂, mul_one, (hper s p).2]
  have hshift := Periods.integral_box_translate_of_periodic h₁ h₂ (fun h => Avg.integrand C k φ (p, h)) hG hp₁ hp₂ c
  have hpt : ∀ h, C.turn (-c) (Avg.integrand C k φ (C.move c p, h)) = phaseOf k c • Avg.integrand C k φ (p, c + h) := fun h => by
    rw [Avg.integrand, C.turn_smul, Avg.integrand, smul_smul, phaseOf_add, map_mul, ← mul_assoc, mul_comm (phaseOf k c), Avg.conj_phaseOf_mul, one_mul,
      ← Avg.seen_seen]
    rfl
  rw [Domain.seen, boxField, ← Avg.turnL_apply, ContinuousLinearMap.map_smul_of_tower,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_integrand (C := C) (k := k) hφ (C.move c p))]
  simp only [Avg.turnL_apply, hpt]
  rw [integral_smul, boxField, smul_comm]
  congr 2

/-- The component of a periodic test field is a field with one wavevector. -/
theorem isWaveField_boxField (hφ : ContDiff ℝ ∞ φ) (hdiv : ∀ p, ∑ j, gradientC φ p (j, j) = 0) (hwall : ∃ ρ < 1, ∀ p, ρ ≤ C.height p → φ p = 0)
    (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hper : SeenPeriodic C P₁ P₂ φ) (hk₁ : phaseOf k (P₁, 0) = 1) (hk₂ : phaseOf k (0, P₂) = 1) :
    IsWaveField C k (boxField C k P₁ P₂ φ) where
  smooth := contDiff_boxField hφ
  wavevector := hasWavevector_iff.2 (seen_boxField hφ h₁ h₂ hper hk₁ hk₂)
  divergence_eq_zero p := by
    have hc : ∀ j, Continuous fun h : ℝ × ℝ => conj (phaseOf k h) * C.seenMat h (gradientC φ) p (j, j) := fun j => by
      have hg : ContDiff ℝ ∞ fun q : Point × (ℝ × ℝ) => Avg.integrand C k φ q j := (contDiff_piLp 2).1 (Avg.contDiff_integrand hφ) j
      have h4 : (fun h : ℝ × ℝ => conj (phaseOf k h) * C.seenMat h (gradientC φ) p (j, j)) = fun h : ℝ × ℝ =>
          (fderiv ℝ (fun q : Point × (ℝ × ℝ) => Avg.integrand C k φ q j) (p, h)) (axis j, 0) := by
        funext h
        have h₃ := HasFDerivAt.comp (g := fun q : Point × (ℝ × ℝ) => Avg.integrand C k φ q j) (f := fun q => (q, h)) p
          (hg.differentiable (by simp) (p, h)).hasFDerivAt (hasFDerivAt_prodMk_left p h)
        have h₄ : DifferentiableAt ℝ (fun q => C.seen h φ q j) p :=
          (((contDiff_piLp 2).1 (contDiff_seen (C := C) (h := h) hφ) j).differentiable (by simp)) p
        have h₅ := congrArg (fun T : Point →L[ℝ] ℂ => T (axis j)) h₃.fderiv
        rw [← gradientC_seen hφ]
        refine Eq.trans ?_ h₅
        change _ = fderiv ℝ (fun q => conj (phaseOf k h) * C.seen h φ q j) p (axis j)
        rw [fderiv_const_mul h₄]
        rfl
      rw [h4]
      exact ((hg.continuous_fderiv (by simp)).comp (by fun_prop : Continuous fun h : ℝ × ℝ => (p, h))).clm_apply continuous_const
    simp only [gradientC_boxField_apply hφ]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ => Avg.integrable_of_compact (hc j) (isCompact_frame P₁ P₂) (ae_mem_box P₁ P₂)]
    simp only [← Finset.mul_sum, Domain.seenMat, Avg.trace_turnMat, hdiv, mul_zero, integral_zero]
  zero_near_walls := by
    obtain ⟨ρ, hρ, hz⟩ := hwall
    refine ⟨ρ, hρ, fun p hp => ?_⟩
    have h₀ : ∀ h, C.seen h φ p = 0 := fun h => by
      rw [Domain.seen, hz _ (by rwa [C.height_move]), Avg.turn_zero]
    simp only [boxField, Avg.integrand, h₀, smul_zero, integral_zero]

end ShearStability.BoxAvg
