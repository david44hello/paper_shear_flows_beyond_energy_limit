-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.WaveMotion

/-!
# Smooth fields with one wavevector
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C : Domain} {k k' : ℝ × ℝ}

/-! ## The gradient of a complex field -/

theorem gradientC_apply {φ : Point → CVec} {p : Point} (hφ : DifferentiableAt ℝ φ p) (j i : Fin 3) :
    gradientC φ p (j, i) = fderiv ℝ φ p (axis j) i := by
  have h : HasFDerivAt (fun q => φ q i) (((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).comp (fderiv ℝ φ p)) p :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp p hφ.hasFDerivAt
  change fderiv ℝ (fun q => φ q i) p (axis j) = _
  rw [h.fderiv]
  rfl

theorem cmat_ext {G G' : CMat} (h : ∀ j i, G (j, i) = G' (j, i)) : G = G' := by
  ext ⟨j, i⟩
  exact h j i

theorem wave_gradientC_zero : gradientC 0 = 0 := by
  funext p
  refine cmat_ext fun j i => ?_
  rw [gradientC_apply (φ := 0) (differentiableAt_const (0 : CVec))]
  simp

theorem wave_gradientC_add {φ ψ : Point → CVec} (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ) :
    gradientC (φ + ψ) = gradientC φ + gradientC ψ := by
  funext p
  refine cmat_ext fun j i => ?_
  rw [gradientC_apply ((hφ p).add (hψ p)), fderiv_add (hφ p) (hψ p), Pi.add_apply, PiLp.add_apply, gradientC_apply (hφ p),
    gradientC_apply (hψ p)]
  rfl

theorem wave_gradientC_smul {φ : Point → CVec} (hφ : Differentiable ℝ φ) (c : ℂ) : gradientC (c • φ) = c • gradientC φ := by
  funext p
  refine cmat_ext fun j i => ?_
  rw [gradientC_apply ((hφ p).const_smul c), fderiv_const_smul (hφ p), Pi.smul_apply, PiLp.smul_apply, gradientC_apply (hφ p)]
  rfl

theorem wave_continuous_gradientC {φ : Point → CVec} (hφ : ContDiff ℝ ∞ φ) : Continuous (gradientC φ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ji => ?_)
  have h : (fun p => partialDC ji.1 (fun x => φ x ji.2) p) = fun p => fderiv ℝ φ p (axis ji.1) ji.2 := by
    funext p
    exact gradientC_apply (hφ.differentiable (by simp) p) ji.1 ji.2
  rw [h]
  have h₁ : Continuous fun p => fderiv ℝ φ p (axis ji.1) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  fun_prop

theorem gradientC_eq_zero_of_eventuallyEq {φ : Point → CVec} {p : Point} (h : φ =ᶠ[𝓝 p] 0) : gradientC φ p = 0 := by
  refine cmat_ext fun j i => ?_
  have hd : DifferentiableAt ℝ φ p := (differentiableAt_const (0 : CVec)).congr_of_eventuallyEq h
  rw [gradientC_apply hd, h.fderiv_eq]
  simp

/-! ## Conjugate fields -/

/-- The complex conjugate velocity, as a real linear map. -/
noncomputable def conjVec : CVec →L[ℝ] CVec :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℂ).symm : (Fin 3 → ℂ) →L[ℝ] CVec).comp
    ((ContinuousLinearMap.pi fun i => (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i)).comp
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℂ) : CVec →L[ℝ] (Fin 3 → ℂ)))

theorem conjVec_apply (f : CVec) : conjVec f = WithLp.toLp 2 fun i => (starRingEnd ℂ) (f i) := rfl

theorem gradientC_conjVec {φ : Point → CVec} (hφ : Differentiable ℝ φ) (p : Point) (j i : Fin 3) :
    gradientC (fun p => conjVec (φ p)) p (j, i) = (starRingEnd ℂ) (gradientC φ p (j, i)) := by
  have h : HasFDerivAt (fun q => conjVec (φ q)) (conjVec.comp (fderiv ℝ φ p)) p := conjVec.hasFDerivAt.comp p (hφ p).hasFDerivAt
  rw [gradientC_apply h.differentiableAt, h.fderiv, gradientC_apply (hφ p)]
  rfl

theorem conjVec_smul (c : ℂ) (f : CVec) : conjVec (c • f) = (starRingEnd ℂ) c • conjVec f := by
  ext i
  simp [conjVec_apply]

theorem conjVec_rotateVec (ϑ : ℝ) (f : CVec) : conjVec (rotateVec ϑ f) = rotateVec ϑ (conjVec f) := by
  ext i
  rw [wave_rotateVec_apply]
  change (starRingEnd ℂ) (rotateVec ϑ f i) = ∑ m, (rotEntry ϑ i m : ℂ) * (starRingEnd ℂ) (f m)
  rw [wave_rotateVec_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_mul, Complex.conj_ofReal]

theorem conj_exp_phase (r : ℝ) : (starRingEnd ℂ) (Complex.exp (Complex.I * (r : ℝ))) = Complex.exp (Complex.I * ((-r : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring_nf

/-! ## The algebra of the fields with one wavevector -/

theorem isWaveField_zero (C : Domain) (k : ℝ × ℝ) : IsWaveField C k 0 where
  smooth := contDiff_const
  wavevector := by
    refine ⟨fun h p => ?_, fun _ h p => ?_, fun _ ϑ p => ?_⟩
    · simp
    · simp
    · refine cvec_ext ?_ ?_ ?_ <;> simp [wave_rotateVec_apply]
  divergence_eq_zero p := by simp [wave_gradientC_zero]
  zero_near_walls := ⟨0, one_pos, fun _ _ => rfl⟩

namespace IsWaveField

theorem differentiable {φ : Point → CVec} (hφ : IsWaveField C k φ) : Differentiable ℝ φ := hφ.smooth.differentiable (by simp)

theorem add_aux {φ ψ : Point → CVec} (hφ : IsWaveField C k φ) (hψ : IsWaveField C k ψ) : IsWaveField C k (φ + ψ) where
  smooth := hφ.smooth.add hψ.smooth
  wavevector := by
    refine ⟨fun h p => ?_, fun hC h p => ?_, fun hC ϑ p => ?_⟩
    · simp only [Pi.add_apply, hφ.wavevector.1, hψ.wavevector.1, smul_add]
    · simp only [Pi.add_apply, hφ.wavevector.2.1 hC, hψ.wavevector.2.1 hC, smul_add]
    · simp only [Pi.add_apply, hφ.wavevector.2.2 hC, hψ.wavevector.2.2 hC, smul_add, rotateVec_add]
  divergence_eq_zero p := by
    have h₁ := hφ.divergence_eq_zero p
    have h₂ := hψ.divergence_eq_zero p
    rw [wave_gradientC_add hφ.differentiable hψ.differentiable]
    simp only [Pi.add_apply, PiLp.add_apply, Finset.sum_add_distrib, h₁, h₂, add_zero]
  zero_near_walls := by
    obtain ⟨ρ, hρ, h⟩ := hφ.zero_near_walls
    obtain ⟨ρ', hρ', h'⟩ := hψ.zero_near_walls
    refine ⟨max ρ ρ', max_lt hρ hρ', fun p hp => ?_⟩
    rw [Pi.add_apply, h p ((le_max_left _ _).trans hp), h' p ((le_max_right _ _).trans hp), add_zero]

theorem smul_aux {φ : Point → CVec} (c : ℂ) (hφ : IsWaveField C k φ) : IsWaveField C k (c • φ) where
  smooth := hφ.smooth.const_smul c
  wavevector := by
    refine ⟨fun h p => ?_, fun hC h p => ?_, fun hC ϑ p => ?_⟩
    · simp only [Pi.smul_apply, hφ.wavevector.1, smul_comm c]
    · simp only [Pi.smul_apply, hφ.wavevector.2.1 hC, smul_comm c]
    · simp only [Pi.smul_apply, hφ.wavevector.2.2 hC, smul_comm c, rotateVec_smul]
  divergence_eq_zero p := by
    have h₁ := hφ.divergence_eq_zero p
    rw [wave_gradientC_smul hφ.differentiable]
    simp only [Pi.smul_apply, PiLp.smul_apply, ← Finset.smul_sum, h₁, smul_zero]
  zero_near_walls := by
    obtain ⟨ρ, hρ, h⟩ := hφ.zero_near_walls
    exact ⟨ρ, hρ, fun p hp => by rw [Pi.smul_apply, h p hp, smul_zero]⟩

theorem conj_aux {φ : Point → CVec} (hφ : IsWaveField C k φ) : IsWaveField C (-k) fun p => conjVec (φ p) where
  smooth := conjVec.contDiff.comp hφ.smooth
  wavevector := by
    refine ⟨fun h p => ?_, fun hC h p => ?_, fun hC ϑ p => ?_⟩
    · change conjVec _ = _ • conjVec _
      rw [hφ.wavevector.1, conjVec_smul, conj_exp_phase, Prod.fst_neg, neg_mul]
    · change conjVec _ = _ • conjVec _
      rw [hφ.wavevector.2.1 hC, conjVec_smul, conj_exp_phase, Prod.snd_neg, neg_mul]
    · change conjVec _ = _ • rotateVec ϑ (conjVec _)
      rw [hφ.wavevector.2.2 hC, conjVec_smul, conj_exp_phase, Prod.snd_neg, neg_mul, conjVec_rotateVec]
  divergence_eq_zero p := by
    have h₁ := congrArg (starRingEnd ℂ) (hφ.divergence_eq_zero p)
    simp only [gradientC_conjVec hφ.differentiable]
    rwa [map_sum, map_zero] at h₁
  zero_near_walls := by
    obtain ⟨ρ, hρ, h⟩ := hφ.zero_near_walls
    exact ⟨ρ, hρ, fun p hp => by rw [h p hp, map_zero]⟩

theorem sub_aux {φ ψ : Point → CVec} (hφ : IsWaveField C k φ) (hψ : IsWaveField C k ψ) : IsWaveField C k (φ - ψ) := by
  have h := hφ.add_aux (hψ.smul_aux (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at h

theorem gradientC_sub {φ ψ : Point → CVec} (hφ : IsWaveField C k φ) (hψ : IsWaveField C k ψ) :
    gradientC (φ - ψ) = gradientC φ - gradientC ψ := by
  have h := wave_gradientC_add hφ.differentiable (hψ.smul_aux (-1)).differentiable
  rwa [wave_gradientC_smul hψ.differentiable, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h

/-- The gradient vanishes at the walls and outside. -/
theorem gradientC_eq_zero {φ : Point → CVec} (hφ : IsWaveField C k φ) {p : Point} (hp : 1 ≤ C.height p) : gradientC φ p = 0 := by
  obtain ⟨ρ, hρ, h⟩ := hφ.zero_near_walls
  refine gradientC_eq_zero_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const C.continuous_height).mem_nhds (hρ.trans_le hp)] with q hq using h q (le_of_lt hq)

theorem eq_zero {φ : Point → CVec} (hφ : IsWaveField C k φ) {p : Point} (hp : 1 ≤ C.height p) : φ p = 0 := by
  obtain ⟨ρ, hρ, h⟩ := hφ.zero_near_walls
  exact h p (hρ.le.trans hp)

end IsWaveField

/-! ## A field seen from another place -/

/-- The linear part of `rotatePoint`. -/
noncomputable def rotateLin (ϑ : ℝ) : Point →L[ℝ] Point :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((LinearMap.toContinuousLinearMap (planeRotation ϑ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

theorem rotateLin_apply (ϑ : ℝ) (p : Point) : rotateLin ϑ p = rotatePoint ϑ p := by
  change (p.1, planeRotation ϑ p.2) = _
  rw [planeRotation_apply]
  rfl

theorem rotatePoint_axis (ϑ : ℝ) (j : Fin 3) : rotatePoint ϑ (axis j) = ∑ m, rotEntry (-ϑ) j m • axis m := by
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp [rotatePoint, axis, rotEntry]

/-- The rotation of velocities as a real linear map. -/
noncomputable def rotateVecLin (ϑ : ℝ) : CVec →L[ℝ] CVec :=
  LinearMap.toContinuousLinearMap
    { toFun := rotateVec ϑ
      map_add' := rotateVec_add ϑ
      map_smul' := fun c f => by
        have h := rotateVec_smul ϑ (c : ℂ) f
        rwa [Complex.coe_smul, Complex.coe_smul] at h }

theorem rotateVecLin_apply (ϑ : ℝ) (f : CVec) : rotateVecLin ϑ f = rotateVec ϑ f := rfl

/-- The chain rule for a field that a motion changes by a phase factor and a rotation. -/
theorem fderiv_of_rotate {ψ : Point → CVec} (hψ : Differentiable ℝ ψ) {ϑ : ℝ} {v : Point} {c : ℂ}
    (h : ∀ p, ψ (rotatePoint ϑ (p + v)) = c • rotateVec ϑ (ψ p)) (p a : Point) :
    fderiv ℝ ψ (rotatePoint ϑ (p + v)) (rotatePoint ϑ a) = c • rotateVec ϑ (fderiv ℝ ψ p a) := by
  have h₁ : HasFDerivAt (fun q => ψ (rotatePoint ϑ (q + v)))
      ((fderiv ℝ ψ (rotatePoint ϑ (p + v))).comp (rotateLin ϑ)) p := by
    have h₂ : HasFDerivAt (fun q => rotatePoint ϑ (q + v)) (rotateLin ϑ) p := by
      have h₃ := (rotateLin ϑ).hasFDerivAt.comp p ((hasFDerivAt_id (𝕜 := ℝ) p).add_const v)
      simp only [ContinuousLinearMap.comp_id] at h₃
      exact h₃.congr_of_eventuallyEq (.of_forall fun q => (rotateLin_apply ϑ (q + v)).symm)
    exact (hψ _).hasFDerivAt.comp p h₂
  have h₂ : HasFDerivAt (fun q => ψ (rotatePoint ϑ (q + v))) (c • (rotateVecLin ϑ).comp (fderiv ℝ ψ p)) p := by
    have h₃ := ((rotateVecLin ϑ).hasFDerivAt.comp p (hψ p).hasFDerivAt).const_smul c
    exact h₃.congr_of_eventuallyEq (.of_forall fun q => h q)
  have h₃ := congrArg (fun l => l a) (h₁.unique h₂)
  simpa [rotateLin_apply, rotateVecLin_apply] using h₃

theorem gradientC_of_rotate {ψ : Point → CVec} (hψ : Differentiable ℝ ψ) {ϑ : ℝ} {v : Point} {c : ℂ}
    (h : ∀ p, ψ (rotatePoint ϑ (p + v)) = c • rotateVec ϑ (ψ p)) (p : Point) :
    rotateMat (-ϑ) (gradientC ψ (rotatePoint ϑ (p + v))) = c • gradientC ψ p := by
  refine cmat_ext fun j i => ?_
  set q := rotatePoint ϑ (p + v) with hq
  have h₁ : ∑ m, (rotEntry (-ϑ) j m : ℂ) • fderiv ℝ ψ q (axis m) = c • rotateVec ϑ (fderiv ℝ ψ p (axis j)) := by
    rw [← fderiv_of_rotate hψ h p (axis j), rotatePoint_axis, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, Complex.coe_smul]
  have h₂ : rotateMat (-ϑ) (gradientC ψ q) (j, i) =
      rotateVec (-ϑ) (∑ m, (rotEntry (-ϑ) j m : ℂ) • fderiv ℝ ψ q (axis m)) i := by
    rw [rotateMat_apply, wave_rotateVec_apply]
    simp only [gradientC_apply (hψ q), WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  rw [h₂, h₁, rotateVec_smul, wave_rotateVec_neg_rotateVec, PiLp.smul_apply, PiLp.smul_apply, gradientC_apply (hψ p)]

theorem gradientC_of_shift {ψ : Point → CVec} (hψ : Differentiable ℝ ψ) {v : Point} {c : ℂ} (h : ∀ p, ψ (p + v) = c • ψ p)
    (p : Point) : gradientC ψ (p + v) = c • gradientC ψ p := by
  refine cmat_ext fun j i => ?_
  have h₁ : fderiv ℝ ψ (p + v) = c • fderiv ℝ ψ p := by
    rw [← fderiv_comp_add_right, ← fderiv_const_smul (hψ p)]
    congr 1
    funext q
    exact h q
  rw [gradientC_apply (hψ _), h₁, PiLp.smul_apply, gradientC_apply (hψ p)]
  rfl

theorem phaseOf_eq_mul (k h : ℝ × ℝ) :
    phaseOf k h = Complex.exp (Complex.I * (k.2 * h.2 : ℝ)) * Complex.exp (Complex.I * (k.1 * h.1 : ℝ)) := by
  rw [phaseOf, ← Complex.exp_add]
  push_cast
  ring_nf

theorem wave_norm_phaseOf (k h : ℝ × ℝ) : ‖phaseOf k h‖ = 1 := by
  rw [phaseOf, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

namespace IsWaveField

theorem shift_channel {ψ : Point → CVec} (hψ : IsWaveField C k ψ) (hC : ¬ C.IsPipe) (h : ℝ × ℝ) (p : Point) :
    ψ (p + (h.1, 0, h.2)) = phaseOf k h • ψ p := by
  have h₁ : p + (h.1, 0, h.2) = p + (h.1, 0, 0) + (0, 0, h.2) := by
    rw [add_assoc]
    simp
  rw [h₁, hψ.wavevector.2.1 hC, hψ.wavevector.1, smul_smul, phaseOf_eq_mul]

theorem shift_pipe {ψ : Point → CVec} (hψ : IsWaveField C k ψ) (hC : C.IsPipe) (h : ℝ × ℝ) (p : Point) :
    ψ (rotatePoint h.2 (p + (h.1, 0, 0))) = phaseOf k h • rotateVec h.2 (ψ p) := by
  rw [hψ.wavevector.2.2 hC, hψ.wavevector.1, rotateVec_smul, smul_smul, phaseOf_eq_mul]

theorem seen_eq_channel {ψ : Point → CVec} (hψ : IsWaveField C k ψ) (hC : ¬ C.IsPipe) (h : ℝ × ℝ) (p : Point) :
    ψ (p + (h.1, 0, h.2)) = phaseOf k h • ψ p ∧ gradientC ψ (p + (h.1, 0, h.2)) = phaseOf k h • gradientC ψ p :=
  ⟨hψ.shift_channel hC h p, gradientC_of_shift hψ.differentiable (hψ.shift_channel hC h) p⟩

theorem seen_eq_pipe {ψ : Point → CVec} (hψ : IsWaveField C k ψ) (hC : C.IsPipe) (h : ℝ × ℝ) (p : Point) :
    rotateVec (-h.2) (ψ (rotatePoint h.2 (p + (h.1, 0, 0)))) = phaseOf k h • ψ p ∧
      rotateMat (-h.2) (gradientC ψ (rotatePoint h.2 (p + (h.1, 0, 0)))) = phaseOf k h • gradientC ψ p := by
  refine ⟨?_, gradientC_of_rotate hψ.differentiable (hψ.shift_pipe hC h) p⟩
  rw [hψ.shift_pipe hC, rotateVec_smul, wave_rotateVec_neg_rotateVec]

theorem seen_eq_aux {ψ : Point → CVec} (hψ : IsWaveField C k ψ) (h : ℝ × ℝ) (p : Point) :
    C.seen h ψ p = phaseOf k h • ψ p ∧ C.seenMat h (gradientC ψ) p = phaseOf k h • gradientC ψ p := by
  cases C with
  | channel Lx Lz => exact hψ.seen_eq_channel (fun h => h) h p
  | infiniteChannel => exact hψ.seen_eq_channel (fun h => h) h p
  | pipe Lx => exact hψ.seen_eq_pipe trivial h p
  | infinitePipe => exact hψ.seen_eq_pipe trivial h p

end IsWaveField

end ShearStability
