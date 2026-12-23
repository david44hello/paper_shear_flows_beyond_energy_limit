-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.LocalMotion
public import ShearStability.Periods.Tilings

/-!
# Complex test fields of compact support, seen from a place, and as test fields of a domain with periods
-/

@[expose] public section

namespace ShearStability.LocalEq

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-- Complex test fields of compact support. -/
structure IsFreeTest (C : Domain) (ψ : Point → CVec) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  divergence_eq_zero : ∀ p, ∑ j, gradientC ψ p (j, j) = 0
  zero_near_walls : ∃ ρ < 1, ∀ p, ρ ≤ C.height p → ψ p = 0

theorem abs_le_height_channel {C : Domain} (hC : ¬ C.IsPipe) (p : Point) : C.height p = |p.2.1| := by
  cases C with
  | channel Lx Lz => rfl
  | infiniteChannel => rfl
  | pipe Lx => exact absurd trivial hC
  | infinitePipe => exact absurd trivial hC

theorem abs_le_height_pipe {C : Domain} (hC : C.IsPipe) (p : Point) : |p.2.1| ≤ C.height p ∧ |p.2.2| ≤ C.height p := by
  have h : ∀ y z : ℝ, |y| ≤ √(y ^ 2 + z ^ 2) ∧ |z| ≤ √(y ^ 2 + z ^ 2) := fun y z =>
    ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg z]), Real.abs_le_sqrt (by nlinarith [sq_nonneg y])⟩
  cases C with
  | channel Lx Lz => exact hC.elim
  | infiniteChannel => exact hC.elim
  | pipe Lx => exact h _ _
  | infinitePipe => exact h _ _

theorem isFreeTest_of_local {C : Domain} {L : ℝ} {φ : Point → CVec} (hφ : IsLocalTest C L φ) : IsFreeTest C φ := by
  refine ⟨hφ.smooth, ?_, hφ.divergence_eq_zero, hφ.zero_near_walls⟩
  obtain ⟨ρ, hρ, hwall⟩ := hφ.zero_near_walls
  obtain ⟨l, -, hends⟩ := hφ.zero_near_ends
  refine HasCompactSupport.intro (K := Icc (-l) l ×ˢ Icc (-1) 1 ×ˢ Icc (-(max l 1)) (max l 1))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) fun p hp => ?_
  by_contra hne
  have h₁ : |p.1| ≤ l := by
    by_contra h
    exact hne (hends p (Or.inl (not_le.1 h).le))
  have h₂ : C.height p < 1 := by
    by_contra h
    exact hne (hwall p (hρ.le.trans (not_lt.1 h)))
  refine hp ⟨abs_le.1 h₁, ?_⟩
  by_cases hC : C.IsPipe
  · obtain ⟨hy, hz⟩ := abs_le_height_pipe hC p
    exact ⟨abs_le.1 (hy.trans h₂.le), abs_le.1 ((hz.trans h₂.le).trans (le_max_right _ _))⟩
  · have h₃ : |p.2.2| ≤ l := by
      by_contra h
      exact hne (hends p (Or.inr ⟨hC, (not_le.1 h).le⟩))
    rw [abs_le_height_channel hC] at h₂
    exact ⟨abs_le.1 h₂.le, abs_le.1 (h₃.trans (le_max_left _ _))⟩

/-! ## The gradient of a complex field -/

theorem differentiable_componentC {ψ : Point → CVec} (hψ : ContDiff ℝ ∞ ψ) (i : Fin 3) : Differentiable ℝ fun x => ψ x i :=
  (((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hψ).differentiable (by simp)

theorem contDiff_of_components {ψ : Point → CVec} (h : ∀ i, ContDiff ℝ ∞ fun x => ψ x i) : ContDiff ℝ ∞ ψ :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℂ).symm.contDiff.comp (contDiff_pi.2 h)

theorem gradientC_congr {φ χ : Point → CVec} {p : Point} (h : φ =ᶠ[𝓝 p] χ) : gradientC φ p = gradientC χ p := by
  ext ⟨j, i⟩
  have hi : (fun x => φ x i) =ᶠ[𝓝 p] fun x => χ x i := h.mono fun x hx => by simp only [hx]
  simp only [gradientC, partialDC]
  rw [hi.fderiv_eq]

theorem gradientC_eq_zero {φ : Point → CVec} {p : Point} (h : ∀ᶠ q in 𝓝 p, φ q = 0) : gradientC φ p = 0 := by
  rw [gradientC_congr (χ := fun _ => 0) h]
  ext ⟨j, i⟩
  simp [gradientC, partialDC]

/-- A rotation of the cross-section as a linear map. -/
noncomputable def rotL (ϑ : ℝ) : Point →L[ℝ] Point :=
  LinearMap.toContinuousLinearMap
    { toFun := rotatePoint ϑ
      map_add' := fun p q => by
        ext <;> simp [rotatePoint] <;> ring
      map_smul' := fun c p => by
        ext <;> simp [rotatePoint] <;> ring }

theorem rotL_apply (ϑ : ℝ) (p : Point) : rotL ϑ p = rotatePoint ϑ p := rfl

theorem rotL_neg_axis (ϑ : ℝ) (j : Fin 3) : rotL (-ϑ) (axis j) = ∑ k, rotEntry ϑ j k • axis k := by
  rw [rotL_apply]
  fin_cases j <;> simp [rotatePoint, rotEntry, axis, Fin.sum_univ_three]

theorem gradientC_seen (C : Domain) {φ : Point → CVec} (hφ : ContDiff ℝ ∞ φ) (h : ℝ × ℝ) (q : Point) :
    gradientC (C.seen (-h) φ) q = C.turnMat h (gradientC φ (C.move (-h) q)) := by
  set ϑ := angle C h with hϑ
  have hN : ∀ x, C.move (-h) x = rotL (-ϑ) (x + lag C (-h)) := fun x => by rw [move_eq, angle_neg, rotL_apply]
  have hseen : ∀ i, (fun x => C.seen (-h) φ x i) = fun x => ∑ k, (rotEntry ϑ i k : ℂ) * φ (rotL (-ϑ) (x + lag C (-h))) k := fun i => by
    funext x
    rw [Domain.seen, neg_neg, turn_eq, rotateVec_apply, hN]
  have hinner : HasFDerivAt (fun x : Point => rotL (-ϑ) (x + lag C (-h))) (rotL (-ϑ)) q := by
    have h₁ := (rotL (-ϑ)).hasFDerivAt.comp q ((hasFDerivAt_id q).add_const (lag C (-h)))
    rw [ContinuousLinearMap.comp_id] at h₁
    exact h₁
  have hcomp : ∀ k, HasFDerivAt (fun x => φ (rotL (-ϑ) (x + lag C (-h))) k)
      ((fderiv ℝ (fun x => φ x k) (C.move (-h) q)).comp (rotL (-ϑ))) q := fun k => by
    have h₁ := (differentiable_componentC hφ k (C.move (-h) q)).hasFDerivAt
    rw [hN] at h₁ ⊢
    exact h₁.comp q hinner
  rw [turnMat_eq, ← hϑ]
  ext ⟨j, i⟩
  have hsum : HasFDerivAt (fun x => ∑ k, (rotEntry ϑ i k : ℂ) * φ (rotL (-ϑ) (x + lag C (-h))) k)
      (∑ k, (rotEntry ϑ i k : ℂ) • (fderiv ℝ (fun x => φ x k) (C.move (-h) q)).comp (rotL (-ϑ))) q :=
    HasFDerivAt.fun_sum fun k _ => (hcomp k).const_mul _
  change fderiv ℝ (fun x => C.seen (-h) φ x i) q (axis j)
    = ∑ k, ∑ m, ((rotEntry ϑ j k * rotEntry ϑ i m : ℝ) : ℂ) * gradientC φ (C.move (-h) q) (k, m)
  rw [hseen i, hsum.fderiv, ContinuousLinearMap.sum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, rotL_neg_axis, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, Complex.real_smul]
  change _ = _ * fderiv ℝ (fun x => φ x m) (C.move (-h) q) (axis k)
  push_cast
  ring

theorem IsFreeTest.seen {C : Domain} {φ : Point → CVec} (hφ : IsFreeTest C φ) (h : ℝ × ℝ) : IsFreeTest C (C.seen (-h) φ) where
  smooth := by
    have hmove : ContDiff ℝ ∞ (C.move (-h)) := by
      have hN : C.move (-h) = fun x => rotL (-angle C h) (x + lag C (-h)) := funext fun x => by
        rw [move_eq, angle_neg, rotL_apply]
      rw [hN]
      exact (rotL _).contDiff.comp (contDiff_id.add contDiff_const)
    refine contDiff_of_components fun i => ?_
    have hseen : (fun x => C.seen (-h) φ x i) = fun x => ∑ k, (rotEntry (angle C h) i k : ℂ) * φ (C.move (-h) x) k := by
      funext x
      rw [Domain.seen, neg_neg, turn_eq, rotateVec_apply]
    rw [hseen]
    exact ContDiff.sum fun k _ => contDiff_const.mul
      (((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).contDiff.comp (hφ.smooth.comp hmove))
  compact := by
    have h₁ : HasCompactSupport fun q => φ (C.move (-h) q) := hφ.compact.comp_homeomorph (moveHomeo C (-h))
    refine h₁.comp_left (g := C.turn (- -h)) ?_
    rw [turn_eq]
    ext i
    fin_cases i <;> simp [rotateVec]
  divergence_eq_zero := fun p => by
    rw [gradientC_seen C hφ.smooth, turnMat_eq, trace_rotateMat]
    exact hφ.divergence_eq_zero _
  zero_near_walls := by
    obtain ⟨ρ, hρ, hzero⟩ := hφ.zero_near_walls
    refine ⟨ρ, hρ, fun p hp => ?_⟩
    rw [Domain.seen, hzero _ (by rwa [height_move]), turn_eq]
    ext i
    fin_cases i <;> simp [rotateVec]

/-! ## The real and the imaginary part -/

/-- The real part of a complex field. -/
noncomputable def rePart (ψ : Point → CVec) (p : Point) : Vec := WithLp.toLp 2 fun i => (ψ p i).re

/-- The imaginary part of a complex field. -/
noncomputable def imPart (ψ : Point → CVec) (p : Point) : Vec := WithLp.toLp 2 fun i => (ψ p i).im

theorem gradient_rePart {ψ : Point → CVec} (hψ : ContDiff ℝ ∞ ψ) (p : Point) (ji : Fin 3 × Fin 3) :
    gradient (rePart ψ) p ji = (gradientC ψ p ji).re := by
  have h := Complex.reCLM.hasFDerivAt.comp p (differentiable_componentC hψ ji.2 p).hasFDerivAt
  change fderiv ℝ (fun x => (ψ x ji.2).re) p (axis ji.1) = _
  exact congrArg (fun A : Point →L[ℝ] ℝ => A (axis ji.1)) h.fderiv

theorem gradient_imPart {ψ : Point → CVec} (hψ : ContDiff ℝ ∞ ψ) (p : Point) (ji : Fin 3 × Fin 3) :
    gradient (imPart ψ) p ji = (gradientC ψ p ji).im := by
  have h := Complex.imCLM.hasFDerivAt.comp p (differentiable_componentC hψ ji.2 p).hasFDerivAt
  change fderiv ℝ (fun x => (ψ x ji.2).im) p (axis ji.1) = _
  exact congrArg (fun A : Point →L[ℝ] ℝ => A (axis ji.1)) h.fderiv

theorem contDiff_rePart {ψ : Point → CVec} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (rePart ψ) :=
  contDiff_euclidean.2 fun i =>
    Complex.reCLM.contDiff.comp (((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hψ)

theorem contDiff_imPart {ψ : Point → CVec} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (imPart ψ) :=
  contDiff_euclidean.2 fun i =>
    Complex.imCLM.contDiff.comp (((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hψ)

theorem rePart_eq_zero {ψ : Point → CVec} {p : Point} (h : ψ p = 0) : rePart ψ p = 0 := by
  ext i
  simp [rePart, h]

theorem imPart_eq_zero {ψ : Point → CVec} {p : Point} (h : ψ p = 0) : imPart ψ p = 0 := by
  ext i
  simp [imPart, h]

theorem hasCompactSupport_rePart {ψ : Point → CVec} (hc : HasCompactSupport ψ) : HasCompactSupport (rePart ψ) :=
  HasCompactSupport.intro hc fun _ hp => rePart_eq_zero (image_eq_zero_of_notMem_tsupport hp)

theorem hasCompactSupport_imPart {ψ : Point → CVec} (hc : HasCompactSupport ψ) : HasCompactSupport (imPart ψ) :=
  HasCompactSupport.intro hc fun _ hp => imPart_eq_zero (image_eq_zero_of_notMem_tsupport hp)

theorem height_eq {C D : Domain} (hk : D.IsPipe ↔ C.IsPipe) : C.height = D.height := by
  cases C <;> cases D <;> first | rfl | simp [Domain.IsPipe] at hk

theorem IsFreeTest.isTestField_re {C D : Domain} (hk : D.IsPipe ↔ C.IsPipe) {ψ : Point → CVec} (hψ : IsFreeTest C ψ) {ι : Type}
    {v : ι → Point} (T : Tiling D v) : IsTestField D (repeated v (rePart ψ)) := by
  refine isTestField_repeated T (contDiff_rePart hψ.smooth) (hasCompactSupport_rePart hψ.compact) (fun p => ?_) ?_
  · rw [divergence_eq_sum_gradient]
    simp only [gradient_rePart hψ.smooth, ← Complex.re_sum, hψ.divergence_eq_zero, Complex.zero_re]
  · obtain ⟨ρ, hρ, hzero⟩ := hψ.zero_near_walls
    exact ⟨ρ, hρ, fun p hp => rePart_eq_zero (hzero p (by rwa [height_eq hk]))⟩

theorem IsFreeTest.isTestField_im {C D : Domain} (hk : D.IsPipe ↔ C.IsPipe) {ψ : Point → CVec} (hψ : IsFreeTest C ψ) {ι : Type}
    {v : ι → Point} (T : Tiling D v) : IsTestField D (repeated v (imPart ψ)) := by
  refine isTestField_repeated T (contDiff_imPart hψ.smooth) (hasCompactSupport_imPart hψ.compact) (fun p => ?_) ?_
  · rw [divergence_eq_sum_gradient]
    simp only [gradient_imPart hψ.smooth, ← Complex.im_sum, hψ.divergence_eq_zero, Complex.zero_im]
  · obtain ⟨ρ, hρ, hzero⟩ := hψ.zero_near_walls
    exact ⟨ρ, hρ, fun p hp => imPart_eq_zero (hzero p (by rwa [height_eq hk]))⟩

/-- The integral over the box of the density `a · Φ + b : ∇Φ`. -/
noncomputable def boxTest (D : Domain) (a : Fin 3 → Point → ℝ) (b : Fin 3 × Fin 3 → Point → ℝ) (Φ : Point → Vec) : ℝ :=
  ∫ p, testDensity (fun i => a i p) (fun ji => b ji p) (Φ p) (gradient Φ p) ∂D.boxMeasure

/-- Unfolding for a complex test field. -/
theorem unfold_complex {D : Domain} {ι : Type} {v : ι → Point} (T : Tiling D v) {a : Fin 3 → Point → ℝ}
    {b : Fin 3 × Fin 3 → Point → ℝ} (ha : ∀ i, LocallyIntegrable (a i) D.boxMeasure)
    (hb : ∀ ji, LocallyIntegrable (b ji) D.boxMeasure) {ψ : Point → CVec} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ q in D.region, (∑ i, (a i (D.wrap q) : ℂ) * ψ q i + ∑ ji, (b ji (D.wrap q) : ℂ) * gradientC ψ q ji)
      = boxTest D a b (repeated v (rePart ψ)) + boxTest D a b (repeated v (imPart ψ)) * Complex.I := by
  obtain ⟨h₁, e₁⟩ := unfold_test T ha hb (contDiff_rePart hψ) (hasCompactSupport_rePart hc)
  obtain ⟨h₂, e₂⟩ := unfold_test T ha hb (contDiff_imPart hψ) (hasCompactSupport_imPart hc)
  have h₁' := Integrable.ofReal (𝕜 := ℂ) h₁
  have h₂' := (Integrable.ofReal (𝕜 := ℂ) h₂).mul_const Complex.I
  rw [boxTest, boxTest, ← e₁, ← e₂, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const]
  refine Eq.trans ?_ (integral_add h₁' h₂')
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [testDensity, gradient_rePart hψ, gradient_imPart hψ, rePart, imPart]
  apply Complex.ext <;> simp [Complex.re_sum, Complex.im_sum]

end ShearStability.LocalEq
