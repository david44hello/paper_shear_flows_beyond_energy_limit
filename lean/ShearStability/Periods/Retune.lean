-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.TestForms
public import ShearStability.Periods.WaveCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# From one wavevector to another

A field `ψ` with the wavevector `k` becomes a field with the wavevector `k₀` if it is multiplied by the phase `exp (i (k₀ - k) · X)` and if a
multiple of a fixed vector field `c` restores the divergence condition.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

namespace Retune

variable {C : Domain} {k k₀ : ℝ × ℝ} {c ψ : Point → CVec}

/-- The phase `exp (i (k₀ - k) · X)`. -/
noncomputable def phase (k₀ k : ℝ × ℝ) (p : Point) : ℂ :=
  Complex.exp (Complex.I * ((k₀.1 - k.1) * p.1 + (k₀.2 - k.2) * p.2.2 : ℝ))

/-- The component of the velocity that enters the divergence condition with the change of the wavevector. -/
noncomputable def divPart (k₀ k : ℝ × ℝ) (f : CVec) : ℂ := ((k.1 - k₀.1 : ℝ) : ℂ) * f 0 + ((k.2 - k₀.2 : ℝ) : ℂ) * f 2

/-- The field with the new wavevector. -/
noncomputable def retune (k₀ k : ℝ × ℝ) (c ψ : Point → CVec) (p : Point) : CVec := phase k₀ k p • (ψ p + divPart k₀ k (ψ p) • c p)

theorem norm_phase (p : Point) : ‖phase k₀ k p‖ = 1 := by
  rw [phase, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem contDiff_phase : ContDiff ℝ ∞ (phase k₀ k) := by
  refine ContDiff.cexp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_))
  exact (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd.snd)

theorem contDiff_retune (hc : ContDiff ℝ ∞ c) (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (retune k₀ k c ψ) := by
  have h : ∀ i, ContDiff ℝ ∞ fun p => ψ p i := fun i => (contDiff_piLp 2).1 hψ i
  exact contDiff_phase.smul (hψ.add (((contDiff_const.mul (h 0)).add (contDiff_const.mul (h 2))).smul hc))

theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point → E} (hf : Differentiable ℝ f) (p v : Point) :
    HasDerivAt (fun t : ℝ => f (p + t • v)) (fderiv ℝ f p v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (hf p).hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

/-- The derivative of the phase. -/
theorem fderiv_phase (p v : Point) :
    fderiv ℝ (phase k₀ k) p v = Complex.I * ((k₀.1 - k.1) * v.1 + (k₀.2 - k.2) * v.2.2 : ℝ) * phase k₀ k p := by
  have h1 := hasDerivAt_line ((contDiff_phase (k₀ := k₀) (k := k)).differentiable (by simp)) p v
  have h2 : (fun t : ℝ => phase k₀ k (p + t • v)) =
      fun t : ℝ => Complex.exp (Complex.I * (((k₀.1 - k.1) * v.1 + (k₀.2 - k.2) * v.2.2) * t : ℝ)) * phase k₀ k p := by
    funext t
    rw [phase, phase, ← Complex.exp_add]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast; ring
  rw [h2] at h1
  exact h1.unique ((hasDerivAt_phase _).mul_const _)

theorem fderiv_divPart (hψ : ContDiff ℝ ∞ ψ) (p v : Point) :
    HasDerivAt (fun t : ℝ => divPart k₀ k (ψ (p + t • v))) (divPart k₀ k (fderiv ℝ ψ p v)) 0 := by
  have h := hasDerivAt_line (hψ.differentiable (by simp)) p v
  have hi : ∀ i, HasDerivAt (fun t : ℝ => ψ (p + t • v) i) (fderiv ℝ ψ p v i) 0 := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  exact ((hi 0).const_mul _).add ((hi 2).const_mul _)

/-- The derivative of the new field. -/
theorem fderiv_retune (hc : ContDiff ℝ ∞ c) (hψ : ContDiff ℝ ∞ ψ) (p v : Point) :
    fderiv ℝ (retune k₀ k c ψ) p v =
      phase k₀ k p • (fderiv ℝ ψ p v + (divPart k₀ k (ψ p) • fderiv ℝ c p v + divPart k₀ k (fderiv ℝ ψ p v) • c p)) +
        (Complex.I * ((k₀.1 - k.1) * v.1 + (k₀.2 - k.2) * v.2.2 : ℝ) * phase k₀ k p) • (ψ p + divPart k₀ k (ψ p) • c p) := by
  have h0 := hasDerivAt_line ((contDiff_retune (k₀ := k₀) (k := k) hc hψ).differentiable (by simp)) p v
  have h1 := hasDerivAt_line (hψ.differentiable (by simp)) p v
  have h2 := hasDerivAt_line (hc.differentiable (by simp)) p v
  have h3 := hasDerivAt_line ((contDiff_phase (k₀ := k₀) (k := k)).differentiable (by simp)) p v
  have h4 := fderiv_divPart (k₀ := k₀) (k := k) hψ p v
  have h5 := h3.smul (h1.add (h4.smul h2))
  have h6 := h0.unique h5
  simp only [zero_smul, add_zero, Pi.add_apply, Pi.smul_apply'] at h6
  rw [h6, fderiv_phase]

/-! ## The new field has the new wavevector -/

theorem divPart_smul (z : ℂ) (f : CVec) : divPart k₀ k (z • f) = z * divPart k₀ k f := by
  simp only [divPart, PiLp.smul_apply, smul_eq_mul]; ring

theorem divPart_rotateVec (hk : k.2 = k₀.2) (ϑ : ℝ) (f : CVec) : divPart k₀ k (rotateVec ϑ f) = divPart k₀ k f := by
  simp [divPart, hk, rotateVec]

theorem hasWavevector_retune (hψ : C.HasWavevector k ψ) (hkp : C.IsPipe → k.2 = k₀.2) (h₀ : ∀ h p, c (p + (h, 0, 0)) = c p)
    (h₂ : ¬ C.IsPipe → ∀ h p, c (p + (0, 0, h)) = c p) (h₁ : C.IsPipe → ∀ ϑ p, c (rotatePoint ϑ p) = rotateVec ϑ (c p)) :
    C.HasWavevector k₀ (retune k₀ k c ψ) := by
  refine ⟨fun h p => ?_, fun hC h p => ?_, fun hC ϑ p => ?_⟩
  · have e : phase k₀ k (p + (h, 0, 0)) * Complex.exp (Complex.I * (k.1 * h : ℝ)) = Complex.exp (Complex.I * (k₀.1 * h : ℝ)) * phase k₀ k p := by
      rw [phase, phase, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [Prod.fst_add, Prod.snd_add]
      push_cast; ring
    rw [retune, retune, hψ.1 h p, h₀, divPart_smul, mul_smul, ← smul_add, smul_smul, e, smul_smul]
  · have e : phase k₀ k (p + (0, 0, h)) * Complex.exp (Complex.I * (k.2 * h : ℝ)) = Complex.exp (Complex.I * (k₀.2 * h : ℝ)) * phase k₀ k p := by
      rw [phase, phase, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [Prod.fst_add, Prod.snd_add]
      push_cast; ring
    rw [retune, retune, hψ.2.1 hC h p, h₂ hC, divPart_smul, mul_smul, ← smul_add, smul_smul, e, smul_smul]
  · have hk := hkp hC
    have e : phase k₀ k (rotatePoint ϑ p) = phase k₀ k p := by simp [phase, hk, rotatePoint]
    have hadd : ∀ f g : CVec, rotateVec ϑ (f + g) = rotateVec ϑ f + rotateVec ϑ g := fun f g => by
      rw [← rotateVecLin_apply, ← rotateVecLin_apply, ← rotateVecLin_apply, map_add]
    have hsmul : ∀ (z : ℂ) (f : CVec), rotateVec ϑ (z • f) = z • rotateVec ϑ f := fun z f => by
      ext i; fin_cases i <;> simp [rotateVec] <;> ring
    rw [retune, retune, hψ.2.2 hC ϑ p, h₁ hC, e, divPart_smul, divPart_rotateVec hk, hsmul, hadd, hsmul, mul_smul, ← smul_add, smul_smul, smul_smul,
      hk, mul_comm]

/-- The new field is divergence free if `c` balances the change of the wavevector. -/
theorem isWaveField_retune (hψ : IsWaveField C k ψ) (hkp : C.IsPipe → k.2 = k₀.2) (hc : ContDiff ℝ ∞ c)
    (h₀ : ∀ h p, c (p + (h, 0, 0)) = c p) (h₂ : ¬ C.IsPipe → ∀ h p, c (p + (0, 0, h)) = c p)
    (h₁ : C.IsPipe → ∀ ϑ p, c (rotatePoint ϑ p) = rotateVec ϑ (c p))
    (hdiv : ∀ p, ∑ j, (divPart k₀ k (ψ p) * fderiv ℝ c p (axis j) j + divPart k₀ k (fderiv ℝ ψ p (axis j)) * c p j) +
      Complex.I * (((k₀.1 - k.1 : ℝ) : ℂ) * c p 0 + ((k₀.2 - k.2 : ℝ) : ℂ) * c p 2) * divPart k₀ k (ψ p) = Complex.I * divPart k₀ k (ψ p)) :
    IsWaveField C k₀ (retune k₀ k c ψ) where
  smooth := contDiff_retune hc hψ.smooth
  wavevector := hasWavevector_retune hψ.wavevector hkp h₀ h₂ h₁
  zero_near_walls := by
    obtain ⟨ρ, hρ, h⟩ := hψ.zero_near_walls
    refine ⟨ρ, hρ, fun p hp => ?_⟩
    rw [retune, h p hp]
    simp [divPart]
  divergence_eq_zero p := by
    have hd : Differentiable ℝ (retune k₀ k c ψ) := (contDiff_retune hc hψ.smooth).differentiable (by simp)
    have h1 := hψ.divergence_row p
    have h2 := hdiv p
    simp only [gradientC_row hd, fderiv_retune hc hψ.smooth, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    have a0 : (axis 0).1 = 1 ∧ (axis 0).2.2 = 0 := by simp [axis]
    have a1 : (axis 1).1 = 0 ∧ (axis 1).2.2 = 0 := by simp [axis]
    have a2 : (axis 2).1 = 0 ∧ (axis 2).2.2 = 1 := by simp [axis]
    rw [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2]
    have h3 : Complex.I * (((k₀.1 - k.1 : ℝ) : ℂ) * ψ p 0 + ((k₀.2 - k.2 : ℝ) : ℂ) * ψ p 2) = - (Complex.I * divPart k₀ k (ψ p)) := by
      rw [divPart]; push_cast; ring
    push_cast at h2 h3 ⊢
    linear_combination (phase k₀ k p) * (h1 + h2 + h3)

/-! ## The new field is close to the old one -/

theorem norm_divPart_le (f : CVec) : ‖divPart k₀ k f‖ ≤ 2 * dist k k₀ * ‖f‖ := by
  have h1 : |k.1 - k₀.1| ≤ dist k k₀ := by rw [← Real.dist_eq]; exact le_max_left _ _
  have h2 : |k.2 - k₀.2| ≤ dist k k₀ := by rw [← Real.dist_eq]; exact le_max_right _ _
  have h3 : ‖f 0‖ ≤ ‖f‖ := PiLp.norm_apply_le f 0
  have h4 : ‖f 2‖ ≤ ‖f‖ := PiLp.norm_apply_le f 2
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h5 := mul_le_mul h1 h3 (norm_nonneg _) dist_nonneg
  have h6 := mul_le_mul h2 h4 (norm_nonneg _) dist_nonneg
  linarith

theorem abs_angle_le (v : Point) {B : ℝ} (h1 : |v.1| ≤ B) (h2 : |v.2.2| ≤ B) :
    |(k₀.1 - k.1) * v.1 + (k₀.2 - k.2) * v.2.2| ≤ 2 * B * dist k k₀ := by
  have h3 : |k₀.1 - k.1| ≤ dist k k₀ := by rw [abs_sub_comm, ← Real.dist_eq]; exact le_max_left _ _
  have h4 : |k₀.2 - k.2| ≤ dist k k₀ := by rw [abs_sub_comm, ← Real.dist_eq]; exact le_max_right _ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h5 := mul_le_mul h3 h1 (abs_nonneg _) dist_nonneg
  have h6 := mul_le_mul h4 h2 (abs_nonneg _) dist_nonneg
  linarith

theorem norm_phase_sub_one_le (p : Point) {B : ℝ} (h1 : |p.1| ≤ B) (h2 : |p.2.2| ≤ B) : ‖phase k₀ k p - 1‖ ≤ 2 * B * dist k k₀ := by
  refine le_trans ?_ (abs_angle_le (k := k) (k₀ := k₀) p h1 h2)
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (k₀.1 - k.1) * p.1 + (k₀.2 - k.2) * p.2.2)
  rwa [Real.norm_eq_abs] at h

theorem norm_retune_sub_le {B A : ℝ} (hB : 1 ≤ B) (hA : 0 ≤ A) {p : Point} (h1 : |p.1| ≤ B) (h2 : |p.2.2| ≤ B) (hcp : ‖c p‖ ≤ A) :
    ‖ψ p - retune k₀ k c ψ p‖ ≤ (2 * B + 2 * A) * dist k k₀ * ‖ψ p‖ := by
  have e : ψ p - retune k₀ k c ψ p = -((phase k₀ k p - 1) • ψ p) - phase k₀ k p • (divPart k₀ k (ψ p) • c p) := by
    rw [retune, smul_add, sub_smul, one_smul]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_smul, norm_smul, norm_smul, norm_phase, one_mul]
  have h3 := mul_le_mul_of_nonneg_right (norm_phase_sub_one_le (k := k) (k₀ := k₀) p h1 h2) (norm_nonneg (ψ p))
  have h4 := mul_le_mul (norm_divPart_le (k := k) (k₀ := k₀) (ψ p)) hcp (norm_nonneg _) (by positivity)
  linarith

theorem norm_fderiv_retune_sub_le (hc : ContDiff ℝ ∞ c) (hψ : ContDiff ℝ ∞ ψ) {B A : ℝ} (hB : 1 ≤ B) (hA : 0 ≤ A) {p : Point}
    (h1 : |p.1| ≤ B) (h2 : |p.2.2| ≤ B) (hcp : ‖c p‖ ≤ A) (j : Fin 3) (hcp' : ‖fderiv ℝ c p (axis j)‖ ≤ A) (hd : dist k k₀ ≤ 1) :
    ‖fderiv ℝ ψ p (axis j) - fderiv ℝ (retune k₀ k c ψ) p (axis j)‖ ≤
      (2 * B + 8 * A + 2) * dist k k₀ * (‖ψ p‖ + ‖fderiv ℝ ψ p (axis j)‖) := by
  set δ := dist k k₀ with hδ
  have hδ0 : 0 ≤ δ := dist_nonneg
  set g := fderiv ℝ ψ p (axis j) with hg
  have hax : |(axis j).1| ≤ 1 ∧ |(axis j).2.2| ≤ 1 := by fin_cases j <;> simp [axis]
  have e : g - fderiv ℝ (retune k₀ k c ψ) p (axis j) =
      -((phase k₀ k p - 1) • g) - phase k₀ k p • (divPart k₀ k (ψ p) • fderiv ℝ c p (axis j) + divPart k₀ k g • c p) -
        (Complex.I * ((k₀.1 - k.1) * (axis j).1 + (k₀.2 - k.2) * (axis j).2.2 : ℝ) * phase k₀ k p) • (ψ p + divPart k₀ k (ψ p) • c p) := by
    rw [fderiv_retune hc hψ, ← hg, sub_smul, one_smul, smul_add (phase k₀ k p) g]; abel
  rw [e]
  have b1 : ‖(phase k₀ k p - 1) • g‖ ≤ 2 * B * δ * ‖g‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_phase_sub_one_le p h1 h2) (norm_nonneg _)
  have b2 : ‖divPart k₀ k (ψ p) • fderiv ℝ c p (axis j)‖ ≤ 2 * δ * ‖ψ p‖ * A := by
    rw [norm_smul]
    exact mul_le_mul (norm_divPart_le _) hcp' (norm_nonneg _) (by positivity)
  have b3 : ‖divPart k₀ k g • c p‖ ≤ 2 * δ * ‖g‖ * A := by
    rw [norm_smul]
    exact mul_le_mul (norm_divPart_le _) hcp (norm_nonneg _) (by positivity)
  have b4 : ‖divPart k₀ k (ψ p) • c p‖ ≤ 2 * δ * ‖ψ p‖ * A := by
    rw [norm_smul]
    exact mul_le_mul (norm_divPart_le _) hcp (norm_nonneg _) (by positivity)
  have b5 : ‖phase k₀ k p • (divPart k₀ k (ψ p) • fderiv ℝ c p (axis j) + divPart k₀ k g • c p)‖ ≤ 2 * δ * ‖ψ p‖ * A + 2 * δ * ‖g‖ * A := by
    rw [norm_smul, norm_phase, one_mul]
    exact (norm_add_le _ _).trans (add_le_add b2 b3)
  have b6 : ‖(Complex.I * ((k₀.1 - k.1) * (axis j).1 + (k₀.2 - k.2) * (axis j).2.2 : ℝ) * phase k₀ k p) • (ψ p + divPart k₀ k (ψ p) • c p)‖ ≤
      2 * δ * (‖ψ p‖ + 2 * δ * ‖ψ p‖ * A) := by
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ?_ ((norm_add_le _ _).trans (add_le_add le_rfl b4)) (norm_nonneg _) (by positivity)
    simpa using abs_angle_le (k := k) (k₀ := k₀) (axis j) hax.1 hax.2
  have b7 := norm_sub_le (-((phase k₀ k p - 1) • g) - phase k₀ k p • (divPart k₀ k (ψ p) • fderiv ℝ c p (axis j) + divPart k₀ k g • c p))
    ((Complex.I * ((k₀.1 - k.1) * (axis j).1 + (k₀.2 - k.2) * (axis j).2.2 : ℝ) * phase k₀ k p) • (ψ p + divPart k₀ k (ψ p) • c p))
  have b8 := norm_sub_le (-((phase k₀ k p - 1) • g)) (phase k₀ k p • (divPart k₀ k (ψ p) • fderiv ℝ c p (axis j) + divPart k₀ k g • c p))
  rw [norm_neg] at b8
  have hx : 0 ≤ δ * ‖ψ p‖ := by positivity
  have hy : 0 ≤ δ * ‖g‖ := by positivity
  have hz : δ * (δ * ‖ψ p‖ * A) ≤ 1 * (δ * ‖ψ p‖ * A) := mul_le_mul_of_nonneg_right hd (by positivity)
  nlinarith [mul_nonneg hx hA, mul_nonneg hy hA, mul_nonneg hx (zero_le_one.trans hB)]

end Retune

/-- Pointwise closeness gives closeness in the window. -/
theorem norm_winOf_sub_le {C : Domain} {L : ℝ} {ψ ψ' : Point → CVec} (hψ : ContDiff ℝ ∞ ψ) (hψ' : ContDiff ℝ ∞ ψ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ p ∈ C.window L, ‖ψ p - ψ' p‖ ≤ ε * ‖ψ p‖)
    (h' : ∀ p ∈ C.window L, ‖gradientC ψ p - gradientC ψ' p‖ ≤ ε * (‖ψ p‖ + ‖gradientC ψ p‖)) :
    ‖winOf C L ψ (gradientC ψ) - winOf C L ψ' (gradientC ψ')‖ ≤ 2 * ε * ‖winOf C L ψ (gradientC ψ)‖ := by
  have hS : ∀ {φ : Point → CVec}, ContDiff ℝ ∞ φ → IsSquare (C.windowMeasure L) φ (gradientC φ) := fun hφ =>
    ⟨memLp_window_of_continuous C L hφ.continuous, memLp_window_of_continuous C L (wave_continuous_gradientC hφ)⟩
  have hmem : ∀ᵐ p ∂C.windowMeasure L, p ∈ C.window L := ae_restrict_mem (C.isOpen_window L).measurableSet
  have i1 : Integrable (fun p => ‖ψ p‖ ^ 2) (C.windowMeasure L) := (hS hψ).1.integrable_norm_pow (by norm_num)
  have i2 : Integrable (fun p => ‖gradientC ψ p‖ ^ 2) (C.windowMeasure L) := (hS hψ).2.integrable_norm_pow (by norm_num)
  have hsq := (hS hψ).sub (hS hψ')
  have i3 : Integrable (fun p => ‖(ψ - ψ') p‖ ^ 2) (C.windowMeasure L) := hsq.1.integrable_norm_pow (by norm_num)
  have i4 : Integrable (fun p => ‖(gradientC ψ - gradientC ψ') p‖ ^ 2) (C.windowMeasure L) := hsq.2.integrable_norm_pow (by norm_num)
  simp only [winOf_eq_pairOf]
  rw [← pairOf_sub (hS hψ) (hS hψ')]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_pair, norm_sq_pair, norm_sq_pairOf_fst hsq, norm_sq_pairOf_snd hsq, norm_sq_pairOf_fst (hS hψ), norm_sq_pairOf_snd (hS hψ)]
  have j1 : ∫ p, ‖(ψ - ψ') p‖ ^ 2 ∂C.windowMeasure L ≤ ∫ p, ε ^ 2 * ‖ψ p‖ ^ 2 ∂C.windowMeasure L := by
    refine integral_mono_ae i3 (i1.const_mul _) (hmem.mono fun p hp => ?_)
    have := pow_le_pow_left₀ (norm_nonneg _) (h p hp) 2
    rwa [mul_pow] at this
  have j2 : ∫ p, ‖(gradientC ψ - gradientC ψ') p‖ ^ 2 ∂C.windowMeasure L ≤
      ∫ p, (2 * ε ^ 2 * ‖ψ p‖ ^ 2 + 2 * ε ^ 2 * ‖gradientC ψ p‖ ^ 2) ∂C.windowMeasure L := by
    refine integral_mono_ae i4 ((i1.const_mul _).add (i2.const_mul _)) (hmem.mono fun p hp => ?_)
    have := pow_le_pow_left₀ (norm_nonneg _) (h' p hp) 2
    rw [mul_pow] at this
    refine this.trans ?_
    nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (‖ψ p‖ - ‖gradientC ψ p‖))]
  rw [integral_const_mul] at j1
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at j2
  have n1 : 0 ≤ ∫ p, ‖ψ p‖ ^ 2 ∂C.windowMeasure L := integral_nonneg fun p => by positivity
  have n2 : 0 ≤ ∫ p, ‖gradientC ψ p‖ ^ 2 ∂C.windowMeasure L := integral_nonneg fun p => by positivity
  nlinarith [mul_nonneg (sq_nonneg ε) n1, mul_nonneg (sq_nonneg ε) n2]

end ShearStability
