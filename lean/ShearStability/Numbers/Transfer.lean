-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Frame
public import ShearStability.Numbers.ShiftSum
public import ShearStability.Numbers.RollField
public import ShearStability.Concrete.Solutions

/-!
# From inequalities for test fields to global stability of plane Couette flow

The mean flow `G e_x` and the two rolls with the profile `S` are test fields. All terms of `stable_of_numbers` are mean values over the box, and they are continuous on `V`,
where the test fields are dense.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval ContDiff

namespace ShearStability.Cert

/-! ## The fields -/

/-- A mean flow in the direction of the stream. -/
noncomputable def shiftField (G : ℝ → ℝ) (p : Point) : Vec := WithLp.toLp 2 ![G p.2.1, 0, 0]

/-- The roll with the profile `S`, moved by the phase `t`. The function `S₁` is the derivative of `S`. -/
noncomputable def rollAt (β : ℝ) (S S₁ : ℝ → ℝ) (t : ℝ) (p : Point) : Vec :=
  WithLp.toLp 2 ![0, S p.2.1 * Real.cos (β * p.2.2 - t), -(S₁ p.2.1 / β) * Real.sin (β * p.2.2 - t)]

/-- A smooth profile, zero near the walls, with its derivatives. -/
structure Profile (S S₁ S₂ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ S
  d₁ : ∀ y, HasDerivAt S (S₁ y) y
  d₂ : ∀ y, HasDerivAt S₁ (S₂ y) y
  zero : ∃ ρ < 1, ∀ y : ℝ, ρ ≤ |y| → S y = 0

namespace Profile

variable {S S₁ S₂ : ℝ → ℝ} (H : Profile S S₁ S₂)

include H

theorem smooth₁ : ContDiff ℝ ∞ S₁ := by
  have h : deriv S = S₁ := funext fun y => (H.d₁ y).deriv
  rw [← h]
  exact (contDiff_infty_iff_deriv.1 H.smooth).2

theorem smooth₂ : ContDiff ℝ ∞ S₂ := by
  have h : deriv S₁ = S₂ := funext fun y => (H.d₂ y).deriv
  rw [← h]
  exact (contDiff_infty_iff_deriv.1 H.smooth₁).2

theorem zero₁ : ∃ ρ < 1, ∀ y : ℝ, ρ ≤ |y| → S y = 0 ∧ S₁ y = 0 := by
  obtain ⟨ρ, hρ, h⟩ := H.zero
  refine ⟨(ρ + 1) / 2, by linarith, fun y hy => ⟨h y (by linarith), ?_⟩⟩
  have hy' : ρ < |y| := by linarith
  have hev : S =ᶠ[nhds y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy'] with x hx
    exact h x (le_of_lt hx)
  rw [← (H.d₁ y).deriv, hev.deriv_eq, deriv_const]

theorem isTestField_shift (P₁ P₂ : ℝ) : IsTestField (.channel P₁ P₂) (shiftField S) where
  smooth := by
    have hy : ContDiff ℝ ∞ fun p : Point => p.2.1 := by fun_prop
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact H.smooth.comp hy
    · exact contDiff_const
    · exact contDiff_const
  repeats := ⟨fun p => by simp [shiftField], fun p => by simp [shiftField]⟩
  divergence_eq_zero p := by
    have h0 : gradient (shiftField S) p (0, 0) = 0 := by
      have := Roll.partialD_mul_split (f := S) (g := fun _ => 1) (p := p) (H.d₁ _) (hasDerivAt_const _ _) 0
      simp only [mul_one, axis] at this
      exact this.trans (by simp)
    have h1 : gradient (shiftField S) p (1, 1) = 0 := by change partialD 1 (fun _ => (0 : ℝ)) p = 0; simp [partialD]
    have h2 : gradient (shiftField S) p (2, 2) = 0 := by change partialD 2 (fun _ => (0 : ℝ)) p = 0; simp [partialD]
    rw [divergence_eq_sum_gradient, Fin.sum_univ_three, h0, h1, h2]
    ring
  zero_near_walls := by
    obtain ⟨ρ, hρ, h⟩ := H.zero
    refine ⟨ρ, hρ, fun p hp => ?_⟩
    ext i
    fin_cases i <;> simp [shiftField, h _ hp]

theorem gradient_shift (p : Point) (j i : Fin 3) : gradient (shiftField S) p (j, i) = if j = 1 ∧ i = 0 then S₁ p.2.1 else 0 := by
  fin_cases i
  · have := Roll.partialD_mul_split (f := S) (g := fun _ => 1) (p := p) (H.d₁ _) (hasDerivAt_const _ _) j
    simp only [mul_one, axis] at this
    refine this.trans ?_
    fin_cases j <;> simp
  · change partialD j (fun _ => (0 : ℝ)) p = _
    simp [partialD]
  · change partialD j (fun _ => (0 : ℝ)) p = _
    simp [partialD]

omit H in
private theorem hasDerivAt_cos_phase (β t z : ℝ) : HasDerivAt (fun z => Real.cos (β * z - t)) (-(β * Real.sin (β * z - t))) z := by
  have h := (((hasDerivAt_id z).const_mul β).sub_const t).cos
  simp only [id, mul_one] at h
  exact h.congr_deriv (by ring)

omit H in
private theorem hasDerivAt_sin_phase (β t z : ℝ) : HasDerivAt (fun z => Real.sin (β * z - t)) (β * Real.cos (β * z - t)) z := by
  have h := (((hasDerivAt_id z).const_mul β).sub_const t).sin
  simp only [id, mul_one] at h
  exact h.congr_deriv (by ring)

theorem gradient_roll₀ (β t : ℝ) (p : Point) (j : Fin 3) : gradient (rollAt β S S₁ t) p (j, 0) = 0 := by
  change partialD j (fun _ => (0 : ℝ)) p = 0
  simp [partialD]

theorem gradient_roll₁ (β t : ℝ) (p : Point) (j : Fin 3) : gradient (rollAt β S S₁ t) p (j, 1) =
    (axis j).2.1 * (S₁ p.2.1 * Real.cos (β * p.2.2 - t)) + (axis j).2.2 * (S p.2.1 * -(β * Real.sin (β * p.2.2 - t))) :=
  Roll.partialD_mul_split (H.d₁ _) (hasDerivAt_cos_phase β t _) j

theorem gradient_roll₂ (β t : ℝ) (p : Point) (j : Fin 3) : gradient (rollAt β S S₁ t) p (j, 2) =
    (axis j).2.1 * (-(S₂ p.2.1 / β) * Real.sin (β * p.2.2 - t)) + (axis j).2.2 * (-(S₁ p.2.1 / β) * (β * Real.cos (β * p.2.2 - t))) :=
  Roll.partialD_mul_split (f := fun y => -(S₁ y / β)) ((H.d₂ _).div_const β).neg (hasDerivAt_sin_phase β t _) j

theorem isTestField_roll {β P₁ P₂ : ℝ} (hβ : β ≠ 0) (h : β * P₂ = 2 * Real.pi) (t : ℝ) : IsTestField (.channel P₁ P₂) (rollAt β S S₁ t) where
  smooth := by
    have hy : ContDiff ℝ ∞ fun p : Point => p.2.1 := by fun_prop
    have hV := H.smooth.comp hy
    have hV₁ := H.smooth₁.comp hy
    have hc : ContDiff ℝ ∞ fun p : Point => Real.cos (β * p.2.2 - t) := by fun_prop
    have hs : ContDiff ℝ ∞ fun p : Point => Real.sin (β * p.2.2 - t) := by fun_prop
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_const
    · exact hV.mul hc
    · exact (hV₁.div_const β).neg.mul hs
  repeats := by
    refine ⟨fun p => by simp [rollAt], fun p => ?_⟩
    have hz : β * (p.2.2 + P₂) - t = β * p.2.2 - t + 2 * Real.pi := by rw [mul_add, h]; ring
    simp [rollAt, hz]
  divergence_eq_zero p := by
    have h₀ := gradient_roll₀ (S := S) (S₁ := S₁) H β t p 0
    have h₁ := H.gradient_roll₁ β t p 1
    have h₂ := H.gradient_roll₂ β t p 2
    rw [divergence_eq_sum_gradient, Fin.sum_univ_three, h₀, h₁, h₂]
    simp only [axis]
    simp
    field_simp
    ring
  zero_near_walls := by
    obtain ⟨ρ, hρ, hzero⟩ := H.zero₁
    refine ⟨ρ, hρ, fun p hp => ?_⟩
    ext i
    fin_cases i <;> simp [rollAt, (hzero _ hp).1, (hzero _ hp).2]

end Profile

/-! ## Pairs and mean values -/

variable {P₁ P₂ : ℝ}

/-- An integral over the box is the mean value times the periods. -/
theorem integral_box_eq (h₁ : 0 < P₁) (h₂ : 0 < P₂) (f : Point → ℝ) : ∫ p, f p ∂(Domain.channel P₁ P₂).boxMeasure = P₁ * P₂ * meanBox P₁ P₂ f := by
  rw [meanBox, Domain.boxMeasure, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

variable {D : Domain}

theorem inner_vec_eq {f g : L2Vec D} {φ ψ : Point → Vec} (hf : f =ᵐ[D.boxMeasure] φ) (hg : g =ᵐ[D.boxMeasure] ψ) :
    inner ℝ f g = ∫ p, (φ p 0 * ψ p 0 + φ p 1 * ψ p 1 + φ p 2 * ψ p 2) ∂D.boxMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with p h1 h2
  rw [h1, h2, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem inner_mat_eq {f g : L2Mat D} {φ ψ : Point → Mat} (hf : f =ᵐ[D.boxMeasure] φ) (hg : g =ᵐ[D.boxMeasure] ψ) :
    inner ℝ f g = ∫ p, (∑ ji, φ p ji * ψ p ji) ∂D.boxMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with p h1 h2
  rw [h1, h2, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun ji _ => by simp only [RCLike.inner_apply, conj_trivial]; ring

/-! ## The terms of the frame for a test field -/

section Terms

variable (h₁ : 0 < P₁) (h₂ : 0 < P₂) {u : Point → Vec} (hu : IsTestField (.channel P₁ P₂) u)
  {w : Pair (.channel P₁ P₂)} (hw₁ : w.fst =ᵐ[(Domain.channel P₁ P₂).boxMeasure] u) (hw₂ : w.snd =ᵐ[(Domain.channel P₁ P₂).boxMeasure] gradient u)

include h₁ h₂ hw₁ in
theorem norm_fst_sq : ‖w.fst‖ ^ 2 = P₁ * P₂ * meanBox P₁ P₂ fun p => ‖u p‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec_eq hw₁ hw₁, integral_box_eq h₁ h₂]
  congr 2
  funext p
  rw [norm_sq_field]
  ring

include h₁ h₂ hw₂ in
theorem norm_snd_sq : ‖w.snd‖ ^ 2 = P₁ * P₂ * meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mat_eq hw₂ hw₂, integral_box_eq h₁ h₂]
  congr 2
  funext p
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun ji _ => by ring

include h₁ h₂ hw₁ in
theorem production_eq (q : ℝ) : (couette P₁ P₂ q).production w.fst = P₁ * P₂ * meanBox P₁ P₂ fun p => u p 0 * u p 1 := by
  rw [← integral_box_eq h₁ h₂]
  refine integral_congr_ae ?_
  filter_upwards [hw₁] with p hp
  refine (Roll.productionDensity_couette P₁ P₂ q (w.fst p) p).trans ?_
  rw [hp]

variable {S S₁ S₂ : ℝ → ℝ} (H : Profile S S₁ S₂)

theorem meanBox_combo (c s : ℝ) {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) :
    c * meanBox P₁ P₂ f + s * meanBox P₁ P₂ g = meanBox P₁ P₂ fun p => c * f p + s * g p := by
  have h1 : Continuous fun p => c * f p := continuous_const.mul hf
  have h2 : Continuous fun p => s * g p := continuous_const.mul hg
  rw [meanBox_add h1 h2, meanBox_const_mul, meanBox_const_mul]

theorem continuous_waveC {a b : ℝ → ℝ} {f g : Point → ℝ} (ha : Continuous a) (hb : Continuous b) (hf : Continuous f) (hg : Continuous g) (β : ℝ) :
    Continuous fun p : Point => a p.2.1 * f p * Real.cos (β * p.2.2) - b p.2.1 * g p * Real.sin (β * p.2.2) := by
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have cs : Continuous fun p : Point => Real.cos (β * p.2.2) := by fun_prop
  have sn : Continuous fun p : Point => Real.sin (β * p.2.2) := by fun_prop
  exact (((ha.comp hy).mul hf).mul cs).sub (((hb.comp hy).mul hg).mul sn)

theorem continuous_waveS {a b : ℝ → ℝ} {f g : Point → ℝ} (ha : Continuous a) (hb : Continuous b) (hf : Continuous f) (hg : Continuous g) (β : ℝ) :
    Continuous fun p : Point => a p.2.1 * f p * Real.sin (β * p.2.2) + b p.2.1 * g p * Real.cos (β * p.2.2) := by
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have cs : Continuous fun p : Point => Real.cos (β * p.2.2) := by fun_prop
  have sn : Continuous fun p : Point => Real.sin (β * p.2.2) := by fun_prop
  exact (((ha.comp hy).mul hf).mul sn).add (((hb.comp hy).mul hg).mul cs)

/-- The combination of the two mean values against the roll with the phase `t`. -/
theorem cos_combination (a b c t : ℝ) : a * Real.cos (c - t) - b * Real.sin (c - t) =
    Real.cos t * (a * Real.cos c - b * Real.sin c) + Real.sin t * (a * Real.sin c + b * Real.cos c) := by
  rw [Real.cos_sub, Real.sin_sub]; ring

include h₁ h₂ hu hw₁ H in
theorem inner_roll {φ : Pair (.channel P₁ P₂)} {t : ℝ} (hφ : φ.fst =ᵐ[(Domain.channel P₁ P₂).boxMeasure] rollAt (2 * Real.pi / P₂) S S₁ t) :
    inner ℝ w.fst φ.fst = P₁ * P₂ * (Real.cos t * projC P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u + Real.sin t * projS P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u) := by
  have k1 := continuous_cpt hu 1
  have k2 := continuous_cpt hu 2
  have c0 := H.smooth.continuous
  have c1 := H.smooth₁.continuous
  have a1 := continuous_waveC c0 (c1.div_const (2 * Real.pi / P₂)) k1 k2 (2 * Real.pi / P₂)
  have a2 := continuous_waveS c0 (c1.div_const (2 * Real.pi / P₂)) k1 k2 (2 * Real.pi / P₂)
  rw [inner_vec_eq hw₁ hφ, integral_box_eq h₁ h₂, projC, projS, meanBox_combo _ _ a1 a2]
  congr 2
  funext p
  rw [← cos_combination]
  simp only [rollAt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

include h₁ h₂ hu hw₂ H in
theorem inner_grad_roll {φ : Pair (.channel P₁ P₂)} {t : ℝ} (hφ : φ.snd =ᵐ[(Domain.channel P₁ P₂).boxMeasure] gradient (rollAt (2 * Real.pi / P₂) S S₁ t)) :
    inner ℝ w.snd φ.snd = P₁ * P₂ * (Real.cos t * gradC P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) S₁ (fun y => S₂ y / (2 * Real.pi / P₂)) u +
      Real.sin t * gradS P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) S₁ (fun y => S₂ y / (2 * Real.pi / P₂)) u) := by
  have k := fun j i => continuous_grad_cpt hu j i
  have k11 := k 1 1; have k12 := k 1 2; have k21 := k 2 1; have k22 := k 2 2
  have c0 := H.smooth.continuous
  have c1 := H.smooth₁.continuous
  have c2 := H.smooth₂.continuous
  have cZ := c1.div_const (2 * Real.pi / P₂)
  have cZ₁ := c2.div_const (2 * Real.pi / P₂)
  have a1 := continuous_waveC c1 cZ₁ k11 k12 (2 * Real.pi / P₂)
  have a2 := continuous_waveS c1 cZ₁ k11 k12 (2 * Real.pi / P₂)
  have a3 := continuous_waveC c0 cZ k21 k22 (2 * Real.pi / P₂)
  have a4 := continuous_waveS c0 cZ k21 k22 (2 * Real.pi / P₂)
  have hP : 2 * Real.pi / P₂ ≠ 0 := by positivity
  have e1 : gradC P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) S₁ (fun y => S₂ y / (2 * Real.pi / P₂)) u = 1 * meanBox P₁ P₂ _ + -(2 * Real.pi / P₂) * meanBox P₁ P₂ _ :=
    (by rw [gradC, projC, projS]; ring : _ = 1 * meanBox P₁ P₂ (fun p => S₁ p.2.1 * dField 1 u p 1 * Real.cos (2 * Real.pi / P₂ * p.2.2) -
      S₂ p.2.1 / (2 * Real.pi / P₂) * dField 1 u p 2 * Real.sin (2 * Real.pi / P₂ * p.2.2)) + -(2 * Real.pi / P₂) * meanBox P₁ P₂ (fun p => S p.2.1 * dField 2 u p 1 *
      Real.sin (2 * Real.pi / P₂ * p.2.2) + S₁ p.2.1 / (2 * Real.pi / P₂) * dField 2 u p 2 * Real.cos (2 * Real.pi / P₂ * p.2.2)))
  have e2 : gradS P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) S₁ (fun y => S₂ y / (2 * Real.pi / P₂)) u = 1 * meanBox P₁ P₂ _ + (2 * Real.pi / P₂) * meanBox P₁ P₂ _ :=
    (by rw [gradS, projC, projS]; ring : _ = 1 * meanBox P₁ P₂ (fun p => S₁ p.2.1 * dField 1 u p 1 * Real.sin (2 * Real.pi / P₂ * p.2.2) +
      S₂ p.2.1 / (2 * Real.pi / P₂) * dField 1 u p 2 * Real.cos (2 * Real.pi / P₂ * p.2.2)) + (2 * Real.pi / P₂) * meanBox P₁ P₂ (fun p => S p.2.1 * dField 2 u p 1 *
      Real.cos (2 * Real.pi / P₂ * p.2.2) - S₁ p.2.1 / (2 * Real.pi / P₂) * dField 2 u p 2 * Real.sin (2 * Real.pi / P₂ * p.2.2)))
  have b1 := (continuous_const (y := (1 : ℝ))).mul a1 |>.add ((continuous_const (y := -(2 * Real.pi / P₂))).mul a4)
  have b2 := (continuous_const (y := (1 : ℝ))).mul a2 |>.add ((continuous_const (y := (2 * Real.pi / P₂))).mul a3)
  rw [e1, e2, inner_mat_eq hw₂ hφ, integral_box_eq h₁ h₂]
  refine congrArg (P₁ * P₂ * ·) ?_
  refine Eq.trans ?_ (congrArg₂ (fun x y => Real.cos t * x + Real.sin t * y) (meanBox_combo (P₁ := P₁) (P₂ := P₂) 1 (-(2 * Real.pi / P₂)) a1 a4)
    (meanBox_combo (P₁ := P₁) (P₂ := P₂) 1 (2 * Real.pi / P₂) a2 a3)).symm
  refine Eq.trans ?_ (meanBox_combo (P₁ := P₁) (P₂ := P₂) (Real.cos t) (Real.sin t) b1 b2).symm
  congr 1
  funext p
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, H.gradient_roll₀, H.gradient_roll₁, H.gradient_roll₂, axis, Pi.add_apply, Pi.mul_apply, dField]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_sub, Real.sin_sub]
  field_simp
  ring

include h₁ h₂ hu hw₁ H in
theorem conv_roll (t : ℝ) : convection (.channel P₁ P₂) (rollAt (2 * Real.pi / P₂) S S₁ t) w.fst =
    P₁ * P₂ * (Real.cos t * couplingC P₁ P₂ S₁ (fun y => (2 * Real.pi / P₂ * S y + S₂ y / (2 * Real.pi / P₂)) / 2) u +
      Real.sin t * couplingS P₁ P₂ S₁ (fun y => (2 * Real.pi / P₂ * S y + S₂ y / (2 * Real.pi / P₂)) / 2) u) := by
  have k1 := continuous_cpt hu 1
  have k2 := continuous_cpt hu 2
  have c0 := H.smooth.continuous
  have c1 := H.smooth₁.continuous
  have c2 := H.smooth₂.continuous
  have hP : 2 * Real.pi / P₂ ≠ 0 := by positivity
  have cB : Continuous fun y => 2 * ((2 * Real.pi / P₂ * S y + S₂ y / (2 * Real.pi / P₂)) / 2) :=
    continuous_const.mul (((continuous_const.mul c0).add (c2.div_const _)).div_const 2)
  have a1 := continuous_waveC c1 cB ((k1.pow 2).sub (k2.pow 2)) (k1.mul k2) (2 * Real.pi / P₂)
  have a2 := continuous_waveS c1 cB ((k1.pow 2).sub (k2.pow 2)) (k1.mul k2) (2 * Real.pi / P₂)
  have e := meanBox_combo (P₁ := P₁) (P₂ := P₂) (Real.cos t) (Real.sin t) a1 a2
  refine Eq.trans ?_ (congrArg (P₁ * P₂ * ·) e).symm
  rw [← integral_box_eq h₁ h₂]
  refine integral_congr_ae ?_
  filter_upwards [hw₁] with p hp
  rw [← cos_combination, hp, ShearFlow.convectionDensity]
  simp only [Fin.sum_univ_three, H.gradient_roll₀, H.gradient_roll₁, H.gradient_roll₂, axis, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

include h₁ h₂ hw₁ H in
theorem conv_shift : convection (.channel P₁ P₂) (shiftField S) w.fst = P₁ * P₂ * meanBox P₁ P₂ fun p => S₁ p.2.1 * (u p 0 * u p 1) := by
  rw [← integral_box_eq h₁ h₂]
  refine integral_congr_ae ?_
  filter_upwards [hw₁] with p hp
  rw [hp, ShearFlow.convectionDensity]
  simp only [Fin.sum_univ_three, H.gradient_shift]
  simp
  ring

include h₁ h₂ hw₁ in
theorem inner_shift {φ : Pair (.channel P₁ P₂)} (hφ : φ.fst =ᵐ[(Domain.channel P₁ P₂).boxMeasure] shiftField S) :
    inner ℝ w.fst φ.fst = P₁ * P₂ * meanBox P₁ P₂ fun p => S p.2.1 * u p 0 := by
  rw [inner_vec_eq hw₁ hφ, integral_box_eq h₁ h₂]
  congr 2
  funext p
  simp [shiftField]
  ring

include h₁ h₂ hw₂ H in
theorem inner_grad_shift {φ : Pair (.channel P₁ P₂)} (hφ : φ.snd =ᵐ[(Domain.channel P₁ P₂).boxMeasure] gradient (shiftField S)) :
    inner ℝ w.snd φ.snd = P₁ * P₂ * meanBox P₁ P₂ fun p => S₁ p.2.1 * gradient u p (1, 0) := by
  rw [inner_mat_eq hw₂ hφ, integral_box_eq h₁ h₂]
  congr 2
  funext p
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, H.gradient_shift]
  simp
  ring

end Terms

end ShearStability.Cert
