-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Wave
public import ShearStability.Concrete.WallLayer
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The motions of the flow region, and smooth fields seen from another place
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-! ## The rotation of the cross-section -/

/-- The rotation of points as a linear map. -/
noncomputable def rotL (ϑ : ℝ) : Point →L[ℝ] Point :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((Real.cos ϑ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        - Real.sin ϑ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((Real.sin ϑ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        + Real.cos ϑ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem rotL_apply (ϑ : ℝ) (p : Point) : rotL ϑ p = rotatePoint ϑ p := rfl

theorem rotateVec_apply (ϑ : ℝ) (f : CVec) (i : Fin 3) : rotateVec ϑ f i = ∑ j, (rotEntry ϑ i j : ℂ) * f j := by
  fin_cases i <;> simp [rotateVec, rotEntry, Fin.sum_univ_three] <;> ring

theorem rotEntry_neg (ϑ : ℝ) (i j : Fin 3) : rotEntry (-ϑ) i j = rotEntry ϑ j i := by
  fin_cases i <;> fin_cases j <;> simp [rotEntry]

theorem rotL_axis (ϑ : ℝ) (j : Fin 3) : rotL ϑ (axis j) = ∑ i, rotEntry ϑ i j • axis i := by
  fin_cases j <;> simp [rotL_apply, rotatePoint, axis, rotEntry, Fin.sum_univ_three]

theorem rotEntry_mul_transpose (ϑ : ℝ) (i j : Fin 3) : ∑ l, rotEntry ϑ i l * rotEntry ϑ j l = if i = j then 1 else 0 := by
  have h := Real.sin_sq_add_cos_sq ϑ
  fin_cases i <;> fin_cases j <;> simp [rotEntry, Fin.sum_univ_three] <;> nlinarith

theorem rotateVec_neg_rotateVec (ϑ : ℝ) (f : CVec) : rotateVec (-ϑ) (rotateVec ϑ f) = f := by
  have h : (Real.sin ϑ : ℂ) ^ 2 + (Real.cos ϑ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq ϑ
  ext i
  fin_cases i
  · simp [rotateVec]
  · simp only [rotateVec, Real.cos_neg, Real.sin_neg, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, Complex.ofReal_neg]
    linear_combination (f 1) * h
  · simp only [rotateVec, Real.cos_neg, Real.sin_neg, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, Complex.ofReal_neg]
    linear_combination (f 2) * h

theorem norm_rotateVec (ϑ : ℝ) (f : CVec) : ‖rotateVec ϑ f‖ = ‖f‖ := by
  have h := Real.sin_sq_add_cos_sq ϑ
  have key : ∀ a b : ℂ, ‖(Real.cos ϑ : ℂ) * a - Real.sin ϑ * b‖ ^ 2 + ‖(Real.sin ϑ : ℂ) * a + Real.cos ϑ * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    intro a b
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * h
  have h2 : ‖rotateVec ϑ f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    have := key (f 1) (f 2)
    simp only [rotateVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-! ## The motion -/

variable (C : Domain) (h : ℝ × ℝ)

/-- The linear part of the motion. -/
noncomputable def Domain.moveL : Domain → ℝ × ℝ → Point →L[ℝ] Point
  | .channel _ _, _ => ContinuousLinearMap.id ℝ _
  | .infiniteChannel, _ => ContinuousLinearMap.id ℝ _
  | .pipe _, h => rotL h.2
  | .infinitePipe, h => rotL h.2

/-- The constant part of the motion. -/
noncomputable def Domain.moveC : Domain → ℝ × ℝ → Point
  | .channel _ _, h => (h.1, 0, h.2)
  | .infiniteChannel, h => (h.1, 0, h.2)
  | .pipe _, h => (h.1, 0, 0)
  | .infinitePipe, h => (h.1, 0, 0)

theorem Domain.move_eq (p : Point) : C.move h p = C.moveL h p + C.moveC h := by
  cases C <;> simp [Domain.move, Domain.moveL, Domain.moveC, rotL_apply, rotatePoint]

/-- The entries of the rotation that belongs to the motion. -/
noncomputable def Domain.entry : Domain → ℝ × ℝ → Fin 3 → Fin 3 → ℝ
  | .channel _ _, _ => fun i j => if i = j then 1 else 0
  | .infiniteChannel, _ => fun i j => if i = j then 1 else 0
  | .pipe _, h => rotEntry h.2
  | .infinitePipe, h => rotEntry h.2

theorem Domain.entry_neg (i j : Fin 3) : C.entry (-h) i j = C.entry h j i := by
  cases C <;> simp [Domain.entry, rotEntry_neg, eq_comm]

theorem Domain.moveL_axis (j : Fin 3) : C.moveL h (axis j) = ∑ i, C.entry h i j • axis i := by
  cases C <;> simp [Domain.moveL, Domain.entry, rotL_axis]

theorem Domain.turn_apply (f : CVec) (i : Fin 3) : C.turn h f i = ∑ j, (C.entry h i j : ℂ) * f j := by
  cases C <;> simp [Domain.turn, Domain.entry, rotateVec_apply, apply_ite Complex.ofReal, ite_mul]

theorem Domain.turnMat_apply (G : CMat) (j i : Fin 3) :
    C.turnMat h G (j, i) = ∑ j', ∑ i', ((C.entry h j j' * C.entry h i i' : ℝ) : ℂ) * G (j', i') := by
  cases C <;> simp [Domain.turnMat, Domain.entry, apply_ite Complex.ofReal, ite_mul]

theorem Domain.entry_mul_transpose (i j : Fin 3) : ∑ l, C.entry h i l * C.entry h j l = if i = j then 1 else 0 := by
  cases C <;> simp [Domain.entry, rotEntry_mul_transpose]

theorem Domain.norm_turn (f : CVec) : ‖C.turn h f‖ = ‖f‖ := by
  cases C <;> simp [Domain.turn, norm_rotateVec]

theorem Domain.turn_neg_turn (f : CVec) : C.turn (-h) (C.turn h f) = f := by
  cases C <;> simp [Domain.turn, rotateVec_neg_rotateVec]

theorem Domain.turn_turn_neg (f : CVec) : C.turn h (C.turn (-h) f) = f := by
  simpa using C.turn_neg_turn (-h) f

theorem Domain.turn_smul (c : ℂ) (f : CVec) : C.turn h (c • f) = c • C.turn h f := by
  ext i
  simp only [Domain.turn_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Domain.turn_add (f g : CVec) : C.turn h (f + g) = C.turn h f + C.turn h g := by
  ext i
  simp only [Domain.turn_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem Domain.height_move (p : Point) : C.height (C.move h p) = C.height p := by
  have key : ∀ ϑ y z : ℝ, (Real.cos ϑ * y - Real.sin ϑ * z) ^ 2 + (Real.sin ϑ * y + Real.cos ϑ * z) ^ 2 = y ^ 2 + z ^ 2 := fun ϑ y z => by
    linear_combination (y ^ 2 + z ^ 2) * Real.sin_sq_add_cos_sq ϑ
  cases C <;> simp [Domain.move, Domain.height, rotatePoint, key]

theorem Domain.wallCoord_move (p : Point) : C.wallCoord (C.move h p) = C.wallCoord p := by
  have key : ∀ ϑ y z : ℝ, (Real.cos ϑ * y - Real.sin ϑ * z) ^ 2 + (Real.sin ϑ * y + Real.cos ϑ * z) ^ 2 = y ^ 2 + z ^ 2 := fun ϑ y z => by
    linear_combination (y ^ 2 + z ^ 2) * Real.sin_sq_add_cos_sq ϑ
  cases C <;> simp [Domain.move, Domain.wallCoord, rotatePoint, key]

/-- The rotation of a gradient preserves its norm. -/
theorem Domain.norm_turnMat (G : CMat) : ‖C.turnMat h G‖ = ‖G‖ := by
  let row : CMat → Fin 3 → CVec := fun M j => WithLp.toLp 2 fun i => M (j, i)
  let col : CMat → Fin 3 → CVec := fun M i => WithLp.toLp 2 fun j => M (j, i)
  have hrow : ∀ M : CMat, ‖M‖ ^ 2 = ∑ j, ‖row M j‖ ^ 2 := fun M => by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, row]
  have hcol : ∀ M : CMat, ‖M‖ ^ 2 = ∑ i, ‖col M i‖ ^ 2 := fun M => by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right, col]
  let N : CMat := WithLp.toLp 2 fun ji => ∑ i', (C.entry h ji.2 i' : ℂ) * G (ji.1, i')
  have h1 : ∀ j, row N j = C.turn h (row G j) := fun j => by
    ext i
    rw [Domain.turn_apply]
  have h2 : ∀ i, col (C.turnMat h G) i = C.turn h (col N i) := fun i => by
    ext j
    rw [Domain.turn_apply]
    change C.turnMat h G (j, i) = ∑ j', (C.entry h j j' : ℂ) * ∑ i', (C.entry h i i' : ℂ) * G (j', i')
    rw [Domain.turnMat_apply]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ => by push_cast; ring
  have h3 : ‖C.turnMat h G‖ ^ 2 = ‖G‖ ^ 2 := by
    rw [hcol, hrow G]
    simp only [h2, Domain.norm_turn]
    rw [← hcol N, hrow N]
    simp only [h1, Domain.norm_turn]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

theorem Domain.contDiff_move : ContDiff ℝ ∞ (C.move h) := by
  have : C.move h = fun p => C.moveL h p + C.moveC h := funext (C.move_eq h)
  rw [this]
  exact (C.moveL h).contDiff.add contDiff_const

theorem Domain.continuous_move : Continuous (C.move h) := (C.contDiff_move h).continuous

/-! ## Smooth fields seen from a place -/

variable {C h}

theorem seen_apply (φ : Point → CVec) (p : Point) (i : Fin 3) : C.seen h φ p i = ∑ j, (C.entry h j i : ℂ) * φ (C.move h p) j := by
  rw [Domain.seen, Domain.turn_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [Domain.entry_neg]

theorem contDiff_seen {φ : Point → CVec} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (C.seen h φ) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  simp only [seen_apply]
  exact ContDiff.sum fun j _ => contDiff_const.mul (((contDiff_piLp 2).1 hφ j).comp (C.contDiff_move h))

/-- The gradient of a field seen from a place is its gradient seen from this place. -/
theorem gradientC_seen {φ : Point → CVec} (hφ : ContDiff ℝ ∞ φ) (p : Point) : gradientC (C.seen h φ) p = C.seenMat h (gradientC φ) p := by
  ext ⟨j, i⟩
  have hd : ∀ i', DifferentiableAt ℝ (fun x => φ x i') (C.move h p) := fun i' => (((contDiff_piLp 2).1 hφ i').differentiable (by simp)) _
  have hm : HasFDerivAt (C.move h) (C.moveL h) p := by
    have h0 : C.move h = fun p => C.moveL h p + C.moveC h := funext (C.move_eq h)
    rw [h0]
    exact (C.moveL h).hasFDerivAt.add_const _
  have h1 : HasFDerivAt (fun x => C.seen h φ x i) (∑ i', (C.entry h i' i : ℂ) • (fderiv ℝ (fun x => φ x i') (C.move h p)).comp (C.moveL h)) p := by
    simp only [seen_apply]
    exact HasFDerivAt.fun_sum fun i' _ => ((hd i').hasFDerivAt.comp p hm).const_mul _
  change fderiv ℝ (fun x => C.seen h φ x i) p (axis j) = _
  rw [h1.fderiv, Domain.seenMat, Domain.turnMat_apply, ContinuousLinearMap.sum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, Domain.moveL_axis, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Domain.entry_neg, Domain.entry_neg, map_smul]
  change (C.entry h i' i : ℂ) • ((C.entry h j' j : ℝ) • gradientC φ (C.move h p) (j', i')) = _
  rw [smul_eq_mul, Complex.real_smul]
  push_cast
  ring

theorem phaseOf_ne_zero (k h : ℝ × ℝ) : phaseOf k h ≠ 0 := Complex.exp_ne_zero _

theorem norm_phaseOf (k h : ℝ × ℝ) : ‖phaseOf k h‖ = 1 := by
  rw [phaseOf, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem phaseOf_add (k h h' : ℝ × ℝ) : phaseOf k (h + h') = phaseOf k h * phaseOf k h' := by
  rw [phaseOf, phaseOf, phaseOf, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast; ring

/-- The wavevector property in terms of places. -/
theorem hasWavevector_iff {k : ℝ × ℝ} {φ : Point → CVec} : C.HasWavevector k φ ↔ ∀ h p, C.seen h φ p = phaseOf k h • φ p := by
  have e1 : ∀ x : ℝ, Complex.exp (Complex.I * (k.1 * x : ℝ)) = phaseOf k (x, 0) := fun x => by simp [phaseOf]
  have e2 : ∀ x : ℝ, Complex.exp (Complex.I * (k.2 * x : ℝ)) = phaseOf k (0, x) := fun x => by simp [phaseOf]
  have e3 : ∀ h : ℝ × ℝ, phaseOf k (h.1, 0) * phaseOf k (0, h.2) = phaseOf k h := fun h => by rw [← phaseOf_add]; simp
  have hchannel : (∀ h p, φ (p + (h, 0, 0)) = phaseOf k (h, 0) • φ p) → (∀ h p, φ (p + (0, 0, h)) = phaseOf k (0, h) • φ p) →
      ∀ (h : ℝ × ℝ) p, φ (p + (h.1, 0, h.2)) = phaseOf k h • φ p := fun h1 h2 h p => by
    have h3 : p + (h.1, 0, h.2) = (p + (0, 0, h.2)) + (h.1, 0, 0) := by ext <;> simp
    rw [h3, h1, h2, smul_smul, e3]
  have hpipe : (∀ h p, φ (p + (h, 0, 0)) = phaseOf k (h, 0) • φ p) → (∀ ϑ p, φ (rotatePoint ϑ p) = phaseOf k (0, ϑ) • rotateVec ϑ (φ p)) →
      ∀ (h : ℝ × ℝ) p, rotateVec (-h.2) (φ (rotatePoint h.2 (p + (h.1, 0, 0)))) = phaseOf k h • φ p := fun h1 h2 h p => by
    have hs : ∀ (c : ℂ) f, rotateVec (-h.2) (c • f) = c • rotateVec (-h.2) f := fun c f => (Domain.infinitePipe).turn_smul (-h) c f
    rw [h2, h1, hs, rotateVec_neg_rotateVec, smul_smul, mul_comm, e3]
  have z0 : ∀ p : Point, p + (0, 0, 0) = p := fun p => by ext <;> simp
  have r0 : ∀ p, rotatePoint 0 p = p := fun p => by simp [rotatePoint]
  have v0 : ∀ f, rotateVec 0 f = f := fun f => by ext i; fin_cases i <;> simp [rotateVec]
  have hv : ∀ (ϑ : ℝ) f, rotateVec ϑ (rotateVec (-ϑ) f) = f := fun ϑ f => by simpa using rotateVec_neg_rotateVec (-ϑ) f
  have hv' : ∀ (ϑ : ℝ) (c : ℂ) f, rotateVec ϑ (c • f) = c • rotateVec ϑ f := fun ϑ c f => (Domain.infinitePipe).turn_smul (0, ϑ) c f
  constructor
  · rintro ⟨h1, h2, h3⟩ h p
    simp only [e1, e2] at h1 h2 h3
    cases C
    · exact hchannel h1 (h2 id) h p
    · exact hpipe h1 (h3 trivial) h p
    · exact hchannel h1 (h2 id) h p
    · exact hpipe h1 (h3 trivial) h p
  · intro hs
    refine ⟨fun x p => ?_, fun hC x p => ?_, fun hC ϑ p => ?_⟩
    · rw [e1]
      have := hs (x, 0) p
      cases C <;> simpa [Domain.seen, Domain.turn, Domain.move, r0, v0] using this
    · rw [e2]
      have := hs (0, x) p
      cases C
      · simpa [Domain.seen, Domain.turn, Domain.move] using this
      · exact (hC trivial).elim
      · simpa [Domain.seen, Domain.turn, Domain.move] using this
      · exact (hC trivial).elim
    · rw [e2]
      have := hs (0, ϑ) p
      cases C
      · exact hC.elim
      · have h4 : rotateVec (-ϑ) (φ (rotatePoint ϑ p)) = phaseOf k (0, ϑ) • φ p := by simpa [Domain.seen, Domain.turn, Domain.move, z0] using this
        rw [← hv', ← h4, hv]
      · exact hC.elim
      · have h4 : rotateVec (-ϑ) (φ (rotatePoint ϑ p)) = phaseOf k (0, ϑ) • φ p := by simpa [Domain.seen, Domain.turn, Domain.move, z0] using this
        rw [← hv', ← h4, hv]

end ShearStability
