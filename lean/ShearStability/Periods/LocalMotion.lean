-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Place
public import ShearStability.Concrete.BaseFlow
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The motions of the flow region

A motion is a rotation of the cross-section (by the angle zero in the channel) after a shift. It preserves the measure, the walls and the base
flow.
-/

@[expose] public section

namespace ShearStability.LocalEq

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-- The angle of a motion: zero in the channel. -/
noncomputable def angle : Domain → ℝ × ℝ → ℝ
  | .channel _ _, _ => 0
  | .infiniteChannel, _ => 0
  | .pipe _, h => h.2
  | .infinitePipe, h => h.2

/-- The shift of a motion. -/
noncomputable def lag : Domain → ℝ × ℝ → Point
  | .channel _ _, h => (h.1, 0, h.2)
  | .infiniteChannel, h => (h.1, 0, h.2)
  | .pipe _, h => (h.1, 0, 0)
  | .infinitePipe, h => (h.1, 0, 0)

/-- The rotation of gradients. -/
noncomputable def rotateMat (ϑ : ℝ) (G : CMat) : CMat :=
  WithLp.toLp 2 fun ji => ∑ j, ∑ i, (rotEntry ϑ ji.1 j * rotEntry ϑ ji.2 i : ℝ) * G (j, i)

theorem rotatePoint_zero (p : Point) : rotatePoint 0 p = p := by simp [rotatePoint]

theorem rotateVec_zero (f : CVec) : rotateVec 0 f = f := by
  ext i
  fin_cases i <;> simp [rotateVec]

theorem rotateMat_zero (G : CMat) : rotateMat 0 G = G := by
  ext ⟨j, i⟩
  fin_cases j <;> fin_cases i <;> simp [rotateMat, rotEntry, Fin.sum_univ_three]

theorem angle_neg (C : Domain) (h : ℝ × ℝ) : angle C (-h) = -angle C h := by
  cases C <;> simp [angle]

theorem move_eq (C : Domain) (h : ℝ × ℝ) (p : Point) : C.move h p = rotatePoint (angle C h) (p + lag C h) := by
  cases C <;> simp [angle, lag, Domain.move, rotatePoint_zero]

theorem turn_eq (C : Domain) (h : ℝ × ℝ) (f : CVec) : C.turn h f = rotateVec (angle C h) f := by
  cases C <;> simp [angle, Domain.turn, rotateVec_zero]

theorem turnMat_eq (C : Domain) (h : ℝ × ℝ) (G : CMat) : C.turnMat h G = rotateMat (angle C h) G := by
  cases C with
  | channel Lx Lz => exact (rotateMat_zero G).symm
  | infiniteChannel => exact (rotateMat_zero G).symm
  | pipe Lx => rfl
  | infinitePipe => rfl

theorem move_move_neg (C : Domain) (h : ℝ × ℝ) (p : Point) : C.move h (C.move (-h) p) = p := by
  have hs := Real.sin_sq_add_cos_sq h.2
  cases C with
  | channel Lx Lz => ext <;> simp [Domain.move]
  | infiniteChannel => ext <;> simp [Domain.move]
  | pipe Lx =>
    ext
    · simp [Domain.move, rotatePoint]
    · simp only [Domain.move, rotatePoint, Prod.snd_neg, Real.cos_neg, Real.sin_neg, Prod.snd_add, Prod.fst_add, add_zero]
      linear_combination p.2.1 * hs
    · simp only [Domain.move, rotatePoint, Prod.snd_neg, Real.cos_neg, Real.sin_neg, Prod.snd_add, Prod.fst_add, add_zero]
      linear_combination p.2.2 * hs
  | infinitePipe =>
    ext
    · simp [Domain.move, rotatePoint]
    · simp only [Domain.move, rotatePoint, Prod.snd_neg, Real.cos_neg, Real.sin_neg, Prod.snd_add, Prod.fst_add, add_zero]
      linear_combination p.2.1 * hs
    · simp only [Domain.move, rotatePoint, Prod.snd_neg, Real.cos_neg, Real.sin_neg, Prod.snd_add, Prod.fst_add, add_zero]
      linear_combination p.2.2 * hs

theorem move_neg_move (C : Domain) (h : ℝ × ℝ) (p : Point) : C.move (-h) (C.move h p) = p := by
  simpa using move_move_neg C (-h) p

theorem wallCoord_move (C : Domain) (h : ℝ × ℝ) (p : Point) : C.wallCoord (C.move h p) = C.wallCoord p := by
  have hs := Real.sin_sq_add_cos_sq h.2
  cases C with
  | channel Lx Lz => simp [Domain.move, Domain.wallCoord]
  | infiniteChannel => simp [Domain.move, Domain.wallCoord]
  | pipe Lx =>
    simp only [Domain.move, Domain.wallCoord, rotatePoint, Prod.snd_add, Prod.fst_add, add_zero]
    linear_combination (p.2.1 ^ 2 + p.2.2 ^ 2) * hs
  | infinitePipe =>
    simp only [Domain.move, Domain.wallCoord, rotatePoint, Prod.snd_add, Prod.fst_add, add_zero]
    linear_combination (p.2.1 ^ 2 + p.2.2 ^ 2) * hs

theorem height_eq_of_wallCoord (C : Domain) {p q : Point} (h : C.wallCoord p = C.wallCoord q) : C.height p = C.height q := by
  cases C with
  | channel Lx Lz => exact congrArg abs h
  | infiniteChannel => exact congrArg abs h
  | pipe Lx => exact congrArg Real.sqrt h
  | infinitePipe => exact congrArg Real.sqrt h

theorem height_move (C : Domain) (h : ℝ × ℝ) (p : Point) : C.height (C.move h p) = C.height p :=
  height_eq_of_wallCoord C (wallCoord_move C h p)

theorem continuous_rotatePoint (ϑ : ℝ) : Continuous (rotatePoint ϑ) := by
  unfold rotatePoint
  fun_prop

theorem continuous_move (C : Domain) (h : ℝ × ℝ) : Continuous (C.move h) := by
  rw [funext (move_eq C h)]
  exact (continuous_rotatePoint _).comp (continuous_id.add continuous_const)

/-- A motion as a homeomorphism. -/
noncomputable def moveHomeo (C : Domain) (h : ℝ × ℝ) : Point ≃ₜ Point where
  toFun := C.move h
  invFun := C.move (-h)
  left_inv := move_neg_move C h
  right_inv := move_move_neg C h
  continuous_toFun := continuous_move C h
  continuous_invFun := continuous_move C (-h)

/-! ## The motions preserve the measure -/

theorem measurePreserving_rotation (ϑ : ℝ) : MeasurePreserving
    (fun q : ℝ × ℝ => (Real.cos ϑ * q.1 - Real.sin ϑ * q.2, Real.sin ϑ * q.1 + Real.cos ϑ * q.2)) volume volume := by
  have h := (Complex.volume_preserving_equiv_real_prod.comp (rotation (Circle.exp ϑ)).measurePreserving).comp
    Complex.volume_preserving_equiv_real_prod.symm
  convert h using 1
  funext q
  have he : ((Circle.exp ϑ : Circle) : ℂ) = Real.cos ϑ + Real.sin ϑ * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hz : (Complex.measurableEquivRealProd.symm q : ℂ) = ⟨q.1, q.2⟩ := rfl
  simp only [Function.comp_apply, rotation_apply, he, hz, Complex.measurableEquivRealProd_apply]
  ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

theorem measurePreserving_rotatePoint (ϑ : ℝ) : MeasurePreserving (rotatePoint ϑ) volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_rotation ϑ)

theorem measurePreserving_move (C : Domain) (h : ℝ × ℝ) : MeasurePreserving (C.move h) volume volume := by
  have : (volume : Measure Point).IsAddRightInvariant :=
    inferInstanceAs ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddRightInvariant
  rw [funext (move_eq C h)]
  exact (measurePreserving_rotatePoint _).comp (measurePreserving_add_right volume (lag C h))

theorem setIntegral_move (C : Domain) (h : ℝ × ℝ) (f : Point → ℂ) :
    ∫ p in C.region, f p = ∫ q in C.region, f (C.move h q) := by
  rw [← (measurePreserving_move C h).setIntegral_preimage_emb (moveHomeo C h).measurableEmbedding]
  have hpre : C.move h ⁻¹' C.region = C.region := by
    ext p
    simp [Domain.region, height_move]
  rw [hpre]

/-! ## The rotations are orthogonal -/

theorem sum_rotateVec (ϑ : ℝ) (f g : CVec) : ∑ i, rotateVec (-ϑ) f i * g i = ∑ i, f i * rotateVec ϑ g i := by
  simp [rotateVec, Fin.sum_univ_three]
  ring

theorem sum_rotateMat (ϑ : ℝ) (G H : CMat) : ∑ ji, rotateMat (-ϑ) G ji * H ji = ∑ ji, G ji * rotateMat ϑ H ji := by
  simp [rotateMat, rotEntry, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

theorem sum_rotateMat_zero (ϑ : ℝ) (G : CMat) (g : CVec) :
    ∑ i, rotateMat (-ϑ) G (0, i) * g i = ∑ i, G (0, i) * rotateVec ϑ g i := by
  simp [rotateMat, rotateVec, rotEntry, Fin.sum_univ_three]
  ring

theorem sum_rotate_stress (ϑ : ℝ) (f f' : CVec) (H : CMat) :
    ∑ l, ∑ i, rotateVec (-ϑ) f i * conj (rotateVec (-ϑ) f' l) * H (l, i) = ∑ l, ∑ i, f i * conj (f' l) * rotateMat ϑ H (l, i) := by
  simp [rotateMat, rotateVec, rotEntry, Fin.sum_univ_three, -Complex.ofReal_cos, -Complex.ofReal_sin]
  ring

theorem rotateVec_apply (ϑ : ℝ) (f : CVec) (i : Fin 3) : rotateVec ϑ f i = ∑ k, (rotEntry ϑ i k : ℂ) * f k := by
  fin_cases i <;> simp [rotateVec, rotEntry, Fin.sum_univ_three] <;> ring

theorem trace_rotateMat (ϑ : ℝ) (H : CMat) : ∑ j, rotateMat ϑ H (j, j) = ∑ j, H (j, j) := by
  have hs : (Complex.sin ϑ) ^ 2 + (Complex.cos ϑ) ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
  simp [rotateMat, rotEntry, Fin.sum_univ_three]
  linear_combination (H (1, 1) + H (2, 2)) * hs

theorem sum_turn_wallCoord (C : Domain) (h : ℝ × ℝ) (f : CVec) (p : Point) :
    ∑ j, C.turn h f j * (partialD j C.wallCoord (C.move h p) : ℂ) = ∑ j, f j * (partialD j C.wallCoord p : ℂ) := by
  have hs : (Complex.sin h.2) ^ 2 + (Complex.cos h.2) ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
  have hch : ∀ j q, partialD j (fun p : Point => p.2.1) q = (axis j).2.1 := partialD_snd_fst
  have hpi := partialD_radius_sq
  cases C with
  | channel Lx Lz =>
    change ∑ j, f j * (partialD j (fun p : Point => p.2.1) _ : ℂ) = ∑ j, f j * (partialD j (fun p : Point => p.2.1) p : ℂ)
    simp only [hch]
  | infiniteChannel =>
    change ∑ j, f j * (partialD j (fun p : Point => p.2.1) _ : ℂ) = ∑ j, f j * (partialD j (fun p : Point => p.2.1) p : ℂ)
    simp only [hch]
  | pipe Lx =>
    change ∑ j, rotateVec h.2 f j * (partialD j (fun p : Point => p.2.1 ^ 2 + p.2.2 ^ 2) (rotatePoint h.2 (p + (h.1, 0, 0))) : ℂ)
      = ∑ j, f j * (partialD j (fun p : Point => p.2.1 ^ 2 + p.2.2 ^ 2) p : ℂ)
    simp only [hpi]
    simp [Fin.sum_univ_three, axis, rotateVec, rotatePoint]
    linear_combination (2 * f 1 * p.2.1 + 2 * f 2 * p.2.2) * hs
  | infinitePipe =>
    change ∑ j, rotateVec h.2 f j * (partialD j (fun p : Point => p.2.1 ^ 2 + p.2.2 ^ 2) (rotatePoint h.2 (p + (h.1, 0, 0))) : ℂ)
      = ∑ j, f j * (partialD j (fun p : Point => p.2.1 ^ 2 + p.2.2 ^ 2) p : ℂ)
    simp only [hpi]
    simp [Fin.sum_univ_three, axis, rotateVec, rotatePoint]
    linear_combination (2 * f 1 * p.2.1 + 2 * f 2 * p.2.2) * hs

/-! ## The base flow -/

theorem mem_region_move (C : Domain) (h : ℝ × ℝ) {p : Point} (hp : p ∈ C.region) : C.move h p ∈ C.region := by
  rw [Domain.region, mem_setOf_eq, height_move]
  exact hp

theorem base_move (F : ShearFlow) (h : ℝ × ℝ) (p : Point) : F.base (F.domain.move h p) = F.base p := by
  simp only [F.base_eq, wallCoord_move]

theorem sum_turn_base (F : ShearFlow) (hF : F.Admissible) (h : ℝ × ℝ) (f : CVec) {p : Point} (hp : p ∈ F.domain.region) :
    ∑ j, F.domain.turn h f j * (partialD j F.base (F.domain.move h p) : ℂ) = ∑ j, f j * (partialD j F.base p : ℂ) := by
  have h₁ := sum_turn_wallCoord F.domain h f p
  simp only [F.partialD_base hF hp, F.partialD_base hF (mem_region_move F.domain h hp), wallCoord_move, Complex.ofReal_mul,
    mul_left_comm _ (Complex.ofReal (derivWithin _ _ _)), ← Finset.mul_sum, h₁]

/-- The rotation number is zero in the pipe, so the Coriolis term is invariant. -/
theorem rotation_turn (F : ShearFlow) (hF : F.Admissible) (h : ℝ × ℝ) (f g : CVec) :
    (F.rotation : ℂ) * (F.domain.turn (-h) f 1 * g 0 - F.domain.turn (-h) f 0 * g 1)
      = F.rotation * (f 1 * F.domain.turn h g 0 - f 0 * F.domain.turn h g 1) := by
  have hrot := hF.no_rotation_pipe
  obtain ⟨C, P, q⟩ := F
  cases C with
  | channel Lx Lz => rfl
  | infiniteChannel => rfl
  | pipe Lx =>
    have hq : q = 0 := hrot trivial
    simp [hq]
  | infinitePipe =>
    have hq : q = 0 := hrot trivial
    simp [hq]

end ShearStability.LocalEq
