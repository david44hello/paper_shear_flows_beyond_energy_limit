-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.CrossSection
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The motions of the flow region preserve the measure, and they turn velocities and gradients isometrically
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-! ## Rotations of velocities and gradients -/

theorem rotateVec_apply_zero (ϑ : ℝ) (f : CVec) : rotateVec ϑ f 0 = f 0 := rfl

theorem rotateVec_apply_one (ϑ : ℝ) (f : CVec) : rotateVec ϑ f 1 = Real.cos ϑ * f 1 - Real.sin ϑ * f 2 := rfl

theorem rotateVec_apply_two (ϑ : ℝ) (f : CVec) : rotateVec ϑ f 2 = Real.sin ϑ * f 1 + Real.cos ϑ * f 2 := rfl

theorem cos_sq_add_sin_sq_complex (ϑ : ℝ) : (Real.cos ϑ : ℂ) ^ 2 + (Real.sin ϑ : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq ϑ

theorem wave_rotateVec_apply (ϑ : ℝ) (f : CVec) (i : Fin 3) : rotateVec ϑ f i = ∑ m, (rotEntry ϑ i m : ℂ) * f m := by
  fin_cases i
  · simp [rotEntry, Fin.sum_univ_three, rotateVec]
  · simp [rotEntry, Fin.sum_univ_three, rotateVec, sub_eq_add_neg]
  · simp [rotEntry, Fin.sum_univ_three, rotateVec]

theorem cvec_ext {f g : CVec} (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) (h₂ : f 2 = g 2) : f = g := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

theorem wave_rotateVec_neg_rotateVec (ϑ : ℝ) (f : CVec) : rotateVec (-ϑ) (rotateVec ϑ f) = f := by
  have h := cos_sq_add_sin_sq_complex ϑ
  refine cvec_ext rfl ?_ ?_
  · rw [rotateVec_apply_one, rotateVec_apply_one, rotateVec_apply_two, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    linear_combination f 1 * h
  · rw [rotateVec_apply_two, rotateVec_apply_one, rotateVec_apply_two, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    linear_combination f 2 * h

theorem rotateVec_smul (ϑ : ℝ) (c : ℂ) (f : CVec) : rotateVec ϑ (c • f) = c • rotateVec ϑ f := by
  ext i
  simp only [wave_rotateVec_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem rotateVec_add (ϑ : ℝ) (f g : CVec) : rotateVec ϑ (f + g) = rotateVec ϑ f + rotateVec ϑ g := by
  ext i
  simp only [wave_rotateVec_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem normSq_rotate (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (a b : ℂ) :
    ‖(c : ℂ) * a - s * b‖ ^ 2 + ‖(s : ℂ) * a + c * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * h

/-- A rotation does not change the sum of the squares. -/
theorem sum_norm_sq_rotEntry (ϑ : ℝ) (v : Fin 3 → ℂ) : ∑ i, ‖∑ m, (rotEntry ϑ i m : ℂ) * v m‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have h := normSq_rotate _ _ (Real.cos_sq_add_sin_sq ϑ) (v 1) (v 2)
  simp only [Fin.sum_univ_three, rotEntry]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_one, one_mul,
    Complex.ofReal_zero, zero_mul, add_zero, zero_add, Complex.ofReal_neg, neg_mul]
  rw [add_assoc, ← sub_eq_add_neg, h, add_assoc]

theorem wave_norm_rotateVec (ϑ : ℝ) (f : CVec) : ‖rotateVec ϑ f‖ = ‖f‖ := by
  have h := sum_norm_sq_rotEntry ϑ f
  simp only [← wave_rotateVec_apply] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, h]

/-- The rotation of a gradient. -/
noncomputable def rotateMat (ϑ : ℝ) (G : CMat) : CMat :=
  WithLp.toLp 2 fun ji => ∑ j, ∑ i, (rotEntry ϑ ji.1 j * rotEntry ϑ ji.2 i : ℝ) * G (j, i)

theorem rotateMat_apply (ϑ : ℝ) (G : CMat) (j i : Fin 3) : rotateMat ϑ G (j, i) =
    ∑ m, (rotEntry ϑ j m : ℂ) * ∑ l, (rotEntry ϑ i l : ℂ) * G (m, l) := by
  change ∑ m, ∑ l, (rotEntry ϑ j m * rotEntry ϑ i l : ℝ) * G (m, l) = _
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem norm_rotateMat (ϑ : ℝ) (G : CMat) : ‖rotateMat ϑ G‖ = ‖G‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [rotateMat_apply]
  rw [Finset.sum_comm]
  have h : ∀ i, ∑ j, ‖∑ m, (rotEntry ϑ j m : ℂ) * ∑ l, (rotEntry ϑ i l : ℂ) * G (m, l)‖ ^ 2 =
      ∑ m, ‖∑ l, (rotEntry ϑ i l : ℂ) * G (m, l)‖ ^ 2 := fun i => sum_norm_sq_rotEntry ϑ _
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => sum_norm_sq_rotEntry ϑ fun l => G (m, l)

theorem continuous_rotateVec (ϑ : ℝ) : Continuous (rotateVec ϑ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem continuous_rotateMat (ϑ : ℝ) : Continuous (rotateMat ϑ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ji => ?_)
  fun_prop

namespace Domain

theorem wave_norm_turn (C : Domain) (h : ℝ × ℝ) (f : CVec) : ‖C.turn h f‖ = ‖f‖ := by
  cases C with
  | channel Lx Lz => rfl
  | infiniteChannel => rfl
  | pipe Lx => exact wave_norm_rotateVec _ _
  | infinitePipe => exact wave_norm_rotateVec _ _

theorem wave_norm_turnMat (C : Domain) (h : ℝ × ℝ) (G : CMat) : ‖C.turnMat h G‖ = ‖G‖ := by
  cases C with
  | channel Lx Lz => rfl
  | infiniteChannel => rfl
  | pipe Lx => exact norm_rotateMat _ _
  | infinitePipe => exact norm_rotateMat _ _

theorem continuous_turn (C : Domain) (h : ℝ × ℝ) : Continuous (C.turn h) := by
  cases C with
  | channel Lx Lz => exact continuous_id
  | infiniteChannel => exact continuous_id
  | pipe Lx => exact continuous_rotateVec _
  | infinitePipe => exact continuous_rotateVec _

theorem continuous_turnMat (C : Domain) (h : ℝ × ℝ) : Continuous (C.turnMat h) := by
  cases C with
  | channel Lx Lz => exact continuous_id
  | infiniteChannel => exact continuous_id
  | pipe Lx => exact continuous_rotateMat _
  | infinitePipe => exact continuous_rotateMat _

end Domain

/-! ## The motion of points -/

theorem rotatePoint_radius (ϑ : ℝ) (p : Point) : (rotatePoint ϑ p).2.1 ^ 2 + (rotatePoint ϑ p).2.2 ^ 2 = p.2.1 ^ 2 + p.2.2 ^ 2 := by
  simp only [rotatePoint]
  linear_combination (p.2.1 ^ 2 + p.2.2 ^ 2) * Real.cos_sq_add_sin_sq ϑ

theorem Domain.wave_wallCoord_move (C : Domain) (h : ℝ × ℝ) (p : Point) : C.wallCoord (C.move h p) = C.wallCoord p := by
  cases C with
  | channel Lx Lz => simp [Domain.wallCoord, Domain.move]
  | infiniteChannel => simp [Domain.wallCoord, Domain.move]
  | pipe Lx => simp [Domain.wallCoord, Domain.move, rotatePoint_radius]
  | infinitePipe => simp [Domain.wallCoord, Domain.move, rotatePoint_radius]

theorem Domain.wave_height_move (C : Domain) (h : ℝ × ℝ) (p : Point) : C.height (C.move h p) = C.height p := by
  cases C with
  | channel Lx Lz => simp [Domain.height, Domain.move]
  | infiniteChannel => simp [Domain.height, Domain.move]
  | pipe Lx => simp [Domain.height, Domain.move, rotatePoint_radius]
  | infinitePipe => simp [Domain.height, Domain.move, rotatePoint_radius]

/-- The rotation of the plane. -/
noncomputable def planeRotation (ϑ : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![Real.cos ϑ, -Real.sin ϑ; Real.sin ϑ, Real.cos ϑ]

theorem planeRotation_apply (ϑ : ℝ) (q : ℝ × ℝ) :
    planeRotation ϑ q = (Real.cos ϑ * q.1 - Real.sin ϑ * q.2, Real.sin ϑ * q.1 + Real.cos ϑ * q.2) := by
  rw [planeRotation, Matrix.toLin_finTwoProd_apply, neg_mul, ← sub_eq_add_neg]

theorem det_planeRotation (ϑ : ℝ) : LinearMap.det (planeRotation ϑ) = 1 := by
  rw [planeRotation, LinearMap.det_toLin, Matrix.det_fin_two_of]
  linear_combination Real.cos_sq_add_sin_sq ϑ

theorem measurePreserving_planeRotation (ϑ : ℝ) : MeasurePreserving (planeRotation ϑ) (volume : Measure (ℝ × ℝ)) volume := by
  have hd := det_planeRotation ϑ
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  refine ⟨(planeRotation ϑ).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hd]; exact one_ne_zero), hd]
  simp

theorem measurePreserving_rotatePoint (ϑ : ℝ) : MeasurePreserving (rotatePoint ϑ) (volume : Measure Point) volume := by
  have h := (MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_planeRotation ϑ)
  have h₁ : rotatePoint ϑ = Prod.map id (planeRotation ϑ) := by
    funext p
    rw [Prod.map_apply', planeRotation_apply]
    rfl
  rw [h₁]
  exact h

theorem measurePreserving_shift (v : Point) : MeasurePreserving (fun p : Point => p + v) volume volume := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) v.1).prod
    ((measurePreserving_add_right (volume : Measure ℝ) v.2.1).prod (measurePreserving_add_right (volume : Measure ℝ) v.2.2))
  exact h

theorem Domain.measurePreserving_move (C : Domain) (h : ℝ × ℝ) : MeasurePreserving (C.move h) volume volume := by
  cases C with
  | channel Lx Lz => exact measurePreserving_shift _
  | infiniteChannel => exact measurePreserving_shift _
  | pipe Lx => exact (measurePreserving_rotatePoint h.2).comp (measurePreserving_shift _)
  | infinitePipe => exact (measurePreserving_rotatePoint h.2).comp (measurePreserving_shift _)

theorem Domain.measurePreserving_move_region (C : Domain) (h : ℝ × ℝ) :
    MeasurePreserving (C.move h) (volume.restrict {p | C.height p < 1}) (volume.restrict {p | C.height p < 1}) := by
  have h₁ := (C.measurePreserving_move h).restrict_preimage C.measurableSet_region
  have h₂ : C.move h ⁻¹' {p | C.height p < 1} = {p | C.height p < 1} := by
    ext p
    simp [C.wave_height_move]
  rwa [h₂] at h₁

/-- A window moved to the place `h` lies in a larger window. -/
theorem Domain.move_mem_window (C : Domain) (h : ℝ × ℝ) {L : ℝ} {p : Point} (hp : p ∈ C.window L) :
    C.move h p ∈ C.window (L + |h.1| + |h.2|) := by
  have h₀ := abs_nonneg h.1
  have h₂ := abs_nonneg h.2
  obtain ⟨hx, hy, hz⟩ := hp
  refine ⟨?_, by rwa [C.wave_height_move], fun hC => ?_⟩
  · have hfst : (C.move h p).1 = p.1 + h.1 := by cases C <;> rfl
    rw [hfst]
    linarith [abs_add_le p.1 h.1]
  · have hsnd : (C.move h p).2.2 = p.2.2 + h.2 := by
      cases C with
      | channel Lx Lz => rfl
      | infiniteChannel => rfl
      | pipe Lx => exact absurd trivial hC
      | infinitePipe => exact absurd trivial hC
    rw [hsnd]
    linarith [abs_add_le p.2.2 h.2, hz hC]

theorem Domain.window_mono (C : Domain) {L L' : ℝ} (h : L ≤ L') : C.window L ⊆ C.window L' := fun _ hp =>
  ⟨hp.1.trans_le h, hp.2.1, fun hC => (hp.2.2 hC).trans_le h⟩

theorem Domain.exists_mem_window (C : Domain) {p : Point} (hp : C.height p < 1) : ∃ n : ℕ, p ∈ C.window n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max |p.1| |p.2.2|)
  exact ⟨n, (le_max_left _ _).trans_lt hn, hp, fun _ => (le_max_right _ _).trans_lt hn⟩

theorem Domain.wave_unitCell_subset_window (C : Domain) : C.unitCell ⊆ C.window 2 := by
  rintro p ⟨hx, hy, hz⟩
  refine ⟨?_, hy, fun hC => ?_⟩
  · rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  · have := hz hC
    rw [abs_lt]
    constructor <;> linarith [this.1, this.2]

/-- A property that holds almost everywhere in every window holds almost everywhere in the flow region. -/
theorem Domain.ae_region_of_window (C : Domain) {P : Point → Prop} (h : ∀ n : ℕ, ∀ᵐ p ∂volume.restrict (C.window n), P p) :
    ∀ᵐ p ∂volume.restrict {p | C.height p < 1}, P p := by
  have h₁ : ∀ᵐ p : Point, ∀ n : ℕ, p ∈ C.window n → P p :=
    ae_all_iff.2 fun n => (ae_restrict_iff' (C.measurableSet_window n)).1 (h n)
  rw [ae_restrict_iff' C.measurableSet_region]
  filter_upwards [h₁] with p hp hreg
  obtain ⟨n, hn⟩ := C.exists_mem_window hreg
  exact hp n hn

theorem Domain.ae_window_of_region (C : Domain) (L : ℝ) {P : Point → Prop} (h : ∀ᵐ p ∂volume.restrict {p | C.height p < 1}, P p) :
    ∀ᵐ p ∂volume.restrict (C.window L), P p :=
  ae_restrict_of_ae_restrict_of_subset (C.wave_window_subset_region L) h

theorem Domain.ae_unitCell_of_region (C : Domain) {P : Point → Prop} (h : ∀ᵐ p ∂volume.restrict {p | C.height p < 1}, P p) :
    ∀ᵐ p ∂volume.restrict C.unitCell, P p :=
  ae_restrict_of_ae_restrict_of_subset C.unitCell_subset_region h

end ShearStability
