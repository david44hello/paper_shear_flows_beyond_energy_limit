-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.FreeTest
public import ShearStability.Periods.WindowPlace
public import ShearStability.Concrete.Forms

/-!
# A local test field applied to a disturbance seen from a place

The three functionals of a local test field, applied to a disturbance seen from the place `h`, are integrals over the box of periods against two
real test fields of the domain, one for the real part and one for the imaginary part.
-/

@[expose] public section

namespace ShearStability.LocalEq

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-! ## The other domain of the same kind -/

theorem wallCoord_eq {C D : Domain} (hk : D.IsPipe ↔ C.IsPipe) : C.wallCoord = D.wallCoord := by
  cases C <;> cases D <;> first | rfl | simp [Domain.IsPipe] at hk

theorem region_eq {C D : Domain} (hk : D.IsPipe ↔ C.IsPipe) : C.region = D.region := by
  rw [Domain.region, Domain.region, height_eq hk]

theorem base_withDomain (F : ShearFlow) {D : Domain} (hk : D.IsPipe ↔ F.domain.IsPipe) : (F.withDomain D).base = F.base := by
  rw [ShearFlow.base_eq, ShearFlow.base_eq, wallCoord_eq hk]
  rfl

theorem admissible_withDomain (F : ShearFlow) (hF : F.Admissible) {D : Domain} (hD : D.PosPeriods)
    (hk : D.IsPipe ↔ F.domain.IsPipe) : (F.withDomain D).Admissible where
  periods := hD
  smooth_channel := fun h => hF.smooth_channel fun h' => h (hk.2 h')
  smooth_pipe := fun h => hF.smooth_pipe (hk.1 h)
  shear_channel := fun h => hF.shear_channel fun h' => h (hk.2 h')
  shear_pipe := fun h => hF.shear_pipe (hk.1 h)
  no_rotation_pipe := fun h => hF.no_rotation_pipe (hk.1 h)

theorem wallCoord_wrap (D : Domain) (q : Point) : D.wallCoord (D.wrap q) = D.wallCoord q := by cases D <;> rfl

theorem partialD_wallCoord_wrap (D : Domain) (q : Point) (j : Fin 3) :
    partialD j D.wallCoord (D.wrap q) = partialD j D.wallCoord q := by
  cases D with
  | channel Lx Lz => exact (partialD_snd_fst j _).trans (partialD_snd_fst j q).symm
  | pipe Lx => exact (partialD_radius_sq j _).trans (partialD_radius_sq j q).symm
  | infiniteChannel => rfl
  | infinitePipe => rfl

theorem base_wrap (F : ShearFlow) (q : Point) : F.base (F.domain.wrap q) = F.base q := by
  simp only [F.base_eq, wallCoord_wrap]

theorem wrap_mem_region (D : Domain) {q : Point} (hq : q ∈ D.region) : D.wrap q ∈ D.region := by
  rw [Domain.region, mem_setOf_eq, height_eq_of_wallCoord D (wallCoord_wrap D q)]
  exact hq

theorem partialD_base_wrap (F : ShearFlow) (hF : F.Admissible) {q : Point} (hq : q ∈ F.domain.region) (j : Fin 3) :
    partialD j F.base (F.domain.wrap q) = partialD j F.base q := by
  rw [F.partialD_base hF hq, F.partialD_base hF (wrap_mem_region _ hq), wallCoord_wrap, partialD_wallCoord_wrap]

/-! ## From the window to the whole flow region -/

section Window

variable {C : Domain} {L : ℝ} {φ : Point → CVec}

theorem measurableSet_window (C : Domain) (L : ℝ) : MeasurableSet (C.window L) := by
  have h₁ : MeasurableSet {p : Point | |p.1| < L} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h₂ : MeasurableSet C.region := C.isOpen_region.measurableSet
  have h₃ : MeasurableSet {p : Point | |p.2.2| < L} := measurableSet_lt (by fun_prop) (by fun_prop)
  by_cases hC : C.IsPipe
  · convert h₁.inter h₂ using 1
    ext p
    simp [Domain.window, Domain.region, hC]
  · convert h₁.inter (h₂.inter h₃) using 1
    ext p
    simp [Domain.window, Domain.region, hC]

/-- A local test field and its gradient are zero outside of the window. -/
theorem zero_outside (hφ : IsLocalTest C L φ) {p : Point} (hreg : p ∈ C.region) (hp : p ∉ C.window L) :
    φ p = 0 ∧ gradientC φ p = 0 := by
  obtain ⟨l, hl, hzero⟩ := hφ.zero_near_ends
  have h₁ : ∀ᶠ q in 𝓝 p, φ q = 0 := by
    by_cases hx : |p.1| < L
    · have hz : ¬ C.IsPipe ∧ L ≤ |p.2.2| := by
        by_contra h
        refine hp ⟨hx, hreg, fun hC => ?_⟩
        by_contra hlt
        exact h ⟨hC, not_lt.1 hlt⟩
      have hopen : IsOpen {q : Point | l < |q.2.2|} := isOpen_lt (by fun_prop) (by fun_prop)
      filter_upwards [hopen.mem_nhds (hl.trans_le hz.2)] with q hq
      exact hzero q (Or.inr ⟨hz.1, le_of_lt hq⟩)
    · have hopen : IsOpen {q : Point | l < |q.1|} := isOpen_lt (by fun_prop) (by fun_prop)
      filter_upwards [hopen.mem_nhds (hl.trans_le (not_lt.1 hx))] with q hq
      exact hzero q (Or.inl (le_of_lt hq))
  exact ⟨h₁.self_of_nhds, gradientC_eq_zero h₁⟩

theorem integral_region_congr {X Y : Point → ℂ} (h : ∀ᵐ p ∂C.windowMeasure L, X p = Y p)
    (h' : ∀ p ∈ C.region, p ∉ C.window L → X p = Y p) : ∫ p in C.region, X p = ∫ p in C.region, Y p := by
  refine setIntegral_congr_ae C.isOpen_region.measurableSet ?_
  filter_upwards [(ae_restrict_iff' (measurableSet_window C L)).1 h] with p hp hreg
  by_cases hw : p ∈ C.window L
  · exact hp hw
  · exact h' p hreg hw

theorem pairTest_congr (hφ : IsLocalTest C L φ) {w w' : Point → CVec} (h : w =ᵐ[C.windowMeasure L] w') :
    pairTest C φ w = pairTest C φ w' := by
  refine integral_region_congr (L := L) (h.mono fun p hp => by simp only [hp]) fun p hreg hp => ?_
  simp [(zero_outside hφ hreg hp).1]

theorem linTest_congr (F : ShearFlow) (ν : ℝ) (hφ : IsLocalTest F.domain L φ) {w w' : Point → CVec} {G G' : Point → CMat}
    (h : w =ᵐ[F.domain.windowMeasure L] w') (hG : G =ᵐ[F.domain.windowMeasure L] G') :
    linTest F ν φ w G = linTest F ν φ w' G' := by
  refine integral_region_congr (C := F.domain) (L := L) ?_ fun p hreg hp => ?_
  · filter_upwards [h, hG] with p hp hq
    simp only [hp, hq]
  · simp [zero_outside hφ hreg hp]

theorem convTest_congr (hφ : IsLocalTest C L φ) {w w' : Point → CVec} (h : w =ᵐ[C.windowMeasure L] w') :
    convTest C φ w w = convTest C φ w' w' := by
  refine integral_region_congr (L := L) (h.mono fun p hp => by simp only [hp]) fun p hreg hp => ?_
  simp [(zero_outside hφ hreg hp).2]

end Window

/-! ## The motion goes over to the test field -/

theorem seen_move_neg (C : Domain) (h : ℝ × ℝ) (W : Point → CVec) (q : Point) :
    C.seen h W (C.move (-h) q) = C.turn (-h) (W q) := by rw [Domain.seen, move_move_neg]

theorem seenMat_move_neg (C : Domain) (h : ℝ × ℝ) (H : Point → CMat) (q : Point) :
    C.seenMat h H (C.move (-h) q) = C.turnMat (-h) (H q) := by rw [Domain.seenMat, move_move_neg]

theorem seen_neg_apply (C : Domain) (h : ℝ × ℝ) (φ : Point → CVec) (q : Point) :
    C.seen (-h) φ q = C.turn h (φ (C.move (-h) q)) := by rw [Domain.seen, neg_neg]

theorem turn_zero_component (C : Domain) (h : ℝ × ℝ) (g : CVec) : C.turn h g 0 = g 0 := by
  rw [turn_eq]
  simp [rotateVec]

theorem pairTest_seen (C : Domain) (h : ℝ × ℝ) (φ W : Point → CVec) :
    pairTest C φ (C.seen h W) = pairTest C (C.seen (-h) φ) W := by
  refine (setIntegral_move C (-h) _).trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
  simp only [seen_move_neg, seen_neg_apply]
  rw [turn_eq, turn_eq, angle_neg, sum_rotateVec]

theorem linTest_seen (F : ShearFlow) (hF : F.Admissible) (ν : ℝ) (h : ℝ × ℝ) {φ : Point → CVec} (hφ : ContDiff ℝ ∞ φ)
    (W : Point → CVec) (H : Point → CMat) :
    linTest F ν φ (F.domain.seen h W) (F.domain.seenMat h H) = linTest F ν (F.domain.seen (-h) φ) W H := by
  refine (setIntegral_move F.domain (-h) _).trans (setIntegral_congr_fun F.domain.isOpen_region.measurableSet fun q hq => ?_)
  have h₁ : ∑ ji, F.domain.turnMat (-h) (H q) ji * gradientC φ (F.domain.move (-h) q) ji
      = ∑ ji, H q ji * gradientC (F.domain.seen (-h) φ) q ji := by
    rw [gradientC_seen _ hφ, turnMat_eq, turnMat_eq, angle_neg, sum_rotateMat]
  have h₂ : ∑ i, F.domain.turnMat (-h) (H q) (0, i) * φ (F.domain.move (-h) q) i
      = ∑ i, H q (0, i) * F.domain.seen (-h) φ q i := by
    rw [seen_neg_apply, turnMat_eq, turn_eq, angle_neg, sum_rotateMat_zero]
  have h₃ := sum_turn_base F hF (-h) (W q) hq
  have h₄ := rotation_turn F hF h (W q) (φ (F.domain.move (-h) q))
  have h₅ : F.domain.seen (-h) φ q 0 = φ (F.domain.move (-h) q) 0 := by rw [seen_neg_apply, turn_zero_component]
  simp only [seen_move_neg, seenMat_move_neg, base_move]
  rw [h₁, h₂, h₃, h₄, h₅, seen_neg_apply, turn_zero_component]

theorem convTest_seen (C : Domain) (h : ℝ × ℝ) {φ : Point → CVec} (hφ : ContDiff ℝ ∞ φ) (W : Point → CVec) :
    convTest C φ (C.seen h W) (C.seen h W) = convTest C (C.seen (-h) φ) W W := by
  refine (setIntegral_move C (-h) _).trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
  simp only [seen_move_neg]
  rw [gradientC_seen _ hφ, turnMat_eq, turn_eq, angle_neg, sum_rotate_stress]

/-! ## The coefficients of the three functionals -/

/-- The coefficient of `φ` in the linearized operator. -/
noncomputable def linA (F : ShearFlow) (w : Pair F.domain) (i : Fin 3) (p : Point) : ℝ :=
  -(F.base p * w.snd p (0, i)) + (if i = 0 then -(F.shear p (w.fst p)) + F.rotation * w.fst p 1 else 0)
    - (if i = 1 then F.rotation * w.fst p 0 else 0)

/-- The coefficient of `∇φ` in the linearized operator. -/
noncomputable def linB (F : ShearFlow) (ν : ℝ) (w : Pair F.domain) (ji : Fin 3 × Fin 3) (p : Point) : ℝ := -ν * w.snd p ji

/-- The coefficient of `∇φ` in the convection. -/
noncomputable def convB {D : Domain} (f : L2Vec D) (li : Fin 3 × Fin 3) (p : Point) : ℝ := f p li.2 * f p li.1

instance isLocallyFiniteMeasure_box (D : Domain) : IsLocallyFiniteMeasure D.boxMeasure :=
  inferInstanceAs (IsLocallyFiniteMeasure (volume.restrict D.cell))

theorem memLp_comp {D : Domain} (f : L2Vec D) (i : Fin 3) : MemLp (fun p => f p i) 2 D.boxMeasure :=
  (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).comp_memLp f

theorem memLp_entry' {D : Domain} (G : L2Mat D) (ji : Fin 3 × Fin 3) : MemLp (fun p => G p ji) 2 D.boxMeasure :=
  (EuclideanSpace.proj ji : Mat →L[ℝ] ℝ).comp_memLp G

theorem memLp_linA (F : ShearFlow) (hF : F.Admissible) (w : Pair F.domain) (i : Fin 3) :
    MemLp (linA F w i) 2 F.domain.boxMeasure := by
  obtain ⟨C, hC, hbd⟩ := F.exists_base_bound_nonneg hF
  have h₁ : MemLp (fun p => F.base p * w.snd p (0, i)) 2 F.domain.boxMeasure := by
    refine (memLp_entry' w.snd (0, i)).of_le_mul (c := C)
      ((F.measurable_base hF).1.mul (memLp_entry' w.snd (0, i)).aestronglyMeasurable) ?_
    filter_upwards [F.domain.ae_mem_cell] with p hp
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbd p hp).1 (norm_nonneg _)
  have h₂ : MemLp (fun p => F.shear p (w.fst p)) 2 F.domain.boxMeasure := by
    refine (Lp.memLp w.fst).of_le_mul (c := 3 * C) (F.aestronglyMeasurable_shear hF w.fst) ?_
    filter_upwards [F.domain.ae_mem_cell] with p hp
    exact F.abs_shear_le (hbd p hp).2 _
  have hf : ∀ k, MemLp (fun p => F.rotation * w.fst p k) 2 F.domain.boxMeasure := fun k => (memLp_comp w.fst k).const_mul _
  refine (h₁.neg.add ?_).sub ?_
  · by_cases hi : i = 0
    · simp only [hi, if_true]
      exact h₂.neg.add (hf 1)
    · simp only [hi, if_false]
      exact MemLp.zero'
  · by_cases hi : i = 1
    · simp only [hi, if_true]
      exact hf 0
    · simp only [hi, if_false]
      exact MemLp.zero'

theorem linear_split (ν U q : ℝ) (d : Fin 3 → ℝ) (f : Vec) (G : Mat) (g : Vec) (H : Mat) :
    testDensity (fun i => -(U * G (0, i)) + (if i = 0 then -(∑ j, f j * d j) + q * f 1 else 0) - (if i = 1 then q * f 0 else 0))
      (fun ji => -ν * G ji) g H =
    -ν * ∑ ji, G ji * H ji - U * ∑ i, G (0, i) * g i - (∑ j, f j * d j) * g 0 + q * (f 1 * g 0 - f 0 * g 1) := by
  simp [testDensity, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

theorem linear_splitC (ν U q : ℝ) (d : Fin 3 → ℝ) (f : Vec) (G : Mat) (g : CVec) (H : CMat) :
    -(ν : ℂ) * ∑ ji, toCMat G ji * H ji - U * ∑ i, toCMat G (0, i) * g i - (∑ j, toC f j * (d j : ℂ)) * g 0
      + q * (toC f 1 * g 0 - toC f 0 * g 1) =
    ∑ i, ((-(U * G (0, i)) + (if i = 0 then -(∑ j, f j * d j) + q * f 1 else 0) - (if i = 1 then q * f 0 else 0) : ℝ) : ℂ) * g i
      + ∑ ji, ((-ν * G ji : ℝ) : ℂ) * H ji := by
  simp [toC, toCMat, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

/-! ## The three functionals for a periodic field -/

section Functionals

variable {D : Domain} {ι : Type} {v : ι → Point} {ψ : Point → CVec}

theorem pairTest_unfold {C : Domain} (hk : D.IsPipe ↔ C.IsPipe) (T : Tiling D v) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (f : L2Vec D) : pairTest C ψ (fun p => toC (f (D.wrap p))) =
      (∫ p, inner ℝ (f p) (repeated v (rePart ψ) p) ∂D.boxMeasure : ℝ)
        + (∫ p, inner ℝ (f p) (repeated v (imPart ψ) p) ∂D.boxMeasure : ℝ) * Complex.I := by
  have h := unfold_complex T (a := fun i p => f p i) (b := fun _ _ => 0)
    (fun i => (memLp_comp f i).locallyIntegrable one_le_two) (fun _ => locallyIntegrable_zero) hψ hc
  have hbox : ∀ Φ, boxTest D (fun i p => f p i) (fun _ _ => 0) Φ = ∫ p, inner ℝ (f p) (Φ p) ∂D.boxMeasure := fun Φ =>
    integral_congr_ae (Eventually.of_forall fun p => by simp [testDensity, inner_eq_sum_mul])
  rw [hbox, hbox] at h
  rw [← h, pairTest]
  change ∫ p in C.region, _ = _
  rw [region_eq hk]
  exact integral_congr_ae (Eventually.of_forall fun p => by simp [toC])

theorem convTest_unfold {C : Domain} (hk : D.IsPipe ↔ C.IsPipe) (T : Tiling D v) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (f : L2Vec D) : convTest C ψ (fun p => toC (f (D.wrap p))) (fun p => toC (f (D.wrap p))) =
      (∫ p, ShearFlow.convectionDensity (repeated v (rePart ψ)) (f p) p ∂D.boxMeasure : ℝ)
        + (∫ p, ShearFlow.convectionDensity (repeated v (imPart ψ)) (f p) p ∂D.boxMeasure : ℝ) * Complex.I := by
  have hb : ∀ li, LocallyIntegrable (convB f li) D.boxMeasure := fun li =>
    ((memLp_comp f li.2).integrable_mul (memLp_comp f li.1)).locallyIntegrable
  have h := unfold_complex T (a := fun _ _ => 0) (b := convB f) (fun _ => locallyIntegrable_zero) hb hψ hc
  have hbox : ∀ Φ, boxTest D (fun _ _ => 0) (convB f) Φ = ∫ p, ShearFlow.convectionDensity Φ (f p) p ∂D.boxMeasure := fun Φ =>
    integral_congr_ae (Eventually.of_forall fun p => by
      simp [testDensity, ShearFlow.convectionDensity, convB, Fintype.sum_prod_type])
  rw [hbox, hbox] at h
  rw [← h, convTest]
  change ∫ p in C.region, _ = _
  rw [region_eq hk]
  exact integral_congr_ae (Eventually.of_forall fun p => by simp [toC, convB, Fintype.sum_prod_type])

theorem linTest_unfold (F : ShearFlow) (hF : F.Admissible) (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe) (ν : ℝ)
    (T : Tiling D v) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (w : Pair D) :
    linTest F ν ψ (fun p => toC (w.fst (D.wrap p))) (fun p => toCMat (w.snd (D.wrap p))) =
      (∫ p, (F.withDomain D).linearDensity ν (w.fst p) (w.snd p) (repeated v (rePart ψ) p) (gradient (repeated v (rePart ψ)) p) p
          ∂D.boxMeasure : ℝ)
        + (∫ p, (F.withDomain D).linearDensity ν (w.fst p) (w.snd p) (repeated v (imPart ψ) p) (gradient (repeated v (imPart ψ)) p) p
          ∂D.boxMeasure : ℝ) * Complex.I := by
  have hF' := admissible_withDomain F hF hD hk
  have h := unfold_complex T (a := linA (F.withDomain D) w) (b := linB (F.withDomain D) ν w)
    (fun i => (memLp_linA _ hF' w i).locallyIntegrable one_le_two)
    (fun ji => ((memLp_entry' w.snd ji).const_mul (-ν)).locallyIntegrable one_le_two) hψ hc
  have hbox : ∀ Φ, boxTest D (linA (F.withDomain D) w) (linB (F.withDomain D) ν w) Φ =
      ∫ p, (F.withDomain D).linearDensity ν (w.fst p) (w.snd p) (Φ p) (gradient Φ p) p ∂D.boxMeasure := fun Φ =>
    integral_congr_ae (Eventually.of_forall fun p => linear_split ν ((F.withDomain D).base p) (F.withDomain D).rotation
      (fun j => partialD j (F.withDomain D).base p) (w.fst p) (w.snd p) (Φ p) (gradient Φ p))
  rw [hbox, hbox] at h
  rw [← h, linTest]
  change ∫ p in F.domain.region, _ = _
  rw [region_eq hk]
  refine setIntegral_congr_fun D.isOpen_region.measurableSet fun q hq => ?_
  have h₁ : (F.withDomain D).base (D.wrap q) = F.base q := by
    rw [← base_withDomain F hk]
    exact base_wrap (F.withDomain D) q
  have h₂ : ∀ j, partialD j (F.withDomain D).base (D.wrap q) = partialD j F.base q := fun j => by
    rw [← base_withDomain F hk]
    exact partialD_base_wrap (F.withDomain D) hF' hq j
  refine (linear_splitC ν (F.base q) F.rotation (fun j => partialD j F.base q) (w.fst (D.wrap q)) (w.snd (D.wrap q)) (ψ q)
    (gradientC ψ q)).trans ?_
  simp only [← h₁, ← h₂]
  rfl

end Functionals

/-- The three functionals of a local test field, applied to a disturbance seen from the place `h`. -/
theorem exists_testFields (F : ShearFlow) (hF : F.Admissible) {D : Domain} (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe)
    {L : ℝ} {φ : Point → CVec} (hφ : IsLocalTest F.domain L φ) (h : ℝ × ℝ) :
    ∃ Φ₁ Φ₂ : Point → Vec, IsTestField D Φ₁ ∧ IsTestField D Φ₂ ∧ ∀ w : Pair D,
      pairTest F.domain φ (placeL hD hk L h w).fst =
        (∫ p, inner ℝ (w.fst p) (Φ₁ p) ∂D.boxMeasure : ℝ) + (∫ p, inner ℝ (w.fst p) (Φ₂ p) ∂D.boxMeasure : ℝ) * Complex.I ∧
      (∀ ν, linTest F ν φ (placeL hD hk L h w).fst (placeL hD hk L h w).snd =
        (∫ p, (F.withDomain D).linearDensity ν (w.fst p) (w.snd p) (Φ₁ p) (gradient Φ₁ p) p ∂D.boxMeasure : ℝ)
          + (∫ p, (F.withDomain D).linearDensity ν (w.fst p) (w.snd p) (Φ₂ p) (gradient Φ₂ p) p ∂D.boxMeasure : ℝ) * Complex.I) ∧
      convTest F.domain φ (placeL hD hk L h w).fst (placeL hD hk L h w).fst =
        (∫ p, ShearFlow.convectionDensity Φ₁ (w.fst p) p ∂D.boxMeasure : ℝ)
          + (∫ p, ShearFlow.convectionDensity Φ₂ (w.fst p) p ∂D.boxMeasure : ℝ) * Complex.I := by
  obtain ⟨ι, v, T⟩ := exists_tiling hD
  have hψ := (isFreeTest_of_local hφ).seen h
  refine ⟨_, _, hψ.isTestField_re hk T, hψ.isTestField_im hk T, fun w => ?_⟩
  obtain ⟨h₁, h₂⟩ := placeL_ae hD hk L h w
  refine ⟨?_, fun ν => ?_, ?_⟩
  · rw [pairTest_congr hφ h₁, pairTest_seen, pairTest_unfold hk T hψ.smooth hψ.compact]
  · rw [linTest_congr F ν hφ h₁ h₂, linTest_seen F hF ν h hφ.smooth, linTest_unfold F hF hD hk ν T hψ.smooth hψ.compact]
  · rw [convTest_congr hφ h₁, convTest_seen _ h hφ.smooth, convTest_unfold hk T hψ.smooth hψ.compact]

end ShearStability.LocalEq
