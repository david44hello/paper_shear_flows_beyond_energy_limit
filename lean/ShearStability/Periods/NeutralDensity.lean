-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.UnitForms
public import ShearStability.Periods.Motion
public import ShearStability.Periods.LocalMotion

/-!
# One density for the critical equation and for the skew part, and its invariance under the motions
-/

@[expose] public section

namespace ShearStability.NoNeutral

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-! ## Rotations preserve products -/

section Turn

variable (C : Domain) (h : ℝ × ℝ)

theorem sum_turn (f g : CVec) : ∑ i, C.turn h f i * C.turn h g i = ∑ i, f i * g i := by
  have h1 := LocalEq.sum_rotateVec (LocalEq.angle C h) (C.turn h f) g
  rw [← LocalEq.turn_eq, ← LocalEq.angle_neg, ← LocalEq.turn_eq, C.turn_neg_turn] at h1
  exact h1.symm

theorem turnMat_eq_turn (G : CMat) (j i : Fin 3) :
    C.turnMat h G (j, i) = C.turn h (WithLp.toLp 2 fun j' => C.turn h (WithLp.toLp 2 fun i' => G (j', i')) i) j := by
  rw [Domain.turnMat_apply, Domain.turn_apply]
  refine Finset.sum_congr rfl fun j' _ => ?_
  change _ = _ * C.turn h (WithLp.toLp 2 fun i' => G (j', i')) i
  rw [Domain.turn_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i' _ => by push_cast; ring

theorem sum_turnMat (G H : CMat) : ∑ ji, C.turnMat h G ji * C.turnMat h H ji = ∑ ji, G ji * H ji := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [turnMat_eq_turn, sum_turn]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => sum_turn C h (WithLp.toLp 2 fun i' => G (j, i')) (WithLp.toLp 2 fun i' => H (j, i'))

theorem mat_ext_of_sum {G G' : CMat} (hG : ∀ H : CMat, ∑ ji, G ji * H ji = ∑ ji, G' ji * H ji) : G = G' := by
  ext ji
  have h1 := hG (WithLp.toLp 2 fun x => if x = ji then 1 else 0)
  simpa using h1

theorem turnMat_neg_turnMat (G : CMat) : C.turnMat (-h) (C.turnMat h G) = G := by
  refine mat_ext_of_sum fun H => ?_
  have h1 := LocalEq.sum_rotateMat (LocalEq.angle C h) (C.turnMat h G) H
  rw [← LocalEq.turnMat_eq, ← LocalEq.angle_neg, ← LocalEq.turnMat_eq, sum_turnMat] at h1
  exact h1

theorem turnMat_turnMat_neg (G : CMat) : C.turnMat h (C.turnMat (-h) G) = G := by
  simpa using turnMat_neg_turnMat C (-h) G

theorem turnMat_smul (c : ℂ) (G : CMat) : C.turnMat h (c • G) = c • C.turnMat h G := by
  ext ⟨j, i⟩
  simp only [Domain.turnMat_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sum_turnMat_zero (G : CMat) (g : CVec) : ∑ i, C.turnMat h G (0, i) * C.turn h g i = ∑ i, G (0, i) * g i := by
  have h1 := LocalEq.sum_rotateMat_zero (LocalEq.angle C h) (C.turnMat h G) g
  rw [← LocalEq.angle_neg, ← LocalEq.turnMat_eq, turnMat_neg_turnMat, ← LocalEq.turn_eq] at h1
  exact h1.symm

theorem turn_zero (f : CVec) : C.turn h f 0 = f 0 := by
  cases C <;> rfl

end Turn

/-! ## The density -/

/-- The weights of the terms of the density. -/
structure Weights : Type where
  α : ℂ
  β : ℂ
  γ : ℂ
  δ : ℂ
  ε : ℂ
  ζ : ℂ

/-- `α ∇f : ∇x + β U ∂_x f · x + γ (f · ∇U) x_x + δ f_x (x · ∇U) + ε q (f_y x_x - f_x x_y) + ζ f · x`. -/
noncomputable def dens (F : ShearFlow) (m : Weights) (f : CVec) (G : CMat) (x : CVec) (y : CMat) (p : Point) : ℂ :=
  m.α * ∑ ji, G ji * y ji + m.β * (F.base p * ∑ i, G (0, i) * x i) + m.γ * ((∑ j, f j * (partialD j F.base p : ℂ)) * x 0)
    + m.δ * (f 0 * ∑ j, x j * (partialD j F.base p : ℂ)) + m.ε * (F.rotation * (f 1 * x 0 - f 0 * x 1)) + m.ζ * ∑ i, f i * x i

variable {F : ShearFlow} {m : Weights}

theorem dens_smul_left (c : ℂ) (f : CVec) (G : CMat) (x : CVec) (y : CMat) (p : Point) :
    dens F m (c • f) (c • G) x y p = c * dens F m f G x y p := by
  simp only [dens, PiLp.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

theorem dens_smul_right (c : ℂ) (f : CVec) (G : CMat) (x : CVec) (y : CMat) (p : Point) :
    dens F m f G (c • x) (c • y) p = c * dens F m f G x y p := by
  simp only [dens, PiLp.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

theorem dens_turn (hF : F.Admissible) (h : ℝ × ℝ) (f : CVec) (G : CMat) (x : CVec) (y : CMat) {p : Point} (hp : p ∈ F.domain.region) :
    dens F m (F.domain.turn h f) (F.domain.turnMat h G) (F.domain.turn h x) (F.domain.turnMat h y) (F.domain.move h p)
      = dens F m f G x y p := by
  have hrot := LocalEq.rotation_turn F hF h (F.domain.turn h f) x
  rw [F.domain.turn_neg_turn] at hrot
  rw [dens, dens, sum_turnMat, sum_turnMat_zero, LocalEq.sum_turn_base F hF h f hp, LocalEq.sum_turn_base F hF h x hp, sum_turn,
    LocalEq.base_move, ← hrot, turn_zero, turn_zero]

/-! ## The density as a bounded form -/

/-- The factor of the test field in the density. -/
noncomputable def coefVec (F : ShearFlow) (m : Weights) (w : Point → CVec) (G : Point → CMat) (p : Point) : CVec :=
  WithLp.toLp 2 fun i => m.β * (G p (0, i) * F.base p) + m.γ * (if i = 0 then ∑ j, w p j * (partialD j F.base p : ℂ) else 0)
    + m.δ * (w p 0 * partialD i F.base p) + m.ε * F.rotation * (if i = 0 then w p 1 else if i = 1 then -w p 0 else 0) + m.ζ * w p i

theorem dens_eq (w : Point → CVec) (G : Point → CMat) (x : CVec) (y : CMat) (p : Point) :
    dens F m (w p) (G p) x y p = ∑ i, x i * coefVec F m w G p i + ∑ ji, y ji * (m.α • G p) ji := by
  simp only [dens, coefVec, PiLp.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
    one_ne_zero, Fin.reduceEq]
  ring

variable {L : ℝ} {w : Point → CVec} {G : Point → CMat}

theorem memLp_mul_bounded (hF : F.Admissible) {f : Point → ℂ} (hf : MemLp f 2 (F.domain.windowMeasure L)) :
    MemLp (fun p => f p * (F.base p : ℂ)) 2 (F.domain.windowMeasure L) ∧
      ∀ j, MemLp (fun p => f p * (partialD j F.base p : ℂ)) 2 (F.domain.windowMeasure L) := by
  have hmeas : ∀ {b : Point → ℝ}, ContinuousOn b F.domain.region → AEStronglyMeasurable (fun p => (b p : ℂ)) (F.domain.windowMeasure L) :=
    fun hb => (Complex.continuous_ofReal.comp_continuousOn (hb.mono (F.domain.window_subset_region L))).aestronglyMeasurable
      (F.domain.isOpen_window L).measurableSet
  have key : ∀ {b : Point → ℝ} {S : ℝ}, ContinuousOn b F.domain.region → (∀ p ∈ F.domain.region, |b p| ≤ S) →
      MemLp (fun p => f p * (b p : ℂ)) 2 (F.domain.windowMeasure L) := fun {b S} hb hS => by
    refine hf.of_le_mul (c := S) (hf.aestronglyMeasurable.mul (hmeas hb)) ?_
    filter_upwards [ae_restrict_mem (F.domain.isOpen_window L).measurableSet] with p hp
    rw [norm_mul, Complex.norm_real, mul_comm]
    exact mul_le_mul_of_nonneg_right (hS p (F.domain.window_subset_region L hp)) (norm_nonneg _)
  obtain ⟨S, -, hS⟩ := F.exists_base_region_bound hF
  obtain ⟨S', -, hS'⟩ := F.exists_gradient_bound hF
  exact ⟨key (F.contDiffOn_base hF).continuousOn hS, fun j => key (F.continuousOn_partialD_base hF j) fun p hp => hS' p hp j⟩

theorem memLp_apply {ι : Type*} [Fintype ι] {μ : Measure Point} {f : Point → EuclideanSpace ℂ ι} (hf : MemLp f 2 μ) (i : ι) :
    MemLp (fun p => f p i) 2 μ :=
  hf.of_le ((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun _ => PiLp.norm_apply_le _ _)

theorem memLp_coefVec (hF : F.Admissible) (hw : MemLp w 2 (F.domain.windowMeasure L)) (hG : MemLp G 2 (F.domain.windowMeasure L)) :
    MemLp (coefVec F m w G) 2 (F.domain.windowMeasure L) := by
  refine MemLp.of_eval_piLp fun i => ?_
  have h1 := ((memLp_mul_bounded hF (memLp_apply hG (0, i))).1).const_mul m.β
  have h2 : MemLp (fun p => if i = 0 then ∑ j, w p j * (partialD j F.base p : ℂ) else 0) 2 (F.domain.windowMeasure L) := by
    split_ifs
    · exact memLp_finset_sum _ fun j _ => (memLp_mul_bounded hF (memLp_apply hw j)).2 j
    · exact MemLp.zero
  have h3 := ((memLp_mul_bounded hF (memLp_apply hw 0)).2 i).const_mul m.δ
  have h4 : MemLp (fun p => if i = 0 then w p 1 else if i = 1 then -w p 0 else 0) 2 (F.domain.windowMeasure L) := by
    split_ifs
    · exact memLp_apply hw 1
    · exact (memLp_apply hw 0).neg
    · exact MemLp.zero
  exact (((h1.add (h2.const_mul m.γ)).add h3).add (h4.const_mul (m.ε * F.rotation))).add ((memLp_apply hw i).const_mul m.ζ)

theorem integrable_dens (hF : F.Admissible) (hw : MemLp w 2 (F.domain.windowMeasure L)) (hG : MemLp G 2 (F.domain.windowMeasure L))
    {x : Point → CVec} {y : Point → CMat} (hx : MemLp x 2 (F.domain.windowMeasure L)) (hy : MemLp y 2 (F.domain.windowMeasure L)) :
    Integrable (fun p => dens F m (w p) (G p) (x p) (y p) p) (F.domain.windowMeasure L) := by
  simp only [dens_eq]
  exact (integrable_dot hx (memLp_coefVec hF hw hG)).add (integrable_dot hy (hG.const_smul m.α))

/-- The integral of the density over the window is a bounded linear functional of the test pair. -/
theorem exists_densForm (hF : F.Admissible) (m : Weights) (hw : MemLp w 2 (F.domain.windowMeasure L))
    (hG : MemLp G 2 (F.domain.windowMeasure L)) :
    ∃ ℓ : WinPair F.domain L →L[ℂ] ℂ, ∀ x y, MemLp x 2 (F.domain.windowMeasure L) → MemLp y 2 (F.domain.windowMeasure L) →
      ℓ (winOf F.domain L x y) = ∫ p in F.domain.window L, dens F m (w p) (G p) (x p) (y p) p := by
  have m1 : MemLp (coefVec F m w G) 2 (F.domain.windowMeasure L) := memLp_coefVec hF hw hG
  have m2 : MemLp (fun p => m.α • G p) 2 (F.domain.windowMeasure L) := hG.const_smul m.α
  obtain ⟨a, ha⟩ := exists_dotForm m1
  obtain ⟨b, hb⟩ := exists_dotForm m2
  refine ⟨a.comp (WithLp.fstL 2 ℂ _ _) + b.comp (WithLp.sndL 2 ℂ _ _), fun x y hx hy => ?_⟩
  obtain ⟨e1, e2⟩ := winOf_ae hx hy
  simp only [dens_eq]
  have s1 : ∫ p in F.domain.window L, (∑ i, x p i * coefVec F m w G p i + ∑ ji, y p ji * (m.α • G p) ji) =
      (∫ p in F.domain.window L, ∑ i, x p i * coefVec F m w G p i) + ∫ p in F.domain.window L, ∑ ji, y p ji * (m.α • G p) ji :=
    integral_add (integrable_dot hx m1) (integrable_dot hy m2)
  have r1 : a (winOf F.domain L x y).fst = ∫ p in F.domain.window L, ∑ i, x p i * coefVec F m w G p i := by
    rw [ha]; exact integral_congr_ae (e1.mono fun p hp => by simp only [hp])
  have r2 : b (winOf F.domain L x y).snd = ∫ p in F.domain.window L, ∑ ji, y p ji * (m.α • G p) ji := by
    rw [hb]; exact integral_congr_ae (e2.mono fun p hp => by simp only [hp])
  rw [s1, ← r1, ← r2]
  rfl

/-! ## The density along the motions -/

variable {k : ℝ × ℝ}

theorem weak_move_ae {C : Domain} (hw : IsWeakWave C k w G) (h : ℝ × ℝ) : ∀ᵐ p ∂volume.restrict C.region,
    w (C.move h p) = phaseOf k h • C.turn h (w p) ∧ G (C.move h p) = phaseOf k h • C.turnMat h (G p) := by
  filter_upwards [hw.seen_ae h] with p hp
  obtain ⟨h1, h2⟩ := hp
  constructor
  · rw [← C.turn_smul, ← h1, Domain.seen, C.turn_turn_neg]
  · rw [← turnMat_smul, ← h2, Domain.seenMat, turnMat_turnMat_neg]

theorem dens_move (hF : F.Admissible) (hw : IsWeakWave F.domain k w G) (h : ℝ × ℝ) (x : Point → CVec) (y : Point → CMat) :
    ∀ᵐ p ∂volume.restrict F.domain.region,
      dens F m (w (F.domain.move h p)) (G (F.domain.move h p)) (x (F.domain.move h p)) (y (F.domain.move h p)) (F.domain.move h p) =
        phaseOf k h * dens F m (w p) (G p) (F.domain.seen h x p) (F.domain.seenMat h y p) p := by
  filter_upwards [weak_move_ae hw h, ae_restrict_mem F.domain.isOpen_region.measurableSet] with p hp hreg
  rw [hp.1, hp.2, dens_smul_left, ← dens_turn hF h (w p) (G p) _ _ hreg, Domain.seen, Domain.seenMat, F.domain.turn_turn_neg,
    turnMat_turnMat_neg]

theorem phase_mul_neg (k h : ℝ × ℝ) : phaseOf k h * phaseOf (-k) h = 1 := by
  rw [phaseOf, phaseOf, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  simp only [Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

/-- If the integral over the cross-section vanishes, the integral over every window vanishes. -/
theorem window_eq_zero (hF : F.Admissible) (hw : IsWeakWave F.domain k w G) {χ : Point → CVec} (hχ : IsWaveField F.domain (-k) χ)
    (h0 : ∫ p in F.domain.unitCell, dens F m (w p) (G p) (χ p) (gradientC χ p) p = 0) {L : ℝ} (hL : 0 < L) :
    ∫ p in F.domain.window L, dens F m (w p) (G p) (χ p) (gradientC χ p) p = 0 := by
  have hint : ∀ L, IntegrableOn (fun p => dens F m (w p) (G p) (χ p) (gradientC χ p) p) (F.domain.window L) := fun L =>
    integrable_dens hF (hw.1 L).1 (hw.1 L).2 (memLp_window_of_continuous _ _ hχ.smooth.continuous) (memLp_gradientC hχ.smooth)
  have hloc : LocallyIntegrableOn (fun p => dens F m (w p) (G p) (χ p) (gradientC χ p) p) {p | F.domain.height p < 1} := by
    intro p hp
    let R : ℝ := |p.1| + |p.2.2| + 1
    have hmem : p ∈ F.domain.window R :=
      ⟨by have := abs_nonneg p.2.2; simp only [R]; linarith, hp, fun _ => by have := abs_nonneg p.1; simp only [R]; linarith⟩
    exact ⟨F.domain.window R, mem_nhdsWithin_of_mem_nhds ((F.domain.isOpen_window R).mem_nhds hmem), hint R⟩
  have hinv : ∀ h, ∀ᵐ p ∂volume.restrict {p | F.domain.height p < 1},
      dens F m (w (F.domain.move h p)) (G (F.domain.move h p)) (χ (F.domain.move h p)) (gradientC χ (F.domain.move h p))
        (F.domain.move h p) = dens F m (w p) (G p) (χ p) (gradientC χ p) p := fun h => by
    filter_upwards [dens_move (m := m) hF hw h χ (gradientC χ)] with p hp
    rw [hp, (hχ.seen_eq h p).1, (hχ.seen_eq h p).2, dens_smul_right, ← mul_assoc, phase_mul_neg, one_mul]
  rw [(integral_window_eq_unit F.domain hL hloc hinv (hint L)).2, h0, smul_zero]

end ShearStability.NoNeutral
