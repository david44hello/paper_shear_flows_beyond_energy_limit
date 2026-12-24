-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Compactness
public import ShearStability.Concrete.Forms
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Test fields form a linear space, dense in `H` and `V`, and `V` is compactly embedded in `H`
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ## Linear operations on test fields -/

theorem Domain.Repeats.zero (D : Domain) : D.Repeats (0 : Point → Vec) := by
  cases D <;> simp [Domain.Repeats, HasCompactSupport.zero]

theorem Domain.Repeats.add {D : Domain} {φ ψ : Point → Vec} (hφ : D.Repeats φ) (hψ : D.Repeats ψ) :
    D.Repeats (φ + ψ) := by
  cases D with
  | channel Lx Lz => exact ⟨fun p => by simp [hφ.1 p, hψ.1 p], fun p => by simp [hφ.2 p, hψ.2 p]⟩
  | pipe Lx => exact fun p => by simp [hφ p, hψ p]
  | infiniteChannel => exact HasCompactSupport.add hφ hψ
  | infinitePipe => exact HasCompactSupport.add hφ hψ

theorem Domain.Repeats.smul {D : Domain} {φ : Point → Vec} (c : ℝ) (hφ : D.Repeats φ) : D.Repeats (c • φ) := by
  cases D with
  | channel Lx Lz => exact ⟨fun p => by simp [hφ.1 p], fun p => by simp [hφ.2 p]⟩
  | pipe Lx => exact fun p => by simp [hφ p]
  | infiniteChannel => exact HasCompactSupport.comp_left (g := fun x : Vec => c • x) hφ (smul_zero c)
  | infinitePipe => exact HasCompactSupport.comp_left (g := fun x : Vec => c • x) hφ (smul_zero c)

theorem gradient_apply (φ : Point → Vec) (p : Point) (j i : Fin 3) :
    gradient φ p (j, i) = partialD j (fun x => φ x i) p := rfl

theorem divergence_eq_sum_gradient (φ : Point → Vec) (p : Point) : divergence φ p = ∑ j, gradient φ p (j, j) := rfl

theorem differentiableAt_component {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) (p : Point) :
    DifferentiableAt ℝ (fun x => φ x i) p :=
  ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).differentiable.comp (hφ.differentiable (by simp))) p

theorem gradient_zero : gradient (0 : Point → Vec) = 0 := by
  funext p
  ext ⟨j, i⟩
  simp [gradient_apply, partialD]

theorem gradient_add {φ ψ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    gradient (φ + ψ) = gradient φ + gradient ψ := by
  funext p
  ext ⟨j, i⟩
  have h := fderiv_fun_add (differentiableAt_component hφ i p) (differentiableAt_component hψ i p)
  simp only [gradient_apply, partialD, Pi.add_apply, PiLp.add_apply]
  rw [h]
  rfl

theorem gradient_smul {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) : gradient (c • φ) = c • gradient φ := by
  funext p
  ext ⟨j, i⟩
  have h := fderiv_fun_const_smul (differentiableAt_component hφ i p) c
  simp only [gradient_apply, partialD, Pi.smul_apply, PiLp.smul_apply]
  rw [h]
  rfl

theorem IsTestField.zero (D : Domain) : IsTestField D (0 : Point → Vec) where
  smooth := contDiff_const
  repeats := Domain.Repeats.zero D
  divergence_eq_zero p := by simp [divergence_eq_sum_gradient, gradient_zero]
  zero_near_walls := ⟨0, one_pos, fun _ _ => rfl⟩

theorem IsTestField.add {D : Domain} {φ ψ : Point → Vec} (hφ : IsTestField D φ) (hψ : IsTestField D ψ) :
    IsTestField D (φ + ψ) where
  smooth := hφ.smooth.add hψ.smooth
  repeats := hφ.repeats.add hψ.repeats
  divergence_eq_zero p := by
    have h₁ := hφ.divergence_eq_zero p
    have h₂ := hψ.divergence_eq_zero p
    rw [divergence_eq_sum_gradient] at *
    simp only [gradient_add hφ.smooth hψ.smooth, Pi.add_apply, PiLp.add_apply, Finset.sum_add_distrib, h₁, h₂, add_zero]
  zero_near_walls := by
    obtain ⟨ρ₁, h₁, hz₁⟩ := hφ.zero_near_walls
    obtain ⟨ρ₂, h₂, hz₂⟩ := hψ.zero_near_walls
    refine ⟨max ρ₁ ρ₂, max_lt h₁ h₂, fun p hp => ?_⟩
    simp [hz₁ p ((le_max_left _ _).trans hp), hz₂ p ((le_max_right _ _).trans hp)]

theorem IsTestField.smul {D : Domain} {φ : Point → Vec} (c : ℝ) (hφ : IsTestField D φ) : IsTestField D (c • φ) where
  smooth := contDiff_const.smul hφ.smooth
  repeats := hφ.repeats.smul c
  divergence_eq_zero p := by
    have h₁ := hφ.divergence_eq_zero p
    rw [divergence_eq_sum_gradient] at *
    simp only [gradient_smul hφ.smooth, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, h₁, mul_zero]
  zero_near_walls := by
    obtain ⟨ρ₁, h₁, hz₁⟩ := hφ.zero_near_walls
    exact ⟨ρ₁, h₁, fun p hp => by simp [hz₁ p hp]⟩

/-! ## The space of test pairs -/

/-- The pairs `(φ, ∇φ)` of test fields. -/
noncomputable def testPairs (D : Domain) : Submodule ℝ (Pair D) where
  carrier := {w | ∃ φ, IsTestField D φ ∧ w.fst =ᵐ[D.boxMeasure] φ ∧ w.snd =ᵐ[D.boxMeasure] gradient φ}
  zero_mem' := by
    refine ⟨0, IsTestField.zero D, ?_, ?_⟩
    · exact Lp.coeFn_zero _ _ _
    · rw [gradient_zero]
      exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro w₁ w₂ ⟨φ, hφ, h₁, h₂⟩ ⟨ψ, hψ, h₃, h₄⟩
    refine ⟨φ + ψ, hφ.add hψ, ?_, ?_⟩
    · exact (Lp.coeFn_add _ _).trans (h₁.add h₃)
    · rw [gradient_add hφ.smooth hψ.smooth]
      exact (Lp.coeFn_add _ _).trans (h₂.add h₄)
  smul_mem' := by
    rintro c w ⟨φ, hφ, h₁, h₂⟩
    refine ⟨c • φ, hφ.smul c, ?_, ?_⟩
    · exact (Lp.coeFn_smul _ _).trans (h₁.const_smul c)
    · rw [gradient_smul hφ.smooth]
      exact (Lp.coeFn_smul _ _).trans (h₂.const_smul c)

theorem mem_testPairs {D : Domain} {w : Pair D} : w ∈ testPairs D ↔
    ∃ φ, IsTestField D φ ∧ w.fst =ᵐ[D.boxMeasure] φ ∧ w.snd =ᵐ[D.boxMeasure] gradient φ := Iff.rfl

theorem spaceV_eq_closure (D : Domain) : spaceV D = (testPairs D).topologicalClosure :=
  congrArg Submodule.topologicalClosure (Submodule.span_eq (testPairs D))

theorem testPairs_le_spaceV (D : Domain) : testPairs D ≤ spaceV D := by
  rw [spaceV_eq_closure]
  exact Submodule.le_topologicalClosure _

/-- The pair of a test field. -/
theorem IsTestField.exists_pair {D : Domain} (hper : D.IsPeriodic) {φ : Point → Vec} (hφ : IsTestField D φ) :
    ∃ w ∈ testPairs D, w.fst =ᵐ[D.boxMeasure] φ ∧ w.snd =ᵐ[D.boxMeasure] gradient φ := by
  obtain ⟨h₁, h₂⟩ := hφ.memLp hper
  exact ⟨WithLp.toLp 2 (h₁.toLp φ, h₂.toLp (gradient φ)), ⟨φ, hφ, h₁.coeFn_toLp, h₂.coeFn_toLp⟩,
    h₁.coeFn_toLp, h₂.coeFn_toLp⟩

/-! ## Completeness -/

instance instCompleteSpaceSpaceH (D : Domain) : CompleteSpace (spaceH D) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

instance instCompleteSpaceSpaceV (D : Domain) : CompleteSpace (spaceV D) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem isClosed_spaceH (D : Domain) : IsClosed (spaceH D : Set (L2Vec D)) :=
  Submodule.isClosed_topologicalClosure _

theorem isClosed_spaceV (D : Domain) : IsClosed (spaceV D : Set (Pair D)) :=
  Submodule.isClosed_topologicalClosure _

/-! ## The embedding -/

/-- The velocity field of a pair of `V` lies in `H`. -/
theorem fst_mem_spaceH {D : Domain} {w : Pair D} (hw : w ∈ spaceV D) : w.fst ∈ spaceH D := by
  have hle : spaceV D ≤ (spaceH D).comap (WithLp.fstL 2 ℝ (L2Vec D) (L2Mat D)).toLinearMap := by
    rw [spaceV_eq_closure]
    refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · rintro w ⟨φ, hφ, h₁, -⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, h₁⟩)
    · exact (isClosed_spaceH D).preimage (WithLp.fstL 2 ℝ (L2Vec D) (L2Mat D)).continuous
  exact hle hw

/-- The embedding of `V` in `H`. -/
noncomputable def embVH (D : Domain) : spaceV D →L[ℝ] spaceH D :=
  ((WithLp.fstL 2 ℝ (L2Vec D) (L2Mat D)).comp (spaceV D).subtypeL).codRestrict (spaceH D)
    fun w => fst_mem_spaceH w.2

@[simp]
theorem coe_embVH {D : Domain} (w : spaceV D) : (embVH D w : L2Vec D) = (w : Pair D).fst := rfl

theorem norm_embVH {D : Domain} (w : spaceV D) : ‖embVH D w‖ = ‖(w : Pair D).fst‖ := rfl

theorem denseRange_embVH {D : Domain} (hper : D.IsPeriodic) : DenseRange (embVH D) := by
  have hle : spaceH D ≤ ((LinearMap.range (embVH D).toLinearMap).map (spaceH D).subtype).topologicalClosure := by
    refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
    rintro f ⟨φ, hφ, hf⟩
    obtain ⟨w, hw, h₁, -⟩ := hφ.exists_pair hper
    refine ⟨embVH D ⟨w, testPairs_le_spaceV D hw⟩, ⟨_, rfl⟩, ?_⟩
    exact Lp.ext (h₁.trans hf.symm)
  rw [DenseRange, Subtype.dense_iff]
  exact hle

/-- The test pairs as a subspace of `V`. -/
noncomputable def testV (D : Domain) : Submodule ℝ (spaceV D) := (testPairs D).comap (spaceV D).subtype

theorem mem_testV {D : Domain} {w : spaceV D} : w ∈ testV D ↔ ∃ φ, IsTestField D φ ∧
    (w : Pair D).fst =ᵐ[D.boxMeasure] φ ∧ (w : Pair D).snd =ᵐ[D.boxMeasure] gradient φ := Iff.rfl

theorem dense_testV (D : Domain) : Dense (testV D : Set (spaceV D)) := by
  rw [Subtype.dense_iff]
  have himage : ((↑) : spaceV D → Pair D) '' (testV D : Set (spaceV D)) = testPairs D := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · exact fun hw => ⟨⟨w, testPairs_le_spaceV D hw⟩, hw, rfl⟩
  intro w hw
  rw [SetLike.mem_coe, spaceV_eq_closure] at hw
  exact closure_mono himage.ge hw

/-! ## Compactness and Poincaré's inequality on `V` -/

/-- A set of a metric space in which every sequence has a convergent subsequence has a compact closure. -/
theorem isCompact_closure_of_subseq {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (h : ∀ x : ℕ → X, (∀ n, x n ∈ A) → ∃ (a : X) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (x ∘ s) atTop (𝓝 a)) :
    IsCompact (closure A) := by
  refine IsSeqCompact.isCompact fun y hy => ?_
  have hclose : ∀ n : ℕ, ∃ x ∈ A, dist (y n) x < 1 / ((n : ℝ) + 1) := fun n =>
    Metric.mem_closure_iff.1 (hy n) _ Nat.one_div_pos_of_nat
  choose x hx hdist using hclose
  obtain ⟨a, s, hs, hlim⟩ := h x hx
  refine ⟨a, mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hx (s n)), s, hs, ?_⟩
  have hzero : Tendsto (fun n => dist ((x ∘ s) n) ((y ∘ s) n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs.tendsto_atTop)
    rw [dist_comm]
    exact (hdist (s n)).le
  exact (tendsto_iff_of_dist hzero).1 hlim

theorem isCompactOperator_embVH {D : Domain} (hD : D.PosPeriods) (hper : D.IsPeriodic) :
    IsCompactOperator (embVH D) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (embVH D).toLinearMap one_pos).2 ?_
  refine isCompact_closure_of_subseq fun x hx => ?_
  choose w hw hwx using hx
  obtain ⟨f, s, hs, hlim⟩ := exists_subseq_tendsto_fst D hD hper (fun n => (w n : Pair D)) (fun n => (w n).2)
    fun n => by simpa using hw n
  have hmem : f ∈ spaceH D :=
    (isClosed_spaceH D).mem_of_tendsto hlim (Eventually.of_forall fun n => fst_mem_spaceH (w (s n)).2)
  refine ⟨⟨f, hmem⟩, s, hs, tendsto_subtype_rng.2 ?_⟩
  refine hlim.congr fun n => ?_
  rw [Function.comp_apply, ← hwx (s n)]
  rfl

theorem norm_sq_le_snd {D : Domain} (hD : D.PosPeriods) (hper : D.IsPeriodic) {w : Pair D} (hw : w ∈ spaceV D) :
    1 / 5 * ‖w‖ ^ 2 ≤ ‖w.snd‖ ^ 2 := by
  have h := poincare D hD hper hw
  have h2 : ‖w.fst‖ ^ 2 ≤ (2 * ‖w.snd‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith [mul_pow 2 ‖w.snd‖ 2]

end ShearStability
