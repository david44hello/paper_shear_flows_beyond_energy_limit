-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.System
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# A field of `V` is determined by its values
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

private theorem exists_box_cell {D : Domain} (hD : D.PosPeriods) (hper : D.IsPeriodic) :
    ∃ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ, a₀ ≤ b₀ ∧ a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧
      D.cell ⊆ box a₀ b₀ a₁ b₁ a₂ b₂ ∧
      (∀ y z, (a₀, y, z) ∉ D.cell ∧ (b₀, y, z) ∉ D.cell) ∧
      (∀ x z, (x, a₁, z) ∉ D.cell ∧ (x, b₁, z) ∉ D.cell) ∧
      (∀ x y, (x, y, a₂) ∉ D.cell ∧ (x, y, b₂) ∉ D.cell) := by
  cases D with
  | channel Lx Lz =>
    refine ⟨0, Lx, -1, 1, 0, Lz, hD.1.le, by norm_num, hD.2.le, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases hp with ⟨h1, h2, h3⟩
      exact ⟨h1, abs_lt.mp h2, h3⟩
    · intro y z
      simp [Domain.cell]
    · intro x z
      simp [Domain.cell]
    · intro x y
      simp [Domain.cell]
  | pipe Lx =>
    refine ⟨0, Lx, -1, 1, -1, 1, hD.le, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases hp with ⟨h1, h2⟩
      refine ⟨h1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        nlinarith [sq_nonneg (p.2.1 + 1), sq_nonneg (p.2.1 - 1),
          sq_nonneg (p.2.2 + 1), sq_nonneg (p.2.2 - 1), sq_nonneg p.2.1, sq_nonneg p.2.2]
    · intro y z
      simp [Domain.cell]
    · intro x z
      constructor <;> intro h <;> simp only [Domain.cell, mem_setOf_eq] at h <;> nlinarith [sq_nonneg z]
    · intro x y
      constructor <;> intro h <;> simp only [Domain.cell, mem_setOf_eq] at h <;> nlinarith [sq_nonneg y]
  | infiniteChannel => exact False.elim hper
  | infinitePipe => exact False.elim hper

private theorem eventuallyEq_zero_of_notMem_tsupport {ψ : Point → ℝ} {p : Point} (hp : p ∉ tsupport ψ) :
    ψ =ᶠ[𝓝 p] fun _ => 0 := by
  unfold tsupport at hp
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp] with q hq
  by_contra hne
  exact hq (subset_closure hne)

private theorem partialD_mul {f g : Point → ℝ} {p : Point}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (j : Fin 3) :
    partialD j (fun x => f x * g x) p = partialD j f p * g p + f p * partialD j g p := by
  have h := congrArg (fun L => L (axis j)) (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at h
  exact h.trans (by unfold partialD; ring)

private theorem integral_partialD_mul_eq_neg {D : Domain} (hD : D.PosPeriods) (hper : D.IsPeriodic)
    {f ψ : Point → ℝ} (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ D.cell) (j : Fin 3) :
    ∫ p, partialD j f p * ψ p ∂D.boxMeasure = -∫ p, f p * partialD j ψ p ∂D.boxMeasure := by
  obtain ⟨a₀, b₀, a₁, b₁, a₂, b₂, h₀, h₁, h₂, hsub, hx, hy, hz⟩ := exists_box_cell hD hper
  have hzero : ∀ {p : Point}, p ∉ D.cell → f p * ψ p = 0 := by
    intro p hp
    have hψ0 : ψ p = 0 := (eventuallyEq_zero_of_notMem_tsupport fun h => hp (hsupp h)).self_of_nhds
    simp [hψ0]
  have hderiv_zero : ∀ {p : Point}, p ∉ D.cell → partialD j (fun x => f x * ψ x) p = 0 := by
    intro p hp
    refine partialD_eq_zero_of_eventuallyEq ?_ j
    exact (eventuallyEq_zero_of_notMem_tsupport fun h => hp (hsupp h)).mono fun q hq => by simp [hq]
  have hbox0 : ∫ p in box a₀ b₀ a₁ b₁ a₂ b₂, partialD j (fun x => f x * ψ x) p = 0 := by
    refine integral_box_partialD_eq_zero (hf.mul hψ) h₀ h₁ h₂ ?_ ?_ ?_ j
    · intro y z; rw [hzero (hx y z).2, hzero (hx y z).1]
    · intro x z; rw [hzero (hy x z).2, hzero (hy x z).1]
    · intro x y; rw [hzero (hz x y).2, hzero (hz x y).1]
  have hbox_meas : MeasurableSet (box a₀ b₀ a₁ b₁ a₂ b₂) :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have heq_ind : (box a₀ b₀ a₁ b₁ a₂ b₂).indicator (partialD j fun x => f x * ψ x) =
      D.cell.indicator (partialD j fun x => f x * ψ x) := by
    ext p
    by_cases hp : p ∈ D.cell
    · simp [Set.indicator, hp, hsub hp]
    · simp [Set.indicator, hp, hderiv_zero hp]
  have hint0 : ∫ p, partialD j (fun x => f x * ψ x) p ∂D.boxMeasure = 0 := by
    change ∫ p in D.cell, partialD j (fun x => f x * ψ x) p = 0
    rw [← integral_indicator D.measurableSet_cell, ← heq_ind, integral_indicator hbox_meas]
    exact hbox0
  haveI : IsFiniteMeasure D.boxMeasure := isFiniteMeasure_boxMeasure hper
  have hint1 : Integrable (fun p => partialD j f p * ψ p) D.boxMeasure :=
    (memLp_of_continuous hper ((continuous_partialD hf j).mul hψ.continuous)).integrable (by norm_num)
  have hint2 : Integrable (fun p => f p * partialD j ψ p) D.boxMeasure :=
    (memLp_of_continuous hper (hf.continuous.mul (continuous_partialD hψ j))).integrable (by norm_num)
  have hsum : ∫ p, partialD j f p * ψ p ∂D.boxMeasure + ∫ p, f p * partialD j ψ p ∂D.boxMeasure = 0 := by
    rw [← integral_add hint1 hint2]
    have hfun : (fun p => partialD j f p * ψ p + f p * partialD j ψ p) =
        partialD j (fun x => f x * ψ x) := by
      ext p
      exact (partialD_mul (hf.differentiable (by simp) p) (hψ.differentiable (by simp) p) j).symm
    rw [hfun]
    exact hint0
  linarith

private theorem inner_basis_mat (j i : Fin 3) (G : Mat) :
    inner ℝ G (WithLp.toLp 2 fun idx : Fin 3 × Fin 3 => if idx = (j, i) then (1 : ℝ) else 0) = G (j, i) := by
  rw [inner_eq_sum_mul]
  simp [mul_ite]

private theorem inner_basis_vec (i : Fin 3) (v : Vec) :
    inner ℝ v (WithLp.toLp 2 fun idx : Fin 3 => if idx = i then (1 : ℝ) else 0) = v i := by
  rw [inner_eq_sum_mul]
  simp [mul_ite]

private theorem integral_snd_mul_eq_neg_fst_mul {D : Domain} (hD : D.PosPeriods) (hper : D.IsPeriodic)
    {ψ : Point → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ D.cell) (j i : Fin 3)
    {w : Pair D} (hw : w ∈ spaceV D) :
    ∫ p, w.snd p (j, i) * ψ p ∂D.boxMeasure = -∫ p, w.fst p i * partialD j ψ p ∂D.boxMeasure := by
  let eMat : Mat := WithLp.toLp 2 fun idx : Fin 3 × Fin 3 => if idx = (j, i) then (1 : ℝ) else 0
  let eVec : Vec := WithLp.toLp 2 fun idx : Fin 3 => if idx = i then (1 : ℝ) else 0
  have hkMat : MemLp (fun p => ψ p • eMat) 2 D.boxMeasure :=
    memLp_of_continuous hper (hψ.continuous.smul continuous_const)
  have hkVec : MemLp (fun p => partialD j ψ p • eVec) 2 D.boxMeasure :=
    memLp_of_continuous hper ((continuous_partialD hψ j).smul continuous_const)
  let KMat : L2Mat D := hkMat.toLp (fun p => ψ p • eMat)
  let KVec : L2Vec D := hkVec.toLp (fun p => partialD j ψ p • eVec)
  have hinner_snd : ∀ v : Pair D, inner ℝ v.snd KMat = ∫ p, v.snd p (j, i) * ψ p ∂D.boxMeasure := by
    intro v
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hkMat.coeFn_toLp] with p hp
    rw [hp, real_inner_smul_right, inner_basis_mat, mul_comm]
  have hinner_fst : ∀ v : Pair D, inner ℝ v.fst KVec = ∫ p, v.fst p i * partialD j ψ p ∂D.boxMeasure := by
    intro v
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hkVec.coeFn_toLp] with p hp
    rw [hp, real_inner_smul_right, inner_basis_vec, mul_comm]
  rw [← hinner_snd w, ← hinner_fst w]
  have hclosed : IsClosed {v : Pair D | inner ℝ v.snd KMat = -inner ℝ v.fst KVec} :=
    isClosed_eq ((WithLp.sndL 2 ℝ (L2Vec D) (L2Mat D)).continuous.inner continuous_const)
      ((WithLp.fstL 2 ℝ (L2Vec D) (L2Mat D)).continuous.inner continuous_const).neg
  rw [spaceV_eq_closure] at hw
  refine closure_minimal ?_ hclosed hw
  rintro v ⟨φ, hφ, h1, h2⟩
  change inner ℝ v.snd KMat = -inner ℝ v.fst KVec
  rw [hinner_snd v, hinner_fst v]
  have hLHS : ∫ p, v.snd p (j, i) * ψ p ∂D.boxMeasure =
      ∫ p, partialD j (fun x => φ x i) p * ψ p ∂D.boxMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [h2] with p hp
    rw [hp, gradient_apply]
  have hRHS : ∫ p, v.fst p i * partialD j ψ p ∂D.boxMeasure =
      ∫ p, φ p i * partialD j ψ p ∂D.boxMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [h1] with p hp
    rw [hp]
  rw [hLHS, hRHS]
  exact integral_partialD_mul_eq_neg hD hper (contDiff_component hφ.smooth i) hψ hsupp j

private theorem setIntegral_snd_smul_eq_zero {D : Domain} (hD : D.PosPeriods) (hper : D.IsPeriodic)
    {w : Pair D} (hw : w ∈ spaceV D) (hfst : w.fst = 0) (j i : Fin 3)
    {ψ : Point → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ D.cell) :
    ∫ p in D.cell, ψ p • w.snd p (j, i) = 0 := by
  have h1 := integral_snd_mul_eq_neg_fst_mul hD hper hψ hsupp j i hw
  have h2 : ∫ p, w.fst p i * partialD j ψ p ∂D.boxMeasure = 0 := by
    have hae : (fun p => w.fst p i * partialD j ψ p) =ᵐ[D.boxMeasure] fun _ => (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero Vec 2 D.boxMeasure] with p hp
      rw [hfst]
      change (0 : Lp Vec 2 D.boxMeasure) p i * partialD j ψ p = 0
      rw [hp]
      simp
    rw [integral_congr_ae hae]
    simp
  rw [h2, neg_zero] at h1
  change ∫ p, ψ p • w.snd p (j, i) ∂D.boxMeasure = 0
  have hswap : (fun p => ψ p • w.snd p (j, i)) = fun p => w.snd p (j, i) * ψ p := by
    ext p
    rw [smul_eq_mul, mul_comm]
  rw [hswap]
  exact h1

private theorem integral_snd_smul_eq_zero {D : Domain} (hD : D.PosPeriods) (hper : D.IsPeriodic)
    {w : Pair D} (hw : w ∈ spaceV D) (hfst : w.fst = 0) (j i : Fin 3)
    {ψ : Point → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ D.cell) :
    ∫ p, ψ p • w.snd p (j, i) = 0 := by
  have hset := setIntegral_snd_smul_eq_zero hD hper hw hfst j i hψ hsupp
  rw [← integral_indicator D.measurableSet_cell] at hset
  have heq : (fun p => ψ p • w.snd p (j, i)) = D.cell.indicator (fun p => ψ p • w.snd p (j, i)) := by
    ext p
    by_cases hp : p ∈ D.cell
    · simp [Set.indicator, hp]
    · have hψ0 : ψ p = 0 := (eventuallyEq_zero_of_notMem_tsupport fun h => hp (hsupp h)).self_of_nhds
      simp [Set.indicator, hp, hψ0]
  rw [heq]
  exact hset

/-- A pair in `V` whose field is zero has the gradient zero. -/
theorem snd_eq_zero_of_fst {D : Domain} (hD : D.PosPeriods) (hper : D.IsPeriodic) {w : Pair D} (hw : w ∈ spaceV D) (h : w.fst = 0) : w.snd = 0 := by
  haveI : IsFiniteMeasure D.boxMeasure := isFiniteMeasure_boxMeasure hper
  have hcomp : ∀ ji : Fin 3 × Fin 3, ∀ᵐ p ∂D.boxMeasure, w.snd p ji = 0 := by
    rintro ⟨j, i⟩
    have hint : IntegrableOn (fun p => w.snd p (j, i)) D.cell volume :=
      ((Lp.memLp w.snd).integrable (by norm_num)).norm.mono'
        (aestronglyMeasurable_component w.snd (j, i))
        (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using abs_component_le (w.snd p) (j, i))
    have hloc : LocallyIntegrableOn (fun p => w.snd p (j, i)) D.cell volume :=
      hint.locallyIntegrableOn
    have h0 := D.isOpen_cell.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
      intro ψ
      intros
      have hψ1 : ContDiff ℝ 1 ψ :=
        ‹ContDiff ℝ ∞ ψ›.of_le (by first | exact le_top | exact WithTop.coe_le_coe.mpr le_top | simp)
      first
      | exact integral_snd_smul_eq_zero hD hper hw h j i hψ1 ‹tsupport ψ ⊆ D.cell›
      | exact setIntegral_snd_smul_eq_zero hD hper hw h j i hψ1 ‹tsupport ψ ⊆ D.cell›)
    first
    | exact h0
    | exact (ae_restrict_iff' D.measurableSet_cell).mpr h0
  have hae_all : ∀ᵐ p ∂D.boxMeasure, ∀ ji : Fin 3 × Fin 3, w.snd p ji = 0 :=
    ae_all_iff.mpr hcomp
  have hae_zero : (w.snd : Point → Mat) =ᵐ[D.boxMeasure] 0 := by
    filter_upwards [hae_all] with p hp
    ext ji
    simp [hp ji]
  exact Lp.ext (hae_zero.trans (Lp.coeFn_zero Mat 2 D.boxMeasure).symm)

theorem injective_embVH {D : Domain} (hD : D.PosPeriods) (hper : D.IsPeriodic) : Function.Injective (embVH D) := by
  intro w₁ w₂ h
  have hsub : embVH D (w₁ - w₂) = 0 := by
    rw [map_sub, h, sub_self]
  have hfst : ((w₁ - w₂ : spaceV D) : Pair D).fst = 0 := by
    rw [← coe_embVH, hsub]
    rfl
  have hsnd : ((w₁ - w₂ : spaceV D) : Pair D).snd = 0 :=
    snd_eq_zero_of_fst hD hper (w₁ - w₂).2 hfst
  have hle : 1 / 5 * ‖((w₁ - w₂ : spaceV D) : Pair D)‖ ^ 2 ≤ ‖((w₁ - w₂ : spaceV D) : Pair D).snd‖ ^ 2 :=
    norm_sq_le_snd hD hper (w₁ - w₂).2
  rw [hsnd, norm_zero] at hle
  have hsq : ‖((w₁ - w₂ : spaceV D) : Pair D)‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖((w₁ - w₂ : spaceV D) : Pair D)‖]
  have hpair : ((w₁ - w₂ : spaceV D) : Pair D) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact sub_eq_zero.mp (Subtype.ext hpair)

end ShearStability
