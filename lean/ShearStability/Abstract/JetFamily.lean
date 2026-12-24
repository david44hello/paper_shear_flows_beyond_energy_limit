-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Couette.Family
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Quadratic forms with coefficients that depend analytically on one parameter

The forms act on functions `j t` with values in `ℂⁿ`, and their coefficients do not depend on the point. If all forms are nonnegative, and
coercive on the kernel of one functional, then they are coercive for all parameters except finitely many.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

/-- The quadratic form of a matrix. -/
noncomputable def matForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) : ℝ := (∑ i, ∑ k, conj (v i) * Q i k * v k).re

private noncomputable def matLin {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun v := WithLp.toLp 2 (fun i => ∑ k, Q i k * v k)
  map_add' u v := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext i
    simp [Finset.mul_sum, mul_left_comm]

private noncomputable def matCLM {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  ⟨matLin Q, (matLin Q).continuous_of_finiteDimensional⟩

private lemma matCLM_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    matCLM Q v i = ∑ k, Q i k * v k := rfl

private lemma inner_matCLM_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (u v : EuclideanSpace ℂ (Fin n)) :
    inner ℂ u (matCLM Q v) = ∑ i, ∑ k, conj (u i) * Q i k * v k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matCLM_apply, RCLike.inner_apply]
  simp only [Complex.star_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma inner_matCLM_symm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.IsHermitian)
    (u v : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (matCLM Q u) v = inner ℂ u (matCLM Q v) := by
  have hQ' : ∀ i k, conj (Q i k) = Q k i := fun i k => by
    have h := congr_fun (congr_fun hQ k) i
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using h
  conv_lhs => rw [← inner_conj_symm]
  rw [inner_matCLM_apply, inner_matCLM_apply]
  simp only [map_sum, map_mul, Complex.conj_conj, hQ']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private def elemMat {n : ℕ} (i k : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i' k' => if i' = i then if k' = k then 1 else 0 else 0

private lemma matrix_eq_sum_elemMat {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    Q = ∑ i, ∑ k, Q i k • elemMat i k := by
  ext i k
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, elemMat]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [hk'.symm]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro k' _
    simp [hi'.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma re_integral_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℂ} (hg : Integrable g μ) :
    (∫ x, g x ∂μ).re = ∫ x, (g x).re ∂μ := by
  simpa using (Complex.reCLM.integral_comp_comm hg).symm

private lemma norm_sq_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {f : X → EuclideanSpace ℂ (Fin n)} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 : ‖hf.toLp f‖ ^ 2 = (inner ℂ (hf.toLp f) (hf.toLp f)).re := by
    simpa using InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (hf.toLp f)
  rw [h1, L2.inner_def, re_integral_eq (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  simpa using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

private lemma inner_toLp_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {z f : X → EuclideanSpace ℂ (Fin n)} (hz : MemLp z 2 μ) (hf : MemLp f 2 μ) :
    inner ℂ (hz.toLp z) (hf.toLp f) = ∫ a, inner ℂ (z a) (f a) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hz.coeFn_toLp, hf.coeFn_toLp] with a hza hfa
  rw [hza, hfa]

private noncomputable def jetMap {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {T : Type*} [AddCommGroup T] [Module ℂ T]
    (j : T →ₗ[ℂ] X → EuclideanSpace ℂ (Fin n)) (hj : ∀ t, MemLp (j t) 2 μ) :
    T →ₗ[ℂ] Lp (EuclideanSpace ℂ (Fin n)) 2 μ where
  toFun t := (hj t).toLp (j t)
  map_add' t₁ t₂ := by
    apply Lp.ext
    filter_upwards [(hj (t₁ + t₂)).coeFn_toLp,
      Lp.coeFn_add ((hj t₁).toLp (j t₁)) ((hj t₂).toLp (j t₂)),
      (hj t₁).coeFn_toLp, (hj t₂).coeFn_toLp] with x hx hadd hx₁ hx₂
    rw [hx, hadd, Pi.add_apply, hx₁, hx₂]
    simp [map_add]
  map_smul' c t := by
    dsimp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [(hj (c • t)).coeFn_toLp,
      Lp.coeFn_smul c ((hj t).toLp (j t)),
      (hj t).coeFn_toLp] with x hx hsmul hxt
    rw [hx, hsmul, Pi.smul_apply, hxt]
    simp [map_smul]

private noncomputable def matOp {X : Type*} [MeasurableSpace X] (μ : Measure X) {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    Lp (EuclideanSpace ℂ (Fin n)) 2 μ →L[ℂ] Lp (EuclideanSpace ℂ (Fin n)) 2 μ :=
  ContinuousLinearMap.compLpL 2 μ (matCLM Q)

private lemma coeFn_matOp {X : Type*} [MeasurableSpace X] (μ : Measure X) {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ) (f : Lp (EuclideanSpace ℂ (Fin n)) 2 μ) :
    (matOp μ Q f : X → EuclideanSpace ℂ (Fin n)) =ᵐ[μ] fun x => matCLM Q (f x) :=
  (matCLM Q).coeFn_compLp f

private lemma inner_matOp_symm {X : Type*} [MeasurableSpace X] (μ : Measure X) {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.IsHermitian)
    (f g : Lp (EuclideanSpace ℂ (Fin n)) 2 μ) :
    inner ℂ (matOp μ Q f) g = inner ℂ f (matOp μ Q g) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_matOp μ Q f, coeFn_matOp μ Q g] with x hfx hgx
  rw [hfx, hgx, inner_matCLM_symm hQ]

private lemma re_inner_matOp_toLp {X : Type*} [MeasurableSpace X] (μ : Measure X) {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ) {f : X → EuclideanSpace ℂ (Fin n)} (hf : MemLp f 2 μ) :
    (inner ℂ (hf.toLp f) (matOp μ Q (hf.toLp f))).re = ∫ x, matForm Q (f x) ∂μ := by
  rw [L2.inner_def, re_integral_eq (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, coeFn_matOp μ Q (hf.toLp f)] with x hfx hMx
  rw [hMx, hfx, inner_matCLM_apply]
  rfl

private noncomputable def matOpLinear {X : Type*} [MeasurableSpace X] (μ : Measure X) {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
      (Lp (EuclideanSpace ℂ (Fin n)) 2 μ →L[ℂ] Lp (EuclideanSpace ℂ (Fin n)) 2 μ) where
  toFun := matOp μ
  map_add' Q₁ Q₂ := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    rw [ContinuousLinearMap.add_apply]
    filter_upwards [coeFn_matOp μ (Q₁ + Q₂) f,
      Lp.coeFn_add (matOp μ Q₁ f) (matOp μ Q₂ f),
      coeFn_matOp μ Q₁ f, coeFn_matOp μ Q₂ f] with x h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2]
    ext i
    simp [matCLM_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c Q := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    rw [RingHom.id_apply, ContinuousLinearMap.smul_apply]
    filter_upwards [coeFn_matOp μ (c • Q) f,
      Lp.coeFn_smul c (matOp μ Q f),
      coeFn_matOp μ Q f] with x hcQ hsmul hQ
    ext i
    simp [hcQ, hsmul, hQ, matCLM_apply, Finset.mul_sum, mul_assoc]

private lemma matOp_eq_sum {X : Type*} [MeasurableSpace X] (μ : Measure X) {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    matOp μ Q = ∑ i, ∑ k, Q i k • matOp μ (elemMat i k) := by
  have h := congr_arg (matOpLinear μ) (matrix_eq_sum_elemMat Q)
  simp only [map_sum, map_smul] at h
  exact h

private lemma analyticAt_complex_smul_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : ℝ → ℂ} {b : ℝ} (hf : AnalyticAt ℝ f b) (v : V) :
    AnalyticAt ℝ (fun x => f x • v) b := by
  let T : ℂ →L[ℝ] V := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
  have hT : ∀ c : ℂ, T c = c • v := fun c => by simp [T]
  simpa [Function.comp_def, hT] using (T.analyticAt (f b)).comp hf

private lemma analyticAt_finset_sum {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → E → F} {x : E}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using analyticAt_const
  | insert a s ha ih =>
    have hsum : (fun y => ∑ i ∈ insert a s, f i y) =
        fun y => f a y + ∑ i ∈ s, f i y := by
      funext y
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma analyticAt_matOp {X : Type*} [MeasurableSpace X] (μ : Measure X) {n : ℕ}
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} {b : ℝ}
    (hQ : ∀ i k, AnalyticAt ℝ (fun c => Q c i k) b) :
    AnalyticAt ℝ (fun c => matOp μ (Q c)) b := by
  have heq : (fun c => matOp μ (Q c)) =
      fun c => ∑ i : Fin n, ∑ k : Fin n, Q c i k • matOp μ (elemMat i k) := by
    funext c
    exact matOp_eq_sum μ (Q c)
  rw [heq]
  refine analyticAt_finset_sum Finset.univ fun i _ => ?_
  refine analyticAt_finset_sum Finset.univ fun k _ => ?_
  exact analyticAt_complex_smul_const (hQ i k) (matOp μ (elemMat i k))

private noncomputable def compressCLM {K H : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P : K →L[ℂ] H) (ι : H →L[ℂ] K) :
    (K →L[ℂ] K) →L[ℝ] (H →L[ℂ] H) :=
  let f : (K →L[ℂ] K) →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun A => P.comp (A.comp ι)
      map_add' := fun A B => by
        ext x
        simp
      map_smul' := fun c A => by
        ext x
        simp }
  (f.mkContinuous (‖P‖ * ‖ι‖) fun A => by
    calc ‖P.comp (A.comp ι)‖
        ≤ ‖P‖ * ‖A.comp ι‖ := ContinuousLinearMap.opNorm_comp_le P (A.comp ι)
      _ ≤ ‖P‖ * (‖A‖ * ‖ι‖) := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le A ι
      _ = ‖P‖ * ‖ι‖ * ‖A‖ := by ring).restrictScalars ℝ

private lemma compressCLM_apply {K H : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P : K →L[ℂ] H) (ι : H →L[ℂ] K) (A : K →L[ℂ] K) :
    compressCLM P ι A = P.comp (A.comp ι) := rfl

private lemma dense_comap_topologicalClosure {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (R : Submodule ℂ K) :
    Dense ((R.comap R.topologicalClosure.subtype : Submodule ℂ R.topologicalClosure) :
      Set R.topologicalClosure) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
  have hxcl : (x : K) ∈ closure (R : Set K) := x.2
  rcases mem_closure_iff.mp hxcl V hV hxU with ⟨y, hyV, hyR⟩
  exact ⟨⟨y, R.le_topologicalClosure hyR⟩, hyV, hyR⟩

private lemma quadratic_bound_of_dense {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (ε : ℝ) {S : Submodule ℂ H} (hS : Dense (S : Set H))
    (hbound : ∀ x : S, ε * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (x : H) (A x)).re) :
    ∀ x : H, ε * ‖x‖ ^ 2 ≤ (inner ℂ x (A x)).re := by
  have hclosed : IsClosed {x : H | ε * ‖x‖ ^ 2 ≤ (inner ℂ x (A x)).re} :=
    isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (Complex.continuous_re.comp (continuous_id.inner A.continuous))
  have hsub : (S : Set H) ⊆ {x : H | ε * ‖x‖ ^ 2 ≤ (inner ℂ x (A x)).re} := fun x hx =>
    hbound ⟨x, hx⟩
  intro x
  have hx : x ∈ closure (S : Set H) := by
    rw [hS.closure_eq]
    exact mem_univ x
  exact closure_minimal hsub hclosed hx

private noncomputable def restrictOp {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (H : Submodule ℂ K) [CompleteSpace H] (A : K →L[ℂ] K) : H →L[ℂ] H :=
  H.subtypeL.adjoint.comp (A.comp H.subtypeL)

private lemma inner_restrictOp {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (H : Submodule ℂ K) [CompleteSpace H] (A : K →L[ℂ] K) (x y : H) :
    inner ℂ x (restrictOp H A y) = inner ℂ (x : K) (A (y : K)) := by
  simpa [restrictOp, ContinuousLinearMap.comp_apply] using
    ContinuousLinearMap.adjoint_inner_right H.subtypeL x (A (H.subtypeL y))

private lemma inner_restrictOp_symm {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (H : Submodule ℂ K) [CompleteSpace H] {A : K →L[ℂ] K}
    (hsymm : ∀ u v, inner ℂ (A u) v = inner ℂ u (A v)) (x y : H) :
    inner ℂ (restrictOp H A x) y = inner ℂ x (restrictOp H A y) := by
  simp only [restrictOp, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_left, hsymm, ← ContinuousLinearMap.adjoint_inner_right]

private lemma analyticAt_restrictOp {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (H : Submodule ℂ K) [CompleteSpace H]
    {M : ℝ → K →L[ℂ] K} {b : ℝ} (hM : AnalyticAt ℝ M b) :
    AnalyticAt ℝ (fun c => restrictOp H (M c)) b := by
  have hcomp : AnalyticAt ℝ ((compressCLM H.subtypeL.adjoint H.subtypeL) ∘ M) b :=
    ((compressCLM H.subtypeL.adjoint H.subtypeL).analyticAt (M b)).comp hM
  have hLM : (compressCLM H.subtypeL.adjoint H.subtypeL) ∘ M = fun c => restrictOp H (M c) := by
    funext c
    exact compressCLM_apply H.subtypeL.adjoint H.subtypeL (M c)
  rwa [hLM] at hcomp

private lemma quadratic_bound_on_closure_range {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : Type*} [AddCommGroup T] [Module ℂ T]
    (J : T →ₗ[ℂ] K) [CompleteSpace (LinearMap.range J).topologicalClosure]
    (A : K →L[ℂ] K) (ε : ℝ)
    (hbound : ∀ t : T, ε * ‖J t‖ ^ 2 ≤ (inner ℂ (J t) (A (J t))).re)
    (x : (LinearMap.range J).topologicalClosure) :
    ε * ‖x‖ ^ 2 ≤ (inner ℂ x (restrictOp (LinearMap.range J).topologicalClosure A x)).re := by
  refine quadratic_bound_of_dense (restrictOp (LinearMap.range J).topologicalClosure A) ε
    (dense_comap_topologicalClosure (LinearMap.range J)) (fun s => ?_) x
  rcases s.2 with ⟨t, ht⟩
  have ht' : ((s : (LinearMap.range J).topologicalClosure) : K) = J t := ht.symm
  have hsnorm : ‖(s : (LinearMap.range J).topologicalClosure)‖ = ‖J t‖ := by
    change ‖((s : (LinearMap.range J).topologicalClosure) : K)‖ = ‖J t‖
    rw [ht']
  rw [hsnorm, inner_restrictOp, ht']
  exact hbound t

private theorem finite_not_coercive_on_range
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : Type*} [AddCommGroup T] [Module ℂ T]
    (J : T →ₗ[ℂ] K) (zK : K)
    (M : ℝ → K →L[ℂ] K)
    (hM : ∀ b > 0, AnalyticAt ℝ M b)
    (hsymm : ∀ b u v, inner ℂ (M b u) v = inner ℂ u (M b v))
    (hnonneg : ∀ b > 0, ∀ t, 0 ≤ (inner ℂ (J t) (M b (J t))).re)
    (hgap : ∀ b > 0, ∃ ε > 0, ∀ t, inner ℂ zK (J t) = 0 →
      ε * ‖J t‖ ^ 2 ≤ (inner ℂ (J t) (M b (J t))).re)
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hfar : ∀ b > 0, b < b₁ ∨ b₂ < b →
      ∃ ε > 0, ∀ t, ε * ‖J t‖ ^ 2 ≤ (inner ℂ (J t) (M b (J t))).re) :
    {b : ℝ | 0 < b ∧ ¬ ∃ ε > 0, ∀ t,
      ε * ‖J t‖ ^ 2 ≤ (inner ℂ (J t) (M b (J t))).re}.Finite := by
  let H : Submodule ℂ K := (LinearMap.range J).topologicalClosure
  haveI : CompleteSpace (LinearMap.range J).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure (LinearMap.range J)).completeSpace_coe
  let L : ℝ → H →L[ℂ] H := fun b => restrictOp H (M b)
  let S : Submodule ℂ H := (LinearMap.range J).comap H.subtype
  have hS : Dense (S : Set H) := dense_comap_topologicalClosure (LinearMap.range J)
  let ℓ : S →ₗ[ℂ] ℂ :=
    { toFun := fun x => inner ℂ zK ((x : H) : K)
      map_add' := fun x y => by simp [inner_add_right]
      map_smul' := fun c x => by simp [inner_smul_right] }
  have hL : ∀ b > 0, AnalyticAt ℝ L b := fun b hb =>
    analyticAt_restrictOp H (hM b hb)
  have hsymmH : ∀ b x y, inner ℂ (L b x) y = inner ℂ x (L b y) := fun b x y =>
    inner_restrictOp_symm H (hsymm b) x y
  have hnonnegH : ∀ b > 0, ∀ x : H, 0 ≤ (inner ℂ x (L b x)).re := by
    intro b hb x
    have h := quadratic_bound_on_closure_range J (M b) 0
      (fun t => by rw [zero_mul]; exact hnonneg b hb t) x
    rw [zero_mul] at h
    exact h
  have hgapH : ∀ b > 0, ∃ ε > 0, ∀ x : S, ℓ x = 0 →
      ε * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (x : H) (L b x)).re := by
    intro b hb
    rcases hgap b hb with ⟨ε, hε, hεb⟩
    refine ⟨ε, hε, fun x hxℓ => ?_⟩
    rcases x.2 with ⟨t, ht⟩
    have ht' : ((x : H) : K) = J t := ht.symm
    have hxnorm : ‖(x : H)‖ = ‖J t‖ := by
      change ‖((x : H) : K)‖ = ‖J t‖
      rw [ht']
    have hxℓ' : inner ℂ zK (J t) = 0 := by
      change inner ℂ zK ((x : H) : K) = 0 at hxℓ
      rwa [ht'] at hxℓ
    dsimp only [L]
    rw [hxnorm, inner_restrictOp, ht']
    exact hεb t hxℓ'
  have hfarH : ∀ b > 0, b < b₁ ∨ b₂ < b →
      ∃ ε > 0, ∀ x : H, ε * ‖x‖ ^ 2 ≤ (inner ℂ x (L b x)).re := by
    intro b hb hbfar
    rcases hfar b hb hbfar with ⟨ε, hε, hεb⟩
    exact ⟨ε, hε, quadratic_bound_on_closure_range J (M b) ε hεb⟩
  have hfin : {b : ℝ | 0 < b ∧ ¬ ∃ ε > 0, ∀ x : H,
      ε * ‖x‖ ^ 2 ≤ (inner ℂ x (L b x)).re}.Finite :=
    ShearStability.Couette.finite_not_coercive L hL hsymmH hnonnegH S hS ℓ hgapH hb₁ hfarH
  refine hfin.subset fun b hb => ⟨hb.1, fun hcoerc => hb.2 ?_⟩
  rcases hcoerc with ⟨ε, hε, hεb⟩
  refine ⟨ε, hε, fun t => ?_⟩
  let x : H := ⟨J t, (LinearMap.range J).le_topologicalClosure ⟨t, rfl⟩⟩
  have hx := hεb x
  have hxnorm : ‖x‖ = ‖J t‖ := rfl
  dsimp only [L] at hx
  rw [hxnorm, inner_restrictOp] at hx
  exact hx

theorem finite_of_jets {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ} {T : Type*} [AddCommGroup T] [Module ℂ T]
    (j : T →ₗ[ℂ] X → EuclideanSpace ℂ (Fin n)) (hj : ∀ t, MemLp (j t) 2 μ) {z : X → EuclideanSpace ℂ (Fin n)} (hz : MemLp z 2 μ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℂ) (hQ : ∀ i k, ∀ b > 0, AnalyticAt ℝ (fun b => Q b i k) b) (hherm : ∀ b, (Q b).IsHermitian)
    (hnonneg : ∀ b > 0, ∀ t, 0 ≤ ∫ x, matForm (Q b) (j t x) ∂μ)
    (hgap : ∀ b > 0, ∃ ε > 0, ∀ t, ∫ x, inner ℂ (z x) (j t x) ∂μ = 0 → ε * ∫ x, ‖j t x‖ ^ 2 ∂μ ≤ ∫ x, matForm (Q b) (j t x) ∂μ)
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hfar : ∀ b > 0, b < b₁ ∨ b₂ < b → ∃ ε > 0, ∀ t, ε * ∫ x, ‖j t x‖ ^ 2 ∂μ ≤ ∫ x, matForm (Q b) (j t x) ∂μ) :
    {b : ℝ | 0 < b ∧ ¬ ∃ ε > 0, ∀ t, ε * ∫ x, ‖j t x‖ ^ 2 ∂μ ≤ ∫ x, matForm (Q b) (j t x) ∂μ}.Finite := by
  let J := jetMap j hj
  let M : ℝ → Lp (EuclideanSpace ℂ (Fin n)) 2 μ →L[ℂ] Lp (EuclideanSpace ℂ (Fin n)) 2 μ :=
    fun b => matOp μ (Q b)
  have hnorm : ∀ t, ‖J t‖ ^ 2 = ∫ x, ‖j t x‖ ^ 2 ∂μ := fun t =>
    norm_sq_toLp (hj t)
  have hquad : ∀ b t, (inner ℂ (J t) (M b (J t))).re = ∫ x, matForm (Q b) (j t x) ∂μ := fun b t =>
    re_inner_matOp_toLp μ (Q b) (hj t)
  have hform : ∀ t, inner ℂ (hz.toLp z) (J t) = ∫ x, inner ℂ (z x) (j t x) ∂μ := fun t =>
    inner_toLp_eq hz (hj t)
  have hfin := finite_not_coercive_on_range J (hz.toLp z) M
    (fun b hb => analyticAt_matOp μ fun i k => hQ i k b hb)
    (fun b => inner_matOp_symm μ (hherm b))
    (fun b hb t => by rw [hquad]; exact hnonneg b hb t)
    (fun b hb => by
      rcases hgap b hb with ⟨ε, hε, hεb⟩
      refine ⟨ε, hε, fun t ht => ?_⟩
      rw [hnorm, hquad]
      exact hεb t ((hform t).symm.trans ht))
    hb₁
    (fun b hb hbfar => by
      rcases hfar b hb hbfar with ⟨ε, hε, hεb⟩
      refine ⟨ε, hε, fun t => ?_⟩
      rw [hnorm, hquad]
      exact hεb t)
  have heq :
      {b : ℝ | 0 < b ∧ ¬ ∃ ε > 0, ∀ t, ε * ∫ x, ‖j t x‖ ^ 2 ∂μ ≤ ∫ x, matForm (Q b) (j t x) ∂μ} =
      {b : ℝ | 0 < b ∧ ¬ ∃ ε > 0, ∀ t, ε * ‖J t‖ ^ 2 ≤ (inner ℂ (J t) (M b (J t))).re} := by
    ext b
    simp only [Set.mem_setOf_eq, hnorm, hquad]
  rw [heq]
  exact hfin

end ShearStability
