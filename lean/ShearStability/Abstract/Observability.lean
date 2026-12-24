-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# A quadratic form that decreases along a skew map without eigenvectors in a finite-dimensional space
-/

@[expose] public section

namespace ShearStability.Abstract

open MeasureTheory Set Filter Topology

section Auxiliary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A bilinear expression represented by finitely many supported squares. -/
private def IsSupportedSquareSum (S : Submodule ℝ H) (q : H → H → ℝ) : Prop :=
  ∃ (n : ℕ) (σ : Fin n → ℝ) (a : Fin n → H),
    (∀ i, a i ∈ S) ∧
      ∀ h h', q h h' = ∑ i, σ i * inner ℝ h (a i) * inner ℝ h' (a i)

private theorem supportedSquareSum_zero (S : Submodule ℝ H) :
    IsSupportedSquareSum S (fun _ _ => 0) := by
  refine ⟨0, Fin.elim0, Fin.elim0, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro h h'
    simp

private theorem supportedSquareSum_square {S : Submodule ℝ H} {a : H}
    (ha : a ∈ S) :
    IsSupportedSquareSum S (fun h h' => inner ℝ h a * inner ℝ h' a) := by
  refine ⟨1, fun _ => 1, fun _ => a, ?_, ?_⟩
  · intro i
    exact ha
  · intro h h'
    simp

private theorem supportedSquareSum_add {S : Submodule ℝ H} {p q : H → H → ℝ}
    (hp : IsSupportedSquareSum S p) (hq : IsSupportedSquareSum S q) :
    IsSupportedSquareSum S (fun h h' => p h h' + q h h') := by
  rcases hp with ⟨m, σ, a, ha, hp⟩
  rcases hq with ⟨n, τ, b, hb, hq⟩
  refine ⟨m + n, Fin.append σ τ, Fin.append a b, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa [Fin.append] using ha j
    · intro j
      simpa [Fin.append] using hb j
  · intro h h'
    simpa [Fin.sum_univ_add, Fin.append] using
      congrArg₂ (fun x y : ℝ => x + y) (hp h h') (hq h h')

private theorem supportedSquareSum_smul {S : Submodule ℝ H} (c : ℝ)
    {q : H → H → ℝ} (hq : IsSupportedSquareSum S q) :
    IsSupportedSquareSum S (fun h h' => c * q h h') := by
  rcases hq with ⟨n, σ, a, ha, hq⟩
  refine ⟨n, fun i => c * σ i, a, ha, ?_⟩
  intro h h'
  change c * q h h' =
    ∑ i, (c * σ i) * inner ℝ h (a i) * inner ℝ h' (a i)
  rw [hq h h', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Polarization produces a supported square representation of a symmetric tensor. -/
private theorem supportedSquareSum_symm {S : Submodule ℝ H} {x y : H}
    (hx : x ∈ S) (hy : y ∈ S) :
    IsSupportedSquareSum S
      (fun h h' =>
        inner ℝ h x * inner ℝ h' y + inner ℝ h y * inner ℝ h' x) := by
  have hp := supportedSquareSum_square (S.add_mem hx hy)
  have hm := supportedSquareSum_square (S.sub_mem hx hy)
  have hh := supportedSquareSum_add
    (supportedSquareSum_smul (1 / 2 : ℝ) hp)
    (supportedSquareSum_smul (-1 / 2 : ℝ) hm)
  have heq :
      (fun h h' : H =>
        inner ℝ h x * inner ℝ h' y + inner ℝ h y * inner ℝ h' x) =
      (fun h h' : H =>
        (1 / 2 : ℝ) * (inner ℝ h (x + y) * inner ℝ h' (x + y)) +
          (-1 / 2 : ℝ) * (inner ℝ h (x - y) * inner ℝ h' (x - y))) := by
    funext h h'
    simp only [inner_add_right, inner_sub_right]
    ring
  rw [heq]
  exact hh

private theorem supportedSquareSum_sum {S : Submodule ℝ H} {ι : Type*}
    (s : Finset ι) (q : ι → H → H → ℝ) :
    (∀ i ∈ s, IsSupportedSquareSum S (q i)) →
      IsSupportedSquareSum S (fun h h' => ∑ i ∈ s, q i h h') := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro hq
      simpa using supportedSquareSum_zero S
  | @insert i s hi ih =>
      intro hq
      have hp : IsSupportedSquareSum S (q i) :=
        hq i (Finset.mem_insert_self i s)
      have ht : IsSupportedSquareSum S (fun h h' => ∑ j ∈ s, q j h h') :=
        ih (fun j hj => hq j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hi] using supportedSquareSum_add hp ht

private theorem observer_kernel_trivial (K : Submodule ℝ H) (B : K →ₗ[ℝ] H)
    (hno : ∀ θ : ℝ, ∀ k l : K,
      B k = -θ • (l : H) → B l = θ • (k : H) → k = 0 ∧ l = 0)
    (k : K) (hk : B k = 0) : k = 0 := by
  exact (hno 0 k 0 (by simpa using hk) (by simp)).1

/-- A skew endomorphism on a nonzero finite-dimensional real inner product space
has a nonzero real rotation pair, allowing zero frequency. -/
private theorem skew_has_rotation_pair
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (A : E →ₗ[ℝ] E)
    (hA : ∀ x y : E, inner ℝ (A x) y = -inner ℝ x (A y)) :
    ∃ (θ : ℝ) (k l : E),
      k ≠ 0 ∧ A k = -θ • l ∧ A l = θ • k := by
  classical
  let T : E →ₗ[ℝ] E := -(A.comp A)
  have hT : T.IsSymmetric := by
    intro x y
    change inner ℝ (-(A (A x))) y = inner ℝ x (-(A (A y)))
    rw [inner_neg_left, inner_neg_right, hA (A x) y, neg_neg, hA x (A y)]
  let i : Fin (Module.finrank ℝ E) := ⟨0, Module.finrank_pos⟩
  let μ : ℝ := hT.eigenvalues (n := Module.finrank ℝ E) rfl i
  let k : E := hT.eigenvectorBasis (n := Module.finrank ℝ E) rfl i
  have hk : Module.End.HasEigenvector T μ k :=
    hT.hasEigenvector_eigenvectorBasis rfl i
  have hk0 : k ≠ 0 := hk.2
  have hTk : T k = μ • k := by
    simpa only [Module.End.mem_eigenspace_iff] using hk.1
  have hTk' : -(A (A k)) = μ • k := hTk
  have henergy : ‖A k‖ ^ 2 = μ * ‖k‖ ^ 2 := by
    calc
      ‖A k‖ ^ 2 = inner ℝ (T k) k := by
        change ‖A k‖ ^ 2 = inner ℝ (-(A (A k))) k
        rw [inner_neg_left, hA (A k) k, neg_neg, real_inner_self_eq_norm_sq]
      _ = μ * ‖k‖ ^ 2 := by
        rw [hTk, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hkpos : 0 < ‖k‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hk0)
  have hμ : 0 ≤ μ := by
    by_contra h
    have hn : μ * ‖k‖ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge h) hkpos
    have hnonneg : 0 ≤ μ * ‖k‖ ^ 2 := by
      rw [← henergy]
      exact sq_nonneg _
    exact (not_lt_of_ge hnonneg) hn
  by_cases hμ0 : μ = 0
  · have hAk : A k = 0 := by
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [henergy, hμ0, zero_mul]
    refine ⟨0, k, 0, hk0, ?_, ?_⟩
    · simpa only [neg_zero, zero_smul] using hAk
    · simp
  · have hμpos : 0 < μ := by
      have hnot : ¬ μ ≤ 0 := by
        intro hle
        exact hμ0 (le_antisymm hle hμ)
      exact lt_of_not_ge hnot
    let θ : ℝ := Real.sqrt μ
    have hθ0 : θ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hμpos)
    have hθsq : θ ^ 2 = μ := Real.sq_sqrt hμ
    have hAA : A (A k) = (-μ) • k := by
      simpa only [neg_neg, neg_smul] using
        congrArg (fun x : E => -x) hTk'
    refine ⟨θ, k, (-θ⁻¹) • A k, hk0, ?_, ?_⟩
    · rw [smul_smul]
      have hc : (-θ) * (-θ⁻¹) = 1 := by
        field_simp [hθ0]
      rw [hc, one_smul]
    · rw [map_smul, hAA, smul_smul]
      have hc : (-θ⁻¹) * (-μ) = θ := by
        rw [← hθsq]
        field_simp [hθ0] <;> ring
      rw [hc]

/-- The common kernel of all observations of iterates is trivial if no
rotation pair is invisible. -/
private theorem invisible_iterates_trivial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) (N : E →ₗ[ℝ] H)
    (hA : ∀ x y : E, inner ℝ (A x) y = -inner ℝ x (A y))
    (hno : ∀ θ : ℝ, ∀ k l : E,
      N k = 0 → N l = 0 →
        A k = -θ • l → A l = θ • k → k = 0 ∧ l = 0) :
    ∀ k : E, (∀ j : ℕ, N ((A ^ j) k) = 0) → k = 0 := by
  classical
  let W : Submodule ℝ E :=
    { carrier := {k | ∀ j : ℕ, N ((A ^ j) k) = 0}
      zero_mem' := by
        intro j
        simp
      add_mem' := by
        intro k l hk hl j
        simp only [map_add, hk j, hl j, add_zero]
      smul_mem' := by
        intro c k hk j
        simp only [map_smul, hk j, smul_zero] }
  have hstable (k : E) (hk : k ∈ W) : A k ∈ W := by
    intro j
    change N (((A ^ j) * A) k) = 0
    simpa only [pow_succ] using hk (j + 1)
  rcases subsingleton_or_nontrivial W with hW | hW
  · letI : Subsingleton W := hW
    intro k hk
    have hh : (⟨k, hk⟩ : W) = 0 := Subsingleton.elim _ _
    exact congrArg (fun x : W => (x : E)) hh
  · letI : Nontrivial W := hW
    let R : W →ₗ[ℝ] W :=
      { toFun := fun k => ⟨A (k : E), hstable (k : E) k.property⟩
        map_add' := by
          intro x y
          apply Subtype.ext
          exact A.map_add (x : E) (y : E)
        map_smul' := by
          intro c x
          apply Subtype.ext
          exact A.map_smul c (x : E) }
    have hR : ∀ x y : W, inner ℝ (R x) y = -inner ℝ x (R y) := by
      intro x y
      change inner ℝ (A (x : E)) (y : E) =
        -inner ℝ (x : E) (A (y : E))
      exact hA _ _
    rcases skew_has_rotation_pair R hR with
      ⟨θ, k, l, hk, hRk, hRl⟩
    have hNk : N (k : E) = 0 := by
      simpa only [pow_zero, Module.End.one_apply] using k.property 0
    have hNl : N (l : E) = 0 := by
      simpa only [pow_zero, Module.End.one_apply] using l.property 0
    have hAk : A (k : E) = -θ • (l : E) :=
      congrArg (fun x : W => (x : E)) hRk
    have hAl : A (l : E) = θ • (k : E) :=
      congrArg (fun x : W => (x : E)) hRl
    have hkzero : (k : E) = 0 :=
      (hno θ (k : E) (l : E) hNk hNl hAk hAl).1
    have hkzero' : k = 0 := Subtype.ext hkzero
    exact False.elim (hk hkzero')

/--
The coordinate-free quantitative construction. The bilinear form need not
be symmetric: only its symmetric part contributes to the inequality.
-/
private theorem exists_bilinear_lyapunov_of_observable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (A : E →ₗ[ℝ] E) (N : E →ₗ[ℝ] H)
    (hA : ∀ k l : E, inner ℝ (A k) l = -inner ℝ k (A l))
    (hobs : ∀ k : E, (∀ j : ℕ, N ((A ^ j) k) = 0) → k = 0) :
    ∃ M : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, ∃ δ > 0, ∀ k : E,
      2 * (M k (A k) + M (A k) k) -
        2 * ‖N k‖ ^ 2 ≤ -δ * ‖k‖ ^ 2 := by
  let Ac : E →L[ℝ] E := LinearMap.toContinuousLinearMap A
  let Nc : E →L[ℝ] H := LinearMap.toContinuousLinearMap N
  let y : E → ℝ → H := fun k t => Nc ((NormedSpace.exp (t • Ac)) k)
  have hy0 : ∀ k, y k 0 = N k := fun k => by simp [y, Nc]
  have hyd : ∀ k t, HasDerivAt (y k) (y (A k) t) t := by
    intro k t
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Ac t
    have h2 := (Nc.comp (ContinuousLinearMap.apply ℝ E k)).hasFDerivAt.comp_hasDerivAt t h1
    exact h2
  have hyc : ∀ k, Continuous (y k) := fun k => continuous_iff_continuousAt.2 fun t => (hyd k t).continuousAt
  have hyadd : ∀ k l t, y (k + l) t = y k t + y l t := fun k l t => by simp [y]
  have hysmul : ∀ (r : ℝ) k t, y (r • k) t = r • y k t := fun r k t => by simp [y]
  have hint : ∀ k l, IntervalIntegrable (fun t => (1 - t) * inner ℝ (y k t) (y l t)) volume (0 : ℝ) 1 := fun k l =>
    ((continuous_const.sub continuous_id).mul ((hyc k).inner (hyc l))).intervalIntegrable _ _
  let M : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun k l => -∫ t in (0 : ℝ)..1, (1 - t) * inner ℝ (y k t) (y l t))
    (fun k k' l => by
      simp only [hyadd, inner_add_left, mul_add]
      rw [intervalIntegral.integral_add (hint k l) (hint k' l)]; ring)
    (fun r k l => by
      simp only [hysmul, real_inner_smul_left, smul_eq_mul]
      rw [← neg_mul_eq_mul_neg, ← intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral.integral_congr fun t _ => by ring)
    (fun k l l' => by
      simp only [hyadd, inner_add_right, mul_add]
      rw [intervalIntegral.integral_add (hint k l) (hint k l')]; ring)
    (fun r k l => by
      simp only [hysmul, real_inner_smul_right, smul_eq_mul]
      rw [← neg_mul_eq_mul_neg, ← intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral.integral_congr fun t _ => by ring)
  have hM : ∀ k l, M k l = -∫ t in (0 : ℝ)..1, (1 - t) * inner ℝ (y k t) (y l t) := fun k l => rfl
  let q : E → ℝ := fun k => ∫ t in (0 : ℝ)..1, ‖y k t‖ ^ 2
  have hq0 : ∀ k, 0 ≤ q k := fun k => intervalIntegral.integral_nonneg zero_le_one fun t _ => by positivity
  have hqsmul : ∀ (r : ℝ) k, q (r • k) = r ^ 2 * q k := by
    intro r k
    simp only [q, hysmul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [intervalIntegral.integral_const_mul]
  have hqc : Continuous q := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    have h1 : Continuous fun p : E × ℝ => (NormedSpace.exp (p.2 • Ac)) p.1 := by
      have h2 : Continuous fun t : ℝ => NormedSpace.exp (t • Ac) :=
        continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) Ac t).continuousAt
      exact (h2.comp continuous_snd).clm_apply continuous_fst
    exact ((Nc.continuous.comp h1).norm.pow 2)
  have hqpos : ∀ k, q k = 0 → k = 0 := by
    intro k hk
    have hzero : ∀ j : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, y ((A ^ j) k) t = 0 := by
      intro j
      induction j with
      | zero =>
        intro t ht
        have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖y k t‖ ^ 2 = 0 := by
          by_contra hcon
          push Not at hcon
          obtain ⟨s, hs, hne⟩ := hcon
          have h2 : 0 < q k := intervalIntegral.integral_pos zero_lt_one ((hyc k).norm.pow 2).continuousOn
            (fun t _ => by positivity) ⟨s, hs, lt_of_le_of_ne (by positivity) (Ne.symm hne)⟩
          exact h2.ne' hk
        simpa using h1 t ht
      | succ j ih =>
        have h1 : Set.EqOn (y ((A ^ (j + 1)) k)) (fun _ => 0) (Set.Ioo 0 1) := by
          intro t ht
          have h2 : y ((A ^ j) k) =ᶠ[nhds t] fun _ => 0 := by
            filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using ih s hs
          have h3 := (hyd ((A ^ j) k) t).unique ((hasDerivAt_const t (0 : H)).congr_of_eventuallyEq h2)
          have h4 : (A ^ (j + 1)) k = A ((A ^ j) k) := by rw [pow_succ']; rfl
          rw [h4]; exact h3
        have h5 := h1.of_subset_closure (hyc _).continuousOn continuousOn_const Set.Ioo_subset_Icc_self
          (by rw [closure_Ioo (by norm_num)])
        exact fun t ht => h5 ht
    refine hobs k fun j => ?_
    rw [← hy0]
    exact hzero j 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨e, he, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn (NormedSpace.sphere_nonempty.2 zero_le_one) hqc.continuousOn
  have he1 : ‖e‖ = 1 := by simpa using he
  have hqe : 0 < q e := lt_of_le_of_ne (hq0 e) fun h => by
    have := hqpos e h.symm
    rw [this, norm_zero] at he1
    exact zero_ne_one he1
  have hqlow : ∀ k, q e * ‖k‖ ^ 2 ≤ q k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using hq0 0
    have hn : 0 < ‖k‖ := norm_pos_iff.2 hk
    have h1 : ‖k‖⁻¹ • k ∈ Metric.sphere (0 : E) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hn.ne']
    have h2 : q e ≤ q (‖k‖⁻¹ • k) := hmin h1
    rw [hqsmul, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h2
    exact h2
  refine ⟨M, 2 * q e, by positivity, fun k => ?_⟩
  have hftc : ∫ t in (0 : ℝ)..1, (-(‖y k t‖ ^ 2) + (1 - t) * (2 * inner ℝ (y k t) (y (A k) t))) = -‖N k‖ ^ 2 := by
    have h1 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => (1 - t) * ‖y k t‖ ^ 2)
        (-(‖y k t‖ ^ 2) + (1 - t) * (2 * inner ℝ (y k t) (y (A k) t))) t := by
      intro t _
      have h0 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
      have h2 := HasDerivAt.mul h0 (hyd k t).norm_sq
      convert h2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1]
    · simp [hy0]
    · exact ((((hyc k).norm.pow 2).neg).add ((continuous_const.sub continuous_id).mul
        (continuous_const.mul ((hyc k).inner (hyc (A k)))))).intervalIntegrable _ _
  have hsplit : ∫ t in (0 : ℝ)..1, (-(‖y k t‖ ^ 2) + (1 - t) * (2 * inner ℝ (y k t) (y (A k) t))) =
      -q k + 2 * ∫ t in (0 : ℝ)..1, (1 - t) * inner ℝ (y k t) (y (A k) t) := by
    have i1 : IntervalIntegrable (fun t => -(‖y k t‖ ^ 2)) volume (0 : ℝ) 1 :=
      ((hyc k).norm.pow 2).neg.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => (1 - t) * (2 * inner ℝ (y k t) (y (A k) t))) volume (0 : ℝ) 1 :=
      ((continuous_const.sub continuous_id).mul
        (continuous_const.mul ((hyc k).inner (hyc (A k))))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_congr fun t _ => by ring
  have hsymm : ∫ t in (0 : ℝ)..1, (1 - t) * inner ℝ (y (A k) t) (y k t) =
      ∫ t in (0 : ℝ)..1, (1 - t) * inner ℝ (y k t) (y (A k) t) :=
    intervalIntegral.integral_congr fun t _ => by simp only [real_inner_comm]
  have hlow := hqlow k
  rw [hM, hM, hsymm]
  rw [hsplit] at hftc
  linarith

/--
The remaining quantitative construction: observability of all iterates of a
skew endomorphism gives a matrix whose derivative is controlled by the
observation norm. No ambient orthogonality assumptions are needed here.
-/
private theorem exists_matrix_lyapunov_of_observable (K : Submodule ℝ H)
    [FiniteDimensional ℝ K] [Nontrivial K]
    (A : K →ₗ[ℝ] K) (N : K →ₗ[ℝ] H)
    (hA : ∀ k l : K, inner ℝ (A k) l = -inner ℝ k (A l))
    (hobs : ∀ k : K, (∀ j : ℕ, N ((A ^ j) k) = 0) → k = 0)
    (n : ℕ) (e : OrthonormalBasis (Fin n) ℝ K) :
    ∃ (m : Fin n → Fin n → ℝ), ∃ δ > 0, ∀ k : K,
      2 * (∑ i, ∑ j, m i j *
        (inner ℝ (k : H) (e i : H) * inner ℝ (A k : H) (e j : H) +
          inner ℝ (k : H) (e j : H) * inner ℝ (A k : H) (e i : H))) -
        2 * ‖N k‖ ^ 2 ≤ -δ * ‖k‖ ^ 2 := by
  classical
  rcases exists_bilinear_lyapunov_of_observable A N hA hobs with
    ⟨M, δ, hδ, hdec⟩
  have he (k : K) :
      (∑ i, inner ℝ (k : H) (e i : H) • e i) = k := by
    calc
      (∑ i, inner ℝ (k : H) (e i : H) • e i) =
          ∑ i, inner ℝ (e i) k • e i := by
            apply Finset.sum_congr rfl
            intro i hi
            congr 1
            exact real_inner_comm _ _
      _ = k := e.sum_repr' k
  have hexpand (k l : K) :
      M k l =
        ∑ i, ∑ j, M (e i) (e j) *
          (inner ℝ (k : H) (e i : H) *
            inner ℝ (l : H) (e j : H)) := by
    calc
      M k l =
          M (∑ i, inner ℝ (k : H) (e i : H) • e i) l := by
            rw [he k]
      _ = ∑ i, inner ℝ (k : H) (e i : H) * M (e i) l := by
        simp only [map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul]
      _ = ∑ i, ∑ j, M (e i) (e j) *
          (inner ℝ (k : H) (e i : H) *
            inner ℝ (l : H) (e j : H)) := by
        apply Finset.sum_congr rfl
        intro i hi
        calc
          inner ℝ (k : H) (e i : H) * M (e i) l =
              inner ℝ (k : H) (e i : H) *
                M (e i) (∑ j, inner ℝ (l : H) (e j : H) • e j) := by
                  rw [he l]
          _ = ∑ j, M (e i) (e j) *
              (inner ℝ (k : H) (e i : H) *
                inner ℝ (l : H) (e j : H)) := by
            simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
  have htensor (k l : K) :
      (∑ i, ∑ j, M (e i) (e j) *
        (inner ℝ (k : H) (e i : H) * inner ℝ (l : H) (e j : H) +
          inner ℝ (k : H) (e j : H) * inner ℝ (l : H) (e i : H))) =
        M k l + M l k := by
    rw [hexpand k l, hexpand l k]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  refine ⟨fun i j => M (e i) (e j), δ, hδ, ?_⟩
  intro k
  rw [htensor k (A k)]
  exact hdec k

/--
The nontrivial Lyapunov construction with an orthonormal basis already chosen.
The zero-dimensional case and the coordinate reconstruction are handled separately.
-/
private theorem exists_matrix_lyapunov_in_basis (K : Submodule ℝ H)
    [FiniteDimensional ℝ K] [Nontrivial K] (B : K →ₗ[ℝ] H)
    (hB : ∀ k l : K, inner ℝ (B k) (l : H) = -inner ℝ (k : H) (B l))
    (hno : ∀ θ : ℝ, ∀ k l : K,
      B k = -θ • (l : H) → B l = θ • (k : H) → k = 0 ∧ l = 0)
    (n : ℕ) (e : OrthonormalBasis (Fin n) ℝ K) :
    ∃ (A : K →ₗ[ℝ] K) (N : K →ₗ[ℝ] H)
        (m : Fin n → Fin n → ℝ),
      (∀ k : K, B k = (A k : H) + N k) ∧
      (∀ k l : K, inner ℝ (N k) (l : H) = 0) ∧
      ∃ δ > 0, ∀ k : K,
        2 * (∑ i, ∑ j, m i j *
          (inner ℝ (k : H) (e i : H) * inner ℝ (A k : H) (e j : H) +
            inner ℝ (k : H) (e j : H) * inner ℝ (A k : H) (e i : H))) -
          2 * ‖N k‖ ^ 2 ≤ -δ * ‖k‖ ^ 2 := by
  classical
  let A : K →ₗ[ℝ] K := K.orthogonalProjectionOnto.toLinearMap.comp B
  let N : K →ₗ[ℝ] H := B - K.subtype.comp A
  have hBA (k : K) : B k = (A k : H) + N k := by
    change B k = (A k : H) + (B k - (A k : H))
    abel
  have hproj (k l : K) :
      inner ℝ (A k) l = inner ℝ (B k) (l : H) := by
    change inner ℝ (K.orthogonalProjectionOnto (B k)) l =
      inner ℝ (B k) (l : H)
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
      (K := K) l (B k)
  have hN (k l : K) : inner ℝ (N k) (l : H) = 0 := by
    change inner ℝ (B k - (A k : H)) (l : H) = 0
    rw [inner_sub_left]
    change inner ℝ (B k) (l : H) - inner ℝ (A k) l = 0
    rw [hproj k l, sub_self]
  have hA (k l : K) : inner ℝ (A k) l = -inner ℝ k (A l) := by
    calc
      inner ℝ (A k) l = inner ℝ (B k) (l : H) := hproj k l
      _ = -inner ℝ (k : H) (B l) := hB k l
      _ = -inner ℝ (B l) (k : H) := by
        rw [real_inner_comm (k : H) (B l)]
      _ = -inner ℝ (A l) k := by
        rw [hproj l k]
      _ = -inner ℝ k (A l) := by
        rw [real_inner_comm (A l) k]
  have hrot : ∀ θ : ℝ, ∀ k l : K,
      N k = 0 → N l = 0 →
        A k = -θ • l → A l = θ • k → k = 0 ∧ l = 0 := by
    intro θ k l hNk hNl hAk hAl
    apply hno θ k l
    · calc
        B k = (A k : H) + N k := hBA k
        _ = (A k : H) := by rw [hNk, add_zero]
        _ = -θ • (l : H) :=
          congrArg (fun x : K => (x : H)) hAk
    · calc
        B l = (A l : H) + N l := hBA l
        _ = (A l : H) := by rw [hNl, add_zero]
        _ = θ • (k : H) :=
          congrArg (fun x : K => (x : H)) hAl
  have hobs : ∀ k : K, (∀ j : ℕ, N ((A ^ j) k) = 0) → k = 0 :=
    invisible_iterates_trivial A N hA hrot
  rcases exists_matrix_lyapunov_of_observable K A N hA hobs n e with
    ⟨m, δ, hδ, hdec⟩
  exact ⟨A, N, m, hBA, hN, δ, hδ, hdec⟩

/--
The remaining Lyapunov construction, in orthonormal coordinates on `K`.

Here `A` and `N` are the tangential and normal parts of `B`. The matrix `m`
describes a symmetric bilinear form using symmetrized coordinate tensors.
The final inequality is the conclusion of the observability and integration
steps, before extending the form to `H`.
-/
private theorem exists_matrix_lyapunov (K : Submodule ℝ H)
    [FiniteDimensional ℝ K] (B : K →ₗ[ℝ] H)
    (hB : ∀ k l : K, inner ℝ (B k) (l : H) = -inner ℝ (k : H) (B l))
    (hno : ∀ θ : ℝ, ∀ k l : K,
      B k = -θ • (l : H) → B l = θ • (k : H) → k = 0 ∧ l = 0) :
    ∃ (n : ℕ) (e : Fin n → K) (A : K →ₗ[ℝ] K) (N : K →ₗ[ℝ] H)
        (m : Fin n → Fin n → ℝ),
      (∀ k : K, ∑ i, inner ℝ (k : H) (e i : H) • e i = k) ∧
      (∀ k : K, B k = (A k : H) + N k) ∧
      (∀ k l : K, inner ℝ (N k) (l : H) = 0) ∧
      ∃ δ > 0, ∀ k : K,
        2 * (∑ i, ∑ j, m i j *
          (inner ℝ (k : H) (e i : H) * inner ℝ (A k : H) (e j : H) +
            inner ℝ (k : H) (e j : H) * inner ℝ (A k : H) (e i : H))) -
          2 * ‖N k‖ ^ 2 ≤ -δ * ‖k‖ ^ 2 := by
  classical
  rcases subsingleton_or_nontrivial K with hK | hK
  · letI : Subsingleton K := hK
    refine ⟨0, Fin.elim0, 0, B, (fun _ _ => 0), ?_, ?_, ?_,
      1, by norm_num, ?_⟩
    · intro k
      exact Subsingleton.elim _ _
    · intro k
      simp
    · intro k l
      have hk : k = 0 := Subsingleton.elim _ _
      simp [hk]
    · intro k
      have hk : k = 0 := Subsingleton.elim _ _
      simp [hk]
  · letI : Nontrivial K := hK
    let e : OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K :=
      stdOrthonormalBasis ℝ K
    rcases exists_matrix_lyapunov_in_basis K B hB hno
        (Module.finrank ℝ K) e with
      ⟨A, N, m, hBA, hN, δ, hδ, hdec⟩
    refine ⟨Module.finrank ℝ K, e, A, N, m, ?_, hBA, hN, δ, hδ, hdec⟩
    intro k
    calc
      (∑ i, inner ℝ (k : H) (e i : H) • e i) =
          ∑ i, inner ℝ (e i) k • e i := by
            apply Finset.sum_congr rfl
            intro i hi
            congr 1
            exact real_inner_comm _ _
      _ = k := e.sum_repr' k

end Auxiliary

/-- `K` is a finite-dimensional subspace and `B : K → H` a skew map. If no nonzero vector `k + i l` of the complexification
of `K` is an eigenvector of `B`, then a finite sum of squares `h ↦ Σ σ_i ⟨h, a_i⟩²` has a negative definite derivative
along `B` on `K`. -/
theorem exists_observer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (K : Submodule ℝ H)
    [FiniteDimensional ℝ K] (B : K →ₗ[ℝ] H)
    (hB : ∀ k l : K, inner ℝ (B k) (l : H) = -inner ℝ (k : H) (B l))
    (hno : ∀ θ : ℝ, ∀ k l : K, B k = -θ • (l : H) → B l = θ • (k : H) → k = 0 ∧ l = 0) :
    ∃ (n : ℕ) (σ : Fin n → ℝ) (a : Fin n → H), (∀ i, a i ∈ K ⊔ LinearMap.range B) ∧
      ∃ δ > 0, ∀ k : K, 2 * ∑ i, σ i * inner ℝ (k : H) (a i) * inner ℝ (B k) (a i) ≤ -δ * ‖k‖ ^ 2 := by
  classical
  rcases exists_matrix_lyapunov K B hB hno with
    ⟨n, e, A, N, m, he, hBA, hN, δ, hδ, hdec⟩
  let S : Submodule ℝ H := K ⊔ LinearMap.range B
  have heS (i : Fin n) : (e i : H) ∈ S := by
    exact (show K ≤ S from le_sup_left) (e i).property
  have hNS (i : Fin n) : N (e i) ∈ S := by
    have hN_eq : N (e i) = B (e i) - (A (e i) : H) := by
      rw [hBA (e i)]
      abel
    rw [hN_eq]
    apply S.sub_mem
    · exact (show LinearMap.range B ≤ S from le_sup_right) ⟨e i, rfl⟩
    · exact (show K ≤ S from le_sup_left) (A (e i)).property

  let F : H → H → ℝ := fun h h' =>
    ∑ i, ∑ j, m i j *
      (inner ℝ h (e i : H) * inner ℝ h' (e j : H) +
        inner ℝ h (e j : H) * inner ℝ h' (e i : H))
  let G : H → H → ℝ := fun h h' =>
    ∑ i, (inner ℝ h (e i : H) * inner ℝ h' (N (e i)) +
      inner ℝ h (N (e i)) * inner ℝ h' (e i : H))

  have hF : IsSupportedSquareSum S F := by
    dsimp only [F]
    apply supportedSquareSum_sum
    intro i hi
    apply supportedSquareSum_sum
    intro j hj
    exact supportedSquareSum_smul (m i j)
      (supportedSquareSum_symm (heS i) (heS j))
  have hG : IsSupportedSquareSum S G := by
    dsimp only [G]
    apply supportedSquareSum_sum
    intro i hi
    exact supportedSquareSum_symm (heS i) (hNS i)

  have hcoord (k : K) (i : Fin n) :
      inner ℝ (B k) (e i : H) = inner ℝ (A k : H) (e i : H) := by
    rw [hBA k, inner_add_left, hN k (e i), add_zero]
  have hcross (k : K) (i : Fin n) :
      inner ℝ (k : H) (N (e i)) = 0 := by
    rw [real_inner_comm]
    exact hN (e i) k
  have hNexp (k : K) :
      (∑ i, inner ℝ (k : H) (e i : H) • N (e i)) = N k := by
    calc
      _ = N (∑ i, inner ℝ (k : H) (e i : H) • e i) := by simp
      _ = N k := by rw [he k]

  have hFeval (k : K) :
      F (k : H) (B k) = F (k : H) (A k : H) := by
    simp only [F, hcoord]
  have hGeval (k : K) : G (k : H) (B k) = ‖N k‖ ^ 2 := by
    dsimp only [G]
    simp only [hcross k, zero_mul, add_zero]
    calc
      (∑ i, inner ℝ (k : H) (e i : H) * inner ℝ (B k) (N (e i))) =
          inner ℝ (B k) (∑ i, inner ℝ (k : H) (e i : H) • N (e i)) := by
            simp only [inner_sum, inner_smul_right]
      _ = inner ℝ (B k) (N k) := by rw [hNexp k]
      _ = ‖N k‖ ^ 2 := by
        rw [hBA k, inner_add_left]
        have ho : inner ℝ (A k : H) (N k) = 0 := by
          rw [real_inner_comm]
          exact hN k (A k)
        rw [ho, zero_add, real_inner_self_eq_norm_sq]

  rcases supportedSquareSum_add hF (supportedSquareSum_smul (-1) hG) with
    ⟨r, σ, a, ha, hrep⟩
  refine ⟨r, σ, a, ha, δ, hδ, ?_⟩
  intro k
  calc
    2 * (∑ i, σ i * inner ℝ (k : H) (a i) * inner ℝ (B k) (a i)) =
        2 * (F (k : H) (B k) - G (k : H) (B k)) := by
          rw [← hrep (k : H) (B k)]
          ring
    _ = 2 * F (k : H) (A k : H) - 2 * ‖N k‖ ^ 2 := by
      rw [hFeval k, hGeval k]
      ring
    _ ≤ -δ * ‖k‖ ^ 2 := hdec k

end ShearStability.Abstract
