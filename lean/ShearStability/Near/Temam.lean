-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.Setup
public import ShearStability.Concrete.WeakMeasurable
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The energy identity in a Hilbert triple
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Absolute continuity of a Banach-valued primitive follows by comparison with
the primitive of the norm. -/
private theorem temam_primitive_ac {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {s t : ℝ} (p : E)
    (hf : IntervalIntegrable f volume s t) :
    AbsolutelyContinuousOnInterval (fun r => p + ∫ q in s..r, f q) s t := by
  have h := hf.norm.absolutelyContinuousOnInterval_intervalIntegral
    (c := s) left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro I hI hsum
  refine lt_of_le_of_lt ?_ (hδ' I hI hsum)
  refine Finset.sum_le_sum fun i hi => ?_
  have hx := hf.mono_set (uIcc_subset_uIcc_left (hI.1 i hi).1)
  have hy := hf.mono_set (uIcc_subset_uIcc_left (hI.1 i hi).2)
  rw [dist_eq_norm, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left hx hy, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left hx.norm hy.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- The chain rule for a symmetric quadratic form on the dual space. -/
private theorem temam_quadratic (R : (V →L[ℝ] ℝ) →L[ℝ] V)
    (hsym : ∀ f g : V →L[ℝ] ℝ, f (R g) = g (R f))
    (X F : ℝ → V →L[ℝ] ℝ) {s t : ℝ}
    (hF : IntervalIntegrable F volume s t)
    (hX : ∀ r ∈ uIcc s t, X r = X s + ∫ q in s..r, F q) :
    X t (R (X t)) - X s (R (X s)) = 2 * ∫ r in s..t, F r (R (X r)) := by
  let P : ℝ → V →L[ℝ] ℝ := fun r => X s + ∫ q in s..r, F q
  have hP : AbsolutelyContinuousOnInterval P s t :=
    temam_primitive_ac (X s) hF
  have hPX : ∀ r ∈ uIcc s t, P r = X r := fun r hr => (hX r hr).symm
  let Q : (V →L[ℝ] ℝ) → ℝ := fun f => f (R f)
  have hQ : ContDiff ℝ 1 Q := by
    have hid : ContDiff ℝ 1 (fun f : V →L[ℝ] ℝ => f) := contDiff_id
    exact hid.clm_apply R.contDiff
  have hK : IsCompact (P '' uIcc s t) :=
    isCompact_uIcc.image_of_continuousOn hP.continuousOn
  obtain ⟨K, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hK hQ.locallyLipschitz.locallyLipschitzOn
  have hAC : AbsolutelyContinuousOnInterval (fun r => P r (R (P r))) s t :=
    hL.comp_absolutelyContinuousOnInterval (mapsTo_image P (uIcc s t)) hP
  calc
    X t (R (X t)) - X s (R (X s)) =
        P t (R (P t)) - P s (R (P s)) := by
          rw [hPX t right_mem_uIcc, hPX s left_mem_uIcc]
    _ = ∫ r in s..t, deriv (fun q => P q (R (P q))) r :=
      hAC.integral_deriv_eq_sub.symm
    _ = ∫ r in s..t, 2 * F r (R (X r)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hF.ae_hasDerivAt_integral] with r hr hr'
      have hm : r ∈ uIcc s t := uIoc_subset_uIcc hr'
      have hp : HasDerivAt P (F r) r :=
        (hr hm s left_mem_uIcc).const_add (X s)
      have hRp : HasDerivAt (fun q => R (P q)) (R (F r)) r :=
        R.hasFDerivAt.comp_hasDerivAt r hp
      rw [(hp.clm_apply hRp).deriv, hsym (P r) (F r), hPX r hm, two_mul]
    _ = 2 * ∫ r in s..t, F r (R (X r)) :=
      intervalIntegral.integral_const_mul _ _

/-- The regularized inverse of the form induced by the embedding. -/
private theorem temam_resolvent (A : V →L[ℝ] H) (ε : ℝ) :
    ∃ R : (V →L[ℝ] ℝ) →L[ℝ] V, 0 < ε →
      ∀ (f : V →L[ℝ] ℝ) (v : V),
        inner ℝ (A (R f)) (A v) + ε * inner ℝ (R f) v = f v := by
  by_cases hε : 0 < ε
  · let B₀ : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).bilinearComp A A
    let B₁ : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
    let B : V →L[ℝ] V →L[ℝ] ℝ := B₀ + ε • B₁
    have hB (v w : V) :
        B v w = inner ℝ (A v) (A w) + ε * inner ℝ v w := rfl
    have hco : IsCoercive B := by
      refine ⟨ε, hε, fun v => ?_⟩
      rw [hB, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      linarith only [sq_nonneg ‖A v‖]
    let e := hco.continuousLinearEquivOfBilin
    let D : (V →L[ℝ] ℝ) →L[ℝ] V :=
      (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨e.symm.toContinuousLinearMap.comp D, ?_⟩
    intro _ f v
    change B (e.symm (D f)) v = f v
    calc
      _ = inner ℝ (e (e.symm (D f))) v :=
        (hco.continuousLinearEquivOfBilin_apply (e.symm (D f)) v).symm
      _ = inner ℝ (D f) v := by rw [e.apply_symm_apply]
      _ = f v := InnerProductSpace.toDual_symm_apply
  · exact ⟨0, fun h => (hε h).elim⟩

/-- The regularized solution minimizes the sum of the squared residual and the
squared norm weighted by the regularization parameter. -/
private theorem temam_estimate (A : V →L[ℝ] H) {ε : ℝ} (hε : 0 < ε)
    (x : H) (z : V)
    (hz : ∀ v : V, inner ℝ (x - A z) (A v) = ε * inner ℝ z v) (v : V) :
    ‖x - A z‖ ^ 2 + ε * ‖z‖ ^ 2 ≤ ‖x - A v‖ ^ 2 + ε * ‖v‖ ^ 2 := by
  have h₁ := hz z
  have h₂ := hz v
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h₁
  rw [inner_sub_left] at h₂
  have h₃ := sq_nonneg ‖A z - A v‖
  have h₄ := mul_nonneg hε.le (sq_nonneg ‖z - v‖)
  rw [norm_sub_sq_real] at h₃ h₄
  rw [norm_sub_sq_real, norm_sub_sq_real]
  linarith only [h₁, h₂, h₃, h₄]

/-- Strong convergence of the regularized images for a dense-range operator. -/
private theorem temam_tendsto (A : V →L[ℝ] H) (hd : DenseRange A)
    (x : H) (z : ℝ → V)
    (hz : ∀ ε > 0, ∀ v : V,
      inner ℝ (x - A (z ε)) (A v) = ε * inner ℝ (z ε) v) :
    Tendsto (fun ε => A (z ε)) (𝓝[>] 0) (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨v, hv⟩ := hd.exists_dist_lt x hη
  rw [dist_eq_norm] at hv
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun ε : ℝ => ‖x - A v‖ ^ 2 + ε * ‖v‖ ^ 2)
      (𝓝[>] 0) (𝓝 (‖x - A v‖ ^ 2 + 0 * ‖v‖ ^ 2)) :=
    tendsto_const_nhds.add (hid.mul_const _)
  rw [zero_mul, add_zero] at ht
  have hsmall := ht.eventually_lt_const
    ((sq_lt_sq₀ (norm_nonneg _) hη.le).2 hv)
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hbound
  change 0 < ε at hε
  have hmain := temam_estimate A hε x (z ε) (hz ε hε) v
  have hnonneg := mul_nonneg hε.le (sq_nonneg ‖z ε‖)
  rw [dist_comm, dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hη.le).1
    (lt_of_le_of_lt ((le_add_of_nonneg_right hnonneg).trans hmain) hbound)

/-- For data in the range, the lifts converge strongly and are contractive.
The residual divided by the parameter solves the corresponding problem for
the adjoint. -/
private theorem temam_lift (A : V →L[ℝ] H) (hi : Function.Injective A)
    (v : V) (z : ℝ → V)
    (hz : ∀ ε > 0, ∀ w : V,
      inner ℝ (A v - A (z ε)) (A w) = ε * inner ℝ (z ε) w) :
    Tendsto z (𝓝[>] 0) (𝓝 v) ∧ ∀ ε > 0, ‖z ε‖ ≤ ‖v‖ := by
  have ha : DenseRange (ContinuousLinearMap.adjoint A) := by
    have hk : LinearMap.ker A.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hi
    change Dense (LinearMap.range (ContinuousLinearMap.adjoint A).toLinearMap : Set V)
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
      ← ContinuousLinearMap.orthogonal_ker A, hk, Submodule.bot_orthogonal_eq_top,
      Submodule.top_coe]
  let p : ℝ → H := fun ε => ε⁻¹ • (A v - A (z ε))
  have hres (ε : ℝ) (hε : 0 < ε) :
      ε • p ε = A v - A (z ε) :=
    smul_inv_smul₀ hε.ne' _
  have hp (ε : ℝ) (hε : 0 < ε) :
      ContinuousLinearMap.adjoint A (p ε) = z ε := by
    apply ext_inner_right ℝ
    intro w
    apply mul_left_cancel₀ hε.ne'
    rw [ContinuousLinearMap.adjoint_inner_left, ← real_inner_smul_left,
      hres ε hε, hz ε hε]
  have hlim : Tendsto (fun ε => ContinuousLinearMap.adjoint A (p ε))
      (𝓝[>] 0) (𝓝 v) := by
    refine temam_tendsto (ContinuousLinearMap.adjoint A) ha v p ?_
    intro ε hε w
    rw [hp ε hε, ContinuousLinearMap.adjoint_inner_right, map_sub,
      ← hres ε hε, real_inner_smul_left]
  constructor
  · refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hp ε hε
  · intro ε hε
    have h := temam_estimate A hε (A v) (z ε) (hz ε hε) v
    rw [sub_self, norm_zero] at h
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    apply (mul_le_mul_iff_right₀ hε).mp
    linarith only [h, sq_nonneg ‖A v - A (z ε)‖]

/-- Convergence of the regularized duality pairings in the integral. -/
private theorem temam_pairing (A : V →L[ℝ] H) (Z : ℝ → H →L[ℝ] V)
    (hZ : ∀ v : V, Tendsto (fun ε => Z ε (A v)) (𝓝[>] 0) (𝓝 v) ∧
      ∀ ε > 0, ‖Z ε (A v)‖ ≤ ‖v‖)
    {μ : Measure ℝ} {u : ℝ → H} {w : ℝ → V} {F : ℝ → V →L[ℝ] ℝ}
    (hl : ∀ᵐ r ∂μ, A (w r) = u r) (hw : MemLp w 2 μ) (hF : MemLp F 2 μ) :
    Tendsto (fun ε => ∫ r, F r (Z ε (u r)) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ r, F r (w r) ∂μ)) := by
  have hu : AEStronglyMeasurable u μ :=
    (A.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable).congr hl
  have heval : Continuous (fun p : (V →L[ℝ] ℝ) × V => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := fun ε r => F r (Z ε (u r))) (f := fun r => F r (w r))
    (fun r => ‖F r‖ * ‖w r‖) ?_ ?_ (hF.norm.integrable_mul hw.norm) ?_
  · refine Eventually.of_forall fun ε => ?_
    have hm : AEStronglyMeasurable (fun r => Z ε (u r)) μ :=
      (Z ε).continuous.comp_aestronglyMeasurable hu
    exact heval.comp_aestronglyMeasurable (hF.aestronglyMeasurable.prodMk hm)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [hl] with r hr
    rw [← hr]
    exact ((F r).le_opNorm (Z ε (A (w r)))).trans
      (mul_le_mul_of_nonneg_left ((hZ (w r)).2 ε hε) (norm_nonneg _))
  · filter_upwards [hl] with r hr
    rw [← hr]
    exact ((F r).continuous.tendsto (w r)).comp (hZ (w r)).1

variable [TopologicalSpace.SeparableSpace V]

/-- Integrated energy identity, with a weak equation on a dense subspace. -/
theorem triple_energy (A : V →L[ℝ] H) (hd : DenseRange A) (hi : Function.Injective A)
    (hc : IsCompactOperator A) (S : Submodule ℝ V) (hS : Dense (S : Set V))
    (u : ℝ → H) (w : ℝ → V) (F : ℝ → V →L[ℝ] ℝ) {s t : ℝ} (hst : s ≤ t)
    (hl : ∀ᵐ r ∂volume.restrict (Ioc s t), A (w r) = u r)
    (hw : MemLp w 2 (volume.restrict (Ioc s t)))
    (hF : MemLp F 2 (volume.restrict (Ioc s t)))
    (heq : ∀ φ ∈ S, ∀ a b, s ≤ a → a ≤ b → b ≤ t →
      inner ℝ (u b) (A φ) - inner ℝ (u a) (A φ) = ∫ r in a..b, F r φ) :
    ‖u t‖ ^ 2 - ‖u s‖ ^ 2 = 2 * ∫ r in s..t, F r (w r) := by
  classical
  let J : H →L[ℝ] V →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ H) A
  have hJ (x : H) (v : V) : J x v = inner ℝ x (A v) := rfl
  have hFi : IntervalIntegrable F volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 (hF.integrable one_le_two)
  have hX (r : ℝ) (hr : r ∈ uIcc s t) :
      J (u r) = J (u s) + ∫ q in s..r, F q := by
    have hFr := hFi.mono_set (uIcc_subset_uIcc_left hr)
    rw [uIcc_of_le hst] at hr
    apply ContinuousLinearMap.ext
    intro v
    refine hS.induction
      (P := fun φ => J (u r) φ = (J (u s) + ∫ q in s..r, F q) φ)
      ?_ ?_ v
    · intro φ hφ
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.intervalIntegral_apply hFr,
        hJ, hJ]
      exact sub_eq_iff_eq_add'.mp (heq φ hφ s r le_rfl hr.1 hr.2)
    · exact isClosed_eq (J (u r)).continuous
        (J (u s) + ∫ q in s..r, F q).continuous
  choose R hR using temam_resolvent A
  have hsym (ε : ℝ) (hε : 0 < ε) (f g : V →L[ℝ] ℝ) :
      f (R ε g) = g (R ε f) := by
    rw [← hR ε hε f (R ε g), ← hR ε hε g (R ε f),
      real_inner_comm (A (R ε g)) (A (R ε f)),
      real_inner_comm (R ε g) (R ε f)]
  let Z : ℝ → H →L[ℝ] V := fun ε => (R ε).comp J
  have hZ (x : H) (ε : ℝ) (hε : 0 < ε) (v : V) :
      inner ℝ (x - A (Z ε x)) (A v) = ε * inner ℝ (Z ε x) v := by
    rw [inner_sub_left]
    exact sub_eq_of_eq_add' (hR ε hε (J x) v).symm
  have hend (x : H) :
      Tendsto (fun ε => J x (Z ε x)) (𝓝[>] 0) (𝓝 (‖x‖ ^ 2)) := by
    change Tendsto (fun ε => inner ℝ x (A (Z ε x))) (𝓝[>] 0) (𝓝 (‖x‖ ^ 2))
    rw [← real_inner_self_eq_norm_sq]
    exact tendsto_const_nhds.inner
      (temam_tendsto A hd x (fun ε => Z ε x) (hZ x))
  have hV (v : V) :
      Tendsto (fun ε => Z ε (A v)) (𝓝[>] 0) (𝓝 v) ∧
        ∀ ε > 0, ‖Z ε (A v)‖ ≤ ‖v‖ :=
    temam_lift A hi v (fun ε => Z ε (A v)) (hZ (A v))
  have hint : Tendsto (fun ε => ∫ r in s..t, F r (Z ε (u r))) (𝓝[>] 0)
      (𝓝 (∫ r in s..t, F r (w r))) := by
    simp only [intervalIntegral.integral_of_le hst]
    exact temam_pairing A Z hV hl hw hF
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hend (u t)).sub (hend (u s))) (hint.const_mul 2) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact temam_quadratic (R ε) (hsym ε hε) (fun r => J (u r)) F hFi hX

end ShearStability.Near

end
