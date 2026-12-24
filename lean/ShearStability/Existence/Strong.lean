-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Existence.Lions
public import ShearStability.Concrete.WeakMeasurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Strong convergence in the mean
-/

@[expose] public section

namespace ShearStability.Existence

open MeasureTheory Set Filter Topology

private lemma norm_le_of_weak_limit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : ℕ → H} {y : H} {M : ℝ}
    (hb : ∀ k, ‖x k‖ ≤ M)
    (hw : ∀ g : H,
      Tendsto (fun k => inner ℝ (x k) g) atTop (𝓝 (inner ℝ y g))) :
    ‖y‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg (x 0)).trans (hb 0)
  by_cases hy : ‖y‖ = 0
  · simpa only [hy] using hM
  · have hp : 0 < ‖y‖ :=
      lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    have hi : inner ℝ y y ≤ M * ‖y‖ := by
      apply le_of_tendsto (hw y)
      exact Filter.Eventually.of_forall fun k =>
        (real_inner_le_norm (x k) y).trans
          (mul_le_mul_of_nonneg_right (hb k) (norm_nonneg y))
    have hm : ‖y‖ * ‖y‖ ≤ M * ‖y‖ := by
      simpa only [real_inner_self_eq_norm_sq, pow_two] using hi
    by_contra h
    have hprod : 0 < (‖y‖ - M) * ‖y‖ :=
      mul_pos (sub_pos.mpr (lt_of_not_ge h)) hp
    nlinarith [hm]

private lemma weakly_continuous_aestronglyMeasurable_Ioc
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {T : ℝ} {u : ℝ → H}
    (hu : ∀ g : H,
      ContinuousOn (fun t => inner ℝ (u t) g) (Icc 0 T)) :
    AEStronglyMeasurable u (volume.restrict (Ioc 0 T)) := by
  apply ShearStability.aestronglyMeasurable_of_inner
  intro g
  have hc : ContinuousOn (fun t => inner ℝ (u t) g) (Ioc 0 T) :=
    (hu g).mono (fun _ ht => ⟨le_of_lt ht.1, ht.2⟩)
  exact hc.aestronglyMeasurable measurableSet_Ioc

private lemma tendsto_scalar_mean
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : V →L[ℝ] H} {T M : ℝ} (hT : 0 ≤ T)
    {v : ℕ → ℝ → V} {u : ℝ → H}
    (hv : ∀ k, ContinuousOn (v k) (Icc 0 T))
    (hu : ∀ g : H,
      ContinuousOn (fun t => inner ℝ (u t) g) (Icc 0 T))
    (hb : ∀ k, ∀ t ∈ Icc 0 T, ‖A (v k t)‖ ≤ M)
    (hub : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M)
    (hw : ∀ t ∈ Icc 0 T, ∀ g : H,
      Tendsto (fun k => inner ℝ (A (v k t)) g) atTop
        (𝓝 (inner ℝ (u t) g)))
    (g : H) :
    Tendsto
      (fun k => ∫ r in (0 : ℝ)..T,
        inner ℝ (A (v k r) - u r) g ^ 2)
      atTop (𝓝 0) := by
  let B : ℝ := ((2 * M) * ‖g‖) ^ 2
  have hlim :
      Tendsto
        (fun k => ∫ r in Ioc (0 : ℝ) T,
          inner ℝ (A (v k r) - u r) g ^ 2)
        atTop (𝓝 (∫ _r in Ioc (0 : ℝ) T, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => B)
    · intro k
      have hc₀ :
          ContinuousOn (fun r => inner ℝ (A (v k r)) g) (Icc 0 T) :=
        (A.continuous.comp_continuousOn (hv k)).inner continuousOn_const
      have hc :
          ContinuousOn
            (fun r => (inner ℝ (A (v k r)) g - inner ℝ (u r) g) ^ 2)
            (Ioc 0 T) :=
        (((hc₀.sub (hu g)).pow 2).mono
          (fun _ hr => ⟨le_of_lt hr.1, hr.2⟩))
      simpa only [inner_sub_left] using
        hc.aestronglyMeasurable measurableSet_Ioc
    · exact
        (intervalIntegrable_const :
          IntervalIntegrable (fun _ : ℝ => B) volume 0 T).1
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr' : r ∈ Icc 0 T := ⟨le_of_lt hr.1, hr.2⟩
      have hdiff : ‖A (v k r) - u r‖ ≤ 2 * M := by
        calc
          ‖A (v k r) - u r‖ ≤ ‖A (v k r)‖ + ‖u r‖ :=
            norm_sub_le _ _
          _ ≤ M + M := add_le_add (hb k r hr') (hub r hr')
          _ = 2 * M := by ring
      have hi :
          ‖inner ℝ (A (v k r) - u r) g‖ ≤ (2 * M) * ‖g‖ :=
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hdiff (norm_nonneg g))
      change ‖inner ℝ (A (v k r) - u r) g ^ 2‖ ≤
        ((2 * M) * ‖g‖) ^ 2
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hi 2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr' : r ∈ Icc 0 T := ⟨le_of_lt hr.1, hr.2⟩
      have hg :
          Tendsto (fun k => inner ℝ (A (v k r) - u r) g)
            atTop (𝓝 (0 : ℝ)) := by
        simpa only [inner_sub_left, sub_self] using
          (hw r hr' g).sub_const (inner ℝ (u r) g)
      simpa using hg.pow 2
  simpa only [integral_zero, intervalIntegral.integral_of_le hT] using hlim

/-- A fixed error can be used as a time-dependent test function:
the resulting pairing still converges by dominated convergence. -/
private lemma tendsto_weak_error_pairing
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : V →L[ℝ] H} {T M : ℝ} (hT : 0 ≤ T)
    {v : ℕ → ℝ → V} {u : ℝ → H}
    (hv : ∀ k, ContinuousOn (v k) (Icc 0 T))
    (hum : AEStronglyMeasurable u (volume.restrict (Ioc 0 T)))
    (hb : ∀ k, ∀ t ∈ Icc 0 T, ‖A (v k t)‖ ≤ M)
    (hub : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M)
    (hw : ∀ t ∈ Icc 0 T, ∀ g : H,
      Tendsto (fun k => inner ℝ (A (v k t)) g) atTop
        (𝓝 (inner ℝ (u t) g)))
    (k : ℕ) :
    Tendsto
      (fun l => ∫ r in (0 : ℝ)..T,
        inner ℝ (A (v k r) - u r) (A (v l r) - u r))
      atTop (𝓝 0) := by
  have hM : 0 ≤ M :=
    (norm_nonneg (A (v 0 0))).trans (hb 0 0 ⟨le_rfl, hT⟩)
  have hz (j : ℕ) :
      AEStronglyMeasurable (fun r => A (v j r) - u r)
        (volume.restrict (Ioc 0 T)) := by
    have hc : ContinuousOn (fun r => A (v j r)) (Ioc 0 T) :=
      (A.continuous.comp_continuousOn (hv j)).mono
        (fun _ hr => ⟨le_of_lt hr.1, hr.2⟩)
    exact (hc.aestronglyMeasurable measurableSet_Ioc).sub hum
  have hbound : ∀ j, ∀ r ∈ Icc 0 T, ‖A (v j r) - u r‖ ≤ 2 * M := by
    intro j r hr
    calc
      ‖A (v j r) - u r‖ ≤ ‖A (v j r)‖ + ‖u r‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hb j r hr) (hub r hr)
      _ = 2 * M := by ring
  have hlim :
      Tendsto
        (fun l => ∫ r in Ioc (0 : ℝ) T,
          inner ℝ (A (v k r) - u r) (A (v l r) - u r))
        atTop (𝓝 (∫ _r in Ioc (0 : ℝ) T, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence
      (fun _ => (2 * M) ^ 2)
    · intro l
      exact (hz k).inner (hz l)
    · exact
        (intervalIntegrable_const :
          IntervalIntegrable (fun _ : ℝ => (2 * M) ^ 2) volume 0 T).1
    · intro l
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr' : r ∈ Icc 0 T := ⟨le_of_lt hr.1, hr.2⟩
      calc
        ‖inner ℝ (A (v k r) - u r) (A (v l r) - u r)‖
            ≤ ‖A (v k r) - u r‖ * ‖A (v l r) - u r‖ :=
          norm_inner_le_norm _ _
        _ ≤ (2 * M) * (2 * M) :=
          mul_le_mul (hbound k r hr') (hbound l r hr')
            (norm_nonneg _) (by positivity)
        _ = (2 * M) ^ 2 := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr' : r ∈ Icc 0 T := ⟨le_of_lt hr.1, hr.2⟩
      have hg :
          Tendsto
            (fun l =>
              inner ℝ (A (v l r) - u r) (A (v k r) - u r))
            atTop (𝓝 (0 : ℝ)) := by
        simpa only [inner_sub_left, sub_self] using
          (hw r hr' (A (v k r) - u r)).sub_const
            (inner ℝ (u r) (A (v k r) - u r))
      have heq :
          (fun l => inner ℝ (A (v k r) - u r) (A (v l r) - u r)) =
            (fun l => inner ℝ (A (v l r) - u r) (A (v k r) - u r)) := by
        funext l
        exact real_inner_comm _ _
      rw [heq]
      exact hg
  simpa only [integral_zero, intervalIntegral.integral_of_le hT] using hlim

private lemma integrable_bounded_Ioc
    {T B : ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 T)))
    (hb : ∀ r ∈ Icc 0 T, ‖f r‖ ≤ B) :
    Integrable f (volume.restrict (Ioc 0 T)) := by
  apply
    ((intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ => B) volume 0 T).1).mono' hf
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hb r ⟨le_of_lt hr.1, hr.2⟩

private lemma pointwise_error_estimate
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : V →L[ℝ] H} {d : ℕ → H}
    {ε C : ℝ} {N : ℕ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hL : ∀ x : V,
      ‖A x‖ ^ 2 ≤ ε * ‖x‖ ^ 2 +
        C * ∑ i ∈ Finset.range N, inner ℝ (A x) (d i) ^ 2)
    (x y : V) (w : H) :
    ‖A x - w‖ ^ 2 ≤
      2 * ε * (‖x‖ ^ 2 + ‖y‖ ^ 2) +
        2 * C * (∑ i ∈ Finset.range N,
          inner ℝ (A x - w) (d i) ^ 2) +
        2 * C * (∑ i ∈ Finset.range N,
          inner ℝ (A y - w) (d i) ^ 2) +
        2 * inner ℝ (A x - w) (A y - w) := by
  have hdiff :
      ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    calc
      ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
      _ ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
        nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hid : A (x - y) = (A x - w) - (A y - w) := by
    rw [map_sub]
    abel
  have hcoeff (i : ℕ) :
      inner ℝ (A (x - y)) (d i) ^ 2 ≤
        2 * (inner ℝ (A x - w) (d i) ^ 2 +
          inner ℝ (A y - w) (d i) ^ 2) := by
    rw [hid, inner_sub_left]
    nlinarith [
      sq_nonneg
        (inner ℝ (A x - w) (d i) + inner ℝ (A y - w) (d i))]
  have hsum :
      (∑ i ∈ Finset.range N, inner ℝ (A (x - y)) (d i) ^ 2) ≤
        2 * (∑ i ∈ Finset.range N,
          inner ℝ (A x - w) (d i) ^ 2) +
        2 * (∑ i ∈ Finset.range N,
          inner ℝ (A y - w) (d i) ^ 2) := by
    calc
      _ ≤ ∑ i ∈ Finset.range N,
          2 * (inner ℝ (A x - w) (d i) ^ 2 +
            inner ℝ (A y - w) (d i) ^ 2) :=
        Finset.sum_le_sum (fun i _hi => hcoeff i)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have he := mul_le_mul_of_nonneg_left hdiff hε.le
  have hs := mul_le_mul_of_nonneg_left hsum hC
  have hh := hL (x - y)
  have hn : ‖A (x - y)‖ ^ 2 = ‖A x - w‖ ^ 2 - 2 * inner ℝ (A x - w) (A y - w) + ‖A y - w‖ ^ 2 := by
    rw [hid, norm_sub_sq_real]
  rw [hn] at hh
  nlinarith only [hh, he, hs, sq_nonneg ‖A y - w‖]

/-- The two-index estimate. -/
private lemma pairwise_mean_error_estimate
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : V →L[ℝ] H} {d : ℕ → H} {T M : ℝ} (hT : 0 ≤ T)
    {v : ℕ → ℝ → V} {u : ℝ → H}
    (hv : ∀ k, ContinuousOn (v k) (Icc 0 T))
    (hum : AEStronglyMeasurable u (volume.restrict (Ioc 0 T)))
    (hb : ∀ k, ∀ t ∈ Icc 0 T, ‖A (v k t)‖ ≤ M)
    (hub : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M)
    (hK : ∀ k, ∫ r in (0 : ℝ)..T, ‖v k r‖ ^ 2 ≤ M)
    {ε C : ℝ} {N : ℕ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hL : ∀ x : V,
      ‖A x‖ ^ 2 ≤ ε * ‖x‖ ^ 2 +
        C * ∑ i ∈ Finset.range N, inner ℝ (A x) (d i) ^ 2)
    (k l : ℕ) :
    (∫ r in (0 : ℝ)..T, ‖A (v k r) - u r‖ ^ 2) ≤
      4 * ε * M +
        2 * C * (∑ i ∈ Finset.range N,
          ∫ r in (0 : ℝ)..T,
            inner ℝ (A (v k r) - u r) (d i) ^ 2) +
        2 * C * (∑ i ∈ Finset.range N,
          ∫ r in (0 : ℝ)..T,
            inner ℝ (A (v l r) - u r) (d i) ^ 2) +
        2 * (∫ r in (0 : ℝ)..T,
          inner ℝ (A (v k r) - u r) (A (v l r) - u r)) := by
  simp only [intervalIntegral.integral_of_le hT] at hK ⊢
  let z : ℕ → ℝ → H := fun j r => A (v j r) - u r
  let F : ℕ → ℕ → ℝ → ℝ :=
    fun j i r => inner ℝ (z j r) (d i) ^ 2
  have hM : 0 ≤ M :=
    (norm_nonneg (A (v 0 0))).trans (hb 0 0 ⟨le_rfl, hT⟩)
  have hz (j : ℕ) :
      AEStronglyMeasurable (z j) (volume.restrict (Ioc 0 T)) := by
    have hc : ContinuousOn (fun r => A (v j r)) (Ioc 0 T) :=
      (A.continuous.comp_continuousOn (hv j)).mono
        (fun _ hr => ⟨le_of_lt hr.1, hr.2⟩)
    exact (hc.aestronglyMeasurable measurableSet_Ioc).sub hum
  have hbound (j : ℕ) (r : ℝ) (hr : r ∈ Icc 0 T) :
      ‖z j r‖ ≤ 2 * M := by
    calc
      ‖z j r‖ ≤ ‖A (v j r)‖ + ‖u r‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hb j r hr) (hub r hr)
      _ = 2 * M := by ring
  have he (j : ℕ) :
      Integrable (fun r => ‖v j r‖ ^ 2)
        (volume.restrict (Ioc 0 T)) := by
    have hc : ContinuousOn (fun r => ‖v j r‖ ^ 2) (Icc 0 T) :=
      (hv j).norm.pow 2
    have hi : IntervalIntegrable (fun r => ‖v j r‖ ^ 2) volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le hT] using hc
    exact hi.1
  have ha :
      Integrable (fun r => ‖z k r‖ ^ 2)
        (volume.restrict (Ioc 0 T)) := by
    apply integrable_bounded_Ioc (B := (2 * M) ^ 2) ((hz k).norm.pow 2)
    intro r hr
    change ‖‖z k r‖ ^ 2‖ ≤ (2 * M) ^ 2
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound k r hr) 2
  have hF (j i : ℕ) :
      Integrable (F j i) (volume.restrict (Ioc 0 T)) := by
    have hm :
        AEStronglyMeasurable (fun r => inner ℝ (z j r) (d i))
          (volume.restrict (Ioc 0 T)) :=
      (hz j).inner aestronglyMeasurable_const
    apply integrable_bounded_Ioc
      (B := ((2 * M) * ‖d i‖) ^ 2) (hm.pow 2)
    intro r hr
    change ‖inner ℝ (z j r) (d i) ^ 2‖ ≤ ((2 * M) * ‖d i‖) ^ 2
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hbound j r hr) (norm_nonneg _))
  have hp :
      Integrable (fun r => inner ℝ (z k r) (z l r))
        (volume.restrict (Ioc 0 T)) := by
    apply integrable_bounded_Ioc (B := (2 * M) ^ 2) ((hz k).inner (hz l))
    intro r hr
    calc
      ‖inner ℝ (z k r) (z l r)‖ ≤ ‖z k r‖ * ‖z l r‖ :=
        norm_inner_le_norm _ _
      _ ≤ (2 * M) * (2 * M) :=
        mul_le_mul (hbound k r hr) (hbound l r hr)
          (norm_nonneg _) (by positivity)
      _ = (2 * M) ^ 2 := by ring
  have hsum (j : ℕ) (s : Finset ℕ) :
      Integrable (fun r => ∑ i ∈ s, F j i r)
          (volume.restrict (Ioc 0 T)) ∧
        (∫ r in Ioc (0 : ℝ) T, ∑ i ∈ s, F j i r) =
          ∑ i ∈ s, ∫ r in Ioc (0 : ℝ) T, F j i r := by
    induction s using Finset.induction_on with
    | empty =>
        simp
    | @insert i s hi ih =>
        constructor
        · exact ((hF j i).add ih.1).congr (Filter.Eventually.of_forall fun r => by simp only [Pi.add_apply, Finset.sum_insert hi])
        · simp only [Finset.sum_insert hi]
          rw [integral_add (hF j i) ih.1, ih.2]
  have hE := ((he k).add (he l)).const_mul (2 * ε)
  have hSk := (hsum k (Finset.range N)).1.const_mul (2 * C)
  have hSl := (hsum l (Finset.range N)).1.const_mul (2 * C)
  have hP := hp.const_mul 2
  have hmono :
      (∫ r in Ioc (0 : ℝ) T, ‖z k r‖ ^ 2) ≤
        ∫ r in Ioc (0 : ℝ) T,
          2 * ε * (‖v k r‖ ^ 2 + ‖v l r‖ ^ 2) +
            2 * C * (∑ i ∈ Finset.range N, F k i r) +
            2 * C * (∑ i ∈ Finset.range N, F l i r) +
            2 * inner ℝ (z k r) (z l r) := by
    apply integral_mono_ae ha (((hE.add hSk).add hSl).add hP)
    exact Filter.Eventually.of_forall fun r =>
      pointwise_error_estimate hε hC hL (v k r) (v l r) (u r)
  have e₁ := integral_add ((hE.add hSk).add hSl) hP
  have e₂ := integral_add (hE.add hSk) hSl
  have e₃ := integral_add hE hSk
  have e₄ := integral_add (he k) (he l)
  simp only [Pi.add_apply] at e₁ e₂ e₃ e₄
  rw [e₁, e₂, e₃] at hmono
  simp only [integral_const_mul, e₄,
    (hsum k (Finset.range N)).2,
    (hsum l (Finset.range N)).2] at hmono
  have henergy :
      2 * ε * ((∫ r in Ioc (0 : ℝ) T, ‖v k r‖ ^ 2) +
        (∫ r in Ioc (0 : ℝ) T, ‖v l r‖ ^ 2)) ≤
        4 * ε * M := by
    calc
      _ ≤ 2 * ε * (M + M) :=
        mul_le_mul_of_nonneg_left (add_le_add (hK k) (hK l)) (by positivity)
      _ = 4 * ε * M := by ring
  dsimp only [F, z] at hmono
  linarith only [hmono, henergy]

/--
Integrate the finite-mode inequality and pass to the weak limit in its second
sequence index. The mixed term tends to zero by dominated convergence, so
neither Fatou's lemma nor a subsequence construction is needed here.
-/
private lemma mean_error_estimate
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : V →L[ℝ] H} {d : ℕ → H} {T M : ℝ} (hT : 0 ≤ T)
    {v : ℕ → ℝ → V} {u : ℝ → H}
    (hv : ∀ k, ContinuousOn (v k) (Icc 0 T))
    (hum : AEStronglyMeasurable u (volume.restrict (Ioc 0 T)))
    (hb : ∀ k, ∀ t ∈ Icc 0 T, ‖A (v k t)‖ ≤ M)
    (hub : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M)
    (hK : ∀ k, ∫ r in (0 : ℝ)..T, ‖v k r‖ ^ 2 ≤ M)
    (hw : ∀ t ∈ Icc 0 T, ∀ g : H,
      Tendsto (fun k => inner ℝ (A (v k t)) g) atTop
        (𝓝 (inner ℝ (u t) g)))
    (hcoeff : ∀ g : H,
      Tendsto
        (fun k => ∫ r in (0 : ℝ)..T,
          inner ℝ (A (v k r) - u r) g ^ 2)
        atTop (𝓝 0))
    {ε C : ℝ} {N : ℕ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hL : ∀ x : V,
      ‖A x‖ ^ 2 ≤ ε * ‖x‖ ^ 2 +
        C * ∑ i ∈ Finset.range N, inner ℝ (A x) (d i) ^ 2)
    (k : ℕ) :
    (∫ r in (0 : ℝ)..T, ‖A (v k r) - u r‖ ^ 2) ≤
      4 * ε * M +
        2 * C * ∑ i ∈ Finset.range N,
          ∫ r in (0 : ℝ)..T, inner ℝ (A (v k r) - u r) (d i) ^ 2 := by
  let B : ℝ :=
    4 * ε * M +
      2 * C * ∑ i ∈ Finset.range N,
        ∫ r in (0 : ℝ)..T, inner ℝ (A (v k r) - u r) (d i) ^ 2
  have hs :
      Tendsto
        (fun l => 2 * C * ∑ i ∈ Finset.range N,
          ∫ r in (0 : ℝ)..T,
            inner ℝ (A (v l r) - u r) (d i) ^ 2)
        atTop (𝓝 (0 : ℝ)) := by
    have hs₀ :
        Tendsto
          (fun l => ∑ i ∈ Finset.range N,
            ∫ r in (0 : ℝ)..T,
              inner ℝ (A (v l r) - u r) (d i) ^ 2)
          atTop (𝓝 (∑ _i ∈ Finset.range N, (0 : ℝ))) :=
      tendsto_finset_sum (Finset.range N) (fun i _hi => hcoeff (d i))
    simpa using hs₀.const_mul (2 * C)
  have hcross :
      Tendsto
        (fun l => ∫ r in (0 : ℝ)..T,
          inner ℝ (A (v k r) - u r) (A (v l r) - u r))
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_weak_error_pairing hT hv hum hb hub hw k
  have ht :
      Tendsto
        (fun l =>
          B +
            2 * C * (∑ i ∈ Finset.range N,
              ∫ r in (0 : ℝ)..T,
                inner ℝ (A (v l r) - u r) (d i) ^ 2) +
            2 * (∫ r in (0 : ℝ)..T,
              inner ℝ (A (v k r) - u r) (A (v l r) - u r)))
        atTop (𝓝 B) := by
    simpa only [add_zero, mul_zero] using
      ((tendsto_const_nhds :
        Tendsto (fun _l : ℕ => B) atTop (𝓝 B)).add hs).add
        (hcross.const_mul 2)
  apply ge_of_tendsto ht
  exact Filter.Eventually.of_forall fun l =>
    pairwise_mean_error_estimate hT hv hum hb hub hK hε hC hL k l

/-- Paths that are bounded in the mean in `V` and converge weakly at every time converge strongly in the mean, if the embedding is compact. -/
theorem tendsto_strong {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {A : V →L[ℝ] H} (hA : IsCompactOperator A) {d : ℕ → H} (hd : Dense (Submodule.span ℝ (range d) : Set H)) {T M : ℝ} (hT : 0 ≤ T)
    {v : ℕ → ℝ → V} {u : ℝ → H} (hv : ∀ k, ContinuousOn (v k) (Icc 0 T)) (hu : ∀ h : H, ContinuousOn (fun t => inner ℝ (u t) h) (Icc 0 T))
    (hb : ∀ k, ∀ t ∈ Icc 0 T, ‖A (v k t)‖ ≤ M) (hK : ∀ k, ∫ r in (0 : ℝ)..T, ‖v k r‖ ^ 2 ≤ M)
    (hw : ∀ t ∈ Icc 0 T, ∀ h : H, Tendsto (fun k => inner ℝ (A (v k t)) h) atTop (𝓝 (inner ℝ (u t) h))) :
    Tendsto (fun k => ∫ r in (0 : ℝ)..T, ‖A (v k r) - u r‖ ^ 2) atTop (𝓝 0) := by
  have hM : 0 ≤ M :=
    (norm_nonneg (A (v 0 0))).trans (hb 0 0 ⟨le_rfl, hT⟩)
  have hub : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M := by
    intro t ht
    exact norm_le_of_weak_limit (fun k => hb k t ht) (hw t ht)
  have hum : AEStronglyMeasurable u (volume.restrict (Ioc 0 T)) :=
    weakly_continuous_aestronglyMeasurable_Ioc hu
  have hcoeff : ∀ g : H,
      Tendsto
        (fun k => ∫ r in (0 : ℝ)..T,
          inner ℝ (A (v k r) - u r) g ^ 2)
        atTop (𝓝 0) :=
    fun g => tendsto_scalar_mean hT hv hu hb hub hw g
  apply Metric.tendsto_nhds.2
  intro δ hδ
  let ε : ℝ := δ / (8 * (M + 1))
  have hden : 0 < 8 * (M + 1) := by positivity
  have hε : 0 < ε := by
    dsimp only [ε]
    exact div_pos hδ hden
  have heq : ε * (8 * (M + 1)) = δ := by
    dsimp only [ε]
    exact div_mul_cancel₀ δ (ne_of_gt hden)
  have hsmall : 4 * ε * M < δ / 2 := by
    nlinarith [heq]
  obtain ⟨N, C, hC, hL⟩ := lions hA hd hε
  have hsum :
      Tendsto
        (fun k => 2 * C * ∑ i ∈ Finset.range N,
          ∫ r in (0 : ℝ)..T,
            inner ℝ (A (v k r) - u r) (d i) ^ 2)
        atTop (𝓝 (0 : ℝ)) := by
    have hs :
        Tendsto
          (fun k => ∑ i ∈ Finset.range N,
            ∫ r in (0 : ℝ)..T,
              inner ℝ (A (v k r) - u r) (d i) ^ 2)
          atTop (𝓝 (∑ _i ∈ Finset.range N, (0 : ℝ))) :=
      tendsto_finset_sum (Finset.range N) (fun i _hi => hcoeff (d i))
    simpa using hs.const_mul (2 * C)
  have hs_event :
      ∀ᶠ k in atTop,
        2 * C * (∑ i ∈ Finset.range N,
          ∫ r in (0 : ℝ)..T,
            inner ℝ (A (v k r) - u r) (d i) ^ 2) < δ / 2 :=
    (tendsto_order.1 hsum).2 (δ / 2) (by positivity)
  filter_upwards [hs_event] with k hk
  have hbound :=
    mean_error_estimate hT hv hum hb hub hK hw hcoeff hε hC hL k
  have hnonneg :
      0 ≤ ∫ r in (0 : ℝ)..T, ‖A (v k r) - u r‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hlt :
      (∫ r in (0 : ℝ)..T, ‖A (v k r) - u r‖ ^ 2) < δ := by
    linarith
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hlt

end ShearStability.Existence
