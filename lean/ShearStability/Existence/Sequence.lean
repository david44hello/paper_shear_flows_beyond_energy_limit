-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Existence.Step

/-!
# The sequence of approximations
-/

@[expose] public section

namespace ShearStability.Existence

open MeasureTheory Set Filter Topology

open Abstract

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [TopologicalSpace.SeparableSpace V] {E : EnergySystem H V}

/-- The span of the first `n` test fields. -/
private def galerkinSpace (G : Frame E) (n : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range fun i : Fin n => G.d i)

private theorem galerkinSpace_finite (G : Frame E) (n : ℕ) :
    FiniteDimensional ℝ (galerkinSpace G n) := by
  unfold galerkinSpace
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private theorem galerkinSpace_le_test (G : Frame E) (n : ℕ) :
    galerkinSpace G n ≤ E.test := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact G.d_mem i

private theorem galerkinSpace_mem (G : Frame E) {i n : ℕ} (hi : i < n) :
    G.d i ∈ galerkinSpace G n := by
  exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

private theorem galerkinSpace_mono (G : Frame E) :
    Monotone (galerkinSpace G) := by
  intro m n hmn
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hmn⟩, rfl⟩

private theorem galerkinSpace_image_finite (G : Frame E) (n : ℕ) :
    FiniteDimensional ℝ ((galerkinSpace G n).map E.emb.toLinearMap) := by
  unfold galerkinSpace
  rw [Submodule.map_span]
  exact FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).image _)

private theorem galerkinSpace_image_eventually_mem (G : Frame E) {z : H}
    (hz : z ∈ Submodule.span ℝ (range fun i => E.emb (G.d i))) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      z ∈ (galerkinSpace G n).map E.emb.toLinearMap := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
      rcases hz with ⟨i, rfl⟩
      refine ⟨i + 1, ?_⟩
      intro n hn
      exact ⟨G.d i,
        galerkinSpace_mem G (lt_of_lt_of_le (Nat.lt_succ_self i) hn), rfl⟩
  | zero =>
      exact ⟨0, fun n _ =>
        ((galerkinSpace G n).map E.emb.toLinearMap).zero_mem⟩
  | add z w hz hw ihz ihw =>
      rcases ihz with ⟨N, hN⟩
      rcases ihw with ⟨M, hM⟩
      refine ⟨max N M, ?_⟩
      intro n hn
      exact ((galerkinSpace G n).map E.emb.toLinearMap).add_mem
        (hN n (le_trans (le_max_left N M) hn))
        (hM n (le_trans (le_max_right N M) hn))
  | smul a z hz ihz =>
      rcases ihz with ⟨N, hN⟩
      exact ⟨N, fun n hn =>
        ((galerkinSpace G n).map E.emb.toLinearMap).smul_mem a (hN n hn)⟩

/-- Initial data in the Galerkin spaces, with the required norm bound and limit. -/
private theorem exists_initial_galerkin_data (G : Frame E) (u₀ : H) :
    ∃ x : ℕ → V,
      (∀ n, x n ∈ galerkinSpace G n) ∧
      (∀ n, ‖E.emb (x n)‖ ≤ ‖u₀‖) ∧
      Tendsto (fun n => E.emb (x n)) atTop (𝓝 u₀) := by
  classical
  let K : ℕ → Submodule ℝ H :=
    fun n => (galerkinSpace G n).map E.emb.toLinearMap
  letI (n : ℕ) : FiniteDimensional ℝ (K n) :=
    galerkinSpace_image_finite G n
  let y : (n : ℕ) → K n :=
    fun n => (K n).orthogonalProjectionOnto u₀
  have hy : ∀ n : ℕ, ∃ z : V,
      z ∈ galerkinSpace G n ∧ E.emb z = (y n : H) := by
    intro n
    exact (y n).property
  choose x hx hxy using hy
  refine ⟨x, hx, ?_, ?_⟩
  · intro n
    rw [hxy n]
    exact (K n).norm_orthogonalProjectionOnto_apply_le u₀
  · have ht : Tendsto (fun n => (y n : H)) atTop (𝓝 u₀) := by
      refine Metric.tendsto_atTop.mpr ?_
      intro ε hε
      rcases Metric.mem_closure_iff.mp (G.dense_span u₀)
          (ε / 2) (half_pos hε) with ⟨z, hz, hdist⟩
      have hclose : ‖u₀ - z‖ < ε / 2 := by
        simpa only [dist_eq_norm, norm_sub_rev u₀ z] using hdist
      rcases galerkinSpace_image_eventually_mem G hz with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro n hn
      have hzK : z ∈ K n := hN n hn
      have hfix : ((K n).orthogonalProjectionOnto z : H) = z := by
        exact congrArg (fun w : K n => (w : H))
          ((K n).orthogonalProjectionOnto_mem_subspace_eq_self ⟨z, hzK⟩)
      have herr : ‖(y n : H) - z‖ ≤ ‖u₀ - z‖ := by
        have heq :
            ((K n).orthogonalProjectionOnto (u₀ - z) : H) =
              (y n : H) - z := by
          rw [map_sub]
          change
            ((K n).orthogonalProjectionOnto u₀ : H) -
                ((K n).orthogonalProjectionOnto z : H) =
              ((K n).orthogonalProjectionOnto u₀ : H) - z
          rw [hfix]
        calc
          ‖(y n : H) - z‖ =
              ‖((K n).orthogonalProjectionOnto (u₀ - z) : H)‖ :=
            congrArg norm heq.symm
          _ ≤ ‖u₀ - z‖ :=
            (K n).norm_orthogonalProjectionOnto_apply_le (u₀ - z)
      calc
        dist (y n : H) u₀ ≤ dist (y n : H) z + dist z u₀ :=
          dist_triangle _ _ _
        _ ≤ ‖u₀ - z‖ + ‖u₀ - z‖ := by
          simp only [dist_eq_norm, norm_sub_rev z u₀]
          linarith only [herr]
        _ < ε := by linarith
    simpa only [hxy] using ht

/-- There is a sequence of approximate solutions for every initial state. -/
theorem exists_approx (G : Frame E) {ν : ℝ} (hν : 0 < ν) (u₀ : H) : ∃ v, Approx G ν u₀ v := by
  rcases exists_initial_galerkin_data G u₀ with ⟨x, hx, hnorm, hinit⟩
  have hs : ∀ n : ℕ, ∃ v : ℝ → V,
      v 0 = x n ∧
      ContinuousOn v (Ici 0) ∧
      (∀ t, 0 ≤ t → v t ∈ galerkinSpace G n) ∧
      (∀ φ ∈ galerkinSpace G n, ∀ s t, 0 ≤ s → s ≤ t →
        inner ℝ (E.emb (v t)) (E.emb φ) -
            inner ℝ (E.emb (v s)) (E.emb φ) =
          ∫ r in s..t, (E.lin ν (v r) φ + E.conv φ (E.emb (v r)))) ∧
      ∀ s t, 0 ≤ s → s ≤ t →
        ‖E.emb (v t)‖ ^ 2 + 2 * ∫ r in s..t, E.energy ν (v r) =
          ‖E.emb (v s)‖ ^ 2 := by
    intro n
    letI : FiniteDimensional ℝ (galerkinSpace G n) :=
      galerkinSpace_finite G n
    exact exists_step G hν (galerkinSpace_le_test G n) (hx n)
  choose v hv0 hvcont hvmem hveq hven using hs
  refine ⟨v, {
    continuous := hvcont
    equation := ?_
    energy := hven
    initial_le := ?_
    initial := ?_
  }⟩
  · intro i
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    exact hveq n (G.d i)
      (galerkinSpace_mem G (lt_of_lt_of_le (Nat.lt_succ_self i) hn))
  · intro n
    rw [hv0 n]
    exact hnorm n
  · simpa only [hv0] using hinit

end ShearStability.Existence
