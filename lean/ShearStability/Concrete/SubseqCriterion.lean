-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Tactic

/-!
# A criterion for convergent subsequences

An operator is compact if its norm is controlled by finitely many linear functionals, up to a small multiple of the norm.
-/

@[expose] public section

namespace ShearStability

open Set Filter Topology

/-- If for every `ε > 0` finitely many functionals `ℓ i` satisfy `‖T w‖² ≤ C ∑ (ℓ i w)² + ε ‖w‖²` on a subspace, then `T`
maps bounded sequences of the subspace to sequences with a convergent subsequence. -/
theorem exists_subseq_of_finite_functionals {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (T : X →L[ℝ] Y) (S : Submodule ℝ X)
    (hT : ∀ ε > (0 : ℝ), ∃ (ι : Type) (_ : Fintype ι) (ℓ : ι → X →L[ℝ] ℝ) (C : ℝ), ∀ w ∈ S,
      ‖T w‖ ^ 2 ≤ C * ∑ i, ℓ i w ^ 2 + ε * ‖w‖ ^ 2)
    (w : ℕ → X) (hw : ∀ n, w n ∈ S) (hbound : ∀ n, ‖w n‖ ≤ 1) :
    ∃ (f : Y) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (fun n => T (w (s n))) atTop (𝓝 f) := by
  have hlim : ∀ ℓ : X →L[ℝ] ℝ, ∃ c, Tendsto (fun n => ℓ (w n)) (hyperfilter ℕ : Filter ℕ) (𝓝 c) := by
    intro ℓ
    have hmem : ∀ n, ℓ (w n) ∈ Metric.closedBall (0 : ℝ) ‖ℓ‖ := fun n => by
      rw [mem_closedBall_zero_iff]
      exact (ℓ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hbound n))
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℝ) ‖ℓ‖).ultrafilter_le_nhds
      ((hyperfilter ℕ).map fun n => ℓ (w n)) (by
        rw [le_principal_iff]
        exact Filter.mem_map.2 (univ_mem' hmem))
    exact ⟨c, hc⟩
  have hcauchy : Cauchy (map (fun n => T (w n)) (hyperfilter ℕ : Filter ℕ)) := by
    rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨ι, _, ℓ, C, h⟩ := hT (ε ^ 2 / 8) (by positivity)
    choose c hc using fun i => hlim (ℓ i)
    have hzero : Tendsto (fun p : ℕ × ℕ => C * ∑ i, ℓ i (w p.1 - w p.2) ^ 2)
        ((hyperfilter ℕ : Filter ℕ) ×ˢ (hyperfilter ℕ : Filter ℕ)) (𝓝 0) := by
      have h0 := (tendsto_finsetSum Finset.univ fun i _ =>
        (((hc i).comp tendsto_fst).sub ((hc i).comp tendsto_snd)).pow 2).const_mul C
      simpa using h0
    filter_upwards [hzero.eventually_lt_const (show (0 : ℝ) < ε ^ 2 / 2 by positivity)] with p hp
    have h1 := h (w p.1 - w p.2) (S.sub_mem (hw _) (hw _))
    have h2 : ‖w p.1 - w p.2‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hbound p.1, hbound p.2])
    have h3 : ‖w p.1 - w p.2‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (w p.1 - w p.2)]
    have h4 : ‖T (w p.1) - T (w p.2)‖ ^ 2 < ε ^ 2 := by
      rw [← map_sub]
      nlinarith [sq_nonneg ε]
    rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h4
  obtain ⟨f, hf⟩ := cauchy_map_iff_exists_tendsto.1 hcauchy
  have hcluster : MapClusterPt f atTop fun n => T (w n) := hf.mapClusterPt.mono Nat.hyperfilter_le_atTop
  obtain ⟨s, hs, hlims⟩ := hcluster.tendsto_subseq
  exact ⟨f, s, hs, hlims⟩

end ShearStability
