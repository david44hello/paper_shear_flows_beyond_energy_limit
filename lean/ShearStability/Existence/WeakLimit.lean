-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Weak limits in Hilbert spaces
-/

@[expose] public section

namespace ShearStability.Existence

open Set Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma tendsto_inner_of_mem_span {x : ℕ → X} {d : ℕ → X}
    (hl : ∀ i, ∃ l : ℝ, Tendsto (fun k => inner ℝ (x k) (d i)) atTop (𝓝 l))
    {g : X} (hg : g ∈ Submodule.span ℝ (range d)) :
    ∃ l : ℝ, Tendsto (fun k => inner ℝ (x k) g) atTop (𝓝 l) := by
  let S : Submodule ℝ X :=
    { carrier := {h : X | ∃ l : ℝ, Tendsto (fun k => inner ℝ (x k) h) atTop (𝓝 l)}
      zero_mem' := ⟨0, by simp only [inner_zero_right]; exact tendsto_const_nhds⟩
      add_mem' := by
        rintro a b ⟨la, hla⟩ ⟨lb, hlb⟩
        refine ⟨la + lb, ?_⟩
        simp only [inner_add_right]
        exact hla.add hlb
      smul_mem' := by
        rintro r a ⟨la, hla⟩
        refine ⟨r * la, ?_⟩
        simp only [inner_smul_right]
        exact hla.const_mul r }
  have hle : Submodule.span ℝ (range d) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hl i
  exact hle hg

private lemma cauchySeq_inner_of_dense_span {x : ℕ → X} {C : ℝ} (hb : ∀ k, ‖x k‖ ≤ C)
    {d : ℕ → X} (hd : Dense (Submodule.span ℝ (range d) : Set X))
    (hl : ∀ i, ∃ l : ℝ, Tendsto (fun k => inner ℝ (x k) (d i)) atTop (𝓝 l)) (h : X) :
    CauchySeq (fun k => inner ℝ (x k) h) := by
  have hC : 0 ≤ C := (norm_nonneg (x 0)).trans (hb 0)
  have hC1 : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hε4 : 0 < ε / 2 / 2 := half_pos (half_pos hε)
  let δ : ℝ := (ε / 2 / 2) / (C + 1)
  have hδ : 0 < δ := div_pos hε4 hC1
  obtain ⟨g, hg, hhg⟩ := Metric.mem_closure_iff.mp (hd h) δ hδ
  have hdiff : ∀ k, dist (inner ℝ (x k) h) (inner ℝ (x k) g) < ε / 2 / 2 := fun k => by
    rw [dist_eq_norm, ← inner_sub_right]
    calc ‖inner ℝ (x k) (h - g)‖
        ≤ ‖x k‖ * ‖h - g‖ := norm_inner_le_norm (x k) (h - g)
      _ ≤ C * ‖h - g‖ := mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)
      _ ≤ (C + 1) * ‖h - g‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (C + 1) * δ := mul_lt_mul_of_pos_left (by rw [← dist_eq_norm]; exact hhg) hC1
      _ = ε / 2 / 2 := by dsimp only [δ]; rw [mul_comm, div_mul_cancel₀ _ hC1.ne']
  obtain ⟨lg, hlg⟩ := tendsto_inner_of_mem_span hl hg
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlg (ε / 2 / 2) hε4
  refine ⟨N, fun m hm n hn => ?_⟩
  have hclose : ∀ k ≥ N, dist (inner ℝ (x k) h) lg < ε / 2 := fun k hk =>
    calc dist (inner ℝ (x k) h) lg
        ≤ dist (inner ℝ (x k) h) (inner ℝ (x k) g) + dist (inner ℝ (x k) g) lg :=
          dist_triangle _ _ _
      _ < ε / 2 / 2 + ε / 2 / 2 := add_lt_add (hdiff k) (hN k hk)
      _ = ε / 2 := add_halves (ε / 2)
  calc dist (inner ℝ (x m) h) (inner ℝ (x n) h)
      ≤ dist (inner ℝ (x m) h) lg + dist lg (inner ℝ (x n) h) := dist_triangle _ _ _
    _ = dist (inner ℝ (x m) h) lg + dist (inner ℝ (x n) h) lg := by rw [dist_comm lg]
    _ < ε / 2 + ε / 2 := add_lt_add (hclose m hm) (hclose n hn)
    _ = ε := add_halves ε

/-- A bounded sequence whose products with the elements of a total sequence converge has a weak limit. -/
theorem exists_weak_limit {x : ℕ → X} {C : ℝ} (hb : ∀ k, ‖x k‖ ≤ C) {d : ℕ → X} (hd : Dense (Submodule.span ℝ (range d) : Set X))
    (hl : ∀ i, ∃ l : ℝ, Tendsto (fun k => inner ℝ (x k) (d i)) atTop (𝓝 l)) :
    ∃ y : X, ‖y‖ ≤ C ∧ ∀ h : X, Tendsto (fun k => inner ℝ (x k) h) atTop (𝓝 (inner ℝ y h)) := by
  have hC : 0 ≤ C := (norm_nonneg (x 0)).trans (hb 0)
  have hconv : ∀ h : X, ∃ l : ℝ, Tendsto (fun k => inner ℝ (x k) h) atTop (𝓝 l) :=
    fun h => cauchySeq_tendsto_of_complete (cauchySeq_inner_of_dense_span hb hd hl h)
  let L : X → ℝ := fun h => (hconv h).choose
  have hL : ∀ h : X, Tendsto (fun k => inner ℝ (x k) h) atTop (𝓝 (L h)) :=
    fun h => (hconv h).choose_spec
  let L_lin : X →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun h₁ h₂ => by
        have h1 := hL (h₁ + h₂)
        simp only [inner_add_right] at h1
        exact tendsto_nhds_unique h1 ((hL h₁).add (hL h₂))
      map_smul' := fun r h => by
        have h1 := hL (r • h)
        simp only [inner_smul_right] at h1
        simp only [RingHom.id_apply, smul_eq_mul]
        exact tendsto_nhds_unique h1 ((hL h).const_mul r) }
  have hL_bound : ∀ h : X, ‖L_lin h‖ ≤ C * ‖h‖ := fun h => by
    refine le_of_tendsto (hL h).norm (Eventually.of_forall fun k => ?_)
    exact (norm_inner_le_norm (x k) h).trans (mul_le_mul_of_nonneg_right (hb k) (norm_nonneg h))
  let ℓ : X →L[ℝ] ℝ := L_lin.mkContinuous C hL_bound
  let y : X := (InnerProductSpace.toDual ℝ X).symm ℓ
  have hy_norm : ‖y‖ ≤ C := by
    have h1 : ‖y‖ = ‖ℓ‖ := (InnerProductSpace.toDual ℝ X).symm.norm_map ℓ
    rw [h1]
    exact L_lin.mkContinuous_norm_le hC hL_bound
  have hy_apply : ∀ h : X, inner ℝ y h = L h := fun h => by
    have h1 : InnerProductSpace.toDual ℝ X y h = ℓ h :=
      congrArg (fun f => f h) ((InnerProductSpace.toDual ℝ X).apply_symm_apply ℓ)
    simpa [ℓ, L_lin] using h1
  exact ⟨y, hy_norm, fun h => by rw [hy_apply h]; exact hL h⟩

/-- A bounded sequence in a separable Hilbert space has a weakly convergent subsequence. -/
theorem exists_weak_subseq [TopologicalSpace.SeparableSpace X] {x : ℕ → X} {C : ℝ} (hb : ∀ k, ‖x k‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : X, ∀ h : X, Tendsto (fun k => inner ℝ (x (φ k)) h) atTop (𝓝 (inner ℝ y h)) := by
  let d : ℕ → X := TopologicalSpace.denseSeq X
  have hd_range : DenseRange d := TopologicalSpace.denseRange_denseSeq X
  have hd_span : Dense (Submodule.span ℝ (range d) : Set X) :=
    fun z => closure_mono Submodule.subset_span (hd_range z)
  let K : Set (ℕ → ℝ) := Set.univ.pi fun i => Set.Icc (-(C * ‖d i‖)) (C * ‖d i‖)
  let u : ℕ → (ℕ → ℝ) := fun k i => inner ℝ (x k) (d i)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hu_mem : ∀ k, u k ∈ K := by
    intro k i _
    have hbound : |inner ℝ (x k) (d i)| ≤ C * ‖d i‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm (x k) (d i)).trans (mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _))
    exact abs_le.mp hbound
  obtain ⟨l, _, φ, hφ, hl⟩ := hK_compact.tendsto_subseq hu_mem
  obtain ⟨y, -, hy⟩ := exists_weak_limit (fun k => hb (φ k)) hd_span
    (fun i => ⟨l i, tendsto_pi_nhds.mp hl i⟩)
  exact ⟨φ, hφ, y, hy⟩

end ShearStability.Existence
