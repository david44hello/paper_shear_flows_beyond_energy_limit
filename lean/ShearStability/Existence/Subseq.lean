-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Real.Archimedean

/-!
# A subsequence that converges at all times
-/

@[expose] public section

namespace ShearStability.Existence

open Set Filter Topology

private noncomputable def evalTime (a b : ℕ) : ℝ :=
  (a : ℝ) / ((b : ℝ) + 1)

private lemma evalTime_nonneg (a b : ℕ) : 0 ≤ evalTime a b :=
  div_nonneg (Nat.cast_nonneg a)
    (le_of_lt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg b) zero_lt_one))

private lemma exists_nat_le_lt_succ {x : ℝ} (hx : 0 ≤ x) :
    ∀ m : ℕ, x < (m : ℝ) → ∃ a : ℕ, (a : ℝ) ≤ x ∧ x < (a : ℝ) + 1
  | 0, h => by
    rw [Nat.cast_zero] at h
    exact absurd h (not_lt.mpr hx)
  | m + 1, h => by
    by_cases hm : (m : ℝ) ≤ x
    · rw [Nat.cast_succ] at h
      exact ⟨m, hm, h⟩
    · exact exists_nat_le_lt_succ hx m (not_le.mp hm)

private lemma exists_evalTime_approx {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) :
    ∃ a b : ℕ, evalTime a b ∈ Icc 0 t ∧ |t - evalTime a b| ≤ δ := by
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / δ)
  have hb_pos : (0 : ℝ) < (b : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg b) zero_lt_one
  have hb1 : 1 / δ < (b : ℝ) + 1 := lt_trans hb (lt_add_of_pos_right (b : ℝ) zero_lt_one)
  have hmul : 1 < ((b : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hb1
  have h1 : 1 / ((b : ℝ) + 1) < δ := (div_lt_iff₀ hb_pos).mpr (by rw [mul_comm]; exact hmul)
  have hx : 0 ≤ t * ((b : ℝ) + 1) := mul_nonneg ht (le_of_lt hb_pos)
  obtain ⟨m, hm⟩ := exists_nat_gt (t * ((b : ℝ) + 1))
  obtain ⟨a, ha_le, ha_lt⟩ := exists_nat_le_lt_succ hx m hm
  have hq_le : evalTime a b ≤ t := (div_le_iff₀ hb_pos).mpr ha_le
  have ht_lt : t < evalTime a b + 1 / ((b : ℝ) + 1) := by
    unfold evalTime
    rw [← add_div]
    exact (lt_div_iff₀ hb_pos).mpr ha_lt
  refine ⟨a, b, ⟨evalTime_nonneg a b, hq_le⟩, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hq_le)]
  exact le_of_lt (lt_trans (sub_lt_iff_lt_add'.mpr ht_lt) h1)

private lemma strictMono_id_le {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∀ n : ℕ, n ≤ φ n
  | 0 => Nat.zero_le _
  | n + 1 =>
    Nat.succ_le_of_lt (lt_of_le_of_lt (strictMono_id_le hφ n) (hφ (Nat.lt_succ_self n)))

private lemma exists_subseq_on_grid {g : ℕ → ℕ → ℝ → ℝ}
    (hb : ∀ i, ∀ T : ℝ, ∃ C : ℝ, ∀ n, ∀ t ∈ Icc 0 T, |g n i t| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i a b : ℕ, ∃ l : ℝ, Tendsto (fun k => g (φ k) i (evalTime a b)) atTop (𝓝 l) := by
  have hbound : ∀ p : ℕ × ℕ × ℕ, ∃ C : ℝ, ∀ n, g n p.1 (evalTime p.2.1 p.2.2) ∈ Icc (-C) C := by
    intro p
    obtain ⟨C, hC⟩ := hb p.1 (evalTime p.2.1 p.2.2)
    exact ⟨C, fun n => abs_le.mp (hC n (evalTime p.2.1 p.2.2) ⟨evalTime_nonneg p.2.1 p.2.2, le_rfl⟩)⟩
  let C : ℕ × ℕ × ℕ → ℝ := fun p => (hbound p).choose
  have hC : ∀ p n, g n p.1 (evalTime p.2.1 p.2.2) ∈ Icc (-C p) (C p) :=
    fun p => (hbound p).choose_spec
  let K : Set ((ℕ × ℕ × ℕ) → ℝ) := Set.univ.pi (fun p => Icc (-C p) (C p))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  let x : ℕ → (ℕ × ℕ × ℕ) → ℝ := fun n p => g n p.1 (evalTime p.2.1 p.2.2)
  have hx : ∀ n, x n ∈ K := fun n p _ => hC p n
  obtain ⟨f, _, φ, hφ, htendsto⟩ := hK.tendsto_subseq hx
  refine ⟨φ, hφ, fun i a b => ⟨f (i, a, b), ?_⟩⟩
  exact tendsto_pi_nhds.mp htendsto (i, a, b)

private lemma cauchySeq_of_grid_convergent {g : ℕ → ℕ → ℝ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (he : ∀ i, ∀ T : ℝ, ∀ ε > 0, ∃ δ > 0, ∃ N, ∀ n ≥ N, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |s - t| ≤ δ → |g n i s - g n i t| ≤ ε)
    (hconv : ∀ i a b : ℕ, ∃ l : ℝ, Tendsto (fun k => g (φ k) i (evalTime a b)) atTop (𝓝 l))
    (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    CauchySeq (fun k => g (φ k) i t) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hε4 : 0 < ε / 2 / 2 := half_pos hε2
  obtain ⟨δ, hδ, N₁, hN₁⟩ := he i t (ε / 2 / 2) hε4
  obtain ⟨a, b, hq_mem, hq_dist⟩ := exists_evalTime_approx ht hδ
  let q : ℝ := evalTime a b
  have ht_mem : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hq_dist' : |q - t| ≤ δ := by
    rw [abs_sub_comm]
    exact hq_dist
  obtain ⟨l, hl⟩ := hconv i a b
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε / 2) hε2
  refine ⟨max N₁ N₂, fun k hk m hm => ?_⟩
  have hk1 : N₁ ≤ φ k := le_trans (le_trans (le_max_left N₁ N₂) hk) (strictMono_id_le hφ k)
  have hm1 : N₁ ≤ φ m := le_trans (le_trans (le_max_left N₁ N₂) hm) (strictMono_id_le hφ m)
  have hk2 : N₂ ≤ k := le_trans (le_max_right N₁ N₂) hk
  have hm2 : N₂ ≤ m := le_trans (le_max_right N₁ N₂) hm
  have hk_eq : |g (φ k) i t - g (φ k) i q| ≤ ε / 2 / 2 :=
    hN₁ (φ k) hk1 t ht_mem q hq_mem hq_dist
  have hm_eq : |g (φ m) i q - g (φ m) i t| ≤ ε / 2 / 2 :=
    hN₁ (φ m) hm1 q hq_mem t ht_mem hq_dist'
  have hkm_cauchy : |g (φ k) i q - g (φ m) i q| < ε / 2 := by
    rw [← Real.dist_eq]
    exact hN₂ k hk2 m hm2
  calc
    dist (g (φ k) i t) (g (φ m) i t)
        = |g (φ k) i t - g (φ m) i t| := Real.dist_eq _ _
    _ ≤ |g (φ k) i t - g (φ k) i q| + |g (φ k) i q - g (φ m) i t| :=
        abs_sub_le (g (φ k) i t) (g (φ k) i q) (g (φ m) i t)
    _ ≤ |g (φ k) i t - g (φ k) i q| +
          (|g (φ k) i q - g (φ m) i q| + |g (φ m) i q - g (φ m) i t|) :=
        add_le_add le_rfl (abs_sub_le (g (φ k) i q) (g (φ m) i q) (g (φ m) i t))
    _ < ε / 2 / 2 + (ε / 2 + ε / 2 / 2) :=
        add_lt_add_of_le_of_lt hk_eq (add_lt_add_of_lt_of_le hkm_cauchy hm_eq)
    _ = ε := by
        rw [add_comm (ε / 2) (ε / 2 / 2), ← add_assoc, add_halves (ε / 2), add_halves ε]

/-- Countably many sequences of functions of `t ≥ 0`, each one locally bounded and equicontinuous for large indices, have a common subsequence that converges at every time. -/
theorem exists_subseq_pointwise {g : ℕ → ℕ → ℝ → ℝ} (hb : ∀ i, ∀ T : ℝ, ∃ C : ℝ, ∀ n, ∀ t ∈ Icc 0 T, |g n i t| ≤ C)
    (he : ∀ i, ∀ T : ℝ, ∀ ε > 0, ∃ δ > 0, ∃ N, ∀ n ≥ N, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |s - t| ≤ δ → |g n i s - g n i t| ≤ ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∀ t, 0 ≤ t → ∃ l : ℝ, Tendsto (fun k => g (φ k) i t) atTop (𝓝 l) := by
  obtain ⟨φ, hφ, hconv⟩ := exists_subseq_on_grid hb
  exact ⟨φ, hφ, fun i t ht => cauchySeq_tendsto_of_complete (cauchySeq_of_grid_convergent hφ he hconv i ht)⟩

end ShearStability.Existence
