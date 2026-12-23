-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.System

/-!
# A sequence of test fields that is dense with the first derivatives
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

private theorem norm_sub_sq_eq_sum {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ‖x - y‖ ^ 2 = ∑ i, (x i - y i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_eq_sum_mul, inner_eq_sum_mul, inner_eq_sum_mul, inner_eq_sum_mul]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem norm_sub_le_of_coord_le {ι : Type*} [Fintype ι] {x y : EuclideanSpace ℝ ι} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, |x i - y i| ≤ δ) : ‖x - y‖ ≤ ((Fintype.card ι : ℝ) + 1) * δ := by
  have hsq : ‖x - y‖ ^ 2 ≤ (((Fintype.card ι : ℝ) + 1) * δ) ^ 2 := by
    rw [norm_sub_sq_eq_sum]
    have hsum : ∑ i : ι, (x i - y i) ^ 2 ≤ ∑ _i : ι, δ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := h i
      rw [abs_le] at hi
      nlinarith
    have hcard : (Fintype.card ι : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) ^ 2 := by
      have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      nlinarith
    calc ∑ i : ι, (x i - y i) ^ 2
        ≤ ∑ _i : ι, δ ^ 2 := hsum
      _ = (Fintype.card ι : ℝ) * δ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((Fintype.card ι : ℝ) + 1) ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg δ)
      _ = (((Fintype.card ι : ℝ) + 1) * δ) ^ 2 := by ring
  have hB : 0 ≤ ((Fintype.card ι : ℝ) + 1) * δ := by positivity
  by_contra hlt
  push_neg at hlt
  nlinarith [norm_nonneg (x - y)]

private theorem exists_finite_net {K : Set Point} (hK : IsCompact K) (m : ℕ) :
    ∃ F : Finset ↥K, ∀ p ∈ K, ∃ q ∈ F, dist p q.1 < 1 / ((m : ℝ) + 1) := by
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hcov : K ⊆ ⋃ q : ↥K, Metric.ball q.1 (1 / ((m : ℝ) + 1)) := fun p hp =>
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self hpos⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun q : ↥K => Metric.ball q.1 (1 / ((m : ℝ) + 1)))
    (fun _ => Metric.isOpen_ball) hcov
  refine ⟨F, fun p hp => ?_⟩
  have hmem := hF hp
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨q, hqF, hpq⟩ := hmem
  exact ⟨q, hqF, Metric.mem_ball.mp hpq⟩

private theorem exists_rat_approx (x : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℚ, |x - (r : ℝ)| ≤ δ := by
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show x - δ < x + δ by linarith)
  exact ⟨r, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem exists_rat_vec_approx {ι : Type*} (v : EuclideanSpace ℝ ι) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ι → ℚ, ∀ i, |v i - (a i : ℝ)| ≤ δ := by
  choose a ha using fun i => exists_rat_approx (v i) hδ
  exact ⟨a, ha⟩

private def GoodField (D : Domain) (K : Set Point) (F : ℕ → Finset ↥K)
    (k m : ℕ) (a : ↥(F m) → Fin 3 → ℚ) (b : ↥(F m) → Fin 3 × Fin 3 → ℚ)
    (φ : Point → Vec) : Prop :=
  IsTestField D φ ∧
  (∀ x ∈ K, ∀ y ∈ K, dist x y < 1 / ((m : ℝ) + 1) →
    ‖φ x - φ y‖ ≤ 1 / ((k : ℝ) + 1) ∧ ‖gradient φ x - gradient φ y‖ ≤ 1 / ((k : ℝ) + 1)) ∧
  ∀ q : ↥(F m),
    (∀ i : Fin 3, |φ q.1.1 i - (a q i : ℝ)| ≤ 1 / ((k : ℝ) + 1)) ∧
    (∀ ji : Fin 3 × Fin 3, |gradient φ q.1.1 ji - (b q ji : ℝ)| ≤ 1 / ((k : ℝ) + 1))

private noncomputable def pickField (D : Domain) (K : Set Point) (F : ℕ → Finset ↥K)
    (idx : ℕ × Σ m : ℕ, (↥(F m) → Fin 3 → ℚ) × (↥(F m) → Fin 3 × Fin 3 → ℚ)) : Point → Vec :=
  open Classical in
  if h : ∃ φ, GoodField D K F idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 φ then h.choose else 0

private theorem pickField_isTestField (D : Domain) (K : Set Point) (F : ℕ → Finset ↥K)
    (idx : ℕ × Σ m : ℕ, (↥(F m) → Fin 3 → ℚ) × (↥(F m) → Fin 3 × Fin 3 → ℚ)) :
    IsTestField D (pickField D K F idx) := by
  unfold pickField
  by_cases h : ∃ φ, GoodField D K F idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 φ
  · rw [dif_pos h]
    exact h.choose_spec.1
  · rw [dif_neg h]
    exact IsTestField.zero D

private theorem pickField_good {D : Domain} {K : Set Point} {F : ℕ → Finset ↥K}
    {k m : ℕ} {a : ↥(F m) → Fin 3 → ℚ} {b : ↥(F m) → Fin 3 × Fin 3 → ℚ} {φ : Point → Vec}
    (hφ : GoodField D K F k m a b φ) :
    GoodField D K F k m a b (pickField D K F (k, ⟨m, (a, b)⟩)) := by
  unfold pickField
  have hex : ∃ ψ, GoodField D K F k m a b ψ := ⟨φ, hφ⟩
  rw [dif_pos hex]
  exact hex.choose_spec

private theorem approx_of_goodField {D : Domain} {K : Set Point} {F : ℕ → Finset ↥K}
    (hF : ∀ m, ∀ p ∈ K, ∃ q ∈ F m, dist p q.1 < 1 / ((m : ℝ) + 1))
    {k m : ℕ} {a : ↥(F m) → Fin 3 → ℚ} {b : ↥(F m) → Fin 3 × Fin 3 → ℚ}
    {φ ψ : Point → Vec} (hφ : GoodField D K F k m a b φ) (hψ : GoodField D K F k m a b ψ)
    {p : Point} (hp : p ∈ K) :
    ‖φ p - ψ p‖ ≤ 22 / ((k : ℝ) + 1) ∧ ‖gradient φ p - gradient ψ p‖ ≤ 22 / ((k : ℝ) + 1) := by
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  obtain ⟨q, hqF, hdist⟩ := hF m p hp
  have hφ_mod : ‖φ p - φ q.1‖ ≤ δ ∧ ‖gradient φ p - gradient φ q.1‖ ≤ δ :=
    hφ.2.1 p hp q.1 q.2 hdist
  have hψ_mod : ‖ψ p - ψ q.1‖ ≤ δ ∧ ‖gradient ψ p - gradient ψ q.1‖ ≤ δ :=
    hψ.2.1 p hp q.1 q.2 hdist
  have hvec_q : ‖φ q.1 - ψ q.1‖ ≤ 8 * δ := by
    have hcoord : ∀ i : Fin 3, |φ q.1 i - ψ q.1 i| ≤ 2 * δ := fun i => by
      have h1 : |φ q.1 i - (a ⟨q, hqF⟩ i : ℝ)| ≤ δ := (hφ.2.2 ⟨q, hqF⟩).1 i
      have h2 : |ψ q.1 i - (a ⟨q, hqF⟩ i : ℝ)| ≤ δ := (hψ.2.2 ⟨q, hqF⟩).1 i
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    have hle := norm_sub_le_of_coord_le (by linarith : 0 ≤ 2 * δ) hcoord
    have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by rw [Fintype.card_fin]; norm_num
    rw [hcard] at hle
    linarith
  have hmat_q : ‖gradient φ q.1 - gradient ψ q.1‖ ≤ 20 * δ := by
    have hcoord : ∀ ji : Fin 3 × Fin 3, |gradient φ q.1 ji - gradient ψ q.1 ji| ≤ 2 * δ := fun ji => by
      have h1 : |gradient φ q.1 ji - (b ⟨q, hqF⟩ ji : ℝ)| ≤ δ := (hφ.2.2 ⟨q, hqF⟩).2 ji
      have h2 : |gradient ψ q.1 ji - (b ⟨q, hqF⟩ ji : ℝ)| ≤ δ := (hψ.2.2 ⟨q, hqF⟩).2 ji
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    have hle := norm_sub_le_of_coord_le (by linarith : 0 ≤ 2 * δ) hcoord
    have hcard : (Fintype.card (Fin 3 × Fin 3) : ℝ) = 9 := by
      rw [Fintype.card_prod, Fintype.card_fin]; norm_num
    rw [hcard] at hle
    linarith
  have hvec : ‖φ p - ψ p‖ ≤ 10 * δ := by
    calc ‖φ p - ψ p‖
        = ‖(φ p - φ q.1) + (φ q.1 - ψ q.1) + (ψ q.1 - ψ p)‖ := by congr 1; abel
      _ ≤ ‖(φ p - φ q.1) + (φ q.1 - ψ q.1)‖ + ‖ψ q.1 - ψ p‖ := norm_add_le _ _
      _ ≤ (‖φ p - φ q.1‖ + ‖φ q.1 - ψ q.1‖) + ‖ψ q.1 - ψ p‖ := by
            linarith [norm_add_le (φ p - φ q.1) (φ q.1 - ψ q.1)]
      _ = ‖φ p - φ q.1‖ + ‖φ q.1 - ψ q.1‖ + ‖ψ p - ψ q.1‖ := by rw [norm_sub_rev (ψ q.1) (ψ p)]
      _ ≤ δ + 8 * δ + δ := by linarith [hφ_mod.1, hψ_mod.1, hvec_q]
      _ = 10 * δ := by ring
  have hmat : ‖gradient φ p - gradient ψ p‖ ≤ 22 * δ := by
    calc ‖gradient φ p - gradient ψ p‖
        = ‖(gradient φ p - gradient φ q.1) + (gradient φ q.1 - gradient ψ q.1)
            + (gradient ψ q.1 - gradient ψ p)‖ := by congr 1; abel
      _ ≤ ‖(gradient φ p - gradient φ q.1) + (gradient φ q.1 - gradient ψ q.1)‖
            + ‖gradient ψ q.1 - gradient ψ p‖ := norm_add_le _ _
      _ ≤ (‖gradient φ p - gradient φ q.1‖ + ‖gradient φ q.1 - gradient ψ q.1‖)
            + ‖gradient ψ q.1 - gradient ψ p‖ := by
            linarith [norm_add_le (gradient φ p - gradient φ q.1) (gradient φ q.1 - gradient ψ q.1)]
      _ = ‖gradient φ p - gradient φ q.1‖ + ‖gradient φ q.1 - gradient ψ q.1‖
            + ‖gradient ψ p - gradient ψ q.1‖ := by rw [norm_sub_rev (gradient ψ q.1) (gradient ψ p)]
      _ ≤ δ + 20 * δ + δ := by linarith [hφ_mod.2, hψ_mod.2, hmat_q]
      _ = 22 * δ := by ring
  constructor
  · calc ‖φ p - ψ p‖ ≤ 10 * δ := hvec
      _ ≤ 22 * δ := by linarith
      _ = 22 / ((k : ℝ) + 1) := by dsimp only [δ]; ring
  · calc ‖gradient φ p - gradient ψ p‖ ≤ 22 * δ := hmat
      _ = 22 / ((k : ℝ) + 1) := by dsimp only [δ]; ring

private theorem exists_goodField_of_test {D : Domain} {K : Set Point} (hK : IsCompact K)
    (F : ℕ → Finset ↥K) {φ : Point → Vec} (hφ : IsTestField D φ) (k : ℕ) :
    ∃ (m : ℕ) (a : ↥(F m) → Fin 3 → ℚ) (b : ↥(F m) → Fin 3 × Fin 3 → ℚ),
      GoodField D K F k m a b φ := by
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hu₁ : UniformContinuousOn φ K :=
    hK.uniformContinuousOn_of_continuous hφ.smooth.continuous.continuousOn
  have hu₂ : UniformContinuousOn (gradient φ) K :=
    hK.uniformContinuousOn_of_continuous (continuous_gradient hφ.smooth).continuousOn
  obtain ⟨δ₁, hδ₁, hmod₁⟩ := Metric.uniformContinuousOn_iff.mp hu₁ δ hδ
  obtain ⟨δ₂, hδ₂, hmod₂⟩ := Metric.uniformContinuousOn_iff.mp hu₂ δ hδ
  have hmod₁' : ∀ x ∈ K, ∀ y ∈ K, dist x y < δ₁ → dist (φ x) (φ y) < δ := hmod₁
  have hmod₂' : ∀ x ∈ K, ∀ y ∈ K, dist x y < δ₂ → dist (gradient φ x) (gradient φ y) < δ := hmod₂
  let δ₀ : ℝ := min δ₁ δ₂
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ₀)
  have hm_lt : 1 / ((m : ℝ) + 1) < δ₀ := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    have h1 : 1 / δ₀ < (m : ℝ) + 1 := by linarith
    have h2 : 1 < ((m : ℝ) + 1) * δ₀ := (div_lt_iff₀ hδ₀).mp h1
    rw [mul_comm]
    exact h2
  choose a ha using fun q : ↥(F m) => exists_rat_vec_approx (φ q.1.1) hδ
  choose b hb using fun q : ↥(F m) => exists_rat_vec_approx (gradient φ q.1.1) hδ
  refine ⟨m, a, b, hφ, ?_, fun q => ⟨ha q, hb q⟩⟩
  intro x hx y hy hxy
  have hxy₀ : dist x y < δ₀ := lt_trans hxy hm_lt
  constructor
  · rw [← dist_eq_norm]
    exact le_of_lt (hmod₁' x hx y hy (lt_of_lt_of_le hxy₀ (min_le_left δ₁ δ₂)))
  · rw [← dist_eq_norm]
    exact le_of_lt (hmod₂' x hx y hy (lt_of_lt_of_le hxy₀ (min_le_right δ₁ δ₂)))

/-- There is a sequence of test fields that approximates every test field uniformly on the box, with its first derivatives. -/
theorem exists_dense_tests (D : Domain) (hper : D.IsPeriodic) : ∃ ψ : ℕ → Point → Vec, (∀ i, IsTestField D (ψ i)) ∧
    ∀ φ, IsTestField D φ → ∀ ε > 0, ∃ i, ∀ p ∈ D.cell, ‖φ p - ψ i p‖ ≤ ε ∧ ‖gradient φ p - gradient (ψ i) p‖ ≤ ε := by
  obtain ⟨K, hK, hsub⟩ := D.exists_isCompact_cell_subset hper
  choose F hF using exists_finite_net hK
  let Idx := ℕ × Σ m : ℕ, (↥(F m) → Fin 3 → ℚ) × (↥(F m) → Fin 3 × Fin 3 → ℚ)
  haveI : Nonempty Idx := ⟨(0, ⟨0, (fun _ _ => (0 : ℚ), fun _ _ => (0 : ℚ))⟩)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Idx
  refine ⟨fun i => pickField D K F (enum i), fun i => pickField_isTestField D K F (enum i), ?_⟩
  intro φ hφ ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (22 / ε)
  have hk_le : 22 / ((k : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have h1 : 22 / ε < (k : ℝ) + 1 := by linarith
    have h2 : 22 < ((k : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
    rw [mul_comm]
    exact le_of_lt h2
  obtain ⟨m, a, b, hgood⟩ := exists_goodField_of_test hK F hφ k
  obtain ⟨i, hi⟩ := henum ((k, ⟨m, (a, b)⟩) : Idx)
  refine ⟨i, fun p hp => ?_⟩
  have hpick : GoodField D K F k m a b (pickField D K F (enum i)) := by
    rw [hi]
    exact pickField_good hgood
  obtain ⟨h1, h2⟩ := approx_of_goodField hF hgood hpick (hsub hp)
  exact ⟨le_trans h1 hk_le, le_trans h2 hk_le⟩

end ShearStability
