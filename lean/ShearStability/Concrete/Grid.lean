-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.BoxInequality
public import Mathlib.Order.SuccPred.IntervalSucc

/-!
# A grid of small boxes

A box is divided into `N³` equal boxes. Poincaré's inequality on each of them controls the square integral of a field by
finitely many mean values and a small multiple of the square integral of its derivatives.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The `i`-th of `N` equal parts of the interval `(a, b]`. -/
def part (a b : ℝ) (N i : ℕ) : Set ℝ := Ioc (a + i * ((b - a) / N)) (a + (i + 1 : ℕ) * ((b - a) / N))

theorem monotone_node {a b : ℝ} (hab : a < b) (N : ℕ) : Monotone fun i : ℕ => a + i * ((b - a) / N) := by
  intro i j hij
  have : 0 ≤ (b - a) / N := div_nonneg (sub_pos.2 hab).le (Nat.cast_nonneg N)
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  change a + i * ((b - a) / N) ≤ a + j * ((b - a) / N)
  gcongr

theorem iUnion_part {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) : ⋃ i : Fin N, part a b N i = Ioc a b := by
  have h := (monotone_node hab N).biUnion_Ico_Ioc_map_succ 0 N
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_zero, zero_mul, add_zero, mul_div_cancel₀ _ hN', add_sub_cancel] at h
  rw [← h]
  ext x
  simp only [mem_iUnion, mem_Ico, zero_le, true_and, exists_prop]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩

theorem part_unique {a b : ℝ} (hab : a < b) {N : ℕ} {i j : Fin N} {x : ℝ} (hi : x ∈ part a b N i)
    (hj : x ∈ part a b N j) : i = j := by
  by_contra hne
  exact disjoint_left.1 ((monotone_node hab N).pairwise_disjoint_on_Ioc_succ fun h => hne (Fin.ext h)) hi hj

/-- The boxes of the grid. -/
def gridBox (L a b : ℝ) (N : ℕ) (n : Fin N × Fin N × Fin N) : Set (ℝ × ℝ × ℝ) :=
  part 0 L N n.1 ×ˢ part (-1) 1 N n.2.1 ×ˢ part a b N n.2.2

theorem measurableSet_gridBox (L a b : ℝ) (N : ℕ) (n : Fin N × Fin N × Fin N) :
    MeasurableSet (gridBox L a b N n) :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)

theorem iUnion_gridBox {L a b : ℝ} (hL : 0 < L) (hab : a < b) {N : ℕ} (hN : 0 < N) :
    ⋃ n, gridBox L a b N n = Ioc 0 L ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc a b := by
  rw [← iUnion_part hL hN, ← iUnion_part (by norm_num : (-1 : ℝ) < 1) hN, ← iUnion_part hab hN]
  ext p
  simp only [gridBox, mem_iUnion, mem_prod]
  exact ⟨fun ⟨n, h₁, h₂, h₃⟩ => ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩⟩,
    fun ⟨⟨i, h₁⟩, ⟨j, h₂⟩, ⟨k, h₃⟩⟩ => ⟨(i, j, k), h₁, h₂, h₃⟩⟩

theorem pairwise_disjoint_gridBox {L a b : ℝ} (hL : 0 < L) (hab : a < b) (N : ℕ) :
    Pairwise (Function.onFun Disjoint (gridBox L a b N)) := by
  intro m n hne
  refine disjoint_left.2 fun p hm hn => hne ?_
  exact Prod.ext (part_unique hL hm.1 hn.1)
    (Prod.ext (part_unique (by norm_num) hm.2.1 hn.2.1) (part_unique hab hm.2.2 hn.2.2))

theorem lintegral_grid {L a b : ℝ} (hL : 0 < L) (hab : a < b) {N : ℕ} (hN : 0 < N) (g : ℝ × ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p in Ioc 0 L ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc a b, g p = ∑ n, ∫⁻ p in gridBox L a b N n, g p := by
  rw [← iUnion_gridBox hL hab hN, lintegral_iUnion (measurableSet_gridBox L a b N)
    (pairwise_disjoint_gridBox hL hab N), tsum_fintype]

theorem length_part (a b : ℝ) (N i : ℕ) :
    a + (i + 1 : ℕ) * ((b - a) / N) - (a + i * ((b - a) / N)) = (b - a) / N := by
  push_cast
  ring

theorem volume_gridBox_ne_zero {L a b : ℝ} (hL : 0 < L) (hab : a < b) {N : ℕ} (hN : 0 < N)
    (n : Fin N × Fin N × Fin N) : volume (gridBox L a b N n) ≠ 0 := by
  have hpos : ∀ {c d : ℝ}, c < d → ∀ i : ℕ, volume (part c d N i) ≠ 0 := by
    intro c d hcd i
    rw [part, Real.volume_Ioc, length_part, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos (sub_pos.2 hcd) (by exact_mod_cast hN)
  rw [gridBox, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  exact mul_ne_zero (hpos hL _) (mul_ne_zero (hpos (by norm_num) _) (hpos hab _))

/-- For every `δ > 0` there is a grid on which the square integral is controlled by the mean values and `δ` times the
square integral of the derivatives. -/
theorem exists_grid_inequality (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {L a b : ℝ} (hL : 0 < L) (hab : a < b) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ (N : ℕ) (C : ℝ≥0∞), 0 < N ∧ C ≠ ⊤ ∧ ∀ (F : ℝ × ℝ × ℝ → E) (W : ℝ × ℝ × ℝ → ℝ≥0∞), DerivBound F W →
      ∫⁻ p in Ioc 0 L ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc a b, ‖F p‖ₑ ^ 2 ≤
        C * ∑ n, ‖∫ p in gridBox L a b N n, F p‖ₑ ^ 2 +
          δ * ∫⁻ p in Ioc 0 L ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc a b, W p := by
  set M : ℝ := L + 2 + (b - a) with hM
  have hba : 0 < b - a := sub_pos.2 hab
  have hlim : Tendsto (fun N : ℕ => 20 * ENNReal.ofReal (M / N) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => ENNReal.ofReal (M / N)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat M)
    have h2 := ENNReal.Tendsto.const_mul (a := 20) (ENNReal.Tendsto.pow (n := 2) h1) (Or.inr ENNReal.ofNat_ne_top)
    simpa using h2
  obtain ⟨N, hsmall, hN⟩ := ((hlim.eventually_lt_const (pos_iff_ne_zero.2 hδ)).and (eventually_gt_atTop 0)).exists
  refine ⟨N, ∑ n, 2 * (volume (gridBox L a b N n))⁻¹, hN, ?_, fun F W hF => ?_⟩
  · refine ENNReal.sum_ne_top.2 fun n _ => ENNReal.mul_ne_top ENNReal.ofNat_ne_top ?_
    exact ENNReal.inv_ne_top.2 (volume_gridBox_ne_zero hL hab hN n)
  have hside : ∀ c d : ℝ, d - c ≤ M → ∀ i : ℕ,
      ENNReal.ofReal (c + (i + 1 : ℕ) * ((d - c) / N) - (c + i * ((d - c) / N))) ≤ ENNReal.ofReal (M / N) := by
    intro c d hcd i
    rw [length_part]
    gcongr
  rw [lintegral_grid hL hab hN, lintegral_grid hL hab hN]
  calc ∑ n, ∫⁻ p in gridBox L a b N n, ‖F p‖ₑ ^ 2
      ≤ ∑ n, (2 * (volume (gridBox L a b N n))⁻¹ * ‖∫ p in gridBox L a b N n, F p‖ₑ ^ 2 +
          20 * ENNReal.ofReal (M / N) ^ 2 * ∫⁻ p in gridBox L a b N n, W p) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact lintegral_box_sq_le hF (hside 0 L (by linarith) _) (hside (-1) 1 (by linarith) _)
          (hside a b (by linarith) _) (volume_gridBox_ne_zero hL hab hN n)
    _ ≤ ∑ n, ((∑ m, 2 * (volume (gridBox L a b N m))⁻¹) * ‖∫ p in gridBox L a b N n, F p‖ₑ ^ 2 +
          δ * ∫⁻ p in gridBox L a b N n, W p) := by
        refine Finset.sum_le_sum fun n _ => ?_
        gcongr
        exact Finset.single_le_sum (f := fun m => 2 * (volume (gridBox L a b N m))⁻¹) (fun _ _ => zero_le)
          (Finset.mem_univ n)
    _ = _ := by
        rw [Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm

end ShearStability
