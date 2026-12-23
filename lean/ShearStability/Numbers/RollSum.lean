-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Symmetry
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# The decrease of the modified energy, summed over all modes

`RollCert` lists the inequalities for few modes that the kernel checks prove. `RollCert.sum_nonneg` adds them up for a real field: the sum of the energies of all modes,
minus an amplitude times the coupling by the roll, plus the squares of the mean values, is nonnegative.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval ComplexConjugate

namespace ShearStability.Cert

/-! ## A sum over a lattice with a coupling of neighbors -/

/-- The three columns with an exact treatment. -/
private def boxJ : Finset (ℤ × ℤ) := ({-1, 0, 1} : Finset ℤ) ×ˢ ({-2, -1, 0, 1, 2} : Finset ℤ)
/-- The couplings with an exact treatment. -/
private def boxK : Finset (ℤ × ℤ) := ({-1, 0, 1} : Finset ℤ) ×ˢ ({-2, -1, 0, 1} : Finset ℤ)

private theorem not_mem_boxJ {n : ℤ × ℤ} (h : n ∉ boxJ) : 2 ≤ |n.1| ∨ 3 ≤ |n.2| := by
  by_contra h1
  push_neg at h1
  apply h
  have h2 := abs_lt.1 h1.1
  have h3 := abs_lt.1 h1.2
  simp only [boxJ, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem not_mem_boxK {n : ℤ × ℤ} (h : n ∉ boxJ) : n ∉ boxK ∧ n - (0, 1) ∉ boxK := by
  constructor
  · intro h1
    apply h
    simp only [boxJ, boxK, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
    omega
  · intro h1
    apply h
    simp only [boxJ, boxK, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Prod.fst_sub, Prod.snd_sub, sub_zero] at h1 ⊢
    omega

/-- One column. -/
noncomputable def column (A : ℝ) (E e Λ : ℤ × ℤ → ℝ) (j : ℤ) : ℝ := E (j, -2) + E (j, -1) + E (j, 0) + E (j, 1) + E (j, 2) -
  A * (Λ (j, -2) + Λ (j, -1) + Λ (j, 0) + Λ (j, 1) + e (j, -2) + e (j, 2))

private theorem mem_boxK : ∀ j ∈ ({-1, 0, 1} : Finset ℤ), (j, -2) ∈ boxK ∧ (j, -1) ∈ boxK ∧ (j, 0) ∈ boxK ∧ (j, 1) ∈ boxK ∧ (j, 2) ∉ boxK ∧
    (j, -2) - (0, 1) ∉ boxK ∧ (j, -1) - (0, 1) ∈ boxK ∧ (j, 0) - (0, 1) ∈ boxK ∧ (j, 1) - (0, 1) ∈ boxK ∧ (j, 2) - (0, 1) ∈ boxK := by decide

private theorem sum_boxJ (g : ℤ × ℤ → ℝ) (c : ℤ → ℝ) (h : ∀ j ∈ ({-1, 0, 1} : Finset ℤ), g (j, -2) + g (j, -1) + g (j, 0) + g (j, 1) + g (j, 2) = c j) :
    ∑ n ∈ boxJ, g n = c (-1) + c 0 + c 1 := by
  have h1 : ∑ n ∈ boxJ, g n = ∑ j ∈ ({-1, 0, 1} : Finset ℤ), c j := by
    rw [boxJ, Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← h j hj]
    simp
    ring
  rw [h1]
  simp
  ring

private theorem exists_indicator : ∃ χ : ℤ × ℤ → ℝ, (∀ n, χ n = 0 ∨ χ n = 1) ∧ (∀ n ∉ boxJ, χ n = 0 ∧ χ (n - (0, 1)) = 0) ∧
    ∀ j ∈ ({-1, 0, 1} : Finset ℤ), χ (j, -2) = 1 ∧ χ (j, -1) = 1 ∧ χ (j, 0) = 1 ∧ χ (j, 1) = 1 ∧ χ (j, 2) = 0 ∧
      χ ((j, -2) - (0, 1)) = 0 ∧ χ ((j, -1) - (0, 1)) = 1 ∧ χ ((j, 0) - (0, 1)) = 1 ∧ χ ((j, 1) - (0, 1)) = 1 ∧ χ ((j, 2) - (0, 1)) = 1 := by
  refine ⟨fun n => if n ∈ boxK then 1 else 0, fun n => ?_, fun n hn => ⟨if_neg (not_mem_boxK hn).1, if_neg (not_mem_boxK hn).2⟩, fun j hj => ?_⟩
  · by_cases h : n ∈ boxK
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := mem_boxK j hj
    exact ⟨if_pos m1, if_pos m2, if_pos m3, if_pos m4, if_neg m5, if_neg m6, if_pos m7, if_pos m8, if_pos m9, if_pos m10⟩

theorem column_sum_le {A : ℝ} (hA : 0 ≤ A) {E e Λ : ℤ × ℤ → ℝ} (hE : Summable E) (he : Summable e) (hΛ : Summable Λ) (he0 : ∀ n, 0 ≤ e n)
    (hle : ∀ n, Λ n ≤ e n + e (n + (0, 1))) (hoff : ∀ n : ℤ × ℤ, (2 ≤ |n.1| ∨ 3 ≤ |n.2|) → 2 * A * e n ≤ E n) :
    column A E e Λ (-1) + column A E e Λ 0 + column A E e Λ 1 ≤ ∑' n, E n - A * ∑' n, Λ n := by
  obtain ⟨χ, hχ, hoffχ, honχ⟩ := exists_indicator
  let k₁ : ℤ × ℤ → ℝ := fun n => χ n * Λ n + (1 - χ n) * e n
  let k₂ : ℤ × ℤ → ℝ := fun n => (1 - χ (n - (0, 1))) * e n
  have hk₁ : Summable k₁ := by
    refine Summable.of_norm_bounded (hΛ.abs.add he) fun n => ?_
    simp only [k₁, Real.norm_eq_abs]
    rcases hχ n with h | h <;> rw [h]
    · rw [zero_mul, zero_add, sub_zero, one_mul, abs_of_nonneg (he0 n)]; linarith [abs_nonneg (Λ n)]
    · rw [one_mul, sub_self, zero_mul, add_zero]; linarith [he0 n]
  have hk₂ : Summable k₂ := by
    refine Summable.of_norm_bounded he fun n => ?_
    simp only [k₂, Real.norm_eq_abs]
    rcases hχ (n - (0, 1)) with h | h <;> rw [h]
    · rw [sub_zero, one_mul, abs_of_nonneg (he0 n)]
    · rw [sub_self, zero_mul, abs_zero]; exact he0 n
  have hshift : ∑' n, k₂ n = ∑' n, k₂ (n + (0, 1)) := ((Equiv.addRight ((0, 1) : ℤ × ℤ)).tsum_eq k₂).symm
  have hk₂' : Summable fun n => k₂ (n + (0, 1)) := (Equiv.addRight ((0, 1) : ℤ × ℤ)).summable_iff.2 hk₂
  have h1 : ∑' n, Λ n ≤ ∑' n, k₁ n + ∑' n, k₂ n := by
    rw [hshift, ← hk₁.tsum_add hk₂']
    refine hΛ.tsum_le_tsum (fun n => ?_) (hk₁.add hk₂')
    simp only [k₁, k₂, add_sub_cancel_right]
    rcases hχ n with h | h <;> rw [h]
    · linarith [hle n]
    · linarith
  let g : ℤ × ℤ → ℝ := fun n => E n - A * k₁ n - A * k₂ n
  have hg : Summable g := (hE.sub (hk₁.mul_left A)).sub (hk₂.mul_left A)
  have h2 : ∑' n, g n = ∑' n, E n - A * ∑' n, k₁ n - A * ∑' n, k₂ n := by
    rw [(hE.sub (hk₁.mul_left A)).tsum_sub (hk₂.mul_left A), hE.tsum_sub (hk₁.mul_left A), tsum_mul_left, tsum_mul_left]
  have h3 : ∑ n ∈ boxJ, g n ≤ ∑' n, g n := by
    refine hg.sum_le_tsum boxJ fun n hn => ?_
    obtain ⟨h4, h5⟩ := hoffχ n hn
    have h6 := hoff n (not_mem_boxJ hn)
    simp only [g, k₁, k₂, h4, h5]
    linarith
  have h4 : ∑ n ∈ boxJ, g n = column A E e Λ (-1) + column A E e Λ 0 + column A E e Λ 1 := by
    refine sum_boxJ g (column A E e Λ) fun j hj => ?_
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := honχ j hj
    simp only [g, k₁, k₂, column, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10]
    ring
  have h5 := mul_le_mul_of_nonneg_left h1 hA
  linarith

/-! ## Integrals over `[-1, 1]` -/

private theorem int_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ y in (-1 : ℝ)..1, (f y + g y) = (∫ y in (-1 : ℝ)..1, f y) + ∫ y in (-1 : ℝ)..1, g y :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private theorem int_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ y in (-1 : ℝ)..1, (f y - g y) = (∫ y in (-1 : ℝ)..1, f y) - ∫ y in (-1 : ℝ)..1, g y :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private theorem int_nonneg {f : ℝ → ℝ} (hf : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ f y) : 0 ≤ ∫ y in (-1 : ℝ)..1, f y :=
  intervalIntegral.integral_nonneg (by norm_num) hf

/-! ## Families of modes -/

/-- The modes of a real, divergence free field with finite energy. -/
structure ModeFamily (a₀ β : ℝ) (U V O : ℤ × ℤ → ℝ → ℂ) : Prop where
  mode : ∀ n, IsMode (a₀ * n.1) (β * n.2) (U n) (V n) (O n)
  real_u : ∀ n y, U (-n) y = conj (U n y)
  real_v : ∀ n y, V (-n) y = conj (V n y)
  real_o : ∀ n y, O (-n) y = -conj (O n y)
  summable : Summable fun n => ∫ y in (-1 : ℝ)..1, (‖U n y‖ ^ 2 + ‖V n y‖ ^ 2 + ‖O n y‖ ^ 2)
  summable_grad : Summable fun n : ℤ × ℤ => ∫ y in (-1 : ℝ)..1, (‖deriv (U n) y‖ ^ 2 + ‖deriv (V n) y‖ ^ 2 + ‖deriv (O n) y‖ ^ 2 +
    ((a₀ * n.1) ^ 2 + (β * n.2) ^ 2) * (‖U n y‖ ^ 2 + ‖V n y‖ ^ 2 + ‖O n y‖ ^ 2))

/-- The energy of a mode of the family. -/
noncomputable def modeEnergy (ν r : ℝ) (W s : ℝ → ℝ) (a₀ β : ℝ) (U V O : ℤ × ℤ → ℝ → ℂ) (n : ℤ × ℤ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, dens ν r W s (a₀ * n.1) (β * n.2) (U n) (V n) (O n) y

/-- The weighted square of the two components in the cross-section. -/
noncomputable def modeCross (σ : ℝ → ℝ) (V O : ℤ × ℤ → ℝ → ℂ) (n : ℤ × ℤ) : ℝ := ∫ y in (-1 : ℝ)..1, σ y * (‖V n y‖ ^ 2 + ‖O n y‖ ^ 2)

/-- The coupling of a mode with the next one in the spanwise direction. -/
noncomputable def modeLink (T B : ℝ → ℝ) (V O : ℤ × ℤ → ℝ → ℂ) (n : ℤ × ℤ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, link T B (V n) (O n) (V (n + (0, 1))) (O (n + (0, 1))) y

namespace ModeFamily

variable {a₀ β : ℝ} {U V O : ℤ × ℤ → ℝ → ℂ} (X : ModeFamily a₀ β U V O)

include X

theorem exists_bound {W : ℝ → ℝ} (hW : Continuous W) : ∃ C, 0 ≤ C ∧ ∀ y ∈ Icc (-1 : ℝ) 1, |W y| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1) hW.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩

theorem summable_of_le {f : ℤ × ℤ → ℝ → ℝ} (C : ℝ)
    (h : ∀ n, ∀ y ∈ Icc (-1 : ℝ) 1, |f n y| ≤ C * (‖U n y‖ ^ 2 + ‖V n y‖ ^ 2 + ‖O n y‖ ^ 2)) : Summable fun n => ∫ y in (-1 : ℝ)..1, f n y := by
  refine Summable.of_norm_bounded (X.summable.mul_left C) fun n => ?_
  have hu := (X.mode n).smooth_u.continuous
  have hv := (X.mode n).smooth_v.continuous
  have ho := (X.mode n).smooth_o.continuous
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ ((by fun_prop : Continuous fun y => C * (‖U n y‖ ^ 2 + ‖V n y‖ ^ 2 + ‖O n y‖ ^ 2)).intervalIntegrable _ _)
  exact Filter.Eventually.of_forall fun y hy => h n y (Ioc_subset_Icc_self hy)

theorem summable_energy {W s : ℝ → ℝ} (hW : Continuous W) (hs : Continuous s) (ν r : ℝ) : Summable (modeEnergy ν r W s a₀ β U V O) := by
  obtain ⟨C, hC, hW'⟩ := X.exists_bound hW
  obtain ⟨C', hC', hs'⟩ := X.exists_bound hs
  let f : ℤ × ℤ → ℝ → ℝ := fun n y => W y * (U n y * conj (V n y)).re - r * (‖U n y‖ ^ 2 + ‖V n y‖ ^ 2 + ‖O n y‖ ^ 2) - s y * (‖V n y‖ ^ 2 + ‖O n y‖ ^ 2)
  have h1 : Summable fun n => ∫ y in (-1 : ℝ)..1, f n y := by
    refine X.summable_of_le (C + |r| + C') fun n y hy => ?_
    have h2 : |(U n y * conj (V n y)).re| ≤ ‖U n y‖ ^ 2 + ‖V n y‖ ^ 2 := by
      have h3 : |(U n y * conj (V n y)).re| ≤ ‖U n y‖ * ‖V n y‖ := (Complex.abs_re_le_norm _).trans (le_of_eq (by rw [norm_mul, RCLike.norm_conj]))
      nlinarith [sq_nonneg (‖U n y‖ - ‖V n y‖), sq_nonneg ‖U n y‖, sq_nonneg ‖V n y‖]
    have h4 : |W y * (U n y * conj (V n y)).re| ≤ C * (‖U n y‖ ^ 2 + ‖V n y‖ ^ 2 + ‖O n y‖ ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul (hW' y hy) (h2.trans (by linarith [sq_nonneg ‖O n y‖])) (abs_nonneg _) hC
    have h5 : |r * (‖U n y‖ ^ 2 + ‖V n y‖ ^ 2 + ‖O n y‖ ^ 2)| = |r| * (‖U n y‖ ^ 2 + ‖V n y‖ ^ 2 + ‖O n y‖ ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖U n y‖ ^ 2 + ‖V n y‖ ^ 2 + ‖O n y‖ ^ 2)]
    have h6 : |s y * (‖V n y‖ ^ 2 + ‖O n y‖ ^ 2)| ≤ C' * (‖U n y‖ ^ 2 + ‖V n y‖ ^ 2 + ‖O n y‖ ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖V n y‖ ^ 2 + ‖O n y‖ ^ 2)]
      exact mul_le_mul (hs' y hy) (by linarith [sq_nonneg ‖U n y‖]) (by positivity) hC'
    have h7 := abs_sub (W y * (U n y * conj (V n y)).re - r * (‖U n y‖ ^ 2 + ‖V n y‖ ^ 2 + ‖O n y‖ ^ 2)) (s y * (‖V n y‖ ^ 2 + ‖O n y‖ ^ 2))
    have h8 := abs_sub (W y * (U n y * conj (V n y)).re) (r * (‖U n y‖ ^ 2 + ‖V n y‖ ^ 2 + ‖O n y‖ ^ 2))
    change |_ - _ - _| ≤ _
    linarith
  refine ((X.summable_grad.mul_left ν).add h1).congr fun n => ?_
  have hu := (X.mode n).smooth_u.continuous
  have hv := (X.mode n).smooth_v.continuous
  have ho := (X.mode n).smooth_o.continuous
  have hu' := (X.mode n).smooth_u.continuous_deriv le_rfl
  have hv' := (X.mode n).smooth_v.continuous_deriv le_rfl
  have ho' := (X.mode n).smooth_o.continuous_deriv le_rfl
  have hre : Continuous fun y => (U n y * conj (V n y)).re := Complex.continuous_re.comp (hu.mul (Complex.continuous_conj.comp hv))
  rw [← intervalIntegral.integral_const_mul, ← int_add (by fun_prop) (by fun_prop), modeEnergy]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [f, dens]
  ring

theorem summable_cross {σ : ℝ → ℝ} (hσ : Continuous σ) : Summable (modeCross σ V O) := by
  obtain ⟨C, hC, h⟩ := X.exists_bound hσ
  refine X.summable_of_le C fun n y hy => ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖V n y‖ ^ 2 + ‖O n y‖ ^ 2)]
  exact mul_le_mul (h y hy) (by linarith [sq_nonneg ‖U n y‖]) (by positivity) hC

theorem continuous_cross {σ : ℝ → ℝ} (hσ : Continuous σ) (n : ℤ × ℤ) : Continuous fun y => σ y * (‖V n y‖ ^ 2 + ‖O n y‖ ^ 2) := by
  have hv := (X.mode n).smooth_v.continuous
  have ho := (X.mode n).smooth_o.continuous
  fun_prop

theorem abs_link_le_cross {T B σ : ℝ → ℝ} (hT : Continuous T) (hB : Continuous B) (hσ : Continuous σ) (hb : ∀ y ∈ Icc (-1 : ℝ) 1, (|T y| + |B y|) / 2 ≤ σ y)
    (n : ℤ × ℤ) : |modeLink T B V O n| ≤ modeCross σ V O n + modeCross σ V O (n + (0, 1)) := by
  rw [modeCross, modeCross, ← int_add (X.continuous_cross hσ _) (X.continuous_cross hσ _), modeLink, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le (g := fun y => σ y * (‖V n y‖ ^ 2 + ‖O n y‖ ^ 2) + σ y * (‖V (n + (0, 1)) y‖ ^ 2 + ‖O (n + (0, 1)) y‖ ^ 2))
    (by norm_num) ?_ (((X.continuous_cross hσ _).add (X.continuous_cross hσ _)).intervalIntegrable _ _)
  refine Filter.Eventually.of_forall fun y hy => (abs_link_le T B _ _ _ _ y).trans ?_
  have h := hb y (Ioc_subset_Icc_self hy)
  exact add_le_add (mul_le_mul_of_nonneg_right h (by positivity)) (mul_le_mul_of_nonneg_right h (by positivity))

theorem summable_link {T B σ : ℝ → ℝ} (hT : Continuous T) (hB : Continuous B) (hσ : Continuous σ) (hb : ∀ y ∈ Icc (-1 : ℝ) 1, (|T y| + |B y|) / 2 ≤ σ y) :
    Summable (modeLink T B V O) :=
  Summable.of_norm_bounded ((X.summable_cross hσ).add ((Equiv.addRight ((0, 1) : ℤ × ℤ)).summable_iff.2 (X.summable_cross hσ)))
    fun n => X.abs_link_le_cross hT hB hσ hb n

/-! ### The field is real -/

theorem energy_neg (ν r : ℝ) (W s : ℝ → ℝ) (n : ℤ × ℤ) : modeEnergy ν r W s a₀ β U V O (-n) = modeEnergy ν r W s a₀ β U V O n := by
  refine intervalIntegral.integral_congr fun y _ => ?_
  have e1 : U (-n) = fun y => conj (U n y) := funext (X.real_u n)
  have e2 : V (-n) = fun y => conj (V n y) := funext (X.real_v n)
  have e3 : O (-n) = fun y => -conj (O n y) := funext (X.real_o n)
  have e4 : a₀ * ((-n).1 : ℤ) = -(a₀ * n.1) := by rw [Prod.fst_neg]; push_cast; ring
  have e5 : β * ((-n).2 : ℤ) = -(β * n.2) := by rw [Prod.snd_neg]; push_cast; ring
  change dens ν r W s (a₀ * ((-n).1 : ℤ)) (β * ((-n).2 : ℤ)) (U (-n)) (V (-n)) (O (-n)) y = _
  rw [e1, e2, e3, e4, e5, dens_mirror, dens_conj (X.mode n)]

theorem cross_neg (σ : ℝ → ℝ) (n : ℤ × ℤ) : modeCross σ V O (-n) = modeCross σ V O n := by
  refine intervalIntegral.integral_congr fun y _ => ?_
  change σ y * (‖V (-n) y‖ ^ 2 + ‖O (-n) y‖ ^ 2) = _
  rw [X.real_v, X.real_o, norm_neg, RCLike.norm_conj, RCLike.norm_conj]

theorem link_neg (T B : ℝ → ℝ) (n : ℤ × ℤ) : modeLink T B V O (-(n + (0, 1))) = modeLink T B V O n := by
  refine intervalIntegral.integral_congr fun y _ => ?_
  have e : -(n + (0, 1)) + (0, 1) = -n := by abel
  change link T B (V (-(n + (0, 1)))) (O (-(n + (0, 1)))) (V (-(n + (0, 1)) + (0, 1))) (O (-(n + (0, 1)) + (0, 1))) y = _
  have e2 : ∀ m, V (-m) = fun y => conj (V m y) := fun m => funext (X.real_v m)
  have e3 : ∀ m, O (-m) = fun y => -conj (O m y) := fun m => funext (X.real_o m)
  rw [e, e2, e2, e3, e3, link_mirror T B (fun y => conj (V n y)) (fun y => conj (O n y)) (fun y => conj (V (n + (0, 1)) y)) (fun y => conj (O (n + (0, 1)) y)), link_conj]

end ModeFamily

/-! ## The inequalities for few modes -/

/-- What the kernel checks prove for one box: `P`, `Z` are the profiles of the roll, `T`, `B` its coupling, `A` the largest amplitude. -/
structure RollCert (a₀ β ν r A K κ q : ℝ) (P Z T B σ : ℝ → ℝ) : Prop where
  nonneg_ν : 0 ≤ ν
  rate : r ≤ 9 / 4 * ν
  pos_A : 0 < A
  cont_P : Continuous P
  cont_Z : Continuous Z
  cont_T : Continuous T
  cont_B : Continuous B
  cont_σ : Continuous σ
  bound : ∀ y ∈ Icc (-1 : ℝ) 1, (|T y| + |B y|) / 2 ≤ σ y
  single : ∀ n : ℤ × ℤ, (2 ≤ |n.1| ∨ 3 ≤ |n.2|) → ∀ u v o, IsMode (a₀ * n.1) (β * n.2) u v o →
    0 ≤ ∫ y in (-1 : ℝ)..1, dens ν r (fun _ => 1) (fun y => 2 * A * σ y) (a₀ * n.1) (β * n.2) u v o y
  triple : ∀ u₀ v₀ o₀ u₁ v₁ o₁ u₂ v₂ o₂, IsMode a₀ 0 u₀ v₀ o₀ → IsMode a₀ β u₁ v₁ o₁ → IsMode a₀ (2 * β) u₂ v₂ o₂ →
    0 ≤ ∫ y in (-1 : ℝ)..1, (dens ν r (fun _ => 1) (fun _ => 0) a₀ 0 u₀ v₀ o₀ y / 2 + dens ν r (fun _ => 1) (fun _ => 0) a₀ β u₁ v₁ o₁ y +
      dens ν r (fun _ => 1) (fun y => A * σ y) a₀ (2 * β) u₂ v₂ o₂ y - link (fun y => A * T y) (fun y => A * B y) v₀ o₀ v₁ o₁ y -
      link (fun y => A * T y) (fun y => A * B y) v₁ o₁ v₂ o₂ y)
  zeroRe : ∀ u₁ v₁ o₁ u₂ v₂ o₂, IsRealMode β u₁ v₁ o₁ → IsRealMode (2 * β) u₂ v₂ o₂ →
    0 ≤ (∫ y in (-1 : ℝ)..1, (densR ν r (fun _ => 1) (fun _ => 0) β u₁ v₁ o₁ y + densR ν r (fun _ => 1) (fun y => A * σ y) (2 * β) u₂ v₂ o₂ y -
      linkR (fun y => A * T y) (fun y => A * B y) v₁ o₁ v₂ o₂ y - q * v₁ y ^ 2)) + K * (∫ y in (-1 : ℝ)..1, (P y * v₁ y + Z y * o₁ y)) ^ 2
  zeroIm : ∀ u₁ v₁ o₁ u₂ v₂ o₂ o₀, IsRealMode β u₁ v₁ o₁ → IsRealMode (2 * β) u₂ v₂ o₂ → ContDiff ℝ 1 o₀ → ZeroNearWalls o₀ →
    0 ≤ (∫ y in (-1 : ℝ)..1, (ν * deriv o₀ y ^ 2 / 2 - r * o₀ y ^ 2 / 2 + densR ν r (fun _ => 1) (fun _ => 0) β u₁ v₁ o₁ y +
      densR ν r (fun _ => 1) (fun y => A * σ y) (2 * β) u₂ v₂ o₂ y - linkR (fun y => A * T y) (fun y => A * B y) (fun _ => 0) o₀ v₁ o₁ y -
      linkR (fun y => A * T y) (fun y => A * B y) v₁ o₁ v₂ o₂ y)) + κ * (∫ y in (-1 : ℝ)..1, (P y * v₁ y + Z y * o₁ y)) ^ 2

/-- From the amplitudes `A` and `-A` to all amplitudes between `0` and `A`. -/
private theorem amplitude {A A' S L e : ℝ} (hA : 0 < A) (h0 : 0 ≤ A') (h1 : A' ≤ A) (he : 0 ≤ e) (h2 : 0 ≤ S - A * L - A * e) (h3 : 0 ≤ S + A * L - A * e) :
    A' * (L + e) ≤ S := by
  rcases le_total 0 (L + e) with h | h
  · have := mul_le_mul_of_nonneg_right h1 h
    linarith
  · have h4 := mul_nonneg h0 (neg_nonneg.2 h)
    have h5 := mul_nonneg hA.le he
    linarith

namespace RollCert

variable {a₀ β ν r A K κ q : ℝ} {P Z T B σ : ℝ → ℝ} (C : RollCert a₀ β ν r A K κ q P Z T B σ)

include C

theorem σ_nonneg {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : 0 ≤ σ y := le_trans (by positivity) (C.bound y hy)

/-- Three modes, all amplitudes. -/
theorem triple_le {A' : ℝ} (h0 : 0 ≤ A') (h1 : A' ≤ A) {u₀ v₀ o₀ u₁ v₁ o₁ u₂ v₂ o₂ : ℝ → ℂ} (X₀ : IsMode a₀ 0 u₀ v₀ o₀) (X₁ : IsMode a₀ β u₁ v₁ o₁)
    (X₂ : IsMode a₀ (2 * β) u₂ v₂ o₂) :
    A' * ((∫ y in (-1 : ℝ)..1, link T B v₀ o₀ v₁ o₁ y) + (∫ y in (-1 : ℝ)..1, link T B v₁ o₁ v₂ o₂ y) +
        ∫ y in (-1 : ℝ)..1, σ y * (‖v₂ y‖ ^ 2 + ‖o₂ y‖ ^ 2)) ≤
      (∫ y in (-1 : ℝ)..1, dens ν r (fun _ => 1) (fun _ => 0) a₀ 0 u₀ v₀ o₀ y) / 2 + (∫ y in (-1 : ℝ)..1, dens ν r (fun _ => 1) (fun _ => 0) a₀ β u₁ v₁ o₁ y) +
        ∫ y in (-1 : ℝ)..1, dens ν r (fun _ => 1) (fun _ => 0) a₀ (2 * β) u₂ v₂ o₂ y := by
  have c1 : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have c0 : Continuous fun _ : ℝ => (0 : ℝ) := continuous_const
  have d0 := X₀.continuous_dens c1 c0 ν r
  have hv2 := X₂.smooth_v.continuous
  have ho2 := X₂.smooth_o.continuous
  have hσ := C.cont_σ
  have cs : Continuous fun y => σ y * (‖v₂ y‖ ^ 2 + ‖o₂ y‖ ^ 2) := by fun_prop
  have d2 := X₂.continuous_dens c1 c0 ν r
  have key : ∀ {u v o : ℝ → ℂ}, IsMode a₀ β u v o → 0 ≤ (∫ y in (-1 : ℝ)..1, dens ν r (fun _ => 1) (fun _ => 0) a₀ 0 u₀ v₀ o₀ y) / 2 +
      (∫ y in (-1 : ℝ)..1, dens ν r (fun _ => 1) (fun _ => 0) a₀ β u v o y) + (∫ y in (-1 : ℝ)..1, dens ν r (fun _ => 1) (fun _ => 0) a₀ (2 * β) u₂ v₂ o₂ y) -
      A * (∫ y in (-1 : ℝ)..1, σ y * (‖v₂ y‖ ^ 2 + ‖o₂ y‖ ^ 2)) - A * (∫ y in (-1 : ℝ)..1, link T B v₀ o₀ v o y) - A * ∫ y in (-1 : ℝ)..1, link T B v o v₂ o₂ y := by
    intro u v o Y
    have d1 := Y.continuous_dens c1 c0 ν r
    have l0 := continuous_link C.cont_T C.cont_B X₀.smooth_v.continuous X₀.smooth_o.continuous Y.smooth_v.continuous Y.smooth_o.continuous
    have l1 := continuous_link C.cont_T C.cont_B Y.smooth_v.continuous Y.smooth_o.continuous hv2 ho2
    have h := C.triple u₀ v₀ o₀ u v o u₂ v₂ o₂ X₀ Y X₂
    have e : ∀ y, dens ν r (fun _ => 1) (fun _ => 0) a₀ 0 u₀ v₀ o₀ y / 2 + dens ν r (fun _ => 1) (fun _ => 0) a₀ β u v o y +
        dens ν r (fun _ => 1) (fun y => A * σ y) a₀ (2 * β) u₂ v₂ o₂ y - link (fun y => A * T y) (fun y => A * B y) v₀ o₀ v o y -
        link (fun y => A * T y) (fun y => A * B y) v o v₂ o₂ y =
        1 / 2 * dens ν r (fun _ => 1) (fun _ => 0) a₀ 0 u₀ v₀ o₀ y + dens ν r (fun _ => 1) (fun _ => 0) a₀ β u v o y +
        dens ν r (fun _ => 1) (fun _ => 0) a₀ (2 * β) u₂ v₂ o₂ y - A * (σ y * (‖v₂ y‖ ^ 2 + ‖o₂ y‖ ^ 2)) - A * link T B v₀ o₀ v o y - A * link T B v o v₂ o₂ y := by
      intro y
      rw [link_const_mul, link_const_mul]
      simp only [dens]
      ring
    simp only [e] at h
    rw [int_sub (by fun_prop) (by fun_prop), int_sub (by fun_prop) (by fun_prop), int_sub (by fun_prop) (by fun_prop), int_add (by fun_prop) (by fun_prop),
      int_add (by fun_prop) (by fun_prop)] at h
    simp only [intervalIntegral.integral_const_mul] at h
    linarith
  have k1 := key X₁
  have Y : IsMode a₀ β (fun y => -u₁ y) (fun y => -v₁ y) (fun y => -o₁ y) := by simpa only [neg_mul, one_mul] using X₁.smul (-1)
  have k2 := key Y
  have e1 : ∀ y, dens ν r (fun _ => 1) (fun _ => 0) a₀ β (fun y => -u₁ y) (fun y => -v₁ y) (fun y => -o₁ y) y = dens ν r (fun _ => 1) (fun _ => 0) a₀ β u₁ v₁ o₁ y := by
    intro y
    have := dens_smul (ζ := -1) (by simp) ν r (fun _ => 1) (fun _ => 0) a₀ β u₁ v₁ o₁ y
    simpa only [neg_mul, one_mul] using this
  simp only [e1, link_neg_right, link_neg_left, intervalIntegral.integral_neg] at k2
  have hs : 0 ≤ ∫ y in (-1 : ℝ)..1, σ y * (‖v₂ y‖ ^ 2 + ‖o₂ y‖ ^ 2) := int_nonneg fun y hy => mul_nonneg (C.σ_nonneg hy) (by positivity)
  exact amplitude C.pos_A h0 h1 hs (by linarith) (by linarith)

/-- The real parts for `a = 0`, all amplitudes. -/
theorem zeroRe_le {A' : ℝ} (h0 : 0 ≤ A') (h1 : A' ≤ A) {u₁ v₁ o₁ u₂ v₂ o₂ : ℝ → ℝ} (X₁ : IsRealMode β u₁ v₁ o₁) (X₂ : IsRealMode (2 * β) u₂ v₂ o₂) :
    A' * ((∫ y in (-1 : ℝ)..1, linkR T B v₁ o₁ v₂ o₂ y) + ∫ y in (-1 : ℝ)..1, σ y * (v₂ y ^ 2 + o₂ y ^ 2)) ≤
      (∫ y in (-1 : ℝ)..1, densR ν r (fun _ => 1) (fun _ => 0) β u₁ v₁ o₁ y) + (∫ y in (-1 : ℝ)..1, densR ν r (fun _ => 1) (fun _ => 0) (2 * β) u₂ v₂ o₂ y) -
        q * (∫ y in (-1 : ℝ)..1, v₁ y ^ 2) + K * (∫ y in (-1 : ℝ)..1, (P y * v₁ y + Z y * o₁ y)) ^ 2 := by
  have c1 : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have c0 : Continuous fun _ : ℝ => (0 : ℝ) := continuous_const
  have hv2 := X₂.smooth_v.continuous
  have ho2 := X₂.smooth_o.continuous
  have hσ := C.cont_σ
  have cs : Continuous fun y => σ y * (v₂ y ^ 2 + o₂ y ^ 2) := by fun_prop
  have d2 := X₂.continuous_densR c1 c0 ν r
  have key : ∀ {u v o : ℝ → ℝ}, IsRealMode β u v o → 0 ≤ (∫ y in (-1 : ℝ)..1, densR ν r (fun _ => 1) (fun _ => 0) β u v o y) +
      (∫ y in (-1 : ℝ)..1, densR ν r (fun _ => 1) (fun _ => 0) (2 * β) u₂ v₂ o₂ y) - A * (∫ y in (-1 : ℝ)..1, σ y * (v₂ y ^ 2 + o₂ y ^ 2)) -
      A * (∫ y in (-1 : ℝ)..1, linkR T B v o v₂ o₂ y) - q * (∫ y in (-1 : ℝ)..1, v y ^ 2) + K * (∫ y in (-1 : ℝ)..1, (P y * v y + Z y * o y)) ^ 2 := by
    intro u v o Y
    have d1 := Y.continuous_densR c1 c0 ν r
    have hv := Y.smooth_v.continuous
    have l1 := continuous_linkR C.cont_T C.cont_B Y.smooth_v.continuous Y.smooth_o.continuous hv2 ho2
    have h := C.zeroRe u v o u₂ v₂ o₂ Y X₂
    have e : ∀ y, densR ν r (fun _ => 1) (fun _ => 0) β u v o y + densR ν r (fun _ => 1) (fun y => A * σ y) (2 * β) u₂ v₂ o₂ y -
        linkR (fun y => A * T y) (fun y => A * B y) v o v₂ o₂ y - q * v y ^ 2 = densR ν r (fun _ => 1) (fun _ => 0) β u v o y +
        densR ν r (fun _ => 1) (fun _ => 0) (2 * β) u₂ v₂ o₂ y - A * (σ y * (v₂ y ^ 2 + o₂ y ^ 2)) - A * linkR T B v o v₂ o₂ y - q * v y ^ 2 := by
      intro y
      simp only [densR, linkR]
      ring
    simp only [e] at h
    rw [int_sub (by fun_prop) (by fun_prop), int_sub (by fun_prop) (by fun_prop), int_sub (by fun_prop) (by fun_prop), int_add (by fun_prop) (by fun_prop)] at h
    simp only [intervalIntegral.integral_const_mul] at h
    linarith
  have k1 := key X₁
  have Y : IsRealMode β (fun y => -u₁ y) (fun y => -v₁ y) (fun y => -o₁ y) := by simpa only [neg_mul, one_mul] using X₁.smul (-1)
  have k2 := key Y
  have e1 : ∀ y, densR ν r (fun _ => 1) (fun _ => 0) β (fun y => -u₁ y) (fun y => -v₁ y) (fun y => -o₁ y) y = densR ν r (fun _ => 1) (fun _ => 0) β u₁ v₁ o₁ y := by
    intro y
    simp only [densR, deriv.fun_neg]
    ring
  have e2 : ∀ y, linkR T B (fun y => -v₁ y) (fun y => -o₁ y) v₂ o₂ y = -linkR T B v₁ o₁ v₂ o₂ y := by
    intro y
    simp only [linkR]
    ring
  have e3 : ∀ y, P y * -v₁ y + Z y * -o₁ y = -(P y * v₁ y + Z y * o₁ y) := fun y => by ring
  simp only [e1, e2, e3, neg_sq, intervalIntegral.integral_neg] at k2
  have hs : 0 ≤ ∫ y in (-1 : ℝ)..1, σ y * (v₂ y ^ 2 + o₂ y ^ 2) := int_nonneg fun y hy => mul_nonneg (C.σ_nonneg hy) (by positivity)
  exact amplitude C.pos_A h0 h1 hs (by linarith) (by linarith)

/-- The imaginary parts for `a = 0`, all amplitudes. -/
theorem zeroIm_le {A' : ℝ} (h0 : 0 ≤ A') (h1 : A' ≤ A) {u₁ v₁ o₁ u₂ v₂ o₂ o₀ : ℝ → ℝ} (X₁ : IsRealMode β u₁ v₁ o₁) (X₂ : IsRealMode (2 * β) u₂ v₂ o₂)
    (hs₀ : ContDiff ℝ 1 o₀) (hz₀ : ZeroNearWalls o₀) :
    A' * ((∫ y in (-1 : ℝ)..1, linkR T B (fun _ => 0) o₀ v₁ o₁ y) + (∫ y in (-1 : ℝ)..1, linkR T B v₁ o₁ v₂ o₂ y) + ∫ y in (-1 : ℝ)..1, σ y * (v₂ y ^ 2 + o₂ y ^ 2)) ≤
      (∫ y in (-1 : ℝ)..1, (ν * deriv o₀ y ^ 2 - r * o₀ y ^ 2)) / 2 + (∫ y in (-1 : ℝ)..1, densR ν r (fun _ => 1) (fun _ => 0) β u₁ v₁ o₁ y) +
        (∫ y in (-1 : ℝ)..1, densR ν r (fun _ => 1) (fun _ => 0) (2 * β) u₂ v₂ o₂ y) + κ * (∫ y in (-1 : ℝ)..1, (P y * v₁ y + Z y * o₁ y)) ^ 2 := by
  have c1 : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have c0 : Continuous fun _ : ℝ => (0 : ℝ) := continuous_const
  have hv2 := X₂.smooth_v.continuous
  have ho2 := X₂.smooth_o.continuous
  have hσ := C.cont_σ
  have ho0 := hs₀.continuous
  have ho0' := hs₀.continuous_deriv le_rfl
  have cs : Continuous fun y => σ y * (v₂ y ^ 2 + o₂ y ^ 2) := by fun_prop
  have d2 := X₂.continuous_densR c1 c0 ν r
  have dd : Continuous fun y => ν * deriv o₀ y ^ 2 - r * o₀ y ^ 2 := by fun_prop
  have key : ∀ {u v o : ℝ → ℝ}, IsRealMode β u v o → 0 ≤ (∫ y in (-1 : ℝ)..1, (ν * deriv o₀ y ^ 2 - r * o₀ y ^ 2)) / 2 +
      (∫ y in (-1 : ℝ)..1, densR ν r (fun _ => 1) (fun _ => 0) β u v o y) +
      (∫ y in (-1 : ℝ)..1, densR ν r (fun _ => 1) (fun _ => 0) (2 * β) u₂ v₂ o₂ y) - A * (∫ y in (-1 : ℝ)..1, σ y * (v₂ y ^ 2 + o₂ y ^ 2)) -
      A * (∫ y in (-1 : ℝ)..1, linkR T B (fun _ => 0) o₀ v o y) - A * (∫ y in (-1 : ℝ)..1, linkR T B v o v₂ o₂ y) +
      κ * (∫ y in (-1 : ℝ)..1, (P y * v y + Z y * o y)) ^ 2 := by
    intro u v o Y
    have d1 := Y.continuous_densR c1 c0 ν r
    have hv := Y.smooth_v.continuous
    have l0 := continuous_linkR C.cont_T C.cont_B c0 ho0 Y.smooth_v.continuous Y.smooth_o.continuous
    have l1 := continuous_linkR C.cont_T C.cont_B Y.smooth_v.continuous Y.smooth_o.continuous hv2 ho2
    have h := C.zeroIm u v o u₂ v₂ o₂ o₀ Y X₂ hs₀ hz₀
    have e : ∀ y, ν * deriv o₀ y ^ 2 / 2 - r * o₀ y ^ 2 / 2 + densR ν r (fun _ => 1) (fun _ => 0) β u v o y + densR ν r (fun _ => 1) (fun y => A * σ y) (2 * β) u₂ v₂ o₂ y -
        linkR (fun y => A * T y) (fun y => A * B y) (fun _ => 0) o₀ v o y - linkR (fun y => A * T y) (fun y => A * B y) v o v₂ o₂ y =
        1 / 2 * (ν * deriv o₀ y ^ 2 - r * o₀ y ^ 2) + densR ν r (fun _ => 1) (fun _ => 0) β u v o y +
        densR ν r (fun _ => 1) (fun _ => 0) (2 * β) u₂ v₂ o₂ y - A * (σ y * (v₂ y ^ 2 + o₂ y ^ 2)) - A * linkR T B (fun _ => 0) o₀ v o y - A * linkR T B v o v₂ o₂ y := by
      intro y
      simp only [densR, linkR]
      ring
    simp only [e] at h
    rw [int_sub (by fun_prop) (by fun_prop), int_sub (by fun_prop) (by fun_prop), int_sub (by fun_prop) (by fun_prop), int_add (by fun_prop) (by fun_prop),
      int_add (by fun_prop) (by fun_prop)] at h
    simp only [intervalIntegral.integral_const_mul] at h
    linarith
  have k1 := key X₁
  have Y : IsRealMode β (fun y => -u₁ y) (fun y => -v₁ y) (fun y => -o₁ y) := by simpa only [neg_mul, one_mul] using X₁.smul (-1)
  have k2 := key Y
  have e1 : ∀ y, densR ν r (fun _ => 1) (fun _ => 0) β (fun y => -u₁ y) (fun y => -v₁ y) (fun y => -o₁ y) y = densR ν r (fun _ => 1) (fun _ => 0) β u₁ v₁ o₁ y := by
    intro y
    simp only [densR, deriv.fun_neg]
    ring
  have e2 : ∀ y, linkR T B (fun y => -v₁ y) (fun y => -o₁ y) v₂ o₂ y = -linkR T B v₁ o₁ v₂ o₂ y := by
    intro y
    simp only [linkR]
    ring
  have e4 : ∀ y, linkR T B (fun _ => 0) o₀ (fun y => -v₁ y) (fun y => -o₁ y) y = -linkR T B (fun _ => 0) o₀ v₁ o₁ y := by
    intro y
    simp only [linkR]
    ring
  have e3 : ∀ y, P y * -v₁ y + Z y * -o₁ y = -(P y * v₁ y + Z y * o₁ y) := fun y => by ring
  simp only [e1, e2, e3, e4, neg_sq, intervalIntegral.integral_neg] at k2
  have hs : 0 ≤ ∫ y in (-1 : ℝ)..1, σ y * (v₂ y ^ 2 + o₂ y ^ 2) := int_nonneg fun y hy => mul_nonneg (C.σ_nonneg hy) (by positivity)
  exact amplitude C.pos_A h0 h1 hs (by linarith) (by linarith)

/-! ## The sum -/

variable {U V O : ℤ × ℤ → ℝ → ℂ}

/-- The column `j = 1`. -/
theorem column_one (X : ModeFamily a₀ β U V O) {A' : ℝ} (h0 : 0 ≤ A') (h1 : A' ≤ A) :
    0 ≤ column A' (modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O) (modeCross σ V O) (modeLink T B V O) 1 := by
  have m0 : IsMode a₀ 0 (U (1, 0)) (V (1, 0)) (O (1, 0)) := by simpa using X.mode (1, 0)
  have m1 : IsMode a₀ β (U (1, 1)) (V (1, 1)) (O (1, 1)) := by simpa using X.mode (1, 1)
  have m2 : IsMode a₀ (2 * β) (U (1, 2)) (V (1, 2)) (O (1, 2)) := by simpa [mul_comm] using X.mode (1, 2)
  have m0' : IsMode a₀ 0 (U (1, 0)) (V (1, 0)) (fun y => -O (1, 0) y) := by simpa using m0.mirror
  have m1' : IsMode a₀ β (U (1, -1)) (V (1, -1)) (fun y => -O (1, -1) y) := by simpa using (X.mode (1, -1)).mirror
  have m2' : IsMode a₀ (2 * β) (U (1, -2)) (V (1, -2)) (fun y => -O (1, -2) y) := by simpa [mul_comm] using (X.mode (1, -2)).mirror
  have t1 := C.triple_le h0 h1 m0 m1 m2
  have t2 := C.triple_le h0 h1 m0' m1' m2'
  have E0 : modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O (1, 0) = ∫ y in (-1 : ℝ)..1, dens ν r (fun _ => 1) (fun _ => 0) a₀ 0 (U (1, 0)) (V (1, 0)) (O (1, 0)) y := by
    simp [modeEnergy]
  have E1 : modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O (1, 1) = ∫ y in (-1 : ℝ)..1, dens ν r (fun _ => 1) (fun _ => 0) a₀ β (U (1, 1)) (V (1, 1)) (O (1, 1)) y := by
    simp [modeEnergy]
  have E2 : modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O (1, 2) = ∫ y in (-1 : ℝ)..1, dens ν r (fun _ => 1) (fun _ => 0) a₀ (2 * β) (U (1, 2)) (V (1, 2)) (O (1, 2)) y := by
    simp [modeEnergy, mul_comm β]
  have E0' : (∫ y in (-1 : ℝ)..1, dens ν r (fun _ => 1) (fun _ => 0) a₀ 0 (U (1, 0)) (V (1, 0)) (fun y => -O (1, 0) y) y) =
      ∫ y in (-1 : ℝ)..1, dens ν r (fun _ => 1) (fun _ => 0) a₀ 0 (U (1, 0)) (V (1, 0)) (O (1, 0)) y := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    have := dens_mirror ν r (fun _ => 1) (fun _ => 0) a₀ 0 (U (1, 0)) (V (1, 0)) (O (1, 0)) y
    rwa [neg_zero] at this
  have E1' : modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O (1, -1) = ∫ y in (-1 : ℝ)..1, dens ν r (fun _ => 1) (fun _ => 0) a₀ β (U (1, -1)) (V (1, -1)) (fun y => -O (1, -1) y) y := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    have := dens_mirror ν r (fun _ => 1) (fun _ => 0) a₀ (-β) (U (1, -1)) (V (1, -1)) (O (1, -1)) y
    rw [neg_neg] at this
    change dens ν r (fun _ => 1) (fun _ => 0) (a₀ * ((1 : ℤ) : ℝ)) (β * ((-1 : ℤ) : ℝ)) _ _ _ y = _
    rw [this]
    congr 1 <;> push_cast <;> ring
  have E2' : modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O (1, -2) = ∫ y in (-1 : ℝ)..1, dens ν r (fun _ => 1) (fun _ => 0) a₀ (2 * β) (U (1, -2)) (V (1, -2)) (fun y => -O (1, -2) y) y := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    have := dens_mirror ν r (fun _ => 1) (fun _ => 0) a₀ (-(2 * β)) (U (1, -2)) (V (1, -2)) (O (1, -2)) y
    rw [neg_neg] at this
    change dens ν r (fun _ => 1) (fun _ => 0) (a₀ * ((1 : ℤ) : ℝ)) (β * ((-2 : ℤ) : ℝ)) _ _ _ y = _
    rw [this]
    congr 1 <;> push_cast <;> ring
  have L0 : modeLink T B V O (1, 0) = ∫ y in (-1 : ℝ)..1, link T B (V (1, 0)) (O (1, 0)) (V (1, 1)) (O (1, 1)) y := rfl
  have L1 : modeLink T B V O (1, 1) = ∫ y in (-1 : ℝ)..1, link T B (V (1, 1)) (O (1, 1)) (V (1, 2)) (O (1, 2)) y := rfl
  have L0' : modeLink T B V O (1, -1) = ∫ y in (-1 : ℝ)..1, link T B (V (1, 0)) (fun y => -O (1, 0) y) (V (1, -1)) (fun y => -O (1, -1) y) y :=
    intervalIntegral.integral_congr fun y _ => (link_mirror T B (V (1, -1)) (O (1, -1)) (V (1, 0)) (O (1, 0)) y).symm
  have L1' : modeLink T B V O (1, -2) = ∫ y in (-1 : ℝ)..1, link T B (V (1, -1)) (fun y => -O (1, -1) y) (V (1, -2)) (fun y => -O (1, -2) y) y := by
    have e : ((1, -2) : ℤ × ℤ) + (0, 1) = (1, -1) := by decide
    unfold modeLink
    rw [e]
    exact intervalIntegral.integral_congr fun y _ => (link_mirror T B (V (1, -2)) (O (1, -2)) (V (1, -1)) (O (1, -1)) y).symm
  have e2 : modeCross σ V O (1, 2) = ∫ y in (-1 : ℝ)..1, σ y * (‖V (1, 2) y‖ ^ 2 + ‖O (1, 2) y‖ ^ 2) := rfl
  have e2' : modeCross σ V O (1, -2) = ∫ y in (-1 : ℝ)..1, σ y * (‖V (1, -2) y‖ ^ 2 + ‖-O (1, -2) y‖ ^ 2) := by
    simp only [norm_neg]; rfl
  rw [E0'] at t2
  rw [← E0, ← E1, ← E2, ← L0, ← L1, ← e2] at t1
  rw [← E0, ← E1', ← E2', ← L0', ← L1', ← e2'] at t2
  rw [column]
  linarith

/-- The column `j = 0`, together with the squares of the mean values. -/
theorem column_zero (X : ModeFamily a₀ β U V O) {A' : ℝ} (h0 : 0 ≤ A') (h1 : A' ≤ A) :
    0 ≤ column A' (modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O) (modeCross σ V O) (modeLink T B V O) 0 +
      2 * K * (∫ y in (-1 : ℝ)..1, (P y * (V (0, 1) y).re + Z y * (O (0, 1) y).re)) ^ 2 +
      2 * κ * (∫ y in (-1 : ℝ)..1, (P y * (V (0, 1) y).im + Z y * (O (0, 1) y).im)) ^ 2 - 2 * q * ∫ y in (-1 : ℝ)..1, (V (0, 1) y).re ^ 2 := by
  have m0 : IsMode 0 0 (U (0, 0)) (V (0, 0)) (O (0, 0)) := by simpa using X.mode (0, 0)
  have m1 : IsMode 0 β (U (0, 1)) (V (0, 1)) (O (0, 1)) := by simpa using X.mode (0, 1)
  have m2 : IsMode 0 (2 * β) (U (0, 2)) (V (0, 2)) (O (0, 2)) := by simpa [mul_comm] using X.mode (0, 2)
  have hv0 := m0.normal_eq_zero
  have ho0 : ∀ y, (O (0, 0) y).re = 0 := by
    intro y
    have h := X.real_o (0, 0) y
    rw [show -((0, 0) : ℤ × ℤ) = (0, 0) from by simp] at h
    have h2 := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.conj_re] at h2
    linarith
  have t1 := C.zeroRe_le h0 h1 m1.realPart m2.realPart
  have t2 := C.zeroIm_le h0 h1 m1.imagPart m2.imagPart (contDiff_im m0.smooth_o) m0.zero_o.im
  have c1 : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have c0 : Continuous fun _ : ℝ => (0 : ℝ) := continuous_const
  have hσ := C.cont_σ
  have E1 : modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O (0, 1) =
      (∫ y in (-1 : ℝ)..1, densR ν r (fun _ => 1) (fun _ => 0) β (fun y => (U (0, 1) y).re) (fun y => (V (0, 1) y).re) (fun y => (O (0, 1) y).re) y) +
      ∫ y in (-1 : ℝ)..1, densR ν r (fun _ => 1) (fun _ => 0) β (fun y => (U (0, 1) y).im) (fun y => (V (0, 1) y).im) (fun y => (O (0, 1) y).im) y := by
    rw [← int_add (m1.realPart.continuous_densR c1 c0 ν r) (m1.imagPart.continuous_densR c1 c0 ν r)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have := m1.dens_eq_parts ν r (fun _ => 1) (fun _ => 0) y
    simpa using this
  have E2 : modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O (0, 2) =
      (∫ y in (-1 : ℝ)..1, densR ν r (fun _ => 1) (fun _ => 0) (2 * β) (fun y => (U (0, 2) y).re) (fun y => (V (0, 2) y).re) (fun y => (O (0, 2) y).re) y) +
      ∫ y in (-1 : ℝ)..1, densR ν r (fun _ => 1) (fun _ => 0) (2 * β) (fun y => (U (0, 2) y).im) (fun y => (V (0, 2) y).im) (fun y => (O (0, 2) y).im) y := by
    rw [← int_add (m2.realPart.continuous_densR c1 c0 ν r) (m2.imagPart.continuous_densR c1 c0 ν r)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have := m2.dens_eq_parts ν r (fun _ => 1) (fun _ => 0) y
    simpa [mul_comm β] using this
  have E0 : (∫ y in (-1 : ℝ)..1, (ν * deriv (fun y => (O (0, 0) y).im) y ^ 2 - r * (O (0, 0) y).im ^ 2)) ≤ modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O (0, 0) := by
    have hu := m0.smooth_u.continuous
    have hu' := m0.smooth_u.continuous_deriv le_rfl
    have hoo := (contDiff_im m0.smooth_o).continuous
    have hoo' := (contDiff_im m0.smooth_o).continuous_deriv le_rfl
    have h2 := poincare m0.smooth_u m0.zero_u
    have h3 : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖U (0, 0) y‖ ^ 2 := int_nonneg fun y _ => by positivity
    have h4 : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv (U (0, 0)) y‖ ^ 2 := int_nonneg fun y _ => by positivity
    have e : modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O (0, 0) = (ν * (∫ y in (-1 : ℝ)..1, ‖deriv (U (0, 0)) y‖ ^ 2) - r * ∫ y in (-1 : ℝ)..1, ‖U (0, 0) y‖ ^ 2) +
        ∫ y in (-1 : ℝ)..1, (ν * deriv (fun y => (O (0, 0) y).im) y ^ 2 - r * (O (0, 0) y).im ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← int_sub (by fun_prop) (by fun_prop), ← int_add (by fun_prop) (by fun_prop)]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have d1 : deriv (V (0, 0)) y = 0 := by rw [m0.div]; simp
      have d2 : (deriv (O (0, 0)) y).re = 0 := by
        rw [← deriv_re m0.smooth_o, show (fun y => (O (0, 0) y).re) = fun _ => 0 from funext ho0, deriv_const]
      simp only [dens, hv0, d1, deriv_im m0.smooth_o]
      rw [norm_sq_eq (O (0, 0) y), norm_sq_eq (deriv (O (0, 0)) y), ho0, d2]
      simp
      ring
    rw [e]
    have hν : 0 ≤ ν * (∫ y in (-1 : ℝ)..1, ‖deriv (U (0, 0)) y‖ ^ 2) - r * ∫ y in (-1 : ℝ)..1, ‖U (0, 0) y‖ ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_right C.rate h3
      have h7 := mul_le_mul_of_nonneg_left h2 C.nonneg_ν
      linarith
    linarith
  have N1 := X.energy_neg ν r (fun _ => 1) (fun _ => 0) (0, 1)
  have N2 := X.energy_neg ν r (fun _ => 1) (fun _ => 0) (0, 2)
  have N3 := X.cross_neg σ (0, 2)
  have N4 := X.link_neg T B (0, 0)
  have N5 := X.link_neg T B (0, 1)
  simp only [Prod.neg_mk, Prod.mk_add_mk, neg_zero, add_zero, zero_add] at N1 N2 N3 N4 N5
  norm_num at N5
  have hv1 := m1.smooth_v.continuous
  have ho1 := m1.smooth_o.continuous
  have hv2 := m2.smooth_v.continuous
  have ho2 := m2.smooth_o.continuous
  have hoo := m0.smooth_o.continuous
  have L1 : modeLink T B V O (0, 1) =
      (∫ y in (-1 : ℝ)..1, linkR T B (fun y => (V (0, 1) y).re) (fun y => (O (0, 1) y).re) (fun y => (V (0, 2) y).re) (fun y => (O (0, 2) y).re) y) +
      ∫ y in (-1 : ℝ)..1, linkR T B (fun y => (V (0, 1) y).im) (fun y => (O (0, 1) y).im) (fun y => (V (0, 2) y).im) (fun y => (O (0, 2) y).im) y := by
    rw [← int_add (continuous_linkR C.cont_T C.cont_B (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
      (continuous_linkR C.cont_T C.cont_B (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))]
    exact intervalIntegral.integral_congr fun y _ => link_eq_parts T B (V (0, 1)) (O (0, 1)) (V (0, 2)) (O (0, 2)) y
  have L0 : modeLink T B V O (0, 0) =
      ∫ y in (-1 : ℝ)..1, linkR T B (fun _ => 0) (fun y => (O (0, 0) y).im) (fun y => (V (0, 1) y).im) (fun y => (O (0, 1) y).im) y := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    refine (link_eq_parts T B (V (0, 0)) (O (0, 0)) (V (0, 1)) (O (0, 1)) y).trans ?_
    simp only [linkR, hv0, ho0, Complex.zero_re, Complex.zero_im]
    ring
  have L2 : modeCross σ V O (0, 2) = (∫ y in (-1 : ℝ)..1, σ y * ((V (0, 2) y).re ^ 2 + (O (0, 2) y).re ^ 2)) +
      ∫ y in (-1 : ℝ)..1, σ y * ((V (0, 2) y).im ^ 2 + (O (0, 2) y).im ^ 2) := by
    rw [← int_add (by fun_prop) (by fun_prop)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    change σ y * (‖V (0, 2) y‖ ^ 2 + ‖O (0, 2) y‖ ^ 2) = _
    rw [norm_sq_eq, norm_sq_eq]
    ring
  rw [column, N1, N2, N3, N4, N5, E1, E2, L0, L1, L2]
  linarith

/-- **The sum over all modes.** The amplitude `A'` lies between `0` and `A`. -/
theorem sum_nonneg (X : ModeFamily a₀ β U V O) {A' : ℝ} (h0 : 0 ≤ A') (h1 : A' ≤ A) :
    0 ≤ ∑' n, modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O n - A' * ∑' n, modeLink T B V O n +
      2 * K * (∫ y in (-1 : ℝ)..1, (P y * (V (0, 1) y).re + Z y * (O (0, 1) y).re)) ^ 2 +
      2 * κ * (∫ y in (-1 : ℝ)..1, (P y * (V (0, 1) y).im + Z y * (O (0, 1) y).im)) ^ 2 - 2 * q * ∫ y in (-1 : ℝ)..1, (V (0, 1) y).re ^ 2 := by
  have c1 : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have c0 : Continuous fun _ : ℝ => (0 : ℝ) := continuous_const
  have key := column_sum_le h0 (X.summable_energy c1 c0 ν r) (X.summable_cross C.cont_σ) (X.summable_link C.cont_T C.cont_B C.cont_σ C.bound)
    (fun n => int_nonneg fun y hy => mul_nonneg (C.σ_nonneg hy) (by positivity))
    (fun n => (le_abs_self _).trans (X.abs_link_le_cross C.cont_T C.cont_B C.cont_σ C.bound n))
    (fun n hn => by
      have h2 := C.single n hn _ _ _ (X.mode n)
      have d := (X.mode n).continuous_dens c1 c0 ν r
      have cs := X.continuous_cross C.cont_σ n
      have e : ∀ y, dens ν r (fun _ => 1) (fun y => 2 * A * σ y) (a₀ * n.1) (β * n.2) (U n) (V n) (O n) y =
          dens ν r (fun _ => 1) (fun _ => 0) (a₀ * n.1) (β * n.2) (U n) (V n) (O n) y - 2 * A * (σ y * (‖V n y‖ ^ 2 + ‖O n y‖ ^ 2)) := by
        intro y
        simp only [dens]
        ring
      simp only [e] at h2
      have cs' : Continuous fun y => 2 * A * (σ y * (‖V n y‖ ^ 2 + ‖O n y‖ ^ 2)) := continuous_const.mul cs
      rw [int_sub d cs', intervalIntegral.integral_const_mul] at h2
      have h3 : 0 ≤ modeCross σ V O n := int_nonneg fun y hy => mul_nonneg (C.σ_nonneg hy) (by positivity)
      have h4 : 2 * A' * modeCross σ V O n ≤ 2 * A * modeCross σ V O n := mul_le_mul_of_nonneg_right (by linarith) h3
      change 2 * A' * modeCross σ V O n ≤ modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O n
      change 0 ≤ modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O n - 2 * A * modeCross σ V O n at h2
      linarith)
  have p1 := C.column_one X h0 h1
  have p0 := C.column_zero X h0 h1
  have p2 : column A' (modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O) (modeCross σ V O) (modeLink T B V O) (-1) =
      column A' (modeEnergy ν r (fun _ => 1) (fun _ => 0) a₀ β U V O) (modeCross σ V O) (modeLink T B V O) 1 := by
    have hE (l : ℤ) := X.energy_neg ν r (fun _ => 1) (fun _ => 0) (1, l)
    have he (l : ℤ) := X.cross_neg σ (1, l)
    have hL (l : ℤ) := X.link_neg T B (1, l)
    have e0 := hE 0; have e1 := hE 1; have e2 := hE 2; have e3 := hE (-1); have e4 := hE (-2)
    have f1 := he 2; have f2 := he (-2)
    have l0 := hL 0; have l1 := hL 1; have l2 := hL (-1); have l3 := hL (-2)
    simp only [Prod.neg_mk, Prod.mk_add_mk, neg_neg, neg_zero, add_zero] at e0 e1 e2 e3 e4 f1 f2 l0 l1 l2 l3
    norm_num at l0 l1 l2 l3
    rw [column, column, e0, e1, e2, e3, e4, f1, f2, l0, l1, l2, l3]
    ring
  linarith

end RollCert

end ShearStability.Cert
