-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Tests

/-!
# The amplitudes at one place, and what the local test fields see of them
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-! ## Forms on a sum of finitely many vectors and a rest -/

section Abstract

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {e : ι → E} {c : ι → E →L[ℂ] ℂ}
  {off : E →L[ℂ] E}

theorem norm_sum_smul_le (e : ι → E) (a : ι → ℂ) : ‖∑ k, a k • e k‖ ≤ (∑ k, ‖e k‖) * ‖a‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm a k) (norm_nonneg _)

theorem norm_le_of_split (h : ∀ W, W = ∑ k, c k W • e k + off W) (W : E) :
    ‖W‖ ≤ (1 + ∑ k, ‖e k‖) * (‖fun k => c k W‖ + ‖off W‖) := by
  have h1 := norm_sum_smul_le e fun k => c k W
  have h2 : ‖W‖ ≤ ‖∑ k, c k W • e k‖ + ‖off W‖ := by
    conv_lhs => rw [h W]
    exact norm_add_le _ _
  have h3 : 0 ≤ ∑ k, ‖e k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  nlinarith [norm_nonneg (fun k => c k W), norm_nonneg (off W), mul_nonneg h3 (norm_nonneg (off W))]

theorem form_of_split (h : ∀ W, W = ∑ k, c k W • e k + off W) (ℓ : E →L[ℂ] ℂ) (W : E) :
    ℓ W = ∑ k, c k W * ℓ (e k) + ℓ (off W) := by
  conv_lhs => rw [h W, map_add, map_sum]
  simp

theorem norm_form_le (h : ∀ W, W = ∑ k, c k W • e k + off W) (ℓ : E →L[ℂ] ℂ) (h0 : ∀ k, ℓ (e k) = 0) (W : E) :
    ‖ℓ W‖ ≤ ‖ℓ‖ * ‖off W‖ := by
  rw [form_of_split h ℓ W]
  simp only [h0, mul_zero, Finset.sum_const_zero, zero_add]
  exact ℓ.le_opNorm _

theorem norm_form_sub_le [DecidableEq ι] (h : ∀ W, W = ∑ k, c k W • e k + off W) (ℓ : E →L[ℂ] ℂ) (i : ι)
    (h0 : ∀ k, ℓ (e k) = if k = i then 1 else 0) (W : E) : ‖ℓ W - c i W‖ ≤ ‖ℓ‖ * ‖off W‖ := by
  rw [form_of_split h ℓ W]
  simp only [h0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_sub_cancel_left]
  exact ℓ.le_opNorm _

theorem norm_quadratic_le (T : E →L[ℂ] E) (W : E) : ‖inner ℂ W (T W)‖ ≤ ‖T‖ * ‖W‖ ^ 2 :=
  (norm_inner_le_norm _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left (T.le_opNorm W) (norm_nonneg W)])

/-- The quadratic form on the whole and on the finite sum. -/
theorem re_quadratic_le (h : ∀ W, W = ∑ k, c k W • e k + off W) (T : E →L[ℂ] E) {r : ℝ}
    (hT : ∀ W, (inner ℂ (∑ k, c k W • e k) (T (∑ k, c k W • e k))).re ≤ -r * ‖fun k => c k W‖ ^ 2) (W : E) :
    (inner ℂ W (T W)).re ≤ -r * ‖fun k => c k W‖ ^ 2
      + ‖T‖ * (2 * (∑ k, ‖e k‖) * ‖fun k => c k W‖ * ‖off W‖ + ‖off W‖ ^ 2) := by
  set A := ∑ k, c k W • e k with hA
  have hAn : ‖A‖ ≤ (∑ k, ‖e k‖) * ‖fun k => c k W‖ := norm_sum_smul_le e _
  have h1 : inner ℂ W (T W) = inner ℂ A (T A) + (inner ℂ A (T (off W)) + inner ℂ (off W) (T A) + inner ℂ (off W) (T (off W))) := by
    conv_lhs => rw [h W, ← hA, map_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  rw [h1, Complex.add_re]
  refine add_le_add (hT W) ((Complex.re_le_norm _).trans ((norm_add₃_le).trans ?_))
  have b : ∀ x y : E, ‖inner ℂ x (T y)‖ ≤ ‖T‖ * (‖x‖ * ‖y‖) := fun x y =>
    (norm_inner_le_norm _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg x)])
  have b1 := b A (off W)
  have b2 := b (off W) A
  have b3 := b (off W) (off W)
  have b4 : ‖T‖ * (‖A‖ * ‖off W‖) ≤ ‖T‖ * ((∑ k, ‖e k‖) * ‖fun k => c k W‖ * ‖off W‖) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAn (norm_nonneg _)) (norm_nonneg _)
  nlinarith [b1, b2, b3, b4]

end Abstract

/-! ## The amplitudes -/

variable {F : ShearFlow} {fam : CriticalFamily F} {L : ℝ}

/-- The critical field with the wavevector `k` in the window. -/
noncomputable def CriticalFamily.vec (fam : CriticalFamily F) (L : ℝ) (k : fam.KK) : WinPair F.domain L :=
  winOf F.domain L (fam.field k) (fam.grad k)

/-- Every field in the window is a critical disturbance with constant amplitudes and a rest. -/
theorem exists_amplitudes (LT : LocalTests F fam L) : ∃ c : fam.KK → WinPair F.domain L →L[ℂ] ℂ,
    ∀ W, W = ∑ k, c k W • fam.vec L k + fam.off L W := by
  classical
  choose! ℓ hℓ using fun k (hk : k ∈ fam.KK) => (LT.amplitude_test k hk).exists_pairForm
  refine ⟨fun k => (ℓ k).comp (fam.space L).starProjection, fun W => ?_⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 ((fam.space L).starProjection_apply_mem W)
  have h1 : ∀ k : fam.KK, ℓ k ((fam.space L).starProjection W) = b k := by
    intro k
    rw [← hb, map_sum]
    have h2 : ∀ k' : fam.KK, ℓ k (winOf F.domain L (fam.field k') (fam.grad k')) = if k' = k then 1 else 0 := fun k' => by
      rw [← hℓ k k.2 _ _ (fam.memLp k'.2 L).1 (fam.memLp k'.2 L).2, LT.amplitude_pair k k.2 k' k'.2]
      simp only [Subtype.ext_iff]
    simp [h2]
  have h3 : ∑ k : fam.KK, ((ℓ k).comp (fam.space L).starProjection) W • fam.vec L k = (fam.space L).starProjection W := by
    rw [← hb]
    exact Finset.sum_congr rfl fun k _ => by rw [ContinuousLinearMap.comp_apply, h1 k]; rfl
  rw [h3, CriticalFamily.off, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]

/-- What the local test fields see of a field in the window. `a` are the amplitudes and `d` is the size of the rest. -/
structure Sees (LT : LocalTests F fam L) (c : fam.KK → WinPair F.domain L →L[ℂ] ℂ) (C : ℝ) : Prop where
  norm_le : ∀ W, ‖W‖ ≤ C * (‖fun k => c k W‖ + ‖fam.off L W‖)
  momentum : ∀ W : WinPair F.domain L, |(pairTest F.domain LT.momentum W.fst).re| ≤ C * ‖fam.off L W‖
  turning : ∀ k : fam.KK, ∀ W : WinPair F.domain L, ‖pairTest F.domain (LT.turning k) W.fst‖ ≤ C * ‖fam.off L W‖
  amplitude : ∀ k : fam.KK, ∀ W : WinPair F.domain L, ‖pairTest F.domain (LT.amplitude k) W.fst - c k W‖ ≤ C * ‖fam.off L W‖
  momentum_rate : ∀ ν, |ν - F.supViscosity| ≤ 1 → ∀ W : WinPair F.domain L,
    (linTest F ν LT.momentum W.fst W.snd + convTest F.domain LT.momentum W.fst W.fst).re ≤
      -LT.rate * ‖fun k => c k W‖ ^ 2 + C * (‖fam.off L W‖ + ‖fun k => c k W‖ * ‖fam.off L W‖ + ‖fam.off L W‖ ^ 2)
  turning_rate : ∀ k : fam.KK, ∀ ν, |ν - F.supViscosity| ≤ 1 → ∀ W : WinPair F.domain L,
    ‖linTest F ν (LT.turning k) W.fst W.snd + convTest F.domain (LT.turning k) W.fst W.fst - c k W‖ ≤
      C * (|ν - F.supViscosity| * ‖fun k => c k W‖ + ‖fun k => c k W‖ ^ 2 + ‖fam.off L W‖
        + ‖fun k => c k W‖ * ‖fam.off L W‖ + ‖fam.off L W‖ ^ 2)
  amplitude_rate : ∀ k : fam.KK, ∀ ν, |ν - F.supViscosity| ≤ 1 → ∀ W : WinPair F.domain L,
    ‖linTest F ν (LT.amplitude k) W.fst W.snd + convTest F.domain (LT.amplitude k) W.fst W.fst‖ ≤
      C * (‖fun k => c k W‖ + ‖fun k => c k W‖ ^ 2 + ‖fam.off L W‖ + ‖fun k => c k W‖ * ‖fam.off L W‖ + ‖fam.off L W‖ ^ 2)

/-! ## Arithmetic of the bounds -/

theorem arith_momentum {A T S r a d C x y : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) (hS : 0 ≤ S) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hC : A + T * (2 * S + 1) ≤ C) (hx : x ≤ A * d) (hy : y ≤ -r * a ^ 2 + T * (2 * S * a * d + d ^ 2)) :
    x + y ≤ -r * a ^ 2 + C * (d + a * d + d ^ 2) := by
  have h1 : A ≤ C := by nlinarith [mul_nonneg hT hS]
  have h2 : 2 * (T * S) ≤ C := by nlinarith
  have h3 : T ≤ C := by nlinarith [mul_nonneg hT hS]
  nlinarith [mul_le_mul_of_nonneg_right h1 hd, mul_le_mul_of_nonneg_right h2 (mul_nonneg ha hd), mul_le_mul_of_nonneg_right h3 (sq_nonneg d)]

theorem arith_turning {l B K a d δ C x y z : ℝ} (hl : 0 ≤ l) (hB : 0 ≤ B) (hK : 0 ≤ K) (ha : 0 ≤ a) (hd : 0 ≤ d) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hC : l + B + K ≤ C) (hx : x ≤ l * d) (hy : y ≤ δ * (B * (a + d))) (hz : z ≤ K * (a ^ 2 + d ^ 2)) :
    x + y + z ≤ C * (δ * a + a ^ 2 + d + a * d + d ^ 2) := by
  have h1 : l + B ≤ C := by linarith
  have h2 : B ≤ C := by linarith
  have h3 : K ≤ C := by linarith
  have h0 : 0 ≤ C := hK.trans h3
  have h4 : δ * (B * d) ≤ B * d := mul_le_of_le_one_left (mul_nonneg hB hd) hδ1
  nlinarith [mul_le_mul_of_nonneg_right h1 hd, mul_le_mul_of_nonneg_right h2 (mul_nonneg hδ ha), mul_le_mul_of_nonneg_right h3 (sq_nonneg a),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg d), mul_nonneg h0 (mul_nonneg ha hd)]

theorem arith_amplitude {B K a d C x z : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (ha : 0 ≤ a) (hd : 0 ≤ d) (hC : B + K ≤ C)
    (hx : x ≤ B * (a + d)) (hz : z ≤ K * (a ^ 2 + d ^ 2)) : x + z ≤ C * (a + a ^ 2 + d + a * d + d ^ 2) := by
  have h1 : B ≤ C := by linarith
  have h3 : K ≤ C := by linarith
  have h0 : 0 ≤ C := hK.trans h3
  nlinarith [mul_le_mul_of_nonneg_right h1 hd, mul_le_mul_of_nonneg_right h1 ha, mul_le_mul_of_nonneg_right h3 (sq_nonneg a),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg d), mul_nonneg h0 (mul_nonneg ha hd)]

/-! ## The seven bounds -/

theorem memLp_fst (W : WinPair F.domain L) : MemLp W.fst 2 (F.domain.windowMeasure L) := Lp.memLp _

theorem memLp_snd (W : WinPair F.domain L) : MemLp W.snd 2 (F.domain.windowMeasure L) := Lp.memLp _

theorem abs_le_of_near {ν ν' : ℝ} (h : |ν - ν'| ≤ 1) : |ν| ≤ |ν'| + 1 := by
  have := abs_sub_abs_le_abs_sub ν ν'
  linarith

theorem sq_norm_le_sum {ι : Type*} [Fintype ι] (a : ι → ℂ) : ‖a‖ ^ 2 ≤ ∑ k, ‖a k‖ ^ 2 := by
  have h5 : ‖a‖ ≤ √(∑ k, ‖a k‖ ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun k => ‖a k‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ k)
  calc ‖a‖ ^ 2 ≤ √(∑ k, ‖a k‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

section Bounds

variable (LT : LocalTests F fam L) {c : fam.KK → WinPair F.domain L →L[ℂ] ℂ} (hc : ∀ W, W = ∑ k, c k W • fam.vec L k + fam.off L W)

include hc

theorem sees_pair_zero {φ : Point → CVec} (hφ : IsLocalTest F.domain L φ) (h0 : ∀ k ∈ fam.KK, pairTest F.domain φ (fam.field k) = 0) :
    ∀ᶠ C : ℝ in atTop, ∀ W : WinPair F.domain L, ‖pairTest F.domain φ W.fst‖ ≤ C * ‖fam.off L W‖ := by
  obtain ⟨ℓ, hℓ⟩ := hφ.exists_pairForm
  filter_upwards [eventually_ge_atTop ‖ℓ‖] with C hC W
  rw [hℓ _ _ (memLp_fst W) (memLp_snd W), winOf_self]
  refine (norm_form_le hc ℓ (fun k' => ?_) W).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  rw [CriticalFamily.vec, ← hℓ _ _ (fam.memLp k'.2 L).1 (fam.memLp k'.2 L).2, h0 k' k'.2]

theorem sees_amplitude (k : fam.KK) : ∀ᶠ C : ℝ in atTop, ∀ W : WinPair F.domain L,
    ‖pairTest F.domain (LT.amplitude k) W.fst - c k W‖ ≤ C * ‖fam.off L W‖ := by
  classical
  obtain ⟨ℓ, hℓ⟩ := (LT.amplitude_test k k.2).exists_pairForm
  filter_upwards [eventually_ge_atTop ‖ℓ‖] with C hC W
  rw [hℓ _ _ (memLp_fst W) (memLp_snd W), winOf_self]
  refine (norm_form_sub_le hc ℓ k (fun k' => ?_) W).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  rw [CriticalFamily.vec, ← hℓ _ _ (fam.memLp k'.2 L).1 (fam.memLp k'.2 L).2, LT.amplitude_pair k k.2 k' k'.2]
  simp only [Subtype.ext_iff]

theorem sum_vec_eq (W : WinPair F.domain L) : ∃ a : ℝ × ℝ → ℂ, (∑ k : fam.KK, ‖c k W‖ ^ 2 = ∑ k ∈ fam.KK, ‖a k‖ ^ 2) ∧
    winOf F.domain L (fun p => ∑ k ∈ fam.KK, a k • fam.field k p) (fun p => ∑ k ∈ fam.KK, a k • fam.grad k p) =
      ∑ k, c k W • fam.vec L k := by
  classical
  let a : ℝ × ℝ → ℂ := fun k => if hk : k ∈ fam.KK then c ⟨k, hk⟩ W else 0
  have ha : ∀ k : fam.KK, a k = c k W := fun k => by simp [a]
  refine ⟨a, ?_, ?_⟩
  · refine Eq.trans ?_ (Finset.sum_coe_sort fam.KK fun k => ‖a k‖ ^ 2)
    exact Finset.sum_congr rfl fun k _ => by rw [ha k]
  · rw [winOf_sum _ _ _ _ (fun k hk => (fam.memLp hk L).1) fun k hk => (fam.memLp hk L).2, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun k _ => by rw [ha k]; rfl

theorem momentum_quadratic {T : WinPair F.domain L →L[ℂ] WinPair F.domain L}
    (hT : ∀ w G w' G', MemLp w 2 (F.domain.windowMeasure L) → MemLp G 2 (F.domain.windowMeasure L) →
      MemLp w' 2 (F.domain.windowMeasure L) → MemLp G' 2 (F.domain.windowMeasure L) →
        convTest F.domain LT.momentum w w' = inner ℂ (winOf F.domain L w' G') (T (winOf F.domain L w G))) (W : WinPair F.domain L) :
    (inner ℂ (∑ k, c k W • fam.vec L k) (T (∑ k, c k W • fam.vec L k))).re ≤ -LT.rate * ‖fun k => c k W‖ ^ 2 := by
  obtain ⟨a, h1, h2⟩ := sum_vec_eq hc W
  have h3 := LT.momentum_conv a
  have m1 : MemLp (fun p => ∑ k ∈ fam.KK, a k • fam.field k p) 2 (F.domain.windowMeasure L) :=
    memLp_sum_smul _ _ _ fun k hk => (fam.memLp hk L).1
  have m2 : MemLp (fun p => ∑ k ∈ fam.KK, a k • fam.grad k p) 2 (F.domain.windowMeasure L) :=
    memLp_sum_smul _ _ _ fun k hk => (fam.memLp hk L).2
  rw [hT _ _ _ _ m1 m2 m1 m2, h2, ← h1] at h3
  have h4 := sq_norm_le_sum fun k => c k W
  nlinarith [LT.rate_pos]

theorem sees_momentum_rate (hF : F.Admissible) : ∀ᶠ C : ℝ in atTop, ∀ ν, |ν - F.supViscosity| ≤ 1 → ∀ W : WinPair F.domain L,
    (linTest F ν LT.momentum W.fst W.snd + convTest F.domain LT.momentum W.fst W.fst).re ≤
      -LT.rate * ‖fun k => c k W‖ ^ 2 + C * (‖fam.off L W‖ + ‖fun k => c k W‖ * ‖fam.off L W‖ + ‖fam.off L W‖ ^ 2) := by
  obtain ⟨ℓ₀, ℓ₁, hℓ⟩ := LT.momentum_test.exists_linForm hF
  obtain ⟨T, hT⟩ := LT.momentum_test.exists_convForm
  have hv : ∀ (k : fam.KK) (ν : ℝ), ℓ₀ (fam.vec L k) - (ν : ℂ) * ℓ₁ (fam.vec L k) = 0 := fun k ν => by
    rw [CriticalFamily.vec, ← hℓ ν _ _ (fam.memLp k.2 L).1 (fam.memLp k.2 L).2, LT.momentum_lin ν k k.2]
  have h0 : ∀ k, ℓ₀ (fam.vec L k) = 0 := fun k => by simpa using hv k 0
  have h1 : ∀ k, ℓ₁ (fam.vec L k) = 0 := fun k => by simpa [h0 k] using hv k 1
  filter_upwards [eventually_ge_atTop (‖ℓ₀‖ + (|F.supViscosity| + 1) * ‖ℓ₁‖ + ‖T‖ * (2 * (∑ k, ‖fam.vec L k‖) + 1))] with C hC ν hν W
  rw [hℓ ν _ _ (memLp_fst W) (memLp_snd W), hT _ _ _ _ (memLp_fst W) (memLp_snd W) (memLp_fst W) (memLp_snd W), winOf_self, Complex.add_re]
  have b1 : (ℓ₀ W - ν * ℓ₁ W).re ≤ (‖ℓ₀‖ + (|F.supViscosity| + 1) * ‖ℓ₁‖) * ‖fam.off L W‖ := by
    refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul, mul_assoc]
    exact add_le_add (norm_form_le hc ℓ₀ h0 W) (mul_le_mul (abs_le_of_near hν) (norm_form_le hc ℓ₁ h1 W) (norm_nonneg _) (by positivity))
  exact arith_momentum (by positivity) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hC b1
    (re_quadratic_le hc T (momentum_quadratic LT hc hT) W)

theorem sees_conv {φ : Point → CVec} (hφ : IsLocalTest F.domain L φ) : ∃ K, 0 ≤ K ∧ ∀ W : WinPair F.domain L,
    ‖convTest F.domain φ W.fst W.fst‖ ≤ K * (‖fun k => c k W‖ ^ 2 + ‖fam.off L W‖ ^ 2) := by
  obtain ⟨T, hT⟩ := hφ.exists_convForm
  set M := 1 + ∑ k, ‖fam.vec L k‖ with hM
  refine ⟨‖T‖ * (2 * M ^ 2), by positivity, fun W => ?_⟩
  rw [hT _ _ _ _ (memLp_fst W) (memLp_snd W) (memLp_fst W) (memLp_snd W), winOf_self]
  refine (norm_quadratic_le T W).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_split hc W) 2
  nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg (‖fun k => c k W‖ - ‖fam.off L W‖))]

theorem sees_turning_rate (hF : F.Admissible) (k : fam.KK) : ∀ᶠ C : ℝ in atTop, ∀ ν, |ν - F.supViscosity| ≤ 1 → ∀ W : WinPair F.domain L,
    ‖linTest F ν (LT.turning k) W.fst W.snd + convTest F.domain (LT.turning k) W.fst W.fst - c k W‖ ≤
      C * (|ν - F.supViscosity| * ‖fun k => c k W‖ + ‖fun k => c k W‖ ^ 2 + ‖fam.off L W‖
        + ‖fun k => c k W‖ * ‖fam.off L W‖ + ‖fam.off L W‖ ^ 2) := by
  classical
  obtain ⟨ℓ₀, ℓ₁, hℓ⟩ := (LT.turning_test k k.2).exists_linForm hF
  obtain ⟨K, hK0, hK⟩ := sees_conv hc (LT.turning_test k k.2)
  let ℓ : WinPair F.domain L →L[ℂ] ℂ := ℓ₀ - (F.supViscosity : ℂ) • ℓ₁
  have hv : ∀ k' : fam.KK, ℓ (fam.vec L k') = if k' = k then 1 else 0 := fun k' => by
    have h1 := hℓ F.supViscosity _ _ (fam.memLp k'.2 L).1 (fam.memLp k'.2 L).2
    rw [LT.turning_lin k k.2 k' k'.2] at h1
    simp only [Subtype.ext_iff]
    exact h1.symm
  set M := 1 + ∑ k, ‖fam.vec L k‖ with hM
  filter_upwards [eventually_ge_atTop (‖ℓ‖ + ‖ℓ₁‖ * M + K)] with C hC ν hν W
  have hsplit : linTest F ν (LT.turning k) W.fst W.snd + convTest F.domain (LT.turning k) W.fst W.fst - c k W =
      (ℓ W - c k W) + (-((ν - F.supViscosity : ℝ) : ℂ) * ℓ₁ W) + convTest F.domain (LT.turning k) W.fst W.fst := by
    rw [hℓ ν _ _ (memLp_fst W) (memLp_snd W), winOf_self]
    simp only [ℓ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [hsplit]
  have b2 : ‖-((ν - F.supViscosity : ℝ) : ℂ) * ℓ₁ W‖ ≤ |ν - F.supViscosity| * (‖ℓ₁‖ * M * (‖fun k => c k W‖ + ‖fam.off L W‖)) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ℓ₁.le_opNorm W).trans (mul_le_mul_of_nonneg_left (norm_le_of_split hc W) (norm_nonneg _)))
      (abs_nonneg _)
  exact norm_add₃_le.trans (arith_turning (norm_nonneg _) (by positivity) hK0 (norm_nonneg _) (norm_nonneg _) (abs_nonneg _) hν hC
    (norm_form_sub_le hc ℓ k hv W) b2 (hK W))

theorem sees_amplitude_rate (hF : F.Admissible) (k : fam.KK) : ∀ᶠ C : ℝ in atTop, ∀ ν, |ν - F.supViscosity| ≤ 1 → ∀ W : WinPair F.domain L,
    ‖linTest F ν (LT.amplitude k) W.fst W.snd + convTest F.domain (LT.amplitude k) W.fst W.fst‖ ≤
      C * (‖fun k => c k W‖ + ‖fun k => c k W‖ ^ 2 + ‖fam.off L W‖ + ‖fun k => c k W‖ * ‖fam.off L W‖ + ‖fam.off L W‖ ^ 2) := by
  obtain ⟨ℓ₀, ℓ₁, hℓ⟩ := (LT.amplitude_test k k.2).exists_linForm hF
  obtain ⟨K, hK0, hK⟩ := sees_conv hc (LT.amplitude_test k k.2)
  set M := 1 + ∑ k, ‖fam.vec L k‖ with hM
  filter_upwards [eventually_ge_atTop ((‖ℓ₀‖ + (|F.supViscosity| + 1) * ‖ℓ₁‖) * M + K)] with C hC ν hν W
  have b1 : ‖linTest F ν (LT.amplitude k) W.fst W.snd‖ ≤
      (‖ℓ₀‖ + (|F.supViscosity| + 1) * ‖ℓ₁‖) * M * (‖fun k => c k W‖ + ‖fam.off L W‖) := by
    rw [hℓ ν _ _ (memLp_fst W) (memLp_snd W), winOf_self, mul_assoc]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul, mul_assoc]
    have h1 := (ℓ₀.le_opNorm W).trans (mul_le_mul_of_nonneg_left (norm_le_of_split hc W) (norm_nonneg _))
    have h2 := (ℓ₁.le_opNorm W).trans (mul_le_mul_of_nonneg_left (norm_le_of_split hc W) (norm_nonneg _))
    exact add_le_add h1 (mul_le_mul (abs_le_of_near hν) h2 (norm_nonneg _) (by positivity))
  exact (norm_add_le _ _).trans (arith_amplitude (by positivity) hK0 (norm_nonneg _) (norm_nonneg _) hC b1 (hK W))

/-- All these bounds hold with one constant. -/
theorem exists_sees (hF : F.Admissible) : ∃ C > 0, Sees LT c C := by
  have e1 : ∀ᶠ C : ℝ in atTop, ∀ W, ‖W‖ ≤ C * (‖fun k => c k W‖ + ‖fam.off L W‖) := by
    filter_upwards [eventually_ge_atTop (1 + ∑ k, ‖fam.vec L k‖)] with C hC W
    exact (norm_le_of_split hc W).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  have e2 := sees_pair_zero hc LT.momentum_test LT.momentum_pair
  have e3 : ∀ᶠ C : ℝ in atTop, ∀ k : fam.KK, ∀ W : WinPair F.domain L, ‖pairTest F.domain (LT.turning k) W.fst‖ ≤ C * ‖fam.off L W‖ :=
    Filter.eventually_all.2 fun k => sees_pair_zero hc (LT.turning_test k k.2) (LT.turning_pair k k.2)
  have e4 := Filter.eventually_all.2 fun k => sees_amplitude LT hc k
  have e5 := sees_momentum_rate LT hc hF
  have e6 := Filter.eventually_all.2 fun k => sees_turning_rate LT hc hF k
  have e7 := Filter.eventually_all.2 fun k => sees_amplitude_rate LT hc hF k
  obtain ⟨C, hC0, h1, h2, h3, h4, h5, h6, h7⟩ := ((eventually_gt_atTop (0 : ℝ)).and (e1.and (e2.and (e3.and (e4.and
    (e5.and (e6.and e7))))))).exists
  exact ⟨C, hC0, h1, fun W => (Complex.abs_re_le_norm _).trans (h2 W), h3, h4, h5, h6, h7⟩

end Bounds

end ShearStability
