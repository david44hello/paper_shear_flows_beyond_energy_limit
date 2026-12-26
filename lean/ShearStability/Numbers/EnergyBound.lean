-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.RollCutoff
public import ShearStability.Numbers.RollField

/-!
# An upper bound for the energy limit of plane Couette flow with spanwise period `1.2 π`

The roll with the profiles `F = (1 - y²)(-91/50 + 17/20 y² - 13/50 y⁴)` and `V = (1 - y²)² (1 + 3/100 y² + 1/100 y⁴)` and the
wavenumber `5/3` has the quotient `68496900480/1420037021297 > 1/20.7315`. It does not vanish near the walls. With a cut-off in a
thin layer the quotient is still larger than `1/20.7315`.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology Roll
open scoped ContDiff

namespace CouetteRoll

/-! ## The profiles -/

/-- `F = (1 - y²) Q`. -/
noncomputable def Q (y : ℝ) : ℝ := -91 / 50 + 17 / 20 * y ^ 2 - 13 / 50 * y ^ 4

/-- The derivative of `F`. -/
noncomputable def F₁ (y : ℝ) : ℝ := -2 * y * Q y + (1 - y ^ 2) * (17 / 10 * y - 26 / 25 * y ^ 3)

/-- `V = (1 - y²)² P`. -/
noncomputable def P (y : ℝ) : ℝ := 1 + 3 / 100 * y ^ 2 + 1 / 100 * y ^ 4

/-- The derivative of `P`. -/
noncomputable def P₁ (y : ℝ) : ℝ := 3 / 50 * y + 1 / 25 * y ^ 3

/-- The derivative of `V` is `(1 - y²) W`. -/
noncomputable def W (y : ℝ) : ℝ := -4 * y * P y + (1 - y ^ 2) * P₁ y

/-- The derivative of `W`. -/
noncomputable def W₁ (y : ℝ) : ℝ := -4 * P y - 6 * y * P₁ y + (1 - y ^ 2) * (3 / 50 + 3 / 25 * y ^ 2)

theorem hasDerivAt_wall (y : ℝ) : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * y) y :=
  ((hasDerivAt_pow 2 y).const_sub 1).congr_deriv (by norm_num)

theorem hasDerivAt_Q (y : ℝ) : HasDerivAt Q (17 / 10 * y - 26 / 25 * y ^ 3) y := by
  have h := (((hasDerivAt_pow 2 y).const_mul (17 / 20)).const_add (-91 / 50)).sub ((hasDerivAt_pow 4 y).const_mul (13 / 50))
  refine h.congr_deriv ?_
  norm_num
  ring

theorem hasDerivAt_F (y : ℝ) : HasDerivAt (fun y => (1 - y ^ 2) * Q y) (F₁ y) y :=
  (hasDerivAt_wall y).mul (hasDerivAt_Q y)

theorem hasDerivAt_P (y : ℝ) : HasDerivAt P (P₁ y) y := by
  have h := (((hasDerivAt_pow 2 y).const_mul (3 / 100)).const_add 1).add ((hasDerivAt_pow 4 y).const_mul (1 / 100))
  refine h.congr_deriv ?_
  norm_num [P₁]
  ring

theorem hasDerivAt_P₁ (y : ℝ) : HasDerivAt P₁ (3 / 50 + 3 / 25 * y ^ 2) y := by
  have h := ((hasDerivAt_id y).const_mul (3 / 50)).add ((hasDerivAt_pow 3 y).const_mul (1 / 25))
  refine h.congr_deriv ?_
  norm_num
  ring

theorem hasDerivAt_V (y : ℝ) : HasDerivAt (fun y => (1 - y ^ 2) * ((1 - y ^ 2) * P y)) ((1 - y ^ 2) * W y) y := by
  refine ((hasDerivAt_wall y).mul ((hasDerivAt_wall y).mul (hasDerivAt_P y))).congr_deriv ?_
  simp only [W, Pi.mul_apply]
  ring

theorem hasDerivAt_W (y : ℝ) : HasDerivAt W (W₁ y) y := by
  have hid : HasDerivAt (fun y : ℝ => -4 * y) (-4) y := by simpa using (hasDerivAt_id y).const_mul (-4)
  refine ((hid.mul (hasDerivAt_P y)).add ((hasDerivAt_wall y).mul (hasDerivAt_P₁ y))).congr_deriv ?_
  simp only [W₁]
  ring

/-! ## The roll with the cut-off -/

/-- The profiles as functions of `y` and of the weights `(a, b, c)` of the cut-off: `F`, `F'`, `V`, `V'`, `V''`. -/
noncomputable def cutF (q : ℝ × ℝ × ℝ × ℝ) : ℝ := (1 - q.1 ^ 2) * Q q.1 * q.2.1

@[inherit_doc cutF]
noncomputable def cutF₁ (q : ℝ × ℝ × ℝ × ℝ) : ℝ := F₁ q.1 * q.2.1 + -2 * q.1 * Q q.1 * q.2.2.1

@[inherit_doc cutF]
noncomputable def cutV (q : ℝ × ℝ × ℝ × ℝ) : ℝ := (1 - q.1 ^ 2) * ((1 - q.1 ^ 2) * P q.1) * q.2.1

@[inherit_doc cutF]
noncomputable def cutV₁ (q : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (1 - q.1 ^ 2) * W q.1 * q.2.1 + -2 * q.1 * ((1 - q.1 ^ 2) * P q.1) * q.2.2.1

@[inherit_doc cutF]
noncomputable def cutV₂ (q : ℝ × ℝ × ℝ × ℝ) : ℝ := (-2 * q.1 * W q.1 + (1 - q.1 ^ 2) * W₁ q.1) * q.2.1
  + (-4 * q.1 * W q.1 - 2 * (1 - q.1 ^ 2) * P q.1) * q.2.2.1 + 4 * q.1 ^ 2 * P q.1 * q.2.2.2

/-- The point and the weights at the thickness `δ` of the layer. -/
noncomputable def arg (δ y : ℝ) : ℝ × ℝ × ℝ × ℝ := (y, weights ((1 - y ^ 2) / δ))

theorem continuous_arg (δ : ℝ) : Continuous (arg δ) :=
  continuous_id.prodMk (continuous_weights.comp (by fun_prop))

theorem rollData {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : RollData (fun y => cutF (arg δ y)) (fun y => cutF₁ (arg δ y))
    (fun y => cutV (arg δ y)) (fun y => cutV₁ (arg δ y)) (fun y => cutV₂ (arg δ y)) where
  smooth_F := by
    have h : ContDiff ℝ ∞ fun y : ℝ => (1 - y ^ 2) * Q y := by unfold Q; fun_prop
    exact h.mul (contDiff_weights_fst δ)
  smooth_V := by
    have h : ContDiff ℝ ∞ fun y : ℝ => (1 - y ^ 2) * ((1 - y ^ 2) * P y) := by unfold P; fun_prop
    exact h.mul (contDiff_weights_fst δ)
  deriv_F y := hasDerivAt_cut (hasDerivAt_F y)
  deriv_V y := hasDerivAt_cut (Q := fun y => (1 - y ^ 2) * P y) (hasDerivAt_V y)
  deriv_V₁ y := hasDerivAt_cut_second (hasDerivAt_P y) (hasDerivAt_W y) rfl
  zero_near_walls := by
    refine ⟨1 - δ / 4, by linarith, fun y hy => ?_⟩
    have hsq : 1 - δ / 2 ≤ y ^ 2 := by
      have h := pow_le_pow_left₀ (by linarith) hy 2
      rw [sq_abs] at h
      nlinarith [sq_nonneg δ]
    have h0 := weights_fst_eq_zero hδ hsq
    constructor
    · change _ * (weights ((1 - y ^ 2) / δ)).1 = 0
      rw [h0, mul_zero]
    · change _ * (weights ((1 - y ^ 2) / δ)).1 = 0
      rw [h0, mul_zero]

/-! ## The energy balance at `R = 20.7315` -/

/-- The density of the dissipation. -/
noncomputable def dissipation (q : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  cutF₁ q ^ 2 + 2 * cutV₁ q ^ 2 + (cutV₂ q ^ 2 / (5 / 3) ^ 2 + (5 / 3) ^ 2 * (cutF q ^ 2 + cutV q ^ 2))

/-- The density of `20.7315` times the production minus the dissipation. -/
noncomputable def balance (q : ℝ × ℝ × ℝ × ℝ) : ℝ := 41463 / 2000 * -(cutF q * cutV q) - dissipation q

theorem continuous_product : Continuous fun q => cutF q * cutV q := by
  unfold cutF cutV Q P
  fun_prop

theorem continuous_dissipation : Continuous dissipation := by
  unfold dissipation cutF cutF₁ cutV cutV₁ cutV₂ F₁ W W₁ Q P P₁
  fun_prop

theorem continuous_balance : Continuous balance :=
  (continuous_const.mul continuous_product.neg).sub continuous_dissipation

/-- The coefficients of the balance of the roll without cut-off, a polynomial in `y²`. -/
noncomputable def coefficient : Fin 9 → ℝ := ![90737753 / 4500000, -10706939459 / 90000000, 32794397363 / 180000000,
  -2496220811 / 18000000, 2892988897 / 90000000, -75618519 / 10000000, -2360539 / 12000000, -6053171 / 90000000, -1 / 3600]

theorem balance_eq (y : ℝ) : balance (y, 1, 0, 0) = ∑ i, coefficient i * y ^ (2 * (i : ℕ)) := by
  simp only [balance, dissipation, cutF, cutF₁, cutV, cutV₁, cutV₂, F₁, W, W₁, Q, P, P₁, coefficient, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  simp
  ring

theorem integral_even (n : ℕ) : ∫ y in (-1 : ℝ)..1, y ^ (2 * n) = 2 / (2 * n + 1) := by
  rw [integral_pow, Odd.neg_one_pow ⟨n, rfl⟩]
  norm_num

theorem integral_balance_pos : 0 < ∫ y in (-1 : ℝ)..1, balance (y, 1, 0, 0) := by
  simp only [balance_eq]
  rw [intervalIntegral.integral_finset_sum fun i _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul, integral_even, coefficient, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

/-- With a thin layer the balance is still positive. -/
theorem exists_balance_pos : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ∫ y in (-1 : ℝ)..1, balance (arg δ y) := by
  have hlim := (tendsto_integral_weights continuous_balance).eventually_const_lt integral_balance_pos
  have hlt : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  obtain ⟨δ, h, h1, h0⟩ := (hlim.and (hlt.and self_mem_nhdsWithin)).exists
  exact ⟨δ, h0, h1, h⟩

end CouetteRoll

/-- `ν_E > 1 / 20.7315` for the spanwise period `1.2 π`. -/
theorem one_lt_criticalViscosity_couette (Lx : ℝ) (hLx : 0 < Lx) :
    1 < 41463 / 2000 * (couette Lx (1.2 * Real.pi) 0).criticalViscosity := by
  obtain ⟨δ, hδ, hδ1, hpos⟩ := CouetteRoll.exists_balance_pos
  have hLz : 0 < 1.2 * Real.pi := by positivity
  have hbound := (CouetteRoll.rollData hδ hδ1).le_criticalViscosity (q := 0) (β := 5 / 3) hLx hLz (by norm_num) (by ring)
  have hP : Continuous fun y => CouetteRoll.cutF (CouetteRoll.arg δ y) * CouetteRoll.cutV (CouetteRoll.arg δ y) :=
    CouetteRoll.continuous_product.comp (CouetteRoll.continuous_arg δ)
  have hD : Continuous fun y => CouetteRoll.dissipation (CouetteRoll.arg δ y) :=
    CouetteRoll.continuous_dissipation.comp (CouetteRoll.continuous_arg δ)
  have hsplit : ∫ y in (-1 : ℝ)..1, CouetteRoll.balance (CouetteRoll.arg δ y) =
      41463 / 2000 * -(∫ y in (-1 : ℝ)..1, CouetteRoll.cutF (CouetteRoll.arg δ y) * CouetteRoll.cutV (CouetteRoll.arg δ y))
        - ∫ y in (-1 : ℝ)..1, CouetteRoll.dissipation (CouetteRoll.arg δ y) := by
    have hP' : Continuous fun y => 41463 / 2000 *
        -(CouetteRoll.cutF (CouetteRoll.arg δ y) * CouetteRoll.cutV (CouetteRoll.arg δ y)) := continuous_const.mul hP.neg
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hP'.intervalIntegrable _ _) (hD.intervalIntegrable _ _)]
    rfl
  have hD0 : 0 ≤ ∫ y in (-1 : ℝ)..1, CouetteRoll.dissipation (CouetteRoll.arg δ y) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun y _ => ?_
    unfold CouetteRoll.dissipation
    positivity
  change _ ≤ _ * ∫ y in (-1 : ℝ)..1, CouetteRoll.dissipation (CouetteRoll.arg δ y) at hbound
  rw [hsplit] at hpos
  generalize (∫ y in (-1 : ℝ)..1, CouetteRoll.dissipation (CouetteRoll.arg δ y)) = D at *
  generalize (∫ y in (-1 : ℝ)..1, CouetteRoll.cutF (CouetteRoll.arg δ y) * CouetteRoll.cutV (CouetteRoll.arg δ y)) = N at *
  by_contra hle
  have h := mul_le_mul_of_nonneg_right (not_lt.1 hle) hD0
  linarith

/-- The energy limit of plane Couette flow with spanwise period `1.2 π` is less than `20.7315`, for every streamwise period. -/
theorem couette_energyLimit_lt (Lx : ℝ) (hLx : 0 < Lx) :
    0 < (couette Lx (1.2 * Real.pi) 0).energyLimit ∧ (couette Lx (1.2 * Real.pi) 0).energyLimit < 20.7315 := by
  have hpos : 0 < (couette Lx (1.2 * Real.pi) 0).criticalViscosity :=
    ShearFlow.criticalViscosity_pos _ (admissible_couette hLx (by positivity) 0) trivial
  refine ⟨one_div_pos.2 hpos, ?_⟩
  rw [ShearFlow.energyLimit, div_lt_iff₀ hpos]
  have h := one_lt_criticalViscosity_couette Lx hLx
  norm_num at h ⊢
  exact h

end ShearStability
