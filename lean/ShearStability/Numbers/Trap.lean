-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.Decay

/-!
# The two steps of Theorem 6 for an energy system

(A) A shift `g` of the mean flow traps every solution in a ball around `-g`. (B) While the value of a sum of squares of test fields stays below a
threshold, a modified energy decreases.
-/

@[expose] public section

namespace ShearStability.Abstract

open MeasureTheory Set Filter Topology

namespace EnergySystem

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V] (E : EnergySystem H V)

private noncomputable def shiftedEnergy (g h : H) : ℝ :=
  (1 / 2 : ℝ) * ‖h + g‖ ^ 2

private theorem shiftedEnergy_nonneg (g h : H) :
    0 ≤ shiftedEnergy g h := by
  unfold shiftedEnergy
  positivity

private theorem shiftedEnergy_continuous (g : H) :
    Continuous (shiftedEnergy g) := by
  unfold shiftedEnergy
  exact continuous_const.mul ((continuous_id.add continuous_const).norm.pow 2)

private theorem shiftedEnergy_eq (g h : H) :
    shiftedEnergy g h =
      (1 / 2 : ℝ) * ‖h‖ ^ 2 + inner ℝ h g + (1 / 2 : ℝ) * ‖g‖ ^ 2 := by
  unfold shiftedEnergy
  rw [norm_add_sq_real]
  ring

private theorem shiftedEnergy_bound (g h : H) :
    |shiftedEnergy g h| ≤ (1 + ‖g‖ ^ 2) * (‖h‖ ^ 2 + 1) := by
  have hsum := norm_add_le h g
  have hsq : ‖h + g‖ ^ 2 ≤ (‖h‖ + ‖g‖) ^ 2 := by
    have hprod :
        0 ≤ (‖h‖ + ‖g‖ - ‖h + g‖) * (‖h‖ + ‖g‖ + ‖h + g‖) :=
      mul_nonneg (sub_nonneg.mpr hsum) (by positivity)
    nlinarith only [hprod]
  have hhalf : shiftedEnergy g h ≤ ‖h‖ ^ 2 + ‖g‖ ^ 2 := by
    dsimp only [shiftedEnergy]
    nlinarith only [hsq, sq_nonneg (‖h‖ - ‖g‖)]
  rw [abs_of_nonneg (shiftedEnergy_nonneg g h)]
  nlinarith only [hhalf, mul_nonneg (sq_nonneg ‖h‖) (sq_nonneg ‖g‖)]

private theorem shiftedEnergy_integrableOn
    {ν : ℝ} {u : ℝ → H} {w : ℝ → V} (hu : E.IsSolution ν u w)
    (g : H) {s t : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun r => shiftedEnergy g (u r)) (Icc s t) := by
  by_cases hst : s ≤ t
  · exact hu.integrable_comp_add_one
      (shiftedEnergy_continuous g) (shiftedEnergy_bound g) hs hst
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hst)]

private theorem ae_isGood
    {ν : ℝ} {u : ℝ → H} {w : ℝ → V} (hu : E.IsSolution ν u w) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), E.IsGood ν u w s := by
  have hpos : ∀ᵐ s : ℝ ∂volume.restrict (Ioi (0 : ℝ)), 0 < s :=
    ae_restrict_mem measurableSet_Ioi
  filter_upwards [hpos, hu.energy] with s hs0 hs
  exact ⟨hs0.le, hs⟩

/-- The remaining integrated estimate for the shifted energy. -/
private theorem shifted_integral_le
    {ν ℓ C : ℝ} {g : V} (hg : g ∈ E.test)
    (h : ∀ v, ℓ / 2 * ‖E.emb v + E.emb g‖ ^ 2 - C ≤
      E.energy ν v - E.lin ν v g - E.conv g (E.emb v))
    {u : ℝ → H} {w : ℝ → V} (hu : E.IsSolution ν u w)
    {s t : ℝ} (hs : E.IsGood ν u w s) (hst : s ≤ t) :
    shiftedEnergy (E.emb g) (u t) +
        ℓ * ∫ r in s..t, shiftedEnergy (E.emb g) (u r) ≤
      shiftedEnergy (E.emb g) (u s) + C * (t - s) := by
  have hiEnergy := hu.integrable_energy hs.1 hst
  have hiw := hu.integrable_w hs.1 hst
  let L : V →L[ℝ] ℝ :=
    (-ν) • (E.dir.flip g) - E.prod.flip g + E.skw.flip g
  have hL (v : V) : L v = E.lin ν v g := by
    rfl
  have hiLin' : IntervalIntegrable (fun r => L (w r)) volume s t := by
    exact ⟨L.integrable_comp hiw.1, L.integrable_comp hiw.2⟩
  have hiLin : IntervalIntegrable (fun r => E.lin ν (w r) g) volume s t := by
    simpa only [hL] using hiLin'
  obtain ⟨Cconv, hCconv⟩ := E.conv_bound g hg
  have hiConv : IntervalIntegrable (fun r => E.conv g (u r)) volume s t :=
    hu.intervalIntegrable_comp (E.conv_continuous g hg) hCconv hs.1 hst
  have hiF :
      IntervalIntegrable (fun r => shiftedEnergy (E.emb g) (u r)) volume s t := by
    constructor
    · exact
        (shiftedEnergy_integrableOn E hu (E.emb g) (s := s) (t := t) hs.1).mono_set
          Ioc_subset_Icc_self
    · simp [Ioc_eq_empty_of_le hst]
  have hEnergy := hs.2 t hst
  have hEquation := hu.equation g hg s t hs.1 hst
  have hIntegral :
      (∫ r in s..t,
        (-1 : ℝ) * E.energy ν (w r) +
          (E.lin ν (w r) g + E.conv g (u r))) ≤
        ∫ r in s..t, C - ℓ * shiftedEnergy (E.emb g) (u r) := by
    refine intervalIntegral.integral_mono_ae_restrict hst
      ((hiEnergy.const_mul (-1)).add (hiLin.add hiConv))
      (intervalIntegrable_const.sub (hiF.const_mul ℓ)) ?_
    rw [← Measure.restrict_congr_set
      (Ioc_ae_eq_Icc (μ := volume) (a := s) (b := t))]
    filter_upwards [hu.ae_lift (t := t) hs.1] with r hr
    have hb := h (w r)
    rw [hr] at hb
    dsimp only [shiftedEnergy]
    nlinarith only [hb]
  rw [intervalIntegral.integral_add (hiEnergy.const_mul (-1)) (hiLin.add hiConv),
    intervalIntegral.integral_sub intervalIntegrable_const (hiF.const_mul ℓ)] at hIntegral
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at hIntegral
  rw [← hEquation] at hIntegral
  have htF := shiftedEnergy_eq (E.emb g) (u t)
  have hsF := shiftedEnergy_eq (E.emb g) (u s)
  nlinarith only [hEnergy, hIntegral, htF, hsF]

/-- Step (A). Let `ℓ > 0` and let `g` be a test field. If the shifted energy form is bounded from below by `(ℓ/2) ‖v + g‖² - C`, then in the end `‖u + g‖² ≤ 2 C / ℓ`, up to any
`ε > 0`. -/
theorem trap_of_shift {ν ℓ C : ℝ} (hℓ : 0 < ℓ) {g : V} (hg : g ∈ E.test)
    (h : ∀ v, ℓ / 2 * ‖E.emb v + E.emb g‖ ^ 2 - C ≤ E.energy ν v - E.lin ν v g - E.conv g (E.emb v))
    {u : ℝ → H} {w : ℝ → V} (hu : E.IsSolution ν u w) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∀ t, T ≤ t → ‖u t + E.emb g‖ ^ 2 ≤ 2 * C / ℓ + ε := by
  let F : ℝ → ℝ := fun t => shiftedEnergy (E.emb g) (u t)
  have hF : ∀ T, IntegrableOn F (Icc (0 : ℝ) T) := by
    intro T
    exact shiftedEnergy_integrableOn E hu (E.emb g) (s := 0) (t := T) le_rfl
  have hzero :
      ∀ t, 0 ≤ t →
        F t + ℓ * ∫ r in (0 : ℝ)..t, F r ≤ F 0 + C * (t - 0) := by
    intro t ht
    exact shifted_integral_le E hg h hu hu.isGood_zero ht
  have hgood :
      ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∀ t, s ≤ t →
        F t + ℓ * ∫ r in s..t, F r ≤ F s + C * (t - s) := by
    filter_upwards [ae_isGood E hu] with s hs
    intro t hst
    exact shifted_integral_le E hg h hu hs hst
  have hbound :
      ∀ t, 0 ≤ t →
        F t ≤ C / ℓ + (F 0 - C / ℓ) * Real.exp (-ℓ * (t - 0)) := by
    intro t ht
    exact gronwall_jump
      (f := F) (t₀ := 0) (κ := ℓ) (b := C) hℓ hF hzero hgood t ht
  have harg :
      Tendsto (fun t : ℝ => -ℓ * (t - 0)) atTop atBot := by
    refine tendsto_atBot.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (-b / ℓ)] with t ht
    have hbt : -b ≤ t * ℓ := (div_le_iff₀ hℓ).mp ht
    nlinarith
  have hexp :
      Tendsto (fun t : ℝ => Real.exp (-ℓ * (t - 0))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg
  have hlim :
      Tendsto
        (fun t : ℝ => (F 0 - C / ℓ) * Real.exp (-ℓ * (t - 0)))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using hexp.const_mul (F 0 - C / ℓ)
  have hsmall :
      ∀ᶠ t : ℝ in atTop,
        (F 0 - C / ℓ) * Real.exp (-ℓ * (t - 0)) < ε / 2 :=
    (tendsto_order.1 hlim).2 (ε / 2) (by linarith)
  rcases eventually_atTop.1 hsmall with ⟨T, hT⟩
  refine ⟨max 0 T, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := (le_max_left 0 T).trans ht
  have htT : T ≤ t := (le_max_right 0 T).trans ht
  have htF : F t ≤ C / ℓ + ε / 2 := by
    linarith [hbound t ht0, hT t htT]
  dsimp only [F, shiftedEnergy] at htF
  calc
    ‖u t + E.emb g‖ ^ 2 ≤ 2 * (C / ℓ + ε / 2) := by
      nlinarith only [htF]
    _ = 2 * C / ℓ + ε := by ring

/-- A finite test form has a quadratic upper bound, without a sign assumption
on its coefficients. -/
private theorem testForm_val_upper_bound (Q : E.TestForm) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ h : H, Q.val h ≤ C₁ * ‖h‖ ^ 2 := by
  let C₁ : ℝ := ∑ i : Fin Q.n, |Q.coef i| * ‖E.emb (Q.field i)‖ ^ 2
  refine ⟨C₁, ?_, ?_⟩
  · dsimp only [C₁]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (abs_nonneg _) (sq_nonneg _)
  · intro h
    calc
      Q.val h =
          ∑ i : Fin Q.n, Q.coef i * inner ℝ h (E.emb (Q.field i)) ^ 2 := rfl
      _ ≤ ∑ i : Fin Q.n,
          (|Q.coef i| * ‖E.emb (Q.field i)‖ ^ 2) * ‖h‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        let a : H := E.emb (Q.field i)
        have hab : |inner ℝ h a| ≤ ‖h‖ * ‖a‖ :=
          abs_real_inner_le_norm h a
        have hprod :
            0 ≤ (‖h‖ * ‖a‖ - |inner ℝ h a|) *
              (‖h‖ * ‖a‖ + |inner ℝ h a|) :=
          mul_nonneg (sub_nonneg.mpr hab) (by positivity)
        have hsq : inner ℝ h a ^ 2 ≤ (‖h‖ * ‖a‖) ^ 2 := by
          nlinarith only [hprod, sq_abs (inner ℝ h a)]
        calc
          Q.coef i * inner ℝ h a ^ 2 ≤
              |Q.coef i| * inner ℝ h a ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
          _ ≤ |Q.coef i| * (‖h‖ * ‖a‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
          _ = (|Q.coef i| * ‖a‖ ^ 2) * ‖h‖ ^ 2 := by ring
      _ = C₁ * ‖h‖ ^ 2 := by
        dsimp only [C₁]
        rw [Finset.sum_mul]

private theorem modifiedEnergy_bounds
    (Q : E.TestForm) (hQ : ∀ h, 0 ≤ Q.val h) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ h : H,
      ‖h‖ ^ 2 ≤ ‖h‖ ^ 2 + Q.val h ∧
        ‖h‖ ^ 2 + Q.val h ≤ A * ‖h‖ ^ 2 := by
  rcases testForm_val_upper_bound E Q with ⟨C₁, hC₁, hbound⟩
  refine ⟨1 + C₁, by linarith, ?_⟩
  intro h
  constructor
  · linarith [hQ h]
  · nlinarith [hbound h]

/-- Although the solution need only be weakly continuous, its finite test-form
value is continuous. -/
private theorem testForm_val_continuousOn
    {ν : ℝ} {u : ℝ → H} {w : ℝ → V} (hu : E.IsSolution ν u w)
    (Q : E.TestForm) :
    ContinuousOn (fun t => Q.val (u t)) (Ici 0) := by
  change ContinuousOn
    (fun t => ∑ i : Fin Q.n,
      Q.coef i * inner ℝ (u t) (E.emb (Q.field i)) ^ 2)
    (Ici 0)
  apply continuousOn_finset_sum
  intro i hi
  exact continuousOn_const.mul
    ((hu.weakly_continuous (E.emb (Q.field i))).pow 2)

/-- The modified energy satisfies the integrated decay inequality on every
interval on which the test form remains below its threshold. -/
private theorem modifiedEnergy_integral_le
    {ν c q₀ A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (Q B : E.TestForm) (hQ : ∀ h, 0 ≤ Q.val h)
    (hA_bound : ∀ h : H, ‖h‖ ^ 2 + Q.val h ≤ A * ‖h‖ ^ 2)
    (hdec : ∀ v, B.val (E.emb v) ≤ q₀ →
      -2 * E.energy ν v + Q.rate ν v + Q.cubic (E.emb v) ≤
        -c * ‖E.emb v‖ ^ 2)
    {u : ℝ → H} {w : ℝ → V} (hu : E.IsSolution ν u w)
    {s t : ℝ} (hs : E.IsGood ν u w s) (hst : s ≤ t)
    (hsmall : ∀ r ∈ Icc s t, B.val (u r) ≤ q₀) :
    ‖u t‖ ^ 2 + Q.val (u t) +
        (c / A) * ∫ r in s..t, (‖u r‖ ^ 2 + Q.val (u r)) ≤
      ‖u s‖ ^ 2 + Q.val (u s) := by
  let W : H → ℝ := fun h => ‖h‖ ^ 2 + Q.val h
  have hWc : Continuous W :=
    (continuous_norm.pow 2).add Q.continuous_val
  have hW0 (h : H) : 0 ≤ W h := by
    exact add_nonneg (sq_nonneg _) (hQ h)
  have hWabs (h : H) : |W h| ≤ A * ‖h‖ ^ 2 := by
    rw [abs_of_nonneg (hW0 h)]
    exact hA_bound h
  have hiEnergy := hu.integrable_energy hs.1 hst
  have hiRate := hu.integrable_rate Q hs.1 hst
  have hiCubic := hu.integrable_cubic Q hs.1 hst
  have hiW : IntervalIntegrable (fun r => W (u r)) volume s t :=
    hu.intervalIntegrable_comp hWc hWabs hs.1 hst
  have hEnergy := hs.2 t hst
  have hChain := hu.val_sub_val Q hs.1 hst
  have hIntegral :
      (∫ r in s..t,
        -2 * E.energy ν (w r) + (Q.rate ν (w r) + Q.cubic (u r))) ≤
        ∫ r in s..t, -(c / A) * W (u r) := by
    refine intervalIntegral.integral_mono_ae_restrict hst
      ((hiEnergy.const_mul _).add (hiRate.add hiCubic))
      (hiW.const_mul _) ?_
    rw [← Measure.restrict_congr_set
      (Ioc_ae_eq_Icc (μ := volume) (a := s) (b := t))]
    filter_upwards [hu.ae_lift (t := t) hs.1,
      ae_restrict_mem measurableSet_Ioc] with r hr hrmem
    have hthreshold : B.val (E.emb (w r)) ≤ q₀ := by
      rw [hr]
      exact hsmall r ⟨hrmem.1.le, hrmem.2⟩
    have hd := hdec (w r) hthreshold
    rw [hr] at hd
    have hscale : (c / A) * W (u r) ≤ c * ‖u r‖ ^ 2 := by
      calc
        (c / A) * W (u r) ≤ (c / A) * (A * ‖u r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hA_bound (u r)) (div_pos hc hA).le
        _ = c * ‖u r‖ ^ 2 := by
          rw [← mul_assoc, div_mul_cancel₀ c hA.ne']
    nlinarith only [hd, hscale]
  rw [intervalIntegral.integral_add (hiEnergy.const_mul _) (hiRate.add hiCubic),
    ← hChain, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hIntegral
  change W (u t) + (c / A) * ∫ r in s..t, W (u r) ≤ W (u s)
  dsimp only [W] at hIntegral ⊢
  linarith

private theorem modifiedEnergy_integrableOn
    {ν A : ℝ} (Q : E.TestForm) (hQ : ∀ h, 0 ≤ Q.val h)
    (hA_bound : ∀ h : H, ‖h‖ ^ 2 + Q.val h ≤ A * ‖h‖ ^ 2)
    {u : ℝ → H} {w : ℝ → V} (hu : E.IsSolution ν u w)
    {s t : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun r => ‖u r‖ ^ 2 + Q.val (u r)) (Icc s t) := by
  by_cases hst : s ≤ t
  · refine hu.integrable_comp (C := A)
      ((continuous_norm.pow 2).add Q.continuous_val) ?_ hs hst
    intro h
    change |‖h‖ ^ 2 + Q.val h| ≤ A * ‖h‖ ^ 2
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (hQ h))]
    exact hA_bound h
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hst)]

/-- Dropping the nonnegative integral gives monotonicity on a trapped interval. -/
private theorem modifiedEnergy_le
    {ν c q₀ A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (Q B : E.TestForm) (hQ : ∀ h, 0 ≤ Q.val h)
    (hA_bound : ∀ h : H, ‖h‖ ^ 2 + Q.val h ≤ A * ‖h‖ ^ 2)
    (hdec : ∀ v, B.val (E.emb v) ≤ q₀ →
      -2 * E.energy ν v + Q.rate ν v + Q.cubic (E.emb v) ≤
        -c * ‖E.emb v‖ ^ 2)
    {u : ℝ → H} {w : ℝ → V} (hu : E.IsSolution ν u w)
    {s t : ℝ} (hs : E.IsGood ν u w s) (hst : s ≤ t)
    (hsmall : ∀ r ∈ Icc s t, B.val (u r) ≤ q₀) :
    ‖u t‖ ^ 2 + Q.val (u t) ≤ ‖u s‖ ^ 2 + Q.val (u s) := by
  have hiW :
      IntervalIntegrable (fun r => ‖u r‖ ^ 2 + Q.val (u r)) volume s t := by
    constructor
    · exact
        (modifiedEnergy_integrableOn E Q hQ hA_bound hu
          (s := s) (t := t) hs.1).mono_set Ioc_subset_Icc_self
    · simp [Ioc_eq_empty_of_le hst]
  have hIntegralNonneg :
      0 ≤ ∫ r in s..t, (‖u r‖ ^ 2 + Q.val (u r)) := by
    have hh :
        (∫ r in s..t, (0 : ℝ)) ≤
          ∫ r in s..t, (‖u r‖ ^ 2 + Q.val (u r)) := by
      refine intervalIntegral.integral_mono_ae_restrict hst
        intervalIntegrable_const hiW ?_
      exact Filter.Eventually.of_forall fun r =>
        add_nonneg (sq_nonneg _) (hQ (u r))
    simpa using hh
  have hIntegral :=
    modifiedEnergy_integral_le E hc hA Q B hQ hA_bound hdec hu hs hst hsmall
  have hTermNonneg :
      0 ≤ (c / A) * ∫ r in s..t, (‖u r‖ ^ 2 + Q.val (u r)) :=
    mul_nonneg (div_pos hc hA).le hIntegralNonneg
  linarith

/-- A continuous scalar quantity cannot first reach a barrier if every
interval below the barrier has its endpoint strictly below it. -/
private theorem continuous_barrier
    {f : ℝ → ℝ} {q : ℝ}
    (hf : ContinuousOn f (Ici 0))
    (h0 : f 0 < q)
    (hstep : ∀ t, 0 ≤ t → (∀ r ∈ Icc 0 t, f r ≤ q) → f t < q) :
    ∀ t, 0 ≤ t → f t < q := by
  intro t ht
  by_contra hnot
  have hqt : q ≤ f t := le_of_not_gt hnot
  have hft : ContinuousOn f (Icc 0 t) :=
    hf.mono (fun x hx => hx.1)
  let S : Set ℝ := Icc 0 t ∩ f ⁻¹' {q}
  have hclosed : IsClosed S := by
    exact hft.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact S :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) t)).of_isClosed_subset
      hclosed (fun r hr => hr.1)
  have hnonempty : S.Nonempty := by
    obtain ⟨r, hr, hfr⟩ :=
      intermediate_value_Icc ht hft ⟨h0.le, hqt⟩
    refine ⟨r, ?_⟩
    change r ∈ Icc 0 t ∧ f r = q
    exact ⟨hr, hfr⟩
  obtain ⟨τ, hτ⟩ := hcompact.exists_isLeast hnonempty
  have hτmem : τ ∈ Icc 0 t ∧ f τ = q := hτ.1
  have hbelow : ∀ r ∈ Icc 0 τ, f r ≤ q := by
    intro r hr
    by_contra hnotr
    have hqr : q < f r := lt_of_not_ge hnotr
    have hfr : ContinuousOn f (Icc 0 r) :=
      hf.mono (fun x hx => hx.1)
    obtain ⟨p, hp, hfp⟩ :=
      intermediate_value_Icc hr.1 hfr ⟨h0.le, hqr.le⟩
    have hpS : p ∈ S := by
      change p ∈ Icc 0 t ∧ f p = q
      exact ⟨⟨hp.1, (hp.2.trans hr.2).trans hτmem.1.2⟩, hfp⟩
    have hrτ : r = τ :=
      le_antisymm hr.2 ((hτ.2 hpS).trans hp.2)
    rw [hrτ, hτmem.2] at hqr
    exact (lt_irrefl q) hqr
  have hlt := hstep τ hτmem.1.1 hbelow
  exact (ne_of_lt hlt) hτmem.2

/-- Step (B) with a second form for the ball. Let `Q ≥ 0` and `q₀, c > 0`. If the modified energy `‖h‖² + Q` decreases at least at the rate `c ‖h‖²` as long as
`B ≤ q₀`, and every solution satisfies `B ≤ q₀` from some time on, then zero is globally stable. -/
theorem stable_of_trap_two {ν c q₀ : ℝ} (hc : 0 < c) (hq₀ : 0 < q₀) (Q B : E.TestForm) (hQ : ∀ h, 0 ≤ Q.val h)
    (hdec : ∀ v, B.val (E.emb v) ≤ q₀ → -2 * E.energy ν v + Q.rate ν v + Q.cubic (E.emb v) ≤ -c * ‖E.emb v‖ ^ 2)
    (htrap : ∀ u w, E.IsSolution ν u w → ∃ T, ∀ t, T ≤ t → B.val (u t) ≤ q₀) : E.Stable ν := by
  obtain ⟨C₁, hC₁, hB⟩ := testForm_val_upper_bound E B
  obtain ⟨A, hA1, hAbounds⟩ := modifiedEnergy_bounds E Q hQ
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hAb : ∀ h : H, ‖h‖ ^ 2 + Q.val h ≤ A * ‖h‖ ^ 2 :=
    fun h => (hAbounds h).2
  let W : H → ℝ := fun h => ‖h‖ ^ 2 + Q.val h
  have hnW (h : H) : ‖h‖ ^ 2 ≤ W h :=
    (hAbounds h).1
  have hBW (h : H) : B.val h ≤ (C₁ + 1) * W h :=
    (hB h).trans (by nlinarith [hnW h, sq_nonneg ‖h‖])
  have hC₁' : 0 < C₁ + 1 := by linarith
  constructor
  · intro ε hε
    let δ : ℝ := min 1 (min (q₀ / (C₁ + 1) / A) (ε ^ 2 / A))
    have hδ : 0 < δ := by
      exact lt_min zero_lt_one
        (lt_min (div_pos (div_pos hq₀ hC₁') hA) (div_pos (sq_pos_of_pos hε) hA))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδq : δ ≤ q₀ / (C₁ + 1) / A := by
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hδε : δ ≤ ε ^ 2 / A := by
      exact (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ, hδ, ?_⟩
    intro u w hu hinit
    have hn1 : ‖u 0‖ < 1 := hinit.trans_le hδ1
    have hnsq : ‖u 0‖ ^ 2 ≤ ‖u 0‖ := by
      nlinarith only [hn1, norm_nonneg (u 0)]
    have hnq : ‖u 0‖ ^ 2 < q₀ / (C₁ + 1) / A :=
      hnsq.trans_lt (hinit.trans_le hδq)
    have hnε : ‖u 0‖ ^ 2 < ε ^ 2 / A :=
      hnsq.trans_lt (hinit.trans_le hδε)
    have hWq : W (u 0) < q₀ / (C₁ + 1) := by
      have hh : ‖u 0‖ ^ 2 * A < q₀ / (C₁ + 1) := (lt_div_iff₀ hA).mp hnq
      have hb := hAb (u 0)
      dsimp only [W]
      nlinarith only [hh, hb]
    have hWε : W (u 0) < ε ^ 2 := by
      have hh : ‖u 0‖ ^ 2 * A < ε ^ 2 := (lt_div_iff₀ hA).mp hnε
      have hb := hAb (u 0)
      dsimp only [W]
      nlinarith only [hh, hb]
    have hBq : ∀ h, W h < q₀ / (C₁ + 1) → B.val h < q₀ := fun h hh => (hBW h).trans_lt (by
      rw [lt_div_iff₀ hC₁'] at hh; linarith)
    have hsmall : ∀ t, 0 ≤ t → B.val (u t) < q₀ := by
      refine continuous_barrier
        (testForm_val_continuousOn E hu B)
        (hBq _ hWq) ?_
      intro t ht hinterval
      have hle : W (u t) ≤ W (u 0) :=
        modifiedEnergy_le E hc hA Q B hQ hAb hdec hu
          hu.isGood_zero ht hinterval
      exact hBq _ (hle.trans_lt hWq)
    intro t ht
    have hle : W (u t) ≤ W (u 0) :=
      modifiedEnergy_le E hc hA Q B hQ hAb hdec hu
        hu.isGood_zero ht (fun r hr => (hsmall r hr.1).le)
    have hlt : ‖u t‖ ^ 2 < ε ^ 2 :=
      (hnW (u t)).trans_lt (hle.trans_lt hWε)
    nlinarith only [hlt, hε, norm_nonneg (u t)]
  · intro u w hu
    obtain ⟨T, hT⟩ := htrap u w hu
    obtain ⟨s, hsInterval, hsGood⟩ :=
      hu.exists_good (a := max T 0) (b := max T 0 + 1)
        (le_max_right T 0) (by linarith)
    have hTs : T ≤ s :=
      (le_max_left T 0).trans hsInterval.1.le
    let κ : ℝ := c / A
    have hκ : 0 < κ := div_pos hc hA
    have hf :
        ∀ R, IntegrableOn (fun r => W (u r)) (Icc s R) := by
      intro R
      exact modifiedEnergy_integrableOn E Q hQ hAb hu
        (s := s) (t := R) hsGood.1
    have hzero :
        ∀ t, s ≤ t →
          W (u t) + κ * ∫ r in s..t, W (u r) ≤
            W (u s) + (0 : ℝ) * (t - s) := by
      intro t hst
      have hi := modifiedEnergy_integral_le E hc hA Q B hQ hAb hdec hu
        hsGood hst (fun r hr => hT r (hTs.trans hr.1))
      simpa only [zero_mul, add_zero] using hi
    have hGoodAfter :
        ∀ᵐ r ∂volume.restrict (Ioi s), E.IsGood ν u w r := by
      have hg := ae_isGood E hu
      rw [ae_restrict_iff' measurableSet_Ioi] at hg ⊢
      filter_upwards [hg] with r hr
      intro hrs
      exact hr (lt_of_le_of_lt hsGood.1 hrs)
    have hgood :
        ∀ᵐ r ∂volume.restrict (Ioi s), ∀ t, r ≤ t →
          W (u t) + κ * ∫ q in r..t, W (u q) ≤
            W (u r) + (0 : ℝ) * (t - r) := by
      filter_upwards [hGoodAfter, ae_restrict_mem measurableSet_Ioi]
        with r hr hrs
      intro t hrt
      have hi := modifiedEnergy_integral_le E hc hA Q B hQ hAb hdec hu
        hr hrt (fun q hq => hT q (hTs.trans (hrs.le.trans hq.1)))
      simpa only [zero_mul, add_zero] using hi
    have hbound (t : ℝ) (hst : s ≤ t) :
        W (u t) ≤ W (u s) * Real.exp (-κ * (t - s)) := by
      have hb := gronwall_jump
        (f := fun r => W (u r)) (t₀ := s) (κ := κ) (b := 0)
        hκ hf hzero hgood t hst
      simpa only [zero_div, sub_zero, zero_add] using hb
    have harg :
        Tendsto (fun t : ℝ => -κ * (t - s)) atTop atBot := by
      refine tendsto_atBot.2 ?_
      intro b
      filter_upwards [eventually_ge_atTop (s + -b / κ)] with t ht
      have ht' : -b / κ ≤ t - s := by
        linarith only [ht]
      have hb : -b ≤ (t - s) * κ := (div_le_iff₀ hκ).mp ht'
      nlinarith only [hb]
    have hexp :
        Tendsto (fun t : ℝ => Real.exp (-κ * (t - s))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg
    have hlim :
        Tendsto (fun t : ℝ => W (u s) * Real.exp (-κ * (t - s)))
          atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp.const_mul (W (u s))
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    have hsmall :
        ∀ᶠ t : ℝ in atTop,
          W (u s) * Real.exp (-κ * (t - s)) < ε ^ 2 :=
      (tendsto_order.1 hlim).2 (ε ^ 2) (sq_pos_of_pos hε)
    obtain ⟨R, hR⟩ := eventually_atTop.1 hsmall
    refine ⟨max s R, ?_⟩
    intro t ht
    have hst : s ≤ t := (le_max_left s R).trans ht
    have hRt : R ≤ t := (le_max_right s R).trans ht
    have hlt : ‖u t‖ ^ 2 < ε ^ 2 :=
      (hnW (u t)).trans_lt ((hbound t hst).trans_lt (hR t hRt))
    have hn : ‖u t‖ < ε := by
      nlinarith only [hlt, hε, norm_nonneg (u t)]
    simpa only [dist_zero_right] using hn

/-- Step (B). Let `Q ≥ 0` and `q₀, c > 0`. If the modified energy decreases at least at the rate `c ‖h‖²` as long as `Q ≤ q₀`, and every solution
satisfies `Q ≤ q₀` from some time on, then zero is globally stable. -/
theorem stable_of_trap {ν c q₀ : ℝ} (hc : 0 < c) (hq₀ : 0 < q₀) (Q : E.TestForm) (hQ : ∀ h, 0 ≤ Q.val h)
    (hdec : ∀ v, Q.val (E.emb v) ≤ q₀ → -2 * E.energy ν v + Q.rate ν v + Q.cubic (E.emb v) ≤ -c * ‖E.emb v‖ ^ 2)
    (htrap : ∀ u w, E.IsSolution ν u w → ∃ T, ∀ t, T ≤ t → Q.val (u t) ≤ q₀) : E.Stable ν := E.stable_of_trap_two hc hq₀ Q Q hQ hdec htrap

end EnergySystem

end ShearStability.Abstract
