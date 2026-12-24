-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Contraction
public import ShearStability.Periods.DecayStep
public import ShearStability.Abstract.Gronwall

/-!
# Theorem 5: one margin for all periods

The only condition on the critical wavevectors is (H) of the paper (`HypothesisH1`).
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {F : ShearFlow} {D : Domain} {ν : ℝ} {u : ℝ → L2Vec D} {G : ℝ → L2Mat D}

theorem energyForm_pairPath (μ : ℝ) (u : ℝ → L2Vec D) (G : ℝ → L2Mat D) (t : ℝ) : (F.withDomain D).energyForm μ (pairPath D u G t) =
    μ * ‖G t‖ ^ 2 + (F.withDomain D).production (u t) := rfl

/-- Every interval of times `t ≥ 0` contains a time from which the energy inequality holds. -/
theorem exists_goodTime (hu : (F.withDomain D).IsLerayHopf ν u G) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ s ∈ Ioo a b, ∀ t, s ≤ t → ‖u t‖ ^ 2 + 2 * ∫ r in s..t, (F.withDomain D).energyForm ν (pairPath D u G r) ≤ ‖u s‖ ^ 2 := by
  have h1 := ae_restrict_of_ae_restrict_of_subset (s := Ioo a b) (fun _ hx => lt_of_le_of_lt ha hx.1) hu.energy
  have h2 : ∀ᵐ s ∂volume.restrict (Ioo a b), s ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  have : NeBot (ae (volume.restrict (Ioo a b))) := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
    linarith
  obtain ⟨s, h3, h4⟩ := (h1.and h2).exists
  exact ⟨s, h4, h3⟩

theorem integrableOn_normSq (hu : (F.withDomain D).IsLerayHopf ν u G) (T : ℝ) : IntegrableOn (fun t => ‖u t‖ ^ 2) (Icc 0 T) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  have hum : AEStronglyMeasurable u (volume.restrict (Ioc 0 T)) := aestronglyMeasurable_of_weaklyContinuousOn hu.weakly_continuous _
  obtain ⟨B, hB⟩ := hu.bounded T
  exact (MemLp.of_bound hum B (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hB t (Ioc_subset_Icc_self ht))).integrable_norm_pow
    (by norm_num)

/-- The energy method: decay with the rate `δ/4` for all viscosities from `ν^* + δ` on. -/
theorem energy_decay (hF : F.Admissible) (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe) (hu : (F.withDomain D).IsLerayHopf ν u G)
    {δ : ℝ} (hδ : 0 < δ) (hν : F.supViscosity + δ ≤ ν) {t : ℝ} (ht : 0 ≤ t) : ‖u t‖ ^ 2 ≤ Real.exp (-(δ / 2) * t) * ‖u 0‖ ^ 2 := by
  have hlow : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), δ / 4 * ‖u r‖ ^ 2 ≤ (F.withDomain D).energyForm ν (pairPath D u G r) := by
    filter_upwards [hu.mem_V] with r hr
    have h1 : 0 ≤ (F.withDomain D).energyForm F.supViscosity (pairPath D u G r) := energyForm_sup_nonneg F hF D hD hk hr
    have h2 : ‖(pairPath D u G r).fst‖ ≤ 2 * ‖(pairPath D u G r).snd‖ := norm_fst_le D hD hr
    rw [energyForm_pairPath] at h1 ⊢
    change ‖u r‖ ≤ 2 * ‖G r‖ at h2
    have h3 : ‖u r‖ ^ 2 ≤ 4 * ‖G r‖ ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by ring)
    nlinarith [mul_le_mul_of_nonneg_right hν (sq_nonneg ‖G r‖)]
  have hstep : ∀ s, 0 ≤ s → ∀ t, s ≤ t → ‖u t‖ ^ 2 + 2 * ∫ r in s..t, (F.withDomain D).energyForm ν (pairPath D u G r) ≤ ‖u s‖ ^ 2 →
      ‖u t‖ ^ 2 + δ / 2 * ∫ r in s..t, ‖u r‖ ^ 2 ≤ ‖u s‖ ^ 2 + 0 * (t - s) := by
    intro s hs t hst h
    have i1 : IntervalIntegrable (fun r => ‖u r‖ ^ 2) volume s t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hst).2 ((integrableOn_normSq hu t).mono_set (Icc_subset_Icc_left hs))
    have i2 : IntervalIntegrable (fun r => (F.withDomain D).energyForm ν (pairPath D u G r)) volume s t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 ((integrableOn_energyForm hF hD hk ν hu t).mono_set (Ioc_subset_Ioc_left hs))
    have h1 : ∫ r in s..t, δ / 4 * ‖u r‖ ^ 2 ≤ ∫ r in s..t, (F.withDomain D).energyForm ν (pairPath D u G r) := by
      refine intervalIntegral.integral_mono_ae_restrict hst (i1.const_mul _) i2 ?_
      rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))]
      exact ae_restrict_of_ae_restrict_of_subset (fun r hr => lt_of_le_of_lt hs hr.1) hlow
    rw [intervalIntegral.integral_const_mul] at h1
    linarith
  have h := Abstract.gronwall_jump (f := fun t => ‖u t‖ ^ 2) (t₀ := 0) (κ := δ / 2) (b := 0) (by positivity) (integrableOn_normSq hu)
    (fun t ht => hstep 0 le_rfl t ht (hu.energy_initial t ht))
    (by
      filter_upwards [hu.energy, ae_restrict_mem measurableSet_Ioi] with s hs hmem t hst
      exact hstep s (le_of_lt hmem) t hst (hs t hst)) t ht
  simpa [mul_comm] using h

theorem le_four_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ≤ a * b) : c ≤ 4 * a * b := by
  nlinarith [mul_nonneg ha hb]

theorem norm_le_of_sq {x y r t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ 4 * Real.exp (-2 * r * t) * y ^ 2) :
    x ≤ 2 * Real.exp (-r * t) * y := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : Real.exp (-2 * r * t) = Real.exp (-r * t) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1] at h
  calc x ^ 2 ≤ _ := h
    _ = _ := by ring

/-- **Theorem 5**. There are a margin and a rate for all periods, and also for the infinite channel and pipe. -/
theorem thm_periods_proof (F : ShearFlow) (hF : F.Admissible) (hwall : F.ShearAtWall) (htilt : F.TiltNonzero) (h₁ : F.HypothesisH1) :
    ∃ δ > 0, ∃ rate > 0, ∀ D : Domain, D.PosPeriods → (D.IsPipe ↔ F.domain.IsPipe) →
      (∀ R, 0 < R → R ≤ F.leastEnergyLimit + δ → ∀ u G, (F.withDomain D).IsLerayHopf (1 / R) u G →
        ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * Real.exp (-rate * t) * ‖u 0‖) ∧
      ((F.leastEnergyLimit + δ : ℝ) : EReal) ≤ (F.withDomain D).globalLimit := by
  obtain ⟨fam⟩ := exists_criticalFamily F hF h₁
  obtain ⟨θ, hθ, δ, hδ, hδν, hcontr⟩ := exists_contraction hF hwall htilt fam
  obtain ⟨rate₁, hrate₁, hdecay⟩ := Periods.exists_rate hθ
  have hpos := supViscosity_pos F hF
  set ν₀ := F.supViscosity with hν₀
  have hgap : 0 < ν₀ - δ := by linarith
  have hmargin : 0 < 1 / (ν₀ - δ) - 1 / ν₀ := sub_pos.2 (one_div_lt_one_div_of_lt hgap (by linarith))
  refine ⟨1 / (ν₀ - δ) - 1 / ν₀, hmargin, min rate₁ (δ / 4), by positivity, fun D hD hk => ?_⟩
  have hsum : F.leastEnergyLimit + (1 / (ν₀ - δ) - 1 / ν₀) = 1 / (ν₀ - δ) := by rw [ShearFlow.leastEnergyLimit, ← hν₀]; ring
  have hmain : ∀ R, 0 < R → R ≤ F.leastEnergyLimit + (1 / (ν₀ - δ) - 1 / ν₀) → ∀ u G, (F.withDomain D).IsLerayHopf (1 / R) u G →
      ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * Real.exp (-(min rate₁ (δ / 4)) * t) * ‖u 0‖ := by
    intro R hR hRle u G hu t ht
    rw [hsum] at hRle
    have hν1 : ν₀ - δ ≤ 1 / R := by
      rw [le_div_iff₀ hR]
      rw [le_div_iff₀ hgap] at hRle
      rwa [mul_comm]
    have hexp : ∀ r, min rate₁ (δ / 4) ≤ r → Real.exp (-r * t) ≤ Real.exp (-(min rate₁ (δ / 4)) * t) := fun r hr =>
      Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right hr ht; linarith)
    have hu0 : 0 ≤ ‖u 0‖ := norm_nonneg _
    rcases le_or_gt (1 / R) (ν₀ + δ) with h | h
    · have hν : |1 / R - ν₀| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
      have h1 := hdecay (fun t => ‖u t‖ ^ 2) (fun s => ∀ t, s ≤ t → ‖u t‖ ^ 2 + 2 * ∫ r in s..t,
        (F.withDomain D).energyForm (1 / R) (pairPath D u G r) ≤ ‖u s‖ ^ 2) (fun t => by positivity) hu.energy_initial
        (fun a b ha hab => exists_goodTime hu ha hab) (fun s hs hg => (hcontr _ hν D hD hk u G hu s hs hg).1)
        (fun s hs hg => (hcontr _ hν D hD hk u G hu s hs hg).2) t ht
      refine (norm_le_of_sq (norm_nonneg _) hu0 h1).trans ?_
      have := hexp rate₁ (min_le_left _ _)
      gcongr
    · have h1 := energy_decay hF hD hk hu hδ h.le ht
      have h2 : ‖u t‖ ^ 2 ≤ 4 * Real.exp (-2 * (δ / 4) * t) * ‖u 0‖ ^ 2 := by
        have h3 : -(δ / 2) * t = -2 * (δ / 4) * t := by ring
        rw [h3] at h1
        exact le_four_mul (Real.exp_pos _).le (sq_nonneg _) h1
      refine (norm_le_of_sq (norm_nonneg _) hu0 h2).trans ?_
      have := hexp (δ / 4) (min_le_right _ _)
      gcongr
  refine ⟨hmain, le_sSup fun R' hR' hlt => ⟨fun ε hε => ⟨ε / 2, by positivity, fun u G hu h0 t ht => ?_⟩, fun u G hu => ?_⟩⟩
  · have h1 := hmain R' hR' (EReal.coe_lt_coe_iff.1 hlt).le u G hu t ht
    have h2 : Real.exp (-(min rate₁ (δ / 4)) * t) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ min rate₁ (δ / 4) * t := mul_nonneg (by positivity) ht
      linarith)
    nlinarith [norm_nonneg (u 0), mul_le_mul_of_nonneg_right h2 (norm_nonneg (u 0))]
  · have h1 := hmain R' hR' (EReal.coe_lt_coe_iff.1 hlt).le u G hu
    have h2 : Tendsto (fun t => 2 * Real.exp (-(min rate₁ (δ / 4)) * t) * ‖u 0‖) atTop (𝓝 (2 * 0 * ‖u 0‖)) := by
      refine ((Real.tendsto_exp_atBot.comp ?_).const_mul 2).mul_const _
      exact tendsto_id.const_mul_atTop_of_neg (by have : 0 < min rate₁ (δ / 4) := by positivity
                                                  linarith)
    rw [mul_zero, zero_mul] at h2
    exact squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => h1 t ht) h2

end ShearStability
