-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.GlobalLoss

/-!
# The energy is reduced by a fixed factor in every unit of time
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

namespace Periods

/-- The scalar part: `E` is the energy, `g` the energy form at the viscosity of the solution, `g'` the energy form at `ν^*`. -/
theorem contraction_scalar {E g g' : ℝ → ℝ} {s κ σ α M : ℝ} (hE0 : ∀ t, 0 ≤ E t) (hEb : ∃ B, ∀ t ∈ Icc s (s + 2), E t ≤ B)
    (hE : IntegrableOn E (Icc s (s + 2))) (hg : IntegrableOn g (Icc s (s + 2))) (hg' : IntegrableOn g' (Icc s (s + 2)))
    (h1 : ∀ᵐ r ∂volume.restrict (Icc s (s + 2)), -κ * E r ≤ g r)
    (h2 : ∀ᵐ r ∂volume.restrict (Icc s (s + 2)), g' r ≤ 2 * g r + 2 * κ * E r)
    (good : ∀ t, s ≤ t → E t + 2 * ∫ r in s..t, g r ≤ E s)
    (hae : ∀ᵐ r ∂volume.restrict (Icc s (s + 2)), ∀ t, r ≤ t → E t + 2 * ∫ q in r..t, g q ≤ E r)
    (hloss : ∫ t in Icc (s + 1 / 4) (s + 3 / 4), E t ≤ ∫ t in Icc s (s + 1), (α * E t + M * g' t))
    (hκ : 0 ≤ κ) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 4) (hκσ : 16 * κ ≤ σ) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 16) (hM : 0 ≤ M) (hMσ : M * σ ≤ 1 / 16) :
    (∀ t ∈ Icc s (s + 2), E t ≤ 2 * E s) ∧ ∀ t ∈ Icc (s + 1) (s + 2), E t ≤ (1 - σ / 2) * E s := by
  have hint : ∀ {f : ℝ → ℝ}, IntegrableOn f (Icc s (s + 2)) → ∀ a b, s ≤ a → a ≤ b → b ≤ s + 2 → IntervalIntegrable f volume a b :=
    fun hf a b ha hab hb => (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (hf.mono_set (Icc_subset_Icc ha hb))
  have hres : ∀ {p : ℝ → Prop} (a b : ℝ), s ≤ a → b ≤ s + 2 → (∀ᵐ r ∂volume.restrict (Icc s (s + 2)), p r) → ∀ᵐ r ∂volume.restrict (Icc a b), p r :=
    fun a b ha hb h => ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) h
  -- lower bound of the integrals of `g`
  have hlow : ∀ S, (∀ t ∈ Icc s (s + 2), E t ≤ S) → ∀ a b, s ≤ a → a ≤ b → b ≤ s + 2 → -(κ * (S * (b - a))) ≤ ∫ r in a..b, g r := by
    intro S hS a b ha hab hb
    have h3 : ∫ r in a..b, -κ * S ≤ ∫ r in a..b, g r := by
      refine intervalIntegral.integral_mono_ae_restrict hab (by simp) (hint hg a b ha hab hb) ?_
      filter_upwards [hres a b ha hb h1, ae_restrict_mem measurableSet_Icc] with r hr hmem
      have := hS r ⟨ha.trans hmem.1, hmem.2.trans hb⟩
      nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at h3
    nlinarith
  -- growth
  have hgrow : ∀ t ∈ Icc s (s + 2), E t ≤ 2 * E s := by
    obtain ⟨B, hB⟩ := hEb
    set S := sSup (E '' Icc s (s + 2)) with hS
    have hbdd : BddAbove (E '' Icc s (s + 2)) := ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hB t ht⟩
    have hmem : ∀ t ∈ Icc s (s + 2), E t ≤ S := fun t ht => le_csSup hbdd ⟨t, ht, rfl⟩
    have hs : s ∈ Icc s (s + 2) := ⟨le_rfl, by linarith⟩
    have hS0 : 0 ≤ S := (hE0 s).trans (hmem s hs)
    have hle : S ≤ E s + 4 * κ * S := by
      refine csSup_le ⟨_, s, hs, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have h3 := good t ht.1
      have h4 := hlow S hmem s t le_rfl ht.1 ht.2
      have h5 : κ * (S * (t - s)) ≤ κ * (S * 2) := by
        have := ht.2
        gcongr
        linarith
      nlinarith
    intro t ht
    have h6 : 4 * κ * S ≤ S / 2 := by nlinarith
    linarith [hmem t ht]
  refine ⟨hgrow, fun t ht => ?_⟩
  by_contra hcon
  push Not at hcon
  set e := E s with he
  have he0 : 0 ≤ e := hE0 s
  have hts : t ∈ Icc s (s + 2) := ⟨by linarith [ht.1], ht.2⟩
  have hepos : 0 < e := by
    rcases he0.eq_or_lt with h | h
    · have := hgrow t hts
      rw [← h] at this hcon
      linarith
    · exact h
  -- the energy form during the unit of time
  have i1 := good t hts.1
  have i2 := hlow (2 * e) hgrow (s + 1) t (by linarith) ht.1 ht.2
  have i3 : ∫ r in s..t, g r = (∫ r in s..(s + 1), g r) + ∫ r in (s + 1)..t, g r :=
    (intervalIntegral.integral_add_adjacent_intervals (hint hg s (s + 1) le_rfl (by linarith) (by linarith))
      (hint hg (s + 1) t (by linarith) ht.1 ht.2)).symm
  have i4 : κ * (2 * e * (t - (s + 1))) ≤ κ * (2 * e) := by
    have : 2 * e * (t - (s + 1)) ≤ 2 * e := by nlinarith [ht.2]
    exact mul_le_mul_of_nonneg_left this hκ
  have i5 : ∫ r in s..(s + 1), g r ≤ σ / 4 * e + 2 * κ * e := by nlinarith
  have hIE : ∫ r in s..(s + 1), E r ≤ 2 * e := by
    have h3 : ∫ r in s..(s + 1), E r ≤ ∫ _r in s..(s + 1), 2 * e :=
      intervalIntegral.integral_mono_on (by linarith) (hint hE s (s + 1) le_rfl (by linarith) (by linarith)) (by simp)
        fun r hr => hgrow r ⟨hr.1, by linarith [hr.2]⟩
    simpa using h3
  have hIg' : ∫ r in s..(s + 1), g' r ≤ σ * e := by
    have h3 : ∫ r in s..(s + 1), g' r ≤ ∫ r in s..(s + 1), (2 * g r + 2 * κ * E r) := by
      refine intervalIntegral.integral_mono_ae_restrict (by linarith) (hint hg' s (s + 1) le_rfl (by linarith) (by linarith))
        (((hint hg s (s + 1) le_rfl (by linarith) (by linarith)).const_mul _).add
          ((hint hE s (s + 1) le_rfl (by linarith) (by linarith)).const_mul _)) (hres s (s + 1) le_rfl (by linarith) h2)
    rw [intervalIntegral.integral_add ((hint hg s (s + 1) le_rfl (by linarith) (by linarith)).const_mul _)
      ((hint hE s (s + 1) le_rfl (by linarith) (by linarith)).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h3
    have h4 : 2 * κ * ∫ r in s..(s + 1), E r ≤ 2 * κ * (2 * e) := mul_le_mul_of_nonneg_left hIE (by positivity)
    nlinarith
  -- the energy in the middle is large
  have hmid : 3 / 8 * e ≤ ∫ r in Icc (s + 1 / 4) (s + 3 / 4), E r := by
    have h3 : ∫ _r in Icc (s + 1 / 4) (s + 3 / 4), 3 / 4 * e ≤ ∫ r in Icc (s + 1 / 4) (s + 3 / 4), E r := by
      refine setIntegral_mono_ae_restrict (integrable_const _) (hE.mono_set (Icc_subset_Icc (by linarith) (by linarith))) ?_
      filter_upwards [hres (s + 1 / 4) (s + 3 / 4) (by linarith) (by linarith) hae, ae_restrict_mem measurableSet_Icc] with r hr hmem
      have hrt : r ≤ t := by linarith [hmem.2, ht.1]
      have h4 := hr t hrt
      have h5 := hlow (2 * e) hgrow r t (by linarith [hmem.1]) hrt ht.2
      have h6 : κ * (2 * e * (t - r)) ≤ κ * (4 * e) := by
        have : 2 * e * (t - r) ≤ 4 * e := by nlinarith [ht.2, hmem.1]
        exact mul_le_mul_of_nonneg_left this hκ
      nlinarith
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h3
    linarith
  have hfin : ∫ t in Icc s (s + 1), (α * E t + M * g' t) ≤ 3 / 16 * e := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_add ((hint hE s (s + 1) le_rfl (by linarith) (by linarith)).const_mul _)
        ((hint hg' s (s + 1) le_rfl (by linarith) (by linarith)).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have h3 := mul_le_mul_of_nonneg_left hIE hα0
    have h4 := mul_le_mul_of_nonneg_left hIg' hM
    nlinarith
  linarith

end Periods

variable {F : ShearFlow}

/-- **The energy is reduced by a fixed factor in every unit of time**, for all viscosities near `ν^*` and for all periods. -/
theorem exists_contraction (hF : F.Admissible) (hwall : F.ShearAtWall) (htilt : F.TiltNonzero) (fam : CriticalFamily F) :
    ∃ θ < 1, ∃ δ > 0, δ < F.supViscosity ∧ ∀ ν, |ν - F.supViscosity| ≤ δ → ∀ D : Domain, D.PosPeriods → (D.IsPipe ↔ F.domain.IsPipe) →
      ∀ (u : ℝ → L2Vec D) (G : ℝ → L2Mat D), (F.withDomain D).IsLerayHopf ν u G → ∀ s, 0 ≤ s →
        (∀ t, s ≤ t → ‖u t‖ ^ 2 + 2 * ∫ r in s..t, (F.withDomain D).energyForm ν (pairPath D u G r) ≤ ‖u s‖ ^ 2) →
          (∀ t ∈ Icc s (s + 2), ‖u t‖ ^ 2 ≤ 2 * ‖u s‖ ^ 2) ∧ ∀ t ∈ Icc (s + 1) (s + 2), ‖u t‖ ^ 2 ≤ θ * ‖u s‖ ^ 2 := by
  obtain ⟨L, hL, ⟨LT⟩⟩ := exists_localTests F hF hwall htilt fam
  obtain ⟨δ₀, hδ₀, hglob⟩ := global_loss hF hL LT
  obtain ⟨C, hC, hprod⟩ := exists_production_bound hF
  set ν₀ := F.supViscosity with hν₀
  have hpos : 0 < ν₀ := supViscosity_pos F hF
  set A := 1 + C / ν₀ with hA
  have hA1 : 1 ≤ A := by have : 0 ≤ C / ν₀ := by positivity
                         linarith
  obtain ⟨M, hM, hloss⟩ := hglob (1 / (16 * A)) (by positivity)
  set M' := M + 1 / (16 * A) / ν₀ with hM'
  have hM'0 : 0 < M' := by positivity
  set σ := min (1 / 4) (1 / (16 * M')) with hσ
  have hσ0 : 0 < σ := by positivity
  refine ⟨1 - σ / 2, by linarith, min δ₀ (min (ν₀ / 2) (ν₀ * σ / (16 * (C + 1)))), by positivity, ?_, ?_⟩
  · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  intro ν hν D hD hk u G hu s hs good
  have hν1 : |ν - ν₀| ≤ δ₀ := hν.trans (min_le_left _ _)
  have hν2 : |ν - ν₀| ≤ ν₀ / 2 := hν.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hν3 : |ν - ν₀| ≤ ν₀ * σ / (16 * (C + 1)) := hν.trans ((min_le_right _ _).trans (min_le_right _ _))
  set d := |ν - ν₀| with hd
  have hd0 : 0 ≤ d := abs_nonneg _
  set κ := d * C / ν₀ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκσ : 16 * κ ≤ σ := by
    rw [le_div_iff₀ (by positivity)] at hν3
    rw [hκ, ← mul_div_assoc, div_le_iff₀ hpos]
    nlinarith
  -- the pointwise relations at almost every time
  have hsq : ∀ t, ‖pairPath D u G t‖ ^ 2 = ‖u t‖ ^ 2 + ‖G t‖ ^ 2 := fun t => WithLp.prod_norm_sq_eq_of_L2 _
  have hform : ∀ (μ : ℝ) t, (F.withDomain D).energyForm μ (pairPath D u G t) = μ * ‖G t‖ ^ 2 + (F.withDomain D).production (u t) := fun μ t => rfl
  have hbasic : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ (F.withDomain D).energyForm ν₀ (pairPath D u G t) := by
    filter_upwards [hu.mem_V] with t ht
    exact energyForm_sup_nonneg F hF D hD hk ht
  have hrel : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      -κ * ‖u t‖ ^ 2 ≤ (F.withDomain D).energyForm ν (pairPath D u G t) ∧
      (F.withDomain D).energyForm ν₀ (pairPath D u G t) ≤ 2 * (F.withDomain D).energyForm ν (pairPath D u G t) + 2 * κ * ‖u t‖ ^ 2 ∧
      ‖pairPath D u G t‖ ^ 2 ≤ A * ‖u t‖ ^ 2 + 1 / ν₀ * (F.withDomain D).energyForm ν₀ (pairPath D u G t) := by
    filter_upwards [hbasic] with t ht
    have h1 := hprod D hD hk (u t)
    rw [hsq, hform, hform] at *
    set X := ‖G t‖ ^ 2
    set E := ‖u t‖ ^ 2
    set p := (F.withDomain D).production (u t)
    have hX : 0 ≤ X := by positivity
    have hE : 0 ≤ E := by positivity
    have h2 : -(C * E) ≤ p := (abs_le.1 h1).1
    have h3 : ν₀ * X ≤ (ν₀ * X + p) + C * E := by linarith
    have h4 : X ≤ ((ν₀ * X + p) + C * E) / ν₀ := by rw [le_div_iff₀ hpos]; linarith
    have h5 : -(d * X) ≤ (ν - ν₀) * X := by nlinarith [neg_abs_le (ν - ν₀)]
    have h6 : d * X ≤ (ν₀ * X + p) / 2 + κ * E := by
      have h7 : d * X ≤ d * (((ν₀ * X + p) + C * E) / ν₀) := mul_le_mul_of_nonneg_left h4 hd0
      have h8 : d * (((ν₀ * X + p) + C * E) / ν₀) = d / ν₀ * (ν₀ * X + p) + κ * E := by rw [hκ]; field_simp
      have h9 : d / ν₀ ≤ 1 / 2 := by rw [div_le_iff₀ hpos]; linarith
      nlinarith [mul_le_mul_of_nonneg_right h9 ht]
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    have h10 : ((ν₀ * X + p) + C * E) / ν₀ = 1 / ν₀ * (ν₀ * X + p) + C / ν₀ * E := by field_simp
    rw [hA]
    nlinarith
  have hres : ∀ {q : ℝ → Prop}, (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), q t) → ∀ᵐ t ∂volume.restrict (Icc s (s + 2)), q t := fun h => by
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_of_ae_restrict_of_subset (fun r hr => lt_of_le_of_lt hs hr.1) h
  have hIcc : ∀ {g : ℝ → ℝ}, IntegrableOn g (Ioc 0 (s + 2)) → IntegrableOn g (Icc s (s + 2)) := fun hg => by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hg.mono_set (Ioc_subset_Ioc_left hs)
  have hum : AEStronglyMeasurable u (volume.restrict (Ioc 0 (s + 2))) := aestronglyMeasurable_of_weaklyContinuousOn hu.weakly_continuous _
  obtain ⟨B, hB⟩ := hu.bounded (s + 2)
  have hE : IntegrableOn (fun t => ‖u t‖ ^ 2) (Icc s (s + 2)) := hIcc
    ((MemLp.of_bound hum B (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hB t (Ioc_subset_Icc_self ht))).integrable_norm_pow (by norm_num))
  have hg := hIcc (integrableOn_energyForm hF hD hk ν hu (s + 2))
  have hg' := hIcc (integrableOn_energyForm hF hD hk ν₀ hu (s + 2))
  have hW : IntegrableOn (fun t => ‖pairPath D u G t‖ ^ 2) (Icc s (s + 2)) := hIcc ((memLp_pairPath hu (s + 2)).integrable_norm_pow (by norm_num))
  have hsub1 : Icc (s + 1 / 4) (s + 3 / 4) ⊆ Icc s (s + 2) := Icc_subset_Icc (by linarith) (by linarith)
  have hsub2 : Icc s (s + 1) ⊆ Icc s (s + 2) := Icc_subset_Icc le_rfl (by linarith)
  refine Periods.contraction_scalar (E := fun t => ‖u t‖ ^ 2) (g := fun t => (F.withDomain D).energyForm ν (pairPath D u G t))
    (g' := fun t => (F.withDomain D).energyForm ν₀ (pairPath D u G t)) (κ := κ) (σ := σ) (α := 1 / 16) (M := M') (fun t => by positivity)
    ⟨B ^ 2, fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hB t ⟨hs.trans ht.1, ht.2⟩) 2⟩ hE hg hg'
    (hres (hrel.mono fun t ht => ht.1)) (hres (hrel.mono fun t ht => ht.2.1)) good (hres hu.energy) ?_ hκ0 hσ0 (min_le_left _ _) hκσ
    (by norm_num) le_rfl hM'0.le ?_
  · refine (setIntegral_mono (hE.mono_set hsub1) (hW.mono_set hsub1) fun t => ?_).trans ((hloss ν hν1 D hD hk u G hu s hs).trans ?_)
    · change ‖u t‖ ^ 2 ≤ ‖pairPath D u G t‖ ^ 2
      rw [hsq]; nlinarith [sq_nonneg ‖G t‖]
    · refine setIntegral_mono_ae_restrict (((hW.mono_set hsub2).const_mul _).add ((hg'.mono_set hsub2).const_mul _))
        (((hE.mono_set hsub2).const_mul _).add ((hg'.mono_set hsub2).const_mul _)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub2 (hres hrel)] with t ht
      have h1 : 1 / (16 * A) * ‖pairPath D u G t‖ ^ 2 ≤ 1 / (16 * A) * (A * ‖u t‖ ^ 2 + 1 / ν₀ * (F.withDomain D).energyForm ν₀ (pairPath D u G t)) :=
        mul_le_mul_of_nonneg_left ht.2.2 (by positivity)
      have h2 : 1 / (16 * A) * (A * ‖u t‖ ^ 2 + 1 / ν₀ * (F.withDomain D).energyForm ν₀ (pairPath D u G t)) =
          1 / 16 * ‖u t‖ ^ 2 + 1 / (16 * A) / ν₀ * (F.withDomain D).energyForm ν₀ (pairPath D u G t) := by field_simp
      change 1 / (16 * A) * ‖pairPath D u G t‖ ^ 2 + M * (F.withDomain D).energyForm ν₀ (pairPath D u G t) ≤
        1 / 16 * ‖u t‖ ^ 2 + M' * (F.withDomain D).energyForm ν₀ (pairPath D u G t)
      rw [hM']
      nlinarith
  · have : σ ≤ 1 / (16 * M') := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith

end ShearStability
