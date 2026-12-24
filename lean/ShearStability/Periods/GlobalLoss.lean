-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.LocalLoss
public import ShearStability.Periods.AllDomains
public import ShearStability.Periods.DomainForms

/-!
# The loss of energy, summed over all places
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {F : ShearFlow} {fam : CriticalFamily F} {L : ℝ} {D : Domain}

/-- The energy form along a solution is integrable. -/
theorem integrableOn_energyForm (hF : F.Admissible) (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe) {ν : ℝ} (ν' : ℝ)
    {u : ℝ → L2Vec D} {G : ℝ → L2Mat D} (hu : (F.withDomain D).IsLerayHopf ν u G) (T : ℝ) :
    IntegrableOn (fun t => (F.withDomain D).energyForm ν' (pairPath D u G t)) (Ioc 0 T) := by
  obtain ⟨S, hS0, hS⟩ := exists_production_bound hF
  have hm := memLp_pairPath hu T
  have hc : Continuous fun w : Pair D => (F.withDomain D).energyForm ν' w :=
    (continuous_const.mul ((WithLp.sndL 2 ℝ (L2Vec D) (L2Mat D)).continuous.norm.pow 2)).add
      ((continuous_production hF hD hk).comp (WithLp.fstL 2 ℝ (L2Vec D) (L2Mat D)).continuous)
  refine ((hm.integrable_norm_pow (by norm_num)).const_mul (|ν'| + S)).mono' (hc.comp_aestronglyMeasurable hm.aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  set w := pairPath D u G t
  have h1 : ‖w‖ ^ 2 = ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  have h2 := hS D hD hk w.fst
  change |ν' * ‖w.snd‖ ^ 2 + (F.withDomain D).production w.fst| ≤ (|ν'| + S) * ‖w‖ ^ 2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖w.snd‖), h1]
  nlinarith [mul_nonneg (abs_nonneg ν') (sq_nonneg ‖w.fst‖), mul_nonneg hS0 (sq_nonneg ‖w.snd‖)]

/-- **The loss of energy for all periods.** The norm of the solution in the middle of a unit of time is controlled by the energy form at `ν^*` during
this unit, up to a small multiple of the norm itself. -/
theorem global_loss (hF : F.Admissible) (hL : 0 < L) (LT : LocalTests F fam L) : ∃ δ₀ > 0, ∀ η > 0, ∃ M > 0, ∀ ν, |ν - F.supViscosity| ≤ δ₀ →
    ∀ (D : Domain), D.PosPeriods → (D.IsPipe ↔ F.domain.IsPipe) → ∀ (u : ℝ → L2Vec D) (G : ℝ → L2Mat D),
      (F.withDomain D).IsLerayHopf ν u G → ∀ s, 0 ≤ s →
        ∫ t in Icc (s + 1 / 4) (s + 3 / 4), ‖pairPath D u G t‖ ^ 2 ≤ ∫ t in Icc s (s + 1),
          (η * ‖pairPath D u G t‖ ^ 2 + M * (F.withDomain D).energyForm F.supViscosity (pairPath D u G t)) := by
  obtain ⟨K, hK, δ₀, hδ₀, hloss⟩ := local_loss (fam := fam) hF LT
  have hvol := F.domain.windowVol_pos hL
  refine ⟨δ₀, hδ₀, fun η hη => ?_⟩
  obtain ⟨M, hM, hcoer⟩ := coercive_off_critical F hF fam hL (η := η * F.domain.windowVol L / K) (by positivity)
  refine ⟨M * K / F.domain.windowVol L, by positivity, fun ν hν D hD hk u G hu s hs => ?_⟩
  set c := F.domain.windowVol L with hc
  -- a strongly measurable path in `V`
  have hpath := memLp_pathV (D := D) hu.weakly_continuous hu.bounded hu.mem_V (T := s + 1) (hu.gradient_L2 (s + 1))
  obtain ⟨w, hwm, hw⟩ := hpath.aestronglyMeasurable
  have hw' : ∀ᵐ t ∂volume.restrict (Icc s (s + 1)), pairPath D u G t = w t := by
    have h1 : ∀ᵐ t ∂volume.restrict (Ioc 0 (s + 1)), pairPath D u G t = w t := by
      filter_upwards [hw, ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hu.mem_V] with t h1 h2
      rw [← h1]
      exact (coe_pathV h2).symm
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hs) h1
  have hsub : Icc (s + 1 / 4) (s + 3 / 4) ⊆ Icc s (s + 1) := Icc_subset_Icc (by linarith) (by linarith)
  have hw'' := ae_restrict_of_ae_restrict_of_subset hsub hw'
  -- joint measurability
  have hjoint : ∀ T : WinPair F.domain L →L[ℂ] WinPair F.domain L,
      Measurable fun x : (ℝ × ℝ) × ℝ => ‖T (placeL hD hk L x.1 (w x.2 : Pair D))‖ₑ ^ 2 := fun T => by
    have h1 : StronglyMeasurable (Function.uncurry fun (h : ℝ × ℝ) (t : ℝ) => T (placeL hD hk L h (w t : Pair D))) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun t => T.continuous.comp (continuous_placeL hD hk L (w t).2))
        fun h => (T.continuous.comp ((placeL hD hk L h).continuous.comp continuous_subtype_val)).comp_stronglyMeasurable hwm
    exact h1.enorm.pow_const 2
  -- the loss at the single places, integrated over all places
  have h1 : ∀ h, ∫⁻ t in Icc (s + 1 / 4) (s + 3 / 4), ‖placeL hD hk L h (w t : Pair D)‖ₑ ^ 2 ≤
      ENNReal.ofReal K * ∫⁻ t in Icc s (s + 1), ‖fam.off L (placeL hD hk L h (w t : Pair D))‖ₑ ^ 2 := fun h => by
    refine (le_of_eq (lintegral_congr_ae ?_)).trans ((hloss ν hν D hD hk u G hu h s hs).trans (le_of_eq ?_))
    · filter_upwards [hw''] with t ht
      rw [ht]
    · congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hw'] with t ht
      rw [ht]
  have h2 : ∫⁻ t in Icc (s + 1 / 4) (s + 3 / 4), ENNReal.ofReal c * ‖(w t : Pair D)‖ₑ ^ 2 ≤
      ENNReal.ofReal K * ∫⁻ t in Icc s (s + 1), ENNReal.ofReal (η * c / K * ‖(w t : Pair D)‖ ^ 2
        + M * (F.withDomain D).energyForm F.supViscosity (w t : Pair D)) := by
    calc ∫⁻ t in Icc (s + 1 / 4) (s + 3 / 4), ENNReal.ofReal c * ‖(w t : Pair D)‖ₑ ^ 2
        = ∫⁻ t in Icc (s + 1 / 4) (s + 3 / 4), ∫⁻ h in D.places, ‖placeL hD hk L h (w t : Pair D)‖ₑ ^ 2 :=
          lintegral_congr fun t => (lintegral_placeL hD hk hL _).symm
      _ = ∫⁻ h in D.places, ∫⁻ t in Icc (s + 1 / 4) (s + 3 / 4), ‖placeL hD hk L h (w t : Pair D)‖ₑ ^ 2 :=
          lintegral_lintegral_swap ((hjoint (ContinuousLinearMap.id ℂ _)).comp measurable_swap).aemeasurable
      _ ≤ ∫⁻ h in D.places, ENNReal.ofReal K * ∫⁻ t in Icc s (s + 1), ‖fam.off L (placeL hD hk L h (w t : Pair D))‖ₑ ^ 2 :=
          lintegral_mono h1
      _ = ENNReal.ofReal K * ∫⁻ h in D.places, ∫⁻ t in Icc s (s + 1), ‖fam.off L (placeL hD hk L h (w t : Pair D))‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal K * ∫⁻ t in Icc s (s + 1), ∫⁻ h in D.places, ‖fam.off L (placeL hD hk L h (w t : Pair D))‖ₑ ^ 2 := by
          rw [lintegral_lintegral_swap (hjoint (fam.off L)).aemeasurable]
      _ ≤ _ := by
          gcongr with t
          exact hcoer D hD hk _ (w t).2
  -- back to real integrals
  have hIcc : ∀ g : ℝ → ℝ, IntegrableOn g (Ioc 0 (s + 1)) → IntegrableOn g (Icc s (s + 1)) := fun g hg => by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hg.mono_set (Ioc_subset_Ioc_left hs)
  have i1 : IntegrableOn (fun t => ‖pairPath D u G t‖ ^ 2) (Icc s (s + 1)) :=
    hIcc _ ((memLp_pairPath hu (s + 1)).integrable_norm_pow (by norm_num))
  have i2 : IntegrableOn (fun t => (F.withDomain D).energyForm F.supViscosity (pairPath D u G t)) (Icc s (s + 1)) :=
    hIcc _ (integrableOn_energyForm hF hD hk _ hu (s + 1))
  have i3 : IntegrableOn (fun t => η * c / K * ‖pairPath D u G t‖ ^ 2 + M * (F.withDomain D).energyForm F.supViscosity (pairPath D u G t))
      (Icc s (s + 1)) := (i1.const_mul _).add (i2.const_mul _)
  have hnn : ∀ᵐ t ∂volume.restrict (Icc s (s + 1)), 0 ≤ η * c / K * ‖pairPath D u G t‖ ^ 2
      + M * (F.withDomain D).energyForm F.supViscosity (pairPath D u G t) := by
    filter_upwards [hw'] with t ht
    rw [ht]
    have := energyForm_sup_nonneg F hF D hD hk (w t).2
    positivity
  have h3 : ENNReal.ofReal (c * ∫ t in Icc (s + 1 / 4) (s + 3 / 4), ‖pairPath D u G t‖ ^ 2) ≤
      ENNReal.ofReal (K * ∫ t in Icc s (s + 1), (η * c / K * ‖pairPath D u G t‖ ^ 2
        + M * (F.withDomain D).energyForm F.supViscosity (pairPath D u G t))) := by
    rw [ENNReal.ofReal_mul hvol.le, ENNReal.ofReal_mul hK.le, ofReal_integral_eq_lintegral_ofReal (i1.mono_set hsub)
      (Eventually.of_forall fun t => by positivity), ofReal_integral_eq_lintegral_ofReal i3 hnn, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (le_of_eq (lintegral_congr_ae ?_)).trans (h2.trans (le_of_eq ?_))
    · filter_upwards [hw''] with t ht
      rw [ht, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hw'] with t ht
      rw [ht]
  have h4 : 0 ≤ K * ∫ t in Icc s (s + 1), (η * c / K * ‖pairPath D u G t‖ ^ 2
      + M * (F.withDomain D).energyForm F.supViscosity (pairPath D u G t)) := mul_nonneg hK.le (setIntegral_nonneg_of_ae_restrict hnn)
  have h5 := (ENNReal.ofReal_le_ofReal_iff h4).1 h3
  have h6 : ∫ t in Icc s (s + 1), (η * ‖pairPath D u G t‖ ^ 2 + M * K / c * (F.withDomain D).energyForm F.supViscosity (pairPath D u G t)) =
      K / c * ∫ t in Icc s (s + 1), (η * c / K * ‖pairPath D u G t‖ ^ 2
        + M * (F.withDomain D).energyForm F.supViscosity (pairPath D u G t)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    field_simp
  rw [h6, div_mul_eq_mul_div, le_div_iff₀ hvol, mul_comm]
  exact h5

end ShearStability
