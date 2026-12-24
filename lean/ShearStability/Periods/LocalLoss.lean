-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Amplitude
public import ShearStability.Periods.Local
public import ShearStability.Periods.LocalEquation
public import ShearStability.Concrete.Solutions

/-!
# At one place a solution cannot stay close to a critical disturbance during a whole unit of time
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {F : ShearFlow} {fam : CriticalFamily F} {L : ℝ} {D : Domain}

/-- The solution as a path in the space of pairs. -/
noncomputable def pairPath (D : Domain) (u : ℝ → L2Vec D) (G : ℝ → L2Mat D) (t : ℝ) : Pair D := WithLp.toLp 2 (u t, G t)

/-- The path of pairs of a solution is square integrable on bounded intervals. -/
theorem memLp_pairPath {ν : ℝ} {u : ℝ → L2Vec D} {G : ℝ → L2Mat D} (hu : (F.withDomain D).IsLerayHopf ν u G) (T : ℝ) :
    MemLp (pairPath D u G) 2 (volume.restrict (Ioc 0 T)) := by
  have hum : AEStronglyMeasurable u (volume.restrict (Ioc 0 T)) := aestronglyMeasurable_of_weaklyContinuousOn hu.weakly_continuous T
  have hG : MemLp G 2 (volume.restrict (Ioc 0 T)) := hu.gradient_L2 T
  have hu2 : MemLp u 2 (volume.restrict (Ioc 0 T)) := by
    obtain ⟨C, hC⟩ := hu.bounded T
    exact MemLp.of_bound hum C (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hC t (Ioc_subset_Icc_self ht))
  have hpair : AEStronglyMeasurable (pairPath D u G) (volume.restrict (Ioc 0 T)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Vec D) (L2Mat D)).symm.continuous.comp_aestronglyMeasurable
      (hum.prodMk hG.aestronglyMeasurable)
  refine (hu2.norm.add hG.norm).mono' hpair (Eventually.of_forall fun t => ?_)
  have hsq : ‖pairPath D u G t‖ ^ 2 = ‖u t‖ ^ 2 + ‖G t‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  change ‖pairPath D u G t‖ ≤ ‖u t‖ + ‖G t‖
  nlinarith [norm_nonneg (u t), norm_nonneg (G t), norm_nonneg (pairPath D u G t)]

/-- A path that is square integrable on `(0, T)`, seen from the time `s` on. -/
theorem memLp_shift {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {s : ℝ} (hs : 0 ≤ s) (hf : MemLp f 2 (volume.restrict (Ioc 0 (s + 1)))) :
    MemLp (fun t => f (s + t)) 2 (volume.restrict (Icc 0 1)) := by
  have h1 : MeasurePreserving (fun t : ℝ => s + t) (volume.restrict ((fun t : ℝ => s + t) ⁻¹' Ioc s (s + 1))) (volume.restrict (Ioc s (s + 1))) :=
    (measurePreserving_add_left volume s).restrict_preimage measurableSet_Ioc
  have h2 : (fun t : ℝ => s + t) ⁻¹' Ioc s (s + 1) = Ioc 0 1 := by
    ext t; simp only [mem_preimage, mem_Ioc]; constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [h2] at h1
  rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := 1))]
  exact (hf.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left hs) le_rfl)).comp_measurePreserving h1

/-- The shift of an integral equation. -/
theorem equation_shift {J N : ℝ → ℂ} {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (h : ∀ s t, 0 ≤ s → s ≤ t → IntervalIntegrable N volume s t ∧ J t - J s = ∫ r in s..t, N r) :
    IntervalIntegrable (fun r => N (s₀ + r)) volume 0 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc s 1, J (s₀ + t) - J (s₀ + s) = ∫ r in s..t, N (s₀ + r) := by
  constructor
  · have h1 := (h s₀ (s₀ + 1) hs₀ (by linarith)).1.comp_add_left s₀
    simpa using h1
  · intro s hs t ht
    rw [(h (s₀ + s) (s₀ + t) (by linarith [hs.1]) (by linarith [ht.1])).2, intervalIntegral.integral_comp_add_left (fun r => N r) s₀]

theorem lintegral_shift {f : ℝ → ℝ≥0∞} (s a b : ℝ) : ∫⁻ t in Icc a b, f (s + t) = ∫⁻ t in Icc (s + a) (s + b), f t := by
  have h1 : MeasurePreserving (fun t : ℝ => s + t) (volume.restrict ((fun t : ℝ => s + t) ⁻¹' Icc (s + a) (s + b))) (volume.restrict (Icc (s + a) (s + b))) :=
    (measurePreserving_add_left volume s).restrict_preimage measurableSet_Icc
  have h2 : (fun t : ℝ => s + t) ⁻¹' Icc (s + a) (s + b) = Icc a b := by
    ext t; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [h2] at h1
  exact h1.lintegral_comp_emb (measurableEmbedding_addLeft s) f

/-- **The loss at one place.** In the middle of every unit of time the disturbance in the window is controlled by its distance to the critical
disturbances of constant amplitude during this unit. The constant does not depend on the domain, the solution, the place and the time. -/
theorem local_loss (hF : F.Admissible) (LT : LocalTests F fam L) : ∃ K > 0, ∃ δ₀ > 0, ∀ ν, |ν - F.supViscosity| ≤ δ₀ →
    ∀ (D : Domain) (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe) (u : ℝ → L2Vec D) (G : ℝ → L2Mat D),
      (F.withDomain D).IsLerayHopf ν u G → ∀ h : ℝ × ℝ, ∀ s₀, 0 ≤ s₀ →
        ∫⁻ t in Icc (s₀ + 1 / 4) (s₀ + 3 / 4), ‖placeL hD hk L h (pairPath D u G t)‖ₑ ^ 2 ≤
          ENNReal.ofReal K * ∫⁻ t in Icc s₀ (s₀ + 1), ‖fam.off L (placeL hD hk L h (pairPath D u G t))‖ₑ ^ 2 := by
  obtain ⟨c, hc⟩ := exists_amplitudes LT
  obtain ⟨C, hC, hsees⟩ := exists_sees LT hc hF
  obtain ⟨ε, hε, hmain⟩ := Periods.amplitude_eq_zero (ι := fam.KK) hC LT.rate_pos
  refine ⟨2 * C ^ 2 * (1 / ε ^ 2 + 1), by positivity, min ε 1, by positivity, fun ν hν D hD hk u G hu h s₀ hs₀ => ?_⟩
  have hν1 : |ν - F.supViscosity| ≤ 1 := hν.trans (min_le_right _ _)
  have hνε : |ν - F.supViscosity| ≤ ε := hν.trans (min_le_left _ _)
  -- the path in the window, on the unit of time
  set W : ℝ → WinPair F.domain L := fun t => placeL hD hk L h (pairPath D u G (s₀ + t)) with hW
  have hWmem : MemLp W 2 (volume.restrict (Icc 0 1)) :=
    (placeL hD hk L h).comp_memLp' (memLp_shift hs₀ (memLp_pairPath hu (s₀ + 1)))
  set a : ℝ → fam.KK → ℂ := fun t k => c k (W t) with ha
  set d : ℝ → ℝ := fun t => ‖fam.off L (W t)‖ with hd
  have hamem : MemLp a 2 (volume.restrict (Icc 0 1)) :=
    MemLp.of_eval fun k => (c k).comp_memLp' hWmem
  have hdmem : MemLp d 2 (volume.restrict (Icc 0 1)) := ((fam.off L).comp_memLp' hWmem).norm
  have ha2 : IntegrableOn (fun t => ‖a t‖ ^ 2) (Icc 0 1) := hamem.integrable_norm_pow (by norm_num)
  have hd2 : IntegrableOn (fun t => d t ^ 2) (Icc 0 1) := hdmem.integrable_sq
  -- the equations at the place
  have heq : ∀ φ, IsLocalTest F.domain L φ →
      IntervalIntegrable (fun r => linTest F ν φ (W r).fst (W r).snd + convTest F.domain φ (W r).fst (W r).fst) volume 0 1 ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc s 1, pairTest F.domain φ (W t).fst - pairTest F.domain φ (W s).fst =
          ∫ r in s..t, (linTest F ν φ (W r).fst (W r).snd + convTest F.domain φ (W r).fst (W r).fst) := fun φ hφ =>
    equation_shift (J := fun t => pairTest F.domain φ (placeL hD hk L h (pairPath D u G t)).fst)
      (N := fun r => linTest F ν φ (placeL hD hk L h (pairPath D u G r)).fst (placeL hD hk L h (pairPath D u G r)).snd
        + convTest F.domain φ (placeL hD hk L h (pairPath D u G r)).fst (placeL hD hk L h (pairPath D u G r)).fst) hs₀
      fun s t hs hst => local_equation F hF hD hk hu hφ h hs hst
  have hmom := heq _ LT.momentum_test
  have hturn := fun k : fam.KK => heq _ (LT.turning_test k k.2)
  have hamp := fun k : fam.KK => heq _ (LT.amplitude_test k k.2)
  have hre : ∀ s t, IntervalIntegrable (fun r => linTest F ν LT.momentum (W r).fst (W r).snd + convTest F.domain LT.momentum (W r).fst (W r).fst)
      volume s t → ∫ r in s..t, (linTest F ν LT.momentum (W r).fst (W r).snd + convTest F.domain LT.momentum (W r).fst (W r).fst).re =
        (∫ r in s..t, (linTest F ν LT.momentum (W r).fst (W r).snd + convTest F.domain LT.momentum (W r).fst (W r).fst)).re :=
    fun s t hst => Complex.reCLM.intervalIntegral_comp_comm hst
  have hlem := hmain |ν - F.supViscosity| (abs_nonneg _) hνε a d ha2 hamem.aestronglyMeasurable hd2 hdmem.aestronglyMeasurable
    (fun t => norm_nonneg _)
    (fun t => (pairTest F.domain LT.momentum (W t).fst).re)
    (fun r => (linTest F ν LT.momentum (W r).fst (W r).snd + convTest F.domain LT.momentum (W r).fst (W r).fst).re)
    (fun k t => pairTest F.domain (LT.turning k) (W t).fst)
    (fun k r => linTest F ν (LT.turning k) (W r).fst (W r).snd + convTest F.domain (LT.turning k) (W r).fst (W r).fst)
    (fun k t => pairTest F.domain (LT.amplitude k) (W t).fst)
    (fun k r => linTest F ν (LT.amplitude k) (W r).fst (W r).snd + convTest F.domain (LT.amplitude k) (W r).fst (W r).fst)
    ⟨hmom.1.1.re, hmom.1.2.re⟩ (fun k => (hturn k).1) (fun k => (hamp k).1)
    (fun s hs t ht => by
      rw [hre s t (hmom.1.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hs.1 ht.2)), ← hmom.2 s hs t ht, Complex.sub_re])
    (fun k => (hturn k).2) (fun k => (hamp k).2)
    (fun t => hsees.momentum (W t)) (fun k t => hsees.turning k (W t)) (fun k t => hsees.amplitude k (W t))
    (Eventually.of_forall fun t => (hsees.momentum_rate ν hν1 (W t)).trans (by
      have h1 : 0 ≤ C * (|ν - F.supViscosity| * ‖a t‖) := by positivity
      change -LT.rate * ‖a t‖ ^ 2 + C * (d t + ‖a t‖ * d t + d t ^ 2) ≤ _
      nlinarith [h1]))
    (fun k => Eventually.of_forall fun t => hsees.turning_rate k ν hν1 (W t))
    (fun k => Eventually.of_forall fun t => hsees.amplitude_rate k ν hν1 (W t))
  -- the amplitude is controlled by the distance
  have hkey : ε ^ 2 * ∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖a t‖ ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1, d t ^ 2 := by
    rcases le_total (∫ t in Icc (0 : ℝ) 1, d t ^ 2) (ε ^ 2 * ∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖a t‖ ^ 2) with h1 | h1
    · rw [hlem h1, mul_zero]
      exact integral_nonneg fun t => by positivity
    · exact h1
  have hsub : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hW2 : IntegrableOn (fun t => ‖W t‖ ^ 2) (Icc 0 1) := hWmem.integrable_norm_pow (by norm_num)
  have hbound : ∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖W t‖ ^ 2 ≤ 2 * C ^ 2 * (1 / ε ^ 2 + 1) * ∫ t in Icc (0 : ℝ) 1, d t ^ 2 := by
    have h1 : ∀ t, ‖W t‖ ^ 2 ≤ 2 * C ^ 2 * ‖a t‖ ^ 2 + 2 * C ^ 2 * d t ^ 2 := fun t => by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hsees.norm_le (W t)) 2
      change ‖W t‖ ^ 2 ≤ (C * (‖a t‖ + d t)) ^ 2 at h2
      nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (‖a t‖ - d t))]
    have h3 : ∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖W t‖ ^ 2 ≤
        2 * C ^ 2 * (∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖a t‖ ^ 2) + 2 * C ^ 2 * ∫ t in Icc (1 / 4 : ℝ) (3 / 4), d t ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((ha2.mono_set hsub).const_mul _) ((hd2.mono_set hsub).const_mul _)]
      exact integral_mono (hW2.mono_set hsub) (((ha2.mono_set hsub).const_mul _).add ((hd2.mono_set hsub).const_mul _)) h1
    have h4 : ∫ t in Icc (1 / 4 : ℝ) (3 / 4), d t ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1, d t ^ 2 :=
      setIntegral_mono_set hd2 (Eventually.of_forall fun t => by positivity) hsub.eventuallyLE
    have h5 : ∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖a t‖ ^ 2 ≤ 1 / ε ^ 2 * ∫ t in Icc (0 : ℝ) 1, d t ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have hC2 : 0 ≤ 2 * C ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hC2, mul_le_mul_of_nonneg_left h5 hC2]
  -- back to the solution
  have hl : ∀ (g : ℝ → ℝ) (s : Set ℝ), IntegrableOn (fun t => g t ^ 2) s → (∀ t, 0 ≤ g t) →
      ∫⁻ t in s, ENNReal.ofReal (g t) ^ 2 = ENNReal.ofReal (∫ t in s, g t ^ 2) := fun g s hg h0 => by
    rw [ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun t => by positivity)]
    exact lintegral_congr fun t => (ENNReal.ofReal_pow (h0 t) 2).symm
  have h1 := lintegral_shift (f := fun t => ‖placeL hD hk L h (pairPath D u G t)‖ₑ ^ 2) s₀ (1 / 4) (3 / 4)
  have h2 := lintegral_shift (f := fun t => ‖fam.off L (placeL hD hk L h (pairPath D u G t))‖ₑ ^ 2) s₀ 0 1
  rw [add_zero] at h2
  rw [← h1, ← h2]
  have h3 : ∫⁻ t in Icc (1 / 4 : ℝ) (3 / 4), ‖W t‖ₑ ^ 2 = ENNReal.ofReal (∫ t in Icc (1 / 4 : ℝ) (3 / 4), ‖W t‖ ^ 2) := by
    rw [← hl (fun t => ‖W t‖) _ (hW2.mono_set hsub) fun t => norm_nonneg _]
    exact lintegral_congr fun t => by rw [ofReal_norm]
  have h4 : ∫⁻ t in Icc (0 : ℝ) 1, ‖fam.off L (W t)‖ₑ ^ 2 = ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1, d t ^ 2) := by
    rw [← hl d _ hd2 fun t => norm_nonneg _]
    exact lintegral_congr fun t => by rw [hd]; simp only [ofReal_norm]
  change ∫⁻ t in Icc (1 / 4 : ℝ) (3 / 4), ‖W t‖ₑ ^ 2 ≤ _ * ∫⁻ t in Icc (0 : ℝ) 1, ‖fam.off L (W t)‖ₑ ^ 2
  rw [h3, h4, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hbound

end ShearStability
