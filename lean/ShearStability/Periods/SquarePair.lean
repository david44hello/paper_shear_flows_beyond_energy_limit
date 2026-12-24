-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Wave
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Pairs of a field and a gradient that are square integrable for a measure
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Pairs of a complex field and a gradient that are square integrable for `μ`. -/
abbrev SquarePair (μ : Measure Point) : Type := WithLp 2 (Lp CVec 2 μ × Lp CMat 2 μ)

/-- Both parts are square integrable. -/
def IsSquare (μ : Measure Point) (w : Point → CVec) (G : Point → CMat) : Prop := MemLp w 2 μ ∧ MemLp G 2 μ

open Classical in
/-- The pair of a field and a gradient for a measure. It is used only for square integrable ones. -/
noncomputable def pairOf (μ : Measure Point) (w : Point → CVec) (G : Point → CMat) : SquarePair μ :=
  if h : MemLp w 2 μ ∧ MemLp G 2 μ then WithLp.toLp 2 (h.1.toLp w, h.2.toLp G) else 0

theorem winOf_eq_pairOf (C : Domain) (L : ℝ) (w : Point → CVec) (G : Point → CMat) :
    winOf C L w G = pairOf (C.windowMeasure L) w G := rfl

variable {μ μ' : Measure Point} {w w' : Point → CVec} {G G' : Point → CMat}

theorem pairOf_eq (h : IsSquare μ w G) : pairOf μ w G = WithLp.toLp 2 (h.1.toLp w, h.2.toLp G) := dif_pos h

theorem pairOf_fst (h : IsSquare μ w G) : (pairOf μ w G).fst = h.1.toLp w := congrArg (fun f => f.fst) (pairOf_eq h)

theorem pairOf_snd (h : IsSquare μ w G) : (pairOf μ w G).snd = h.2.toLp G := congrArg (fun f => f.snd) (pairOf_eq h)

theorem pairOf_fst_ae (h : IsSquare μ w G) : (pairOf μ w G).fst =ᵐ[μ] w := by
  rw [pairOf_fst h]
  exact h.1.coeFn_toLp

theorem pairOf_snd_ae (h : IsSquare μ w G) : (pairOf μ w G).snd =ᵐ[μ] G := by
  rw [pairOf_snd h]
  exact h.2.coeFn_toLp

theorem pair_ext {f g : SquarePair μ} (h₁ : f.fst = g.fst) (h₂ : f.snd = g.snd) : f = g :=
  (WithLp.ofLp_injective 2) (Prod.ext h₁ h₂)

/-- An element is the pair of `w` and `G` if it agrees with them almost everywhere. -/
theorem eq_pairOf {f : SquarePair μ} (h₁ : f.fst =ᵐ[μ] w) (h₂ : f.snd =ᵐ[μ] G) : IsSquare μ w G ∧ f = pairOf μ w G := by
  have h : IsSquare μ w G := ⟨(memLp_congr_ae h₁).1 (Lp.memLp _), (memLp_congr_ae h₂).1 (Lp.memLp _)⟩
  exact ⟨h, pair_ext (Lp.ext (h₁.trans (pairOf_fst_ae h).symm)) (Lp.ext (h₂.trans (pairOf_snd_ae h).symm))⟩

theorem pairOf_congr (h₁ : w =ᵐ[μ] w') (h₂ : G =ᵐ[μ] G') (h : IsSquare μ w' G') : pairOf μ w G = pairOf μ w' G' :=
  (eq_pairOf ((pairOf_fst_ae h).trans h₁.symm) ((pairOf_snd_ae h).trans h₂.symm)).2.symm

theorem IsSquare.add (h : IsSquare μ w G) (h' : IsSquare μ w' G') : IsSquare μ (w + w') (G + G') := ⟨h.1.add h'.1, h.2.add h'.2⟩

theorem IsSquare.sub (h : IsSquare μ w G) (h' : IsSquare μ w' G') : IsSquare μ (w - w') (G - G') := ⟨h.1.sub h'.1, h.2.sub h'.2⟩

theorem IsSquare.smul (c : ℂ) (h : IsSquare μ w G) : IsSquare μ (c • w) (c • G) := ⟨h.1.const_smul c, h.2.const_smul c⟩

theorem IsSquare.mono (hμ : μ' ≤ μ) (h : IsSquare μ w G) : IsSquare μ' w G := ⟨h.1.mono_measure hμ, h.2.mono_measure hμ⟩

theorem pairOf_add (h : IsSquare μ w G) (h' : IsSquare μ w' G') : pairOf μ (w + w') (G + G') = pairOf μ w G + pairOf μ w' G' := by
  rw [pairOf_eq h, pairOf_eq h', pairOf_eq (h.add h')]
  rfl

theorem pairOf_sub (h : IsSquare μ w G) (h' : IsSquare μ w' G') : pairOf μ (w - w') (G - G') = pairOf μ w G - pairOf μ w' G' := by
  rw [pairOf_eq h, pairOf_eq h', pairOf_eq (h.sub h')]
  rfl

theorem pairOf_smul (c : ℂ) (h : IsSquare μ w G) : pairOf μ (c • w) (c • G) = c • pairOf μ w G := by
  rw [pairOf_eq h, pairOf_eq (h.smul c)]
  rfl

theorem norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E] (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) two_ne_zero (Lp.aestronglyMeasurable f)
  have h₁ : ‖f‖ₑ ^ 2 = ∫⁻ p, ‖f p‖ₑ ^ 2 ∂μ := by
    rw [Lp.enorm_def]
    simpa using h
  have hm : AEStronglyMeasurable (fun p => ‖f p‖ ^ 2) μ := (Lp.aestronglyMeasurable f).norm.pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => by positivity) hm]
  have h₂ : ∀ p, ENNReal.ofReal (‖f p‖ ^ 2) = ‖f p‖ₑ ^ 2 := fun p => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [h₂, ← h₁]
  simp

theorem norm_sq_pairOf_fst (h : IsSquare μ w G) : ‖(pairOf μ w G).fst‖ ^ 2 = ∫ p, ‖w p‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_integral]
  exact integral_congr_ae ((pairOf_fst_ae h).mono fun p hp => by simp only [hp])

theorem norm_sq_pairOf_snd (h : IsSquare μ w G) : ‖(pairOf μ w G).snd‖ ^ 2 = ∫ p, ‖G p‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_integral]
  exact integral_congr_ae ((pairOf_snd_ae h).mono fun p hp => by simp only [hp])

theorem norm_sq_pair (f : SquarePair μ) : ‖f‖ ^ 2 = ‖f.fst‖ ^ 2 + ‖f.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 f

theorem eq_zero_of_norm_sq {f : SquarePair μ} (h₁ : ‖f.fst‖ ^ 2 = 0) (h₂ : ‖f.snd‖ ^ 2 = 0) : f = 0 := by
  have h := norm_sq_pair f
  rw [h₁, h₂, add_zero] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)

/-! ## Restriction to a smaller measure -/

theorem IsSquare.of_le_smul {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ : μ' ≤ c • μ) (h : IsSquare μ w G) : IsSquare μ' w G :=
  ⟨h.1.of_measure_le_smul hc hμ, h.2.of_measure_le_smul hc hμ⟩

/-- If a measure is at most a multiple of another one, so is the norm. -/
theorem norm_pairOf_le {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ : μ' ≤ c • μ) (h : IsSquare μ w G) :
    ‖pairOf μ' w G‖ ≤ (c ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * ‖pairOf μ w G‖ := by
  have h' := h.of_le_smul hc hμ
  have hc' : c ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ⊤ := by simp [hc]
  have h₁ : ‖(pairOf μ' w G).fst‖ ≤ (c ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * ‖(pairOf μ w G).fst‖ := by
    rw [pairOf_fst h, pairOf_fst h', Lp.norm_toLp, Lp.norm_toLp, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hc' h.1.ne) (eLpNorm_le_of_measure_le_smul hμ)
  have h₂ : ‖(pairOf μ' w G).snd‖ ≤ (c ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * ‖(pairOf μ w G).snd‖ := by
    rw [pairOf_snd h, pairOf_snd h', Lp.norm_toLp, Lp.norm_toLp, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hc' h.2.ne) (eLpNorm_le_of_measure_le_smul hμ)
  refine le_of_sq_le_sq ?_ (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
  rw [mul_pow, norm_sq_pair, norm_sq_pair, mul_add, ← mul_pow, ← mul_pow]
  gcongr

variable {ψ : ℕ → Point → CVec} {Γ : ℕ → Point → CMat}

theorem tendsto_pairOf_iff (hψ : ∀ n, IsSquare μ (ψ n) (Γ n)) (h : IsSquare μ w G) :
    Tendsto (fun n => pairOf μ (ψ n) (Γ n)) atTop (𝓝 (pairOf μ w G)) ↔
      Tendsto (fun n => ‖pairOf μ (ψ n - w) (Γ n - G)‖) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [pairOf_sub (hψ _) h]

theorem tendsto_pairOf_of_le {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ : μ' ≤ c • μ) (hψ : ∀ n, IsSquare μ (ψ n) (Γ n)) (h : IsSquare μ w G)
    (ht : Tendsto (fun n => pairOf μ (ψ n) (Γ n)) atTop (𝓝 (pairOf μ w G))) :
    Tendsto (fun n => pairOf μ' (ψ n) (Γ n)) atTop (𝓝 (pairOf μ' w G)) := by
  rw [tendsto_pairOf_iff hψ h] at ht
  rw [tendsto_pairOf_iff (fun n => (hψ n).of_le_smul hc hμ) (h.of_le_smul hc hμ)]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => norm_pairOf_le hc hμ ((hψ n).sub h)) ?_
  simpa using ht.const_mul (c ^ (1 / (2 : ℝ≥0∞)).toReal).toReal

theorem tendsto_pairOf_mono (hμ : μ' ≤ μ) (hψ : ∀ n, IsSquare μ (ψ n) (Γ n)) (h : IsSquare μ w G)
    (ht : Tendsto (fun n => pairOf μ (ψ n) (Γ n)) atTop (𝓝 (pairOf μ w G))) :
    Tendsto (fun n => pairOf μ' (ψ n) (Γ n)) atTop (𝓝 (pairOf μ' w G)) :=
  tendsto_pairOf_of_le ENNReal.one_ne_top (by rwa [one_smul]) hψ h ht

theorem continuous_pair_fst : Continuous fun f : SquarePair μ => f.fst := (WithLp.fstL 2 ℂ (Lp CVec 2 μ) (Lp CMat 2 μ)).continuous

theorem continuous_pair_snd : Continuous fun f : SquarePair μ => f.snd := (WithLp.sndL 2 ℂ (Lp CVec 2 μ) (Lp CMat 2 μ)).continuous

/-- A subsequence converges almost everywhere. -/
theorem exists_subseq_ae (hψ : ∀ n, IsSquare μ (ψ n) (Γ n)) (h : IsSquare μ w G)
    (ht : Tendsto (fun n => pairOf μ (ψ n) (Γ n)) atTop (𝓝 (pairOf μ w G))) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ p ∂μ, Tendsto (fun n => ψ (s n) p) atTop (𝓝 (w p)) ∧
      Tendsto (fun n => Γ (s n) p) atTop (𝓝 (G p)) := by
  have h₁ := (continuous_pair_fst.tendsto _).comp ht
  have h₂ := (continuous_pair_snd.tendsto _).comp ht
  obtain ⟨s, hs, hs'⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨r, hr, hr'⟩ := (tendstoInMeasure_of_tendsto_Lp (h₂.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨s ∘ r, hs.comp hr, ?_⟩
  have h₃ : ∀ᵐ p ∂μ, ∀ n, (pairOf μ (ψ n) (Γ n)).fst p = ψ n p := ae_all_iff.2 fun n => pairOf_fst_ae (hψ n)
  have h₄ : ∀ᵐ p ∂μ, ∀ n, (pairOf μ (ψ n) (Γ n)).snd p = Γ n p := ae_all_iff.2 fun n => pairOf_snd_ae (hψ n)
  filter_upwards [hs', hr', h₃, h₄, pairOf_fst_ae h, pairOf_snd_ae h] with p k₁ k₂ k₃ k₄ k₅ k₆
  simp only [Function.comp_apply, k₃, k₅] at k₁
  simp only [Function.comp_apply, k₄, k₆] at k₂
  exact ⟨k₁.comp hr.tendsto_atTop, k₂⟩

end ShearStability
