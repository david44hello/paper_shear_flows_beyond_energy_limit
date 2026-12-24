-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.GapWindow

/-!
# Critical wavevectors: they exist, and a test for the hypothesis (H1)
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable (F : ShearFlow)

/-- The critical wavevectors are those where the energy form at `ν^*` is not coercive. -/
theorem mem_criticalWavevectors_iff (hF : F.Admissible) {k : ℝ × ℝ} (hk : F.domain.IsWavevector k) (h0 : k ≠ 0) :
    k ∈ F.criticalWavevectors ↔ ¬ F.GapOn F.supViscosity k fun _ => True := by
  rw [gapOn_iff hF]
  constructor
  · rintro hc ⟨ε, hε, h⟩
    exact not_critical_of_winGap hF hε h hc
  · intro h
    by_contra hc
    exact h (exists_winGap_of_not_critical hF hk h0 hc)

/-- The maximum `ν^*` is attained. -/
theorem criticalWavevectors_nonempty (hF : F.Admissible) : F.criticalWavevectors.Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  have hν := supViscosity_pos F hF
  obtain ⟨r₀, hr₀, R₀, hR₀, M, hM, hfar⟩ := far_wave_estimate F hF one_pos hν
  let A : Set (ℝ × ℝ) := {k | F.domain.IsWavevector k} ∩ (Metric.closedBall 0 R₀ ∩ {k | r₀ ≤ ‖k‖})
  have hA : IsCompact A := ((isCompact_closedBall 0 R₀).inter_right (isClosed_le continuous_const continuous_norm)).inter_left
    (isClosed_wavevectors _)
  have hne : ∀ k ∈ A, k ≠ 0 := by
    rintro k ⟨-, -, hk⟩ rfl
    simp only [mem_setOf_eq, norm_zero] at hk
    linarith
  have hloc : ∀ k ∈ A, ∃ ε > 0, ∃ r > 0, ∀ k', F.domain.IsWavevector k' → dist k' k < r → F.WinGap k' (fun _ => True) ε := fun k hk => by
    obtain ⟨ε, hε, h⟩ := exists_winGap_of_not_critical hF hk.1 (hne k hk) (by rw [hcon]; exact notMem_empty k)
    obtain ⟨r, hr, h'⟩ := winGap_near hF hk.1 (hne k hk) hε h
    exact ⟨ε / 8, by positivity, r, hr, h'⟩
  choose! ε hε r hr hgap using hloc
  obtain ⟨t, ht⟩ := hA.elim_nhds_subcover' (fun k _ => Metric.ball k (r k)) fun k hk => Metric.ball_mem_nhds _ (hr k hk)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ k ∈ t, δ ≤ ε k) ∧ δ ≤ M⁻¹ ∧ 0 < δ := by
    refine ((eventually_all_finset t).2 fun k _ => ?_).and (Filter.Eventually.and ?_ self_mem_nhdsWithin)
    · exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hε k k.2))
    · exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by positivity))
  obtain ⟨δ, hδt, hδM, hδ⟩ := hev.exists
  have hall : ∀ k, F.domain.IsWavevector k → k ≠ 0 → F.WinGap k (fun _ => True) δ := fun k hk h0 ψ hψ _ => by
    by_cases hkA : k ∈ A
    · obtain ⟨k₀, hk₀t, hk₀⟩ := mem_iUnion₂.1 (ht hkA)
      exact (mul_le_mul_of_nonneg_right (hδt k₀ hk₀t) (by positivity)).trans (hgap k₀ k₀.2 k hk hk₀ ψ hψ trivial)
    · have hfar' : ‖k‖ < r₀ ∨ R₀ < ‖k‖ := by
        by_contra hcon
        push Not at hcon
        exact hkA ⟨hk, by simpa using hcon.2, hcon.1⟩
      have h1 := hfar k hk hfar' ψ hψ
      refine (mul_le_mul_of_nonneg_right hδM (by positivity)).trans ?_
      rw [inv_mul_le_iff₀ hM]
      exact h1
  have hsup : F.supViscosity ≤ max (F.supViscosity - δ) 0 := by
    refine Real.sSup_le ?_ (le_max_right _ _)
    rintro _ ⟨k, hk, h0, rfl⟩
    exact waveViscosity_le_of_winGap hF hδ (hall k hk h0)
  rcases le_max_iff.1 hsup with h | h <;> linarith

variable {F}

private theorem exists_combination (a b : ℂ) : ∃ z : ℂ × ℂ, ‖z‖ = 1 ∧ z.1 * a + z.2 * b = 0 := by
  by_cases h : ((b, -a) : ℂ × ℂ) = 0
  · rw [Prod.mk_eq_zero, neg_eq_zero] at h
    exact ⟨(1, 0), by simp [Prod.norm_def], by rw [h.1, h.2]; ring⟩
  · refine ⟨((‖((b, -a) : ℂ × ℂ)‖⁻¹ : ℝ) : ℂ) • (b, -a), ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
    · simp only [Prod.smul_mk, smul_eq_mul]
      ring

private theorem pairForm_combination (hF : F.Admissible) (ν : ℝ) (f g φ : WavePair F.domain) (a b : ℂ) :
    pairForm F ν (a • f + b • g) φ = a * pairForm F ν f φ + b * pairForm F ν g φ := by
  have h0 : pairForm F ν 0 φ = 0 := by
    have h := pairForm_add_smul hF ν 0 0 φ 1
    rw [smul_zero, add_zero, one_mul] at h
    exact left_eq_add.1 h
  have h1 := pairForm_add_smul hF ν 0 f φ a
  rw [zero_add, h0, zero_add] at h1
  rw [pairForm_add_smul hF, h1]

private theorem winOf_combination {C : Domain} {k : ℝ × ℝ} {ψ χ : Point → CVec} (hψ : IsWaveField C k ψ) (hχ : IsWaveField C k χ) (a b : ℂ) :
    winOf C 1 (a • ψ + b • χ) (gradientC (a • ψ + b • χ)) = a • winOf C 1 ψ (gradientC ψ) + b • winOf C 1 χ (gradientC χ) := by
  rw [wave_gradientC_add (hψ.smul a).differentiable (hχ.smul b).differentiable, wave_gradientC_smul hψ.differentiable, wave_gradientC_smul hχ.differentiable,
    winOf_eq_pairOf, winOf_eq_pairOf, winOf_eq_pairOf, pairOf_add ((hψ.isSquare_window 1).smul a) ((hχ.isSquare_window 1).smul b),
    pairOf_smul _ (hψ.isSquare_window 1), pairOf_smul _ (hχ.isSquare_window 1)]

/-- Two solutions of the critical equation are linearly dependent, if there is a gap on the kernel of one linear functional. -/
private theorem dependent_of_gap (hF : F.Admissible) {k : ℝ × ℝ} (ℓ : (Point → CVec) →ₗ[ℂ] ℂ) {ε : ℝ} (hε : 0 < ε)
    (hgap : F.WinGap k (fun ψ => ℓ ψ = 0) ε) {w v : Point → CVec} {G H : Point → CMat} (hw : IsWeakWave F.domain k w G)
    (hv : IsWeakWave F.domain k v H)
    (hcw : ∀ φ ∈ spaceVk F.domain k, pairForm F F.supViscosity (pairOf F.domain.unitMeasure w G) φ = 0)
    (hcv : ∀ φ ∈ spaceVk F.domain k, pairForm F F.supViscosity (pairOf F.domain.unitMeasure v H) φ = 0) :
    ∃ z : ℂ × ℂ, ‖z‖ = 1 ∧ z.1 • pairOf F.domain.unitMeasure w G + z.2 • pairOf F.domain.unitMeasure v H = 0 := by
  obtain ⟨-, ψ, hψ, hψlim⟩ := id hw
  obtain ⟨-, χ, hχ, hχlim⟩ := id hv
  choose z hz1 hz using fun n => exists_combination (ℓ (ψ n)) (ℓ (χ n))
  obtain ⟨y, hy, s, hs, hlim⟩ := (isCompact_sphere (0 : ℂ × ℂ) 1).tendsto_subseq (x := z) fun n => by simp [hz1 n]
  have hy1 : ‖y‖ = 1 := by simpa using hy
  refine ⟨y, hy1, ?_⟩
  have hcomb := (hw.smul y.1).add (hv.smul y.2)
  have hu : pairOf F.domain.unitMeasure (y.1 • w + y.2 • v) (y.1 • G + y.2 • H) =
      y.1 • pairOf F.domain.unitMeasure w G + y.2 • pairOf F.domain.unitMeasure v H := by
    rw [pairOf_add (hw.smul y.1).isSquare_unit (hv.smul y.2).isSquare_unit, pairOf_smul _ hw.isSquare_unit, pairOf_smul _ hv.isSquare_unit]
  have hwin : winOf F.domain 1 (y.1 • w + y.2 • v) (y.1 • G + y.2 • H) = y.1 • winOf F.domain 1 w G + y.2 • winOf F.domain 1 v H := by
    rw [winOf_eq_pairOf, winOf_eq_pairOf, winOf_eq_pairOf, pairOf_add ((hw.smul y.1).1 1) ((hv.smul y.2).1 1), pairOf_smul _ (hw.1 1), pairOf_smul _ (hv.1 1)]
  -- the energy of the limit is zero
  have hE : winEnergy F 1 F.supViscosity (winOf F.domain 1 (y.1 • w + y.2 • v) (y.1 • G + y.2 • H)) = 0 := by
    rw [hcomb.winEnergy_eq F hF one_pos, waveEnergy_eq F hF _ (pairOf_fst_ae hcomb.isSquare_unit) (pairOf_snd_ae hcomb.isSquare_unit)
      (pairOf_fst_ae hcomb.isSquare_unit) (pairOf_snd_ae hcomb.isSquare_unit)]
    change _ * (pairForm F F.supViscosity _ _).re = 0
    have hmem := hcomb.pairOf_mem
    set u := pairOf F.domain.unitMeasure (y.1 • w + y.2 • v) (y.1 • G + y.2 • H)
    have : pairForm F F.supViscosity u u = 0 := by
      nth_rewrite 1 [hu]
      rw [pairForm_combination hF, hcw _ hmem, hcv _ hmem]
      ring
    rw [this, Complex.zero_re, mul_zero]
  -- the limit of the combinations
  have hstep : ∀ n, ε * ‖(z (s n)).1 • winOf F.domain 1 (ψ (s n)) (gradientC (ψ (s n))) + (z (s n)).2 • winOf F.domain 1 (χ (s n)) (gradientC (χ (s n)))‖ ^ 2 ≤
      winEnergy F 1 F.supViscosity ((z (s n)).1 • winOf F.domain 1 (ψ (s n)) (gradientC (ψ (s n))) + (z (s n)).2 • winOf F.domain 1 (χ (s n)) (gradientC (χ (s n)))) :=
    fun n => by
      have h := hgap ((z (s n)).1 • ψ (s n) + (z (s n)).2 • χ (s n)) (((hψ _).smul _).add ((hχ _).smul _)) (by
        beta_reduce; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; exact hz (s n))
      rwa [winOf_combination (hψ _) (hχ _)] at h
  have ht := ((continuous_fst.tendsto y).comp hlim).smul ((hψlim 1).comp hs.tendsto_atTop) |>.add
    (((continuous_snd.tendsto y).comp hlim).smul ((hχlim 1).comp hs.tendsto_atTop))
  have hle := le_of_tendsto_of_tendsto' ((ht.norm.pow 2).const_mul ε) (((continuous_winEnergy hF 1 F.supViscosity).tendsto _).comp ht) hstep
  rw [← hwin, hE] at hle
  have h0 : winOf F.domain 1 (y.1 • w + y.2 • v) (y.1 • G + y.2 • H) = 0 := by
    have h1 : ‖winOf F.domain 1 (y.1 • w + y.2 • v) (y.1 • G + y.2 • H)‖ ^ 2 ≤ 0 := by
      by_contra hc
      exact absurd hle (not_le.2 (mul_pos hε (not_le.1 hc)))
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
  rw [← hu]
  exact (hcomb.winOf_eq_zero_iff one_pos).1 h0

variable (F)

/-- At a critical wavevector there is a critical field. It is unique up to a factor if the energy form is coercive on the kernel of one linear
functional. -/
theorem simple_of_gap (hF : F.Admissible) {k : ℝ × ℝ} (hk : k ∈ F.criticalWavevectors) (ℓ : (Point → CVec) →ₗ[ℂ] ℂ)
    (hgap : F.GapOn F.supViscosity k fun ψ => ℓ ψ = 0) :
    ∃ f ∈ spaceVk F.domain k, f ≠ 0 ∧ ∀ w ∈ spaceVk F.domain k,
      (∀ φ ∈ spaceVk F.domain k, (F.supViscosity : ℂ) * inner ℂ φ.snd w.snd + F.waveProduction w.fst φ.fst = 0) ↔ ∃ c : ℂ, w = c • f := by
  obtain ⟨ε, hε, hgap⟩ := (gapOn_iff hF _).1 hgap
  obtain ⟨w, G, hw, hne, hE⟩ := exists_energy_zero hF hk
  have hsq := hw.isSquare_unit
  have hf0 : pairOf F.domain.unitMeasure w G ≠ 0 := fun h => hne ((hw.winOf_eq_zero_iff one_pos).2 h)
  rw [waveEnergy_eq F hF _ (pairOf_fst_ae hsq) (pairOf_snd_ae hsq) (pairOf_fst_ae hsq) (pairOf_snd_ae hsq)] at hE
  have hcrit : ∀ φ ∈ spaceVk F.domain k, pairForm F F.supViscosity (pairOf F.domain.unitMeasure w G) φ = 0 :=
    fun φ hφ => pairForm_eq_zero hF hk.1 hk.2.1 hw.pairOf_mem hE hφ
  refine ⟨_, hw.pairOf_mem, hf0, fun w₂ hw₂ => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨v, H, hv, h₁, h₂⟩ := exists_isWeakWave_of_mem hw₂
    obtain ⟨-, rfl⟩ := eq_pairOf h₁ h₂
    obtain ⟨z, hz, hsum⟩ := dependent_of_gap hF ℓ hε hgap hw hv hcrit h
    have hz2 : z.2 ≠ 0 := fun h2 => by
      rw [h2, zero_smul, add_zero, smul_eq_zero] at hsum
      have : z = 0 := Prod.ext (hsum.resolve_right hf0) h2
      rw [this, norm_zero] at hz
      exact zero_ne_one hz
    refine ⟨-(z.2⁻¹ * z.1), ?_⟩
    have h3 := congrArg (fun x => z.2⁻¹ • x) hsum
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hz2, one_smul, smul_zero] at h3
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right h3
  · rintro ⟨c, rfl⟩ φ hφ
    change pairForm F F.supViscosity (c • pairOf F.domain.unitMeasure w G) φ = 0
    have h := pairForm_combination hF F.supViscosity (pairOf F.domain.unitMeasure w G) 0 φ c 0
    rw [smul_zero, add_zero, hcrit φ hφ, mul_zero, zero_mul, add_zero] at h
    exact h

end ShearStability
