-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Compactness
public import ShearStability.Periods.CriticalWave
public import ShearStability.Periods.Gap
public import ShearStability.Periods.ComponentSum
public import ShearStability.Periods.TestForms
public import ShearStability.Periods.WaveBox

/-!
# The gap of the energy form at one wavevector
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C : Domain} {k : ℝ × ℝ}

theorem ratio_pos' (C : Domain) {L : ℝ} (hL : 0 < L) : 0 < C.windowVol L / C.turnVol := by
  refine div_pos ?_ ?_
  · cases C <;> simp only [Domain.windowVol] <;> positivity
  · cases C <;> simp only [Domain.turnVol] <;> positivity

/-- The norms in all windows are proportional. -/
theorem norm_sq_winOf_unit {ψ : Point → CVec} (hψ : IsWaveField C k ψ) {L : ℝ} (hL : 0 < L) :
    ‖(winOf C L ψ (gradientC ψ)).fst‖ ^ 2 = C.windowVol L / C.turnVol * ∫ p in C.unitCell, ‖ψ p‖ ^ 2 ∧
      ‖(winOf C L ψ (gradientC ψ)).snd‖ ^ 2 = C.windowVol L / C.turnVol * ∫ p in C.unitCell, ‖gradientC ψ p‖ ^ 2 :=
  hψ.isWeakWave.norm_sq_winOf hL

theorem winOf_sub_wave {ψ ψ' : Point → CVec} (hψ : IsWaveField C k ψ) (hψ' : IsWaveField C k ψ') (L : ℝ) :
    winOf C L (ψ - ψ') (gradientC (ψ - ψ')) = winOf C L ψ (gradientC ψ) - winOf C L ψ' (gradientC ψ') := by
  rw [hψ.gradientC_sub hψ', winOf_eq_pairOf, pairOf_sub (hψ.isSquare_window L) (hψ'.isSquare_window L)]
  rfl

theorem norm_sq_re_im (f : CVec) : ‖f‖ ^ 2 = ‖(WithLp.toLp 2 fun i => (f i).re : Vec)‖ ^ 2 + ‖(WithLp.toLp 2 fun i => (f i).im : Vec)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem norm_sq_re_im_mat (G : CMat) : ‖G‖ ^ 2 = ‖(WithLp.toLp 2 fun i => (G i).re : Mat)‖ ^ 2 + ‖(WithLp.toLp 2 fun i => (G i).im : Mat)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- Bounded sequences of fields with the same wavevector have subsequences that converge in `L²`. -/
theorem exists_subseq_cauchy_wave (C : Domain) {L : ℝ} (hL : 0 < L) {k : ℝ × ℝ} (hk : C.IsWavevector k) {ψ : ℕ → Point → CVec}
    (hψ : ∀ n, IsWaveField C k (ψ n)) {R : ℝ} (hR : ∀ n, ‖winOf C L (ψ n) (gradientC (ψ n))‖ ≤ R) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ CauchySeq fun n => (winOf C L (ψ (s n)) (gradientC (ψ (s n)))).fst := by
  obtain ⟨D, hD, hper, -, hunit, -, ⟨L', hL', hcell⟩, htest⟩ := exists_waveBox C hk
  have hr := ratio_pos' C hL
  have hr' := ratio_pos' C hL'
  -- integrals over the box
  have hbox : ∀ φ, IsWaveField C k φ → ∀ w w' : Pair D, w.fst =ᵐ[D.boxMeasure] rePart φ → w'.fst =ᵐ[D.boxMeasure] imPart φ →
      ‖w.fst‖ ^ 2 + ‖w'.fst‖ ^ 2 = ∫ p in D.cell, ‖φ p‖ ^ 2 := fun φ hφ w w' h h' => by
    rw [norm_sq_eq_integral, norm_sq_eq_integral, ← integral_add ((Lp.memLp _).integrable_norm_pow (by norm_num)) ((Lp.memLp _).integrable_norm_pow (by norm_num))]
    refine integral_congr_ae ?_
    filter_upwards [h, h'] with p e e'
    rw [e, e', norm_sq_re_im]
    rfl
  have hbox' : ∀ φ, IsWaveField C k φ → ∀ w w' : Pair D, w.snd =ᵐ[D.boxMeasure] gradient (rePart φ) → w'.snd =ᵐ[D.boxMeasure] gradient (imPart φ) →
      ‖w.snd‖ ^ 2 + ‖w'.snd‖ ^ 2 = ∫ p in D.cell, ‖gradientC φ p‖ ^ 2 := fun φ hφ w w' h h' => by
    rw [norm_sq_eq_integral, norm_sq_eq_integral, ← integral_add ((Lp.memLp _).integrable_norm_pow (by norm_num)) ((Lp.memLp _).integrable_norm_pow (by norm_num))]
    refine integral_congr_ae ?_
    filter_upwards [h, h'] with p e e'
    rw [e, e', norm_sq_re_im_mat]
    have a₁ : gradient (rePart φ) p = WithLp.toLp 2 fun i => (gradientC φ p i).re := by ext ji; exact (gradient_rePart hφ.smooth p ji).1
    have a₂ : gradient (imPart φ) p = WithLp.toLp 2 fun i => (gradientC φ p i).im := by ext ji; exact (gradient_rePart hφ.smooth p ji).2
    rw [a₁, a₂]
  have hi : ∀ φ, IsWaveField C k φ → IntegrableOn (fun p => ‖φ p‖ ^ 2) (C.window L') ∧ IntegrableOn (fun p => ‖gradientC φ p‖ ^ 2) (C.window L') := fun φ hφ =>
    ⟨(hφ.isSquare_window L').1.integrable_norm_pow (by norm_num), (hφ.isSquare_window L').2.integrable_norm_pow (by norm_num)⟩
  have hwin : ∀ φ, IsWaveField C k φ → (∫ p in D.cell, ‖φ p‖ ^ 2) + ∫ p in D.cell, ‖gradientC φ p‖ ^ 2 ≤
      (C.windowVol L' / C.turnVol) / (C.windowVol L / C.turnVol) * ‖winOf C L φ (gradientC φ)‖ ^ 2 := fun φ hφ => by
    obtain ⟨a₁, a₂⟩ := norm_sq_winOf_unit hφ hL
    obtain ⟨b₁, b₂⟩ := norm_sq_winOf_unit hφ hL'
    have c₁ : ∫ p in D.cell, ‖φ p‖ ^ 2 ≤ ∫ p in C.window L', ‖φ p‖ ^ 2 :=
      setIntegral_mono_set (hi φ hφ).1 (Eventually.of_forall fun p => by positivity) hcell.eventuallyLE
    have c₂ : ∫ p in D.cell, ‖gradientC φ p‖ ^ 2 ≤ ∫ p in C.window L', ‖gradientC φ p‖ ^ 2 :=
      setIntegral_mono_set (hi φ hφ).2 (Eventually.of_forall fun p => by positivity) hcell.eventuallyLE
    have d₁ : ‖(winOf C L' φ (gradientC φ)).fst‖ ^ 2 = ∫ p in C.window L', ‖φ p‖ ^ 2 := norm_sq_pairOf_fst (hφ.isSquare_window L')
    have d₂ : ‖(winOf C L' φ (gradientC φ)).snd‖ ^ 2 = ∫ p in C.window L', ‖gradientC φ p‖ ^ 2 := norm_sq_pairOf_snd (hφ.isSquare_window L')
    rw [d₁] at b₁
    rw [d₂] at b₂
    have e : ‖winOf C L φ (gradientC φ)‖ ^ 2 = ‖(winOf C L φ (gradientC φ)).fst‖ ^ 2 + ‖(winOf C L φ (gradientC φ)).snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
    rw [e, a₁, a₂]
    refine (add_le_add c₁ c₂).trans (le_of_eq ?_)
    rw [b₁, b₂, ← mul_add, ← mul_add, ← mul_assoc, div_mul_cancel₀ _ hr.ne']
  choose u hu u₁ u₂ using fun n => (htest (ψ n) (hψ n)).1.exists_pair hper
  choose v hv v₁ v₂ using fun n => (htest (ψ n) (hψ n)).2.exists_pair hper
  set Q := (C.windowVol L' / C.turnVol) / (C.windowVol L / C.turnVol) with hQ
  have hQ0 : 0 < Q := div_pos hr' hr
  set M := √Q * |R| + 1 with hM
  have hM0 : 0 < M := by positivity
  have hsum : ∀ n, ‖u n‖ ^ 2 + ‖v n‖ ^ 2 ≤ M ^ 2 := fun n => by
    have e₁ : ‖u n‖ ^ 2 = ‖(u n).fst‖ ^ 2 + ‖(u n).snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
    have e₂ : ‖v n‖ ^ 2 = ‖(v n).fst‖ ^ 2 + ‖(v n).snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
    have e₃ := hbox (ψ n) (hψ n) (u n) (v n) (u₁ n) (v₁ n)
    have e₄ := hbox' (ψ n) (hψ n) (u n) (v n) (u₂ n) (v₂ n)
    have e₅ := hwin (ψ n) (hψ n)
    have e₆ : ‖winOf C L (ψ n) (gradientC (ψ n))‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR n) 2
    have e₇ : (√Q * |R|) ^ 2 = Q * R ^ 2 := by rw [mul_pow, Real.sq_sqrt hQ0.le, sq_abs]
    have e₈ : (√Q * |R|) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_left e₆ hQ0.le]
  have hbound : ∀ n, ‖M⁻¹ • u n‖ ≤ 1 ∧ ‖M⁻¹ • v n‖ ≤ 1 := fun n => by
    have h1 : ‖u n‖ ≤ M := le_of_sq_le_sq (by nlinarith [hsum n, sq_nonneg ‖v n‖]) hM0.le
    have h2 : ‖v n‖ ≤ M := le_of_sq_le_sq (by nlinarith [hsum n, sq_nonneg ‖u n‖]) hM0.le
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hM0), inv_mul_le_iff₀ hM0, inv_mul_le_iff₀ hM0, mul_one]
    exact ⟨h1, h2⟩
  obtain ⟨f, s₁, hs₁, hf⟩ := exists_subseq_tendsto_fst D hD hper (fun n => M⁻¹ • u n)
    (fun n => Submodule.smul_mem _ _ (testPairs_le_spaceV D (hu n))) fun n => (hbound n).1
  obtain ⟨g, s₂, hs₂, hg⟩ := exists_subseq_tendsto_fst D hD hper (fun n => M⁻¹ • v (s₁ n))
    (fun n => Submodule.smul_mem _ _ (testPairs_le_spaceV D (hv _))) fun n => (hbound _).2
  refine ⟨s₁ ∘ s₂, hs₁.comp hs₂, ?_⟩
  have hf' := (hf.comp hs₂.tendsto_atTop).cauchySeq
  have hg' := hg.cauchySeq
  rw [Metric.cauchySeq_iff'] at hf' hg' ⊢
  intro ε hε
  set r := C.windowVol L / C.turnVol with hrdef
  set ε' := ε / (2 * M * (√r + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨N₁, h₁⟩ := hf' ε' hε'0
  obtain ⟨N₂, h₂⟩ := hg' ε' hε'0
  -- a Cauchy sequence needs a comparison of any two members
  have hf'' := Metric.cauchySeq_iff.1 (hf.comp hs₂.tendsto_atTop).cauchySeq ε' hε'0
  have hg'' := Metric.cauchySeq_iff.1 hg.cauchySeq ε' hε'0
  obtain ⟨N₁, h₁⟩ := hf''
  obtain ⟨N₂, h₂⟩ := hg''
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  set a := s₁ (s₂ n)
  set b := s₁ (s₂ (max N₁ N₂))
  have k₁ := h₁ n ((le_max_left _ _).trans hn) (max N₁ N₂) (le_max_left _ _)
  have k₂ := h₂ n ((le_max_right _ _).trans hn) (max N₁ N₂) (le_max_right _ _)
  have m₁ : ‖(u a - u b).fst‖ ≤ M * ε' := by
    have e : dist (M⁻¹ • u a).fst (M⁻¹ • u b).fst = M⁻¹ * ‖(u a - u b).fst‖ := by
      rw [dist_eq_norm]
      have : (M⁻¹ • u a).fst - (M⁻¹ • u b).fst = M⁻¹ • (u a - u b).fst := by
        change M⁻¹ • (u a).fst - M⁻¹ • (u b).fst = M⁻¹ • ((u a).fst - (u b).fst)
        rw [smul_sub]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hM0)]
    have k : M⁻¹ * ‖(u a - u b).fst‖ < ε' := by rw [← e]; exact k₁
    exact ((inv_mul_lt_iff₀ hM0).1 k).le
  have m₂ : ‖(v a - v b).fst‖ ≤ M * ε' := by
    have e : dist (M⁻¹ • v a).fst (M⁻¹ • v b).fst = M⁻¹ * ‖(v a - v b).fst‖ := by
      rw [dist_eq_norm]
      have : (M⁻¹ • v a).fst - (M⁻¹ • v b).fst = M⁻¹ • (v a - v b).fst := by
        change M⁻¹ • (v a).fst - M⁻¹ • (v b).fst = M⁻¹ • ((v a).fst - (v b).fst)
        rw [smul_sub]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hM0)]
    have k : M⁻¹ * ‖(v a - v b).fst‖ < ε' := by rw [← e]; exact k₂
    exact ((inv_mul_lt_iff₀ hM0).1 k).le
  have hd : IsWaveField C k (ψ a - ψ b) := (hψ a).sub_aux (hψ b)
  have q₁ : (u a - u b).fst =ᵐ[D.boxMeasure] rePart (ψ a - ψ b) := by
    have h0 : (u a - u b).fst =ᵐ[D.boxMeasure] ⇑(u a).fst - ⇑(u b).fst := Lp.coeFn_sub _ _
    filter_upwards [h0, u₁ a, u₁ b] with p e e₁ e₂
    rw [e, Pi.sub_apply, e₁, e₂]
    ext i
    simp [rePart]
  have q₂ : (v a - v b).fst =ᵐ[D.boxMeasure] imPart (ψ a - ψ b) := by
    have h0 : (v a - v b).fst =ᵐ[D.boxMeasure] ⇑(v a).fst - ⇑(v b).fst := Lp.coeFn_sub _ _
    filter_upwards [h0, v₁ a, v₁ b] with p e e₁ e₂
    rw [e, Pi.sub_apply, e₁, e₂]
    ext i
    simp [imPart]
  have q₃ := hbox _ hd (u a - u b) (v a - v b) q₁ q₂
  have q₄ : ∫ p in C.unitCell, ‖(ψ a - ψ b) p‖ ^ 2 ≤ ∫ p in D.cell, ‖(ψ a - ψ b) p‖ ^ 2 :=
    setIntegral_mono_set ((hi _ hd).1.mono_set hcell) (Eventually.of_forall fun p => by positivity) hunit.eventuallyLE
  have q₅ := (norm_sq_winOf_unit hd hL).1
  rw [winOf_sub_wave (hψ a) (hψ b)] at q₅
  rw [dist_eq_norm]
  have q₆ : ‖(winOf C L (ψ a) (gradientC (ψ a))).fst - (winOf C L (ψ b) (gradientC (ψ b))).fst‖ ^ 2 ≤ r * (2 * (M * ε') ^ 2) := by
    have e : (winOf C L (ψ a) (gradientC (ψ a)) - winOf C L (ψ b) (gradientC (ψ b))).fst =
        (winOf C L (ψ a) (gradientC (ψ a))).fst - (winOf C L (ψ b) (gradientC (ψ b))).fst := rfl
    rw [← e, q₅]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    have p₁ := pow_le_pow_left₀ (norm_nonneg _) m₁ 2
    have p₂ := pow_le_pow_left₀ (norm_nonneg _) m₂ 2
    linarith
  have q₇ : r * (2 * (M * ε') ^ 2) < ε ^ 2 := by
    have e : M * ε' = ε / (2 * (√r + 1)) := by rw [hε']; field_simp
    have hs : √r ^ 2 = r := Real.sq_sqrt hr.le
    have hs0 : 0 ≤ √r := Real.sqrt_nonneg r
    rw [e, div_pow, mul_pow]
    have : r * (2 * (ε ^ 2 / (2 ^ 2 * (√r + 1) ^ 2))) = ε ^ 2 * (r / (2 * (√r + 1) ^ 2)) := by field_simp
    rw [this]
    refine mul_lt_of_lt_one_right (by positivity) ?_
    rw [div_lt_one (by positivity)]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (q₆.trans_lt q₇)

/-- The limits, in one window, of smooth fields with a wavevector are weak waves. -/
theorem exists_weak_of_limit {L : ℝ} (hL : 0 < L) {ψ : ℕ → Point → CVec} (hψ : ∀ n, IsWaveField C k (ψ n)) {W : WinPair C L}
    (hW : Tendsto (fun n => winOf C L (ψ n) (gradientC (ψ n))) atTop (𝓝 W)) : ∃ w G, IsWeakWave C k w G ∧ W = winOf C L w G := by
  have hr := ratio_pos' C hL
  set r := C.windowVol L / C.turnVol with hrdef
  -- the norm of a weak wave in the window and over the unit piece
  have hnorm : ∀ w G, IsWeakWave C k w G → ‖winOf C L w G‖ ^ 2 = r * ‖pairOf C.unitMeasure w G‖ ^ 2 := fun w G hw => by
    obtain ⟨h₁, h₂⟩ := hw.norm_sq_winOf hL
    have e : ‖winOf C L w G‖ ^ 2 = ‖(winOf C L w G).fst‖ ^ 2 + ‖(winOf C L w G).snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
    rw [e, h₁, h₂, norm_sq_pair, norm_sq_pairOf_fst hw.isSquare_unit, norm_sq_pairOf_snd hw.isSquare_unit]
    simp only [Domain.unitMeasure]
    ring
  have hsub : ∀ w G w' G', IsWeakWave C k w G → IsWeakWave C k w' G' →
      ‖winOf C L w G - winOf C L w' G'‖ ^ 2 = r * ‖pairOf C.unitMeasure w G - pairOf C.unitMeasure w' G'‖ ^ 2 := fun w G w' G' hw hw' => by
    have h := hnorm _ _ (hw.add (hw'.smul (-1)))
    rw [winOf_eq_pairOf, pairOf_add (hw.1 L) ((hw'.smul (-1)).1 L), pairOf_smul _ (hw'.1 L), pairOf_add hw.isSquare_unit (hw'.smul (-1)).isSquare_unit,
      pairOf_smul _ hw'.isSquare_unit, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
    exact h
  have hc : CauchySeq fun n => pairOf C.unitMeasure (ψ n) (gradientC (ψ n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hW.cauchySeq (√r * ε) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    have h' := hsub _ _ _ _ (hψ m).isWeakWave (hψ n).isWeakWave
    rw [dist_eq_norm] at h ⊢
    have h2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    rw [h', mul_pow, Real.sq_sqrt hr.le] at h2
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left h2 hr.le)
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hc
  have hfV : f ∈ spaceVk C k := (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hf (Eventually.of_forall fun n => (hψ n).mem_spaceVk)
  obtain ⟨w, G, hw, h₁, h₂⟩ := exists_isWeakWave_of_mem hfV
  have hfp : f = pairOf C.unitMeasure w G := (eq_pairOf h₁ h₂).2
  refine ⟨w, G, hw, tendsto_nhds_unique hW ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf ⊢
  have h3 : ∀ n, ‖winOf C L (ψ n) (gradientC (ψ n)) - winOf C L w G‖ = √r * ‖pairOf C.unitMeasure (ψ n) (gradientC (ψ n)) - f‖ := fun n => by
    have h := hsub _ _ _ _ (hψ n).isWeakWave hw
    rw [← hfp] at h
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [h, mul_pow, Real.sq_sqrt hr.le]
  simp only [h3]
  simpa using hf.const_mul (√r)

/-- The window pairs of the smooth fields with a wavevector. -/
noncomputable def waveSpace (C : Domain) (L : ℝ) (k : ℝ × ℝ) : Submodule ℂ (WinPair C L) where
  carrier := {W | ∃ ψ, IsWaveField C k ψ ∧ W = winOf C L ψ (gradientC ψ)}
  zero_mem' := by
    refine ⟨0, isWaveField_zero C k, ?_⟩
    have h := pairOf_smul 0 ((isWaveField_zero C k).isSquare_window L)
    rw [zero_smul, zero_smul, zero_smul] at h
    rw [winOf_eq_pairOf, wave_gradientC_zero]
    exact h.symm
  add_mem' := by
    rintro _ _ ⟨ψ, hψ, rfl⟩ ⟨ψ', hψ', rfl⟩
    refine ⟨ψ + ψ', hψ.add hψ', ?_⟩
    rw [wave_gradientC_add hψ.differentiable hψ'.differentiable, winOf_eq_pairOf, winOf_eq_pairOf, winOf_eq_pairOf,
      pairOf_add (hψ.isSquare_window L) (hψ'.isSquare_window L)]
  smul_mem' := by
    rintro c _ ⟨ψ, hψ, rfl⟩
    refine ⟨c • ψ, hψ.smul c, ?_⟩
    rw [wave_gradientC_smul hψ.differentiable, winOf_eq_pairOf, winOf_eq_pairOf, pairOf_smul _ (hψ.isSquare_window L)]

/-- The production in the window is bounded by the norm of the velocity. -/
theorem exists_winEnergy_coercive (F : ShearFlow) (hF : F.Admissible) (L ν : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ W : WinPair F.domain L, ν * ‖W.snd‖ ^ 2 ≤ winEnergy F L ν W + K * ‖W.fst‖ ^ 2 := by
  obtain ⟨T, hT⟩ := exists_winForm F hF L 0
  refine ⟨‖T‖, norm_nonneg _, fun W => ?_⟩
  let W₀ : WinPair F.domain L := WithLp.toLp 2 (W.fst, 0)
  have h1 : winEnergy F L ν W = ν * ‖W.snd‖ ^ 2 + winEnergy F L 0 W₀ := by
    rw [winEnergy, winEnergy, zero_mul, zero_add]
    rfl
  have h2 : ‖W₀‖ ^ 2 = ‖W.fst‖ ^ 2 := by
    have : ‖W₀‖ ^ 2 = ‖W.fst‖ ^ 2 + ‖(0 : Lp CMat 2 (F.domain.windowMeasure L))‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
    rw [this, norm_zero]; simp
  have h3 : |winEnergy F L 0 W₀| ≤ ‖T‖ * ‖W.fst‖ ^ 2 := by
    rw [hT, ← h2]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left (T.le_opNorm W₀) (norm_nonneg W₀)]
  rw [h1]
  linarith [(abs_le.1 h3).1]

/-- The closure of the smooth fields with a wavevector, in the window. -/
theorem exists_seq_wave {L : ℝ} {W : WinPair C L} (hW : W ∈ (waveSpace C L k).topologicalClosure) :
    ∃ ψ : ℕ → Point → CVec, (∀ n, IsWaveField C k (ψ n)) ∧ Tendsto (fun n => winOf C L (ψ n) (gradientC (ψ n))) atTop (𝓝 W) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (show W ∈ closure _ from hW)
  choose ψ hψ hψu using hu
  have e : (fun n => winOf C L (ψ n) (gradientC (ψ n))) = u := funext fun n => (hψu n).symm
  exact ⟨ψ, hψ, by rw [e]; exact hlim⟩

theorem exists_weak_of_mem {L : ℝ} (hL : 0 < L) {W : WinPair C L} (hW : W ∈ (waveSpace C L k).topologicalClosure) :
    ∃ w G, IsWeakWave C k w G ∧ W = winOf C L w G := by
  obtain ⟨ψ, hψ, hlim⟩ := exists_seq_wave hW
  exact exists_weak_of_limit hL hψ hlim

/-- Bounded sequences in the closure have subsequences whose velocities converge. -/
theorem exists_subseq_fst {L : ℝ} (hL : 0 < L) (hk : C.IsWavevector k) {x : ℕ → WinPair C L} (hx : ∀ n, x n ∈ (waveSpace C L k).topologicalClosure)
    {R : ℝ} (hR : ∀ n, ‖x n‖ ≤ R) : ∃ s : ℕ → ℕ, StrictMono s ∧ CauchySeq fun n => (x (s n)).fst := by
  have happrox : ∀ n, ∃ ψ, IsWaveField C k ψ ∧ ‖winOf C L ψ (gradientC ψ) - x n‖ < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨ψ, hψ, hlim⟩ := exists_seq_wave (hx n)
    obtain ⟨m, hm⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (gt_mem_nhds (Nat.one_div_pos_of_nat (n := n)))).exists
    exact ⟨ψ m, hψ m, hm⟩
  choose ψ hψ hψx using happrox
  have hbd : ∀ n, ‖winOf C L (ψ n) (gradientC (ψ n))‖ ≤ R + 1 := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    have h2 := norm_le_norm_add_norm_sub' (winOf C L (ψ n) (gradientC (ψ n))) (x n)
    linarith [(hψx n).le, hR n]
  obtain ⟨s, hs, hc⟩ := exists_subseq_cauchy_wave C hL hk hψ hbd
  refine ⟨s, hs, ?_⟩
  set y : ℕ → Lp CVec 2 (C.windowMeasure L) := fun n => (winOf C L (ψ (s n)) (gradientC (ψ (s n)))).fst with hy
  have hdiff : Tendsto (fun n => dist (y n) (x (s n)).fst) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hs.tendsto_atTop)
    rw [dist_eq_norm]
    have e : y n - (x (s n)).fst = (winOf C L (ψ (s n)) (gradientC (ψ (s n))) - x (s n)).fst := rfl
    rw [e]
    exact (WithLp.norm_fst_le _ _).trans (hψx (s n)).le
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N₁, h₁⟩ := Metric.cauchySeq_iff.1 hc (ε / 3) (by positivity)
  obtain ⟨N₂, h₂⟩ := (hdiff.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists_forall_of_atTop
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have a₁ : dist (y n) (y (max N₁ N₂)) < ε / 3 := h₁ n ((le_max_left _ _).trans hn) (max N₁ N₂) (le_max_left _ _)
  have a₂ := h₂ n ((le_max_right _ _).trans hn)
  have a₃ := h₂ (max N₁ N₂) (le_max_right _ _)
  rw [dist_comm] at a₂
  have a₄ := dist_triangle4 (x (s n)).fst (y n) (y (max N₁ N₂)) (x (s (max N₁ N₂))).fst
  linarith

/-- A field in the closure with energy form zero is a critical disturbance of constant amplitude. -/
theorem off_eq_zero (F : ShearFlow) (hF : F.Admissible) (fam : CriticalFamily F) {L : ℝ} (hL : 0 < L) (hk : F.domain.IsWavevector k) (h0 : k ≠ 0)
    {W : WinPair F.domain L} (hW : W ∈ (waveSpace F.domain L k).topologicalClosure) (hE : winEnergy F L F.supViscosity W = 0) : fam.off L W = 0 := by
  obtain ⟨w, G, hw, hvw⟩ := exists_weak_of_mem hL hW
  by_cases hz : W = 0
  · rw [hz, map_zero]
  rw [hvw, hw.winEnergy_eq F hF hL] at hE
  have hE' : (waveEnergy F F.supViscosity w G w G).re = 0 := (mul_eq_zero.1 hE).resolve_left (ratio_pos' F.domain hL).ne'
  have hne : winOf F.domain 1 w G ≠ 0 := fun h => hz (by rw [hvw]; exact (hw.winOf_eq_zero_iff hL).2 ((hw.winOf_eq_zero_iff one_pos).1 h))
  have hKK : k ∈ fam.KK := (fam.mem_iff k).2 (mem_criticalWavevectors_of_waveEnergy F hF hk h0 hw hE' hne)
  have h₁ := pairOf_fst_ae hw.isSquare_unit
  have h₂ := pairOf_snd_ae hw.isSquare_unit
  obtain ⟨c, hc⟩ := fam.simple k hKK w G hw fun ψ hψ => by
    rw [waveEnergy_eq F hF _ h₁ h₂ (pairOf_fst_ae hψ.isSquare_unit) (pairOf_snd_ae hψ.isSquare_unit)]
    refine pairForm_eq_zero hF hk h0 hw.pairOf_mem ?_ hψ.mem_spaceVk
    rwa [waveEnergy_eq F hF _ h₁ h₂ h₁ h₂] at hE'
  have hmem : W ∈ fam.space L := by
    rw [hvw, hc L]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hKK⟩, rfl⟩)
  change W - (fam.space L).starProjection W = 0
  rw [Submodule.starProjection_eq_self_iff.2 hmem, sub_self]

/-- The symmetric form of the energy in the window. -/
theorem exists_symm_form (F : ShearFlow) (hF : F.Admissible) (L ν : ℝ) (V : Submodule ℂ (WinPair F.domain L)) [CompleteSpace V] :
    ∃ B : V →L⋆[ℂ] V →L[ℂ] ℂ, (∀ u v, B u v = conj (B v u)) ∧ ∀ v : V, (B v v).re = winEnergy F L ν v := by
  obtain ⟨T, hT⟩ := exists_winForm F hF L ν
  let S : WinPair F.domain L →L[ℂ] WinPair F.domain L := (2⁻¹ : ℂ) • (T + T.adjoint)
  let S' : V →L[ℂ] V := V.subtypeL.adjoint.comp (S.comp V.subtypeL)
  have hS : ∀ u v : WinPair F.domain L, inner ℂ u (S v) = 2⁻¹ * (inner ℂ u (T v) + inner ℂ (T u) v) := fun u v => by
    change inner ℂ u ((2⁻¹ : ℂ) • (T v + T.adjoint v)) = _
    rw [inner_smul_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  have hS' : ∀ u v : V, formOf S' u v = 2⁻¹ * (inner ℂ (u : WinPair F.domain L) (T v) + inner ℂ (T u) (v : WinPair F.domain L)) := fun u v => by
    rw [formOf_apply, ← hS]
    exact ContinuousLinearMap.adjoint_inner_right V.subtypeL u (S v)
  refine ⟨formOf S', fun u v => ?_, fun v => ?_⟩
  · rw [hS', hS', map_mul, map_add, inner_conj_symm, inner_conj_symm, map_inv₀, map_ofNat, add_comm]
  · rw [hS', hT, ← inner_conj_symm (T _) _, Complex.add_conj]
    simp

/-- The gap of a nonnegative form on a closed subspace. -/
theorem gap_of_submodule {E H H' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup H'] [NormedSpace ℂ H'] (V : Submodule ℂ E) (hV : IsClosed (V : Set E)) (J : E →L[ℂ] H)
    (hJ : ∀ x : ℕ → E, (∀ n, x n ∈ V) → ∀ R, (∀ n, ‖x n‖ ≤ R) → ∃ s : ℕ → ℕ, StrictMono s ∧ CauchySeq fun n => J (x (s n)))
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ) (hsymm : ∀ u v, B u v = conj (B v u)) (Q : E → ℝ) (hQ : ∀ v : V, (B v v).re = Q v) (hnonneg : ∀ v ∈ V, 0 ≤ Q v)
    {c K : ℝ} (hc : 0 < c) (hcoer : ∀ v ∈ V, c * ‖v‖ ^ 2 ≤ Q v + K * ‖J v‖ ^ 2) (T : E →L[ℂ] H') (hT : ∀ v ∈ V, Q v = 0 → T v = 0) :
    ∃ M > 0, ∀ v ∈ V, ‖T v‖ ^ 2 ≤ M * Q v := by
  haveI : CompleteSpace V := hV.completeSpace_coe
  obtain ⟨M, hM, h⟩ := Periods.exists_gap (J.comp V.subtypeL) (fun x ⟨R, hR⟩ => hJ (fun n => x n) (fun n => (x n).2) R hR) B hsymm
    (fun v => by rw [hQ]; exact hnonneg v v.2) hc (C := K) (fun v => by rw [hQ]; exact hcoer v v.2) (T.comp V.subtypeL)
    (fun v hv => hT v v.2 (by rwa [hQ] at hv))
  exact ⟨M, hM, fun v hv => by have := h ⟨v, hv⟩; rwa [hQ] at this⟩

theorem coercive_fst (F : ShearFlow) {L K : ℝ} (hK : ∀ W : WinPair F.domain L, F.supViscosity * ‖W.snd‖ ^ 2 ≤ winEnergy F L F.supViscosity W + K * ‖W.fst‖ ^ 2)
    (W : WinPair F.domain L) : F.supViscosity * ‖W‖ ^ 2 ≤ winEnergy F L F.supViscosity W + (K + F.supViscosity) * ‖W.fst‖ ^ 2 := by
  have h2 : ‖W‖ ^ 2 = ‖W.fst‖ ^ 2 + ‖W.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 W
  rw [h2]
  linarith [hK W]

/-- At one wavevector the energy form controls the part of the field that is orthogonal to the critical disturbances. -/
theorem same_wave_estimate (F : ShearFlow) (hF : F.Admissible) (hpos : 0 < F.supViscosity) (fam : CriticalFamily F) {L : ℝ} (hL : 0 < L)
    {k : ℝ × ℝ} (hk : F.domain.IsWavevector k) (h0 : k ≠ 0) :
    ∃ M > 0, ∀ ψ, IsWaveField F.domain k ψ →
      ‖fam.off L (winOf F.domain L ψ (gradientC ψ))‖ ^ 2 ≤ M * winEnergy F L F.supViscosity (winOf F.domain L ψ (gradientC ψ)) := by
  obtain ⟨K, -, hK⟩ := exists_winEnergy_coercive F hF L F.supViscosity
  have hcl : IsClosed ((waveSpace F.domain L k).topologicalClosure : Set (WinPair F.domain L)) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace (waveSpace F.domain L k).topologicalClosure := hcl.completeSpace_coe
  obtain ⟨B, hsymm, hself⟩ := exists_symm_form F hF L F.supViscosity (waveSpace F.domain L k).topologicalClosure
  have hnonneg : ∀ W ∈ (waveSpace F.domain L k).topologicalClosure, 0 ≤ winEnergy F L F.supViscosity W := fun W hW => by
    obtain ⟨w, G, hw, hv⟩ := exists_weak_of_mem hL hW
    rw [hv, hw.winEnergy_eq F hF hL]
    exact mul_nonneg (ratio_pos' F.domain hL).le (waveEnergy_nonneg F hF hk h0 hw)
  obtain ⟨M, hM, hest⟩ := gap_of_submodule _ hcl (WithLp.fstL 2 ℂ (Lp CVec 2 (F.domain.windowMeasure L)) (Lp CMat 2 (F.domain.windowMeasure L)))
    (fun x hx R hR => exists_subseq_fst hL hk hx hR) B hsymm (winEnergy F L F.supViscosity) hself hnonneg hpos (K := K + F.supViscosity)
    (fun W _ => coercive_fst F hK W) (fam.off L) (fun W hW hE => off_eq_zero F hF fam hL hk h0 hW hE)
  exact ⟨M, hM, fun ψ hψ => hest _ (Submodule.le_topologicalClosure _ ⟨ψ, hψ, rfl⟩)⟩

end ShearStability
