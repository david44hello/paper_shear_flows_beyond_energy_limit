-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Retune
public import ShearStability.Periods.WavePoincare

/-!
# How the fields with one wavevector depend on the wavevector
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

namespace NearWave

open Retune

variable {C : Domain}

theorem window_abs_le {C : Domain} {L : ℝ} {p : Point} (hp : p ∈ C.window L) : |p.1| ≤ max L 1 ∧ |p.2.2| ≤ max L 1 := by
  obtain ⟨h1, -, h3⟩ := C.window_subset_box L hp
  exact ⟨hp.1.le.trans (le_max_left _ _), abs_le.2 ⟨h3.1.le, h3.2⟩⟩

theorem exists_bound_window {E : Type*} [NormedAddCommGroup E] (C : Domain) (L : ℝ) {f : Point → E} (hf : Continuous f) :
    ∃ A, 0 ≤ A ∧ ∀ p ∈ C.window L, ‖f p‖ ≤ A := by
  obtain ⟨A, hA⟩ := ((isCompact_Icc (a := -L) (b := L)).prod ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -(max L 1)) (b := max L 1)))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max A 0, le_max_right _ _, fun p hp => (hA p ?_).trans (le_max_left _ _)⟩
  obtain ⟨h1, h2, h3⟩ := C.window_subset_box L hp
  exact ⟨Ioc_subset_Icc_self h1, Ioc_subset_Icc_self h2, Ioc_subset_Icc_self h3⟩

theorem angular_eq_of_dist_lt {k k₀ : ℝ × ℝ} (hk : C.IsWavevector k) (hk₀ : C.IsWavevector k₀) (hC : C.IsPipe) (h : dist k k₀ < 1) : k.2 = k₀.2 := by
  obtain ⟨m, hm⟩ := hk hC
  obtain ⟨n, hn⟩ := hk₀ hC
  have h1 : |k.2 - k₀.2| < 1 := by
    rw [← Real.dist_eq]
    exact (le_max_right _ _).trans_lt h
  rw [hm, hn] at h1 ⊢
  have h2 : |m - n| < 1 := by exact_mod_cast h1
  have h3 : m = n := by rw [Int.abs_lt_one_iff] at h2; omega
  rw [h3]

/-- If a corrector exists for the wavevector `k₀`, the fields depend continuously on the wavevector near `k₀`. -/
theorem exists_near_of_corrector (L : ℝ) {k₀ : ℝ × ℝ} (hk₀ : C.IsWavevector k₀) {c : Point → CVec} (hc : ContDiff ℝ ∞ c)
    (h₀ : ∀ h p, c (p + (h, 0, 0)) = c p) (h₂ : ¬ C.IsPipe → ∀ h p, c (p + (0, 0, h)) = c p)
    (h₁ : C.IsPipe → ∀ ϑ p, c (rotatePoint ϑ p) = rotateVec ϑ (c p))
    (hdiv : ∀ k, (C.IsPipe → k.2 = k₀.2) → ∀ ψ, IsWaveField C k ψ → ∀ p,
      ∑ j, (divPart k₀ k (ψ p) * fderiv ℝ c p (axis j) j + divPart k₀ k (fderiv ℝ ψ p (axis j)) * c p j) +
        Complex.I * (((k₀.1 - k.1 : ℝ) : ℂ) * c p 0 + ((k₀.2 - k.2 : ℝ) : ℂ) * c p 2) * divPart k₀ k (ψ p) = Complex.I * divPart k₀ k (ψ p)) :
    ∃ r > 0, ∃ K > 0, ∀ k, C.IsWavevector k → dist k k₀ < r → ∀ ψ, IsWaveField C k ψ → ∃ ψ', IsWaveField C k₀ ψ' ∧
      ‖winOf C L ψ (gradientC ψ) - winOf C L ψ' (gradientC ψ')‖ ≤ K * dist k k₀ * ‖winOf C L ψ (gradientC ψ)‖ := by
  obtain ⟨A₁, hA₁, hb₁⟩ := exists_bound_window C L hc.continuous
  have hc' : ∀ j : Fin 3, Continuous fun p => fderiv ℝ c p (axis j) := fun j =>
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  choose A₂ hA₂ hb₂ using fun j => exists_bound_window C L (hc' j)
  set A := A₁ + ∑ j, A₂ j with hA
  have hs : 0 ≤ ∑ j, A₂ j := Finset.sum_nonneg fun j _ => hA₂ j
  have hA0 : 0 ≤ A := by positivity
  have hA2 : ∀ j, A₂ j ≤ A := fun j => (Finset.single_le_sum (f := A₂) (fun j _ => hA₂ j) (Finset.mem_univ j)).trans (by linarith)
  set B := max L 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  set Q := 2 * B + 8 * A + 2 with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨1, one_pos, 4 * Q, by positivity, fun k hk hd ψ hψ => ?_⟩
  have hkp : C.IsPipe → k.2 = k₀.2 := fun hC => angular_eq_of_dist_lt hk hk₀ hC hd
  have hwave := isWaveField_retune hψ hkp hc h₀ h₂ h₁ (hdiv k hkp ψ hψ)
  refine ⟨_, hwave, ?_⟩
  set δ := dist k k₀ with hδ
  have hδ0 : 0 ≤ δ := dist_nonneg
  have key := norm_winOf_sub_le (C := C) (L := L) hψ.smooth hwave.smooth (ε := 2 * Q * δ) (by positivity) (fun p hp => ?_) fun p hp => ?_
  · refine key.trans_eq ?_
    ring
  · obtain ⟨h1, h2⟩ := window_abs_le hp
    refine (norm_retune_sub_le hB1 hA0 h1 h2 ((hb₁ p hp).trans (by linarith))).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hδ0) (norm_nonneg _)
    rw [hQ]; nlinarith
  · obtain ⟨h1, h2⟩ := window_abs_le hp
    set u := ‖ψ p‖
    set v := ‖gradientC ψ p‖
    have hu : 0 ≤ u := norm_nonneg _
    have hv : 0 ≤ v := norm_nonneg _
    have hrow : ∀ j, ‖fderiv ℝ ψ p (axis j) - fderiv ℝ (retune k₀ k c ψ) p (axis j)‖ ≤ Q * δ * (u + v) := fun j => by
      refine (norm_fderiv_retune_sub_le hc hψ.smooth hB1 hA0 h1 h2 ((hb₁ p hp).trans (by linarith)) j ((hb₂ j p hp).trans (hA2 j)) hd.le).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (norm_fderiv_axis_le hψ.differentiable p j)) (by positivity)
    refine le_of_sq_le_sq ?_ (by positivity)
    have e : ‖gradientC ψ p - gradientC (retune k₀ k c ψ) p‖ ^ 2 =
        ∑ j, ‖fderiv ℝ ψ p (axis j) - fderiv ℝ (retune k₀ k c ψ) p (axis j)‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, PiLp.sub_apply, gradientC_row hψ.differentiable, gradientC_row hwave.differentiable]
    rw [e, Fin.sum_univ_three]
    have q := fun j => pow_le_pow_left₀ (norm_nonneg _) (hrow j) 2
    nlinarith [q 0, q 1, q 2, sq_nonneg (Q * δ * (u + v))]

/-- The corrector of the channel, and of the pipe for fields that do not turn. -/
theorem exists_near_of_const (L : ℝ) {k₀ : ℝ × ℝ} (hk₀ : C.IsWavevector k₀) (c₀ : CVec) (h1 : c₀ 1 = 0) (h2 : C.IsPipe → c₀ 2 = 0)
    (hsum : c₀ 0 * k₀.1 + c₀ 2 * k₀.2 = 1) :
    ∃ r > 0, ∃ K > 0, ∀ k, C.IsWavevector k → dist k k₀ < r → ∀ ψ, IsWaveField C k ψ → ∃ ψ', IsWaveField C k₀ ψ' ∧
      ‖winOf C L ψ (gradientC ψ) - winOf C L ψ' (gradientC ψ')‖ ≤ K * dist k k₀ * ‖winOf C L ψ (gradientC ψ)‖ := by
  refine exists_near_of_corrector L hk₀ (c := fun _ => c₀) contDiff_const (fun _ _ => rfl) (fun _ _ _ => rfl) (fun hC ϑ p => ?_)
    fun k _ ψ hψ p => ?_
  · ext i
    fin_cases i <;> simp [rotateVec, h1, h2 hC]
  · have e0 : divPart k₀ k (fderiv ℝ ψ p (axis 0)) = Complex.I * k.1 * divPart k₀ k (ψ p) := by rw [hψ.fderiv_stream, divPart_smul]
    have e2 : divPart k₀ k (fderiv ℝ ψ p (axis 2)) * c₀ 2 = Complex.I * k.2 * divPart k₀ k (ψ p) * c₀ 2 := by
      by_cases hC : C.IsPipe
      · rw [h2 hC, mul_zero, mul_zero]
      · rw [hψ.fderiv_span hC, divPart_smul]
    simp only [Fin.sum_univ_three, fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, PiLp.zero_apply, mul_zero, zero_add, h1, add_zero]
    rw [e0, e2]
    push_cast
    linear_combination (Complex.I * divPart k₀ k (ψ p)) * hsum

/-- The corrector of the pipe for fields that turn. -/
noncomputable def turning (m : ℝ) : Point →L[ℝ] CVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 ![0, ((-(p.2.2 / m) : ℝ) : ℂ), ((p.2.1 / m : ℝ) : ℂ)]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun a p => by
        ext i
        fin_cases i <;> simp <;> ring }

theorem turning_apply (m : ℝ) (p : Point) : turning m p = WithLp.toLp 2 ![0, ((-(p.2.2 / m) : ℝ) : ℂ), ((p.2.1 / m : ℝ) : ℂ)] := rfl

theorem exists_near_of_turning (L : ℝ) {k₀ : ℝ × ℝ} (hk₀ : C.IsWavevector k₀) (hC : C.IsPipe) (h0 : k₀.2 ≠ 0) :
    ∃ r > 0, ∃ K > 0, ∀ k, C.IsWavevector k → dist k k₀ < r → ∀ ψ, IsWaveField C k ψ → ∃ ψ', IsWaveField C k₀ ψ' ∧
      ‖winOf C L ψ (gradientC ψ) - winOf C L ψ' (gradientC ψ')‖ ≤ K * dist k k₀ * ‖winOf C L ψ (gradientC ψ)‖ := by
  refine exists_near_of_corrector L hk₀ (c := turning k₀.2) (turning k₀.2).contDiff (fun h p => ?_) (fun h => absurd hC h) (fun _ ϑ p => ?_)
    fun k hk ψ hψ p => ?_
  · simp [turning_apply]
  · rw [turning_apply, turning_apply]
    ext i
    fin_cases i <;> simp [rotateVec, rotatePoint] <;> ring
  · have hk' := hk hC
    have h0' : (k₀.2 : ℂ) ≠ 0 := by exact_mod_cast h0
    have hang := congrArg (divPart k₀ k) (hψ.fderiv_angle hC p)
    have hspin : divPart k₀ k (spin (ψ p)) = 0 := by simp [divPart, spin, hk']
    have hadd : ∀ f g : CVec, divPart k₀ k (f + g) = divPart k₀ k f + divPart k₀ k g := fun f g => by
      simp only [divPart, PiLp.add_apply]; ring
    have hreal : ∀ (a : ℝ) (f : CVec), divPart k₀ k (a • f) = a * divPart k₀ k f := fun a f => by
      simp only [divPart, PiLp.smul_apply, Complex.real_smul]; ring
    rw [hadd, hadd, hreal, hreal, divPart_smul, hspin, add_zero] at hang
    have e : ∀ j, fderiv ℝ (turning k₀.2) p (axis j) = turning k₀.2 (axis j) := fun j => by rw [ContinuousLinearMap.fderiv]
    have a1 : (axis 1).2.2 = 0 := by simp [axis]
    have a2 : (axis 2).2.1 = 0 := by simp [axis]
    rw [hk'] at hang
    simp only [Fin.sum_univ_three, e, turning_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a1, a2, hk', sub_self]
    push_cast at hang ⊢
    field_simp
    linear_combination hang

end NearWave

/-- Near a wavevector `k₀ ≠ 0` every field with wavevector `k` is close to a field with wavevector `k₀`. -/
theorem exists_near_wave (C : Domain) {L : ℝ} (hL : 0 < L) {k₀ : ℝ × ℝ} (hk₀ : C.IsWavevector k₀) (h0 : k₀ ≠ 0) :
    ∃ r > 0, ∃ K > 0, ∀ k, C.IsWavevector k → dist k k₀ < r → ∀ ψ, IsWaveField C k ψ → ∃ ψ', IsWaveField C k₀ ψ' ∧
      ‖winOf C L ψ (gradientC ψ) - winOf C L ψ' (gradientC ψ')‖ ≤ K * dist k k₀ * ‖winOf C L ψ (gradientC ψ)‖ := by
  by_cases hC : C.IsPipe
  · by_cases h2 : k₀.2 = 0
    · have h1 : (k₀.1 : ℂ) ≠ 0 := by
        have : k₀.1 ≠ 0 := fun h1 => h0 (Prod.ext h1 h2)
        exact_mod_cast this
      refine NearWave.exists_near_of_const L hk₀ (WithLp.toLp 2 ![(k₀.1 : ℂ)⁻¹, 0, 0]) (by simp) (fun _ => by simp) ?_
      simp [h1]
    · exact NearWave.exists_near_of_turning L hk₀ hC h2
  · have hn : k₀.1 ^ 2 + k₀.2 ^ 2 ≠ 0 := fun h => by
      have a1 : k₀.1 ^ 2 = 0 := by nlinarith [sq_nonneg k₀.1, sq_nonneg k₀.2]
      have a2 : k₀.2 ^ 2 = 0 := by nlinarith [sq_nonneg k₀.1, sq_nonneg k₀.2]
      exact h0 (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 a1) (pow_eq_zero_iff two_ne_zero |>.1 a2))
    have hn' : (k₀.1 : ℂ) ^ 2 + (k₀.2 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hn
    refine NearWave.exists_near_of_const L hk₀ (WithLp.toLp 2 ![(k₀.1 : ℂ) / ((k₀.1 : ℂ) ^ 2 + (k₀.2 : ℂ) ^ 2), 0, (k₀.2 : ℂ) / ((k₀.1 : ℂ) ^ 2 + (k₀.2 : ℂ) ^ 2)])
      (by simp) (fun h => absurd h hC) ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val]
    field_simp

/-- The dissipation controls the norm, also for fields without a wavevector. -/
theorem norm_winOf_le_of_smooth {C : Domain} {φ : Point → CVec} (hφ : ContDiff ℝ ∞ φ) (hz : ∃ ρ < 1, ∀ p, ρ ≤ C.height p → φ p = 0) (L : ℝ) :
    ∫ p in C.window L, ‖φ p‖ ^ 2 ≤ 4 * ∫ p in C.window L, ‖gradientC φ p‖ ^ 2 := by
  have h1 := lintegral_window_sq_le hφ hz L
  have hm1 : MemLp φ 2 (C.windowMeasure L) := memLp_window_of_continuous C L hφ.continuous
  have hm2 : MemLp (gradientC φ) 2 (C.windowMeasure L) := memLp_window_of_continuous C L (wave_continuous_gradientC hφ)
  have e : ∀ {E : Type} [NormedAddCommGroup E] {f : Point → E}, MemLp f 2 (C.windowMeasure L) →
      ∫⁻ p, ‖f p‖ₑ ^ 2 ∂C.windowMeasure L = ENNReal.ofReal (∫ p, ‖f p‖ ^ 2 ∂C.windowMeasure L) := by
    intro E _ f hf
    rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (by norm_num)) (Eventually.of_forall fun p => by positivity)]
    refine lintegral_congr fun p => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  change ∫⁻ p, ‖φ p‖ₑ ^ 2 ∂C.windowMeasure L ≤ 4 * ∫⁻ p, ‖gradientC φ p‖ₑ ^ 2 ∂C.windowMeasure L at h1
  rw [e hm1, e hm2, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (integral_nonneg fun p => by positivity))).1 h1

theorem IsWaveField.isSquare_win {C : Domain} {k : ℝ × ℝ} {ψ : Point → CVec} (hψ : IsWaveField C k ψ) (L : ℝ) :
    IsSquare (C.windowMeasure L) ψ (gradientC ψ) :=
  ⟨memLp_window_of_continuous C L hψ.smooth.continuous, memLp_window_of_continuous C L (wave_continuous_gradientC hψ.smooth)⟩

/-- The dissipation controls the norm of the fields with one wavevector. -/
theorem IsWaveField.norm_winOf_le {C : Domain} {k : ℝ × ℝ} {ψ : Point → CVec} (hψ : IsWaveField C k ψ) (L : ℝ) :
    ‖(winOf C L ψ (gradientC ψ)).fst‖ ≤ 2 * ‖(winOf C L ψ (gradientC ψ)).snd‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [winOf_eq_pairOf, mul_pow, norm_sq_pairOf_fst (hψ.isSquare_win L), norm_sq_pairOf_snd (hψ.isSquare_win L)]
  have h := norm_winOf_le_of_smooth hψ.smooth hψ.zero_near_walls L
  simp only [Domain.windowMeasure]
  linarith

namespace NearWave

open Retune

variable {C : Domain} {k : ℝ × ℝ} {ψ : Point → CVec}

/-! ## Small wavevectors -/

/-- The component of the velocity normal to the walls, times the gradient of the wall coordinate. -/
noncomputable def normal (C : Domain) (ψ : Point → CVec) (p : Point) : ℂ := ∑ j, ψ p j * (partialD j C.wallCoord p : ℂ)

theorem normal_channel (hC : ¬ C.IsPipe) (ψ : Point → CVec) : normal C ψ = fun p => ψ p 1 := by
  funext p
  have h : ∀ j, partialD j C.wallCoord p = (axis j).2.1 := fun j => by
    cases C <;> first | exact absurd trivial hC | exact partialD_snd_fst j p
  simp [normal, h, Fin.sum_univ_three, axis]

theorem normal_pipe (hC : C.IsPipe) (ψ : Point → CVec) : normal C ψ = fun p => 2 * ((p.2.1 : ℂ) * ψ p 1 + (p.2.2 : ℂ) * ψ p 2) := by
  funext p
  have h : ∀ j, partialD j C.wallCoord p = 2 * p.2.1 * (axis j).2.1 + 2 * p.2.2 * (axis j).2.2 := fun j => by
    cases C <;> first | exact hC.elim | exact partialD_radius_sq j p
  simp [normal, h, Fin.sum_univ_three, axis]
  ring

theorem contDiff_normal (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (normal C ψ) := by
  have h : ∀ i, ContDiff ℝ ∞ fun p => ψ p i := fun i => (contDiff_piLp 2).1 hψ i
  by_cases hC : C.IsPipe
  · rw [normal_pipe hC]
    exact contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul (h 1)).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).mul (h 2)))
  · rw [normal_channel hC]
    exact h 1

theorem hasDerivAt_component (hψ : Differentiable ℝ ψ) (p v : Point) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => ψ (p + t • v) i) (fderiv ℝ ψ p v i) 0 :=
  ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line hψ p v)

/-- For small wavevectors the normal component varies slowly. -/
theorem sum_fderiv_normal_le (hψ : IsWaveField C k ψ) (hkp : C.IsPipe → k.2 = 0) {p : Point} (hp : p ∈ C.region) (hy : p.2.1 ≠ 0) :
    ∑ j, ‖fderiv ℝ (normal C ψ) p (axis j)‖ ^ 2 ≤ 8 * ‖k‖ ^ 2 * ‖ψ p‖ ^ 2 := by
  have hk1 : |k.1| ≤ ‖k‖ := le_max_left _ _
  have hk2 : |k.2| ≤ ‖k‖ := le_max_right _ _
  have hk1' : k.1 ^ 2 ≤ ‖k‖ ^ 2 := by rw [← sq_abs]; gcongr
  have hk2' : k.2 ^ 2 ≤ ‖k‖ ^ 2 := by rw [← sq_abs]; gcongr
  have hnorm : ‖ψ p‖ ^ 2 = ‖ψ p 0‖ ^ 2 + ‖ψ p 1‖ ^ 2 + ‖ψ p 2‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hdn : Differentiable ℝ (normal C ψ) := (contDiff_normal hψ.smooth).differentiable (by simp)
  have hdiv := hψ.divergence_row p
  have h0 := hψ.fderiv_stream p
  rw [Fin.sum_univ_three] at hdiv
  have hdiv0 : fderiv ℝ ψ p (axis 0) 0 = Complex.I * k.1 * ψ p 0 := by rw [h0]; rfl
  by_cases hC : C.IsPipe
  · have hk0 := hkp hC
    set y := p.2.1
    set z := p.2.2
    set u := fderiv ℝ ψ p (axis 1)
    set w := fderiv ℝ ψ p (axis 2)
    have hr : y ^ 2 + z ^ 2 ≤ 1 := by
      have hh : C.height p < 1 := hp
      have hh' : √(p.2.1 ^ 2 + p.2.2 ^ 2) < 1 := by cases C <;> first | exact hC.elim | exact hh
      exact (sqrt_lt_one_iff.1 hh').le
    have hder : ∀ v : Point, fderiv ℝ (normal C ψ) p v =
        2 * (((v.2.1 : ℂ) * ψ p 1 + (y : ℂ) * fderiv ℝ ψ p v 1) + ((v.2.2 : ℂ) * ψ p 2 + (z : ℂ) * fderiv ℝ ψ p v 2)) := fun v => by
      have a1 := hasDerivAt_line hdn p v
      have a2 : HasDerivAt (fun t : ℝ => ((p + t • v).2.1 : ℂ)) (v.2.1 : ℂ) 0 := by
        have : HasDerivAt (fun t : ℝ => p.2.1 + t * v.2.1) v.2.1 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add p.2.1
        exact this.ofReal_comp
      have a3 : HasDerivAt (fun t : ℝ => ((p + t • v).2.2 : ℂ)) (v.2.2 : ℂ) 0 := by
        have : HasDerivAt (fun t : ℝ => p.2.2 + t * v.2.2) v.2.2 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add p.2.2
        exact this.ofReal_comp
      have a4 := ((a2.mul (hasDerivAt_component hψ.differentiable p v 1)).add (a3.mul (hasDerivAt_component hψ.differentiable p v 2))).const_mul (2 : ℂ)
      rw [normal_pipe hC] at a1 ⊢
      have a5 := a1.unique a4
      simpa only [zero_smul, add_zero] using a5
    have hang := hψ.fderiv_angle hC p
    rw [hk0] at hang
    have g1 : -(z : ℂ) * u 1 + (y : ℂ) * w 1 = -ψ p 2 := by
      have := congrArg (fun f : CVec => f 1) hang
      simpa [spin] using this
    have g2 : -(z : ℂ) * u 2 + (y : ℂ) * w 2 = ψ p 1 := by
      have := congrArg (fun f : CVec => f 2) hang
      simpa [spin] using this
    have d0 : fderiv ℝ (normal C ψ) p (axis 0) = 2 * (Complex.I * k.1 * ((y : ℂ) * ψ p 1 + (z : ℂ) * ψ p 2)) := by
      rw [hder, h0]
      simp [axis]; ring
    have b1 : (axis 1).2.1 = 1 ∧ (axis 1).2.2 = 0 := by simp [axis]
    have b2 : (axis 2).2.1 = 0 ∧ (axis 2).2.2 = 1 := by simp [axis]
    have d1 : fderiv ℝ (normal C ψ) p (axis 1) = 2 * (ψ p 1 + (y : ℂ) * u 1 + (z : ℂ) * u 2) := by
      rw [hder, b1.1, b1.2]
      push_cast; ring
    have d2 : fderiv ℝ (normal C ψ) p (axis 2) = 2 * ((y : ℂ) * w 1 + ψ p 2 + (z : ℂ) * w 2) := by
      rw [hder, b2.1, b2.2]
      push_cast; ring
    set P := ψ p 1 + (y : ℂ) * u 1 + (z : ℂ) * u 2
    set Q := (y : ℂ) * w 1 + ψ p 2 + (z : ℂ) * w 2
    have e1 : (y : ℂ) * P + (z : ℂ) * Q = -((y : ℂ) ^ 2 + (z : ℂ) ^ 2) * (Complex.I * k.1 * ψ p 0) := by
      rw [hdiv0] at hdiv
      linear_combination ((y : ℂ) ^ 2 + (z : ℂ) ^ 2) * hdiv + (z : ℂ) * g1 - (y : ℂ) * g2
    have e2 : -(z : ℂ) * P + (y : ℂ) * Q = 0 := by
      linear_combination (y : ℂ) * g1 + (z : ℂ) * g2
    have hr0 : 0 < y ^ 2 + z ^ 2 := by positivity
    have e3 : (y ^ 2 + z ^ 2) * (‖P‖ ^ 2 + ‖Q‖ ^ 2) = ‖(y : ℂ) * P + (z : ℂ) * Q‖ ^ 2 + ‖-(z : ℂ) * P + (y : ℂ) * Q‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
      ring
    have e4 : ‖(y : ℂ) * P + (z : ℂ) * Q‖ ^ 2 = (y ^ 2 + z ^ 2) ^ 2 * (k.1 ^ 2 * ‖ψ p 0‖ ^ 2) := by
      have hc : -((y : ℂ) ^ 2 + (z : ℂ) ^ 2) = ((-(y ^ 2 + z ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [e1, hc, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    have e5 : ‖P‖ ^ 2 + ‖Q‖ ^ 2 = (y ^ 2 + z ^ 2) * (k.1 ^ 2 * ‖ψ p 0‖ ^ 2) := by
      rw [e2, norm_zero, e4] at e3
      refine mul_left_cancel₀ hr0.ne' (e3.trans ?_)
      ring
    have e6 : ‖(y : ℂ) * ψ p 1 + (z : ℂ) * ψ p 2‖ ^ 2 ≤ ‖ψ p 1‖ ^ 2 + ‖ψ p 2‖ ^ 2 := by
      have hs : ‖(y : ℂ) * ψ p 1 + (z : ℂ) * ψ p 2‖ ^ 2 + ‖-(z : ℂ) * ψ p 1 + (y : ℂ) * ψ p 2‖ ^ 2 = (y ^ 2 + z ^ 2) * (‖ψ p 1‖ ^ 2 + ‖ψ p 2‖ ^ 2) := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
        ring
      nlinarith [sq_nonneg ‖-(z : ℂ) * ψ p 1 + (y : ℂ) * ψ p 2‖, sq_nonneg ‖ψ p 1‖, sq_nonneg ‖ψ p 2‖]
    have e7 : ‖Complex.I * k.1 * ((y : ℂ) * ψ p 1 + (z : ℂ) * ψ p 2)‖ ^ 2 ≤ k.1 ^ 2 * (‖ψ p 1‖ ^ 2 + ‖ψ p 2‖ ^ 2) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left e6 (sq_nonneg _)
    have e8 : (y ^ 2 + z ^ 2) * (k.1 ^ 2 * ‖ψ p 0‖ ^ 2) ≤ 1 * (k.1 ^ 2 * ‖ψ p 0‖ ^ 2) := mul_le_mul_of_nonneg_right hr (by positivity)
    have e9 : ∀ a : ℂ, ‖2 * a‖ ^ 2 = 4 * ‖a‖ ^ 2 := fun a => by rw [norm_mul, mul_pow]; norm_num
    rw [Fin.sum_univ_three, d0, d1, d2, e9, e9, e9, hnorm]
    have e10 := mul_le_mul_of_nonneg_right hk1' (by positivity : 0 ≤ ‖ψ p 0‖ ^ 2 + ‖ψ p 1‖ ^ 2 + ‖ψ p 2‖ ^ 2)
    nlinarith [sq_nonneg ‖k‖, sq_nonneg k.1]
  · have hder : ∀ v : Point, fderiv ℝ (normal C ψ) p v = fderiv ℝ ψ p v 1 := fun v => by
      have a1 := hasDerivAt_line hdn p v
      rw [normal_channel hC] at a1 ⊢
      exact a1.unique (hasDerivAt_component hψ.differentiable p v 1)
    have h2 := hψ.fderiv_span hC p
    have hdiv2 : fderiv ℝ ψ p (axis 2) 2 = Complex.I * k.2 * ψ p 2 := by rw [h2]; rfl
    have d0 : ‖fderiv ℝ ψ p (axis 0) 1‖ ^ 2 = k.1 ^ 2 * ‖ψ p 1‖ ^ 2 := by
      rw [h0, PiLp.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have d2 : ‖fderiv ℝ ψ p (axis 2) 1‖ ^ 2 = k.2 ^ 2 * ‖ψ p 1‖ ^ 2 := by
      rw [h2, PiLp.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have d1 : ‖fderiv ℝ ψ p (axis 1) 1‖ ^ 2 ≤ 2 * (k.1 ^ 2 * ‖ψ p 0‖ ^ 2) + 2 * (k.2 ^ 2 * ‖ψ p 2‖ ^ 2) := by
      rw [hdiv0, hdiv2] at hdiv
      have e : fderiv ℝ ψ p (axis 1) 1 = -(Complex.I * k.1 * ψ p 0 + Complex.I * k.2 * ψ p 2) := by linear_combination hdiv
      have n1 : ‖Complex.I * k.1 * ψ p 0‖ ^ 2 = k.1 ^ 2 * ‖ψ p 0‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have n2 : ‖Complex.I * k.2 * ψ p 2‖ ^ 2 = k.2 ^ 2 * ‖ψ p 2‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [e, norm_neg, ← n1, ← n2]
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (Complex.I * k.1 * ψ p 0) (Complex.I * k.2 * ψ p 2)) 2
      nlinarith [sq_nonneg (‖Complex.I * k.1 * ψ p 0‖ - ‖Complex.I * k.2 * ψ p 2‖)]
    rw [Fin.sum_univ_three, hder, hder, hder, d0, d2, hnorm]
    have q0 := sq_nonneg ‖ψ p 0‖
    have q1 := sq_nonneg ‖ψ p 1‖
    have q2 := sq_nonneg ‖ψ p 2‖
    nlinarith [mul_le_mul_of_nonneg_right hk1' q0, mul_le_mul_of_nonneg_right hk1' q1, mul_le_mul_of_nonneg_right hk2' q1,
      mul_le_mul_of_nonneg_right hk2' q2, mul_nonneg (sq_nonneg ‖k‖) q0, mul_nonneg (sq_nonneg ‖k‖) q1, mul_nonneg (sq_nonneg ‖k‖) q2]

/-- For small wavevectors the normal component is small. -/
theorem integral_normal_le (hψ : IsWaveField C k ψ) (hkp : C.IsPipe → k.2 = 0) (L : ℝ) :
    ∫ p in C.window L, ‖normal C ψ p‖ ^ 2 ≤ 32 * ‖k‖ ^ 2 * ∫ p in C.window L, ‖ψ p‖ ^ 2 := by
  let e₀ : CVec := EuclideanSpace.single 0 1
  have hn := contDiff_normal (C := C) hψ.smooth
  have hφ : ContDiff ℝ ∞ fun p => normal C ψ p • e₀ := hn.smul contDiff_const
  have hz : ∃ ρ < 1, ∀ p, ρ ≤ C.height p → normal C ψ p • e₀ = 0 := by
    obtain ⟨ρ, hρ, h⟩ := hψ.zero_near_walls
    exact ⟨ρ, hρ, fun p hp => by simp [normal, h p hp]⟩
  have he : ‖e₀‖ = 1 := by simp [e₀]
  have hrow : ∀ p j, fderiv ℝ (fun p => normal C ψ p • e₀) p (axis j) = fderiv ℝ (normal C ψ) p (axis j) • e₀ := fun p j =>
    (hasDerivAt_line (hφ.differentiable (by simp)) p (axis j)).unique ((hasDerivAt_line (hn.differentiable (by simp)) p (axis j)).smul_const e₀)
  have hgrad : ∀ p, ‖gradientC (fun p => normal C ψ p • e₀) p‖ ^ 2 = ∑ j, ‖fderiv ℝ (normal C ψ) p (axis j)‖ ^ 2 := fun p => by
    rw [norm_sq_gradientC (hφ.differentiable (by simp))]
    exact Finset.sum_congr rfl fun j _ => by rw [hrow, norm_smul, he, mul_one]
  have h1 := norm_winOf_le_of_smooth hφ hz L
  have i1 : Integrable (fun p => ‖ψ p‖ ^ 2) (C.windowMeasure L) := (hψ.isSquare_win L).1.integrable_norm_pow (by norm_num)
  have i2 : Integrable (fun p => ‖gradientC (fun p => normal C ψ p • e₀) p‖ ^ 2) (C.windowMeasure L) :=
    (memLp_window_of_continuous C L (wave_continuous_gradientC hφ)).integrable_norm_pow (by norm_num)
  have hy : ∀ᵐ p : Point, p.2.1 ≠ 0 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))).ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae (Measure.ae_ne volume 0))
  have h2 : ∫ p in C.window L, ‖gradientC (fun p => normal C ψ p • e₀) p‖ ^ 2 ≤ ∫ p in C.window L, 8 * ‖k‖ ^ 2 * ‖ψ p‖ ^ 2 := by
    refine integral_mono_ae i2 (i1.const_mul _) ?_
    filter_upwards [ae_restrict_mem (C.isOpen_window L).measurableSet, ae_restrict_of_ae hy] with p hp hyp
    rw [hgrad]
    exact sum_fderiv_normal_le hψ hkp hp.2.1 hyp
  rw [integral_const_mul] at h2
  have h3 : ∀ p, ‖normal C ψ p • e₀‖ ^ 2 = ‖normal C ψ p‖ ^ 2 := fun p => by rw [norm_smul, he, mul_one]
  simp only [h3] at h1
  linarith

/-! ## The energy form -/

theorem winEnergy_eq (F : ShearFlow) {L : ℝ} (hψ : IsWaveField F.domain k ψ) (ν : ℝ) :
    winEnergy F L ν (winOf F.domain L ψ (gradientC ψ)) = ν * ‖(winOf F.domain L ψ (gradientC ψ)).snd‖ ^ 2 +
      ∫ p in F.domain.window L, (ψ p 0 * ∑ j, conj (ψ p j) * (partialD j F.base p : ℂ)).re := by
  rw [winEnergy]
  congr 1
  refine integral_congr_ae ?_
  have h := pairOf_fst_ae (hψ.isSquare_win L)
  rw [← winOf_eq_pairOf] at h
  filter_upwards [h] with p hp
  rw [hp]

/-- The production at a point, by the normal component. -/
theorem exists_production_le (F : ShearFlow) (hF : F.Admissible) : ∃ S > 0, ∀ ψ : Point → CVec, ∀ p ∈ F.domain.region,
    |(ψ p 0 * ∑ j, conj (ψ p j) * (partialD j F.base p : ℂ)).re| ≤ S * ‖ψ p‖ * ‖normal F.domain ψ p‖ ∧
      ‖normal F.domain ψ p‖ ≤ 12 * ‖ψ p‖ := by
  obtain ⟨S, hS⟩ := F.domain.isCompact_profileInterval.exists_bound_of_continuousOn (F.continuousOn_slope hF)
  refine ⟨max S 0 + 1, by positivity, fun ψ p hp => ⟨?_, ?_⟩⟩
  · have e : ∑ j, conj (ψ p j) * (partialD j F.base p : ℂ) = (F.slope (F.domain.wallCoord p) : ℂ) * conj (normal F.domain ψ p) := by
      rw [normal, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [F.partialD_base hF hp, map_mul, Complex.conj_ofReal, ShearFlow.slope]
      push_cast; ring
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [e, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real]
    have h1 : ‖F.slope (F.domain.wallCoord p)‖ ≤ max S 0 + 1 := (hS _ (F.domain.mapsTo_wallCoord hp)).trans ((le_max_left _ _).trans (by linarith))
    have h2 : ‖ψ p 0‖ ≤ ‖ψ p‖ := PiLp.norm_apply_le _ _
    have h3 := mul_le_mul h2 h1 (norm_nonneg _) (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg (normal F.domain ψ p))]
  · refine (norm_sum_le _ _).trans ?_
    have h : ∀ j : Fin 3, ‖ψ p j * (partialD j F.domain.wallCoord p : ℂ)‖ ≤ 4 * ‖ψ p‖ := fun j => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (F.domain.abs_partialD_wallCoord_le hp j) (PiLp.norm_apply_le _ _) (norm_nonneg _) (by norm_num)
    refine (Finset.sum_le_sum fun j _ => h j).trans (le_of_eq ?_)
    simp; ring

end NearWave

open NearWave in
/-- For small and for large wavevectors the production is small compared with the dissipation. -/
theorem far_wave_estimate (F : ShearFlow) (hF : F.Admissible) {L : ℝ} (hL : 0 < L) {ν : ℝ} (hν : 0 < ν) :
    ∃ r₀ > 0, ∃ R₀ > 0, ∃ M > 0, ∀ k, F.domain.IsWavevector k → (‖k‖ < r₀ ∨ R₀ < ‖k‖) → ∀ ψ, IsWaveField F.domain k ψ →
      ‖winOf F.domain L ψ (gradientC ψ)‖ ^ 2 ≤ M * winEnergy F L ν (winOf F.domain L ψ (gradientC ψ)) := by
  obtain ⟨S, hS, hprod⟩ := exists_production_le F hF
  refine ⟨min 1 (ν / (46 * S)), by positivity, 2 + 24 * S / ν, by positivity, 10 / ν, by positivity, fun k hk hfar ψ hψ => ?_⟩
  have hsq := hψ.isSquare_win L
  have hN1 := norm_sq_pairOf_fst hsq
  have hN2 := norm_sq_pairOf_snd hsq
  have hpoin := hψ.norm_winOf_le L
  rw [← winOf_eq_pairOf] at hN1 hN2
  have i1 : Integrable (fun p => ‖ψ p‖ ^ 2) (F.domain.windowMeasure L) := hsq.1.integrable_norm_pow (by norm_num)
  have i2 : Integrable (fun p => ‖gradientC ψ p‖ ^ 2) (F.domain.windowMeasure L) := hsq.2.integrable_norm_pow (by norm_num)
  have hmem : ∀ᵐ p ∂F.domain.windowMeasure L, p ∈ F.domain.window L := ae_restrict_mem (F.domain.isOpen_window L).measurableSet
  have i3 : Integrable (fun p => ‖normal F.domain ψ p‖ ^ 2) (F.domain.windowMeasure L) :=
    (memLp_window_of_continuous F.domain L (contDiff_normal hψ.smooth).continuous).integrable_norm_pow (by norm_num)
  -- it is enough to bound the production by half of the dissipation
  have key : |∫ p in F.domain.window L, (ψ p 0 * ∑ j, conj (ψ p j) * (partialD j F.base p : ℂ)).re| ≤
      ν / 2 * ‖(winOf F.domain L ψ (gradientC ψ)).snd‖ ^ 2 := by
    rcases hfar with hsmall | hlarge
    · have hk1 : ‖k‖ < 1 := hsmall.trans_le (min_le_left _ _)
      have hk2 : ‖k‖ < ν / (46 * S) := hsmall.trans_le (min_le_right _ _)
      have hkp : F.domain.IsPipe → k.2 = 0 := fun hC => by
        have h := angular_eq_of_dist_lt (k₀ := 0) hk (fun _ => ⟨0, by simp⟩) hC (by simpa using hk1)
        simpa using h
      have h1 := integral_normal_le hψ hkp L
      have h2 : |∫ p in F.domain.window L, (ψ p 0 * ∑ j, conj (ψ p j) * (partialD j F.base p : ℂ)).re| ≤
          ∫ p in F.domain.window L, (ν / 16 * ‖ψ p‖ ^ 2 + 4 * S ^ 2 / ν * ‖normal F.domain ψ p‖ ^ 2) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((i1.const_mul _).add (i3.const_mul _)) (hmem.mono fun p hp => ?_)
        refine ((hprod ψ p hp.2.1).1).trans ?_
        have h3 : 0 ≤ (ν / 8 * ‖ψ p‖ - S * ‖normal F.domain ψ p‖) ^ 2 := sq_nonneg _
        have h4 : ν / 16 * ‖ψ p‖ ^ 2 + 4 * S ^ 2 / ν * ‖normal F.domain ψ p‖ ^ 2 - S * ‖ψ p‖ * ‖normal F.domain ψ p‖ =
            4 / ν * (ν / 8 * ‖ψ p‖ - S * ‖normal F.domain ψ p‖) ^ 2 := by
          field_simp; ring
        have h5 : 0 ≤ 4 / ν * (ν / 8 * ‖ψ p‖ - S * ‖normal F.domain ψ p‖) ^ 2 := by positivity
        linarith
      have h6 : ∫ p in F.domain.window L, (ν / 16 * ‖ψ p‖ ^ 2 + 4 * S ^ 2 / ν * ‖normal F.domain ψ p‖ ^ 2) =
          ν / 16 * (∫ p in F.domain.window L, ‖ψ p‖ ^ 2) + 4 * S ^ 2 / ν * ∫ p in F.domain.window L, ‖normal F.domain ψ p‖ ^ 2 := by
        rw [← integral_const_mul, ← integral_const_mul]
        exact integral_add (i1.const_mul _) (i3.const_mul _)
      rw [h6] at h2
      have hA : ∫ p in F.domain.window L, ‖ψ p‖ ^ 2 = ‖(winOf F.domain L ψ (gradientC ψ)).fst‖ ^ 2 := hN1.symm
      rw [hA] at h1 h2
      set a := ‖(winOf F.domain L ψ (gradientC ψ)).fst‖
      set d := ‖(winOf F.domain L ψ (gradientC ψ)).snd‖
      have ha : a ^ 2 ≤ 4 * d ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hpoin 2
        rwa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
      have hkS : (46 * S * ‖k‖) ^ 2 ≤ ν ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [lt_div_iff₀ (by positivity)] at hk2
        linarith
      have h7 : 4 * S ^ 2 / ν * (32 * ‖k‖ ^ 2 * a ^ 2) ≤ ν / 16 * a ^ 2 := by
        have h8 : 4 * S ^ 2 / ν * (32 * ‖k‖ ^ 2) ≤ ν / 16 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hν]
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h8 (sq_nonneg a)]
      have h9 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * S ^ 2 / ν)
      nlinarith [mul_le_mul_of_nonneg_left ha hν.le]
    · have h1 : |∫ p in F.domain.window L, (ψ p 0 * ∑ j, conj (ψ p j) * (partialD j F.base p : ℂ)).re| ≤
          ∫ p in F.domain.window L, ν / 2 * ‖gradientC ψ p‖ ^ 2 := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (i2.const_mul _) (hmem.mono fun p hp => ?_)
        obtain ⟨h2, h3⟩ := hprod ψ p hp.2.1
        refine h2.trans ?_
        have h4 := hψ.norm_le_gradient hp.2.1
        set t := 24 * S / ν with ht
        have ht0 : 0 < t := by positivity
        have h5 : (1 + t) * ‖ψ p‖ ≤ ‖gradientC ψ p‖ := (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans h4
        have h6 := pow_le_pow_left₀ (by positivity) h5 2
        have h7 : S * ‖ψ p‖ * ‖normal F.domain ψ p‖ ≤ S * ‖ψ p‖ * (12 * ‖ψ p‖) := mul_le_mul_of_nonneg_left h3 (by positivity)
        have h8 : 12 * S = ν / 2 * t := by rw [ht]; field_simp; ring
        have h9 : t * ‖ψ p‖ ^ 2 ≤ ((1 + t) * ‖ψ p‖) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        calc S * ‖ψ p‖ * ‖normal F.domain ψ p‖ ≤ 12 * S * ‖ψ p‖ ^ 2 := by linarith
          _ = ν / 2 * (t * ‖ψ p‖ ^ 2) := by rw [h8]; ring
          _ ≤ ν / 2 * ‖gradientC ψ p‖ ^ 2 := mul_le_mul_of_nonneg_left (h9.trans h6) (by positivity)
      rw [integral_const_mul] at h1
      rwa [hN2]
  have hE := winEnergy_eq (L := L) F hψ ν
  have hnorm : ‖winOf F.domain L ψ (gradientC ψ)‖ ^ 2 = ‖(winOf F.domain L ψ (gradientC ψ)).fst‖ ^ 2 +
      ‖(winOf F.domain L ψ (gradientC ψ)).snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  rw [hE, hnorm]
  set a := ‖(winOf F.domain L ψ (gradientC ψ)).fst‖
  set d := ‖(winOf F.domain L ψ (gradientC ψ)).snd‖
  have ha : a ^ 2 ≤ 4 * d ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hpoin 2
    rwa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  have hlow := (abs_le.1 key).1
  rw [div_mul_eq_mul_div, le_div_iff₀ hν]
  nlinarith

end ShearStability
