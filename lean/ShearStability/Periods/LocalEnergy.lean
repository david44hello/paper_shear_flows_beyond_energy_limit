-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.CutWave
public import ShearStability.Periods.WaveBasics

/-!
# A field with one wavevector and negative energy form gives a localized field with negative energy form
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-- The density of the energy form at viscosity `ν` for a complex field. -/
noncomputable def ShearFlow.energyDensityC (F : ShearFlow) (ν : ℝ) (φ : Point → CVec) (p : Point) : ℝ :=
  ν * ‖gradientC φ p‖ ^ 2 + (φ p 0 * ∑ j, conj (φ p j) * (partialD j F.base p : ℂ)).re

private theorem hasCompactSupport_of_zero_outside_window
    (C : Domain) (L : ℝ) {E : Type*} [Zero E] {f : Point → E}
    (hz : ∀ p, p ∉ C.window L → f p = 0) :
    HasCompactSupport f := by
  obtain ⟨K, hK, hsub⟩ := C.exists_compact_window L
  have hs : Function.support f ⊆ K := by
    intro p hp
    by_contra hpk
    exact hp (hz p (fun hpw => hpk (hsub hpw)))
  change IsCompact (closure (Function.support f))
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hs hK.isClosed)

private theorem localTest_zero_of_not_mem_window
    {C : Domain} {L : ℝ} {φ : Point → CVec}
    (hφ : IsLocalTest C L φ) {p : Point} (hp : p ∉ C.window L) :
    φ p = 0 ∧ gradientC φ p = 0 := by
  by_cases hw : C.height p < 1
  · exact hφ.eq_zero ⟨hw, hp⟩
  · exact gradientC_eq_zero_of_wall hφ.zero_near_walls (le_of_not_gt hw)

private theorem localTest_hasCompactSupport
    {C : Domain} {L : ℝ} {φ : Point → CVec}
    (hφ : IsLocalTest C L φ) :
    HasCompactSupport φ := by
  apply hasCompactSupport_of_zero_outside_window C L
  intro p hp
  exact (localTest_zero_of_not_mem_window hφ hp).1

private theorem localTest_integrable_energyDensityC
    (F : ShearFlow) (hF : F.Admissible) (ν : ℝ)
    {L : ℝ} {φ : Point → CVec} (hφ : IsLocalTest F.domain L φ) :
    IntegrableOn (F.energyDensityC ν φ) {p | F.domain.height p < 1} := by
  have hcv : HasCompactSupport (fun p => ‖φ p‖ ^ 2) := by
    apply hasCompactSupport_of_zero_outside_window F.domain L
    intro p hp
    simp [(localTest_zero_of_not_mem_window hφ hp).1]
  have hcg : HasCompactSupport (fun p => ‖gradientC φ p‖ ^ 2) := by
    apply hasCompactSupport_of_zero_outside_window F.domain L
    intro p hp
    simp [(localTest_zero_of_not_mem_window hφ hp).2]
  have hv : IntegrableOn (fun p => ‖φ p‖ ^ 2)
      {p | F.domain.height p < 1} :=
    ((hφ.smooth.continuous.norm.pow 2).integrable_of_hasCompactSupport hcv).integrableOn
  have hg : IntegrableOn (fun p => ‖gradientC φ p‖ ^ 2)
      {p | F.domain.height p < 1} :=
    (((continuous_gradientC hφ.smooth).norm.pow 2).integrable_of_hasCompactSupport
      hcg).integrableOn
  have hheight : Continuous F.domain.height := by
    cases F.domain with
    | channel Lx Lz =>
        change Continuous (fun p : Point => |p.2.1|)
        fun_prop
    | pipe Lx =>
        change Continuous (fun p : Point => Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2))
        fun_prop
    | infiniteChannel =>
        change Continuous (fun p : Point => |p.2.1|)
        fun_prop
    | infinitePipe =>
        change Continuous (fun p : Point => Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2))
        fun_prop
  have hregion : MeasurableSet {p : Point | F.domain.height p < 1} :=
    (isOpen_lt hheight continuous_const).measurableSet
  obtain ⟨K, _hK0, hK⟩ := F.exists_partialD_bound hF
  have hprod : Integrable (fun p => F.productionC (φ p) p)
      (volume.restrict {p | F.domain.height p < 1}) := by
    apply (hv.const_mul (3 * K)).mono'
    · exact F.aestronglyMeasurable_productionC
        hφ.smooth.continuous.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hregion] with p hp
      exact F.norm_productionC_le (hK p hp) (φ p)
  change Integrable
    (fun p => ν * ‖gradientC φ p‖ ^ 2 + (F.productionC (φ p) p).re)
    (volume.restrict {p | F.domain.height p < 1})
  exact (hg.const_mul ν).add hprod.re

/-- The energy density of a wave is invariant under the motions of the domain. -/
private theorem energyDensityC_move
    (F : ShearFlow) (hF : F.Admissible)
    {ν : ℝ} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ) (h : ℝ × ℝ) (p : Point)
    (hp : F.domain.height p < 1) :
    F.energyDensityC ν ψ (F.domain.move h p) = F.energyDensityC ν ψ p := by
  have hm : ψ (F.domain.move h p) =
      phaseOf k h • F.domain.turn h (ψ p) := by
    have hs := congrArg (F.domain.turn h) (hψ.seen_eq h p).1
    change
      F.domain.turn h
          (F.domain.turn (-h) (ψ (F.domain.move h p))) =
        F.domain.turn h (phaseOf k h • ψ p) at hs
    simpa only [Domain.turn_turn_neg, Domain.turn_smul] using hs
  change
    ν * ‖gradientC ψ (F.domain.move h p)‖ ^ 2 +
        (F.productionC (ψ (F.domain.move h p)) (F.domain.move h p)).re =
      ν * ‖gradientC ψ p‖ ^ 2 + (F.productionC (ψ p) p).re
  rw [(hψ.norm_move h p).2, hm, F.productionC_smul]
  simp only [norm_phaseOf, one_pow, Complex.ofReal_one, one_mul]
  rw [F.productionC_move hF h (ψ p) hp]

/-- In a channel a motion can set both long coordinates to zero. -/
private theorem channel_move_center
    (C : Domain) (hC : ¬ C.IsPipe) (p : Point) :
    C.move (-p.1, -p.2.2) p = (0, p.2.1, 0) := by
  rcases p with ⟨x, y, z⟩
  cases C <;> simp_all [Domain.IsPipe, Domain.move]

/-- Between the channel walls the wave energy density depends only on `y`. -/
private theorem energyDensityC_channel_separated
    (F : ShearFlow) (hF : F.Admissible) (hC : ¬ F.domain.IsPipe)
    {ν : ℝ} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ) (p : Point)
    (hp : F.domain.height p < 1) :
    F.energyDensityC ν ψ p = F.energyDensityC ν ψ (0, p.2.1, 0) := by
  have he := energyDensityC_move F hF (ν := ν) hψ (-p.1, -p.2.2) p hp
  rw [channel_move_center F.domain hC p] at he
  exact he.symm

/-- Every point between the walls can be moved into a fixed window. -/
private theorem exists_move_mem_unit_window
    (C : Domain) {p : Point} (hp : C.height p < 1) :
    ∃ h : ℝ × ℝ, C.move h p ∈ C.window 1 := by
  refine ⟨(-p.1, -p.2.2), ?_⟩
  change
    |(C.move (-p.1, -p.2.2) p).1| < 1 ∧
      C.height (C.move (-p.1, -p.2.2) p) < 1 ∧
      (¬ C.IsPipe → |(C.move (-p.1, -p.2.2) p).2.2| < 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [Avg.move_fst]
    simp
  · simpa only [Domain.height_move] using hp
  · intro hC
    rw [Avg.move_snd_snd hC]
    simp

/-- A wave and its gradient have uniform bounds throughout the flow region. -/
private theorem waveField_exists_norm_bound
    {C : Domain} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hψ : IsWaveField C k ψ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p, C.height p < 1 →
      ‖ψ p‖ ≤ A ∧ ‖gradientC ψ p‖ ≤ A := by
  obtain ⟨A, hA0, hA⟩ :=
    NearWave.exists_bound_window C 1 hψ.smooth.continuous
  obtain ⟨B, _hB0, hB⟩ :=
    NearWave.exists_bound_window C 1 (continuous_gradientC hψ.smooth)
  refine ⟨max A B, hA0.trans (le_max_left A B), ?_⟩
  intro p hp
  obtain ⟨h, hh⟩ := exists_move_mem_unit_window C hp
  have hn := hψ.norm_move h p
  constructor
  · calc
      ‖ψ p‖ = ‖ψ (C.move h p)‖ := hn.1.symm
      _ ≤ A := hA _ hh
      _ ≤ max A B := le_max_left A B
  · calc
      ‖gradientC ψ p‖ = ‖gradientC ψ (C.move h p)‖ := hn.2.symm
      _ ≤ B := hB _ hh
      _ ≤ max A B := le_max_right A B

section ChannelCutoff

open CutWave

/-- The channel correction matrices work for two independent smooth cutoffs. -/
private theorem exists_channel_cutoff_matrices
    {C : Domain} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hC : ¬ C.IsPipe) (h0 : k ≠ 0) (hψ : IsWaveField C k ψ) :
    ∃ M₂ M₃ : CVec →L[ℂ] CVec,
      ∀ (α β : ℝ → ℝ),
        ContDiff ℝ ∞ α → ContDiff ℝ ∞ β →
        ContDiff ℝ ∞ (deriv α) → ContDiff ℝ ∞ (deriv β) →
        ∀ p : Point,
          ∑ j,
            (fderiv ℝ (term α β (ContinuousLinearMap.id ℂ CVec) ψ)
                p (axis j) j +
              fderiv ℝ (term (deriv α) β M₂ ψ) p (axis j) j +
              fderiv ℝ (term α (deriv β) M₃ ψ) p (axis j) j) = 0 := by
  have hx := hψ.fderiv_stream
  have hz := hψ.fderiv_span hC
  have a0 : (axis 0).1 = 1 ∧ (axis 0).2.2 = 0 := by simp [axis]
  have a1 : (axis 1).1 = 0 ∧ (axis 1).2.2 = 0 := by simp [axis]
  have a2 : (axis 2).1 = 0 ∧ (axis 2).2.2 = 1 := by simp [axis]
  by_cases ha : k.1 = 0
  · have hb : (k.2 : ℂ) ≠ 0 := by
      have hb' : k.2 ≠ 0 := fun hb' => h0 (Prod.ext ha hb')
      exact_mod_cast hb'
    set c := (Complex.I * k.2)⁻¹
    have hc1 : c * (Complex.I * k.2) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero hb)
    refine ⟨swap 0 (-c), diag c c 0, ?_⟩
    intro α β hα hβ hα' hβ' p
    have e := hψ.divergence_row p
    rw [Fin.sum_univ_three] at e ⊢
    have e2 : fderiv ℝ ψ p (axis 2) 2 = Complex.I * k.2 * ψ p 2 := by
      rw [hz]
      rfl
    have e3 : fderiv ℝ ψ p (axis 2) 0 = Complex.I * k.2 * ψ p 0 := by
      rw [hz]
      rfl
    rw [e2] at e
    simp only [
      fderiv_term hα hβ hψ.smooth,
      fderiv_term hα' hβ hψ.smooth,
      fderiv_term hα hβ' hψ.smooth,
      a0.1, a0.2, a1.1, a1.2, a2.1, a2.2,
      diag_apply, swap_apply, PiLp.add_apply, PiLp.smul_apply,
      Complex.real_smul, ContinuousLinearMap.id_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e2, e3]
    push_cast
    linear_combination
      ((α p.1 : ℂ) * (β p.2.2 : ℂ) +
        c * (α p.1 : ℂ) * ((deriv β p.2.2 : ℝ) : ℂ)) * e -
      ((α p.1 : ℂ) * ((deriv β p.2.2 : ℝ) : ℂ) * ψ p 2 +
        ((deriv α p.1 : ℝ) : ℂ) * (β p.2.2 : ℂ) * ψ p 0) * hc1
  · have hb : (k.1 : ℂ) ≠ 0 := by
      exact_mod_cast ha
    set c := (Complex.I * k.1)⁻¹
    have hc1 : c * (Complex.I * k.1) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero hb)
    refine ⟨diag 0 c c, swap (-c) 0, ?_⟩
    intro α β hα hβ hα' hβ' p
    have e := hψ.divergence_row p
    rw [Fin.sum_univ_three] at e ⊢
    have e2 : fderiv ℝ ψ p (axis 0) 0 = Complex.I * k.1 * ψ p 0 := by
      rw [hx]
      rfl
    have e3 : fderiv ℝ ψ p (axis 0) 2 = Complex.I * k.1 * ψ p 2 := by
      rw [hx]
      rfl
    rw [e2] at e
    simp only [
      fderiv_term hα hβ hψ.smooth,
      fderiv_term hα' hβ hψ.smooth,
      fderiv_term hα hβ' hψ.smooth,
      a0.1, a0.2, a1.1, a1.2, a2.1, a2.2,
      diag_apply, swap_apply, PiLp.add_apply, PiLp.smul_apply,
      Complex.real_smul, ContinuousLinearMap.id_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e2, e3]
    push_cast
    linear_combination
      ((α p.1 : ℂ) * (β p.2.2 : ℂ) +
        c * ((deriv α p.1 : ℝ) : ℂ) * (β p.2.2 : ℂ)) * e -
      (((deriv α p.1 : ℝ) : ℂ) * (β p.2.2 : ℂ) * ψ p 0 +
        (α p.1 : ℂ) * ((deriv β p.2.2 : ℝ) : ℂ) * ψ p 2) * hc1

/-- The corrected channel cutoff is a local test whenever both cutoffs and their
derivatives vanish before the ends of the chosen window. -/
private theorem exists_channel_cutoff_family
    {C : Domain} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hC : ¬ C.IsPipe) (h0 : k ≠ 0) (hψ : IsWaveField C k ψ) :
    ∃ M₂ M₃ : CVec →L[ℂ] CVec,
      ∀ (α β : ℝ → ℝ),
        ContDiff ℝ ∞ α → ContDiff ℝ ∞ β →
        ContDiff ℝ ∞ (deriv α) → ContDiff ℝ ∞ (deriv β) →
        ∀ l L : ℝ, l < L →
          (∀ x, l ≤ |x| → α x = 0 ∧ deriv α x = 0) →
          (∀ x, l ≤ |x| → β x = 0 ∧ deriv β x = 0) →
          IsLocalTest C L
            (fun p =>
              term α β (ContinuousLinearMap.id ℂ CVec) ψ p +
                term (deriv α) β M₂ ψ p +
                term α (deriv β) M₃ ψ p) := by
  obtain ⟨M₂, M₃, hd⟩ := exists_channel_cutoff_matrices hC h0 hψ
  refine ⟨M₂, M₃, ?_⟩
  intro α β hα hβ hα' hβ' l L hl hzα hzβ
  have c₁ := contDiff_term (M := ContinuousLinearMap.id ℂ CVec) hα hβ hψ.smooth
  have c₂ := contDiff_term (M := M₂) hα' hβ hψ.smooth
  have c₃ := contDiff_term (M := M₃) hα hβ' hψ.smooth
  refine
    { smooth := (c₁.add c₂).add c₃
      divergence_eq_zero := ?_
      zero_near_walls := ?_
      zero_near_ends := ?_ }
  · intro p
    rw [CutWave.divergence_eq ((c₁.add c₂).add c₃)]
    simp only [fderiv_sum3 c₁ c₂ c₃, PiLp.add_apply]
    exact hd α β hα hβ hα' hβ' p
  · obtain ⟨ρ, hρ, hzero⟩ := hψ.zero_near_walls
    refine ⟨ρ, hρ, ?_⟩
    intro p hp
    simp [term, hzero p hp]
  · refine ⟨l, hl, ?_⟩
    intro p hp
    rcases hp with hp | ⟨_, hp⟩
    · obtain ⟨hαz, hα'z⟩ := hzα p.1 hp
      simp [term, hαz, hα'z]
    · obtain ⟨hβz, hβ'z⟩ := hzβ p.2.2 hp
      simp [term, hβz, hβ'z]

private theorem support_scalar_sq (f : ℝ → ℝ) :
    Function.support (fun x => f x ^ 2) = Function.support f := by
  ext x
  change (f x ^ 2 ≠ 0) ↔ (f x ≠ 0)
  constructor
  · intro hx hz
    exact hx (by rw [hz]; norm_num)
  · intro hx
    exact pow_ne_zero 2 hx

private theorem integrable_sq_of_continuous_compact
    {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) := by
  have hc' : HasCompactSupport (fun x => f x ^ 2) := by
    change IsCompact (closure (Function.support (fun x => f x ^ 2)))
    rw [support_scalar_sq]
    exact hc
  exact (hf.pow 2).integrable_of_hasCompactSupport hc'

/-- The squared cutoff has finite, strictly positive mass. -/
private theorem cut_sq_mass_pos
    {ζ : ℝ → ℝ} (hζ : IsCut ζ) :
    0 < ∫ x, ζ x ^ 2 := by
  have hsq : Integrable (fun x => ζ x ^ 2) :=
    integrable_sq_of_continuous_compact hζ.smooth.continuous hζ.compact
  apply (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (ζ x)) hsq).2
  rw [support_scalar_sq]
  by_contra hpos
  have hm : volume (Function.support ζ) = 0 :=
    le_antisymm (le_of_not_gt hpos) bot_le
  have hz : ∀ᵐ x : ℝ, ζ x = 0 := by
    apply ae_iff.2
    exact hm
  have hmass : ∫ x, ζ x = 0 := by
    calc
      (∫ x, ζ x) = ∫ _ : ℝ, (0 : ℝ) := integral_congr_ae hz
      _ = 0 := by simp
  rw [hζ.mass] at hmass
  norm_num at hmass

/-- The cutoff stretched by the factor `R`. -/
private noncomputable def scaledCut (ζ : ℝ → ℝ) (R : ℝ) (x : ℝ) : ℝ :=
  ζ (x / R)

private theorem contDiff_scaledCut
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (R : ℝ) :
    ContDiff ℝ ∞ (scaledCut ζ R) := by
  unfold scaledCut
  exact hζ.comp (contDiff_id.div_const R)

private theorem deriv_scaledCut
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (R x : ℝ) :
    deriv (scaledCut ζ R) x = deriv ζ (x / R) / R := by
  have hd :=
    (((hζ.differentiable (by simp)) (x / R)).hasDerivAt.comp x
      ((hasDerivAt_id x).div_const R)).deriv
  change deriv (fun y : ℝ => ζ (y / R)) x = deriv ζ (x / R) / R
  simpa [Function.comp_def, div_eq_mul_inv] using hd

private theorem second_deriv_scaledCut
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (R x : ℝ) :
    deriv (deriv (scaledCut ζ R)) x =
      deriv (deriv ζ) (x / R) / R ^ 2 := by
  have hd : deriv (scaledCut ζ R) = fun y => deriv ζ (y / R) / R :=
    funext fun y => deriv_scaledCut hζ R y
  rw [hd]
  have hζ' : ContDiff ℝ ∞ (deriv ζ) :=
    (contDiff_infty_iff_deriv.1 hζ).2
  have hd' :=
    ((((hζ'.differentiable (by simp)) (x / R)).hasDerivAt.comp x
      ((hasDerivAt_id x).div_const R)).div_const R).deriv
  simpa [div_eq_mul_inv, pow_two, mul_inv_rev, mul_assoc] using hd'

private theorem deriv_zero_of_zero_on_abs
    {f : ℝ → ℝ} {a x : ℝ}
    (hz : ∀ y, a < |y| → f y = 0) (hx : a < |x|) :
    deriv f x = 0 := by
  have hopen : IsOpen {y : ℝ | a < |y|} :=
    isOpen_lt continuous_const continuous_abs
  have he : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hz y hy
  rw [he.deriv_eq, deriv_const]

private theorem cut_second_deriv_zero
    {ζ : ℝ → ℝ} (hζ : IsCut ζ) {x : ℝ}
    (hx : 3 / 4 ≤ |x|) :
    deriv (deriv ζ) x = 0 := by
  have hz : ∀ y : ℝ, (1 / 2 : ℝ) < |y| → ζ y = 0 :=
    fun y hy => hζ.zero y hy.le
  have hz' : ∀ y : ℝ, (1 / 2 : ℝ) < |y| → deriv ζ y = 0 :=
    fun y hy => deriv_zero_of_zero_on_abs hz hy
  exact deriv_zero_of_zero_on_abs hz' (by linarith)

/-- The cutoff and its first two derivatives vanish before the scaled endpoints. -/
private theorem scaledCut_zero_jet
    {ζ : ℝ → ℝ} (hζ : IsCut ζ) {R x : ℝ}
    (hR : 0 < R) (hx : (3 / 4 : ℝ) * R ≤ |x|) :
    scaledCut ζ R x = 0 ∧
      deriv (scaledCut ζ R) x = 0 ∧
      deriv (deriv (scaledCut ζ R)) x = 0 := by
  have hx' : (3 / 4 : ℝ) ≤ |x / R| := by
    rw [abs_div, abs_of_pos hR]
    exact (le_div_iff₀ hR).2 hx
  refine ⟨hζ.zero' hx', ?_, ?_⟩
  · rw [deriv_scaledCut hζ.smooth R x, hζ.zero_deriv hx', zero_div]
  · rw [second_deriv_scaledCut hζ.smooth R x,
      cut_second_deriv_zero hζ hx', zero_div]

/-- A scalar version of the supplied compact-window bound. -/
private theorem exists_scalar_bound_of_zero_outside_unit
    {f : ℝ → ℝ} (hf : Continuous f)
    (hz : ∀ x, 1 ≤ |x| → f x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  have hf' : Continuous (fun p : Point => f p.1) :=
    hf.comp continuous_fst
  obtain ⟨B, hB, hbound⟩ :=
    NearWave.exists_bound_window Domain.infiniteChannel 1 hf'
  refine ⟨B, hB, ?_⟩
  intro x
  by_cases hx : |x| < 1
  · have hp : (x, (0 : ℝ), (0 : ℝ)) ∈ Domain.infiniteChannel.window 1 := by
      change |x| < 1 ∧ |(0 : ℝ)| < 1 ∧
        (¬ Domain.infiniteChannel.IsPipe → |(0 : ℝ)| < 1)
      exact ⟨hx, by norm_num, fun _ => by norm_num⟩
    simpa only [Real.norm_eq_abs] using hbound (x, 0, 0) hp
  · rw [hz x (le_of_not_gt hx), abs_zero]
    exact hB

private theorem cut_exists_jet_bound
    {ζ : ℝ → ℝ} (hζ : IsCut ζ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      |ζ x| ≤ B ∧ |deriv ζ x| ≤ B ∧ |deriv (deriv ζ) x| ≤ B := by
  obtain ⟨A, hA, hAa⟩ :=
    exists_scalar_bound_of_zero_outside_unit hζ.smooth.continuous
      (fun x hx => hζ.zero x (by linarith))
  obtain ⟨B, hB, hBb⟩ :=
    exists_scalar_bound_of_zero_outside_unit hζ.smooth_deriv.continuous
      (fun x hx => hζ.zero_deriv (by linarith))
  have hζ'' : ContDiff ℝ ∞ (deriv (deriv ζ)) :=
    (contDiff_infty_iff_deriv.1 hζ.smooth_deriv).2
  obtain ⟨D, hD, hDd⟩ :=
    exists_scalar_bound_of_zero_outside_unit hζ''.continuous
      (fun x hx => cut_second_deriv_zero hζ (by linarith))
  refine ⟨A + B + D, by positivity, ?_⟩
  intro x
  exact ⟨by linarith [hAa x], by linarith [hBb x], by linarith [hDd x]⟩

/-- The constants in the scaled two-jet bounds are independent of the scale. -/
private theorem exists_scaledCut_jet_bound
    {ζ : ℝ → ℝ} (hζ : IsCut ζ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 < R → ∀ x : ℝ,
      |scaledCut ζ R x| ≤ B ∧
        |deriv (scaledCut ζ R) x| ≤ B / R ∧
        |deriv (deriv (scaledCut ζ R)) x| ≤ B / R ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := cut_exists_jet_bound hζ
  refine ⟨B, hB0, ?_⟩
  intro R hR x
  refine ⟨(hB (x / R)).1, ?_, ?_⟩
  · rw [deriv_scaledCut hζ.smooth R x, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (hB (x / R)).2.1 hR.le
  · rw [second_deriv_scaledCut hζ.smooth R x, abs_div,
      abs_of_nonneg (sq_nonneg R)]
    exact div_le_div_of_nonneg_right (hB (x / R)).2.2 (sq_nonneg R)

/-- The explicit channel field at scale `R`. -/
private noncomputable def channelCutField
    (ζ : ℝ → ℝ) (M₂ M₃ : CVec →L[ℂ] CVec)
    (ψ : Point → CVec) (R : ℝ) : Point → CVec :=
  fun p =>
    term (scaledCut ζ R) (scaledCut ζ R)
        (ContinuousLinearMap.id ℂ CVec) ψ p +
      term (deriv (scaledCut ζ R)) (scaledCut ζ R) M₂ ψ p +
      term (scaledCut ζ R) (deriv (scaledCut ζ R)) M₃ ψ p

/-- Fixed correction matrices give a local test at every positive scale. -/
private theorem exists_channel_scaled_family
    {C : Domain} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hC : ¬ C.IsPipe) (h0 : k ≠ 0) (hψ : IsWaveField C k ψ)
    {ζ : ℝ → ℝ} (hζ : IsCut ζ) :
    ∃ M₂ M₃ : CVec →L[ℂ] CVec,
      ∀ R : ℝ, 0 < R →
        IsLocalTest C R (channelCutField ζ M₂ M₃ ψ R) := by
  obtain ⟨M₂, M₃, hlocal⟩ := exists_channel_cutoff_family hC h0 hψ
  refine ⟨M₂, M₃, ?_⟩
  intro R hR
  have hs : ContDiff ℝ ∞ (scaledCut ζ R) :=
    contDiff_scaledCut hζ.smooth R
  have hs' : ContDiff ℝ ∞ (deriv (scaledCut ζ R)) :=
    (contDiff_infty_iff_deriv.1 hs).2
  have hz : ∀ x, (3 / 4 : ℝ) * R ≤ |x| →
      scaledCut ζ R x = 0 ∧ deriv (scaledCut ζ R) x = 0 := by
    intro x hx
    have hj := scaledCut_zero_jet hζ hR hx
    exact ⟨hj.1, hj.2.1⟩
  change IsLocalTest C R
    (fun p =>
      term (scaledCut ζ R) (scaledCut ζ R)
          (ContinuousLinearMap.id ℂ CVec) ψ p +
        term (deriv (scaledCut ζ R)) (scaledCut ζ R) M₂ ψ p +
        term (scaledCut ζ R) (deriv (scaledCut ζ R)) M₃ ψ p)
  exact hlocal (scaledCut ζ R) (scaledCut ζ R) hs hs hs' hs'
    ((3 / 4 : ℝ) * R) R (by nlinarith) hz hz

/-- Scaling multiplies the squared-cutoff mass by `R`. -/
private theorem integral_scaledCut_sq
    {ζ : ℝ → ℝ} {R : ℝ} (hR : 0 < R) :
    (∫ x, scaledCut ζ R x ^ 2) = R * ∫ x, ζ x ^ 2 := by
  simpa [scaledCut, div_eq_mul_inv, mul_comm, abs_of_pos hR, smul_eq_mul]
    using (Measure.integral_comp_mul_left (fun x : ℝ => ζ x ^ 2) R⁻¹)

private theorem channel_region_eq_prod
    (C : Domain) (hC : ¬ C.IsPipe) :
    {p : Point | C.height p < 1} =
      (univ : Set ℝ) ×ˢ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  ext p
  cases C <;> simp_all [Domain.IsPipe, Domain.height, abs_lt]

private theorem channel_unitCell_eq_prod
    (C : Domain) (hC : ¬ C.IsPipe) :
    C.unitCell =
      Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  ext p
  cases C <;>
    simp_all [Domain.IsPipe, Domain.unitCell, Domain.height, abs_lt, and_assoc]

/-- A separated real density integrates as a product over a rectangular set. -/
private theorem integral_channel_product
    (s t u : Set ℝ) (f g h : ℝ → ℝ) :
    (∫ p in s ×ˢ t ×ˢ u, f p.1 * (g p.2.1 * h p.2.2)) =
      (∫ x in s, f x) * ((∫ y in t, g y) * ∫ z in u, h z) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  calc
    (∫ p : ℝ × ℝ × ℝ, f p.1 * (g p.2.1 * h p.2.2)
        ∂((volume.restrict s).prod
          ((volume.restrict t).prod (volume.restrict u)))) =
        (∫ x in s, f x) *
          (∫ q : ℝ × ℝ, g q.1 * h q.2
            ∂((volume.restrict t).prod (volume.restrict u))) :=
      integral_prod_mul f (fun q : ℝ × ℝ => g q.1 * h q.2)
    _ = (∫ x in s, f x) * ((∫ y in t, g y) * ∫ z in u, h z) := by
      rw [integral_prod_mul g h]

/-- The leading channel energy has exactly quadratic growth in the scale. -/
private theorem channel_scaled_leading_energy
    (F : ShearFlow) (hF : F.Admissible) (hC : ¬ F.domain.IsPipe)
    {ν : ℝ} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ) (ζ : ℝ → ℝ)
    {R : ℝ} (hR : 0 < R) :
    (∫ p in {p | F.domain.height p < 1},
      (scaledCut ζ R p.1 * scaledCut ζ R p.2.2) ^ 2 *
        F.energyDensityC ν ψ p) =
      R ^ 2 * (∫ x, ζ x ^ 2) ^ 2 *
        (∫ p in F.domain.unitCell, F.energyDensityC ν ψ p) := by
  let g : ℝ → ℝ := fun y => F.energyDensityC ν ψ (0, y, 0)
  have hregion : MeasurableSet {p : Point | F.domain.height p < 1} := by
    rw [channel_region_eq_prod F.domain hC]
    exact MeasurableSet.univ.prod (measurableSet_Ioo.prod MeasurableSet.univ)
  have hunit :
      (∫ p in F.domain.unitCell, F.energyDensityC ν ψ p) =
        ∫ y in Ioo (-1 : ℝ) 1, g y := by
    calc
      (∫ p in F.domain.unitCell, F.energyDensityC ν ψ p) =
          ∫ p in F.domain.unitCell, (1 : ℝ) * (g p.2.1 * 1) := by
            apply setIntegral_congr_fun F.domain.measurableSet_unitCell
            intro p hp
            simpa only [one_mul, mul_one, g] using
              energyDensityC_channel_separated F hF hC hψ p hp.2.1
      _ = (∫ x in Ioo (0 : ℝ) 1, (1 : ℝ)) *
          ((∫ y in Ioo (-1 : ℝ) 1, g y) *
            ∫ z in Ioo (0 : ℝ) 1, (1 : ℝ)) := by
            rw [channel_unitCell_eq_prod F.domain hC]
            exact integral_channel_product
              (Ioo (0 : ℝ) 1) (Ioo (-1 : ℝ) 1) (Ioo (0 : ℝ) 1)
              (fun _ => 1) g (fun _ => 1)
      _ = ∫ y in Ioo (-1 : ℝ) 1, g y := by simp
  calc
    (∫ p in {p | F.domain.height p < 1},
        (scaledCut ζ R p.1 * scaledCut ζ R p.2.2) ^ 2 *
          F.energyDensityC ν ψ p) =
        ∫ p in {p | F.domain.height p < 1},
          scaledCut ζ R p.1 ^ 2 * (g p.2.1 * scaledCut ζ R p.2.2 ^ 2) := by
            apply setIntegral_congr_fun hregion
            intro p hp
            change
              (scaledCut ζ R p.1 * scaledCut ζ R p.2.2) ^ 2 *
                  F.energyDensityC ν ψ p =
                scaledCut ζ R p.1 ^ 2 *
                  (g p.2.1 * scaledCut ζ R p.2.2 ^ 2)
            rw [energyDensityC_channel_separated F hF hC (ν := ν) hψ p hp]
            dsimp only [g]
            ring
    _ = (∫ x, scaledCut ζ R x ^ 2) *
        ((∫ y in Ioo (-1 : ℝ) 1, g y) *
          ∫ z, scaledCut ζ R z ^ 2) := by
            rw [channel_region_eq_prod F.domain hC]
            simpa only [Measure.restrict_univ] using
              (integral_channel_product
                (univ : Set ℝ) (Ioo (-1 : ℝ) 1) (univ : Set ℝ)
                (fun x => scaledCut ζ R x ^ 2) g
                (fun z => scaledCut ζ R z ^ 2))
    _ = R ^ 2 * (∫ x, ζ x ^ 2) ^ 2 *
        (∫ p in F.domain.unitCell, F.energyDensityC ν ψ p) := by
            simp only [integral_scaledCut_sq hR, ← hunit]
            ring

/-- A pointwise operator-norm bound for a cutoff term. -/
private theorem norm_term_le
    {α β : ℝ → ℝ} {M : CVec →L[ℂ] CVec}
    {ψ : Point → CVec} {p : Point} {a b A : ℝ}
    (hα : |α p.1| ≤ a) (hβ : |β p.2.2| ≤ b)
    (hψ : ‖ψ p‖ ≤ A) :
    ‖term α β M ψ p‖ ≤ a * b * (‖M‖ * A) := by
  have ha : 0 ≤ a := (abs_nonneg _).trans hα
  have hb : 0 ≤ b := (abs_nonneg _).trans hβ
  calc
    ‖term α β M ψ p‖ =
        |α p.1| * |β p.2.2| * ‖M (ψ p)‖ := by
      simp only [term, norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
    _ ≤ a * b * (‖M‖ * A) := by
      apply mul_le_mul
      · exact mul_le_mul hα hβ (abs_nonneg _) ha
      · exact (M.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hψ (norm_nonneg _))
      · exact norm_nonneg _
      · exact mul_nonneg ha hb

/-- The velocity correction is uniformly of order `1 / R`. -/
private theorem channel_scaled_velocity_error
    {C : Domain} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hψ : IsWaveField C k ψ)
    {ζ : ℝ → ℝ} (hζ : IsCut ζ)
    (M₂ M₃ : CVec →L[ℂ] CVec) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 1 ≤ R → ∀ p : Point,
      C.height p < 1 →
        ‖channelCutField ζ M₂ M₃ ψ R p -
            (scaledCut ζ R p.1 * scaledCut ζ R p.2.2 : ℝ) • ψ p‖ ≤
          D / R := by
  obtain ⟨B, hB0, hB⟩ := exists_scaledCut_jet_bound hζ
  obtain ⟨A, hA0, hA⟩ := waveField_exists_norm_bound hψ
  refine ⟨B ^ 2 * (‖M₂‖ + ‖M₃‖) * A, by positivity, ?_⟩
  intro R hR p hp
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hx := hB R hRpos p.1
  have hz := hB R hRpos p.2.2
  have hv := (hA p hp).1
  have ht₂ :
      ‖term (deriv (scaledCut ζ R)) (scaledCut ζ R) M₂ ψ p‖ ≤
        (B / R) * B * (‖M₂‖ * A) :=
    norm_term_le hx.2.1 hz.1 hv
  have ht₃ :
      ‖term (scaledCut ζ R) (deriv (scaledCut ζ R)) M₃ ψ p‖ ≤
        B * (B / R) * (‖M₃‖ * A) :=
    norm_term_le hx.1 hz.2.1 hv
  have he :
      channelCutField ζ M₂ M₃ ψ R p -
          (scaledCut ζ R p.1 * scaledCut ζ R p.2.2 : ℝ) • ψ p =
        term (deriv (scaledCut ζ R)) (scaledCut ζ R) M₂ ψ p +
          term (scaledCut ζ R) (deriv (scaledCut ζ R)) M₃ ψ p := by
    simp only [channelCutField, term, ContinuousLinearMap.id_apply]
    abel
  rw [he]
  calc
    ‖term (deriv (scaledCut ζ R)) (scaledCut ζ R) M₂ ψ p +
        term (scaledCut ζ R) (deriv (scaledCut ζ R)) M₃ ψ p‖ ≤
        ‖term (deriv (scaledCut ζ R)) (scaledCut ζ R) M₂ ψ p‖ +
          ‖term (scaledCut ζ R) (deriv (scaledCut ζ R)) M₃ ψ p‖ :=
      norm_add_le _ _
    _ ≤ (B / R) * B * (‖M₂‖ * A) +
        B * (B / R) * (‖M₃‖ * A) :=
      add_le_add ht₂ ht₃
    _ = B ^ 2 * (‖M₂‖ + ‖M₃‖) * A / R := by ring

/-- Bound the scalar coefficient produced by differentiating a product cutoff. -/
private theorem cutoff_derivative_coefficient_le
    {α β : ℝ → ℝ} {p v : Point} {a b da db : ℝ}
    (hα : |α p.1| ≤ a) (hβ : |β p.2.2| ≤ b)
    (hdα : |deriv α p.1| ≤ da) (hdβ : |deriv β p.2.2| ≤ db)
    (hv₁ : |v.1| ≤ 1) (hv₂ : |v.2.2| ≤ 1) :
    |deriv α p.1 * v.1 * β p.2.2 +
        α p.1 * (deriv β p.2.2 * v.2.2)| ≤
      da * b + a * db := by
  have ha : 0 ≤ a := (abs_nonneg _).trans hα
  have hda : 0 ≤ da := (abs_nonneg _).trans hdα
  have hdb : 0 ≤ db := (abs_nonneg _).trans hdβ
  calc
    |deriv α p.1 * v.1 * β p.2.2 +
        α p.1 * (deriv β p.2.2 * v.2.2)| ≤
        |deriv α p.1 * v.1 * β p.2.2| +
          |α p.1 * (deriv β p.2.2 * v.2.2)| :=
      abs_add_le _ _
    _ = |deriv α p.1| * |v.1| * |β p.2.2| +
        |α p.1| * (|deriv β p.2.2| * |v.2.2|) := by
      simp only [abs_mul]
    _ ≤ da * 1 * b + a * (db * 1) := by
      apply add_le_add
      · exact mul_le_mul
          (mul_le_mul hdα hv₁ (abs_nonneg _) hda)
          hβ (abs_nonneg _) (mul_nonneg hda zero_le_one)
      · exact mul_le_mul hα
          (mul_le_mul hdβ hv₂ (abs_nonneg _) hdb)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ha
    _ = da * b + a * db := by ring

/-- An axis derivative of a term is bounded by its scalar one-jet. -/
private theorem norm_fderiv_term_axis_le
    {α β : ℝ → ℝ} {M : CVec →L[ℂ] CVec}
    {ψ : Point → CVec} {p : Point} {j : Fin 3}
    {a b da db A G : ℝ}
    (hαs : ContDiff ℝ ∞ α) (hβs : ContDiff ℝ ∞ β)
    (hψs : ContDiff ℝ ∞ ψ)
    (hα : |α p.1| ≤ a) (hβ : |β p.2.2| ≤ b)
    (hdα : |deriv α p.1| ≤ da) (hdβ : |deriv β p.2.2| ≤ db)
    (hψ : ‖ψ p‖ ≤ A) (hdψ : ‖fderiv ℝ ψ p (axis j)‖ ≤ G) :
    ‖fderiv ℝ (term α β M ψ) p (axis j)‖ ≤
      a * b * (‖M‖ * G) + (da * b + a * db) * (‖M‖ * A) := by
  have ha : 0 ≤ a := (abs_nonneg _).trans hα
  have hb : 0 ≤ b := (abs_nonneg _).trans hβ
  have hda : 0 ≤ da := (abs_nonneg _).trans hdα
  have hdb : 0 ≤ db := (abs_nonneg _).trans hdβ
  have hv : |(axis j).1| ≤ 1 ∧ |(axis j).2.2| ≤ 1 := by
    fin_cases j <;> norm_num [axis]
  have hc :=
    cutoff_derivative_coefficient_le hα hβ hdα hdβ hv.1 hv.2
  have hm :
      ‖(α p.1 * β p.2.2 : ℝ) • M (fderiv ℝ ψ p (axis j))‖ ≤
        a * b * (‖M‖ * G) :=
    norm_term_le
      (M := M) (ψ := fun q => fderiv ℝ ψ q (axis j)) hα hβ hdψ
  have hM : ‖M (ψ p)‖ ≤ ‖M‖ * A :=
    (M.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hψ (norm_nonneg _))
  have he :
      ‖(deriv α p.1 * (axis j).1 * β p.2.2 +
          α p.1 * (deriv β p.2.2 * (axis j).2.2) : ℝ) • M (ψ p)‖ ≤
        (da * b + a * db) * (‖M‖ * A) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hc hM (norm_nonneg _) (by positivity)
  rw [fderiv_term hαs hβs hψs]
  exact (norm_add_le _ _).trans (add_le_add hm he)

/-- Each row of the gradient correction is uniformly of order `1 / R`. -/
private theorem channel_scaled_axis_error
    {C : Domain} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hψ : IsWaveField C k ψ)
    {ζ : ℝ → ℝ} (hζ : IsCut ζ)
    (M₂ M₃ : CVec →L[ℂ] CVec) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 1 ≤ R → ∀ p : Point,
      C.height p < 1 → ∀ j : Fin 3,
        ‖fderiv ℝ (channelCutField ζ M₂ M₃ ψ R) p (axis j) -
            (scaledCut ζ R p.1 * scaledCut ζ R p.2.2 : ℝ) •
              fderiv ℝ ψ p (axis j)‖ ≤ D / R := by
  obtain ⟨B, hB0, hB⟩ := exists_scaledCut_jet_bound hζ
  obtain ⟨A, hA0, hA⟩ := waveField_exists_norm_bound hψ
  refine ⟨B ^ 2 * (2 + 3 * (‖M₂‖ + ‖M₃‖)) * A, by positivity, ?_⟩
  intro R hR p hp j
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let α : ℝ → ℝ := scaledCut ζ R
  have hs : ContDiff ℝ ∞ α := contDiff_scaledCut hζ.smooth R
  have hs' : ContDiff ℝ ∞ (deriv α) :=
    (contDiff_infty_iff_deriv.1 hs).2
  have hx := hB R hRpos p.1
  have hz := hB R hRpos p.2.2
  have hBR : B / R ≤ B := by
    apply (div_le_iff₀ hRpos).2
    nlinarith
  have hRR : R ≤ R ^ 2 := by nlinarith
  have hBR₂ : B / R ^ 2 ≤ B / R :=
    div_le_div_of_nonneg_left hB0 hRpos hRR
  have hv : ‖ψ p‖ ≤ A := (hA p hp).1
  have hG : ‖fderiv ℝ ψ p (axis j)‖ ≤ A :=
    (norm_fderiv_axis_le (hψ.smooth.differentiable (by simp)) p j).trans
      (hA p hp).2
  have haxis : |(axis j).1| ≤ 1 ∧ |(axis j).2.2| ≤ 1 := by
    fin_cases j <;> norm_num [axis]
  have hcoef :
      |deriv α p.1 * (axis j).1 * α p.2.2 +
          α p.1 * (deriv α p.2.2 * (axis j).2.2)| ≤
        (B / R) * B + B * (B / R) :=
    cutoff_derivative_coefficient_le
      hx.1 hz.1 hx.2.1 hz.2.1 haxis.1 haxis.2
  have ht₁ :
      ‖(deriv α p.1 * (axis j).1 * α p.2.2 +
          α p.1 * (deriv α p.2.2 * (axis j).2.2) : ℝ) • ψ p‖ ≤
        2 * B ^ 2 * A / R := by
    calc
      ‖(deriv α p.1 * (axis j).1 * α p.2.2 +
          α p.1 * (deriv α p.2.2 * (axis j).2.2) : ℝ) • ψ p‖ =
          |deriv α p.1 * (axis j).1 * α p.2.2 +
            α p.1 * (deriv α p.2.2 * (axis j).2.2)| * ‖ψ p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ((B / R) * B + B * (B / R)) * A :=
        mul_le_mul hcoef hv (norm_nonneg _) (by positivity)
      _ = 2 * B ^ 2 * A / R := by ring
  have ht₂ :
      ‖fderiv ℝ (term (deriv α) α M₂ ψ) p (axis j)‖ ≤
        3 * B ^ 2 * ‖M₂‖ * A / R := by
    calc
      ‖fderiv ℝ (term (deriv α) α M₂ ψ) p (axis j)‖ ≤
          (B / R) * B * (‖M₂‖ * A) +
            ((B / R) * B + (B / R) * B) * (‖M₂‖ * A) :=
        norm_fderiv_term_axis_le hs' hs hψ.smooth
          hx.2.1 hz.1 (hx.2.2.trans hBR₂) (hz.2.1.trans hBR) hv hG
      _ = 3 * B ^ 2 * ‖M₂‖ * A / R := by ring
  have ht₃ :
      ‖fderiv ℝ (term α (deriv α) M₃ ψ) p (axis j)‖ ≤
        3 * B ^ 2 * ‖M₃‖ * A / R := by
    calc
      ‖fderiv ℝ (term α (deriv α) M₃ ψ) p (axis j)‖ ≤
          B * (B / R) * (‖M₃‖ * A) +
            (B * (B / R) + B * (B / R)) * (‖M₃‖ * A) :=
        norm_fderiv_term_axis_le hs hs' hψ.smooth
          hx.1 hz.2.1 (hx.2.1.trans hBR) (hz.2.2.trans hBR₂) hv hG
      _ = 3 * B ^ 2 * ‖M₃‖ * A / R := by ring
  have c₁ := contDiff_term (M := ContinuousLinearMap.id ℂ CVec) hs hs hψ.smooth
  have c₂ := contDiff_term (M := M₂) hs' hs hψ.smooth
  have c₃ := contDiff_term (M := M₃) hs hs' hψ.smooth
  have he :
      fderiv ℝ (channelCutField ζ M₂ M₃ ψ R) p (axis j) -
          (α p.1 * α p.2.2 : ℝ) • fderiv ℝ ψ p (axis j) =
        (deriv α p.1 * (axis j).1 * α p.2.2 +
            α p.1 * (deriv α p.2.2 * (axis j).2.2) : ℝ) • ψ p +
          fderiv ℝ (term (deriv α) α M₂ ψ) p (axis j) +
          fderiv ℝ (term α (deriv α) M₃ ψ) p (axis j) := by
    change
      fderiv ℝ
          (fun q =>
            term α α (ContinuousLinearMap.id ℂ CVec) ψ q +
              term (deriv α) α M₂ ψ q +
              term α (deriv α) M₃ ψ q) p (axis j) -
          (α p.1 * α p.2.2 : ℝ) • fderiv ℝ ψ p (axis j) = _
    rw [fderiv_sum3 c₁ c₂ c₃, fderiv_term hs hs hψ.smooth]
    simp only [ContinuousLinearMap.id_apply]
    abel
  change
    ‖fderiv ℝ (channelCutField ζ M₂ M₃ ψ R) p (axis j) -
        (α p.1 * α p.2.2 : ℝ) • fderiv ℝ ψ p (axis j)‖ ≤ _
  rw [he]
  have h12 :
      ‖(deriv α p.1 * (axis j).1 * α p.2.2 +
            α p.1 * (deriv α p.2.2 * (axis j).2.2) : ℝ) • ψ p +
          fderiv ℝ (term (deriv α) α M₂ ψ) p (axis j)‖ ≤
        2 * B ^ 2 * A / R + 3 * B ^ 2 * ‖M₂‖ * A / R :=
    (norm_add_le _ _).trans (add_le_add ht₁ ht₂)
  calc
    _ ≤
        (2 * B ^ 2 * A / R + 3 * B ^ 2 * ‖M₂‖ * A / R) +
          3 * B ^ 2 * ‖M₃‖ * A / R :=
      (norm_add_le _ _).trans (add_le_add h12 ht₃)
    _ = B ^ 2 * (2 + 3 * (‖M₂‖ + ‖M₃‖)) * A / R := by ring

/-- Bounds on all three derivative rows bound the full gradient error. -/
private theorem gradientC_sub_smul_le_of_axis
    {φ ψ : Point → CVec} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (p : Point) (θ : ℝ)
    {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ j : Fin 3,
      ‖fderiv ℝ φ p (axis j) - θ • fderiv ℝ ψ p (axis j)‖ ≤ D) :
    ‖gradientC φ p - θ • gradientC ψ p‖ ≤ 3 * D := by
  let f : Point → CVec := fun q => φ q - θ • ψ q
  have hθψ : ContDiff ℝ ∞ (fun q : Point => θ • ψ q) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Point => θ)).smul hψ
  have hf : ContDiff ℝ ∞ f := hφ.sub hθψ
  have hdf : ∀ j : Fin 3,
      fderiv ℝ f p (axis j) =
        fderiv ℝ φ p (axis j) - θ • fderiv ℝ ψ p (axis j) := by
    intro j
    have he : fderiv ℝ f p = fderiv ℝ φ p - θ • fderiv ℝ ψ p :=
      ((hφ.differentiable (by simp) p).hasFDerivAt.sub
        ((hψ.differentiable (by simp) p).hasFDerivAt.const_smul θ)).fderiv
    simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
      using congrArg (fun T : Point →L[ℝ] CVec => T (axis j)) he
  have hg : gradientC f p = gradientC φ p - θ • gradientC ψ p := by
    ext ji
    rcases ji with ⟨j, i⟩
    simp only [
      gradientC_row (hf.differentiable (by simp)),
      gradientC_row (hφ.differentiable (by simp)),
      gradientC_row (hψ.differentiable (by simp)),
      hdf, PiLp.sub_apply, PiLp.smul_apply]
  have hsq :
      ‖gradientC φ p - θ • gradientC ψ p‖ ^ 2 ≤ 3 * D ^ 2 := by
    calc
      ‖gradientC φ p - θ • gradientC ψ p‖ ^ 2 =
          ∑ j : Fin 3, ‖fderiv ℝ f p (axis j)‖ ^ 2 := by
        rw [← hg, norm_sq_gradientC (hf.differentiable (by simp))]
      _ ≤ ∑ _j : Fin 3, D ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [hdf j]
        exact pow_le_pow_left₀ (norm_nonneg _) (hd j) 2
      _ = 3 * D ^ 2 := by
        simp only [Fin.sum_univ_three]
        ring
  have hsq' :
      ‖gradientC φ p - θ • gradientC ψ p‖ ^ 2 ≤ (3 * D) ^ 2 := by
    nlinarith [sq_nonneg D]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq'

/-- The complete gradient correction is uniformly of order `1 / R`. -/
private theorem channel_scaled_gradient_error
    {C : Domain} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hψ : IsWaveField C k ψ)
    {ζ : ℝ → ℝ} (hζ : IsCut ζ)
    (M₂ M₃ : CVec →L[ℂ] CVec) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 1 ≤ R → ∀ p : Point,
      C.height p < 1 →
        ‖gradientC (channelCutField ζ M₂ M₃ ψ R) p -
            (scaledCut ζ R p.1 * scaledCut ζ R p.2.2 : ℝ) •
              gradientC ψ p‖ ≤ D / R := by
  obtain ⟨D, hD, hd⟩ := channel_scaled_axis_error hψ hζ M₂ M₃
  refine ⟨3 * D, by positivity, ?_⟩
  intro R hR p hp
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hs : ContDiff ℝ ∞ (scaledCut ζ R) :=
    contDiff_scaledCut hζ.smooth R
  have hs' : ContDiff ℝ ∞ (deriv (scaledCut ζ R)) :=
    (contDiff_infty_iff_deriv.1 hs).2
  have c₁ := contDiff_term (M := ContinuousLinearMap.id ℂ CVec) hs hs hψ.smooth
  have c₂ := contDiff_term (M := M₂) hs' hs hψ.smooth
  have c₃ := contDiff_term (M := M₃) hs hs' hψ.smooth
  have hφ : ContDiff ℝ ∞ (channelCutField ζ M₂ M₃ ψ R) :=
    (c₁.add c₂).add c₃
  calc
    ‖gradientC (channelCutField ζ M₂ M₃ ψ R) p -
        (scaledCut ζ R p.1 * scaledCut ζ R p.2.2 : ℝ) •
          gradientC ψ p‖ ≤ 3 * (D / R) :=
      gradientC_sub_smul_le_of_axis hφ hψ.smooth p
        (scaledCut ζ R p.1 * scaledCut ζ R p.2.2)
        (div_nonneg hD hRpos.le) (hd R hR p hp)
    _ = (3 * D) / R := by ring

/-- The squared norm is Lipschitz on bounded sets. -/
private theorem abs_norm_sq_sub_norm_sq_le
    {E : Type*} [NormedAddCommGroup E] (x y : E) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤
      (‖x‖ + ‖y‖) * ‖x - y‖ := by
  calc
    |‖x‖ ^ 2 - ‖y‖ ^ 2| =
        |(‖x‖ + ‖y‖) * (‖x‖ - ‖y‖)| := by
      congr 1
      ring
    _ = (‖x‖ + ‖y‖) * |‖x‖ - ‖y‖| := by
      rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
    _ ≤ (‖x‖ + ‖y‖) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y)
        (add_nonneg (norm_nonneg x) (norm_nonneg y))

/-- A pointwise Lipschitz estimate for the production quadratic form. -/
private theorem productionC_difference_le
    (F : ShearFlow) {K : ℝ} {p : Point}
    (hK : ∀ j, |partialD j F.base p| ≤ K) (f g : CVec) :
    ‖F.productionC f p - F.productionC g p‖ ≤
      3 * K * (‖f‖ + ‖g‖) * ‖f - g‖ := by
  have he :
      F.productionC f p - F.productionC g p =
        ∑ j : Fin 3,
          ((f 0 - g 0) * conj (f j) +
            g 0 * (conj (f j) - conj (g j))) *
              (partialD j F.base p : ℂ) := by
    simp only [ShearFlow.productionC, Fin.sum_univ_three]
    ring
  have hzero : ‖f 0 - g 0‖ ≤ ‖f - g‖ := by
    simpa only [PiLp.sub_apply] using norm_component_le (f - g) 0
  have hterm : ∀ j : Fin 3,
      ‖((f 0 - g 0) * conj (f j) +
          g 0 * (conj (f j) - conj (g j))) *
            (partialD j F.base p : ℂ)‖ ≤
        (‖f - g‖ * ‖f‖ + ‖g‖ * ‖f - g‖) * K := by
    intro j
    have hj : ‖conj (f j) - conj (g j)‖ ≤ ‖f - g‖ := by
      rw [← map_sub, Complex.norm_conj]
      simpa only [PiLp.sub_apply] using norm_component_le (f - g) j
    have hfirst :
        ‖(f 0 - g 0) * conj (f j)‖ ≤ ‖f - g‖ * ‖f‖ := by
      rw [norm_mul]
      exact mul_le_mul hzero
        (by simpa using norm_component_le f j)
        (norm_nonneg _) (norm_nonneg _)
    have hsecond :
        ‖g 0 * (conj (f j) - conj (g j))‖ ≤
          ‖g‖ * ‖f - g‖ := by
      rw [norm_mul]
      exact mul_le_mul (norm_component_le g 0) hj
        (norm_nonneg _) (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul
      ((norm_add_le _ _).trans (add_le_add hfirst hsecond))
      (by simpa using hK j)
      (norm_nonneg _) (by positivity)
  rw [he]
  calc
    ‖∑ j : Fin 3,
        ((f 0 - g 0) * conj (f j) +
          g 0 * (conj (f j) - conj (g j))) *
            (partialD j F.base p : ℂ)‖ ≤
        ∑ j : Fin 3,
          ‖((f 0 - g 0) * conj (f j) +
            g 0 * (conj (f j) - conj (g j))) *
              (partialD j F.base p : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3,
        (‖f - g‖ * ‖f‖ + ‖g‖ * ‖f - g‖) * K := by
      apply Finset.sum_le_sum
      intro j _
      exact hterm j
    _ = 3 * K * (‖f‖ + ‖g‖) * ‖f - g‖ := by
      simp only [Fin.sum_univ_three]
      ring

/-- The energy quadratic form is Lipschitz in velocity and gradient, with
explicit pointwise coefficients. -/
private theorem energy_quadratic_difference_le
    (F : ShearFlow) (ν : ℝ) {K : ℝ} {p : Point}
    (hK : ∀ j, |partialD j F.base p| ≤ K)
    (f g : CVec) (G H : CMat) :
    |(ν * ‖G‖ ^ 2 + (F.productionC f p).re) -
        (ν * ‖H‖ ^ 2 + (F.productionC g p).re)| ≤
      |ν| * (‖G‖ + ‖H‖) * ‖G - H‖ +
        3 * K * (‖f‖ + ‖g‖) * ‖f - g‖ := by
  have hprod :
      |(F.productionC f p).re - (F.productionC g p).re| ≤
        3 * K * (‖f‖ + ‖g‖) * ‖f - g‖ := by
    have h :=
      (Complex.abs_re_le_norm
        (F.productionC f p - F.productionC g p)).trans
          (productionC_difference_le F hK f g)
    simpa only [Complex.sub_re] using h
  calc
    |(ν * ‖G‖ ^ 2 + (F.productionC f p).re) -
        (ν * ‖H‖ ^ 2 + (F.productionC g p).re)| =
        |ν * (‖G‖ ^ 2 - ‖H‖ ^ 2) +
          ((F.productionC f p).re - (F.productionC g p).re)| := by
      congr 1
      ring
    _ ≤ |ν * (‖G‖ ^ 2 - ‖H‖ ^ 2)| +
        |(F.productionC f p).re - (F.productionC g p).re| :=
      abs_add_le _ _
    _ = |ν| * |‖G‖ ^ 2 - ‖H‖ ^ 2| +
        |(F.productionC f p).re - (F.productionC g p).re| := by
      rw [abs_mul]
    _ ≤ |ν| * ((‖G‖ + ‖H‖) * ‖G - H‖) +
        3 * K * (‖f‖ + ‖g‖) * ‖f - g‖ :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          (abs_norm_sq_sub_norm_sq_le G H) (abs_nonneg ν))
        hprod
    _ = |ν| * (‖G‖ + ‖H‖) * ‖G - H‖ +
        3 * K * (‖f‖ + ‖g‖) * ‖f - g‖ := by
      ring

/-- Simultaneously scaling the velocity and gradient scales the quadratic
energy by the square of the real scalar. -/
private theorem energy_quadratic_real_smul
    (F : ShearFlow) (ν θ : ℝ) (f : CVec) (G : CMat) (p : Point) :
    ν * ‖θ • G‖ ^ 2 + (F.productionC (θ • f) p).re =
      θ ^ 2 * (ν * ‖G‖ ^ 2 + (F.productionC f p).re) := by
  have hp : F.productionC (θ • f) p =
      (θ ^ 2 : ℝ) * F.productionC f p := by
    simp [ShearFlow.productionC, Fin.sum_univ_three,
      PiLp.smul_apply, Complex.real_smul] <;> ring
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

/-- The channel field and its gradient vanish wherever either scalar
cutoff has zero two-jet. No divergence property of the matrices is needed. -/
private theorem channelCutField_zero_jet
    {ψ : Point → CVec} (hψ : ContDiff ℝ ∞ ψ)
    {ζ : ℝ → ℝ} (hζ : IsCut ζ)
    (M₂ M₃ : CVec →L[ℂ] CVec) {R : ℝ} (hR : 0 < R)
    {p : Point}
    (hp : (3 / 4 : ℝ) * R ≤ |p.1| ∨
      (3 / 4 : ℝ) * R ≤ |p.2.2|) :
    channelCutField ζ M₂ M₃ ψ R p = 0 ∧
      gradientC (channelCutField ζ M₂ M₃ ψ R) p = 0 := by
  let α : ℝ → ℝ := scaledCut ζ R
  have hs : ContDiff ℝ ∞ α := contDiff_scaledCut hζ.smooth R
  have hs' : ContDiff ℝ ∞ (deriv α) :=
    (contDiff_infty_iff_deriv.1 hs).2
  have c₁ := contDiff_term (M := ContinuousLinearMap.id ℂ CVec) hs hs hψ
  have c₂ := contDiff_term (M := M₂) hs' hs hψ
  have c₃ := contDiff_term (M := M₃) hs hs' hψ
  have hfield : ContDiff ℝ ∞ (channelCutField ζ M₂ M₃ ψ R) :=
    (c₁.add c₂).add c₃
  have hjet :
      (α p.1 = 0 ∧ deriv α p.1 = 0 ∧ deriv (deriv α) p.1 = 0) ∨
      (α p.2.2 = 0 ∧ deriv α p.2.2 = 0 ∧
        deriv (deriv α) p.2.2 = 0) := by
    rcases hp with hx | hz
    · exact Or.inl (scaledCut_zero_jet hζ hR hx)
    · exact Or.inr (scaledCut_zero_jet hζ hR hz)
  have hd : ∀ v : Point,
      fderiv ℝ (channelCutField ζ M₂ M₃ ψ R) p v = 0 := by
    intro v
    change
      fderiv ℝ
        (fun q =>
          term α α (ContinuousLinearMap.id ℂ CVec) ψ q +
            term (deriv α) α M₂ ψ q +
            term α (deriv α) M₃ ψ q) p v = 0
    rw [fderiv_sum3 c₁ c₂ c₃]
    simp only [fderiv_term hs hs hψ, fderiv_term hs' hs hψ,
      fderiv_term hs hs' hψ]
    rcases hjet with ⟨hz, hz', hz''⟩ | ⟨hz, hz', hz''⟩ <;>
      simp [hz, hz', hz'']
  constructor
  · change
      term α α (ContinuousLinearMap.id ℂ CVec) ψ p +
        term (deriv α) α M₂ ψ p +
        term α (deriv α) M₃ ψ p = 0
    rcases hjet with ⟨hz, hz', hz''⟩ | ⟨hz, hz', hz''⟩ <;>
      simp [term, hz, hz', hz'']
  · ext ji
    rw [gradientC_row (hfield.differentiable (by simp))]
    simp only [hd, PiLp.zero_apply]

/-- The pointwise channel energy correction is uniformly of order `1 / R`.
The bound is absolute, so it also applies to negative viscosities. -/
private theorem channel_scaled_pointwise_energy_error
    (F : ShearFlow) (hF : F.Admissible)
    {ν : ℝ} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ)
    {ζ : ℝ → ℝ} (hζ : IsCut ζ)
    (M₂ M₃ : CVec →L[ℂ] CVec) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 1 ≤ R → ∀ p : Point,
      F.domain.height p < 1 →
        |F.energyDensityC ν (channelCutField ζ M₂ M₃ ψ R) p -
          (scaledCut ζ R p.1 * scaledCut ζ R p.2.2) ^ 2 *
            F.energyDensityC ν ψ p| ≤ D / R := by
  obtain ⟨B, hB0, hB⟩ := exists_scaledCut_jet_bound hζ
  obtain ⟨A, hA0, hA⟩ := waveField_exists_norm_bound hψ
  obtain ⟨Dv, hDv, hvelocity⟩ := channel_scaled_velocity_error hψ hζ M₂ M₃
  obtain ⟨Dg, hDg, hgradient⟩ := channel_scaled_gradient_error hψ hζ M₂ M₃
  obtain ⟨K, hK0, hK⟩ := F.exists_partialD_bound hF
  let T : ℝ := B ^ 2 * A
  have hT : 0 ≤ T := by
    dsimp only [T]
    positivity
  let D : ℝ :=
    |ν| * (2 * T + Dg) * Dg + 3 * K * (2 * T + Dv) * Dv
  refine ⟨D, by dsimp only [D]; positivity, ?_⟩
  intro R hR p hp
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let θ : ℝ := scaledCut ζ R p.1 * scaledCut ζ R p.2.2
  have hθ : |θ| ≤ B ^ 2 := by
    dsimp only [θ]
    rw [abs_mul, pow_two]
    exact mul_le_mul (hB R hRpos p.1).1 (hB R hRpos p.2.2).1
      (abs_nonneg _) hB0
  have hv : ‖θ • ψ p‖ ≤ T := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hθ (hA p hp).1 (norm_nonneg _) (sq_nonneg B)
  have hg : ‖θ • gradientC ψ p‖ ≤ T := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hθ (hA p hp).2 (norm_nonneg _) (sq_nonneg B)
  have hve :
      ‖channelCutField ζ M₂ M₃ ψ R p - θ • ψ p‖ ≤ Dv / R :=
    hvelocity R hR p hp
  have hge :
      ‖gradientC (channelCutField ζ M₂ M₃ ψ R) p -
        θ • gradientC ψ p‖ ≤ Dg / R :=
    hgradient R hR p hp
  have hDvR : Dv / R ≤ Dv := by
    apply (div_le_iff₀ hRpos).2
    nlinarith [mul_nonneg hDv (sub_nonneg.mpr hR)]
  have hDgR : Dg / R ≤ Dg := by
    apply (div_le_iff₀ hRpos).2
    nlinarith [mul_nonneg hDg (sub_nonneg.mpr hR)]
  have hφ : ‖channelCutField ζ M₂ M₃ ψ R p‖ ≤ T + Dv := by
    calc
      ‖channelCutField ζ M₂ M₃ ψ R p‖ =
          ‖(channelCutField ζ M₂ M₃ ψ R p - θ • ψ p) +
            θ • ψ p‖ := by rw [sub_add_cancel]
      _ ≤ ‖channelCutField ζ M₂ M₃ ψ R p - θ • ψ p‖ +
          ‖θ • ψ p‖ := norm_add_le _ _
      _ ≤ Dv / R + T := add_le_add hve hv
      _ ≤ T + Dv := by linarith
  have hG :
      ‖gradientC (channelCutField ζ M₂ M₃ ψ R) p‖ ≤ T + Dg := by
    calc
      ‖gradientC (channelCutField ζ M₂ M₃ ψ R) p‖ =
          ‖(gradientC (channelCutField ζ M₂ M₃ ψ R) p -
              θ • gradientC ψ p) + θ • gradientC ψ p‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖gradientC (channelCutField ζ M₂ M₃ ψ R) p -
            θ • gradientC ψ p‖ + ‖θ • gradientC ψ p‖ :=
        norm_add_le _ _
      _ ≤ Dg / R + T := add_le_add hge hg
      _ ≤ T + Dg := by linarith
  have hhom :
      ν * ‖θ • gradientC ψ p‖ ^ 2 +
          (F.productionC (θ • ψ p) p).re =
        θ ^ 2 * F.energyDensityC ν ψ p :=
    energy_quadratic_real_smul F ν θ (ψ p) (gradientC ψ p) p
  change
    |(ν * ‖gradientC (channelCutField ζ M₂ M₃ ψ R) p‖ ^ 2 +
        (F.productionC (channelCutField ζ M₂ M₃ ψ R p) p).re) -
      θ ^ 2 * F.energyDensityC ν ψ p| ≤ D / R
  rw [← hhom]
  calc
    _ ≤
        |ν| *
            (‖gradientC (channelCutField ζ M₂ M₃ ψ R) p‖ +
              ‖θ • gradientC ψ p‖) *
            ‖gradientC (channelCutField ζ M₂ M₃ ψ R) p -
              θ • gradientC ψ p‖ +
          3 * K *
            (‖channelCutField ζ M₂ M₃ ψ R p‖ + ‖θ • ψ p‖) *
            ‖channelCutField ζ M₂ M₃ ψ R p - θ • ψ p‖ :=
      energy_quadratic_difference_le F ν (hK p hp)
        (channelCutField ζ M₂ M₃ ψ R p) (θ • ψ p)
        (gradientC (channelCutField ζ M₂ M₃ ψ R) p)
        (θ • gradientC ψ p)
    _ ≤ |ν| * (2 * T + Dg) * (Dg / R) +
        3 * K * (2 * T + Dv) * (Dv / R) := by
      apply add_le_add
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ν)
        · exact hge
        · exact norm_nonneg _
        · positivity
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        · exact hve
        · exact norm_nonneg _
        · positivity
    _ = D / R := by
      dsimp only [D]
      ring

/-- Smooth fields have integrable energy density on every finite window.
No divergence or support hypothesis is required here. -/
private theorem integrable_energyDensityC_window_of_smooth
    (F : ShearFlow) (hF : F.Admissible) (ν L : ℝ)
    {φ : Point → CVec} (hφ : ContDiff ℝ ∞ φ) :
    Integrable (F.energyDensityC ν φ) (F.domain.windowMeasure L) := by
  have hw : MeasurableSet (F.domain.window L) :=
    (F.domain.isOpen_window L).measurableSet
  obtain ⟨A, hA0, hA⟩ :=
    NearWave.exists_bound_window F.domain L hφ.continuous
  obtain ⟨G, hG0, hG⟩ :=
    NearWave.exists_bound_window F.domain L (continuous_gradientC hφ)
  obtain ⟨K, hK0, hK⟩ := F.exists_partialD_bound hF
  have hgrad : Integrable (fun p => ‖gradientC φ p‖ ^ 2)
      (F.domain.windowMeasure L) := by
    apply (integrable_const (G ^ 2)).mono'
    · exact ((continuous_gradientC hφ).norm.pow 2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hw] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hG p hp) 2
  have hprod : Integrable (fun p => F.productionC (φ p) p)
      (F.domain.windowMeasure L) := by
    apply (integrable_const (3 * K * A ^ 2)).mono'
    · exact F.aestronglyMeasurable_productionC
        hφ.continuous.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hw] with p hp
      calc
        ‖F.productionC (φ p) p‖ ≤ 3 * K * ‖φ p‖ ^ 2 :=
          F.norm_productionC_le (hK p hp.2.1) (φ p)
        _ ≤ 3 * K * A ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hA p hp) 2) (by positivity)
  change Integrable
    (fun p => ν * ‖gradientC φ p‖ ^ 2 + (F.productionC (φ p) p).re)
    (F.domain.windowMeasure L)
  exact (hgrad.const_mul ν).add hprod.re

private theorem channel_window_eq_prod
    (C : Domain) (hC : ¬ C.IsPipe) (R : ℝ) :
    C.window R =
      Ioo (-R) R ×ˢ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-R) R := by
  ext p
  cases C <;>
    simp_all [Domain.IsPipe, Domain.window, Domain.height, abs_lt, and_assoc]

/-- A density that vanishes in the region outside a window can be integrated
over that window instead. -/
private theorem channel_integral_eq_window
    (C : Domain) (hC : ¬ C.IsPipe) (R : ℝ) (f : Point → ℝ)
    (hz : ∀ p, C.height p < 1 → p ∉ C.window R → f p = 0) :
    (∫ p in {p | C.height p < 1}, f p) =
      ∫ p in C.window R, f p := by
  have hr : MeasurableSet {p : Point | C.height p < 1} := by
    rw [channel_region_eq_prod C hC]
    exact MeasurableSet.univ.prod (measurableSet_Ioo.prod MeasurableSet.univ)
  have hw : MeasurableSet (C.window R) :=
    (C.isOpen_window R).measurableSet
  have he :
      (∫ p in C.window R, f p ∂(volume.restrict {p | C.height p < 1})) =
        ∫ p, f p ∂(volume.restrict {p | C.height p < 1}) := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ae_restrict_mem hr] with p hp
    exact hz p hp
  have hsub : C.window R ⊆ {p | C.height p < 1} :=
    C.window_subset_region R
  simpa only [Measure.restrict_restrict hw, inter_eq_left.mpr hsub,
    inter_eq_right.mpr hsub] using he.symm

/-- The integral of a constant over a channel window. -/
private theorem channel_integral_const_window
    (C : Domain) (hC : ¬ C.IsPipe) {R : ℝ} (hR : 0 < R) (c : ℝ) :
    (∫ p in C.window R, c) = 8 * R ^ 2 * c := by
  have hlen : (∫ x in Ioo (-R) R, (1 : ℝ)) = 2 * R := by
    have hn : 0 ≤ R + R := by linarith
    first
    | simpa [Real.volume_Ioo, sub_neg_eq_add, two_mul, hn]
    | simp [Measure.real, Real.volume_Ioo, sub_neg_eq_add, two_mul, hn]
  have hc : (∫ x in Ioo (-R) R, c) = c * (2 * R) := by
    calc
      (∫ x in Ioo (-R) R, c) =
          c * ∫ x in Ioo (-R) R, (1 : ℝ) := by
            simpa only [mul_one] using
              (integral_const_mul c (fun _ : ℝ => (1 : ℝ))
                (μ := volume.restrict (Ioo (-R) R)))
      _ = c * (2 * R) := by rw [hlen]
  calc
    (∫ p in C.window R, c) =
        ∫ p in C.window R, c * ((1 : ℝ) * 1) := by simp
    _ = (∫ x in Ioo (-R) R, c) *
        ((∫ y in Ioo (-1 : ℝ) 1, (1 : ℝ)) *
          ∫ z in Ioo (-R) R, (1 : ℝ)) := by
            rw [channel_window_eq_prod C hC R]
            exact integral_channel_product
              (Ioo (-R) R) (Ioo (-1 : ℝ) 1) (Ioo (-R) R)
              (fun _ => c) (fun _ => 1) (fun _ => 1)
    _ = 8 * R ^ 2 * c := by
      rw [hc, hlen]
      norm_num
      <;> ring

/-- The remaining quantitative channel step: the integrated correction error
is bounded by a constant times `R`. -/
private theorem channel_scaled_energy_error
    (F : ShearFlow) (hF : F.Admissible) (hC : ¬ F.domain.IsPipe)
    {ν : ℝ} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ)
    {ζ : ℝ → ℝ} (hζ : IsCut ζ)
    (M₂ M₃ : CVec →L[ℂ] CVec) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ p in {p | F.domain.height p < 1},
        F.energyDensityC ν (channelCutField ζ M₂ M₃ ψ R) p) ≤
          (∫ p in {p | F.domain.height p < 1},
            (scaledCut ζ R p.1 * scaledCut ζ R p.2.2) ^ 2 *
              F.energyDensityC ν ψ p) +
            B * R := by
  obtain ⟨D, hD, hpoint⟩ :=
    channel_scaled_pointwise_energy_error F hF (ν := ν) hψ hζ M₂ M₃
  refine ⟨8 * D, by positivity, ?_⟩
  intro R hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hzero : ∀ p : Point,
      R ≤ |p.1| ∨ R ≤ |p.2.2| →
        channelCutField ζ M₂ M₃ ψ R p = 0 ∧
          gradientC (channelCutField ζ M₂ M₃ ψ R) p = 0 := by
    intro p hp
    apply channelCutField_zero_jet hψ.smooth hζ M₂ M₃ hRpos
    rcases hp with hx | hz
    · exact Or.inl (by nlinarith)
    · exact Or.inr (by nlinarith)
  let f : Point → ℝ :=
    F.energyDensityC ν (channelCutField ζ M₂ M₃ ψ R)
  let g : Point → ℝ := fun p =>
    (scaledCut ζ R p.1 * scaledCut ζ R p.2.2) ^ 2 *
      F.energyDensityC ν ψ p
  have hw : MeasurableSet (F.domain.window R) :=
    (F.domain.isOpen_window R).measurableSet
  have hs : ContDiff ℝ ∞ (scaledCut ζ R) :=
    contDiff_scaledCut hζ.smooth R
  have hs' : ContDiff ℝ ∞ (deriv (scaledCut ζ R)) :=
    (contDiff_infty_iff_deriv.1 hs).2
  have hφ : ContDiff ℝ ∞ (channelCutField ζ M₂ M₃ ψ R) :=
    ((contDiff_term (M := ContinuousLinearMap.id ℂ CVec) hs hs hψ.smooth).add
      (contDiff_term (M := M₂) hs' hs hψ.smooth)).add
        (contDiff_term (M := M₃) hs hs' hψ.smooth)
  have hf : Integrable f (F.domain.windowMeasure R) :=
    integrable_energyDensityC_window_of_smooth F hF ν R hφ
  have hψi : Integrable (F.energyDensityC ν ψ) (F.domain.windowMeasure R) :=
    integrable_energyDensityC_window_of_smooth F hF ν R hψ.smooth
  have hθ : Continuous (fun p : Point =>
      (scaledCut ζ R p.1 * scaledCut ζ R p.2.2) ^ 2) :=
    ((hs.continuous.comp continuous_fst).mul
      (hs.continuous.comp (continuous_snd.comp continuous_snd))).pow 2
  have hgm : AEStronglyMeasurable g (F.domain.windowMeasure R) :=
    hθ.aestronglyMeasurable.mul hψi.aestronglyMeasurable
  have he : Integrable (fun p => f p - g p) (F.domain.windowMeasure R) := by
    apply (integrable_const (D / R)).mono'
    · exact hf.aestronglyMeasurable.sub hgm
    · filter_upwards [ae_restrict_mem hw] with p hp
      simpa only [Real.norm_eq_abs] using hpoint R hR p hp.2.1
  have hg : Integrable g (F.domain.windowMeasure R) := by
    have hh := hf.sub he
    change Integrable (fun p => f p - (f p - g p))
      (F.domain.windowMeasure R) at hh
    have hhfun : (fun p => f p - (f p - g p)) = g := by
      funext p
      ring
    rwa [hhfun] at hh
  have hi :
      (∫ p, f p ∂F.domain.windowMeasure R) ≤
        ∫ p, g p + D / R ∂F.domain.windowMeasure R := by
    apply integral_mono_ae hf (hg.add (integrable_const _))
    filter_upwards [ae_restrict_mem hw] with p hp
    change f p ≤ g p + D / R
    have hpbound : f p - g p ≤ D / R :=
      (le_abs_self _).trans (hpoint R hR p hp.2.1)
    linarith only [hpbound]
  rw [integral_add hg (integrable_const _)] at hi
  have hconst :
      (∫ p, D / R ∂F.domain.windowMeasure R) = (8 * D) * R := by
    change (∫ p in F.domain.window R, D / R) = (8 * D) * R
    rw [channel_integral_const_window F.domain hC hRpos]
    field_simp [hRpos.ne']
    <;> ring
  rw [hconst] at hi
  have hfar : ∀ p : Point, F.domain.height p < 1 →
      p ∉ F.domain.window R → R ≤ |p.1| ∨ R ≤ |p.2.2| := by
    intro p hp hn
    by_cases hx : |p.1| < R
    · right
      apply le_of_not_gt
      intro hz
      exact hn ⟨hx, hp, fun _ => hz⟩
    · exact Or.inl (le_of_not_gt hx)
  have hfzero : ∀ p, F.domain.height p < 1 →
      p ∉ F.domain.window R → f p = 0 := by
    intro p hp hn
    obtain ⟨hv, hgzero⟩ := hzero p (hfar p hp hn)
    simp [f, ShearFlow.energyDensityC, hv, hgzero]
  have hgzero : ∀ p, F.domain.height p < 1 →
      p ∉ F.domain.window R → g p = 0 := by
    intro p hp hn
    rcases hfar p hp hn with hx | hz
    · have hj := scaledCut_zero_jet hζ hRpos
        (show (3 / 4 : ℝ) * R ≤ |p.1| by nlinarith)
      simp [g, hj.1]
    · have hj := scaledCut_zero_jet hζ hRpos
        (show (3 / 4 : ℝ) * R ≤ |p.2.2| by nlinarith)
      simp [g, hj.1]
  change
    (∫ p in {p | F.domain.height p < 1}, f p) ≤
      (∫ p in {p | F.domain.height p < 1}, g p) + (8 * D) * R
  rw [channel_integral_eq_window F.domain hC R f hfzero,
    channel_integral_eq_window F.domain hC R g hgzero]
  exact hi

/-- The quantitative channel estimate. The leading coefficient is the square
of the positive squared-cutoff mass; all correction terms have order at most `R`. -/
private theorem channel_scaled_energy_bound
    (F : ShearFlow) (hF : F.Admissible) (hC : ¬ F.domain.IsPipe)
    {ν : ℝ} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ)
    {ζ : ℝ → ℝ} (hζ : IsCut ζ)
    (M₂ M₃ : CVec →L[ℂ] CVec) :
    ∃ a : ℝ, 0 < a ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ R : ℝ, 1 ≤ R →
        (∫ p in {p | F.domain.height p < 1},
          F.energyDensityC ν (channelCutField ζ M₂ M₃ ψ R) p) ≤
            R ^ 2 * a *
                (∫ p in F.domain.unitCell, F.energyDensityC ν ψ p) +
              B * R := by
  obtain ⟨B, hB, herror⟩ :=
    channel_scaled_energy_error F hF hC (ν := ν) hψ hζ M₂ M₃
  refine ⟨(∫ x, ζ x ^ 2) ^ 2, pow_pos (cut_sq_mass_pos hζ) 2, B, hB, ?_⟩
  intro R hR
  have he := herror R hR
  rw [channel_scaled_leading_energy F hF hC hψ ζ
    (lt_of_lt_of_le zero_lt_one hR)] at he
  exact he

/-- A negative quadratic leading term eventually dominates a linear error. -/
private theorem exists_scale_energy_polynomial_neg
    {E a B : ℝ} (hE : E < 0) (ha : 0 < a) :
    ∃ R : ℝ, 1 ≤ R ∧ R ^ 2 * a * E + B * R < 0 := by
  have hA : 0 < -(a * E) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg ha hE)
  let R : ℝ := max 1 ((B + 1) / (-(a * E)))
  have hR : 1 ≤ R := le_max_left _ _
  have hquot : (B + 1) / (-(a * E)) ≤ R := le_max_right _ _
  have hBR : B + 1 ≤ R * (-(a * E)) :=
    (div_le_iff₀ hA).1 hquot
  have hinner : R * (a * E) + B < 0 := by
    linarith
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hprod : R * (R * (a * E) + B) < 0 :=
    mul_neg_of_pos_of_neg hRpos hinner
  refine ⟨R, hR, ?_⟩
  nlinarith only [hprod]

private theorem exists_localTest_energy_neg_channel
    (F : ShearFlow) (hF : F.Admissible) (hC : ¬ F.domain.IsPipe)
    {ν : ℝ} {k : ℝ × ℝ} (h0 : k ≠ 0) {ψ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ)
    (hneg : ∫ p in F.domain.unitCell, F.energyDensityC ν ψ p < 0) :
    ∃ (L : ℝ) (φ : Point → CVec), IsLocalTest F.domain L φ ∧
      ∫ p in {p | F.domain.height p < 1}, F.energyDensityC ν φ p < 0 := by
  obtain ⟨ζ, hζ⟩ := exists_cut
  obtain ⟨M₂, M₃, hlocal⟩ := exists_channel_scaled_family hC h0 hψ hζ
  obtain ⟨a, ha, B, _hB, hbound⟩ :=
    channel_scaled_energy_bound F hF hC (ν := ν) hψ hζ M₂ M₃
  obtain ⟨R, hR, hRneg⟩ :=
    exists_scale_energy_polynomial_neg (B := B) hneg ha
  exact ⟨R, channelCutField ζ M₂ M₃ ψ R,
    hlocal R (lt_of_lt_of_le zero_lt_one hR),
    (hbound R hR).trans_lt hRneg⟩

end ChannelCutoff

section PipeCutoff

open CutWave

/-- Extract the pipe corrector independently of the cutoff scale. -/
private theorem exists_pipe_corrector
    {C : Domain} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hC : C.IsPipe) (h0 : k ≠ 0) (hψ : IsWaveField C k ψ) :
    ∃ χ : Point → CVec,
      ContDiff ℝ ∞ χ ∧
      (∃ ρ < 1, ∀ p, ρ ≤ C.height p → χ p = 0) ∧
      (∀ h p, C.seen h χ p = phaseOf k h • χ p) ∧
      (∀ p, ψ p 0 + (χ p 0 * 0 +
        ∑ j, fderiv ℝ χ p (axis j) j) = 0) ∧
      (∀ p, χ p 0 = 0) := by
  have hψs := hasWavevector_iff.1 hψ.wavevector
  by_cases ha : k.1 ≠ 0
  · have hb : (k.1 : ℂ) ≠ 0 := by exact_mod_cast ha
    set c := (Complex.I * k.1)⁻¹ with hc
    have hc1 : c * (Complex.I * k.1) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero hb)
    have hsm : ContDiff ℝ ∞ (fun p => diag 0 c c (ψ p)) :=
      ((diag 0 c c).restrictScalars ℝ).contDiff.comp hψ.smooth
    have hder : ∀ p v,
        fderiv ℝ (fun p => diag 0 c c (ψ p)) p v =
          diag 0 c c (fderiv ℝ ψ p v) := fun p v =>
      (Retune.hasDerivAt_line (hsm.differentiable (by simp)) p v).unique
        (((diag 0 c c).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) (Retune.hasDerivAt_line hψ.differentiable p v))
    refine ⟨fun p => diag 0 c c (ψ p), hsm, ?_, ?_, ?_, ?_⟩
    · obtain ⟨ρ, hρ, h⟩ := hψ.zero_near_walls
      refine ⟨ρ, hρ, ?_⟩
      intro p hp
      change diag 0 c c (ψ p) = 0
      rw [h p hp, map_zero]
    · intro h p
      rw [← map_smul, ← hψs h p, seen_pipe hC, seen_pipe hC]
      ext i
      fin_cases i <;> simp [diag_apply, rotateVec] <;> ring
    · intro p
      have e := hψ.divergence_row p
      have e2 : fderiv ℝ ψ p (axis 0) 0 =
          Complex.I * k.1 * ψ p 0 := by
        rw [hψ.fderiv_stream]
        rfl
      rw [Fin.sum_univ_three] at e ⊢
      rw [e2] at e
      simp only [hder]
      simp only [diag_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linear_combination c * e - ψ p 0 * hc1
    · intro p
      simp [diag_apply]
  · have hm : k.2 ≠ 0 := by
      intro hm
      apply h0
      exact Prod.ext (not_ne_iff.mp ha) hm
    have hb : (k.2 : ℂ) ≠ 0 := by exact_mod_cast hm
    set c := -(Complex.I * k.2)⁻¹ with hc
    have hc1 : c * (Complex.I * k.2) = -1 := by
      rw [hc, neg_mul, inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero hb)]
    have hs0 : ContDiff ℝ ∞ (fun p => ψ p 0) :=
      (contDiff_piLp 2).1 hψ.smooth 0
    have hsm : ContDiff ℝ ∞
        (fun p => (c * ψ p 0) • NearWave.turning 1 p) :=
      (contDiff_const.mul hs0).smul (NearWave.turning 1).contDiff
    have hder : ∀ p v,
        fderiv ℝ (fun p => (c * ψ p 0) • NearWave.turning 1 p) p v =
          (c * ψ p 0) • NearWave.turning 1 v +
            (c * fderiv ℝ ψ p v 0) • NearWave.turning 1 p := fun p v => by
      have h1 := NearWave.hasDerivAt_component hψ.differentiable p v 0
      have h2 := Retune.hasDerivAt_line (NearWave.turning 1).differentiable p v
      rw [ContinuousLinearMap.fderiv] at h2
      have h3 := (h1.const_mul c).smul h2
      have h4 :=
        (Retune.hasDerivAt_line (hsm.differentiable (by simp)) p v).unique h3
      simpa using h4
    have a1 : (axis 1).2.2 = 0 := by simp [axis]
    have a2 : (axis 2).2.1 = 0 := by simp [axis]
    refine ⟨fun p => (c * ψ p 0) • NearWave.turning 1 p,
      hsm, ?_, ?_, ?_, ?_⟩
    · obtain ⟨ρ, hρ, h⟩ := hψ.zero_near_walls
      refine ⟨ρ, hρ, ?_⟩
      intro p hp
      change (c * ψ p 0) • NearWave.turning 1 p = 0
      simp [h p hp]
    · intro h p
      have e0 : ψ (C.move h p) 0 = phaseOf k h * ψ p 0 := by
        have he := congrArg (fun f : CVec => f 0) (hψs h p)
        rw [seen_pipe hC] at he
        simpa [rotateVec] using he
      have hcs' :
          Complex.sin (h.2 : ℂ) ^ 2 + Complex.cos (h.2 : ℂ) ^ 2 = 1 :=
        Complex.sin_sq_add_cos_sq _
      have emove :
          (C.move h p).2 =
            (Real.cos h.2 * p.2.1 - Real.sin h.2 * p.2.2,
              Real.sin h.2 * p.2.1 + Real.cos h.2 * p.2.2) := by
        cases C <;> first | exact hC.elim | simp [Domain.move, rotatePoint]
      rw [seen_pipe hC, e0]
      ext i
      fin_cases i
      · simp [NearWave.turning_apply, rotateVec]
      · simp [NearWave.turning_apply, rotateVec, emove]
        linear_combination
          (-(c * (phaseOf k h * ψ p 0) * p.2.2)) * hcs'
      · simp [NearWave.turning_apply, rotateVec, emove]
        linear_combination
          (c * (phaseOf k h * ψ p 0) * p.2.1) * hcs'
    · intro p
      have e := congrArg (fun f : CVec => f 0) (hψ.fderiv_angle hC p)
      simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul,
        smul_eq_mul, spin, Matrix.cons_val_zero, add_zero] at e
      rw [Fin.sum_univ_three]
      simp only [hder]
      simp only [NearWave.turning_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, a1, a2]
      push_cast at e ⊢
      linear_combination c * e + ψ p 0 * hc1
    · intro p
      simp [NearWave.turning_apply]

/-- The two-term pipe field, with a harmless zero term for `fderiv_sum3`. -/
private noncomputable def pipeCutField
    (ζ : ℝ → ℝ) (ψ χ : Point → CVec) (R : ℝ) : Point → CVec :=
  fun p =>
    term (scaledCut ζ R) (fun _ => 1)
        (ContinuousLinearMap.id ℂ CVec) ψ p +
      term (deriv (scaledCut ζ R)) (fun _ => 1)
        (ContinuousLinearMap.id ℂ CVec) χ p +
      term (scaledCut ζ R) (fun _ => 1) 0 ψ p

/-- The corrector restores the divergence condition at every positive scale. -/
private theorem pipe_scaled_family_isLocalTest
    {C : Domain} {k : ℝ × ℝ} {ψ χ : Point → CVec}
    (hC : C.IsPipe) (hψ : IsWaveField C k ψ)
    (hχ : ContDiff ℝ ∞ χ)
    (hz : ∃ ρ < 1, ∀ p, ρ ≤ C.height p → χ p = 0)
    (hd : ∀ p, ψ p 0 + (χ p 0 * 0 +
      ∑ j, fderiv ℝ χ p (axis j) j) = 0)
    (h0 : ∀ p, χ p 0 = 0)
    {ζ : ℝ → ℝ} (hζ : IsCut ζ) (R : ℝ) (hR : 0 < R) :
    IsLocalTest C R (pipeCutField ζ ψ χ R) := by
  let α : ℝ → ℝ := scaledCut ζ R
  have s : ContDiff ℝ ∞ α := contDiff_scaledCut hζ.smooth R
  have s' : ContDiff ℝ ∞ (deriv α) :=
    (contDiff_infty_iff_deriv.1 s).2
  have one : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)) := contDiff_const
  have c₁ := contDiff_term
    (M := ContinuousLinearMap.id ℂ CVec) s one hψ.smooth
  have c₂ := contDiff_term
    (M := ContinuousLinearMap.id ℂ CVec) s' one hχ
  have c₃ := contDiff_term
    (M := (0 : CVec →L[ℂ] CVec)) s one hψ.smooth
  have a0 : (axis 0).1 = 1 ∧ (axis 0).2.2 = 0 := by simp [axis]
  have a1 : (axis 1).1 = 0 ∧ (axis 1).2.2 = 0 := by simp [axis]
  have a2 : (axis 2).1 = 0 ∧ (axis 2).2.2 = 1 := by simp [axis]
  change IsLocalTest C R
    (fun p =>
      term α (fun _ => 1) (ContinuousLinearMap.id ℂ CVec) ψ p +
        term (deriv α) (fun _ => 1) (ContinuousLinearMap.id ℂ CVec) χ p +
        term α (fun _ => 1) 0 ψ p)
  refine
    { smooth := (c₁.add c₂).add c₃
      divergence_eq_zero := ?_
      zero_near_walls := ?_
      zero_near_ends := ?_ }
  · intro p
    rw [CutWave.divergence_eq ((c₁.add c₂).add c₃)]
    simp only [fderiv_sum3 c₁ c₂ c₃, PiLp.add_apply]
    have e := hψ.divergence_row p
    have e' := hd p
    rw [Fin.sum_univ_three] at e e' ⊢
    simp only [fderiv_term s one hψ.smooth, fderiv_term s' one hχ,
      a0.1, a0.2, a1.1, a1.2, a2.1, a2.2,
      PiLp.add_apply, PiLp.smul_apply, Complex.real_smul,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply,
      PiLp.zero_apply, h0, deriv_const]
    push_cast
    linear_combination (α p.1 : ℂ) * e +
      ((deriv α p.1 : ℝ) : ℂ) * e'
  · obtain ⟨ρ₁, hρ₁, h₁⟩ := hψ.zero_near_walls
    obtain ⟨ρ₂, hρ₂, h₂⟩ := hz
    refine ⟨max ρ₁ ρ₂, max_lt hρ₁ hρ₂, ?_⟩
    intro p hp
    simp [term, h₁ p ((le_max_left _ _).trans hp),
      h₂ p ((le_max_right _ _).trans hp)]
  · refine ⟨(3 / 4 : ℝ) * R, by nlinarith, ?_⟩
    intro p hp
    rcases hp with hp | ⟨hn, _⟩
    · have hj := scaledCut_zero_jet hζ hR hp
      have hzα : α p.1 = 0 := hj.1
      have hzdα : deriv α p.1 = 0 := hj.2.1
      simp [term, hzα, hzdα]
    · exact absurd hC hn

/-- Phase covariance alone gives invariance of the velocity and gradient norms. -/
private theorem covariant_field_norm_move
    {C : Domain} {k : ℝ × ℝ} {χ : Point → CVec}
    (hχ : ContDiff ℝ ∞ χ)
    (hs : ∀ h p, C.seen h χ p = phaseOf k h • χ p)
    (h : ℝ × ℝ) (p : Point) :
    ‖χ (C.move h p)‖ = ‖χ p‖ ∧
      ‖gradientC χ (C.move h p)‖ = ‖gradientC χ p‖ := by
  have hseen : C.seen h χ = phaseOf k h • χ := by
    funext q
    exact hs h q
  have hgrad :
      C.seenMat h (gradientC χ) p = phaseOf k h • gradientC χ p := by
    rw [← gradientC_seen hχ, hseen, gradientC_smul hχ]
  constructor
  · simpa only [Domain.seen, Domain.norm_turn, norm_smul,
      norm_phaseOf, one_mul] using congrArg norm (hs h p)
  · simpa only [Domain.seenMat, Domain.norm_turnMat, norm_smul,
      norm_phaseOf, one_mul] using congrArg norm hgrad

/-- In particular the pipe corrector and its gradient are uniformly bounded.
No divergence or wall condition on the corrector is needed. -/
private theorem covariant_field_exists_norm_bound
    {C : Domain} {k : ℝ × ℝ} {χ : Point → CVec}
    (hχ : ContDiff ℝ ∞ χ)
    (hs : ∀ h p, C.seen h χ p = phaseOf k h • χ p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p, C.height p < 1 →
      ‖χ p‖ ≤ A ∧ ‖gradientC χ p‖ ≤ A := by
  obtain ⟨A, hA0, hA⟩ :=
    NearWave.exists_bound_window C 1 hχ.continuous
  obtain ⟨B, _hB0, hB⟩ :=
    NearWave.exists_bound_window C 1 (continuous_gradientC hχ)
  refine ⟨max A B, hA0.trans (le_max_left A B), ?_⟩
  intro p hp
  obtain ⟨h, hh⟩ := exists_move_mem_unit_window C hp
  have hn := covariant_field_norm_move hχ hs h p
  constructor
  · calc
      ‖χ p‖ = ‖χ (C.move h p)‖ := hn.1.symm
      _ ≤ A := hA _ hh
      _ ≤ max A B := le_max_left A B
  · calc
      ‖gradientC χ p‖ = ‖gradientC χ (C.move h p)‖ := hn.2.symm
      _ ≤ B := hB _ hh
      _ ≤ max A B := le_max_right A B

private def pipeCrossSection : Set (ℝ × ℝ) :=
  {q | Real.sqrt (q.1 ^ 2 + q.2 ^ 2) < 1}

private theorem measurableSet_pipeCrossSection :
    MeasurableSet pipeCrossSection := by
  have hc : Continuous
      (fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) := by
    fun_prop
  exact (isOpen_lt hc continuous_const).measurableSet

private theorem pipe_region_eq_prod
    (C : Domain) (hC : C.IsPipe) :
    {p : Point | C.height p < 1} =
      (univ : Set ℝ) ×ˢ pipeCrossSection := by
  ext p
  cases C <;> simp_all [Domain.IsPipe, Domain.height, pipeCrossSection]

private theorem pipe_unitCell_eq_prod
    (C : Domain) (hC : C.IsPipe) :
    C.unitCell = Ioo (0 : ℝ) 1 ×ˢ pipeCrossSection := by
  ext p
  cases C <;>
    simp_all [Domain.IsPipe, Domain.unitCell, Domain.height, pipeCrossSection]

private theorem pipe_move_stream_center
    (C : Domain) (hC : C.IsPipe) (p : Point) :
    C.move (-p.1, 0) p = (0, p.2) := by
  rcases p with ⟨x, y, z⟩
  cases C <;> simp_all [Domain.IsPipe, Domain.move, rotatePoint]

/-- In the pipe only the transverse coordinates enter the wave energy density. -/
private theorem energyDensityC_pipe_separated
    (F : ShearFlow) (hF : F.Admissible) (hC : F.domain.IsPipe)
    {ν : ℝ} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ) (p : Point)
    (hp : F.domain.height p < 1) :
    F.energyDensityC ν ψ p = F.energyDensityC ν ψ (0, p.2) := by
  have he := energyDensityC_move F hF (ν := ν) hψ (-p.1, 0) p hp
  rw [pipe_move_stream_center F.domain hC p] at he
  exact he.symm

/-- A separated density over a streamwise interval and the pipe cross-section. -/
private theorem integral_pipe_product
    (s : Set ℝ) (f : ℝ → ℝ) (g : ℝ × ℝ → ℝ) :
    (∫ p in s ×ˢ pipeCrossSection, f p.1 * g p.2) =
      (∫ x in s, f x) * ∫ q in pipeCrossSection, g q := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod_mul f g

/-- The leading pipe energy has exactly linear growth in the scale. -/
private theorem pipe_scaled_leading_energy
    (F : ShearFlow) (hF : F.Admissible) (hC : F.domain.IsPipe)
    {ν : ℝ} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ) (ζ : ℝ → ℝ)
    {R : ℝ} (hR : 0 < R) :
    (∫ p in {p | F.domain.height p < 1},
      scaledCut ζ R p.1 ^ 2 * F.energyDensityC ν ψ p) =
      R * (∫ x, ζ x ^ 2) *
        (∫ p in F.domain.unitCell, F.energyDensityC ν ψ p) := by
  let g : ℝ × ℝ → ℝ := fun q => F.energyDensityC ν ψ (0, q)
  have hregion : MeasurableSet {p : Point | F.domain.height p < 1} := by
    rw [pipe_region_eq_prod F.domain hC]
    exact MeasurableSet.univ.prod measurableSet_pipeCrossSection
  have hunit :
      (∫ p in F.domain.unitCell, F.energyDensityC ν ψ p) =
        ∫ q in pipeCrossSection, g q := by
    calc
      (∫ p in F.domain.unitCell, F.energyDensityC ν ψ p) =
          ∫ p in F.domain.unitCell, (1 : ℝ) * g p.2 := by
            apply setIntegral_congr_fun F.domain.measurableSet_unitCell
            intro p hp
            simpa only [one_mul, g] using
              energyDensityC_pipe_separated F hF hC hψ p hp.2.1
      _ = (∫ x in Ioo (0 : ℝ) 1, (1 : ℝ)) *
          ∫ q in pipeCrossSection, g q := by
            rw [pipe_unitCell_eq_prod F.domain hC]
            exact integral_pipe_product (Ioo (0 : ℝ) 1) (fun _ => 1) g
      _ = ∫ q in pipeCrossSection, g q := by simp
  calc
    (∫ p in {p | F.domain.height p < 1},
        scaledCut ζ R p.1 ^ 2 * F.energyDensityC ν ψ p) =
        ∫ p in {p | F.domain.height p < 1},
          scaledCut ζ R p.1 ^ 2 * g p.2 := by
            apply setIntegral_congr_fun hregion
            intro p hp
            change scaledCut ζ R p.1 ^ 2 * F.energyDensityC ν ψ p =
              scaledCut ζ R p.1 ^ 2 * F.energyDensityC ν ψ (0, p.2)
            rw [energyDensityC_pipe_separated F hF hC hψ p hp]
    _ = (∫ x, scaledCut ζ R x ^ 2) *
        ∫ q in pipeCrossSection, g q := by
            rw [pipe_region_eq_prod F.domain hC]
            simpa only [Measure.restrict_univ] using
              (integral_pipe_product (univ : Set ℝ)
                (fun x => scaledCut ζ R x ^ 2) g)
    _ = R * (∫ x, ζ x ^ 2) *
        (∫ p in F.domain.unitCell, F.energyDensityC ν ψ p) := by
            rw [integral_scaledCut_sq hR, ← hunit]

private theorem contDiff_pipeCutField
    {ζ : ℝ → ℝ} (hζ : IsCut ζ)
    {ψ χ : Point → CVec}
    (hψ : ContDiff ℝ ∞ ψ) (hχ : ContDiff ℝ ∞ χ) (R : ℝ) :
    ContDiff ℝ ∞ (pipeCutField ζ ψ χ R) := by
  have hs := contDiff_scaledCut hζ.smooth R
  have hs' := (contDiff_infty_iff_deriv.1 hs).2
  have one : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)) := contDiff_const
  exact
    ((contDiff_term (M := ContinuousLinearMap.id ℂ CVec) hs one hψ).add
      (contDiff_term (M := ContinuousLinearMap.id ℂ CVec) hs' one hχ)).add
        (contDiff_term (M := (0 : CVec →L[ℂ] CVec)) hs one hψ)

/-- The pipe velocity correction is uniformly of order `1 / R`. -/
private theorem pipe_scaled_velocity_error
    {C : Domain} {k : ℝ × ℝ} {ψ χ : Point → CVec}
    (hχ : ContDiff ℝ ∞ χ)
    (hs : ∀ h p, C.seen h χ p = phaseOf k h • χ p)
    {ζ : ℝ → ℝ} (hζ : IsCut ζ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 1 ≤ R → ∀ p : Point,
      C.height p < 1 →
        ‖pipeCutField ζ ψ χ R p - scaledCut ζ R p.1 • ψ p‖ ≤ D / R := by
  obtain ⟨B, hB0, hB⟩ := exists_scaledCut_jet_bound hζ
  obtain ⟨A, hA0, hA⟩ := covariant_field_exists_norm_bound hχ hs
  refine ⟨B * A, mul_nonneg hB0 hA0, ?_⟩
  intro R hR p hp
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have he :
      pipeCutField ζ ψ χ R p - scaledCut ζ R p.1 • ψ p =
        deriv (scaledCut ζ R) p.1 • χ p := by
    simp only [pipeCutField, term, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.zero_apply, mul_one, smul_zero, add_zero]
    abel
  rw [he, norm_smul, Real.norm_eq_abs]
  calc
    |deriv (scaledCut ζ R) p.1| * ‖χ p‖ ≤ (B / R) * A :=
      mul_le_mul (hB R hRpos p.1).2.1 (hA p hp).1
        (norm_nonneg _) (div_nonneg hB0 hRpos.le)
    _ = B * A / R := by ring

/-- The error of the pipe field in the gradient is uniformly of order `1 / R`. -/
private theorem pipe_scaled_gradient_error
    {C : Domain} {k : ℝ × ℝ} {ψ χ : Point → CVec}
    (hψ : IsWaveField C k ψ)
    (hχ : ContDiff ℝ ∞ χ)
    (hs : ∀ h p, C.seen h χ p = phaseOf k h • χ p)
    {ζ : ℝ → ℝ} (hζ : IsCut ζ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 1 ≤ R → ∀ p : Point,
      C.height p < 1 →
        ‖gradientC (pipeCutField ζ ψ χ R) p -
            scaledCut ζ R p.1 • gradientC ψ p‖ ≤ D / R := by
  obtain ⟨B, hB0, hB⟩ := exists_scaledCut_jet_bound hζ
  obtain ⟨A, hA0, hA⟩ := waveField_exists_norm_bound hψ
  obtain ⟨A', hA0', hA'⟩ := covariant_field_exists_norm_bound hχ hs
  set m : ℝ := ‖ContinuousLinearMap.id ℂ CVec‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg _
  refine ⟨3 * (B * A + 2 * B * m * A'), by positivity, ?_⟩
  intro R hR p hp
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let α : ℝ → ℝ := scaledCut ζ R
  have s : ContDiff ℝ ∞ α := contDiff_scaledCut hζ.smooth R
  have s' : ContDiff ℝ ∞ (deriv α) := (contDiff_infty_iff_deriv.1 s).2
  have one : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)) := contDiff_const
  have hx := hB R hRpos p.1
  have hBR₂ : B / R ^ 2 ≤ B / R :=
    div_le_div_of_nonneg_left hB0 hRpos (by nlinarith)
  have hφ := contDiff_pipeCutField hζ hψ.smooth hχ R
  have hstep : ∀ j : Fin 3,
      ‖fderiv ℝ (pipeCutField ζ ψ χ R) p (axis j) -
          scaledCut ζ R p.1 • fderiv ℝ ψ p (axis j)‖ ≤ (B * A + 2 * B * m * A') / R := by
    intro j
    have haxis : |(axis j).1| ≤ 1 ∧ |(axis j).2.2| ≤ 1 := by
      fin_cases j <;> norm_num [axis]
    have c₁ := contDiff_term (M := ContinuousLinearMap.id ℂ CVec) s one hψ.smooth
    have c₂ := contDiff_term (M := ContinuousLinearMap.id ℂ CVec) s' one hχ
    have c₃ := contDiff_term (M := (0 : CVec →L[ℂ] CVec)) s one hψ.smooth
    have he :
        fderiv ℝ (pipeCutField ζ ψ χ R) p (axis j) - α p.1 • fderiv ℝ ψ p (axis j) =
          (deriv α p.1 * (axis j).1) • ψ p +
            fderiv ℝ (term (deriv α) (fun _ => 1) (ContinuousLinearMap.id ℂ CVec) χ) p (axis j) := by
      change
        fderiv ℝ
            (fun q =>
              term α (fun _ => 1) (ContinuousLinearMap.id ℂ CVec) ψ q +
                term (deriv α) (fun _ => 1) (ContinuousLinearMap.id ℂ CVec) χ q +
                term α (fun _ => 1) 0 ψ q) p (axis j) -
            α p.1 • fderiv ℝ ψ p (axis j) = _
      rw [fderiv_sum3 c₁ c₂ c₃, fderiv_term s one hψ.smooth, fderiv_term s one hψ.smooth]
      simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply,
        deriv_const, smul_zero, add_zero, mul_one, zero_mul, mul_zero]
      abel
    have ht₁ : ‖(deriv α p.1 * (axis j).1) • ψ p‖ ≤ B * A / R := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc
        |deriv α p.1| * |(axis j).1| * ‖ψ p‖ ≤ (B / R) * 1 * A :=
          mul_le_mul (mul_le_mul hx.2.1 haxis.1 (abs_nonneg _) (div_nonneg hB0 hRpos.le))
            (hA p hp).1 (norm_nonneg _) (by positivity)
        _ = B * A / R := by ring
    have hG : ‖fderiv ℝ χ p (axis j)‖ ≤ A' :=
      (norm_fderiv_axis_le (hχ.differentiable (by simp)) p j).trans (hA' p hp).2
    have ht₂ :
        ‖fderiv ℝ (term (deriv α) (fun _ => 1) (ContinuousLinearMap.id ℂ CVec) χ) p (axis j)‖ ≤
          2 * B * m * A' / R := by
      calc
        _ ≤ (B / R) * 1 * (m * A') + ((B / R) * 1 + (B / R) * 0) * (m * A') :=
          norm_fderiv_term_axis_le s' one hχ hx.2.1 (by simp)
            (hx.2.2.trans hBR₂) (by simp) (hA' p hp).1 hG
        _ = 2 * B * m * A' / R := by ring
    change ‖fderiv ℝ (pipeCutField ζ ψ χ R) p (axis j) - α p.1 • fderiv ℝ ψ p (axis j)‖ ≤ _
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add ht₁ ht₂).trans (le_of_eq ?_))
    ring
  calc
    ‖gradientC (pipeCutField ζ ψ χ R) p - scaledCut ζ R p.1 • gradientC ψ p‖ ≤
        3 * ((B * A + 2 * B * m * A') / R) :=
      gradientC_sub_smul_le_of_axis hφ hψ.smooth p (scaledCut ζ R p.1)
        (div_nonneg (by positivity) hRpos.le) hstep
    _ = 3 * (B * A + 2 * B * m * A') / R := by ring

/-- The error of the pipe field in the energy density is uniformly of order `1 / R`. -/
private theorem pipe_scaled_pointwise_energy_error
    (F : ShearFlow) (hF : F.Admissible)
    {ν : ℝ} {k : ℝ × ℝ} {ψ χ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ)
    (hχ : ContDiff ℝ ∞ χ)
    (hs : ∀ h p, F.domain.seen h χ p = phaseOf k h • χ p)
    {ζ : ℝ → ℝ} (hζ : IsCut ζ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 1 ≤ R → ∀ p : Point,
      F.domain.height p < 1 →
        |F.energyDensityC ν (pipeCutField ζ ψ χ R) p -
          scaledCut ζ R p.1 ^ 2 * F.energyDensityC ν ψ p| ≤ D / R := by
  obtain ⟨B, hB0, hB⟩ := exists_scaledCut_jet_bound hζ
  obtain ⟨A, hA0, hA⟩ := waveField_exists_norm_bound hψ
  obtain ⟨Dv, hDv, hvelocity⟩ := pipe_scaled_velocity_error (ψ := ψ) hχ hs hζ
  obtain ⟨Dg, hDg, hgradient⟩ := pipe_scaled_gradient_error hψ hχ hs hζ
  obtain ⟨K, hK0, hK⟩ := F.exists_partialD_bound hF
  let T : ℝ := B * A
  have hT : 0 ≤ T := mul_nonneg hB0 hA0
  let D : ℝ :=
    |ν| * (2 * T + Dg) * Dg + 3 * K * (2 * T + Dv) * Dv
  refine ⟨D, by dsimp only [D]; positivity, ?_⟩
  intro R hR p hp
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let θ : ℝ := scaledCut ζ R p.1
  have hθ : |θ| ≤ B := (hB R hRpos p.1).1
  have hv : ‖θ • ψ p‖ ≤ T := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hθ (hA p hp).1 (norm_nonneg _) hB0
  have hg : ‖θ • gradientC ψ p‖ ≤ T := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hθ (hA p hp).2 (norm_nonneg _) hB0
  have hve : ‖pipeCutField ζ ψ χ R p - θ • ψ p‖ ≤ Dv / R := hvelocity R hR p hp
  have hge : ‖gradientC (pipeCutField ζ ψ χ R) p - θ • gradientC ψ p‖ ≤ Dg / R := hgradient R hR p hp
  have hDvR : Dv / R ≤ Dv := by
    apply (div_le_iff₀ hRpos).2
    nlinarith [mul_nonneg hDv (sub_nonneg.mpr hR)]
  have hDgR : Dg / R ≤ Dg := by
    apply (div_le_iff₀ hRpos).2
    nlinarith [mul_nonneg hDg (sub_nonneg.mpr hR)]
  have hφ : ‖pipeCutField ζ ψ χ R p‖ ≤ T + Dv := by
    have h := norm_add_le (pipeCutField ζ ψ χ R p - θ • ψ p) (θ • ψ p)
    rw [sub_add_cancel] at h
    linarith
  have hG : ‖gradientC (pipeCutField ζ ψ χ R) p‖ ≤ T + Dg := by
    have h := norm_add_le (gradientC (pipeCutField ζ ψ χ R) p - θ • gradientC ψ p) (θ • gradientC ψ p)
    rw [sub_add_cancel] at h
    linarith
  have hhom :
      ν * ‖θ • gradientC ψ p‖ ^ 2 +
          (F.productionC (θ • ψ p) p).re =
        θ ^ 2 * F.energyDensityC ν ψ p :=
    energy_quadratic_real_smul F ν θ (ψ p) (gradientC ψ p) p
  change
    |(ν * ‖gradientC (pipeCutField ζ ψ χ R) p‖ ^ 2 +
        (F.productionC (pipeCutField ζ ψ χ R p) p).re) -
      θ ^ 2 * F.energyDensityC ν ψ p| ≤ D / R
  rw [← hhom]
  calc
    _ ≤
        |ν| *
            (‖gradientC (pipeCutField ζ ψ χ R) p‖ +
              ‖θ • gradientC ψ p‖) *
            ‖gradientC (pipeCutField ζ ψ χ R) p -
              θ • gradientC ψ p‖ +
          3 * K *
            (‖pipeCutField ζ ψ χ R p‖ + ‖θ • ψ p‖) *
            ‖pipeCutField ζ ψ χ R p - θ • ψ p‖ :=
      energy_quadratic_difference_le F ν (hK p hp)
        (pipeCutField ζ ψ χ R p) (θ • ψ p)
        (gradientC (pipeCutField ζ ψ χ R) p)
        (θ • gradientC ψ p)
    _ ≤ |ν| * (2 * T + Dg) * (Dg / R) +
        3 * K * (2 * T + Dv) * (Dv / R) := by
      apply add_le_add
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ν)
        · exact hge
        · exact norm_nonneg _
        · positivity
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        · exact hve
        · exact norm_nonneg _
        · positivity
    _ = D / R := by
      dsimp only [D]
      ring

/-- The pipe field and its gradient vanish where the cutoff has a zero two-jet. -/
private theorem pipeCutField_zero_jet
    {ψ χ : Point → CVec} (hψ : ContDiff ℝ ∞ ψ) (hχ : ContDiff ℝ ∞ χ)
    {ζ : ℝ → ℝ} (hζ : IsCut ζ) {R : ℝ} (hR : 0 < R)
    {p : Point} (hp : (3 / 4 : ℝ) * R ≤ |p.1|) :
    pipeCutField ζ ψ χ R p = 0 ∧ gradientC (pipeCutField ζ ψ χ R) p = 0 := by
  let α : ℝ → ℝ := scaledCut ζ R
  have s : ContDiff ℝ ∞ α := contDiff_scaledCut hζ.smooth R
  have s' : ContDiff ℝ ∞ (deriv α) := (contDiff_infty_iff_deriv.1 s).2
  have one : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)) := contDiff_const
  have c₁ := contDiff_term (M := ContinuousLinearMap.id ℂ CVec) s one hψ
  have c₂ := contDiff_term (M := ContinuousLinearMap.id ℂ CVec) s' one hχ
  have c₃ := contDiff_term (M := (0 : CVec →L[ℂ] CVec)) s one hψ
  have hfield := contDiff_pipeCutField hζ hψ hχ R
  obtain ⟨hz, hz', hz''⟩ : α p.1 = 0 ∧ deriv α p.1 = 0 ∧ deriv (deriv α) p.1 = 0 :=
    scaledCut_zero_jet hζ hR hp
  have hd : ∀ v : Point, fderiv ℝ (pipeCutField ζ ψ χ R) p v = 0 := by
    intro v
    change
      fderiv ℝ
        (fun q =>
          term α (fun _ => 1) (ContinuousLinearMap.id ℂ CVec) ψ q +
            term (deriv α) (fun _ => 1) (ContinuousLinearMap.id ℂ CVec) χ q +
            term α (fun _ => 1) 0 ψ q) p v = 0
    rw [fderiv_sum3 c₁ c₂ c₃]
    simp only [fderiv_term s one hψ, fderiv_term s' one hχ]
    simp [hz, hz', hz'']
  constructor
  · change
      term α (fun _ => 1) (ContinuousLinearMap.id ℂ CVec) ψ p +
        term (deriv α) (fun _ => 1) (ContinuousLinearMap.id ℂ CVec) χ p +
        term α (fun _ => 1) 0 ψ p = 0
    simp [term, hz, hz']
  · ext ji
    rw [gradientC_row (hfield.differentiable (by simp))]
    simp only [hd, PiLp.zero_apply]

private theorem pipe_window_eq_prod
    (C : Domain) (hC : C.IsPipe) (R : ℝ) :
    C.window R = Ioo (-R) R ×ˢ pipeCrossSection := by
  ext p
  cases C <;>
    simp_all [Domain.IsPipe, Domain.window, Domain.height, pipeCrossSection, abs_lt, and_assoc]

private theorem pipe_integral_eq_window
    (C : Domain) (hC : C.IsPipe) (R : ℝ) (f : Point → ℝ)
    (hz : ∀ p, C.height p < 1 → p ∉ C.window R → f p = 0) :
    (∫ p in {p | C.height p < 1}, f p) =
      ∫ p in C.window R, f p := by
  have hr : MeasurableSet {p : Point | C.height p < 1} := by
    rw [pipe_region_eq_prod C hC]
    exact MeasurableSet.univ.prod measurableSet_pipeCrossSection
  have hw : MeasurableSet (C.window R) :=
    (C.isOpen_window R).measurableSet
  have he :
      (∫ p in C.window R, f p ∂(volume.restrict {p | C.height p < 1})) =
        ∫ p, f p ∂(volume.restrict {p | C.height p < 1}) := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ae_restrict_mem hr] with p hp
    exact hz p hp
  have hsub : C.window R ⊆ {p | C.height p < 1} :=
    C.window_subset_region R
  simpa only [Measure.restrict_restrict hw, inter_eq_left.mpr hsub,
    inter_eq_right.mpr hsub] using he.symm

private theorem pipe_integral_const_window
    (C : Domain) (hC : C.IsPipe) {R : ℝ} (hR : 0 < R) (c : ℝ) :
    (∫ p in C.window R, c) = c * (2 * R) * ∫ q in pipeCrossSection, (1 : ℝ) := by
  have hc : (∫ x in Ioo (-R) R, c) = c * (2 * R) := by
    have hn : 0 ≤ R + R := by linarith
    simp [Real.volume_Ioo, sub_neg_eq_add, two_mul, hn, Measure.real]
    ring
  calc
    (∫ p in C.window R, c) = ∫ p in C.window R, c * (1 : ℝ) := by simp
    _ = (∫ x in Ioo (-R) R, c) * ∫ q in pipeCrossSection, (1 : ℝ) := by
      rw [pipe_window_eq_prod C hC R]
      exact integral_pipe_product (Ioo (-R) R) (fun _ => c) (fun _ => 1)
    _ = _ := by rw [hc]

/-- The remaining pipe estimate is just a scale-independent bound on the
integrated correction. The leading integral is evaluated separately. -/
private theorem pipe_scaled_energy_error
    (F : ShearFlow) (hF : F.Admissible) (hC : F.domain.IsPipe)
    {ν : ℝ} {k : ℝ × ℝ} {ψ χ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ)
    (hχ : ContDiff ℝ ∞ χ)
    (hs : ∀ h p, F.domain.seen h χ p = phaseOf k h • χ p)
    {ζ : ℝ → ℝ} (hζ : IsCut ζ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ p in {p | F.domain.height p < 1},
        F.energyDensityC ν (pipeCutField ζ ψ χ R) p) ≤
          (∫ p in {p | F.domain.height p < 1},
            scaledCut ζ R p.1 ^ 2 * F.energyDensityC ν ψ p) + B := by
  obtain ⟨D, hD, hpoint⟩ :=
    pipe_scaled_pointwise_energy_error F hF (ν := ν) hψ hχ hs hζ
  have hcross : 0 ≤ ∫ q in pipeCrossSection, (1 : ℝ) := integral_nonneg fun _ => zero_le_one
  refine ⟨2 * D * ∫ q in pipeCrossSection, (1 : ℝ), by positivity, ?_⟩
  intro R hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let f : Point → ℝ := F.energyDensityC ν (pipeCutField ζ ψ χ R)
  let g : Point → ℝ := fun p => scaledCut ζ R p.1 ^ 2 * F.energyDensityC ν ψ p
  have hw : MeasurableSet (F.domain.window R) :=
    (F.domain.isOpen_window R).measurableSet
  have hφ := contDiff_pipeCutField hζ hψ.smooth hχ R
  have hf : Integrable f (F.domain.windowMeasure R) :=
    integrable_energyDensityC_window_of_smooth F hF ν R hφ
  have hψi : Integrable (F.energyDensityC ν ψ) (F.domain.windowMeasure R) :=
    integrable_energyDensityC_window_of_smooth F hF ν R hψ.smooth
  have hθ : Continuous (fun p : Point => scaledCut ζ R p.1 ^ 2) :=
    ((contDiff_scaledCut hζ.smooth R).continuous.comp continuous_fst).pow 2
  have hgm : AEStronglyMeasurable g (F.domain.windowMeasure R) :=
    hθ.aestronglyMeasurable.mul hψi.aestronglyMeasurable
  have he : Integrable (fun p => f p - g p) (F.domain.windowMeasure R) := by
    apply (integrable_const (D / R)).mono'
    · exact hf.aestronglyMeasurable.sub hgm
    · filter_upwards [ae_restrict_mem hw] with p hp
      simpa only [Real.norm_eq_abs] using hpoint R hR p hp.2.1
  have hg : Integrable g (F.domain.windowMeasure R) := by
    have hh := hf.sub he
    change Integrable (fun p => f p - (f p - g p))
      (F.domain.windowMeasure R) at hh
    have hhfun : (fun p => f p - (f p - g p)) = g := by
      funext p
      ring
    rwa [hhfun] at hh
  have hi :
      (∫ p, f p ∂F.domain.windowMeasure R) ≤
        ∫ p, g p + D / R ∂F.domain.windowMeasure R := by
    apply integral_mono_ae hf (hg.add (integrable_const _))
    filter_upwards [ae_restrict_mem hw] with p hp
    change f p ≤ g p + D / R
    have hpbound : f p - g p ≤ D / R :=
      (le_abs_self _).trans (hpoint R hR p hp.2.1)
    linarith only [hpbound]
  rw [integral_add hg (integrable_const _)] at hi
  have hconst :
      (∫ p, D / R ∂F.domain.windowMeasure R) = 2 * D * ∫ q in pipeCrossSection, (1 : ℝ) := by
    change (∫ p in F.domain.window R, D / R) = _
    rw [pipe_integral_const_window F.domain hC hRpos]
    field_simp [hRpos.ne']
  rw [hconst] at hi
  have hfar : ∀ p : Point, F.domain.height p < 1 →
      p ∉ F.domain.window R → (3 / 4 : ℝ) * R ≤ |p.1| := by
    intro p hp hn
    have hx : R ≤ |p.1| := by
      apply le_of_not_gt
      intro hx
      exact hn ⟨hx, hp, fun h => absurd hC h⟩
    linarith
  have hfzero : ∀ p, F.domain.height p < 1 →
      p ∉ F.domain.window R → f p = 0 := by
    intro p hp hn
    obtain ⟨hv, hgzero⟩ := pipeCutField_zero_jet hψ.smooth hχ hζ hRpos (hfar p hp hn)
    simp [f, ShearFlow.energyDensityC, hv, hgzero]
  have hgzero : ∀ p, F.domain.height p < 1 →
      p ∉ F.domain.window R → g p = 0 := by
    intro p hp hn
    have hj := scaledCut_zero_jet hζ hRpos (hfar p hp hn)
    simp [g, hj.1]
  change
    (∫ p in {p | F.domain.height p < 1}, f p) ≤
      (∫ p in {p | F.domain.height p < 1}, g p) + 2 * D * ∫ q in pipeCrossSection, (1 : ℝ)
  rw [pipe_integral_eq_window F.domain hC R f hfzero,
    pipe_integral_eq_window F.domain hC R g hgzero]
  exact hi

/-- The outstanding quantitative estimate for the explicit pipe family.
Only phase covariance and smoothness of the corrector are needed for this estimate;
the divergence and wall conditions are handled separately. -/
private theorem pipe_scaled_energy_bound
    (F : ShearFlow) (hF : F.Admissible) (hC : F.domain.IsPipe)
    {ν : ℝ} {k : ℝ × ℝ} {ψ χ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ)
    (hχ : ContDiff ℝ ∞ χ)
    (hs : ∀ h p, F.domain.seen h χ p = phaseOf k h • χ p)
    {ζ : ℝ → ℝ} (hζ : IsCut ζ) :
    ∃ a : ℝ, 0 < a ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ R : ℝ, 1 ≤ R →
        (∫ p in {p | F.domain.height p < 1},
          F.energyDensityC ν (pipeCutField ζ ψ χ R) p) ≤
            R * a *
                (∫ p in F.domain.unitCell, F.energyDensityC ν ψ p) + B := by
  obtain ⟨B, hB, herror⟩ :=
    pipe_scaled_energy_error F hF hC (ν := ν) hψ hχ hs hζ
  refine ⟨∫ x, ζ x ^ 2, cut_sq_mass_pos hζ, B, hB, ?_⟩
  intro R hR
  have he := herror R hR
  rw [pipe_scaled_leading_energy F hF hC hψ ζ
    (lt_of_lt_of_le zero_lt_one hR)] at he
  exact he

/-- A negative linear leading term eventually dominates a constant error. -/
private theorem exists_scale_linear_energy_neg
    {E a B : ℝ} (hE : E < 0) (ha : 0 < a) :
    ∃ R : ℝ, 1 ≤ R ∧ R * a * E + B < 0 := by
  have hA : 0 < -(a * E) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg ha hE)
  let R : ℝ := max 1 ((B + 1) / (-(a * E)))
  have hR : 1 ≤ R := le_max_left _ _
  have hquot : (B + 1) / (-(a * E)) ≤ R := le_max_right _ _
  have hBR : B + 1 ≤ R * (-(a * E)) :=
    (div_le_iff₀ hA).1 hquot
  refine ⟨R, hR, ?_⟩
  nlinarith only [hBR]

end PipeCutoff

/-- The pipe localization case, separated from the explicit channel family. -/
private theorem exists_localTest_energy_neg_pipe
    (F : ShearFlow) (hF : F.Admissible) (hC : F.domain.IsPipe)
    {ν : ℝ} {k : ℝ × ℝ} (h0 : k ≠ 0) {ψ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ)
    (hneg : ∫ p in F.domain.unitCell, F.energyDensityC ν ψ p < 0) :
    ∃ (L : ℝ) (φ : Point → CVec), IsLocalTest F.domain L φ ∧
      ∫ p in {p | F.domain.height p < 1}, F.energyDensityC ν φ p < 0 := by
  obtain ⟨χ, hχ, hz, hs, hd, hχ0⟩ := exists_pipe_corrector hC h0 hψ
  obtain ⟨ζ, hζ⟩ := CutWave.exists_cut
  obtain ⟨a, ha, B, _hB, hbound⟩ :=
    pipe_scaled_energy_bound F hF hC (ν := ν) hψ hχ hs hζ
  obtain ⟨R, hR, hRneg⟩ :=
    exists_scale_linear_energy_neg (B := B) hneg ha
  refine ⟨R, pipeCutField ζ ψ χ R, ?_, (hbound R hR).trans_lt hRneg⟩
  exact pipe_scaled_family_isLocalTest hC hψ hχ hz hd hχ0 hζ R
    (lt_of_lt_of_le zero_lt_one hR)

/-- The remaining localization step: produce a local test with negative total energy. -/
private theorem exists_localTest_energy_neg_aux
    (F : ShearFlow) (hF : F.Admissible) {ν : ℝ} {k : ℝ × ℝ}
    (h0 : k ≠ 0) {ψ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ)
    (hneg : ∫ p in F.domain.unitCell, F.energyDensityC ν ψ p < 0) :
    ∃ (L : ℝ) (φ : Point → CVec), IsLocalTest F.domain L φ ∧
      ∫ p in {p | F.domain.height p < 1}, F.energyDensityC ν φ p < 0 := by
  by_cases hC : F.domain.IsPipe
  · exact exists_localTest_energy_neg_pipe F hF hC h0 hψ hneg
  · exact exists_localTest_energy_neg_channel F hF hC h0 hψ hneg

/-- If the energy form is negative for a field with one wavevector `k ≠ 0`, it is negative for a field with compact support. -/
theorem exists_local_energy_neg (F : ShearFlow) (hF : F.Admissible) {ν : ℝ} {k : ℝ × ℝ} (h0 : k ≠ 0) {ψ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ) (hneg : ∫ p in F.domain.unitCell, F.energyDensityC ν ψ p < 0) :
    ∃ φ : Point → CVec, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ p, ∑ j, gradientC φ p (j, j) = 0) ∧
      (∃ ρ < 1, ∀ p, ρ ≤ F.domain.height p → φ p = 0) ∧
      IntegrableOn (F.energyDensityC ν φ) {p | F.domain.height p < 1} ∧ ∫ p in {p | F.domain.height p < 1}, F.energyDensityC ν φ p < 0 := by
  obtain ⟨L, φ, hφ, hφneg⟩ :=
    exists_localTest_energy_neg_aux F hF h0 hψ hneg
  exact ⟨φ, hφ.smooth, localTest_hasCompactSupport hφ,
    hφ.divergence_eq_zero, hφ.zero_near_walls,
    localTest_integrable_energyDensityC F hF ν hφ, hφneg⟩

end ShearStability
