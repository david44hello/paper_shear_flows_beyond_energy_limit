-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.WaveMode
public import ShearStability.Pipe.Lower
public import ShearStability.Pipe.Data.Kernel84
public import ShearStability.Pipe.Data.Long.All
public import ShearStability.Pipe.Data.One.All

/-!
# Where the energy form of the pipe is coercive at the critical viscosity

For `m ≠ ±1` and for `|a| ≥ 5/2` it is coercive on all fields of the wavevector, for `m = ±1` on the kernel of one functional.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology Cert
open scoped ContDiff ENNReal ComplexConjugate Interval

namespace Cert

variable {ν a : ℝ} {m : ℤ}

/-- A weight pays for a smaller viscosity. -/
theorem ModePos.relax {S θ : ℝ} (h : ModePos ν (fun r => -2 * r) (fun _ => S) (fun _ => S) a m) (h0 : 0 ≤ θ) (h1 : θ < 1) (hS : θ ≤ (1 - θ) * S) :
    ModePos ((1 - θ) * ν) (fun r => -2 * r) (fun _ => 0) (fun _ => 0) a m := by
  intro U V W D hX hD hr
  have cU := hX.smooth_U.continuous
  have cV := hX.smooth_V.continuous
  have cW := hX.smooth_W.continuous
  have ht : 0 < 1 - θ := by linarith
  set R : ℝ → ℝ := fun r => r * (-2 * r * (U r * conj (V r)).re) with hR
  set N : ℝ → ℝ := fun r => r * (‖U r‖ ^ 2 + (‖V r‖ ^ 2 + ‖W r‖ ^ 2)) with hN
  have cR : Continuous R := continuous_id.mul ((continuous_const.mul continuous_id).mul (Complex.continuous_re.comp (cU.mul (Complex.continuous_conj.comp cV))))
  have cN : Continuous N := continuous_id.mul ((cU.norm.pow 2).add ((cV.norm.pow 2).add (cW.norm.pow 2)))
  have cD : ContinuousOn (fun r => (1 - θ)⁻¹ * (D r - θ * R r) - S * N r) (Icc 0 1) :=
    (continuousOn_const.mul (hD.sub (continuous_const.mul cR).continuousOn)).sub (continuous_const.mul cN).continuousOn
  have key := h U V W _ hX cD fun r hr' => by
    have e := hr r hr'
    rw [radForm_eq, radRest] at e
    rw [radForm_eq, radRest]
    have e' : r * ((1 - θ)⁻¹ * (D r - θ * R r) - S * N r) = (1 - θ)⁻¹ * (r * D r - θ * (r * R r)) - S * (r * N r) := by ring
    rw [e', e]
    simp only [hR, hN]
    field_simp
    ring
  have hle : ∀ r ∈ Icc (0 : ℝ) 1, (1 - θ) * ((1 - θ)⁻¹ * (D r - θ * R r) - S * N r) ≤ D r := fun r hr' => by
    have e : (1 - θ) * ((1 - θ)⁻¹ * (D r - θ * R r) - S * N r) = D r - θ * R r - (1 - θ) * S * N r := by field_simp
    have hNn : 0 ≤ N r := mul_nonneg hr'.1 (by positivity)
    have hRN : -R r ≤ N r := by
      have k1 := (abs_le.1 (abs_re_mul_le (U r) (V r))).2
      have k2 : -R r = r * (2 * r * (U r * conj (V r)).re) := by simp only [hR]; ring
      rw [k2]
      refine mul_le_mul_of_nonneg_left ?_ hr'.1
      have k3 : r * (2 * (U r * conj (V r)).re) ≤ ‖U r‖ ^ 2 + ‖V r‖ ^ 2 := by
        have k4 : r * (2 * (U r * conj (V r)).re) ≤ r * (‖U r‖ ^ 2 + ‖V r‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hr'.1
        exact k4.trans (mul_le_of_le_one_left (by positivity) hr'.2)
      have := sq_nonneg ‖W r‖
      linarith
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hRN h0, mul_le_mul_of_nonneg_right hS hNn]
  have i1 : IntervalIntegrable (fun r => (1 - θ) * ((1 - θ)⁻¹ * (D r - θ * R r) - S * N r)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact continuousOn_const.mul cD)
  have i2 : IntervalIntegrable D volume 0 1 := ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have hmono := intervalIntegral.integral_mono_on zero_le_one i1 i2 hle
  rw [intervalIntegral.integral_const_mul] at hmono
  exact (mul_nonneg ht.le key).trans hmono

/-- By symmetry `m = 1` and nonnegative `a` are enough on the kernel. -/
theorem modePosKer_abs (h : ModePosKer ν (fun r => -2 * r) (fun _ => 0) (fun _ => 0) |a|) (hm : |m| = 1) {U V W : ℝ → ℂ} {D : ℝ → ℝ} (hX : IsPipeMode a m U V W)
    (hker : (∫ r in (0 : ℝ)..1, (r : ℂ) * V r) = 0) (hD : ContinuousOn D (Icc 0 1))
    (hr : ∀ r ∈ Ioo (0 : ℝ) 1, r * D r = radForm ν (fun r => -2 * r) (fun _ => 0) (fun _ => 0) a m U V W r) : 0 ≤ ∫ r in (0 : ℝ)..1, D r := by
  -- first `m = 1`
  have one : ∀ {W : ℝ → ℂ}, IsPipeMode a 1 U V W → (∀ r ∈ Ioo (0 : ℝ) 1, r * D r = radForm ν (fun r => -2 * r) (fun _ => 0) (fun _ => 0) a 1 U V W r) →
      0 ≤ ∫ r in (0 : ℝ)..1, D r := fun {W} hX hr => by
    rcases abs_choice a with e | e
    · rw [e] at h; exact h U V W D hX hker hD hr
    · rw [e] at h
      refine h (fun r => conj (U r)) (fun r => conj (V r)) (fun r => conj (W r)) D hX.conj_mode ?_ hD fun r hr' => ?_
      · have : (fun r : ℝ => (r : ℂ) * conj (V r)) = fun r : ℝ => conj ((r : ℂ) * V r) := funext fun r => by rw [map_mul, Complex.conj_ofReal]
        rw [this, intervalIntegral.integral_of_le zero_le_one, integral_conj, ← intervalIntegral.integral_of_le zero_le_one, hker, map_zero]
      · rw [hr r hr']
        have dc : ∀ {f : ℝ → ℂ}, ContDiff ℝ 1 f → deriv (fun r => conj (f r)) r = conj (deriv f r) := fun hf =>
          (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (hf.differentiable (by simp) r).hasDerivAt).deriv
        have n1 : ∀ z : ℂ, ‖(r : ℂ) * conj z‖ = ‖(r : ℂ) * z‖ := fun z => by rw [norm_mul, norm_mul, RCLike.norm_conj]
        have n2 : ∀ z w : ℂ, ‖((1 : ℤ) : ℂ) * conj z + conj w‖ = ‖((1 : ℤ) : ℂ) * z + w‖ := fun z w => by
          rw [← RCLike.norm_conj (((1 : ℤ) : ℂ) * z + w), map_add, map_mul, map_intCast]
        have n3 : (conj (U r) * conj (conj (V r))).re = (U r * conj (V r)).re := by rw [← map_mul, Complex.conj_re]
        simp only [radForm, dc hX.smooth_U, dc hX.smooth_V, dc hX.smooth_W, n1, n2, n3, RCLike.norm_conj, even_two, Even.neg_pow]
  rcases (abs_eq zero_le_one).1 hm with rfl | rfl
  · exact one hX hr
  · refine one hX.mirror_mode fun r hr' => ?_
    rw [hr r hr']
    have d : deriv (fun r => -W r) r = -deriv W r := deriv.fun_neg
    have e1 : ‖((1 : ℤ) : ℂ) * V r + -W r‖ = ‖((-1 : ℤ) : ℂ) * V r + W r‖ := by rw [← norm_neg]; congr 1; push_cast; ring
    have e2 : ‖((1 : ℤ) : ℂ) * -W r + V r‖ = ‖((-1 : ℤ) : ℂ) * W r + V r‖ := by congr 1; push_cast; ring
    simp only [radForm, d, e1, e2, mul_neg, norm_neg]; push_cast; ring

theorem rf_cst (p c : ℕ) : rf (cst p 0) c = fun _ => (p : ℝ) / c := by funext r; simp [rf, cst, Row.ev_cons, Row.ev_nil]

theorem one_eighty_four : (1 - 13 / 840 : ℝ) * ((10 : ℕ) / (827 : ℕ) : ℝ) = 1 / 84 := by norm_num

/-- All wavevectors with `m ≠ ±1`. -/
theorem modePos_other (hm : |m| ≠ 1) : ModePos (1 / 84) (fun r => -2 * r) (fun _ => 0) (fun _ => 0) a m := by
  refine modePos_abs ?_
  have h := PipeData.Long.all (a := |a|) (m := m.natAbs) (abs_nonneg a) fun h => hm (by rw [Int.abs_eq_natAbs, h]; rfl)
  rw [rf_tB, rf_cst, ← Int.abs_eq_natAbs] at h
  have := h.relax (θ := 13 / 840) (by norm_num) (by norm_num) (by norm_num)
  rwa [one_eighty_four] at this

/-- Long wave numbers with `m = ±1`. -/
theorem modePos_far (ha : 5 / 2 ≤ |a|) (hm : |m| = 1) : ModePos (1 / 84) (fun r => -2 * r) (fun _ => 0) (fun _ => 0) a m := by
  refine modePos_abs ?_
  have h := PipeData.One.all1 (a := |a|) ha
  rw [rf_tB, rf_cst] at h
  have := h.relax (θ := 13 / 840) (by norm_num) (by norm_num) (by norm_num)
  rw [one_eighty_four] at this
  rw [hm]; exact this

end Cert

namespace Tube

variable {a : ℝ} {m : ℤ} {ψ : Point → CVec}

/-- The functional: the first moment of the radial velocity. -/
noncomputable def moment (ψ : Point → CVec) : ℂ := ∫ r in (0 : ℝ)..1, (r : ℂ) * wV ψ r

/-- It is the restriction of a linear functional. -/
theorem exists_moment : ∃ ℓ : (Point → CVec) →ₗ[ℂ] ℂ, ∀ ψ, Continuous ψ → ℓ ψ = moment ψ := by
  let S : Submodule ℂ (Point → CVec) :=
    { carrier := {ψ | Continuous ψ}
      zero_mem' := continuous_const
      add_mem' := fun h h' => h.add h'
      smul_mem' := fun c _ h => h.const_smul c }
  have hi : ∀ {ψ : Point → CVec}, Continuous ψ → IntervalIntegrable (fun r : ℝ => (r : ℂ) * wV ψ r) volume 0 1 := fun {ψ} h => by
    have h1 : Continuous fun p => ψ p 1 := (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 3)).continuous.comp h
    exact (Complex.continuous_ofReal.mul (h1.comp contDiff_ray.continuous)).intervalIntegrable _ _
  let f : S →ₗ[ℂ] ℂ :=
    { toFun := fun ψ => moment ψ.1
      map_add' := fun ψ χ => by
        change ∫ r in (0 : ℝ)..1, (r : ℂ) * (wV ψ.1 r + wV χ.1 r) = _
        rw [moment, moment, ← intervalIntegral.integral_add (hi ψ.2) (hi χ.2)]
        exact intervalIntegral.integral_congr fun r _ => mul_add _ _ _
      map_smul' := fun c ψ => by
        change ∫ r in (0 : ℝ)..1, (r : ℂ) * (c * wV ψ.1 r) = c * moment ψ.1
        rw [moment, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun r _ => by ring }
  obtain ⟨g, hg⟩ := f.exists_extend
  exact ⟨g, fun ψ hψ => congrArg (fun l => l ⟨ψ, hψ⟩) hg⟩

/-- The energy form at `ν = 1 / 84` on a field, from the modes. -/
theorem dens_nonneg_of_modePos {ν : ℝ} (h : ModePos ν (fun r => -2 * r) (fun _ => 0) (fun _ => 0) a m) (hψ : IsWaveField (.pipe 1) (a, m) ψ) :
    0 ≤ ∫ r in (0 : ℝ)..1, waveDens ν ψ r :=
  h _ _ _ _ (isPipeMode_wave hψ) (continuous_waveDens hψ.smooth ν).continuousOn fun r _ => radForm_waveDens hψ ν r

/-- **Coercive for `m ≠ ±1` and for large `a`.** -/
theorem dens_nonneg_far (h : |m| ≠ 1 ∨ 5 / 2 ≤ |a|) (hψ : IsWaveField (.pipe 1) (a, m) ψ) : 0 ≤ ∫ r in (0 : ℝ)..1, waveDens (1 / 84) ψ r := by
  by_cases hm : |m| = 1
  · exact dens_nonneg_of_modePos (modePos_far (h.resolve_left fun h => h hm) hm) hψ
  · exact dens_nonneg_of_modePos (modePos_other hm) hψ

/-- **Coercive on the kernel of the functional.** -/
theorem dens_nonneg_ker (hψ : IsWaveField (.pipe 1) (a, m) ψ) (hker : moment ψ = 0) : 0 ≤ ∫ r in (0 : ℝ)..1, waveDens (1 / 84) ψ r := by
  by_cases h : |m| ≠ 1 ∨ 5 / 2 ≤ |a|
  · exact dens_nonneg_far h hψ
  · push Not at h
    exact modePosKer_abs (PipeData.modePosKer_84 (abs_nonneg a) h.2.le) h.1 (isPipeMode_wave hψ) hker (continuous_waveDens hψ.smooth _).continuousOn
      fun r _ => radForm_waveDens hψ _ r

/-- The energy at `ν^*` and at `1 / 84`. -/
theorem energy_ge (hψ : IsWaveField (.pipe 1) (a, m) ψ) (h : 0 ≤ ∫ r in (0 : ℝ)..1, waveDens (1 / 84) ψ r) (ν : ℝ) :
    (ν - 1 / 84) * ∫ p in (Domain.pipe 1).unitCell, ‖gradientC ψ p‖ ^ 2 ≤ (waveEnergy (pipeFlow 1) ν ψ (gradientC ψ) ψ (gradientC ψ)).re := by
  have hadm : (pipeFlow 1).Admissible := pipeFlow_admissible one_pos
  have e1 := waveEnergy_re_eq (pipeFlow 1) hadm hψ ν
  have e2 := waveEnergy_re_eq (pipeFlow 1) hadm hψ (1 / 84)
  have e3 := waveEnergy_pipe one_pos hψ (1 / 84)
  have h1 : 0 ≤ 2 * Real.pi * ∫ r in (0 : ℝ)..1, waveDens (1 / 84) ψ r := mul_nonneg (by have := Real.pi_pos; positivity) h
  rw [← e3, e2] at h1
  rw [e1]
  change 0 ≤ 1 / 84 * (∫ p in (Domain.pipe 1).unitCell, ‖gradientC ψ p‖ ^ 2) + _ at h1
  change _ ≤ ν * (∫ p in (Domain.pipe 1).unitCell, ‖gradientC ψ p‖ ^ 2) + _
  linarith

theorem gapOn_far (h : |m| ≠ 1 ∨ 5 / 2 ≤ |a|) : (pipeFlow 1).GapOn (pipeFlow 1).supViscosity (a, m) fun _ => True :=
  ⟨_, sub_pos.2 supViscosity_pipe_gt, fun _ hψ _ => energy_ge hψ (dens_nonneg_far h hψ) _⟩

theorem gapOn_ker : (pipeFlow 1).GapOn (pipeFlow 1).supViscosity (a, m) fun ψ => moment ψ = 0 :=
  ⟨_, sub_pos.2 supViscosity_pipe_gt, fun _ hψ hker => energy_ge hψ (dens_nonneg_ker hψ hker) _⟩

/-- **Critical wavevectors have `m = ±1` and `|a| < 5/2`.** -/
theorem critical_pipe {k : ℝ × ℝ} (hk : k ∈ (pipeFlow 1).criticalWavevectors) : ∃ m : ℤ, |m| = 1 ∧ k = (k.1, (m : ℝ)) ∧ |k.1| < 5 / 2 := by
  obtain ⟨m, hm⟩ := hk.1 trivial
  have e : k = (k.1, (m : ℝ)) := Prod.ext rfl hm
  by_contra hcon
  have h : |m| ≠ 1 ∨ 5 / 2 ≤ |k.1| := by
    by_contra h
    push Not at h
    exact hcon ⟨m, h.1, e, h.2⟩
  refine (mem_criticalWavevectors_iff (pipeFlow 1) (pipeFlow_admissible one_pos) hk.1 hk.2.1).1 hk ?_
  rw [e]; exact gapOn_far h

/-- **At a critical wavevector the critical field is unique up to a factor.** -/
theorem simple_pipe {k : ℝ × ℝ} (hk : k ∈ (pipeFlow 1).criticalWavevectors) :
    ∃ f ∈ spaceVk (.pipe 1) k, f ≠ 0 ∧ ∀ w ∈ spaceVk (.pipe 1) k,
      (∀ φ ∈ spaceVk (.pipe 1) k, ((pipeFlow 1).supViscosity : ℂ) * inner ℂ φ.snd w.snd + (pipeFlow 1).waveProduction w.fst φ.fst = 0) ↔ ∃ c : ℂ, w = c • f := by
  obtain ⟨m, hm⟩ := hk.1 trivial
  obtain ⟨ℓ, hℓ⟩ := exists_moment
  refine simple_of_gap (pipeFlow 1) (pipeFlow_admissible one_pos) hk ℓ ?_
  have e : k = (k.1, (m : ℝ)) := Prod.ext rfl hm
  rw [e]
  obtain ⟨ε, hε, h⟩ := gapOn_ker (a := k.1) (m := m)
  exact ⟨ε, hε, fun ψ hψ h0 => h ψ hψ (by have h1 : ℓ ψ = 0 := h0; rwa [hℓ ψ hψ.smooth.continuous] at h1)⟩

/-- (H2): three odd numbers do not add up to zero. -/
theorem hypothesisH2_pipe : (pipeFlow 1).HypothesisH2 := by
  intro k₁ h₁ k₂ h₂ k₃ h₃ hsum
  obtain ⟨m₁, e₁, g₁, -⟩ := critical_pipe h₁
  obtain ⟨m₂, e₂, g₂, -⟩ := critical_pipe h₂
  obtain ⟨m₃, e₃, g₃, -⟩ := critical_pipe h₃
  have h := congrArg Prod.snd hsum
  rw [g₁, g₂, g₃] at h
  have h' : m₁ + m₂ + m₃ = 0 := by
    have : (m₁ : ℝ) + m₂ + m₃ = 0 := h
    exact_mod_cast this
  rcases (abs_eq zero_le_one).1 e₁ with rfl | rfl <;> rcases (abs_eq zero_le_one).1 e₂ with rfl | rfl <;> rcases (abs_eq zero_le_one).1 e₃ with rfl | rfl <;>
    omega

end Tube

end ShearStability
