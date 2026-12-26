-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.FieldModes
public import ShearStability.Pipe.Cert.Far
public import ShearStability.Periods.Attained
public import ShearStability.Paper.TheoremTwo
public import ShearStability.Numbers.ShiftSum

/-!
# Complex fields of one wavevector in the pipe

The values of a field with the wavevector `(a, m)` on the ray `(0, r, 0)` are a mode in the sense of `Cert.IsPipeMode`, and its energy is an integral over the
radius.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-- The energy form of a smooth field of one wavevector. -/
theorem waveEnergy_re_eq (F : ShearFlow) (hF : F.Admissible) {k : ℝ × ℝ} {φ : Point → CVec} (hφ : IsWaveField F.domain k φ) (ν : ℝ) :
    (waveEnergy F ν φ (gradientC φ) φ (gradientC φ)).re =
      ν * (∫ p in F.domain.unitCell, ‖gradientC φ p‖ ^ 2) + ∫ p in F.domain.unitCell, (F.productionC (φ p) p).re := by
  have hsq := hφ.isSquare_unit
  rw [waveEnergy_self_re F hF ν (pairOf_fst_ae hsq) (pairOf_snd_ae hsq), norm_sq_pairOf_snd hsq, ShearFlow.waveProduction_self_re F hF]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [pairOf_fst_ae hsq] with p hp
  rw [hp]

namespace Tube

open Cert

variable {L a : ℝ} {m : ℤ} {ψ : Point → CVec}

/-- The three components on the ray, the angular one multiplied by `i`. -/
noncomputable def wU (ψ : Point → CVec) (r : ℝ) : ℂ := ψ (0, r, 0) 0
noncomputable def wV (ψ : Point → CVec) (r : ℝ) : ℂ := ψ (0, r, 0) 1
noncomputable def wW (ψ : Point → CVec) (r : ℝ) : ℂ := Complex.I * ψ (0, r, 0) 2

theorem contDiff_component (hs : ContDiff ℝ ∞ ψ) (i : Fin 3) : ContDiff ℝ ∞ fun p => ψ p i := (contDiff_piLp 2).1 hs i

theorem contDiff_ray : ContDiff ℝ ∞ fun r : ℝ => ((0 : ℝ), r, (0 : ℝ)) := contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)

theorem hasDerivAt_ray (hs : ContDiff ℝ ∞ ψ) (i : Fin 3) (r : ℝ) : HasDerivAt (fun r : ℝ => ψ (0, r, 0) i) (gradientC ψ (0, r, 0) (1, i)) r := by
  have hd : Differentiable ℝ fun p => ψ p i := (contDiff_component hs i).differentiable (by simp)
  have h : HasDerivAt (fun r : ℝ => ((0 : ℝ), r, (0 : ℝ))) (axis 1) r := by
    have := (hasDerivAt_const r (0 : ℝ)).prodMk ((hasDerivAt_id r).prodMk (hasDerivAt_const r (0 : ℝ)))
    exact this.congr_deriv (by simp [axis])
  exact (hd _).hasFDerivAt.comp_hasDerivAt r h

theorem stream_row (hψ : IsWaveField (.pipe L) (a, m) ψ) (p : Point) (i : Fin 3) : gradientC ψ p (0, i) = Complex.I * a * ψ p i := by
  rw [gradientC_row hψ.differentiable, hψ.fderiv_stream]; simp

theorem angle_row (hψ : IsWaveField (.pipe L) (a, m) ψ) (r : ℝ) (i : Fin 3) :
    (r : ℂ) * gradientC ψ (0, r, 0) (2, i) = Complex.I * m * ψ (0, r, 0) i + (![0, -ψ (0, r, 0) 2, ψ (0, r, 0) 1] : Fin 3 → ℂ) i := by
  have h := congrArg (fun f : CVec => f i) (hψ.fderiv_angle trivial (0, r, 0))
  rw [gradientC_row hψ.differentiable]
  simpa [spin] using h

theorem isPipeMode_wave (hψ : IsWaveField (.pipe L) (a, m) ψ) : IsPipeMode a m (wU ψ) (wV ψ) (wW ψ) := by
  have hz : ∀ i, ZeroNearWalls fun r => ψ (0, r, 0) i := fun i => by
    obtain ⟨ρ, h1, h2⟩ := hψ.zero_near_walls
    refine ⟨ρ, h1, fun y hy => ?_⟩
    change ψ (0, y, 0) i = 0
    rw [h2 _ (by simpa [Domain.height, Real.sqrt_sq_eq_abs] using hy)]; rfl
  have hs : ∀ i, ContDiff ℝ 1 fun r : ℝ => ψ (0, r, 0) i := fun i => ((contDiff_component hψ.smooth i).comp contDiff_ray).of_le (by simp)
  have a0 := angle_row hψ 0 0
  have a1 := angle_row hψ 0 1
  have a2 := angle_row hψ 0 2
  simp only [Complex.ofReal_zero, zero_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero] at a0 a1 a2
  have b1 : m * wV ψ 0 + wW ψ 0 = 0 := by
    rw [wV, wW]; linear_combination Complex.I * a1 + (m * ψ (0, 0, 0) 1) * Complex.I_sq
  have b2 : m * wW ψ 0 + wV ψ 0 = 0 := by rw [wV, wW]; linear_combination -a2
  have b3 : m ≠ 1 → m ≠ -1 → wV ψ 0 = 0 ∧ wW ψ 0 = 0 := fun h1 h2 => by
    have h3 : ((m : ℂ) ^ 2 - 1) ≠ 0 := by
      have : m ^ 2 - 1 ≠ 0 := by
        rw [show m ^ 2 - 1 = (m - 1) * (m + 1) by ring]
        exact mul_ne_zero (sub_ne_zero.2 h1) (by omega)
      exact_mod_cast this
    exact ⟨(mul_eq_zero.1 (show ((m : ℂ) ^ 2 - 1) * wV ψ 0 = 0 by linear_combination (m : ℂ) * b1 - b2)).resolve_left h3,
      (mul_eq_zero.1 (show ((m : ℂ) ^ 2 - 1) * wW ψ 0 = 0 by linear_combination (m : ℂ) * b2 - b1)).resolve_left h3⟩
  refine ⟨hs 0, hs 1, contDiff_const.mul (hs 2), hz 0, hz 1, ?_, fun r => ?_, fun h => ?_, fun h1 h2 => (b3 h1 h2).1, fun h1 h2 => (b3 h1 h2).2, fun h => ?_⟩
  · obtain ⟨ρ, h1, h2⟩ := hz 2
    exact ⟨ρ, h1, fun y hy => by rw [wW, show ψ (0, y, 0) 2 = 0 from h2 y hy, mul_zero]⟩
  · have h1 : deriv (wV ψ) r = gradientC ψ (0, r, 0) (1, 1) := (hasDerivAt_ray hψ.smooth 1 r).deriv
    have h2 := hψ.divergence_eq_zero (0, r, 0)
    have h3 := angle_row hψ r 2
    rw [Fin.sum_univ_three, stream_row hψ] at h2
    simp only [Matrix.cons_val] at h3
    rw [h1, wV, wW, wU]
    linear_combination (r : ℂ) * h2 - h3
  · have h1 : Complex.I * m ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    exact (mul_eq_zero.1 a0.symm).resolve_left h1
  · rw [h] at b1
    push_cast at b1
    linear_combination b1

/-! ## Integrals over the piece of length one -/

theorem unitCell_pipe : (Domain.pipe L).unitCell = (Domain.pipe 1).cell := by
  ext p
  have h : 0 ≤ p.2.1 ^ 2 + p.2.2 ^ 2 := by positivity
  have h1 : √(p.2.1 ^ 2 + p.2.2 ^ 2) < 1 ↔ p.2.1 ^ 2 + p.2.2 ^ 2 < 1 := by rw [Real.sqrt_lt' one_pos, one_pow]
  constructor
  · rintro ⟨h2, h3, -⟩; exact ⟨h2, h1.1 h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨h2, h1.2 h3, fun h => absurd trivial h⟩

/-- The integral of a function that only depends on the radius. -/
theorem integral_unit {Φ : Point → ℝ} (hΦ : Continuous Φ) (hinv : ∀ x r ϑ, Φ (tube (x, r, ϑ)) = Φ (0, r, 0)) :
    ∫ p in (Domain.pipe L).unitCell, Φ p = 2 * Real.pi * ∫ r in (0 : ℝ)..1, r * Φ (0, r, 0) := by
  have h1 : (Real.pi * 1)⁻¹ * ∫ p in (Domain.pipe 1).cell, Φ p = 2 * meanBox 1 (2 * Real.pi) fun p => max p.2.1 0 * Φ (tube p) := pipeMean_eq hΦ
  have hg : Continuous fun r : ℝ => Φ (0, r, 0) := hΦ.comp contDiff_ray.continuous
  have h2 : (fun p : Point => max p.2.1 0 * Φ (tube p)) = fun p => (fun y => max y 0 * Φ (0, y, 0)) p.2.1 := funext fun p => by
    change max p.2.1 0 * Φ (tube (p.1, p.2.1, p.2.2)) = _
    rw [hinv]
  have hc : Continuous fun y : ℝ => max y 0 * Φ (0, y, 0) := (continuous_id.max continuous_const).mul hg
  rw [h2, meanBox_height one_pos two_pi_pos hc, integral_max hg] at h1
  rw [unitCell_pipe]
  have := Real.pi_pos
  field_simp at h1
  linarith

/-- The values around the axis. -/
theorem wave_tube (hψ : IsWaveField (.pipe L) (a, m) ψ) (x r ϑ : ℝ) :
    ψ (tube (x, r, ϑ)) = phaseOf (a, m) (x, ϑ) • rotateVec ϑ (ψ (0, r, 0)) ∧ ‖gradientC ψ (tube (x, r, ϑ))‖ = ‖gradientC ψ (0, r, 0)‖ := by
  have e : tube (x, r, ϑ) = rotatePoint ϑ ((0, r, 0) + (x, 0, 0)) := by simp [tube, rotatePoint, mul_comm]
  refine ⟨by rw [e]; exact hψ.shift_pipe trivial (x, ϑ) (0, r, 0), ?_⟩
  have h := congrArg norm (hψ.seen_eq_pipe trivial (x, ϑ) (0, r, 0)).2
  rw [norm_rotateMat, norm_smul, wave_norm_phaseOf, one_mul] at h
  rw [e]; exact h

/-- The production with the shear `- 2 r`. -/
noncomputable def shearProd (ψ : Point → CVec) (p : Point) : ℝ := -2 * (ψ p 0 * conj (p.2.1 * ψ p 1 + p.2.2 * ψ p 2)).re

theorem productionC_pipeFlow (f : CVec) (p : Point) : ((pipeFlow L).productionC f p).re = -2 * (f 0 * conj (p.2.1 * f 1 + p.2.2 * f 2)).re := by
  have hd : ∀ j, partialD j (pipeFlow L).base p = -(2 * p.2.1 * (axis j).2.1 + 2 * p.2.2 * (axis j).2.2) := fun j => by
    have h1 : HasFDerivAt (fun p : Point => p.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have h2 : HasFDerivAt (fun p : Point => p.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have h3 := ((h1.pow 2).add (h2.pow 2)).const_sub 1
    have h4 : (pipeFlow L).base = fun p : Point => 1 - (p.2.1 ^ 2 + p.2.2 ^ 2) := rfl
    rw [partialD, h4]
    refine (congrArg (fun l : Point →L[ℝ] ℝ => l (axis j)) h3.fderiv).trans ?_
    simp
  rw [ShearFlow.productionC, Fin.sum_univ_three, hd, hd, hd]
  simp [axis]
  ring

theorem shearProd_tube (hψ : IsWaveField (.pipe L) (a, m) ψ) (x r ϑ : ℝ) : shearProd ψ (tube (x, r, ϑ)) = shearProd ψ (0, r, 0) := by
  have h1 := (wave_tube hψ x r ϑ).1
  have h2 : ‖phaseOf (a, m) (x, ϑ)‖ = 1 := wave_norm_phaseOf _ _
  have h3 : phaseOf (a, m) (x, ϑ) * conj (phaseOf (a, m) (x, ϑ)) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]; norm_num
  have h4 : ((Real.cos ϑ : ℝ) : ℂ) ^ 2 + ((Real.sin ϑ : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq ϑ
  rw [shearProd, shearProd, h1]
  congr 2
  generalize phaseOf (a, m) (x, ϑ) = c at h3
  simp only [PiLp.smul_apply, rotateVec, tube, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul, map_sub, Complex.conj_ofReal,
    Complex.ofReal_mul, Complex.ofReal_zero, zero_mul, add_zero]
  linear_combination (r * ψ (0, r, 0) 0 * conj (ψ (0, r, 0) 1) * (((Real.cos ϑ : ℝ) : ℂ) ^ 2 + ((Real.sin ϑ : ℝ) : ℂ) ^ 2)) * h3 +
    (r * ψ (0, r, 0) 0 * conj (ψ (0, r, 0) 1)) * h4

/-- The density of the energy on the ray. -/
noncomputable def waveDens (ν : ℝ) (ψ : Point → CVec) (r : ℝ) : ℝ := r * (ν * ‖gradientC ψ (0, r, 0)‖ ^ 2 + shearProd ψ (0, r, 0))

theorem continuous_shearProd (hs : ContDiff ℝ ∞ ψ) : Continuous (shearProd ψ) := by
  have h := fun i => (contDiff_component hs i).continuous
  have h1 : Continuous fun p : Point => (p.2.1 : ℂ) := Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)
  have h2 : Continuous fun p : Point => (p.2.2 : ℂ) := Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)
  exact continuous_const.mul (Complex.continuous_re.comp ((h 0).mul (Complex.continuous_conj.comp ((h1.mul (h 1)).add (h2.mul (h 2))))))

theorem continuous_waveDens (hs : ContDiff ℝ ∞ ψ) (ν : ℝ) : Continuous (waveDens ν ψ) :=
  continuous_id.mul ((continuous_const.mul (((wave_continuous_gradientC hs).comp contDiff_ray.continuous).norm.pow 2)).add
    ((continuous_shearProd hs).comp contDiff_ray.continuous))

/-- **The energy of a field of one wavevector in the pipe.** -/
theorem waveEnergy_pipe (hL : 0 < L) (hψ : IsWaveField (.pipe L) (a, m) ψ) (ν : ℝ) :
    (waveEnergy (pipeFlow L) ν ψ (gradientC ψ) ψ (gradientC ψ)).re = 2 * Real.pi * ∫ r in (0 : ℝ)..1, waveDens ν ψ r := by
  have c1 : Continuous fun p => ‖gradientC ψ p‖ ^ 2 := (wave_continuous_gradientC hψ.smooth).norm.pow 2
  have c2 := continuous_shearProd hψ.smooth
  have e1 := integral_unit (L := L) c1 fun x r ϑ => by beta_reduce; rw [(wave_tube hψ x r ϑ).2]
  have e2 := integral_unit (L := L) c2 fun x r ϑ => shearProd_tube hψ x r ϑ
  have e3 : ∫ p in (pipeFlow L).domain.unitCell, ((pipeFlow L).productionC (ψ p) p).re = ∫ p in (Domain.pipe L).unitCell, shearProd ψ p :=
    integral_congr_ae (ae_of_all _ fun p => productionC_pipeFlow _ _)
  rw [waveEnergy_re_eq (pipeFlow L) (pipeFlow_admissible hL) hψ, e3]
  change ν * (∫ p in (Domain.pipe L).unitCell, ‖gradientC ψ p‖ ^ 2) + _ = _
  have i1 : IntervalIntegrable (fun r : ℝ => r * ‖gradientC ψ (0, r, 0)‖ ^ 2) volume 0 1 := (continuous_id.mul (c1.comp contDiff_ray.continuous)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun r : ℝ => r * shearProd ψ (0, r, 0)) volume 0 1 := (continuous_id.mul (c2.comp contDiff_ray.continuous)).intervalIntegrable _ _
  have e4 : ∫ r in (0 : ℝ)..1, waveDens ν ψ r = ν * (∫ r in (0 : ℝ)..1, r * ‖gradientC ψ (0, r, 0)‖ ^ 2) + ∫ r in (0 : ℝ)..1, r * shearProd ψ (0, r, 0) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (i1.const_mul ν) i2]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [waveDens]; ring
  rw [e1, e2, e4]; ring

/-- The dissipation. -/
theorem dissipation_pipe (hψ : IsWaveField (.pipe L) (a, m) ψ) :
    ∫ p in (Domain.pipe L).unitCell, ‖gradientC ψ p‖ ^ 2 = 2 * Real.pi * ∫ r in (0 : ℝ)..1, r * ‖gradientC ψ (0, r, 0)‖ ^ 2 :=
  integral_unit ((wave_continuous_gradientC hψ.smooth).norm.pow 2) fun x r ϑ => by beta_reduce; rw [(wave_tube hψ x r ϑ).2]

/-- `r²` times the square of the gradient. -/
theorem radDir_wave (hψ : IsWaveField (.pipe L) (a, m) ψ) (r : ℝ) : r ^ 2 * ‖gradientC ψ (0, r, 0)‖ ^ 2 = radDir a m (wU ψ) (wV ψ) (wW ψ) r := by
  have d0 : deriv (wU ψ) r = gradientC ψ (0, r, 0) (1, 0) := (hasDerivAt_ray hψ.smooth 0 r).deriv
  have d1 : deriv (wV ψ) r = gradientC ψ (0, r, 0) (1, 1) := (hasDerivAt_ray hψ.smooth 1 r).deriv
  have d2 : deriv (wW ψ) r = Complex.I * gradientC ψ (0, r, 0) (1, 2) := ((hasDerivAt_ray hψ.smooth 2 r).const_mul Complex.I).deriv
  have t := angle_row hψ r
  have t0 : (r : ℂ) * gradientC ψ (0, r, 0) (2, 0) = Complex.I * (m * wU ψ r) := by
    have := t 0; simp only [Matrix.cons_val_zero, add_zero] at this; rw [this, wU]; ring
  have t1 : (r : ℂ) * gradientC ψ (0, r, 0) (2, 1) = Complex.I * (m * wV ψ r + wW ψ r) := by
    have := t 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this; rw [this, wV, wW]; linear_combination -ψ (0, r, 0) 2 * Complex.I_sq
  have t2 : (r : ℂ) * gradientC ψ (0, r, 0) (2, 2) = m * wW ψ r + wV ψ r := by
    have := t 2; simp only [Matrix.cons_val] at this; rw [this, wV, wW]; ring
  have nI : ∀ z : ℂ, ‖Complex.I * z‖ ^ 2 = ‖z‖ ^ 2 := fun z => by rw [norm_mul, Complex.norm_I, one_mul]
  have nr : ∀ z : ℂ, ‖(r : ℂ) * z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := fun z => by rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have nx : ∀ i, ‖gradientC ψ (0, r, 0) (0, i)‖ ^ 2 = a ^ 2 * ‖ψ (0, r, 0) i‖ ^ 2 := fun i => by
    rw [stream_row hψ, mul_assoc, nI, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have nm : ‖(m : ℂ) * wU ψ r‖ ^ 2 = (m : ℝ) ^ 2 * ‖wU ψ r‖ ^ 2 := by rw [norm_mul, mul_pow, Complex.norm_intCast, sq_abs]
  have e : ‖gradientC ψ (0, r, 0)‖ ^ 2 = ∑ j : Fin 3, ∑ i : Fin 3, ‖gradientC ψ (0, r, 0) (j, i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [e, radDir, d0, d1, d2, nr, nr, nr, nI, ← nm, ← nI ((m : ℂ) * wU ψ r), ← t0, ← nI ((m : ℂ) * wV ψ r + wW ψ r), ← t1, ← t2, nr, nr, nr, wW, nI]
  simp only [Fin.sum_univ_three, nx, wU, wV]
  ring

/-- **The density of the energy is the radial form.** -/
theorem radForm_waveDens (hψ : IsWaveField (.pipe L) (a, m) ψ) (ν r : ℝ) :
    r * waveDens ν ψ r = radForm ν (fun r => -2 * r) (fun _ => 0) (fun _ => 0) a m (wU ψ) (wV ψ) (wW ψ) r := by
  rw [radForm_eq, ← radDir_wave hψ, waveDens, shearProd, radRest]
  simp only [wU, wV, Complex.ofReal_zero, zero_mul, add_zero, map_mul, Complex.conj_ofReal]
  rw [show ψ (0, r, 0) 0 * (r * conj (ψ (0, r, 0) 1)) = r * (ψ (0, r, 0) 0 * conj (ψ (0, r, 0) 1)) by ring, Complex.re_ofReal_mul]
  ring

end Tube

end ShearStability
