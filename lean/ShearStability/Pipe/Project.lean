-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Fields
public import ShearStability.Pipe.Cert.Weight
public import ShearStability.Numbers.ShiftSum

/-!
# Products of a test field with a field of one wavevector

The mean value of the product of a test field with a field of one wavevector is an integral over the radius of the Fourier coefficients of the test field. The terms of
the linearized equation are such integrals too; after an integration by parts the coefficients appear without derivatives.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Filter Topology Pipe Fourier Cert Complex
open scoped ContDiff ComplexConjugate Interval

variable {L : ℝ}

theorem conj_ew (a σ x ϑ : ℝ) : conj (ew a σ x ϑ) = exp (-(I * (a * x + σ * ϑ : ℝ))) := by
  rw [ew, ← exp_conj]; congr 1; simp

theorem continuous_ew (a σ : ℝ) : Continuous fun p : Point => ew a σ p.1 p.2.2 := by unfold ew; fun_prop

theorem co_eq (hL : 0 < L) (f : Point → ℝ) (n : ℤ × ℤ) (r : ℝ) : ((L * (2 * Real.pi) : ℝ) : ℂ) * co L f n r =
    ∫ h in Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi), conj (ew (2 * Real.pi * n.1 / L) n.2 h.1 h.2) * f (h.1, r, h.2) := by
  have h1 : co L f n r = ((L * (2 * Real.pi))⁻¹ : ℝ) • ∫ h in Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi),
    Complex.exp (-(Complex.I * (2 * Real.pi * n.1 / L * h.1 + 2 * Real.pi * n.2 / (2 * Real.pi) * h.2 : ℝ))) * f (h.1, r, h.2) := rfl
  have h2 : ((L * (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hL two_pi_pos).ne'
  rw [h1, real_smul, ofReal_inv, mul_inv_cancel_left₀ h2]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  have h3 : 2 * Real.pi * n.2 / (2 * Real.pi) = n.2 := by have := Real.pi_ne_zero; field_simp
  simp only [conj_ew, h3]

/-- **The mean value of a sum of products with one wave.** -/
theorem mean_waves (hL : 0 < L) {ι : Type*} [Fintype ι] {f : ι → Point → ℝ} (hf : ∀ k, IsBoxField L (2 * Real.pi) fun p => ((f k p : ℝ) : ℂ)) {c : ι → ℝ → ℂ}
    (hc : ∀ k, Continuous (c k)) (n : ℤ × ℤ) : meanBox L (2 * Real.pi) (fun p => max p.2.1 0 * ∑ k, f k p * (c k p.2.1 * ew (2 * Real.pi * n.1 / L) n.2 p.1 p.2.2).re) =
      (∫ r in (0 : ℝ)..1, r * ∑ k, conj (c k r) * co L (f k) n r).re := by
  have cf : ∀ k, Continuous (f k) := fun k => by
    have := continuous_re.comp (hf k).smooth.continuous
    exact this
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have ce := continuous_ew (2 * Real.pi * n.1 / L) n.2
  set e : Point → ℂ := fun p => ew (2 * Real.pi * n.1 / L) n.2 p.1 p.2.2 with he
  have cm : Continuous fun p : Point => ((max p.2.1 0 : ℝ) : ℂ) := continuous_ofReal.comp (hy.max continuous_const)
  have cΦ : Continuous fun p : Point => ((max p.2.1 0 : ℝ) : ℂ) * ∑ k, conj (c k p.2.1) * (conj (e p) * (f k p : ℂ)) :=
    cm.mul (continuous_finsetSum _ fun k _ => (continuous_conj.comp ((hc k).comp hy)).mul ((continuous_conj.comp ce).mul (continuous_ofReal.comp (cf k))))
  have hint : Integrable (fun p : Point => ((max p.2.1 0 : ℝ) : ℂ) * ∑ k, conj (c k p.2.1) * (conj (e p) * (f k p : ℂ))) (Domain.channel L (2 * Real.pi)).boxMeasure :=
    (memLp_of_continuous (D := .channel L (2 * Real.pi)) trivial cΦ).integrable one_le_two
  have e1 : ∀ p : Point, max p.2.1 0 * ∑ k, f k p * (c k p.2.1 * e p).re = (((max p.2.1 0 : ℝ) : ℂ) * ∑ k, conj (c k p.2.1) * (conj (e p) * (f k p : ℂ))).re := fun p => by
    rw [re_ofReal_mul, re_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]; ring
  have e2 : ∫ p in (Domain.channel L (2 * Real.pi)).cell, max p.2.1 0 * ∑ k, f k p * (c k p.2.1 * e p).re =
      (∫ p in (Domain.channel L (2 * Real.pi)).cell, ((max p.2.1 0 : ℝ) : ℂ) * ∑ k, conj (c k p.2.1) * (conj (e p) * (f k p : ℂ))).re := by
    simp only [e1]
    exact integral_re hint
  have hP : (0 : ℝ) < L * (2 * Real.pi) := mul_pos hL two_pi_pos
  have e3 : ∀ y : ℝ, ∫ h in Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi), ((max y 0 : ℝ) : ℂ) * ∑ k, conj (c k y) * (conj (e (h.1, y, h.2)) * (f k (h.1, y, h.2) : ℂ)) =
      ((L * (2 * Real.pi) : ℝ) : ℂ) * (((max y 0 : ℝ) : ℂ) * ∑ k, conj (c k y) * co L (f k) n y) := fun y => by
    have hk : ∀ k ∈ Finset.univ, Integrable (fun h : ℝ × ℝ => conj (c k y) * (conj (e (h.1, y, h.2)) * (f k (h.1, y, h.2) : ℂ))) (volume.restrict (Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi))) := by
      intro k _
      have ct : Continuous fun h : ℝ × ℝ => ((h.1, y, h.2) : Point) := by fun_prop
      have cc : Continuous fun h : ℝ × ℝ => conj (c k y) * (conj (e (h.1, y, h.2)) * (f k (h.1, y, h.2) : ℂ)) :=
        continuous_const.mul ((continuous_conj.comp (ce.comp ct)).mul (continuous_ofReal.comp ((cf k).comp ct)))
      exact (cc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [integral_const_mul, integral_finsetSum _ hk, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, mul_left_comm, co_eq hL]
  have cs : Continuous fun r : ℝ => ∑ k, conj (c k r) * co L (f k) n r := continuous_finsetSum _ fun k _ => (continuous_conj.comp (hc k)).mul (continuous_co (hf k) n)
  have e4 : ∫ y in (-1 : ℝ)..1, ((max y 0 : ℝ) : ℂ) * ∑ k, conj (c k y) * co L (f k) n y = ∫ r in (0 : ℝ)..1, r * ∑ k, conj (c k r) * co L (f k) n r := by
    have cg : Continuous fun y : ℝ => ((max y 0 : ℝ) : ℂ) * ∑ k, conj (c k y) * co L (f k) n y := (continuous_ofReal.comp (continuous_id.max continuous_const)).mul cs
    rw [← intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable (-1) 0) (cg.intervalIntegrable 0 1)]
    have z : ∫ y in (-1 : ℝ)..0, ((max y 0 : ℝ) : ℂ) * ∑ k, conj (c k y) * co L (f k) n y = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro y hy
      rw [uIcc_of_le (by norm_num)] at hy
      simp [max_eq_right hy.2]
    rw [z, zero_add]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le zero_le_one] at hr
    simp only [max_eq_left hr.1]
  rw [meanBox, e2, integral_cell cΦ]
  simp only [e3]
  rw [intervalIntegral.integral_const_mul, re_ofReal_mul, inv_mul_cancel_left₀ hP.ne', e4]

/-! ## The functionals -/

/-- The coefficients of the product with the field. -/
noncomputable def zU (gx : ℝ → ℂ) (r : ℝ) : ℂ := 2 * r ^ 2 * gx (r ^ 2)
noncomputable def zV (gm : ℝ → ℂ) (r : ℝ) : ℂ := 2 * gm (r ^ 2)
noncomputable def zP (gp gm : ℝ → ℂ) (r : ℝ) : ℂ := r * (r ^ 2 * gp (r ^ 2) - gm (r ^ 2))

/-- The coefficients of the linearized equation; `κ = 1` with the base flow, `κ = 0` without it. -/
noncomputable def lU (ν κ a : ℝ) (gx : ℝ → ℂ) (r : ℝ) : ℂ :=
  2 * r ^ 2 * (-ν * (4 * r ^ 2 * deriv (deriv gx) (r ^ 2) + 8 * deriv gx (r ^ 2) - a ^ 2 * gx (r ^ 2)) - κ * (I * a * (1 - r ^ 2) * gx (r ^ 2)))
noncomputable def lM (ν κ a : ℝ) (gm gx : ℝ → ℂ) (r : ℝ) : ℂ :=
  -ν * (4 * r ^ 2 * deriv (deriv gm) (r ^ 2) + 4 * deriv gm (r ^ 2) - a ^ 2 * gm (r ^ 2)) - κ * (I * a * (1 - r ^ 2) * gm (r ^ 2) + 2 * I * r ^ 2 * gx (r ^ 2))
noncomputable def lQ (ν κ a : ℝ) (gp gx : ℝ → ℂ) (r : ℝ) : ℂ :=
  -ν * (r ^ 2 * (4 * r ^ 2 * deriv (deriv gp) (r ^ 2) + 12 * deriv gp (r ^ 2) - a ^ 2 * gp (r ^ 2))) - κ * (I * a * (1 - r ^ 2) * (r ^ 2 * gp (r ^ 2)) + 2 * I * r ^ 2 * gx (r ^ 2))
noncomputable def lV (ν κ a : ℝ) (gm gx : ℝ → ℂ) (r : ℝ) : ℂ := 2 * lM ν κ a gm gx r
noncomputable def lP (ν κ a : ℝ) (gp gm gx : ℝ → ℂ) (r : ℝ) : ℂ := r * (lQ ν κ a gp gx r - lM ν κ a gm gx r)

/-- The derivative of `r q'`. -/
noncomputable def wd (σ : ℝ) (gp gm gx : ℝ → ℂ) (r : ℝ) : Fin 3 → ℂ :=
  ![I * (gx (r ^ 2) + 8 * r ^ 2 * deriv gx (r ^ 2) + 4 * r ^ 4 * deriv (deriv gx) (r ^ 2)),
    2 * r * (gp (r ^ 2) + 3 * r ^ 2 * deriv gp (r ^ 2) + r ^ 4 * deriv (deriv gp) (r ^ 2) + deriv gm (r ^ 2) + r ^ 2 * deriv (deriv gm) (r ^ 2)),
    -(I * σ) * (2 * r * (gp (r ^ 2) + 3 * r ^ 2 * deriv gp (r ^ 2) + r ^ 4 * deriv (deriv gp) (r ^ 2) - deriv gm (r ^ 2) - r ^ 2 * deriv (deriv gm) (r ^ 2)))]

variable {a σ : ℝ} {gp gm gx : ℝ → ℂ}

theorem contDiff_deriv_of {g : ℝ → ℂ} (h : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 h).2

theorem IsProfile.hasDerivAt_wd (h : IsProfile a gp gm gx) (σ : ℝ) (i : Fin 3) (r : ℝ) : HasDerivAt (fun r : ℝ => (r : ℂ) * wq' σ gp gm gx r i) (wd σ gp gm gx r i) r := by
  have hp := hasDerivAt_comp_sq h.smooth_p r
  have hx := hasDerivAt_comp_sq h.smooth_x r
  have hp' := hasDerivAt_comp_sq (contDiff_deriv_of h.smooth_p) r
  have hm' := hasDerivAt_comp_sq (contDiff_deriv_of h.smooth_m) r
  have hx' := hasDerivAt_comp_sq (contDiff_deriv_of h.smooth_x) r
  have hr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := ofRealCLM.hasDerivAt
  have hr2 : HasDerivAt (fun r : ℝ => (r : ℂ) ^ 2) (2 * r) r := (hr.pow 2).congr_deriv (by simp)
  match i with
  | 0 => exact (hr.mul ((hx.add ((hr2.const_mul 2).mul hx')).const_mul I)).congr_deriv (by simp [wd]; ring)
  | 1 => exact (hr.mul (hr.mul ((hp.add (hr2.mul hp')).add hm'))).congr_deriv (by simp [wd]; ring)
  | 2 => exact (hr.mul ((hr.mul ((hp.add (hr2.mul hp')).sub hm')).const_mul (-(I * σ)))).congr_deriv (by simp [wd]; ring)

variable {u : Point → Vec}

/-- The thirteen products of the linearized equation. -/
noncomputable def linF (u : Point → Vec) : (Fin 3 × Fin 3) ⊕ Fin 3 ⊕ Unit → Point → ℝ := Sum.elim (fun q => cg u q.1 q.2) (Sum.elim (fun i => cg u 0 i) fun _ => cu u 1)
noncomputable def linC (ν κ a σ : ℝ) (gp gm gx : ℝ → ℂ) : (Fin 3 × Fin 3) ⊕ Fin 3 ⊕ Unit → ℝ → ℂ :=
  Sum.elim (fun q r => -ν * wg a σ gp gm gx r q.1 q.2) (Sum.elim (fun i r => -κ * (1 - r ^ 2) * wq σ gp gm gx r i) fun _ r => κ * (2 * r) * wq σ gp gm gx r 0)

theorem integral_product_eq (hu : IsTestField (.pipe L) u) (n : ℤ × ℤ) (r : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    r * ∑ i, conj (wq σ gp gm gx r i) * co L (cu u i) n r =
      1 / 2 * pairing (zU gx) (zV gm) (zP gp gm) (mU L u n) (mV L u n) (fun r => σ * mW L u n r) r := by
  simp only [Fin.sum_univ_three, wq, pairing, zU, zV, zP, mU, mV, mW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_add, map_sub, map_neg, map_pow,
    map_div₀, map_one, map_ofNat, conj_ofReal, conj_I]
  ring

/-- The integrand of the linearized equation is the derivative of a function plus the terms without derivatives. -/
theorem lin_integrand (hL : 0 < L) (hu : IsTestField (.pipe L) u) (n : ℤ × ℤ) (hn : (n.2 : ℝ) = σ) (hσ : σ = 1 ∨ σ = -1) (ha : a = 2 * Real.pi * n.1 / L) (ν κ r : ℝ) :
    r * ∑ k, conj (linC ν κ a σ gp gm gx k r) * co L (linF u k) n r =
      -(1 / 2) * pairing (lU ν κ a gx) (lV ν κ a gm gx) (lP ν κ a gp gm gx) (mU L u n) (mV L u n) (fun r => σ * mW L u n r) r -
        ν * ∑ i, (conj (wd σ gp gm gx r i) * co L (cu u i) n r + conj (r * wq' σ gp gm gx r i) * deriv (co L (cu u i) n) r) := by
  have k0 : ∀ i, co L (cg u 0 i) n r = I * a * co L (cu u i) n r := fun i => by rw [(co_cg hL hu n i r).1, ha]
  have k1 : ∀ i, deriv (co L (cu u i) n) r = co L (cg u 1 i) n r := fun i => (co_cg hL hu n i r).2.1
  have hn' : (n.2 : ℂ) = σ := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hn
  have k20 : r * co L (cg u 2 0) n r = I * σ * co L (cu u 0) n r := by
    have := (co_cg hL hu n 0 r).2.2
    rw [hn'] at this; simpa using this
  have k21 : r * co L (cg u 2 1) n r = I * σ * co L (cu u 1) n r - co L (cu u 2) n r := by
    have := (co_cg hL hu n 1 r).2.2
    rw [hn'] at this; exact eq_sub_of_add_eq this
  have k22 : r * co L (cg u 2 2) n r = I * σ * co L (cu u 2) n r + co L (cu u 1) n r := by
    have := (co_cg hL hu n 2 r).2.2
    rw [hn'] at this
    have h : r * co L (cg u 2 2) n r + -co L (cu u 1) n r = I * σ * co L (cu u 2) n r := this
    linear_combination h
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, linF, linC, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton, k1, k0]
  simp only [wq, wq', wg, wd, pairing, lU, lV, lP, lM, lQ, mU, mV, mW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_add, map_sub, map_neg, map_pow,
    map_div₀, map_one, map_ofNat, conj_ofReal, conj_I]
  generalize conj (gp (r ^ 2)) = p0 at *
  generalize conj (deriv gp (r ^ 2)) = p1 at *
  generalize conj (deriv (deriv gp) (r ^ 2)) = p2 at *
  generalize conj (gm (r ^ 2)) = m0 at *
  generalize conj (deriv gm (r ^ 2)) = m1 at *
  generalize conj (deriv (deriv gm) (r ^ 2)) = m2 at *
  generalize conj (gx (r ^ 2)) = x0 at *
  generalize conj (deriv gx (r ^ 2)) = x1 at *
  generalize conj (deriv (deriv gx) (r ^ 2)) = x2 at *
  generalize co L (cu u 0) n r = c0 at *
  generalize co L (cu u 1) n r = c1 at *
  generalize co L (cu u 2) n r = c2 at *
  generalize co L (cg u 2 0) n r = d0 at *
  generalize co L (cg u 2 1) n r = d1 at *
  generalize co L (cg u 2 2) n r = d2 at *
  have hI := I_mul_I
  rcases hσ with rfl | rfl
  all_goals
    push_cast at *
  · linear_combination (norm := (ring_nf; simp only [I_sq, I_pow_three, I_pow_four]; ring)) (-ν * -x0) * k20 + (-ν * (-I * (r * p0))) * k21 + (-ν * (r * p0)) * k22
  · linear_combination (norm := (ring_nf; simp only [I_sq, I_pow_three, I_pow_four]; ring)) (-ν * x0) * k20 + (-ν * (I * (r * p0))) * k21 + (-ν * (r * p0)) * k22

theorem wq'_eq (h : IsProfile a gp gm gx) (σ : ℝ) (i : Fin 3) : Continuous fun r : ℝ => (r : ℂ) * wq' σ gp gm gx r i :=
  continuous_iff_continuousAt.2 fun r => (h.hasDerivAt_wd σ i r).continuousAt

theorem IsProfile.continuous_wd (h : IsProfile a gp gm gx) (σ : ℝ) (i : Fin 3) : Continuous fun r => wd σ gp gm gx r i := by
  have hr : Continuous fun r : ℝ => (r : ℂ) := continuous_ofReal
  have cx := h.smooth_x.continuous
  have cp := h.smooth_p.continuous
  have dp := (contDiff_deriv_of h.smooth_p).continuous
  have dm := (contDiff_deriv_of h.smooth_m).continuous
  have dx := (contDiff_deriv_of h.smooth_x).continuous
  have ep := (contDiff_deriv_of (contDiff_deriv_of h.smooth_p)).continuous
  have em := (contDiff_deriv_of (contDiff_deriv_of h.smooth_m)).continuous
  have ex := (contDiff_deriv_of (contDiff_deriv_of h.smooth_x)).continuous
  match i with
  | 0 => simp only [wd, Matrix.cons_val_zero]; fun_prop
  | 1 => simp only [wd, Matrix.cons_val_one, Matrix.cons_val_zero]; fun_prop
  | 2 => simp only [wd, Matrix.cons_val]; fun_prop

theorem IsProfile.continuous_functionals (h : IsProfile a gp gm gx) (ν κ : ℝ) : (Continuous (zU gx) ∧ Continuous (zV gm) ∧ Continuous (zP gp gm)) ∧
    Continuous (lU ν κ a gx) ∧ Continuous (lV ν κ a gm gx) ∧ Continuous (lP ν κ a gp gm gx) := by
  have cx := h.smooth_x.continuous
  have cp := h.smooth_p.continuous
  have cm := h.smooth_m.continuous
  have dp := (contDiff_deriv_of h.smooth_p).continuous
  have dm := (contDiff_deriv_of h.smooth_m).continuous
  have dx := (contDiff_deriv_of h.smooth_x).continuous
  have ep := (contDiff_deriv_of (contDiff_deriv_of h.smooth_p)).continuous
  have em := (contDiff_deriv_of (contDiff_deriv_of h.smooth_m)).continuous
  have ex := (contDiff_deriv_of (contDiff_deriv_of h.smooth_x)).continuous
  have cM : Continuous (lM ν κ a gm gx) := by unfold lM; fun_prop
  have cQ : Continuous (lQ ν κ a gp gx) := by unfold lQ; fun_prop
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold zU; fun_prop
  · unfold zV; fun_prop
  · unfold zP; fun_prop
  · unfold lU; fun_prop
  · exact continuous_const.mul cM
  · exact continuous_ofReal.mul (cQ.sub cM)

theorem isBoxField_linF (hu : IsTestField (.pipe L) u) : ∀ k, IsBoxField L (2 * Real.pi) fun p => ((linF u k p : ℝ) : ℂ)
  | .inl q => isBoxField_cg hu q.1 q.2
  | .inr (.inl i) => isBoxField_cg hu 0 i
  | .inr (.inr ()) => isBoxField_cu hu 1

theorem IsProfile.continuous_linC (h : IsProfile a gp gm gx) (ν κ σ : ℝ) : ∀ k, Continuous (linC ν κ a σ gp gm gx k)
  | .inl q => continuous_const.mul (continuous_wg h σ q.1 q.2)
  | .inr (.inl i) => by
    have hq : Continuous fun r => wq σ gp gm gx r i := continuous_iff_continuousAt.2 fun r => (h.hasDerivAt_wq σ i r).continuousAt
    have hr : Continuous fun r : ℝ => (r : ℂ) := continuous_ofReal
    exact (continuous_const.mul (continuous_const.sub (hr.pow 2))).mul hq
  | .inr (.inr ()) => by
    have hq : Continuous fun r => wq σ gp gm gx r 0 := continuous_iff_continuousAt.2 fun r => (h.hasDerivAt_wq σ 0 r).continuousAt
    have hr : Continuous fun r : ℝ => (r : ℂ) := continuous_ofReal
    exact (continuous_const.mul (continuous_const.mul hr)).mul hq

/-- The coefficients of a test field for the wave number `σ = ±1` are a mode with the wave number `1`. -/
theorem isPipeMode_one (hL : 0 < L) (hu : IsTestField (.pipe L) u) (n : ℤ × ℤ) (hn : (n.2 : ℝ) = σ) (hσ : σ = 1 ∨ σ = -1) :
    IsPipeMode (2 * Real.pi * n.1 / L) 1 (mU L u n) (mV L u n) fun r => σ * mW L u n r := by
  have h := isPipeMode hL hu n
  rcases hσ with rfl | rfl
  · have e : n.2 = 1 := by exact_mod_cast hn
    rw [e] at h
    simpa using h
  · have e : n.2 = -1 := by exact_mod_cast hn
    rw [e] at h
    refine ⟨h.smooth_U, h.smooth_V, contDiff_const.mul h.smooth_W, h.zero_U, h.zero_V, ?_, fun r => ?_, fun _ => h.axis_U (by simp), fun h1 => absurd rfl h1,
      fun h1 => absurd rfl h1, fun _ => ?_⟩
    · obtain ⟨ρ, h1, h2⟩ := h.zero_W
      exact ⟨ρ, h1, fun y hy => by simp [h2 y hy]⟩
    · rw [h.div r]; push_cast; ring
    · have h1 := (co_cg hL hu n 1 0).2.2
      rw [e] at h1
      have h2 : ((0 : ℝ) : ℂ) * co L (cg u 2 1) n 0 + co L (cu u 2) n 0 = I * ((-1 : ℤ) : ℂ) * co L (cu u 1) n 0 := h1
      push_cast at h2
      simp only [mV, mW]; push_cast
      linear_combination -I * h2 + co L (cu u 1) n 0 * I_mul_I

/-- **The product of a test field with a field of one wavevector.** -/
theorem mean_product (hL : 0 < L) (hu : IsTestField (.pipe L) u) (n : ℤ × ℤ) (hn : (n.2 : ℝ) = σ) (hσ : σ = 1 ∨ σ = -1) (ha : a = 2 * Real.pi * n.1 / L)
    (h : IsProfile a gp gm gx) : meanBox L (2 * Real.pi) (fun p => max p.2.1 0 * ∑ i, cu u i p * cu (waveF a σ gp gm gx) i p) =
      1 / 2 * (∫ r in (0 : ℝ)..1, pairing (zU gx) (zV gm) (zP gp gm) (mU L u n) (mV L u n) (fun r => σ * mW L u n r) r).re := by
  have hq : ∀ i, Continuous fun r => wq σ gp gm gx r i := fun i => continuous_iff_continuousAt.2 fun r => (h.hasDerivAt_wq σ i r).continuousAt
  have e : (fun p : Point => max p.2.1 0 * ∑ i, cu u i p * cu (waveF a σ gp gm gx) i p) =
      fun p => max p.2.1 0 * ∑ i, cu u i p * ((fun r => wq σ gp gm gx r i) p.2.1 * ew (2 * Real.pi * n.1 / L) n.2 p.1 p.2.2).re := funext fun p => by
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show cu (waveF a σ gp gm gx) i p = cu (waveF a σ gp gm gx) i (p.1, p.2.1, p.2.2) from rfl, cu_waveF hσ, ← ha, hn]
  rw [e, mean_waves hL (fun i => isBoxField_cu hu i) hq n]
  simp only [integral_product_eq hu n _ hσ]
  rw [intervalIntegral.integral_const_mul]
  simp

/-- **The linearized equation, tested with a field of one wavevector.** -/
theorem mean_lin (hL : 0 < L) (hu : IsTestField (.pipe L) u) (n : ℤ × ℤ) (hn : (n.2 : ℝ) = σ) (hσ : σ = 1 ∨ σ = -1) (ha : a = 2 * Real.pi * n.1 / L)
    (h : IsProfile a gp gm gx) (ν κ : ℝ) : meanBox L (2 * Real.pi) (fun p => max p.2.1 0 * (-ν * (∑ j, ∑ i, cg u j i p * cg (waveF a σ gp gm gx) j i p) -
      κ * ((1 - p.2.1 ^ 2) * ∑ i, cg u 0 i p * cu (waveF a σ gp gm gx) i p) + κ * (2 * p.2.1 * (cu u 1 p * cu (waveF a σ gp gm gx) 0 p)))) =
      -(1 / 2) * (∫ r in (0 : ℝ)..1, pairing (lU ν κ a gx) (lV ν κ a gm gx) (lP ν κ a gp gm gx) (mU L u n) (mV L u n) (fun r => σ * mW L u n r) r).re := by
  have e : (fun p : Point => max p.2.1 0 * (-ν * (∑ j, ∑ i, cg u j i p * cg (waveF a σ gp gm gx) j i p) -
      κ * ((1 - p.2.1 ^ 2) * ∑ i, cg u 0 i p * cu (waveF a σ gp gm gx) i p) + κ * (2 * p.2.1 * (cu u 1 p * cu (waveF a σ gp gm gx) 0 p)))) =
      fun p => max p.2.1 0 * ∑ k, linF u k p * (linC ν κ a σ gp gm gx k p.2.1 * ew (2 * Real.pi * n.1 / L) n.2 p.1 p.2.2).re := funext fun p => by
    congr 1
    have e1 : ∀ i, cu (waveF a σ gp gm gx) i p = (wq σ gp gm gx p.2.1 i * ew (2 * Real.pi * n.1 / L) n.2 p.1 p.2.2).re := fun i => by
      rw [show cu (waveF a σ gp gm gx) i p = cu (waveF a σ gp gm gx) i (p.1, p.2.1, p.2.2) from rfl, cu_waveF hσ, ← ha, hn]
    have e2 : ∀ j i, cg (waveF a σ gp gm gx) j i p = (wg a σ gp gm gx p.2.1 j i * ew (2 * Real.pi * n.1 / L) n.2 p.1 p.2.2).re := fun j i => by
      rw [show cg (waveF a σ gp gm gx) j i p = cg (waveF a σ gp gm gx) j i (p.1, p.2.1, p.2.2) from rfl, h.cg_waveF hσ, ← ha, hn]
    have e3 : ∀ (x : ℝ) (z w : ℂ), ((x : ℂ) * z * w).re = x * (z * w).re := fun x z w => by rw [mul_assoc, re_ofReal_mul]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, linF, linC, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, e1, e2]
    have e4 : ∀ z w : ℂ, (-(ν : ℂ) * z * w).re = -ν * (z * w).re := fun z w => by rw [← ofReal_neg, e3]
    have e5 : ∀ z w : ℂ, (-(κ : ℂ) * (1 - (p.2.1 : ℂ) ^ 2) * z * w).re = -(κ * (1 - p.2.1 ^ 2)) * (z * w).re := fun z w => by rw [← e3]; push_cast; ring_nf
    have e6 : ∀ z w : ℂ, ((κ : ℂ) * (2 * (p.2.1 : ℂ)) * z * w).re = κ * (2 * p.2.1) * (z * w).re := fun z w => by rw [← e3]; push_cast; ring_nf
    simp only [e4, e5, e6, Fin.sum_univ_three]
    ring
  have hd : ∀ i r, HasDerivAt (co L (cu u i) n) (deriv (co L (cu u i) n) r) r := fun i r => ((contDiff_co (isBoxField_cu hu i) n).differentiable (by simp) r).hasDerivAt
  have cd : ∀ i, Continuous (deriv (co L (cu u i) n)) := fun i => (contDiff_co (isBoxField_cu hu i) n).continuous_deriv le_rfl
  have cw := h.continuous_wd σ
  have cw' := wq'_eq h σ
  have ibp : ∀ i, ∫ r in (0 : ℝ)..1, (conj (wd σ gp gm gx r i) * co L (cu u i) n r + conj (r * wq' σ gp gm gx r i) * deriv (co L (cu u i) n) r) = 0 := fun i => by
    have hc : ∀ r : ℝ, HasDerivAt (fun r : ℝ => conj ((r : ℂ) * wq' σ gp gm gx r i)) (conj (wd σ gp gm gx r i)) r := fun r =>
      (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (h.hasDerivAt_wd σ i r)).congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => (hc r).mul (hd i r))
      ((((continuous_conj.comp (cw i)).mul (continuous_co (isBoxField_cu hu i) n)).add ((continuous_conj.comp (cw' i)).mul (cd i))).intervalIntegrable _ _)]
    obtain ⟨ρ, h1, h2⟩ := zero_co (isBoxField_cu hu i) n
    simp only [Pi.mul_apply]
    rw [h2 1 (by simpa using h1.le)]; simp
  rw [e, mean_waves hL (isBoxField_linF hu) (h.continuous_linC ν κ σ) n]
  simp only [lin_integrand hL hu n hn hσ ha]
  have hp := (h.continuous_functionals ν κ).2
  have cp := continuous_pairing hp.1 hp.2.1 hp.2.2 (isPipeMode_one hL hu n hn hσ)
  have ci : ∀ i, Continuous fun r : ℝ => conj (wd σ gp gm gx r i) * co L (cu u i) n r + conj (r * wq' σ gp gm gx r i) * deriv (co L (cu u i) n) r := fun i =>
    ((continuous_conj.comp (cw i)).mul (continuous_co (isBoxField_cu hu i) n)).add ((continuous_conj.comp (cw' i)).mul (cd i))
  have k1 : Continuous fun r => (-(1 / 2) : ℂ) * pairing (lU ν κ a gx) (lV ν κ a gm gx) (lP ν κ a gp gm gx) (mU L u n) (mV L u n) (fun r => σ * mW L u n r) r := continuous_const.mul cp
  have k2 : Continuous fun r : ℝ => (ν : ℂ) * ∑ i, (conj (wd σ gp gm gx r i) * co L (cu u i) n r + conj (r * wq' σ gp gm gx r i) * deriv (co L (cu u i) n) r) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => ci i)
  rw [intervalIntegral.integral_sub (k1.intervalIntegrable 0 1) (k2.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun i _ => (ci i).intervalIntegrable _ _]
  simp only [ibp, Finset.sum_const_zero, mul_zero, sub_zero]
  rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]

end ShearStability.Tube
