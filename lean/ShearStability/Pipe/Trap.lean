-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Stable
public import ShearStability.Pipe.MeanFlow
public import ShearStability.Numbers.Frame

/-!
# Global stability of pipe flow from inequalities for single modes

`pipe_stable_of_certs`: a mean flow gives a ball that every solution enters, the fields of finitely many wavevectors give a modified energy that decreases in this ball.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Filter Topology Pipe Fourier Cert Complex Abstract.EnergySystem
open scoped ContDiff ComplexConjugate Interval

variable {L σ : ℝ} {K : ℕ}

/-! ## The mean flow in the turning frame -/

theorem cu_axial (h : ℝ → ℝ) (i : Fin 3) (p : Point) : cu (axial h) i p = if i = 0 then h (p.2.1 ^ 2) else 0 := by
  have e : ds (tube p) = p.2.1 ^ 2 := ds_tube p.1 p.2.1 p.2.2
  fin_cases i <;> simp [cu, frame, axial, e]

theorem cg_axial {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (j i : Fin 3) (p : Point) : cg (axial h) j i p = if j = 1 ∧ i = 0 then 2 * p.2.1 * deriv h (p.2.1 ^ 2) else 0 := by
  have e : ds (tube p) = p.2.1 ^ 2 := ds_tube p.1 p.2.1 p.2.2
  have sc := Real.sin_sq_add_cos_sq p.2.2
  simp only [cg, gradient_axial hh, e]
  fin_cases j <;> fin_cases i <;> simp [frame, tube]
  · linear_combination (2 * p.2.1 * deriv h (p.2.1 ^ 2)) * sc
  · ring

theorem tm_height {w : ℝ → ℝ} (hL : 0 < L) (hw : Continuous w) : tm L (fun p => w p.2.1) = ∫ r in (0 : ℝ)..1, r * w r := by
  rw [tm, ← integral_max hw]
  exact meanBox_height hL two_pi_pos ((continuous_id.max continuous_const).mul hw)

/-- The wave has no mean value over the angle. -/
theorem integral_ew (hσ : σ = 1 ∨ σ = -1) (a x : ℝ) : ∫ ϑ in Ioc 0 (2 * Real.pi), ew a σ x ϑ = 0 := by
  have h0 : (I * σ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by rcases hσ with rfl | rfl <;> simp)
  have hd : ∀ ϑ, HasDerivAt (fun ϑ => ew a σ x ϑ / (I * σ)) (ew a σ x ϑ) ϑ := fun ϑ => ((hasDerivAt_ew a σ x ϑ).2.div_const _).congr_deriv (mul_div_cancel_left₀ _ h0)
  have hc : Continuous fun ϑ => ew a σ x ϑ := by unfold ew; fun_prop
  rw [← intervalIntegral.integral_of_le two_pi_pos.le, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ϑ _ => hd ϑ) (hc.intervalIntegrable _ _), ew_eq hσ, ew_eq hσ]
  simp

/-- The mean flow is orthogonal to the fields of the waves. -/
theorem tm_wave (hL : 0 < L) (hσ : σ = 1 ∨ σ = -1) (a : ℝ) {w : ℝ → ℝ} (hw : Continuous w) {q : ℝ → ℂ} (hq : Continuous q) :
    tm L (fun p => w p.2.1 * (q p.2.1 * ew a σ p.1 p.2.2).re) = 0 := by
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have ce := continuous_ew a σ
  have cΦ : Continuous fun p : Point => ((max p.2.1 0 * w p.2.1 : ℝ) : ℂ) * q p.2.1 * ew a σ p.1 p.2.2 :=
    ((continuous_ofReal.comp ((hy.max continuous_const).mul (hw.comp hy))).mul (hq.comp hy)).mul ce
  have hint : Integrable (fun p : Point => ((max p.2.1 0 * w p.2.1 : ℝ) : ℂ) * q p.2.1 * ew a σ p.1 p.2.2) (Domain.channel L (2 * Real.pi)).boxMeasure :=
    (memLp_of_continuous (D := .channel L (2 * Real.pi)) trivial cΦ).integrable one_le_two
  have e1 : ∀ p : Point, max p.2.1 0 * (w p.2.1 * (q p.2.1 * ew a σ p.1 p.2.2).re) = (((max p.2.1 0 * w p.2.1 : ℝ) : ℂ) * q p.2.1 * ew a σ p.1 p.2.2).re := fun p => by
    rw [mul_assoc, re_ofReal_mul]; ring
  rw [tm, meanBox]
  simp only [e1]
  have e2 : ∫ p in (Domain.channel L (2 * Real.pi)).cell, (((max p.2.1 0 * w p.2.1 : ℝ) : ℂ) * q p.2.1 * ew a σ p.1 p.2.2).re =
    (∫ p in (Domain.channel L (2 * Real.pi)).cell, ((max p.2.1 0 * w p.2.1 : ℝ) : ℂ) * q p.2.1 * ew a σ p.1 p.2.2).re := integral_re hint
  have e3 : ∀ y : ℝ, ∫ h in Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi), ((max y 0 * w y : ℝ) : ℂ) * q y * ew a σ h.1 h.2 = 0 := fun y => by
    have cc : Continuous fun h : ℝ × ℝ => ew a σ h.1 h.2 := by unfold ew; fun_prop
    rw [integral_const_mul, Measure.volume_eq_prod, setIntegral_prod _ ((cc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))]
    simp [integral_ew hσ]
  rw [e2, integral_cell cΦ]
  simp only [e3]
  simp

/-! ## The mean flow in the system -/

/-- What is needed of the mean flow. -/
structure FlowCert (L ν₁ ℓ C₁ : ℝ) (h : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  wall : h 1 = 0
  nonneg : 0 ≤ ν₁
  pos : 0 < ℓ
  rate : ℓ / 2 ≤ ν₁
  single : ∀ n : ℤ × ℤ, n ≠ 0 → ModePos ν₁ (fun r => -2 * r - 2 * r * deriv h (r ^ 2)) (fun _ => ℓ / 2) (fun _ => ℓ / 2) (2 * Real.pi * n.1 / L) n.2
  mean : ∀ m : ℝ → ℝ, ContDiff ℝ 1 m → m 1 = 0 →
    -C₁ ≤ ∫ r in (0 : ℝ)..1, r * (ν₁ * deriv m r ^ 2 + ν₁ * (2 * r * deriv h (r ^ 2)) * deriv m r - ℓ / 2 * (m r + h (r ^ 2)) ^ 2)

variable (hL : 0 < L) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {g : spaceV (.pipe L)} (rg : Rep g (axial h))
include hh rg

theorem cont_axial : Continuous (fun r => h (r ^ 2)) ∧ Continuous fun r => 2 * r * deriv h (r ^ 2) :=
  ⟨hh.continuous.comp (continuous_pow 2), (continuous_const.mul continuous_id).mul ((hh.continuous_deriv (by simp)).comp (continuous_pow 2))⟩

theorem prod_axial (v : spaceV (.pipe L)) : (sysP hL).prod g v = 0 := by
  refine V_induction (isClosed_eq ((sysP hL).prod g).continuous continuous_const) (fun v hv => ?_) v
  obtain ⟨u, hu, w⟩ := rep_of_test hv
  obtain ⟨c1, c2⟩ := cont_axial hh rg
  have e1 : (sysP hL).prod g v = (pipeFlow L).prodForm (pipeFlow_admissible hL) (periodic_pipe L) (g : Pair (.pipe L)).fst (v : Pair (.pipe L)).fst := rfl
  have e2 : (sysP hL).prod g v = ∫ p, -(h (ds p) * (p.2.1 * u p 1 + p.2.2 * u p 2)) ∂(Domain.pipe L).boxMeasure := by
    refine e1.trans ((ShearFlow.prodForm_apply _ _ _ _ _).trans (integral_congr_ae ?_))
    filter_upwards [rg.fst, w.fst] with p k1 k2
    change ((g : Pair (.pipe L)).fst p 0 * (∑ j, (v : Pair (.pipe L)).fst p j * partialD j (pipeFlow L).base p) +
      (v : Pair (.pipe L)).fst p 0 * ∑ j, (g : Pair (.pipe L)).fst p j * partialD j (pipeFlow L).base p) / 2 = _
    rw [sum_base_pipe, sum_base_pipe, k1, k2]
    simp [axial]; ring
  have cp := fun i => (contDiff_cpt hu.smooth i).continuous
  rw [e2, integral_tube' (Ψ := fun p => -(p.2.1 * h (p.2.1 ^ 2)) * cu u 1 p) hL ?_ fun p => ?_]
  · rw [tm_radial (w := fun r => -(r * h (r ^ 2))) hL hu (continuous_id.mul c1).neg, mul_zero]
  · exact ((hh.continuous.comp contDiff_ds.continuous).mul (((continuous_fst.comp continuous_snd).mul (cp 1)).add ((continuous_snd.comp continuous_snd).mul (cp 2)))).neg
  · have e : ds (tube p) = p.2.1 ^ 2 := ds_tube p.1 p.2.1 p.2.2
    rw [e, ← cu_radial]; ring

theorem skw_axial (v : spaceV (.pipe L)) : (sysP hL).skw v g = 0 := by
  refine V_induction (isClosed_eq ((sysP hL).skw.continuous.clm_apply continuous_const) continuous_const) (fun v hv => ?_) v
  obtain ⟨u, hu, w⟩ := rep_of_test hv
  obtain ⟨c1, c2⟩ := cont_axial hh rg
  have e1 : (sysP hL).skw v g = (pipeFlow L).skewForm (v : Pair (.pipe L)) (g : Pair (.pipe L)) := (pipeFlow L).system_skw (pipeFlow_admissible hL) (periodic_pipe L) v g
  have e2 : (sysP hL).skw v g = ∫ p, (-(1 - ds p) * (gradient u p (0, 0) * h (ds p)) + (p.2.1 * u p 1 + p.2.2 * u p 2) * h (ds p)) ∂(Domain.pipe L).boxMeasure := by
    rw [e1]
    refine integral_congr_ae ?_
    filter_upwards [rg.fst, w.fst, w.snd] with p k1 k2 k3
    change -(1 - ds p) * (∑ i, (v : Pair (.pipe L)).snd p (0, i) * (g : Pair (.pipe L)).fst p i) - ((∑ j, (v : Pair (.pipe L)).fst p j * partialD j (pipeFlow L).base p) *
      (g : Pair (.pipe L)).fst p 0 - (v : Pair (.pipe L)).fst p 0 * ∑ j, (g : Pair (.pipe L)).fst p j * partialD j (pipeFlow L).base p) / 2 + 0 * _ = _
    rw [sum_base_pipe, sum_base_pipe, k1, k2, k3, Fin.sum_univ_three]
    simp [axial]; ring
  have cp := fun i => (contDiff_cpt hu.smooth i).continuous
  have cd := contDiff_ds.continuous
  have ch := hh.continuous.comp cd
  have q1 : Continuous fun p : Point => -((1 - p.2.1 ^ 2) * h (p.2.1 ^ 2)) * cg u 0 0 p :=
    (((continuous_const.sub (continuous_pow 2)).mul c1).neg.comp (continuous_fst.comp continuous_snd)).mul (contDiff_cg hu 0 0).continuous
  have q2 : Continuous fun p : Point => p.2.1 * h (p.2.1 ^ 2) * cu u 1 p := ((continuous_id.mul c1).comp (continuous_fst.comp continuous_snd)).mul (contDiff_cu hu 1).continuous
  rw [e2, integral_tube' (Ψ := fun p => -((1 - p.2.1 ^ 2) * h (p.2.1 ^ 2)) * cg u 0 0 p + p.2.1 * h (p.2.1 ^ 2) * cu u 1 p) hL ?_ fun p => ?_]
  · rw [tm_add q1 q2, tm_stream (w := fun r => -((1 - r ^ 2) * h (r ^ 2))) hL hu ((continuous_const.sub (continuous_pow 2)).mul c1).neg 0,
      tm_radial (w := fun r => r * h (r ^ 2)) hL hu (continuous_id.mul c1)]; ring
  · exact ((continuous_const.sub cd).neg.mul (((contDiff_gradient hu 0 0).continuous).mul ch)).add
      ((((continuous_fst.comp continuous_snd).mul (cp 1)).add ((continuous_snd.comp continuous_snd).mul (cp 2))).mul ch)
  · have e : ds (tube p) = p.2.1 ^ 2 := ds_tube p.1 p.2.1 p.2.2
    have e3 : gradient u (tube p) (0, 0) = cg u 0 0 p := rfl
    rw [e, ← cu_radial, e3]; ring

theorem inner_axial_wave (W : Waves L K) {φ : spaceV (.pipe L)} {k : Fin K} (rφ : Rep φ (W.φ k) ∨ Rep φ (W.ψ k)) : inner ℝ ((sysP hL).emb g) ((sysP hL).emb φ) = 0 := by
  obtain ⟨c1, -⟩ := cont_axial hh rg
  have key : ∀ {gp gm gx : ℝ → ℂ}, IsProfile (W.a k) gp gm gx → Rep φ (waveF (W.a k) (W.s k) gp gm gx) → inner ℝ ((sysP hL).emb g) ((sysP hL).emb φ) = 0 := fun {gp gm gx} hp r => by
    rw [inner_tm hL (contDiff_axial hh).continuous (hp.contDiff_waveF _).continuous rg r]
    have e : (fun p => ∑ i, cu (axial h) i p * cu (waveF (W.a k) (W.s k) gp gm gx) i p) =
        fun p => (fun r => h (r ^ 2)) p.2.1 * ((fun r => wq (W.s k) gp gm gx r 0) p.2.1 * ew (W.a k) (W.s k) p.1 p.2.2).re := funext fun p => by
      rw [Fin.sum_univ_three, cu_axial, cu_axial, cu_axial, if_pos rfl, if_neg (by decide), if_neg (by decide), zero_mul, zero_mul, add_zero, add_zero,
        show cu (waveF (W.a k) (W.s k) gp gm gx) 0 p = cu (waveF (W.a k) (W.s k) gp gm gx) 0 (p.1, p.2.1, p.2.2) from rfl, cu_waveF (W.s_eq k)]
    rw [e, tm_wave hL (W.s_eq k) _ c1 (continuous_iff_continuousAt.2 fun r => (hp.hasDerivAt_wq (W.s k) 0 r).continuousAt), mul_zero]
  rcases rφ with r | r
  · exact key (W.prof₀ k) r
  · exact key (W.prof' k) r

theorem dir_axial : (sysP hL).dir g g = 2 * Real.pi * L * ∫ r in (0 : ℝ)..1, r * (2 * r * deriv h (r ^ 2)) ^ 2 := by
  obtain ⟨-, c2⟩ := cont_axial hh rg
  have c3 : Continuous fun r => (2 * r * deriv h (r ^ 2)) ^ 2 := c2.pow 2
  rw [dir_tm hL (contDiff_axial hh) (contDiff_axial hh) rg rg, ← tm_height hL c3]
  congr 2; funext p
  simp only [Fin.sum_univ_three, cg_axial hh]
  simp; ring

variable {v : spaceV (.pipe L)} {u : Point → Vec} (hu : IsTestField (.pipe L) u) (w : Rep v u)
include hu w

theorem dir_axial_left : (sysP hL).dir v g = 2 * Real.pi * L * tm L fun p => 2 * p.2.1 * deriv h (p.2.1 ^ 2) * cg u 1 0 p := by
  rw [dir_tm hL hu.smooth (contDiff_axial hh) w rg]
  congr 2; funext p
  simp only [Fin.sum_univ_three, cg_axial hh]; simp; ring

theorem conv_axial : (sysP hL).conv g ((sysP hL).emb v) = 2 * Real.pi * L * tm L fun p => 2 * p.2.1 * deriv h (p.2.1 ^ 2) * (cu u 0 p * cu u 1 p) := by
  have su := hu.smooth
  have e : (sysP hL).conv g ((sysP hL).emb v) = ∫ p, ShearFlow.convectionDensity (axial h) (u p) p ∂(Domain.pipe L).boxMeasure := by
    rw [sys_convP hL rg]
    exact integral_congr_ae (w.fst.mono fun p k => by change ShearFlow.convectionDensity (axial h) ((v : Pair (.pipe L)).fst p) p = _; rw [k])
  rw [e]
  refine integral_tube' hL ?_ fun p => ?_
  · exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun i _ => ((contDiff_cpt su i).continuous.mul (contDiff_cpt su l).continuous).mul
      (contDiff_gradient_of_smooth (contDiff_axial hh) l i).continuous
  · rw [show tube p = tube (p.1, p.2.1, p.2.2) from rfl, convectionDensity_tube]
    simp only [Fin.sum_univ_three, cg_axial hh]
    simp
    change cu u 1 p * cu u 0 p * _ = _
    ring

theorem norm_add_axial : ‖(sysP hL).emb v + (sysP hL).emb g‖ ^ 2 = 2 * Real.pi * L * ((tm L fun p => cu u 0 p ^ 2 + (cu u 1 p ^ 2 + cu u 2 p ^ 2)) +
    2 * (tm L fun p => h (p.2.1 ^ 2) * cu u 0 p) + ∫ r in (0 : ℝ)..1, r * h (r ^ 2) ^ 2) := by
  obtain ⟨c1, -⟩ := cont_axial hh rg
  have c3 : Continuous fun r => h (r ^ 2) ^ 2 := c1.pow 2
  have n1 := norm_emb_tm hL hu.smooth w
  have n2 := norm_emb_tm hL (contDiff_axial hh) rg
  have n3 := inner_tm hL hu.smooth.continuous (contDiff_axial hh).continuous w rg
  have e1 : (fun p => cu (axial h) 0 p ^ 2 + (cu (axial h) 1 p ^ 2 + cu (axial h) 2 p ^ 2)) = fun p => h (p.2.1 ^ 2) ^ 2 := by
    funext p; simp [cu_axial]
  have e2 : (fun p => ∑ i, cu u i p * cu (axial h) i p) = fun p => h (p.2.1 ^ 2) * cu u 0 p := by
    funext p; simp [cu_axial, Fin.sum_univ_three]; ring
  rw [e1] at n2
  rw [e2] at n3
  rw [norm_add_sq_real, n1, n2, n3, ← tm_height hL c3]; ring

omit w rg hh in
/-- The energy around the mean flow as three mean values. -/
theorem trap_split {h₁ : ℝ → ℝ} (c2 : Continuous h₁) (ν₁ ℓ : ℝ) : (tm L fun p => ν₁ * ∑ j, ∑ i, cg u j i p ^ 2 + ((-2 * p.2.1 - h₁ p.2.1) * (cu u 0 p * cu u 1 p) - ℓ / 2 * cu u 0 p ^ 2 -
      ℓ / 2 * (cu u 1 p ^ 2 + cu u 2 p ^ 2))) = (tm L fun p => ν₁ * (∑ j, ∑ i, cg u j i p ^ 2) + -2 * p.2.1 * (cu u 0 p * cu u 1 p)) -
        (tm L fun p => h₁ p.2.1 * (cu u 0 p * cu u 1 p)) - ℓ / 2 * tm L fun p => cu u 0 p ^ 2 + (cu u 1 p ^ 2 + cu u 2 p ^ 2) := by
  have cc := fun i => (contDiff_cu hu i).continuous
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have cq : Continuous fun p => ∑ j, ∑ i, cg u j i p ^ 2 := continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ((contDiff_cg hu j i).continuous).pow 2
  have q1 : Continuous fun p : Point => ν₁ * (∑ j, ∑ i, cg u j i p ^ 2) + -2 * p.2.1 * (cu u 0 p * cu u 1 p) :=
    (continuous_const.mul cq).add ((continuous_const.mul hy).mul ((cc 0).mul (cc 1)))
  have q2 : Continuous fun p : Point => h₁ p.2.1 * (cu u 0 p * cu u 1 p) := (c2.comp hy).mul ((cc 0).mul (cc 1))
  have q3 : Continuous fun p : Point => ℓ / 2 * (cu u 0 p ^ 2 + (cu u 1 p ^ 2 + cu u 2 p ^ 2)) := continuous_const.mul (((cc 0).pow 2).add (((cc 1).pow 2).add ((cc 2).pow 2)))
  have q4 : Continuous fun p : Point => ν₁ * (∑ j, ∑ i, cg u j i p ^ 2) + -2 * p.2.1 * (cu u 0 p * cu u 1 p) - h₁ p.2.1 * (cu u 0 p * cu u 1 p) := q1.sub q2
  rw [← tm_const_mul (ℓ / 2), ← tm_sub q1 q2, ← tm_sub q4 q3]; congr 1; funext p; ring

theorem trap_test {ν₁ ℓ C₁ : ℝ} (F : FlowCert L ν₁ ℓ C₁ h) : ℓ / 2 * ‖(sysP hL).emb v + (sysP hL).emb g‖ ^ 2 - 2 * Real.pi * L * C₁ ≤
    (sysP hL).energy ν₁ v - -ν₁ * (sysP hL).dir v g - (sysP hL).conv g ((sysP hL).emb v) := by
  obtain ⟨c1, c2⟩ := cont_axial hh rg
  have hπ : 0 < 2 * Real.pi * L := by positivity
  have dh : ∀ r, HasDerivAt (fun r => h (r ^ 2)) (2 * r * deriv h (r ^ 2)) r := fun r =>
    (((hh.differentiable (by simp) (r ^ 2)).hasDerivAt).comp r (hasDerivAt_pow 2 r)).congr_deriv (by simp; ring)
  have key := shift_field_ge hL hu F.nonneg F.rate dh c2 F.single F.mean
  have t1 := energy_tm hL ν₁ hu.smooth w
  have t2 := dir_axial_left hL hh rg hu w
  have t3 := conv_axial hL hh rg hu w
  have t4 := norm_add_axial hL hh rg hu w
  have t5 := trap_split hu c2 ν₁ ℓ
  have key' := key.trans (le_of_eq (congrArg (fun x => x + ν₁ * (tm L fun p => 2 * p.2.1 * deriv h (p.2.1 ^ 2) * cg u 1 0 p) -
    ℓ / 2 * (2 * (tm L fun p => h (p.2.1 ^ 2) * cu u 0 p) + ∫ r in (0 : ℝ)..1, r * h (r ^ 2) ^ 2)) t5))
  rw [t1, t2, t3, t4]
  have := mul_le_mul_of_nonneg_left key' hπ.le
  linarith

omit hu w
/-- **The ball of the mean flow.** -/
theorem trap_axial {ν₁ ℓ C₁ : ℝ} (F : FlowCert L ν₁ ℓ C₁ h) (mg : g ∈ (sysP hL).test) (v : spaceV (.pipe L)) :
    ℓ / 2 * ‖(sysP hL).emb v + (sysP hL).emb g‖ ^ 2 - 2 * Real.pi * L * C₁ ≤ (sysP hL).energy ν₁ v - (sysP hL).lin ν₁ v g - (sysP hL).conv g ((sysP hL).emb v) := by
  have el : (sysP hL).lin ν₁ v g = -ν₁ * (sysP hL).dir v g := by
    rw [Abstract.EnergySystem.lin, (sysP hL).prod_symm v g, prod_axial hL hh rg, skw_axial hL hh rg]; ring
  rw [el]
  have cE : Continuous fun v => (sysP hL).energy ν₁ v :=
    (continuous_const.mul ((sysP hL).dir.continuous.clm_apply continuous_id)).add ((sysP hL).prod.continuous.clm_apply continuous_id)
  refine V_induction (p := fun v => ℓ / 2 * ‖(sysP hL).emb v + (sysP hL).emb g‖ ^ 2 - 2 * Real.pi * L * C₁ ≤
    (sysP hL).energy ν₁ v - -ν₁ * (sysP hL).dir v g - (sysP hL).conv g ((sysP hL).emb v)) (isClosed_le
      ((continuous_const.mul (((sysP hL).emb.continuous.add continuous_const).norm.pow 2)).sub continuous_const)
      ((cE.sub (continuous_const.mul ((sysP hL).dir.continuous.clm_apply continuous_const))).sub (((sysP hL).conv_continuous g mg).comp (sysP hL).emb.continuous))) (fun v hv => ?_) v
  obtain ⟨u, hu, w⟩ := rep_of_test hv
  exact trap_test hL hh rg hu w F

omit hh rg

/-! ## The energy method -/

/-- If all modes are nonnegative, the energy is. -/
theorem energy_nonneg {ν₂ : ℝ} (hE : ∀ n : ℤ × ℤ, ModePos ν₂ (fun r => -2 * r) (fun _ => 0) (fun _ => 0) (2 * Real.pi * n.1 / L) n.2) (v : spaceV (.pipe L)) :
    0 ≤ (sysP hL).energy ν₂ v := by
  have cE : Continuous fun v => (sysP hL).energy ν₂ v :=
    (continuous_const.mul ((sysP hL).dir.continuous.clm_apply continuous_id)).add ((sysP hL).prod.continuous.clm_apply continuous_id)
  refine V_induction (p := fun v => 0 ≤ (sysP hL).energy ν₂ v) (isClosed_le continuous_const cE) (fun v hv => ?_) v
  obtain ⟨u, hu, w⟩ := rep_of_test hv
  have cT : Continuous fun r : ℝ => -2 * r := continuous_const.mul continuous_id
  have hs := hasSum_modes (ν := ν₂) hL hu cT (continuous_const (y := (0 : ℝ))) (continuous_const (y := (0 : ℝ)))
  have h0 := hs.nonneg fun n => hE n _ _ _ _ (isPipeMode hL hu n) (continuous_modeDens hu cT continuous_const continuous_const n).continuousOn fun r _ => radForm_modeDens hL hu n r
  rw [energy_tm hL ν₂ hu.smooth w]
  have e : (tm L fun p => ν₂ * (∑ j, ∑ i, cg u j i p ^ 2) + -2 * p.2.1 * (cu u 0 p * cu u 1 p)) = meanBox L (2 * Real.pi) fun p => max p.2.1 0 * (ν₂ * ∑ j, ∑ i, cg u j i p ^ 2 +
      (-2 * p.2.1 * (cu u 0 p * cu u 1 p) - 0 * cu u 0 p ^ 2 - 0 * (cu u 1 p ^ 2 + cu u 2 p ^ 2))) := by
    rw [tm]; congr 1; funext p; ring
  rw [e]
  exact mul_nonneg (by positivity) h0

theorem criticalViscosity_le {ν₂ : ℝ} (hE : ∀ v, 0 ≤ (sysP hL).energy ν₂ v) : (pipeFlow L).criticalViscosity ≤ ν₂ := by
  have e : (sysP hL).nuE = (pipeFlow L).criticalViscosity := (pipeFlow L).system_nuE (pipeFlow_admissible hL) (periodic_pipe L)
  rw [← e]
  obtain ⟨c, hc, hdir⟩ := (sysP hL).dir_coercive
  refine csSup_le ?_ ?_
  · obtain ⟨u, hu⟩ := (sysP hL).prod_neg
    exact ⟨_, u, fun h => by rw [h] at hu; simp at hu, rfl⟩
  · rintro r ⟨u, hu, rfl⟩
    have h1 : 0 < (sysP hL).dir u u := lt_of_lt_of_le (by have := norm_pos_iff.2 hu; positivity) (hdir u)
    rw [div_le_iff₀ h1]
    have := hE u
    rw [Abstract.EnergySystem.energy] at this
    linarith

include hL in
set_option maxHeartbeats 1000000 in
/-- **Global stability of pipe flow from the certificates.** -/
theorem pipe_stable_of_certs (W : Waves L K) {ν₁ ν₂ ν₃ ν ρ r₀ ℓ C₁ : ℝ} {Rx Rp : ℝ → ℝ} {Bs : Fin 5 → ℝ → ℝ} (C : WaveCert W ν₁ ρ r₀ Rx Rp Bs) (F : FlowCert L ν₁ ℓ C₁ h)
    (hE : ∀ n : ℤ × ℤ, ModePos ν₂ (fun r => -2 * r) (fun _ => 0) (fun _ => 0) (2 * Real.pi * n.1 / L) n.2) (h₂₃ : ν₂ < ν₃)
    (hC : ν₃ * (∫ r in (0 : ℝ)..1, r * (2 * r * deriv h (r ^ 2)) ^ 2) ≤ 8 * C₁) (hC₀ : 0 ≤ C₁) (hρ : 4 * C₁ / ℓ < ρ) (hν : ν₁ ≤ ν) : (pipeFlow L).GloballyStable ν := by
  have e2 := energy_nonneg hL hE
  rcases le_or_gt ν₃ ν with h3 | h3
  · exact ((pipeFlow L).stable_above (pipeFlow_admissible hL) (periodic_pipe L) ((criticalViscosity_le hL e2).trans_lt (h₂₃.trans_le h3))).1
  have hπ : 0 < Real.pi * L := mul_pos Real.pi_pos hL
  have hℓ := F.pos
  have e3 : ∀ v, 0 ≤ (sysP hL).energy ν₃ v := fun v => by
    obtain ⟨c, hc, hdir⟩ := (sysP hL).dir_coercive
    have h1 : 0 ≤ (sysP hL).dir v v := le_trans (by positivity) (hdir v)
    have h2 := e2 v
    have h4 := mul_nonneg (sub_nonneg.2 h₂₃.le) h1
    rw [Abstract.EnergySystem.energy] at h2 ⊢
    linarith
  obtain ⟨φ, ψ, mφ, mψ, rφ, rψ⟩ := W.exists_fields hL
  obtain ⟨g, mg, rg⟩ := exists_rep_near hL (nearWallField_axial L F.smooth F.wall)
  have hh := F.smooth
  have cs : ∀ (θ : ℝ) f, (sysP hL).conv (θ • g) f = θ * (sysP hL).conv g f := fun θ f => by
    have r2 : Rep (θ • g) (θ • axial h) := by
      refine ⟨(Lp.coeFn_smul θ (g : Pair (.pipe L)).fst).trans (rg.fst.const_smul θ), ?_⟩
      rw [ShearStability.gradient_smul (contDiff_axial hh)]
      exact (Lp.coeFn_smul θ (g : Pair (.pipe L)).snd).trans (rg.snd.const_smul θ)
    rw [sys_convP hL r2, sys_convP hL rg, convection_smul_left (contDiff_axial hh)]
  have cs' : ∀ (θ : ℝ) f, (sysP hL).conv g (θ • f) = θ ^ 2 * (sysP hL).conv g f := fun θ f => by
    have e : ((θ • f : spaceH (.pipe L)) : L2Vec (.pipe L)) = θ • (f : L2Vec (.pipe L)) := rfl
    rw [sys_convP hL rg (θ • f), sys_convP hL rg f, e, convection_smul_right]
  have hρ0 : 0 < ρ := lt_of_le_of_lt (by positivity) hρ
  have key : (sysP hL).Stable ν := by
    refine (sysP hL).stable_of_trap_two (c := 2 * r₀) (q₀ := ρ) (by linarith [C.pos]) hρ0 (formQ hL mφ mψ) (formB hL W mφ mψ) (fun f => ?_) (fun v hv => ?_) fun u w hu => ?_
    · rw [formQ, pairForm_val]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (by positivity)
    · exact (decrease hL mφ mψ rφ rψ C hν v hv).trans (le_of_eq (by ring))
    · set ε := Real.pi * L * (ρ - 4 * C₁ / ℓ) with hε
      have hε0 : 0 < ε := mul_pos hπ (by linarith)
      obtain ⟨θ, T, hT⟩ := (sysP hL).trap_of_shift_between hℓ hν h3 mg (prod_axial hL hh rg) (skw_axial hL hh rg) cs cs' (C := 2 * Real.pi * L * C₁) (trap_axial hL hh rg F mg) e3
        (by rw [dir_axial hL hh rg]; have := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 2 * Real.pi * L); linarith) (by positivity) hu hε0
      refine ⟨T, fun t ht => ?_⟩
      have h1 : (formB hL W mφ mψ).val (u t) = (formB hL W mφ mψ).val (u t + θ • (sysP hL).emb g) := by
        rw [formB, pairForm_val, pairForm_val]
        refine Finset.sum_congr rfl fun k _ => ?_
        have i1 : inner ℝ (θ • (sysP hL).emb g) ((sysP hL).emb (φ k)) = 0 := (real_inner_smul_left _ _ θ).trans (by rw [inner_axial_wave hL hh rg W (Or.inl (rφ k)), mul_zero])
        have i2 : inner ℝ (θ • (sysP hL).emb g) ((sysP hL).emb (ψ k)) = 0 := (real_inner_smul_left _ _ θ).trans (by rw [inner_axial_wave hL hh rg W (Or.inr (rψ k)), mul_zero])
        rw [inner_add_left, inner_add_left, i1, i2, add_zero, add_zero]
      rw [h1]
      refine (formB_le hL W mφ mψ rφ rψ _).trans ?_
      rw [div_le_iff₀ hπ]
      refine (hT t ht).trans (le_of_eq ?_)
      rw [hε]; field_simp; ring
  have key' : ((pipeFlow L).system (pipeFlow_admissible hL) (periodic_pipe L)).Stable ν :=
    stable_of_extend (hle := testV_le_nearV _ _) (hT := fun _ h => near_of_mem (pipeFlow L) (pipeFlow_admissible hL) (periodic_pipe L) h) key
  exact ((pipeFlow L).system_stable (pipeFlow_admissible hL) (periodic_pipe L)).1 key'

end ShearStability.Tube
