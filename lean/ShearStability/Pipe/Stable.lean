-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Frame

/-!
# The decrease of the modified energy

The hypotheses are inequalities for single modes and five scalar bounds at every radius. They give the decrease of the modified energy inside a ball.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Filter Topology Pipe Fourier Cert Complex Abstract.EnergySystem
open scoped ContDiff ComplexConjugate Interval

variable {L : ℝ} {K : ℕ}

/-- Only squares remain without the base flow. -/
theorem modePos_dir {ν a : ℝ} {m : ℤ} (hν : 0 ≤ ν) : ModePos ν (fun _ => 0) (fun _ => 0) (fun _ => 0) a m := by
  intro U V W D _ hD h
  have h0 : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ D r := fun r hr => by
    refine nonneg_of_mul_nonneg_right ?_ hr.1
    rw [h r hr, radForm]
    simp only [zero_mul, sub_zero, mul_zero, add_zero]
    positivity
  refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr => h0 r hr

/-- The hypotheses for the fields: five scalar bounds, the single modes, and the modes with a weight. -/
structure WaveCert (W : Waves L K) (ν₁ ρ r₀ : ℝ) (Rx Rp : ℝ → ℝ) (Bs : Fin 5 → ℝ → ℝ) : Prop where
  contx : Continuous Rx
  contp : Continuous Rp
  pos : 0 < r₀
  bound : ∀ r ∈ Icc (0 : ℝ) 1, ∀ i, 0 ≤ Bs i (r ^ 2) ∧ ρ * (2 * ∑ k, W.N k * mod5 (W.a k) (W.gp k) (W.gm k) (W.gx k) r i ^ 2) ≤ Bs i (r ^ 2) ^ 2
  sumx : ∀ s, Rx s = Bs 0 s + 1 / 2 * (Bs 1 s + Bs 2 s) + r₀
  sump : ∀ s, Rp s = 1 / 2 * (Bs 0 s + Bs 1 s + Bs 2 s + Bs 3 s + Bs 4 s) + r₀
  rest : ∀ n : ℤ × ℤ, (∀ k, n ≠ W.n k ∧ n ≠ -W.n k) → ModePos ν₁ (fun r => -2 * r) (fun r => Rx (r ^ 2)) (fun r => Rp (r ^ 2)) (2 * Real.pi * n.1 / L) n.2
  weight : ∀ k, ModePosW ν₁ (fun r => -2 * r) (fun r => Rx (r ^ 2)) (fun r => Rp (r ^ 2)) (W.a k) (zU (W.gx k)) (zV (W.gm k)) (zP (W.gp k) (W.gm k))
    (lU ν₁ 1 (W.a k) (W.gx k)) (lV ν₁ 1 (W.a k) (W.gm k) (W.gx k)) (lP ν₁ 1 (W.a k) (W.gp k) (W.gm k) (W.gx k))
  weight' : ∀ k, ModePosW 1 (fun _ => 0) (fun _ => 0) (fun _ => 0) (W.a k) (zU (W.gx k)) (zV (W.gm k)) (zP (W.gp k) (W.gm k))
    (lU 1 0 (W.a k) (W.gx k)) (lV 1 0 (W.a k) (W.gm k) (W.gx k)) (lP 1 0 (W.a k) (W.gp k) (W.gm k) (W.gx k))

variable (hL : 0 < L) (W : Waves L K) {φ ψ : Fin K → spaceV (.pipe L)} (hφ : ∀ k, φ k ∈ (sysP hL).test) (hψ : ∀ k, ψ k ∈ (sysP hL).test)
  (rφ : ∀ k, Rep (φ k) (W.φ k)) (rψ : ∀ k, Rep (ψ k) (W.ψ k))

/-- The modified energy without the square of the norm, and the form for the ball. -/
noncomputable def formQ : (sysP hL).TestForm := pairForm (fun _ => 2 / (Real.pi * L)) φ ψ hφ hψ
noncomputable def formB : (sysP hL).TestForm := pairForm (fun k => 2 / (W.N k * (Real.pi * L) ^ 2)) φ ψ hφ hψ

theorem norm_emb_tm {v : spaceV (.pipe L)} {u : Point → Vec} (hu : ContDiff ℝ ∞ u) (hv : Rep v u) :
    ‖(sysP hL).emb v‖ ^ 2 = 2 * Real.pi * L * tm L fun p => cu u 0 p ^ 2 + (cu u 1 p ^ 2 + cu u 2 p ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_tm hL hu.continuous hu.continuous hv hv]
  congr 2; funext p; rw [Fin.sum_univ_three]; ring

include rφ rψ

/-- **Bessel's inequality.** -/
theorem formB_le (h : spaceH (.pipe L)) : (formB hL W hφ hψ).val h ≤ ‖h‖ ^ 2 / (Real.pi * L) := by
  have hπ : 0 < Real.pi * L := mul_pos Real.pi_pos hL
  have cont : Continuous fun h => (formB hL W hφ hψ).val h := by
    have e : (fun h => (formB hL W hφ hψ).val h) = fun h => ∑ k, 2 / (W.N k * (Real.pi * L) ^ 2) * (inner ℝ h ((sysP hL).emb (φ k)) ^ 2 + inner ℝ h ((sysP hL).emb (ψ k)) ^ 2) :=
      funext fun h => pairForm_val _ _ _ _ _ h
    rw [e]; fun_prop
  have hV : ∀ v : spaceV (.pipe L), (formB hL W hφ hψ).val ((sysP hL).emb v) ≤ ‖(sysP hL).emb v‖ ^ 2 / (Real.pi * L) := by
    refine V_induction (isClosed_le (cont.comp (sysP hL).emb.continuous) (((sysP hL).emb.continuous.norm.pow 2).div_const _)) fun v hv => ?_
    obtain ⟨u, hu, w⟩ := rep_of_test hv
    have b := W.bessel hL hu
    rw [norm_emb_tm hL hu.smooth w, formB, pairForm_val]
    have e : ∀ k, 2 / (W.N k * (Real.pi * L) ^ 2) * (inner ℝ ((sysP hL).emb v) ((sysP hL).emb (φ k)) ^ 2 + inner ℝ ((sysP hL).emb v) ((sysP hL).emb (ψ k)) ^ 2) =
        2 * (‖W.Z k u‖ ^ 2 / W.N k) := fun k => by
      have hN := (W.pos k).ne'
      rw [Waves.inner_φ hL hu w (rφ k), Waves.inner_ψ hL hu w (rψ k), ← normSq_eq_norm_sq, normSq_apply]
      field_simp
    simp only [e]
    rw [← Finset.mul_sum]
    refine b.trans (le_of_eq ?_)
    field_simp
  exact (sysP hL).emb_dense.induction_on (p := fun h => (formB hL W hφ hψ).val h ≤ ‖h‖ ^ 2 / (Real.pi * L)) h (isClosed_le cont ((continuous_norm.pow 2).div_const _)) hV

variable {W} {ν₁ ρ r₀ : ℝ} {Rx Rp : ℝ → ℝ} {Bs : Fin 5 → ℝ → ℝ} (C : WaveCert W ν₁ ρ r₀ Rx Rp Bs)
include C

/-- The nonlinear term inside the ball. -/
theorem cubic_le (h : spaceH (.pipe L)) (hB : (formB hL W hφ hψ).val h ≤ ρ) :
    (formQ hL hφ hψ).cubic h ≤ 2 * wsq L Rx Rp h - 2 * r₀ * ‖h‖ ^ 2 := by
  have hπ : 0 < Real.pi * L := mul_pos Real.pi_pos hL
  set z : Fin K → ℂ := fun k => ⟨inner ℝ h ((sysP hL).emb (φ k)) / (Real.pi * L), -(inner ℝ h ((sysP hL).emb (ψ k)) / (Real.pi * L))⟩ with hz
  have zsum : 2 * ∑ k, ‖z k‖ ^ 2 / W.N k ≤ ρ := by
    refine le_trans (le_of_eq ?_) hB
    rw [formB, pairForm_val, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hN := (W.pos k).ne'
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [hz]; field_simp
  have s1 : ∀ k, ContDiff ℝ ∞ (W.φ k) := fun k => (W.prof₀ k).contDiff_waveF (W.s k)
  have s2 : ∀ k, ContDiff ℝ ∞ (W.ψ k) := fun k => (W.prof' k).contDiff_waveF (W.s k)
  have i1 : ∀ k, Integrable (fun p => ShearFlow.convectionDensity (W.φ k) ((h : L2Vec (.pipe L)) p) p) (Domain.pipe L).boxMeasure := fun k =>
    integrable_convectionDensity_of_smooth (D := .pipe L) trivial (s1 k) _
  have i2 : ∀ k, Integrable (fun p => ShearFlow.convectionDensity (W.ψ k) ((h : L2Vec (.pipe L)) p) p) (Domain.pipe L).boxMeasure := fun k =>
    integrable_convectionDensity_of_smooth (D := .pipe L) trivial (s2 k) _
  have i3 : ∀ k, Integrable (fun p => (z k).re * ShearFlow.convectionDensity (W.φ k) ((h : L2Vec (.pipe L)) p) p - (z k).im * ShearFlow.convectionDensity (W.ψ k) ((h : L2Vec (.pipe L)) p) p)
      (Domain.pipe L).boxMeasure := fun k => ((i1 k).const_mul _).sub ((i2 k).const_mul _)
  have e1 : (formQ hL hφ hψ).cubic h = 2 * ∫ p, 2 * ∑ k, ((z k).re * ShearFlow.convectionDensity (W.φ k) ((h : L2Vec (.pipe L)) p) p -
      (z k).im * ShearFlow.convectionDensity (W.ψ k) ((h : L2Vec (.pipe L)) p) p) ∂(Domain.pipe L).boxMeasure := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ => i3 k, formQ, pairForm_cubic, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_sub ((i1 k).const_mul _) ((i2 k).const_mul _), integral_const_mul, integral_const_mul, sys_convP hL (rφ k), sys_convP hL (rψ k)]
    simp only [hz, convection]; field_simp; ring
  have e2 : wsq L Rx Rp h - r₀ * ‖(h : L2Vec (.pipe L))‖ ^ 2 = ∫ p, ((Rx (ds p) - r₀) * (h : L2Vec (.pipe L)) p 0 ^ 2 +
      (Rp (ds p) - r₀) * ((h : L2Vec (.pipe L)) p 1 ^ 2 + (h : L2Vec (.pipe L)) p 2 ^ 2)) ∂(Domain.pipe L).boxMeasure := by
    rw [← wsq_one, wsq, wsq, ← integral_sub (integrable_wsq L C.contx C.contp _) (integrable_wsq L continuous_const continuous_const _)]
    exact integral_congr_ae (Eventually.of_forall fun p => by ring_nf)
  have e3 : ∫ p, 2 * ∑ k, ((z k).re * ShearFlow.convectionDensity (W.φ k) ((h : L2Vec (.pipe L)) p) p -
      (z k).im * ShearFlow.convectionDensity (W.ψ k) ((h : L2Vec (.pipe L)) p) p) ∂(Domain.pipe L).boxMeasure ≤ wsq L Rx Rp h - r₀ * ‖(h : L2Vec (.pipe L))‖ ^ 2 := by
    rw [e2]
    refine integral_mono_ae ((integrable_finsetSum _ fun k _ => i3 k).const_mul 2)
      (integrable_wsq L (C.contx.sub continuous_const) (C.contp.sub continuous_const) (h : L2Vec (.pipe L))) ?_
    filter_upwards [(Domain.pipe L).ae_mem_cell] with p hp
    obtain ⟨x, r, ϑ, rfl, h0, h1⟩ := exists_tube_dist p (le_of_lt hp.2)
    have b := sum_convection_le (fun k => W.prof₀ k) (fun k => W.s_eq k) W.pos zsum h0 (B := fun i => Bs i (r ^ 2)) (fun i => (C.bound r ⟨h0, h1⟩ i).1)
      (fun i => (C.bound r ⟨h0, h1⟩ i).2) ((h : L2Vec (.pipe L)) (tube (x, r, ϑ))) x ϑ
    have f1 := frame_norm ϑ fun j => (h : L2Vec (.pipe L)) (tube (x, r, ϑ)) j
    have f2 : frame ϑ (fun j => (h : L2Vec (.pipe L)) (tube (x, r, ϑ)) j) 0 = (h : L2Vec (.pipe L)) (tube (x, r, ϑ)) 0 := rfl
    refine b.trans (le_of_eq ?_)
    rw [f2] at f1
    have f3 : frame ϑ (fun j => (h : L2Vec (.pipe L)) (tube (x, r, ϑ)) j) 1 ^ 2 + frame ϑ (fun j => (h : L2Vec (.pipe L)) (tube (x, r, ϑ)) j) 2 ^ 2 =
      (h : L2Vec (.pipe L)) (tube (x, r, ϑ)) 1 ^ 2 + (h : L2Vec (.pipe L)) (tube (x, r, ϑ)) 2 ^ 2 := by linarith
    change _ * frame ϑ (fun j => (h : L2Vec (.pipe L)) (tube (x, r, ϑ)) j) 0 ^ 2 + _ * (frame ϑ (fun j => (h : L2Vec (.pipe L)) (tube (x, r, ϑ)) j) 1 ^ 2 +
      frame ϑ (fun j => (h : L2Vec (.pipe L)) (tube (x, r, ϑ)) j) 2 ^ 2) = (Rx (ds (tube (x, r, ϑ))) - r₀) * _ + (Rp (ds (tube (x, r, ϑ))) - r₀) * _
    rw [f3, f2, ds_tube, C.sumx, C.sump]; ring
  rw [e1]
  have : ‖h‖ = ‖(h : L2Vec (.pipe L))‖ := rfl
  rw [this]; linarith

/-- The linear part of the decrease. -/
theorem linear_le {ν : ℝ} (hν : ν₁ ≤ ν) (v : spaceV (.pipe L)) :
    -2 * (sysP hL).energy ν v + (formQ hL hφ hψ).rate ν v + 2 * wsq L Rx Rp ((sysP hL).emb v : spaceH (.pipe L)) ≤ 0 := by
  have hπ : 0 < Real.pi * L := mul_pos Real.pi_pos hL
  have c1 : Continuous fun v => (sysP hL).energy ν v :=
    (continuous_const.mul ((sysP hL).dir.continuous.clm_apply continuous_id)).add ((sysP hL).prod.continuous.clm_apply continuous_id)
  have cl : ∀ φ, Continuous fun v => (sysP hL).lin ν v φ := fun φ =>
    ((continuous_const.mul ((sysP hL).dir.continuous.clm_apply continuous_const)).sub ((sysP hL).prod.continuous.clm_apply continuous_const)).add
      ((sysP hL).skw.continuous.clm_apply continuous_const)
  have ci : ∀ φ, Continuous fun v => inner ℝ ((sysP hL).emb v) ((sysP hL).emb φ) := fun φ => ((sysP hL).emb.continuous).inner continuous_const
  have c2 : Continuous fun v => (formQ hL hφ hψ).rate ν v := by
    have e : (fun v => (formQ hL hφ hψ).rate ν v) = _ := funext fun v => pairForm_rate _ _ _ _ _ ν v
    rw [e]
    exact continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_const.mul (((ci _).mul (cl _)).add ((ci _).mul (cl _))))
  have c3 : Continuous fun v => wsq L Rx Rp ((sysP hL).emb v : spaceH (.pipe L)) := (continuous_wsq L C.contx C.contp).comp (continuous_subtype_val.comp (sysP hL).emb.continuous)
  refine V_induction (p := fun v => -2 * (sysP hL).energy ν v + (formQ hL hφ hψ).rate ν v + 2 * wsq L Rx Rp ((sysP hL).emb v : spaceH (.pipe L)) ≤ 0)
    (isClosed_le (((continuous_const.mul c1).add c2).add (continuous_const.mul c3)) continuous_const) (fun v hv => ?_) v
  obtain ⟨u, hu, w⟩ := rep_of_test hv
  have sq : Continuous fun r : ℝ => r ^ 2 := continuous_pow 2
  have A1 := W.energy_sum hL hu (continuous_const.mul continuous_id) (C.contx.comp sq) (C.contp.comp sq) C.rest C.weight
  have A2 := W.energy_sum hL hu continuous_const continuous_const continuous_const (fun n _ => modePos_dir zero_le_one) C.weight'
  have e1 : (sysP hL).emb v = (⟨(v : Pair (.pipe L)).fst, ((sysP hL).emb v).2⟩ : spaceH (.pipe L)) := rfl
  have ew : wsq L Rx Rp ((sysP hL).emb v : spaceH (.pipe L)) = 2 * Real.pi * L * tm L fun p => Rx (p.2.1 ^ 2) * cu u 0 p ^ 2 + Rp (p.2.1 ^ 2) * (cu u 1 p ^ 2 + cu u 2 p ^ 2) :=
    wsq_tm hL C.contx C.contp hu.smooth w
  have er : (formQ hL hφ hψ).rate ν v = -(4 * (Real.pi * L)) * ((∑ k, (conj (W.Z k u) * W.ell ν₁ 1 k u).re) + (ν - ν₁) * ∑ k, (conj (W.Z k u) * W.ell 1 0 k u).re) := by
    rw [formQ, pairForm_rate, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Waves.inner_φ hL hu w (rφ k), Waves.inner_ψ hL hu w (rψ k), Waves.lin_φ hL hu w (rφ k), Waves.lin_ψ hL hu w (rψ k), W.ell_add hL hu ν₁ ν k]
    simp only [mul_re, mul_im, add_re, add_im, conj_re, conj_im, ofReal_re, ofReal_im]
    field_simp; ring
  have cq : Continuous fun p => ∑ j, ∑ i, cg u j i p ^ 2 := continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ((contDiff_cg hu j i).continuous).pow 2
  have k1 : Continuous fun p : Point => p.2.1 := by fun_prop
  have cc := fun i => (contDiff_cu hu i).continuous
  have cS : Continuous fun p : Point => Rx (p.2.1 ^ 2) * cu u 0 p ^ 2 + Rp (p.2.1 ^ 2) * (cu u 1 p ^ 2 + cu u 2 p ^ 2) :=
    ((C.contx.comp (k1.pow 2)).mul ((cc 0).pow 2)).add ((C.contp.comp (k1.pow 2)).mul (((cc 1).pow 2).add ((cc 2).pow 2)))
  have cE : Continuous fun p : Point => ν₁ * (∑ j, ∑ i, cg u j i p ^ 2) + -2 * p.2.1 * (cu u 0 p * cu u 1 p) :=
    (continuous_const.mul cq).add ((continuous_const.mul k1).mul ((cc 0).mul (cc 1)))
  have cν : Continuous fun p : Point => (ν - ν₁) * (∑ j, ∑ i, cg u j i p ^ 2) := continuous_const.mul cq
  -- the energies as mean values
  have t1 : (tm L fun p => ν₁ * ∑ j, ∑ i, cg u j i p ^ 2 + (-2 * p.2.1 * (cu u 0 p * cu u 1 p) - Rx (p.2.1 ^ 2) * cu u 0 p ^ 2 - Rp (p.2.1 ^ 2) * (cu u 1 p ^ 2 + cu u 2 p ^ 2))) =
      (tm L fun p => ν₁ * (∑ j, ∑ i, cg u j i p ^ 2) + -2 * p.2.1 * (cu u 0 p * cu u 1 p)) -
        tm L fun p => Rx (p.2.1 ^ 2) * cu u 0 p ^ 2 + Rp (p.2.1 ^ 2) * (cu u 1 p ^ 2 + cu u 2 p ^ 2) := by
    rw [← tm_sub cE cS]; congr 1; funext p; ring
  have t2 : (tm L fun p => 1 * ∑ j, ∑ i, cg u j i p ^ 2 + (0 * (cu u 0 p * cu u 1 p) - 0 * cu u 0 p ^ 2 - 0 * (cu u 1 p ^ 2 + cu u 2 p ^ 2))) = tm L fun p => ∑ j, ∑ i, cg u j i p ^ 2 := by
    congr 1; funext p; ring
  have t3 : (sysP hL).energy ν v = 2 * Real.pi * L * ((tm L fun p => ν₁ * (∑ j, ∑ i, cg u j i p ^ 2) + -2 * p.2.1 * (cu u 0 p * cu u 1 p)) +
      (ν - ν₁) * tm L fun p => ∑ j, ∑ i, cg u j i p ^ 2) := by
    rw [energy_tm hL ν hu.smooth w, ← tm_const_mul (ν - ν₁), ← tm_add cE cν]; congr 2; funext p; ring
  change 0 ≤ (tm L fun p => ν₁ * ∑ j, ∑ i, cg u j i p ^ 2 + (-2 * p.2.1 * (cu u 0 p * cu u 1 p) - Rx (p.2.1 ^ 2) * cu u 0 p ^ 2 - Rp (p.2.1 ^ 2) * (cu u 1 p ^ 2 + cu u 2 p ^ 2))) +
    ∑ k, (conj (W.Z k u) * W.ell ν₁ 1 k u).re at A1
  change 0 ≤ (tm L fun p => 1 * ∑ j, ∑ i, cg u j i p ^ 2 + (0 * (cu u 0 p * cu u 1 p) - 0 * cu u 0 p ^ 2 - 0 * (cu u 1 p ^ 2 + cu u 2 p ^ 2))) +
    ∑ k, (conj (W.Z k u) * W.ell 1 0 k u).re at A2
  rw [t1] at A1
  rw [t2] at A2
  have A3 := mul_nonneg (sub_nonneg.2 hν) A2
  have A4 := mul_nonneg hπ.le (add_nonneg A1 A3)
  rw [ew, er, t3]
  linarith

/-- **The decrease of the modified energy.** -/
theorem decrease {ν : ℝ} (hν : ν₁ ≤ ν) (v : spaceV (.pipe L)) (hB : (formB hL W hφ hψ).val ((sysP hL).emb v) ≤ ρ) :
    -2 * (sysP hL).energy ν v + (formQ hL hφ hψ).rate ν v + (formQ hL hφ hψ).cubic ((sysP hL).emb v) ≤ -(2 * r₀) * ‖(sysP hL).emb v‖ ^ 2 := by
  have h1 := linear_le hL hφ hψ rφ rψ C hν v
  have h2 := cubic_le hL hφ hψ rφ rψ C ((sysP hL).emb v) hB
  linarith

end ShearStability.Tube
