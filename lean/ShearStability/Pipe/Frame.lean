-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Decrease

/-!
# The modified energy of pipe flow

The modified energy is the square of the norm plus the squares of the products with the fields of finitely many wavevectors. As long as these products are small, it
decreases.
-/

@[expose] public section

namespace ShearStability

namespace Abstract.EnergySystem

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {E : EnergySystem H V}

/-- The form of finitely many pairs of test fields. -/
def pairForm {K : ℕ} (c : Fin K → ℝ) (φ ψ : Fin K → V) (hφ : ∀ k, φ k ∈ E.test) (hψ : ∀ k, ψ k ∈ E.test) : E.TestForm :=
  ⟨K + K, Fin.append c c, Fin.append φ ψ, fun i => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]; exact hφ k
    · rw [Fin.append_right]; exact hψ k⟩

variable {K : ℕ} (c : Fin K → ℝ) (φ ψ : Fin K → V) (hφ : ∀ k, φ k ∈ E.test) (hψ : ∀ k, ψ k ∈ E.test)

theorem pairForm_val (h : H) : (pairForm c φ ψ hφ hψ).val h = ∑ k, c k * (inner ℝ h (E.emb (φ k)) ^ 2 + inner ℝ h (E.emb (ψ k)) ^ 2) := by
  change ∑ i : Fin (K + K), Fin.append c c i * inner ℝ h (E.emb (Fin.append φ ψ i)) ^ 2 = _
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [Fin.append_left, Fin.append_left, Fin.append_right, Fin.append_right]; ring

theorem pairForm_rate (ν : ℝ) (v : V) : (pairForm c φ ψ hφ hψ).rate ν v =
    2 * ∑ k, c k * (inner ℝ (E.emb v) (E.emb (φ k)) * E.lin ν v (φ k) + inner ℝ (E.emb v) (E.emb (ψ k)) * E.lin ν v (ψ k)) := by
  change 2 * ∑ i : Fin (K + K), Fin.append c c i * inner ℝ (E.emb v) (E.emb (Fin.append φ ψ i)) * E.lin ν v (Fin.append φ ψ i) = _
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [Fin.append_left, Fin.append_left, Fin.append_right, Fin.append_right]; ring

theorem pairForm_cubic (h : H) : (pairForm c φ ψ hφ hψ).cubic h =
    2 * ∑ k, c k * (inner ℝ h (E.emb (φ k)) * E.conv (φ k) h + inner ℝ h (E.emb (ψ k)) * E.conv (ψ k) h) := by
  change 2 * ∑ i : Fin (K + K), Fin.append c c i * inner ℝ h (E.emb (Fin.append φ ψ i)) * E.conv (Fin.append φ ψ i) h = _
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [Fin.append_left, Fin.append_left, Fin.append_right, Fin.append_right]; ring

end Abstract.EnergySystem

namespace Tube

open MeasureTheory Set Filter Topology Pipe Fourier Cert Complex Abstract.EnergySystem
open scoped ContDiff ComplexConjugate Interval

variable {L : ℝ} {K : ℕ}

namespace Waves

variable (W : Waves L K)

theorem prof₀ (k : Fin K) : IsProfile (W.a k) (W.gp k) (W.gm k) (W.gx k) := W.prof k
theorem unit₀ (k : Fin K) : (((W.n k).2 : ℤ) : ℝ) = W.s k := rfl
theorem prof' (k : Fin K) : IsProfile (W.a k) (fun s => -I * W.gp k s) (fun s => -I * W.gm k s) fun s => -I * W.gx k s := (W.prof k).const_mul (-I)

theorem exists_fields (hL : 0 < L) : ∃ φ ψ : Fin K → spaceV (.pipe L), (∀ k, φ k ∈ (sysP hL).test) ∧ (∀ k, ψ k ∈ (sysP hL).test) ∧ (∀ k, Rep (φ k) (W.φ k)) ∧
    ∀ k, Rep (ψ k) (W.ψ k) := by
  have h1 : ∀ k, NearWallField (.pipe L) (W.φ k) := fun k => (W.prof k).nearWallField hL (W.s_eq k) rfl (W.wall k).1 (W.wall k).2.1 (W.wall k).2.2
  have h2 : ∀ k, NearWallField (.pipe L) (W.ψ k) := fun k =>
    (W.prof' k).nearWallField hL (W.s_eq k) rfl (by simp [(W.wall k).1]) (by simp [(W.wall k).2.1]) (by simp [(W.wall k).2.2])
  choose φ a1 a2 using fun k => exists_rep_near hL (h1 k)
  choose ψ b1 b2 using fun k => exists_rep_near hL (h2 k)
  exact ⟨φ, ψ, a1, b1, a2, b2⟩

theorem deriv_mul_I (g : ℝ → ℂ) : deriv (fun s => -I * g s) = fun s => -I * deriv g s := by funext s; exact deriv_const_mul_field _

variable {W} {u : Point → Vec}

theorem fn_mul_I (k : Fin K) {Zu Zv Zp Yu Yv Yp : ℝ → ℂ} (h1 : ∀ r, Yu r = -I * Zu r) (h2 : ∀ r, Yv r = -I * Zv r) (h3 : ∀ r, Yp r = -I * Zp r) :
    W.fn k Yu Yv Yp u = I * W.fn k Zu Zv Zp u := by
  rw [fn, fn, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [pairing, h1, h2, h3, map_mul, map_neg, conj_I]; ring

variable (hL : 0 < L) {v : spaceV (.pipe L)} (hu : IsTestField (.pipe L) u) (hv : Rep v u) {φ ψ : spaceV (.pipe L)} {k : Fin K}
include hu hv

theorem inner_φ (hφ : Rep φ (W.φ k)) : inner ℝ ((sysP hL).emb v) ((sysP hL).emb φ) = Real.pi * L * (W.Z k u).re := by
  rw [inner_tm hL hu.smooth.continuous ((W.prof₀ k).contDiff_waveF (W.s k)).continuous hv hφ, tm,
    mean_product (a := W.a k) (σ := W.s k) hL hu (W.n k) (W.unit₀ k) (W.s_eq k) rfl (W.prof₀ k)]
  change 2 * Real.pi * L * (1 / 2 * (W.Z k u).re) = _; ring

theorem inner_ψ (hψ : Rep ψ (W.ψ k)) : inner ℝ ((sysP hL).emb v) ((sysP hL).emb ψ) = -(Real.pi * L * (W.Z k u).im) := by
  rw [inner_tm hL hu.smooth.continuous ((W.prof' k).contDiff_waveF (W.s k)).continuous hv hψ, tm,
    mean_product (a := W.a k) (σ := W.s k) hL hu (W.n k) (W.unit₀ k) (W.s_eq k) rfl (W.prof' k)]
  change 2 * Real.pi * L * (1 / 2 * (W.fn k _ _ _ u).re) = _
  rw [fn_mul_I (W := W) (u := u) k (Zu := zU (W.gx k)) (Zv := zV (W.gm k)) (Zp := zP (W.gp k) (W.gm k)) (fun r => by simp only [zU]; ring) (fun r => by simp only [zV]; ring)
    fun r => by simp only [zP]; ring]
  rw [I_mul_re]; change 2 * Real.pi * L * (1 / 2 * -(W.Z k u).im) = _; ring

theorem lin_φ (hφ : Rep φ (W.φ k)) (ν : ℝ) : (sysP hL).lin ν v φ = -(Real.pi * L * (W.ell ν 1 k u).re) := by
  have h := mean_lin (a := W.a k) (σ := W.s k) hL hu (W.n k) (W.unit₀ k) (W.s_eq k) rfl (W.prof₀ k) ν 1
  simp only [one_mul] at h
  rw [lin_tm hL ν hu.smooth ((W.prof₀ k).contDiff_waveF (W.s k)) hv hφ, tm]
  change 2 * Real.pi * L * _ = _
  refine (congrArg (2 * Real.pi * L * ·) h).trans ?_
  change 2 * Real.pi * L * (-(1 / 2) * (W.ell ν 1 k u).re) = _; ring

theorem lin_ψ (hψ : Rep ψ (W.ψ k)) (ν : ℝ) : (sysP hL).lin ν v ψ = Real.pi * L * (W.ell ν 1 k u).im := by
  have h := mean_lin (a := W.a k) (σ := W.s k) hL hu (W.n k) (W.unit₀ k) (W.s_eq k) rfl (W.prof' k) ν 1
  simp only [one_mul] at h
  rw [lin_tm hL ν hu.smooth ((W.prof' k).contDiff_waveF (W.s k)) hv hψ, tm]
  change 2 * Real.pi * L * _ = _
  refine (congrArg (2 * Real.pi * L * ·) h).trans ?_
  change 2 * Real.pi * L * (-(1 / 2) * (W.fn k _ _ _ u).re) = _
  rw [fn_mul_I (W := W) (u := u) k (Zu := lU ν 1 (W.a k) (W.gx k)) (Zv := lV ν 1 (W.a k) (W.gm k) (W.gx k)) (Zp := lP ν 1 (W.a k) (W.gp k) (W.gm k) (W.gx k))
    (fun r => by simp only [lU, deriv_mul_I]; ring) (fun r => by simp only [lV, lM, deriv_mul_I]; ring) fun r => by simp only [lP, lM, lQ, deriv_mul_I]; ring]
  rw [I_mul_re]; change 2 * Real.pi * L * (-(1 / 2) * -(W.ell ν 1 k u).im) = _; ring

end Waves

/-! ## The weighted square -/

/-- The integral of the squares of the components with weights that depend on the distance from the axis. -/
noncomputable def wsq (L : ℝ) (Rx Rp : ℝ → ℝ) (f : L2Vec (.pipe L)) : ℝ := ∫ p, (Rx (ds p) * f p 0 ^ 2 + Rp (ds p) * (f p 1 ^ 2 + f p 2 ^ 2)) ∂(Domain.pipe L).boxMeasure

theorem isBilinearDensity_wsq (L : ℝ) {Rx Rp : ℝ → ℝ} (hx : Continuous Rx) (hp : Continuous Rp) :
    ∃ C, 0 ≤ C ∧ IsBilinearDensity (Domain.pipe L).boxMeasure (fun p (e f : Vec) => Rx (ds p) * (e 0 * f 0) + Rp (ds p) * (e 1 * f 1 + e 2 * f 2)) C := by
  obtain ⟨C₁, h1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hx.continuousOn
  obtain ⟨C₂, h2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hp.continuousOn
  have c1 : 0 ≤ C₁ := (norm_nonneg _).trans (h1 0 (by simp))
  have c2 : 0 ≤ C₂ := (norm_nonneg _).trans (h2 0 (by simp))
  have cd : Continuous ds := contDiff_ds.continuous
  refine ⟨C₁ + 2 * C₂, by positivity, ⟨fun p e e' f => ?_, fun p c e f => ?_, fun p e f f' => ?_, fun p c e f => ?_, ?_, fun f g => ?_⟩⟩
  · simp only [PiLp.add_apply]; ring
  · simp only [PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [PiLp.add_apply]; ring
  · simp only [PiLp.smul_apply, smul_eq_mul]; ring
  · filter_upwards [(Domain.pipe L).ae_mem_cell] with p hp e f
    have hs : ds p ∈ Icc (0 : ℝ) 1 := ⟨by unfold ds; positivity, le_of_lt hp.2⟩
    have k : ∀ i j : Fin 3, |e i * f j| ≤ ‖e‖ * ‖f‖ := fun i j => by
      rw [abs_mul]; exact mul_le_mul (abs_component_le e i) (abs_component_le f j) (abs_nonneg _) (norm_nonneg _)
    have k1 := h1 _ hs
    have k2 := h2 _ hs
    rw [Real.norm_eq_abs] at k1 k2
    calc _ ≤ |Rx (ds p)| * |e 0 * f 0| + |Rp (ds p)| * (|e 1 * f 1| + |e 2 * f 2|) := by
          refine (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ ≤ C₁ * (‖e‖ * ‖f‖) + C₂ * (‖e‖ * ‖f‖ + ‖e‖ * ‖f‖) := add_le_add (mul_le_mul k1 (k 0 0) (abs_nonneg _) c1)
          (mul_le_mul k2 (add_le_add (k 1 1) (k 2 2)) (by positivity) c2)
      _ = _ := by ring
  · have m : ∀ (h : L2Vec (.pipe L)) i, AEStronglyMeasurable (fun p => h p i) (Domain.pipe L).boxMeasure := fun h i => aestronglyMeasurable_component h i
    exact ((hx.comp cd).aestronglyMeasurable.mul ((m f 0).mul (m g 0))).add ((hp.comp cd).aestronglyMeasurable.mul (((m f 1).mul (m g 1)).add ((m f 2).mul (m g 2))))

theorem continuous_wsq (L : ℝ) {Rx Rp : ℝ → ℝ} (hx : Continuous Rx) (hp : Continuous Rp) : Continuous (wsq L Rx Rp) := by
  obtain ⟨C, hC, hb⟩ := isBilinearDensity_wsq L hx hp
  obtain ⟨B, hB⟩ := hb.exists_form hC
  have e : wsq L Rx Rp = fun f => B f f := by
    funext f; rw [hB, wsq]
    exact integral_congr_ae (Eventually.of_forall fun p => by change _ = Rx (ds p) * (f p 0 * f p 0) + Rp (ds p) * (f p 1 * f p 1 + f p 2 * f p 2); ring)
  rw [e]; exact B.continuous.clm_apply continuous_id

theorem integrable_wsq (L : ℝ) {Rx Rp : ℝ → ℝ} (hx : Continuous Rx) (hp : Continuous Rp) (f : L2Vec (.pipe L)) :
    Integrable (fun p => Rx (ds p) * f p 0 ^ 2 + Rp (ds p) * (f p 1 ^ 2 + f p 2 ^ 2)) (Domain.pipe L).boxMeasure := by
  obtain ⟨C, hC, hb⟩ := isBilinearDensity_wsq L hx hp
  exact (hb.integrable f f).congr (Eventually.of_forall fun p => by change Rx (ds p) * (f p 0 * f p 0) + Rp (ds p) * (f p 1 * f p 1 + f p 2 * f p 2) = _; ring)

theorem wsq_one (f : L2Vec (.pipe L)) (c : ℝ) : wsq L (fun _ => c) (fun _ => c) f = c * ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec_eq (φ := f) (ψ := f) (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl), wsq, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p => by ring_nf)

/-- The weighted square of a test field. -/
theorem wsq_tm (hL : 0 < L) {Rx Rp : ℝ → ℝ} (hx : Continuous Rx) (hp : Continuous Rp) {v : spaceV (.pipe L)} {u : Point → Vec} (su : ContDiff ℝ ∞ u) (hv : Rep v u) :
    wsq L Rx Rp (v : Pair (.pipe L)).fst = 2 * Real.pi * L * tm L fun p => Rx (p.2.1 ^ 2) * cu u 0 p ^ 2 + Rp (p.2.1 ^ 2) * (cu u 1 p ^ 2 + cu u 2 p ^ 2) := by
  have c0 : ∀ i, Continuous fun p => u p i := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp su.continuous
  have cd : Continuous ds := contDiff_ds.continuous
  have h : wsq L Rx Rp (v : Pair (.pipe L)).fst = ∫ p, (Rx (ds p) * u p 0 ^ 2 + Rp (ds p) * (u p 1 ^ 2 + u p 2 ^ 2)) ∂(Domain.pipe L).boxMeasure :=
    integral_congr_ae (hv.fst.mono fun p h => by simp only [h])
  rw [h]
  refine integral_tube' hL (((hx.comp cd).mul ((c0 0).pow 2)).add ((hp.comp cd).mul (((c0 1).pow 2).add ((c0 2).pow 2)))) fun p => ?_
  have h1 := norm_sq_cu u p
  have h2 : ‖u (tube p)‖ ^ 2 = u (tube p) 0 ^ 2 + u (tube p) 1 ^ 2 + u (tube p) 2 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h3 : cu u 0 p = u (tube p) 0 := rfl
  have h4 : ds (tube p) = p.2.1 ^ 2 := ds_tube p.1 p.2.1 p.2.2
  rw [h3] at h1 ⊢
  rw [h4, show cu u 1 p ^ 2 + cu u 2 p ^ 2 = u (tube p) 1 ^ 2 + u (tube p) 2 ^ 2 by linarith]

end Tube

end ShearStability
