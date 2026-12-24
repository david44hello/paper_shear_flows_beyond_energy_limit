-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Fields

/-!
# The nonlinear term with fields of one wavevector

The nonlinear term of a field with one wavevector is at every point the real part of a quadratic form in the components of the flow in the turning frame. Its size is
bounded by five moduli. For several fields the weights are bounded together, by the inequality of Cauchy and Schwarz.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Filter Topology Pipe Fourier Cert Complex
open scoped ContDiff ComplexConjugate

variable {a σ : ℝ} {gp gm gx : ℝ → ℂ}

/-- The quadratic form of the nonlinear term. -/
noncomputable def quadC (a σ : ℝ) (gp gm gx : ℝ → ℂ) (r : ℝ) (e : Fin 3 → ℝ) : ℂ := ∑ j, ∑ i, wg a σ gp gm gx r j i * (e j * e i : ℝ)

/-- The five moduli. -/
noncomputable def mod5 (a : ℝ) (gp gm gx : ℝ → ℂ) (r : ℝ) : Fin 5 → ℝ :=
  ![|a| * r * ‖gx (r ^ 2)‖, r ^ 2 / 2 * ‖2 * deriv gx (r ^ 2) + a * gp (r ^ 2)‖, 1 / 2 * ‖2 * gx (r ^ 2) + 2 * r ^ 2 * deriv gx (r ^ 2) + a * gm (r ^ 2)‖,
    r ^ 3 * ‖deriv gp (r ^ 2)‖, r * ‖deriv gm (r ^ 2)‖]

theorem frame_inner (ϑ : ℝ) (v w : Fin 3 → ℝ) : ∑ i, frame ϑ v i * frame ϑ w i = ∑ i, v i * w i := by
  have h := Real.sin_sq_add_cos_sq ϑ
  simp only [Fin.sum_univ_three, frame, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (v 1 * w 1 + v 2 * w 2) * h

/-- The nonlinear term in the turning frame. -/
theorem convectionDensity_tube (φ : Point → Vec) (f : Vec) (x r ϑ : ℝ) : ShearFlow.convectionDensity φ f (tube (x, r, ϑ)) =
    ∑ j, ∑ i, frame ϑ f j * frame ϑ f i * cg φ j i (x, r, ϑ) := by
  have h := Real.sin_sq_add_cos_sq ϑ
  have e : ∀ j, ∑ i, frame ϑ f j * frame ϑ f i * cg φ j i (x, r, ϑ) = frame ϑ f j * frame ϑ (fun l => ∑ k, f k * gradient φ (tube (x, r, ϑ)) (l, k)) j := fun j => by
    have e1 : cg φ j 0 (x, r, ϑ) = frame ϑ (fun l => frame ϑ (fun k => gradient φ (tube (x, r, ϑ)) (l, k)) 0) j := rfl
    have e2 : cg φ j 1 (x, r, ϑ) = frame ϑ (fun l => frame ϑ (fun k => gradient φ (tube (x, r, ϑ)) (l, k)) 1) j := rfl
    have e3 : cg φ j 2 (x, r, ϑ) = frame ϑ (fun l => frame ϑ (fun k => gradient φ (tube (x, r, ϑ)) (l, k)) 2) j := rfl
    have e4 : (fun l => ∑ k, f k * gradient φ (tube (x, r, ϑ)) (l, k)) = fun l => ∑ i, frame ϑ f i * frame ϑ (fun k => gradient φ (tube (x, r, ϑ)) (l, k)) i :=
      funext fun l => (frame_inner ϑ _ _).symm
    rw [e4, Fin.sum_univ_three, e1, e2, e3]
    match j with
    | 0 => simp only [frame, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    | 1 => simp only [frame, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    | 2 => simp only [frame, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  simp only [e]
  rw [frame_inner, ShearFlow.convectionDensity]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem IsProfile.convectionDensity_waveF (h : IsProfile a gp gm gx) (hσ : σ = 1 ∨ σ = -1) (f : Vec) (x r ϑ : ℝ) :
    ShearFlow.convectionDensity (waveF a σ gp gm gx) f (tube (x, r, ϑ)) = (quadC a σ gp gm gx r (frame ϑ f) * ew a σ x ϑ).re := by
  rw [convectionDensity_tube, quadC, Finset.sum_mul, re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.cg_waveF hσ, show wg a σ gp gm gx r j i * ((frame ϑ f j * frame ϑ f i : ℝ) : ℂ) * ew a σ x ϑ =
    ((frame ϑ f j * frame ϑ f i : ℝ) : ℂ) * (wg a σ gp gm gx r j i * ew a σ x ϑ) by ring, re_ofReal_mul]

/-- The normal form of the quadratic form. -/
theorem IsProfile.quadC_eq (h : IsProfile a gp gm gx) (hσ : σ = 1 ∨ σ = -1) (r : ℝ) (e : Fin 3 → ℝ) : quadC a σ gp gm gx r e =
    I * a * (I * r * gx (r ^ 2)) * (e 0 ^ 2 - 1 / 2 * (e 1 ^ 2 + e 2 ^ 2)) +
      e 0 * (I * r ^ 2 / 2 * (2 * deriv gx (r ^ 2) + a * gp (r ^ 2)) * (e 1 - I * σ * e 2) +
        I / 2 * (2 * gx (r ^ 2) + 2 * r ^ 2 * deriv gx (r ^ 2) + a * gm (r ^ 2)) * (e 1 + I * σ * e 2)) +
      1 / 2 * (r ^ 3 * deriv gp (r ^ 2) * (e 1 - I * σ * e 2) ^ 2 + r * deriv gm (r ^ 2) * (e 1 + I * σ * e 2) ^ 2) := by
  have hd := h.div (r ^ 2)
  simp only [quadC, Fin.sum_univ_three, wg, wq, wq', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast at hd ⊢
  rcases hσ with rfl | rfl
  · push_cast
    linear_combination (norm := (ring_nf; simp only [I_sq, I_pow_three, I_pow_four]; ring)) (-(r : ℂ) / 2 * (e 1 ^ 2 + e 2 ^ 2)) * hd
  · push_cast
    linear_combination (norm := (ring_nf; simp only [I_sq, I_pow_three, I_pow_four]; ring)) (-(r : ℂ) / 2 * (e 1 ^ 2 + e 2 ^ 2)) * hd

theorem norm_turn (hσ : σ = 1 ∨ σ = -1) (x y : ℝ) : ‖(x : ℂ) - I * σ * y‖ ^ 2 = x ^ 2 + y ^ 2 ∧ ‖(x : ℂ) + I * σ * y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  constructor
  · rw [← normSq_eq_norm_sq, normSq_apply]; simp; linear_combination y ^ 2 * hσ2
  · rw [← normSq_eq_norm_sq, normSq_apply]; simp; linear_combination y ^ 2 * hσ2

/-- **The size of the nonlinear term.** -/
theorem IsProfile.norm_quadC_le (h : IsProfile a gp gm gx) (hσ : σ = 1 ∨ σ = -1) {r : ℝ} (hr : 0 ≤ r) (e : Fin 3 → ℝ) : ‖quadC a σ gp gm gx r e‖ ≤
    mod5 a gp gm gx r 0 * (e 0 ^ 2 + 1 / 2 * (e 1 ^ 2 + e 2 ^ 2)) + (mod5 a gp gm gx r 1 + mod5 a gp gm gx r 2) * (1 / 2 * (e 0 ^ 2 + (e 1 ^ 2 + e 2 ^ 2))) +
      (mod5 a gp gm gx r 3 + mod5 a gp gm gx r 4) * (1 / 2 * (e 1 ^ 2 + e 2 ^ 2)) := by
  obtain ⟨t1, t2⟩ := norm_turn hσ (e 1) (e 2)
  have nn : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ)‖ = x := fun x hx => by rw [norm_real, Real.norm_of_nonneg hx]
  have y1 : ∀ z : ℂ, ‖z‖ ^ 2 = e 1 ^ 2 + e 2 ^ 2 → |e 0| * ‖z‖ ≤ 1 / 2 * (e 0 ^ 2 + (e 1 ^ 2 + e 2 ^ 2)) := fun z hz => by
    nlinarith [sq_nonneg (|e 0| - ‖z‖), sq_abs (e 0)]
  rw [h.quadC_eq hσ]
  have b1 : ‖I * a * (I * r * gx (r ^ 2)) * (e 0 ^ 2 - 1 / 2 * (e 1 ^ 2 + e 2 ^ 2) : ℂ)‖ ≤ mod5 a gp gm gx r 0 * (e 0 ^ 2 + 1 / 2 * (e 1 ^ 2 + e 2 ^ 2)) := by
    have k1 : ‖(e 0 ^ 2 - 1 / 2 * (e 1 ^ 2 + e 2 ^ 2) : ℂ)‖ ≤ e 0 ^ 2 + 1 / 2 * (e 1 ^ 2 + e 2 ^ 2) := by
      rw [show (e 0 ^ 2 - 1 / 2 * (e 1 ^ 2 + e 2 ^ 2) : ℂ) = ((e 0 ^ 2 - 1 / 2 * (e 1 ^ 2 + e 2 ^ 2) : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2)]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_real, nn r hr, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left k1 (by positivity)).trans (le_of_eq ?_)
    simp only [mod5, Matrix.cons_val_zero]; ring
  have b2 : ‖(e 0 : ℂ) * (I * r ^ 2 / 2 * (2 * deriv gx (r ^ 2) + a * gp (r ^ 2)) * (e 1 - I * σ * e 2) +
        I / 2 * (2 * gx (r ^ 2) + 2 * r ^ 2 * deriv gx (r ^ 2) + a * gm (r ^ 2)) * (e 1 + I * σ * e 2))‖ ≤
      (mod5 a gp gm gx r 1 + mod5 a gp gm gx r 2) * (1 / 2 * (e 0 ^ 2 + (e 1 ^ 2 + e 2 ^ 2))) := by
    rw [mul_add]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · have k := y1 _ t1
      calc _ = r ^ 2 / 2 * ‖2 * deriv gx (r ^ 2) + a * gp (r ^ 2)‖ * (|e 0| * ‖(e 1 : ℂ) - I * σ * e 2‖) := by
            rw [norm_mul, norm_mul, norm_mul, norm_div, norm_mul, norm_I, norm_pow, norm_real, nn r hr, Real.norm_eq_abs, RCLike.norm_ofNat]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)
    · have k := y1 _ t2
      calc _ = 1 / 2 * ‖2 * gx (r ^ 2) + 2 * r ^ 2 * deriv gx (r ^ 2) + a * gm (r ^ 2)‖ * (|e 0| * ‖(e 1 : ℂ) + I * σ * e 2‖) := by
            rw [norm_mul, norm_mul, norm_mul, norm_div, norm_I, norm_real, Real.norm_eq_abs, RCLike.norm_ofNat]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)
  have b3 : ‖(1 / 2 : ℂ) * (r ^ 3 * deriv gp (r ^ 2) * (e 1 - I * σ * e 2) ^ 2 + r * deriv gm (r ^ 2) * (e 1 + I * σ * e 2) ^ 2)‖ ≤
      (mod5 a gp gm gx r 3 + mod5 a gp gm gx r 4) * (1 / 2 * (e 1 ^ 2 + e 2 ^ 2)) := by
    have k := norm_add_le ((r : ℂ) ^ 3 * deriv gp (r ^ 2) * (e 1 - I * σ * e 2) ^ 2) (r * deriv gm (r ^ 2) * (e 1 + I * σ * e 2) ^ 2)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, nn r hr, t1, norm_mul, norm_mul, norm_pow, nn r hr, t2] at k
    rw [norm_mul, norm_div, norm_one, RCLike.norm_ofNat]
    simp only [mod5, Matrix.cons_val]
    linarith
  exact (norm_add₃_le).trans (add_le_add (add_le_add b1 b2) b3)

theorem mod5_nonneg {r : ℝ} (hr : 0 ≤ r) (i : Fin 5) : 0 ≤ mod5 a gp gm gx r i := by
  match i with
  | 0 => simp only [mod5, Matrix.cons_val_zero]; positivity
  | 1 => simp only [mod5, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity
  | 2 => simp only [mod5, Matrix.cons_val]; positivity
  | 3 => simp only [mod5, Matrix.cons_val]; positivity
  | 4 => simp only [mod5, Matrix.cons_val]; positivity

theorem IsProfile.const_mul (h : IsProfile a gp gm gx) (c : ℂ) : IsProfile a (fun s => c * gp s) (fun s => c * gm s) fun s => c * gx s where
  smooth_p := contDiff_const.mul h.smooth_p
  smooth_m := contDiff_const.mul h.smooth_m
  smooth_x := contDiff_const.mul h.smooth_x
  div s := by
    rw [deriv_const_mul _ (h.smooth_p.differentiable (by simp) s), deriv_const_mul _ (h.smooth_m.differentiable (by simp) s)]
    linear_combination c * h.div s

theorem wg_const_mul (h : IsProfile a gp gm gx) (c : ℂ) (σ r : ℝ) (j i : Fin 3) :
    wg a σ (fun s => c * gp s) (fun s => c * gm s) (fun s => c * gx s) r j i = c * wg a σ gp gm gx r j i := by
  have d1 := deriv_const_mul c (h.smooth_p.differentiable (by simp) (r ^ 2))
  have d2 := deriv_const_mul c (h.smooth_m.differentiable (by simp) (r ^ 2))
  have d3 := deriv_const_mul c (h.smooth_x.differentiable (by simp) (r ^ 2))
  fin_cases j <;> fin_cases i <;> simp [wg, wq, wq', d1, d2, d3] <;> ring

theorem quadC_const_mul (h : IsProfile a gp gm gx) (c : ℂ) (σ r : ℝ) (e : Fin 3 → ℝ) :
    quadC a σ (fun s => c * gp s) (fun s => c * gm s) (fun s => c * gx s) r e = c * quadC a σ gp gm gx r e := by
  simp only [quadC, wg_const_mul h, Finset.mul_sum, mul_assoc]

/-- The inequality of Cauchy and Schwarz with weights. -/
theorem sum_weight_le {ι : Type*} [Fintype ι] {z m N : ι → ℝ} (hN : ∀ k, 0 < N k) {ρ B : ℝ} (hB : 0 ≤ B) (hz : 2 * ∑ k, z k ^ 2 / N k ≤ ρ)
    (hm : ρ * (2 * ∑ k, N k * m k ^ 2) ≤ B ^ 2) : 2 * ∑ k, z k * m k ≤ B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => z k / √(N k)) fun k => √(N k) * m k
  have e1 : ∀ k, z k / √(N k) * (√(N k) * m k) = z k * m k := fun k => by have := (Real.sqrt_pos.2 (hN k)).ne'; field_simp
  have e2 : ∀ k, (z k / √(N k)) ^ 2 = z k ^ 2 / N k := fun k => by rw [div_pow, Real.sq_sqrt (hN k).le]
  have e3 : ∀ k, (√(N k) * m k) ^ 2 = N k * m k ^ 2 := fun k => by rw [mul_pow, Real.sq_sqrt (hN k).le]
  simp only [e1, e2, e3] at h
  have h1 : 0 ≤ ∑ k, N k * m k ^ 2 := Finset.sum_nonneg fun k _ => mul_nonneg (hN k).le (sq_nonneg _)
  refine abs_le_of_sq_le_sq' ?_ hB |>.2
  nlinarith [mul_le_mul_of_nonneg_right hz h1]

/-- **The nonlinear terms of several fields together**, at one point. `z` are the values of the functionals. -/
theorem sum_convection_le {ι : Type*} [Fintype ι] {a σ : ι → ℝ} {gp gm gx : ι → ℝ → ℂ} (h : ∀ k, IsProfile (a k) (gp k) (gm k) (gx k)) (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    {N : ι → ℝ} (hN : ∀ k, 0 < N k) {z : ι → ℂ} {ρ : ℝ} (hz : 2 * ∑ k, ‖z k‖ ^ 2 / N k ≤ ρ) {r : ℝ} (hr : 0 ≤ r) {B : Fin 5 → ℝ} (hB : ∀ i, 0 ≤ B i)
    (hm : ∀ i, ρ * (2 * ∑ k, N k * mod5 (a k) (gp k) (gm k) (gx k) r i ^ 2) ≤ B i ^ 2) (f : Vec) (x ϑ : ℝ) :
    2 * ∑ k, ((z k).re * ShearFlow.convectionDensity (waveF (a k) (σ k) (gp k) (gm k) (gx k)) f (tube (x, r, ϑ)) -
      (z k).im * ShearFlow.convectionDensity (waveF (a k) (σ k) (fun s => -I * gp k s) (fun s => -I * gm k s) fun s => -I * gx k s) f (tube (x, r, ϑ))) ≤
      (B 0 + 1 / 2 * (B 1 + B 2)) * frame ϑ f 0 ^ 2 + 1 / 2 * (B 0 + B 1 + B 2 + B 3 + B 4) * (frame ϑ f 1 ^ 2 + frame ϑ f 2 ^ 2) := by
  have h' : ∀ k, IsProfile (a k) (fun s => -I * gp k s) (fun s => -I * gm k s) fun s => -I * gx k s := fun k => (h k).const_mul (-I)
  have e : ∀ k, quadC (a k) (σ k) (fun s => -I * gp k s) (fun s => -I * gm k s) (fun s => -I * gx k s) r (frame ϑ f) = -I * quadC (a k) (σ k) (gp k) (gm k) (gx k) r (frame ϑ f) :=
    fun k => quadC_const_mul (h k) _ _ _ _
  have e1 : ∀ k, (z k).re * ShearFlow.convectionDensity (waveF (a k) (σ k) (gp k) (gm k) (gx k)) f (tube (x, r, ϑ)) -
      (z k).im * ShearFlow.convectionDensity (waveF (a k) (σ k) (fun s => -I * gp k s) (fun s => -I * gm k s) fun s => -I * gx k s) f (tube (x, r, ϑ)) ≤
      ‖z k‖ * ‖quadC (a k) (σ k) (gp k) (gm k) (gx k) r (frame ϑ f)‖ := fun k => by
    rw [(h k).convectionDensity_waveF (hσ k), (h' k).convectionDensity_waveF (hσ k), e]
    have n1 : ‖ew (a k) (σ k) x ϑ‖ = 1 := by
      rw [ew, show I * ((a k : ℂ) * x + σ k * ϑ) = ((a k * x + σ k * ϑ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    calc _ = (z k * (quadC (a k) (σ k) (gp k) (gm k) (gx k) r (frame ϑ f) * ew (a k) (σ k) x ϑ)).re := by
          have i1 : ∀ q w : ℂ, (-I * q * w).re = (q * w).im := fun q w => by rw [show -I * q * w = -(I * (q * w)) by ring, neg_re, I_mul_re, neg_neg]
          rw [i1, mul_re (z k)]
      _ ≤ ‖z k * (quadC (a k) (σ k) (gp k) (gm k) (gx k) r (frame ϑ f) * ew (a k) (σ k) x ϑ)‖ := re_le_norm _
      _ = _ := by rw [norm_mul, norm_mul, n1, mul_one]
  set e₀ := frame ϑ f
  have c := fun i => sum_weight_le hN (hB i) hz (hm i)
  have X := sq_nonneg (e₀ 0)
  have Y : 0 ≤ e₀ 1 ^ 2 + e₀ 2 ^ 2 := by positivity
  set m := fun k => mod5 (a k) (gp k) (gm k) (gx k) r with hmdef
  have e2 : ∀ k, ‖z k‖ * ‖quadC (a k) (σ k) (gp k) (gm k) (gx k) r e₀‖ ≤ ‖z k‖ * m k 0 * (e₀ 0 ^ 2 + 1 / 2 * (e₀ 1 ^ 2 + e₀ 2 ^ 2)) +
      ‖z k‖ * m k 1 * (1 / 2 * (e₀ 0 ^ 2 + (e₀ 1 ^ 2 + e₀ 2 ^ 2))) + ‖z k‖ * m k 2 * (1 / 2 * (e₀ 0 ^ 2 + (e₀ 1 ^ 2 + e₀ 2 ^ 2))) +
      ‖z k‖ * m k 3 * (1 / 2 * (e₀ 1 ^ 2 + e₀ 2 ^ 2)) + ‖z k‖ * m k 4 * (1 / 2 * (e₀ 1 ^ 2 + e₀ 2 ^ 2)) := fun k =>
    (mul_le_mul_of_nonneg_left ((h k).norm_quadC_le (hσ k) hr e₀) (norm_nonneg _)).trans (le_of_eq (by simp only [hmdef]; ring))
  have e3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (e1 k).trans (e2 k)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at e3
  have c0 := mul_le_mul_of_nonneg_right (c 0) (show 0 ≤ e₀ 0 ^ 2 + 1 / 2 * (e₀ 1 ^ 2 + e₀ 2 ^ 2) by positivity)
  have c1 := mul_le_mul_of_nonneg_right (c 1) (show 0 ≤ 1 / 2 * (e₀ 0 ^ 2 + (e₀ 1 ^ 2 + e₀ 2 ^ 2)) by positivity)
  have c2 := mul_le_mul_of_nonneg_right (c 2) (show 0 ≤ 1 / 2 * (e₀ 0 ^ 2 + (e₀ 1 ^ 2 + e₀ 2 ^ 2)) by positivity)
  have c3 := mul_le_mul_of_nonneg_right (c 3) (show 0 ≤ 1 / 2 * (e₀ 1 ^ 2 + e₀ 2 ^ 2) by positivity)
  have c4 := mul_le_mul_of_nonneg_right (c 4) (show 0 ≤ 1 / 2 * (e₀ 1 ^ 2 + e₀ 2 ^ 2) by positivity)
  linarith

end ShearStability.Tube
