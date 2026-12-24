-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Trap
public import ShearStability.Periods.Least

/-!
# A lower bound for the critical viscosity of the pipe

A profile with a negative energy at the viscosity `ν` gives `ν < ν^*`. The trial field of the paper, with `a = 1.08` and `m = 1`, gives `ν^* > 1 / 81.6`.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Complex Cert
open scoped ContDiff ComplexConjugate Interval

variable {a ν : ℝ} {gp gm gx : ℝ → ℂ}

theorem deriv_factor (c : ℂ) (f : ℝ → ℂ) : (deriv fun s => c * f s) = fun s => c * deriv f s := funext fun _ => deriv_const_mul_field c

theorem wq_factor (c : ℂ) (gp gm gx : ℝ → ℂ) (r : ℝ) (i : Fin 3) : wq 1 (fun s => c * gp s) (fun s => c * gm s) (fun s => c * gx s) r i = c * wq 1 gp gm gx r i := by
  fin_cases i <;> simp only [wq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem wg_factor (a : ℝ) (c : ℂ) (gp gm gx : ℝ → ℂ) (r : ℝ) (j i : Fin 3) :
    wg a 1 (fun s => c * gp s) (fun s => c * gm s) (fun s => c * gx s) r j i = c * wg a 1 gp gm gx r j i := by
  match j with
  | 0 => simp only [wg, Matrix.cons_val_zero, wq_factor]; ring
  | 1 =>
    fin_cases i <;> simp only [wg, wq', deriv_factor, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  | 2 =>
    fin_cases i <;> simp only [wg, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem IsProfile.factor (h : IsProfile a gp gm gx) (c : ℂ) : IsProfile a (fun s => c * gp s) (fun s => c * gm s) fun s => c * gx s :=
  ⟨contDiff_const.mul h.smooth_p, contDiff_const.mul h.smooth_m, contDiff_const.mul h.smooth_x, fun s => by
    simp only [deriv_factor]; linear_combination c * h.div s⟩

/-- Two phases together give the square of the modulus. -/
theorem two_phases (z z' e : ℂ) (he : ‖e‖ = 1) : (1 * z * e).re * (1 * z' * e).re + (-I * z * e).re * (-I * z' * e).re = (z * conj z').re := by
  have h : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.sq_norm e
    rw [he, Complex.normSq_apply] at this; linarith
  simp only [mul_re, mul_im, one_re, one_im, neg_re, neg_im, I_re, I_im, conj_re, conj_im]
  linear_combination (z.re * z'.re + z.im * z'.im) * h

/-- The density of the energy at the viscosity `ν`, summed over the two phases. -/
noncomputable def eDens (ν a : ℝ) (gp gm gx : ℝ → ℂ) (r : ℝ) : ℝ :=
  ν * (∑ j, ∑ i, ‖wg a 1 gp gm gx r j i‖ ^ 2) + -2 * r * (wq 1 gp gm gx r 0 * conj (wq 1 gp gm gx r 1)).re

theorem IsProfile.continuous_eDens (h : IsProfile a gp gm gx) (ν : ℝ) : Continuous (eDens ν a gp gm gx) := by
  have cp := h.smooth_p.continuous
  have cm := h.smooth_m.continuous
  have cx := h.smooth_x.continuous
  have cp1 := h.smooth_p.continuous_deriv (by simp)
  have cm1 := h.smooth_m.continuous_deriv (by simp)
  have cx1 := h.smooth_x.continuous_deriv (by simp)
  unfold eDens wg wq wq'
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  fun_prop

/-- If the energy at the viscosity `ν` is nonnegative in the pipe of period `L`, so is the energy of every profile with a wavenumber of this pipe. -/
theorem IsProfile.integral_eDens_nonneg {L : ℝ} (hL : 0 < L) {n : ℤ} (hunit : a = 2 * Real.pi * n / L) (h : IsProfile a gp gm gx) (hp : gp 1 = 0) (hm : gm 1 = 0)
    (hx : gx 1 = 0) (hpos : ∀ v : spaceV (.pipe L), 0 ≤ (sysP hL).energy ν v) : 0 ≤ ∫ r in (0 : ℝ)..1, r * eDens ν a gp gm gx r := by
  have hpi := Real.pi_pos
  let field : ℂ → Point → Vec := fun c => waveF a 1 (fun s => c * gp s) (fun s => c * gm s) fun s => c * gx s
  have near : ∀ c, NearWallField (.pipe L) (field c) := fun c =>
    (h.factor c).nearWallField hL (Or.inl rfl) (n := n) hunit (by simp [hp]) (by simp [hm]) (by simp [hx])
  have cu_field : ∀ c i (x : Point), cu (field c) i x = (c * wq 1 gp gm gx x.2.1 i * ew a 1 x.1 x.2.2).re := fun c i x => by
    have h1 := cu_waveF (a := a) (σ := 1) (Or.inl rfl) (fun s => c * gp s) (fun s => c * gm s) (fun s => c * gx s) i x.1 x.2.1 x.2.2
    rw [wq_factor] at h1
    exact h1
  have cg_field : ∀ c j i (x : Point), cg (field c) j i x = (c * wg a 1 gp gm gx x.2.1 j i * ew a 1 x.1 x.2.2).re := fun c j i x => by
    have h1 := (h.factor c).cg_waveF (σ := 1) (Or.inl rfl) j i x.1 x.2.1 x.2.2
    rw [wg_factor] at h1
    exact h1
  obtain ⟨v₁, -, r₁⟩ := exists_rep_near hL (near 1)
  obtain ⟨v₂, -, r₂⟩ := exists_rep_near hL (near (-I))
  have s₁ : ContDiff ℝ ∞ (field 1) := (h.factor 1).contDiff_waveF 1
  have s₂ : ContDiff ℝ ∞ (field (-I)) := (h.factor (-I)).contDiff_waveF 1
  have e₁ := hpos v₁
  have e₂ := hpos v₂
  rw [energy_tm hL _ s₁ r₁] at e₁
  rw [energy_tm hL _ s₂ r₂] at e₂
  have hc : ∀ {u : Point → Vec}, ContDiff ℝ ∞ u → Continuous fun x : Point => ν * (∑ j, ∑ i, cg u j i x ^ 2) + -2 * x.2.1 * (cu u 0 x * cu u 1 x) := fun su =>
    (continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ((contDiff_cg_of_smooth su j i).continuous).pow 2)).add
      ((continuous_const.mul (continuous_fst.comp continuous_snd)).mul ((contDiff_cu_of_smooth su 0).continuous.mul (contDiff_cu_of_smooth su 1).continuous))
  have hsum := tm_add (L := L) (hc s₁) (hc s₂)
  have hfun : (fun x : Point => ν * (∑ j, ∑ i, cg (field 1) j i x ^ 2) + -2 * x.2.1 * (cu (field 1) 0 x * cu (field 1) 1 x) +
      (ν * (∑ j, ∑ i, cg (field (-I)) j i x ^ 2) + -2 * x.2.1 * (cu (field (-I)) 0 x * cu (field (-I)) 1 x))) = fun x => eDens ν a gp gm gx x.2.1 := funext fun x => by
    have he : ‖ew a 1 x.1 x.2.2‖ = 1 := norm_ew _ _ _ _
    have k1 : ∀ j i, cg (field 1) j i x ^ 2 + cg (field (-I)) j i x ^ 2 = ‖wg a 1 gp gm gx x.2.1 j i‖ ^ 2 := fun j i => by
      rw [cg_field, cg_field, pow_two, pow_two, two_phases _ _ _ he, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have k2 := two_phases (wq 1 gp gm gx x.2.1 0) (wq 1 gp gm gx x.2.1 1) _ he
    rw [← cu_field, ← cu_field, ← cu_field, ← cu_field] at k2
    rw [eDens, ← k2]
    simp only [← k1, Finset.sum_add_distrib]
    ring
  rw [hfun, tm_height hL (h.continuous_eDens ν)] at hsum
  have h0 : 0 < 2 * Real.pi * L := by positivity
  have g₁' := nonneg_of_mul_nonneg_right e₁ h0
  have g₂' := nonneg_of_mul_nonneg_right e₂ h0
  linarith

/-- **A profile with a negative energy at `ν` gives `ν < ν^*`.** -/
theorem supViscosity_gt_of_profile (ha : 0 < a) (h : IsProfile a gp gm gx) (hp : gp 1 = 0) (hm : gm 1 = 0) (hx : gx 1 = 0)
    (hneg : ∫ r in (0 : ℝ)..1, r * eDens ν a gp gm gx r < 0) : ν < (pipeFlow 1).supViscosity := by
  by_contra hcon
  have hle := not_lt.1 hcon
  have hpi := Real.pi_pos
  have hL : 0 < 2 * Real.pi / a := by positivity
  refine absurd (h.integral_eDens_nonneg hL (n := 1) (by push_cast; field_simp) hp hm hx fun v => ?_) (not_le.2 hneg)
  have h1 : 0 ≤ (pipeFlow 1).supViscosity * ‖(v : Pair (.pipe (2 * Real.pi / a))).snd‖ ^ 2 + (pipeFlow (2 * Real.pi / a)).production (v : Pair (.pipe (2 * Real.pi / a))).fst :=
    energyForm_sup_nonneg (pipeFlow 1) (pipeFlow_admissible one_pos) (.pipe (2 * Real.pi / a)) hL Iff.rfl v.2
  have h2 : (sysP hL).energy ν v = ν * ‖(v : Pair (.pipe (2 * Real.pi / a))).snd‖ ^ 2 + (pipeFlow (2 * Real.pi / a)).production (v : Pair (.pipe (2 * Real.pi / a))).fst :=
    (pipeFlow (2 * Real.pi / a)).system_energy (pipeFlow_admissible hL) trivial ν v
  rw [h2]
  have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖(v : Pair (.pipe (2 * Real.pi / a))).snd‖)
  linarith

/-- **A profile with a negative energy at `ν` and a wavenumber of the pipe of period `L` gives `ν < ν_E` for this pipe.** -/
theorem criticalViscosity_gt_of_profile {L : ℝ} (hL : 0 < L) {n : ℤ} (hunit : a = 2 * Real.pi * n / L) (h : IsProfile a gp gm gx) (hp : gp 1 = 0) (hm : gm 1 = 0)
    (hx : gx 1 = 0) (hneg : ∫ r in (0 : ℝ)..1, r * eDens ν a gp gm gx r < 0) : ν < (pipeFlow L).criticalViscosity := by
  by_contra hcon
  have hle := not_lt.1 hcon
  refine absurd (h.integral_eDens_nonneg hL hunit hp hm hx fun v => ?_) (not_le.2 hneg)
  have h1 := (energy_method_proof (pipeFlow L) (pipeFlow_admissible hL) trivial).2.2.1 ν (v : Pair (.pipe L)) v.2
  have h2 : (sysP hL).energy ν v = (pipeFlow L).energyForm ν (v : Pair (.pipe L)) := (pipeFlow L).system_energy (pipeFlow_admissible hL) trivial ν v
  rw [h2]
  exact (mul_nonneg (sub_nonneg.2 hle) (sq_nonneg _)).trans h1

/-! ## The density in real terms -/

theorem sq_norm_parts (x y : ℝ) : ‖(x : ℂ) + I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

/-- The density for profiles with given real and imaginary parts. -/
theorem eDens_parts {r P P₁ Q Q₁ M M₁ N N₁ X X₁ Y Y₁ : ℝ} (hp : gp (r ^ 2) = P + I * Q) (hp' : deriv gp (r ^ 2) = P₁ + I * Q₁) (hm : gm (r ^ 2) = M + I * N)
    (hm' : deriv gm (r ^ 2) = M₁ + I * N₁) (hx : gx (r ^ 2) = X + I * Y) (hx' : deriv gx (r ^ 2) = X₁ + I * Y₁) :
    eDens ν a gp gm gx r = ν * (a ^ 2 * (r ^ 2 * (X ^ 2 + Y ^ 2) + 1 / 4 * ((r ^ 2 * P + M) ^ 2 + (r ^ 2 * Q + N) ^ 2) + 1 / 4 * ((r ^ 2 * P - M) ^ 2 + (r ^ 2 * Q - N) ^ 2)) +
      ((X + 2 * r ^ 2 * X₁) ^ 2 + (Y + 2 * r ^ 2 * Y₁) ^ 2) + r ^ 2 * ((P + r ^ 2 * P₁ + M₁) ^ 2 + (Q + r ^ 2 * Q₁ + N₁) ^ 2) +
      r ^ 2 * ((P + r ^ 2 * P₁ - M₁) ^ 2 + (Q + r ^ 2 * Q₁ - N₁) ^ 2) + (X ^ 2 + Y ^ 2) + 2 * r ^ 2 * (P ^ 2 + Q ^ 2)) + r ^ 2 * (Y * (r ^ 2 * P + M) - X * (r ^ 2 * Q + N)) := by
  have hI := I_sq
  have q0 : wq 1 gp gm gx r 0 = ((-(r * Y) : ℝ) : ℂ) + I * ((r * X : ℝ) : ℂ) := by
    simp only [wq, Matrix.cons_val_zero, hx]; push_cast; linear_combination ((r : ℂ) * Y) * hI
  have q1 : wq 1 gp gm gx r 1 = ((1 / 2 * (r ^ 2 * P + M) : ℝ) : ℂ) + I * ((1 / 2 * (r ^ 2 * Q + N) : ℝ) : ℂ) := by
    simp only [wq, Matrix.cons_val_one, Matrix.cons_val_zero, hp, hm]; push_cast; ring
  have q2 : wq 1 gp gm gx r 2 = ((1 / 2 * (r ^ 2 * Q - N) : ℝ) : ℂ) + I * ((-(1 / 2 * (r ^ 2 * P - M)) : ℝ) : ℂ) := by
    simp only [wq, Matrix.cons_val, hp, hm]; push_cast; linear_combination (-(1 / 2) * ((r : ℂ) ^ 2 * Q - N)) * hI
  have g0 : ∀ i, ‖wg a 1 gp gm gx r 0 i‖ ^ 2 = a ^ 2 * ‖wq 1 gp gm gx r i‖ ^ 2 := fun i => by
    simp only [wg, Matrix.cons_val_zero]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have g10 : wg a 1 gp gm gx r 1 0 = ((-(Y + 2 * r ^ 2 * Y₁) : ℝ) : ℂ) + I * ((X + 2 * r ^ 2 * X₁ : ℝ) : ℂ) := by
    simp only [wg, wq', Matrix.cons_val_one, Matrix.cons_val_zero, hx, hx']; push_cast; linear_combination ((Y : ℂ) + 2 * r ^ 2 * Y₁) * hI
  have g11 : wg a 1 gp gm gx r 1 1 = ((r * (P + r ^ 2 * P₁ + M₁) : ℝ) : ℂ) + I * ((r * (Q + r ^ 2 * Q₁ + N₁) : ℝ) : ℂ) := by
    simp only [wg, wq', Matrix.cons_val_one, Matrix.cons_val_zero, hp, hp', hm']; push_cast; ring
  have g12 : wg a 1 gp gm gx r 1 2 = ((r * (Q + r ^ 2 * Q₁ - N₁) : ℝ) : ℂ) + I * ((-(r * (P + r ^ 2 * P₁ - M₁)) : ℝ) : ℂ) := by
    simp only [wg, wq', Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, hp, hp', hm']; push_cast
    linear_combination (-(r * ((Q : ℂ) + r ^ 2 * Q₁ - N₁))) * hI
  have g20 : wg a 1 gp gm gx r 2 0 = ((-X : ℝ) : ℂ) + I * ((-Y : ℝ) : ℂ) := by
    simp only [wg, Matrix.cons_val, Matrix.cons_val_zero, hx]; push_cast; ring
  have g21 : wg a 1 gp gm gx r 2 1 = ((-(r * Q) : ℝ) : ℂ) + I * ((r * P : ℝ) : ℂ) := by
    simp only [wg, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, hp]; push_cast; linear_combination ((r : ℂ) * Q) * hI
  have g22 : wg a 1 gp gm gx r 2 2 = ((r * P : ℝ) : ℂ) + I * ((r * Q : ℝ) : ℂ) := by
    simp only [wg, Matrix.cons_val, hp]; push_cast; ring
  have hpr : (wq 1 gp gm gx r 0 * conj (wq 1 gp gm gx r 1)).re = -(r * Y) * (1 / 2 * (r ^ 2 * P + M)) + r * X * (1 / 2 * (r ^ 2 * Q + N)) := by
    rw [q0, q1]
    simp only [mul_re, add_re, add_im, mul_im, conj_re, conj_im, I_re, I_im, ofReal_re, ofReal_im]
    ring
  rw [eDens, hpr]
  simp only [Fin.sum_univ_three, g0, q0, q1, q2, g10, g11, g12, g20, g21, g22, sq_norm_parts]
  ring

/-! ## The field of the paper -/

namespace Trial

/-- Polynomials of degree 4 and their derivatives. -/
noncomputable def qt (c₀ c₁ c₂ c₃ c₄ s : ℝ) : ℝ := c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4
noncomputable def qd (c₁ c₂ c₃ c₄ s : ℝ) : ℝ := c₁ + 2 * c₂ * s + 3 * c₃ * s ^ 2 + 4 * c₄ * s ^ 3

theorem hasDerivAt_qt (c₀ c₁ c₂ c₃ c₄ s : ℝ) : HasDerivAt (qt c₀ c₁ c₂ c₃ c₄) (qd c₁ c₂ c₃ c₄ s) s := by
  have h := ((((hasDerivAt_id s).const_mul c₁).const_add c₀).add ((hasDerivAt_pow 2 s).const_mul c₂)).add ((hasDerivAt_pow 3 s).const_mul c₃) |>.add ((hasDerivAt_pow 4 s).const_mul c₄)
  exact h.congr_deriv (by simp only [qd]; push_cast; ring)

theorem contDiff_qt (c₀ c₁ c₂ c₃ c₄ : ℝ) : ContDiff ℝ ∞ (qt c₀ c₁ c₂ c₃ c₄) := by unfold qt; fun_prop

/-- A complex function with the real part `A` and the imaginary part `B`. -/
noncomputable def cx (A B : ℝ → ℝ) (s : ℝ) : ℂ := (A s : ℂ) + I * (B s : ℂ)

theorem contDiff_cx {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (cx A B) :=
  (Complex.ofRealCLM.contDiff.comp hA).add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hB))

theorem deriv_cx {A B : ℝ → ℝ} {A' B' s : ℝ} (hA : HasDerivAt A A' s) (hB : HasDerivAt B B' s) : deriv (cx A B) s = (A' : ℂ) + I * (B' : ℂ) :=
  (hA.ofReal_comp.add (hB.ofReal_comp.const_mul I)).deriv

noncomputable def P : ℝ → ℝ := qt (159/100) (-313/100) (52/25) (-27/50) 0
noncomputable def Q : ℝ → ℝ := qt (-33/25) (181/100) (-47/100) (-1/50) 0
noncomputable def M : ℝ → ℝ := qt 1 (-94/25) (219/50) (-207/100) (9/20)
noncomputable def N : ℝ → ℝ := qt 0 (57/100) 0 (-9/10) (33/100)
noncomputable def X : ℝ → ℝ := qt (-29/54) (-7/12) (211/108) (-5/6) 0
noncomputable def Y : ℝ → ℝ := qt (-23/12) (181/36) (-229/54) (61/54) 0

theorem isProfile : IsProfile (27 / 25) (cx P Q) (cx M N) (cx X Y) := by
  refine ⟨contDiff_cx (contDiff_qt _ _ _ _ _) (contDiff_qt _ _ _ _ _), contDiff_cx (contDiff_qt _ _ _ _ _) (contDiff_qt _ _ _ _ _),
    contDiff_cx (contDiff_qt _ _ _ _ _) (contDiff_qt _ _ _ _ _), fun s => ?_⟩
  have d₁ : deriv (cx P Q) s = _ := deriv_cx (hasDerivAt_qt _ _ _ _ _ s) (hasDerivAt_qt _ _ _ _ _ s)
  have d₂ : deriv (cx M N) s = _ := deriv_cx (hasDerivAt_qt _ _ _ _ _ s) (hasDerivAt_qt _ _ _ _ _ s)
  rw [d₁, d₂]
  simp only [cx, P, Q, M, N, X, Y, qt, qd]
  push_cast; ring

theorem eDens_eq (r : ℝ) : r * eDens (1 / 81.6) (27 / 25) (cx P Q) (cx M N) (cx X Y) r =
    (31008889/297432000) * r ^ 1 + (-3741061621/1652400000) * r ^ 3 + (252740075221/24786000000) * r ^ 5 + (-2557535837659/123930000000) * r ^ 7 + (1685574115373/74358000000) * r ^ 9 + (-579415274387/41310000000) * r ^ 11 + (1857129005801/371790000000) * r ^ 13 + (-5121898303/4590000000) * r ^ 15 + (82099393/510000000) * r ^ 17 := by
  rw [eDens_parts (gp := cx P Q) (gm := cx M N) (gx := cx X Y) rfl (deriv_cx (hasDerivAt_qt _ _ _ _ _ _) (hasDerivAt_qt _ _ _ _ _ _)) rfl
    (deriv_cx (hasDerivAt_qt _ _ _ _ _ _) (hasDerivAt_qt _ _ _ _ _ _)) rfl (deriv_cx (hasDerivAt_qt _ _ _ _ _ _) (hasDerivAt_qt _ _ _ _ _ _))]
  simp only [P, Q, M, N, X, Y, qt, qd]
  ring

theorem integral_eDens : ∫ r in (0 : ℝ)..1, r * eDens (1 / 81.6) (27 / 25) (cx P Q) (cx M N) (cx X Y) r = -764134463 / 41640480000000 := by
  let F : ℝ → ℝ := fun r => (31008889/594864000) * r ^ 2 + (-3741061621/6609600000) * r ^ 4 + (252740075221/148716000000) * r ^ 6 + (-2557535837659/991440000000) * r ^ 8 + (1685574115373/743580000000) * r ^ 10 + (-579415274387/495720000000) * r ^ 12 + (1857129005801/5205060000000) * r ^ 14 + (-5121898303/73440000000) * r ^ 16 + (82099393/9180000000) * r ^ 18
  have h : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt F (r * eDens (1 / 81.6) (27 / 25) (cx P Q) (cx M N) (cx X Y) r) r := fun r _ => by
    have h := (((((((((hasDerivAt_pow 2 r).const_mul (31008889/594864000)).add ((hasDerivAt_pow 4 r).const_mul (-3741061621/6609600000))).add ((hasDerivAt_pow 6 r).const_mul (252740075221/148716000000))).add ((hasDerivAt_pow 8 r).const_mul (-2557535837659/991440000000))).add ((hasDerivAt_pow 10 r).const_mul (1685574115373/743580000000))).add ((hasDerivAt_pow 12 r).const_mul (-579415274387/495720000000))).add ((hasDerivAt_pow 14 r).const_mul (1857129005801/5205060000000))).add ((hasDerivAt_pow 16 r).const_mul (-5121898303/73440000000))).add ((hasDerivAt_pow 18 r).const_mul (82099393/9180000000))
    refine h.congr_deriv ?_
    rw [eDens_eq]; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((continuous_id.mul (isProfile.continuous_eDens _)).intervalIntegrable _ _)]
  norm_num [F]

end Trial

/-- **The critical viscosity of the pipe is larger than `1 / 81.6`.** -/
theorem supViscosity_pipe_gt' : 1 / 81.6 < (pipeFlow 1).supViscosity :=
  supViscosity_gt_of_profile (by norm_num) Trial.isProfile (by simp [Trial.cx, Trial.P, Trial.Q, Trial.qt]; norm_num) (by simp [Trial.cx, Trial.M, Trial.N, Trial.qt]; norm_num)
    (by simp [Trial.cx, Trial.X, Trial.Y, Trial.qt]; norm_num) (by rw [Trial.integral_eDens]; norm_num)

theorem supViscosity_pipe_gt : 1 / 84 < (pipeFlow 1).supViscosity := lt_trans (by norm_num) supViscosity_pipe_gt'

end ShearStability.Tube
