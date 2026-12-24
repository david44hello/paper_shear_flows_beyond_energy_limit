-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.PipeFourier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The modes of a smooth complex field in the pipe

A complex field `u` with the gradient `G` (entry `j i`: derivative of component `i` in direction `j`) is written in the
rotating frame of cylindrical coordinates. Its modes satisfy the relations of cylindrical coordinates.
-/

@[expose] public section

namespace ShearStability.Pipe

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Real

/-- The components of a vector along the stream, along the radius, and along the angle. -/
noncomputable def rot (ϑ : ℝ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![v 0, Real.cos ϑ * v 1 + Real.sin ϑ * v 2, -Real.sin ϑ * v 1 + Real.cos ϑ * v 2]

/-- The rotated components of a field. -/
noncomputable def cylU (u : Point → Fin 3 → ℂ) (i : Fin 3) (q : ℝ × ℝ × ℝ) : ℂ := rot q.2.2 (u (cyl q)) i

/-- The rotated components of the derivative along the stream. -/
noncomputable def cylX (G : Point → Fin 3 → Fin 3 → ℂ) (i : Fin 3) (q : ℝ × ℝ × ℝ) : ℂ := rot q.2.2 (G (cyl q) 0) i

/-- The rotated components of the radial derivative. -/
noncomputable def cylR (G : Point → Fin 3 → Fin 3 → ℂ) (i : Fin 3) (q : ℝ × ℝ × ℝ) : ℂ :=
  rot q.2.2 (fun j => Real.cos q.2.2 * G (cyl q) 1 j + Real.sin q.2.2 * G (cyl q) 2 j) i

/-- The rotated components of the angular derivative, divided by the radius. -/
noncomputable def cylT (G : Point → Fin 3 → Fin 3 → ℂ) (i : Fin 3) (q : ℝ × ℝ × ℝ) : ℂ :=
  rot q.2.2 (fun j => -Real.sin q.2.2 * G (cyl q) 1 j + Real.cos q.2.2 * G (cyl q) 2 j) i

/-- A smooth complex field with its gradient: periodic, divergence free and zero near the wall. -/
structure IsSmoothPair (Lx : ℝ) (u : Point → Fin 3 → ℂ) (G : Point → Fin 3 → Fin 3 → ℂ) : Prop where
  continuous_u : ∀ i, Continuous fun p => u p i
  continuous_G : ∀ j i, Continuous fun p => G p j i
  deriv_x : ∀ r x ϑ i, HasDerivAt (fun t => u (cyl (r, t, ϑ)) i) (G (cyl (r, x, ϑ)) 0 i) x
  deriv_r : ∀ r x ϑ i, HasDerivAt (fun t => u (cyl (t, x, ϑ)) i)
    (Real.cos ϑ * G (cyl (r, x, ϑ)) 1 i + Real.sin ϑ * G (cyl (r, x, ϑ)) 2 i) r
  deriv_ϑ : ∀ r x ϑ i, HasDerivAt (fun t => u (cyl (r, x, t)) i)
    (r * (-Real.sin ϑ * G (cyl (r, x, ϑ)) 1 i + Real.cos ϑ * G (cyl (r, x, ϑ)) 2 i)) ϑ
  periodic : ∀ p i, u (p + (Lx, 0, 0)) i = u p i
  divergence_eq_zero : ∀ p, ∑ j, G p j j = 0
  zero_near_wall : ∃ ρ < 1, ∀ r x ϑ i, ρ ≤ r → u (cyl (r, x, ϑ)) i = 0

theorem continuous_rot {X : Type*} [TopologicalSpace X] {ϑ : X → ℝ} {v : X → Fin 3 → ℂ} (hϑ : Continuous ϑ)
    (hv : ∀ i, Continuous fun x => v x i) (i : Fin 3) : Continuous fun x => rot (ϑ x) (v x) i := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  fin_cases i <;> simp only [rot, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> fun_prop

theorem continuous_cylU {u : Point → Fin 3 → ℂ} (hu : ∀ i, Continuous fun p => u p i) (i : Fin 3) :
    Continuous (cylU u i) :=
  continuous_rot (ϑ := fun q : ℝ × ℝ × ℝ => q.2.2) (v := fun q => u (cyl q)) (by fun_prop)
    (fun i => (hu i).comp continuous_cyl) i

theorem continuous_cylX {G : Point → Fin 3 → Fin 3 → ℂ} (hG : ∀ j i, Continuous fun p => G p j i) (i : Fin 3) :
    Continuous (cylX G i) :=
  continuous_rot (ϑ := fun q : ℝ × ℝ × ℝ => q.2.2) (v := fun q => G (cyl q) 0) (by fun_prop)
    (fun i => (hG 0 i).comp continuous_cyl) i

theorem continuous_cylR {G : Point → Fin 3 → Fin 3 → ℂ} (hG : ∀ j i, Continuous fun p => G p j i) (i : Fin 3) :
    Continuous (cylR G i) := by
  refine continuous_rot (ϑ := fun q : ℝ × ℝ × ℝ => q.2.2) (by fun_prop) (fun i => ?_) i
  have h1 := (hG 1 i).comp continuous_cyl
  have h2 := (hG 2 i).comp continuous_cyl
  simp only [Function.comp_def] at h1 h2
  fun_prop

theorem continuous_cylT {G : Point → Fin 3 → Fin 3 → ℂ} (hG : ∀ j i, Continuous fun p => G p j i) (i : Fin 3) :
    Continuous (cylT G i) := by
  refine continuous_rot (ϑ := fun q : ℝ × ℝ × ℝ => q.2.2) (by fun_prop) (fun i => ?_) i
  have h1 := (hG 1 i).comp continuous_cyl
  have h2 := (hG 2 i).comp continuous_cyl
  simp only [Function.comp_def] at h1 h2
  fun_prop

/-! ## Integrals of continuous functions -/

theorem integrable_around {Lx : ℝ} {g : ℝ × ℝ → ℂ} (hg : Continuous g) : Integrable g (around Lx) := by
  unfold around angular
  rw [Measure.prod_restrict]
  have h : IntegrableOn g (Icc 0 Lx ×ˢ Icc (-π) π) (volume.prod volume) :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact h.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem integral_deriv_eq_zero {a b : ℝ} (hab : a ≤ b) {H H' : ℝ → ℂ} (hd : ∀ x, HasDerivAt H (H' x) x)
    (hc : Continuous H') (hper : H b = H a) : ∫ x in Ioo a b, H' x = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _), hper, sub_self]

/-- If the integrand is a derivative along the stream of a periodic function, the integral vanishes. -/
theorem integral_around_deriv_x {Lx : ℝ} (hLx : 0 < Lx) {H H' : ℝ × ℝ → ℂ}
    (hd : ∀ x ϑ, HasDerivAt (fun t => H (t, ϑ)) (H' (x, ϑ)) x) (hc : Continuous H')
    (hper : ∀ ϑ, H (Lx, ϑ) = H (0, ϑ)) : ∫ p, H' p ∂around Lx = 0 := by
  have hi := integrable_around (Lx := Lx) hc
  unfold around at hi ⊢
  rw [integral_prod_symm _ hi]
  have : ∀ ϑ, ∫ x in Ioo 0 Lx, H' (x, ϑ) = 0 := fun ϑ =>
    integral_deriv_eq_zero hLx.le (fun x => hd x ϑ) (by fun_prop) (hper ϑ)
  simp [this]

/-- If the integrand is a derivative along the angle of a periodic function, the integral vanishes. -/
theorem integral_around_deriv_ϑ {Lx : ℝ} {H H' : ℝ × ℝ → ℂ}
    (hd : ∀ x ϑ, HasDerivAt (fun t => H (x, t)) (H' (x, ϑ)) ϑ) (hc : Continuous H')
    (hper : ∀ x, H (x, π) = H (x, -π)) : ∫ p, H' p ∂around Lx = 0 := by
  have hi := integrable_around (Lx := Lx) hc
  unfold around at hi ⊢
  rw [integral_prod _ hi]
  have : ∀ x, ∫ ϑ in Ioo (-π) π, H' (x, ϑ) = 0 := fun x =>
    integral_deriv_eq_zero (by linarith [Real.pi_pos]) (fun ϑ => hd x ϑ) (by fun_prop) (hper x)
  simp [angular, this]

/-! ## The relations between the modes -/

theorem hasDerivAt_phase_x (a : ℝ) (n : ℤ) (x ϑ : ℝ) :
    HasDerivAt (fun t : ℝ => phase a n (t, ϑ)) (-(Complex.I * a) * phase a n (x, ϑ)) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(Complex.I * (a * t + n * ϑ))) (-(Complex.I * a)) x := by
    have := ((((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (a : ℂ)).add_const (n * ϑ : ℂ)).const_mul
      Complex.I).fun_neg
    simpa using this
  exact h1.cexp.congr_deriv (mul_comm _ _)

theorem hasDerivAt_phase_ϑ (a : ℝ) (n : ℤ) (x ϑ : ℝ) :
    HasDerivAt (fun t : ℝ => phase a n (x, t)) (-(Complex.I * n) * phase a n (x, ϑ)) ϑ := by
  have h1 : HasDerivAt (fun t : ℝ => -(Complex.I * (a * x + n * t))) (-(Complex.I * n)) ϑ := by
    have := ((((Complex.ofRealCLM.hasDerivAt (x := ϑ)).const_mul (n : ℂ)).const_add (a * x : ℂ)).const_mul
      Complex.I).fun_neg
    simpa using this
  exact h1.cexp.congr_deriv (mul_comm _ _)

theorem phase_periodic_x {Lx : ℝ} (hLx : 0 < Lx) (m n : ℤ) (ϑ : ℝ) :
    phase (2 * π * m / Lx) n (Lx, ϑ) = phase (2 * π * m / Lx) n (0, ϑ) := by
  unfold phase
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-m, ?_⟩
  have : (Lx : ℂ) ≠ 0 := by exact_mod_cast hLx.ne'
  push_cast
  field_simp
  ring

theorem phase_periodic_ϑ (a : ℝ) (n : ℤ) (x : ℝ) : phase a n (x, π) = phase a n (x, -π) := by
  unfold phase
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-n, ?_⟩
  push_cast
  ring

theorem hasDerivAt_rot {v v' : ℝ → Fin 3 → ℂ} {t : ℝ} (hv : ∀ i, HasDerivAt (fun s => v s i) (v' t i) t) (ϑ : ℝ)
    (i : Fin 3) : HasDerivAt (fun s => rot ϑ (v s) i) (rot ϑ (v' t) i) t := by
  fin_cases i
  · exact hv 0
  · exact ((hv 1).const_mul _).add ((hv 2).const_mul _)
  · exact ((hv 1).const_mul _).add ((hv 2).const_mul _)

namespace IsSmoothPair

variable {Lx : ℝ} {u : Point → Fin 3 → ℂ} {G : Point → Fin 3 → Fin 3 → ℂ}

theorem integrable_phase_mul {F : ℝ × ℝ × ℝ → ℂ} (hF : Continuous F) (a : ℝ) (n : ℤ) (r : ℝ) :
    Integrable (fun p => phase a n p * F (r, p)) (around Lx) :=
  integrable_around ((continuous_phase a n).mul (hF.comp (by fun_prop)))

theorem hat_X (hLx : 0 < Lx) (h : IsSmoothPair Lx u G) (m n : ℤ) (r : ℝ) (i : Fin 3) :
    hat Lx (2 * π * m / Lx) n (cylX G i) r =
      Complex.I * (2 * π * m / Lx : ℝ) * hat Lx (2 * π * m / Lx) n (cylU u i) r := by
  set a : ℝ := 2 * π * m / Lx with ha
  have cX := continuous_cylX h.continuous_G i
  have cU := continuous_cylU h.continuous_u i
  have key := integral_around_deriv_x hLx (H := fun p => phase a n p * cylU u i (r, p))
    (H' := fun p => -(Complex.I * a) * phase a n p * cylU u i (r, p) + phase a n p * cylX G i (r, p))
    (fun x ϑ => (hasDerivAt_phase_x a n x ϑ).mul (hasDerivAt_rot (v' := fun x => G (cyl (r, x, ϑ)) 0)
      (fun i => h.deriv_x r x ϑ i) ϑ i))
    (by have := continuous_phase a n; fun_prop)
    (fun ϑ => by
      have h1 : cylU u i (r, Lx, ϑ) = cylU u i (r, 0, ϑ) := by
        have : u (cyl (r, Lx, ϑ)) = u (cyl (r, 0, ϑ)) := by
          funext i
          rw [← h.periodic (cyl (r, 0, ϑ)) i]
          simp [cyl]
        simp only [cylU, this]
      simp only [h1, ha, phase_periodic_x hLx])
  rw [integral_add (by
      simp only [mul_assoc]; exact (integrable_phase_mul cU a n r).const_mul _) (integrable_phase_mul cX a n r)] at key
  simp only [mul_assoc] at key
  rw [integral_const_mul] at key
  unfold hat
  linear_combination key

/-- The relation behind the three angular ones: `H` is a component and `H'` its derivative. -/
theorem hat_T_aux {F F' : ℝ × ℝ × ℝ → ℂ} (hF : Continuous F) (hF' : Continuous F') (r : ℝ)
    (hd : ∀ x ϑ, HasDerivAt (fun t => F (r, x, t)) (F' (r, x, ϑ)) ϑ) (hper : ∀ x, F (r, x, π) = F (r, x, -π))
    (a : ℝ) (n : ℤ) : hat Lx a n F' r = Complex.I * n * hat Lx a n F r := by
  have key := integral_around_deriv_ϑ (Lx := Lx) (H := fun p => phase a n p * F (r, p))
    (H' := fun p => -(Complex.I * n) * phase a n p * F (r, p) + phase a n p * F' (r, p))
    (fun x ϑ => (hasDerivAt_phase_ϑ a n x ϑ).mul (hd x ϑ))
    (by have := continuous_phase a n; fun_prop) (fun x => by simp only [hper, phase_periodic_ϑ])
  rw [integral_add (by
      simp only [mul_assoc]; exact (integrable_phase_mul hF a n r).const_mul _) (integrable_phase_mul hF' a n r)] at key
  simp only [mul_assoc] at key
  rw [integral_const_mul] at key
  unfold hat
  linear_combination key

theorem cyl_pi (r x : ℝ) : cyl (r, x, π) = cyl (r, x, -π) := by simp [cyl]

theorem rot_pi (v : Fin 3 → ℂ) : rot π v = rot (-π) v := by simp [rot]

theorem hat_add {F F' : ℝ × ℝ × ℝ → ℂ} (hF : Continuous F) (hF' : Continuous F') (a : ℝ) (n : ℤ) (r : ℝ) :
    hat Lx a n (fun q => F q + F' q) r = hat Lx a n F r + hat Lx a n F' r := by
  unfold hat
  simp only [mul_add]
  exact integral_add (integrable_phase_mul hF a n r) (integrable_phase_mul hF' a n r)

theorem hat_const_mul (c : ℂ) (F : ℝ × ℝ × ℝ → ℂ) (a : ℝ) (n : ℤ) (r : ℝ) :
    hat Lx a n (fun q => c * F q) r = c * hat Lx a n F r := by
  unfold hat
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p => by ring)

theorem hat_T0 (h : IsSmoothPair Lx u G) (a : ℝ) (n : ℤ) (r : ℝ) :
    r * hat Lx a n (cylT G 0) r = Complex.I * n * hat Lx a n (cylU u 0) r := by
  have cT := continuous_cylT h.continuous_G 0
  have cU := continuous_cylU h.continuous_u 0
  rw [← hat_const_mul, ← hat_T_aux (F' := fun q => r * cylT G 0 q) cU (by fun_prop) r (fun x ϑ => ?_) (fun x => ?_)]
  · exact h.deriv_ϑ r x ϑ 0
  · simp only [cylU, cyl_pi, rot_pi]

theorem hat_T1 (h : IsSmoothPair Lx u G) (a : ℝ) (n : ℤ) (r : ℝ) :
    r * hat Lx a n (cylT G 1) r = Complex.I * n * hat Lx a n (cylU u 1) r - hat Lx a n (cylU u 2) r := by
  have cT := continuous_cylT h.continuous_G 1
  have cU := continuous_cylU h.continuous_u 1
  have cU2 := continuous_cylU h.continuous_u 2
  rw [← hat_const_mul, ← hat_T_aux (F' := fun q => r * cylT G 1 q + cylU u 2 q) cU (by fun_prop) r (fun x ϑ => ?_)
    (fun x => ?_), hat_add (by fun_prop) cU2]
  · ring
  · have h1 := h.deriv_ϑ r x ϑ 1
    have h2 := h.deriv_ϑ r x ϑ 2
    have hc := (Real.hasDerivAt_cos ϑ).ofReal_comp
    have hs := (Real.hasDerivAt_sin ϑ).ofReal_comp
    refine ((hc.mul h1).add (hs.mul h2)).congr_deriv ?_
    simp only [cylT, cylU, rot, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    ring
  · simp only [cylU, cyl_pi, rot_pi]

theorem hat_T2 (h : IsSmoothPair Lx u G) (a : ℝ) (n : ℤ) (r : ℝ) :
    r * hat Lx a n (cylT G 2) r = Complex.I * n * hat Lx a n (cylU u 2) r + hat Lx a n (cylU u 1) r := by
  have cT := continuous_cylT h.continuous_G 2
  have cU := continuous_cylU h.continuous_u 2
  have cU1 := continuous_cylU h.continuous_u 1
  rw [← hat_const_mul, ← hat_T_aux (F' := fun q => r * cylT G 2 q + (-1) * cylU u 1 q) cU (by fun_prop) r
    (fun x ϑ => ?_) (fun x => ?_), hat_add (by fun_prop) (by fun_prop), hat_const_mul (-1)]
  · ring
  · have h1 := h.deriv_ϑ r x ϑ 1
    have h2 := h.deriv_ϑ r x ϑ 2
    have hc := (Real.hasDerivAt_cos ϑ).ofReal_comp
    have hs := (Real.hasDerivAt_sin ϑ).ofReal_comp.fun_neg
    refine ((hs.mul h1).add (hc.mul h2)).congr_deriv ?_
    simp only [cylT, cylU, rot, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    ring
  · simp only [cylU, cyl_pi, rot_pi]

theorem hat_D (h : IsSmoothPair Lx u G) (a : ℝ) (n : ℤ) (r : ℝ) :
    hat Lx a n (cylX G 0) r + hat Lx a n (cylR G 1) r + hat Lx a n (cylT G 2) r = 0 := by
  have c0 := continuous_cylX h.continuous_G 0
  have c1 := continuous_cylR h.continuous_G 1
  have c2 := continuous_cylT h.continuous_G 2
  rw [← hat_add c0 c1, ← hat_add (by fun_prop) c2]
  have : (fun q => cylX G 0 q + cylR G 1 q + cylT G 2 q) = fun _ => 0 := by
    funext q
    have h1 := h.divergence_eq_zero (cyl q)
    rw [Fin.sum_univ_three] at h1
    have h2 : (Real.sin q.2.2 : ℂ) ^ 2 + (Real.cos q.2.2 : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq q.2.2
    simp only [cylX, cylR, cylT, rot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h1 + (G (cyl q) 1 1 + G (cyl q) 2 2) * h2
  rw [this]
  simp [hat]

theorem hat_R (h : IsSmoothPair Lx u G) (a : ℝ) (n : ℤ) {r : ℝ} (hr : r ≤ 1) (i : Fin 3) :
    hat Lx a n (cylU u i) r = -∫ s in r..1, hat Lx a n (cylR G i) s := by
  have cR := continuous_cylR h.continuous_G i
  have cP := continuous_phase a n
  have h1 : ∀ p : ℝ × ℝ, cylU u i (r, p) = -∫ s in r..1, cylR G i (s, p) := by
    intro p
    have hd : ∀ s, HasDerivAt (fun s => cylU u i (s, p)) (cylR G i (s, p)) s := fun s =>
      hasDerivAt_rot (v := fun s => u (cyl (s, p))) (v' := fun s j => Real.cos p.2 * G (cyl (s, p)) 1 j +
        Real.sin p.2 * G (cyl (s, p)) 2 j) (fun i => h.deriv_r s p.1 p.2 i) p.2 i
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((by fun_prop : Continuous fun s => cylR G i (s, p)).intervalIntegrable _ _)]
    obtain ⟨ρ, hρ, hz⟩ := h.zero_near_wall
    have : u (cyl (1, p)) = 0 := funext fun i => hz 1 p.1 p.2 i hρ.le
    simp only [cylU, this]
    have h0 : rot p.2 0 i = 0 := by fin_cases i <;> simp [rot]
    rw [h0]
    ring
  have hint : Integrable (fun z : ℝ × ℝ × ℝ => phase a n z.2 * cylR G i z)
      ((volume.restrict (Ioc r 1)).prod (around Lx)) := by
    unfold around angular
    rw [Measure.prod_restrict, Measure.prod_restrict]
    have hc : Continuous fun z : ℝ × ℝ × ℝ => phase a n z.2 * cylR G i z := by fun_prop
    have h2 : IntegrableOn (fun z : ℝ × ℝ × ℝ => phase a n z.2 * cylR G i z)
        (Icc r 1 ×ˢ (Icc 0 Lx ×ˢ Icc (-π) π)) (volume.prod (volume.prod volume)) :=
      hc.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    exact h2.mono_set (prod_mono Ioc_subset_Icc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  unfold hat
  simp only [h1, mul_neg]
  rw [integral_neg, intervalIntegral.integral_of_le hr, integral_integral_swap hint]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  rw [intervalIntegral.integral_of_le hr, integral_const_mul]

end IsSmoothPair

end ShearStability.Pipe
