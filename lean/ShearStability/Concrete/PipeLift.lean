-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.PipeDensity
public import ShearStability.Mode.Setup

/-!
# Test modes as test fields of the pipe

A test mode `φ` has compact support in `(0, 1)`. The field with the rotated components `φ i (r) exp(i (a x + n ϑ))` is
smooth, because it vanishes near the axis. Its real and its imaginary part are test fields.
-/

@[expose] public section

namespace ShearStability.Pipe

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Real ComplexConjugate

/-- The coefficients of the mode with the wavenumbers `a` and `n`. -/
noncomputable def pipeCoeff (a : ℝ) (n : ℤ) : Mode.Coeff := ⟨0, 1, a, fun r => n / r, fun r => r⟩

/-- The distance from the axis. -/
noncomputable def dist (p : Point) : ℝ := √(p.2.1 ^ 2 + p.2.2 ^ 2)

/-- Cartesian components from the components along the stream, the radius and the angle. -/
noncomputable def unrot (c s : ℝ) (v : Fin 3 → ℂ) : Fin 3 → ℂ := ![v 0, c * v 1 - s * v 2, s * v 1 + c * v 2]

/-- The complex field of a test mode. -/
noncomputable def liftC (a : ℝ) (n : ℤ) (φ : ℝ → Fin 3 → ℂ) (p : Point) (i : Fin 3) : ℂ :=
  unrot (p.2.1 / dist p) (p.2.2 / dist p) (φ (dist p)) i *
    (Complex.exp (Complex.I * (a * p.1)) * ((p.2.1 / dist p : ℝ) + Complex.I * (p.2.2 / dist p : ℝ)) ^ n)

/-- The real part of the field of a test mode. -/
noncomputable def liftRe (a : ℝ) (n : ℤ) (φ : ℝ → Fin 3 → ℂ) (p : Point) : Vec :=
  WithLp.toLp 2 fun i => (liftC a n φ p i).re

/-- The imaginary part of the field of a test mode. -/
noncomputable def liftIm (a : ℝ) (n : ℤ) (φ : ℝ → Fin 3 → ℂ) (p : Point) : Vec :=
  WithLp.toLp 2 fun i => (liftC a n φ p i).im

theorem cplxU_lift (a : ℝ) (n : ℤ) (φ : ℝ → Fin 3 → ℂ) (p : Point) (i : Fin 3) :
    cplxU (liftRe a n φ) (liftIm a n φ) p i = liftC a n φ p i := by
  simp only [cplxU, liftRe, liftIm]
  rw [mul_comm, Complex.re_add_im]

theorem continuous_dist : Continuous dist := by unfold dist; fun_prop

theorem dist_cyl (q : ℝ × ℝ × ℝ) (h : 0 < q.1) : dist (cyl q) = q.1 := by
  have := height_cyl 0 q
  rw [abs_of_pos h] at this
  exact this

/-- The value of the field of a test mode in cylindrical coordinates. -/
theorem liftC_cyl (a : ℝ) (n : ℤ) (φ : ℝ → Fin 3 → ℂ) {r : ℝ} (hr : 0 < r) (x ϑ : ℝ) (i : Fin 3) :
    liftC a n φ (cyl (r, x, ϑ)) i =
      unrot (Real.cos ϑ) (Real.sin ϑ) (φ r) i * Complex.exp (Complex.I * (a * x + n * ϑ)) := by
  have h1 : dist (cyl (r, x, ϑ)) = r := dist_cyl _ hr
  have h2 : (cyl (r, x, ϑ)).2.1 / r = Real.cos ϑ := by simp only [cyl]; field_simp
  have h3 : (cyl (r, x, ϑ)).2.2 / r = Real.sin ϑ := by simp only [cyl]; field_simp
  have h4 : (cyl (r, x, ϑ)).1 = x := rfl
  simp only [liftC, h1, h2, h3, h4]
  congr 1
  have h5 : ((Real.cos ϑ : ℝ) : ℂ) + Complex.I * (Real.sin ϑ : ℝ) = Complex.exp (ϑ * Complex.I) := by
    rw [Complex.exp_mul_I]; push_cast; ring
  rw [h5, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  ring

/-! ## Smoothness -/

theorem contDiffAt_dist {p : Point} (hp : 0 < dist p) : ContDiffAt ℝ ∞ dist p := by
  have h0 : p.2.1 ^ 2 + p.2.2 ^ 2 ≠ 0 := fun h => by simp [dist, h] at hp
  have h1 : ContDiff ℝ ∞ fun p : Point => p.2.1 ^ 2 + p.2.2 ^ 2 := by fun_prop
  exact h1.contDiffAt.sqrt h0

theorem contDiffAt_liftC {a : ℝ} {n : ℤ} {φ : ℝ → Fin 3 → ℂ} (hφ : ContDiff ℝ ∞ φ) {p : Point} (hp : 0 < dist p)
    (i : Fin 3) : ContDiffAt ℝ ∞ (fun p => liftC a n φ p i) p := by
  have hd := contDiffAt_dist hp
  have h1 : ContDiffAt ℝ ∞ (fun p : Point => p.2.1 / dist p) p :=
    ContDiffAt.div (by fun_prop) hd hp.ne'
  have h2 : ContDiffAt ℝ ∞ (fun p : Point => p.2.2 / dist p) p :=
    ContDiffAt.div (by fun_prop) hd hp.ne'
  have ofR : ∀ {f : Point → ℝ}, ContDiffAt ℝ ∞ f p → ContDiffAt ℝ ∞ (fun p => (f p : ℂ)) p := fun hf =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hf
  have h3 : ∀ j, ContDiffAt ℝ ∞ (fun p => φ (dist p) j) p := fun j =>
    ((contDiff_pi.1 hφ j).contDiffAt).comp p hd
  have h4 : ContDiffAt ℝ ∞ (fun p => unrot (p.2.1 / dist p) (p.2.2 / dist p) (φ (dist p)) i) p := by
    fin_cases i
    · exact h3 0
    · exact ((ofR h1).mul (h3 1)).sub ((ofR h2).mul (h3 2))
    · exact ((ofR h2).mul (h3 1)).add ((ofR h1).mul (h3 2))
  have h5 : ContDiffAt ℝ ∞ (fun p : Point => Complex.exp (Complex.I * (a * p.1))) p := by
    have : ContDiffAt ℝ ∞ (fun p : Point => (p.1 : ℂ)) p := ofR (by fun_prop)
    fun_prop
  have h6 : ContDiffAt ℝ ∞ (fun p : Point =>
      ((p.2.1 / dist p : ℝ) + Complex.I * (p.2.2 / dist p : ℝ) : ℂ)) p :=
    (ofR h1).add (contDiffAt_const.mul (ofR h2))
  have h7 : ((p.2.1 / dist p : ℝ) + Complex.I * (p.2.2 / dist p : ℝ) : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re, Complex.add_im, Complex.mul_im, one_mul, zero_add,
      Complex.zero_im] at hre him
    have k1 : p.2.1 = 0 := by simpa [hp.ne'] using hre
    have k2 : p.2.2 = 0 := by simpa [hp.ne'] using him
    simp [dist, k1, k2] at hp
  have h8 : ContDiffAt ℝ ∞ (fun z : ℂ => z ^ n) ((p.2.1 / dist p : ℝ) + Complex.I * (p.2.2 / dist p : ℝ) : ℂ) :=
    ((analyticAt_id (𝕜 := ℝ)).zpow (n := n) h7).contDiffAt
  exact h4.mul (h5.mul (ContDiffAt.comp (g := fun z : ℂ => z ^ n) p h8 h6))

variable {a : ℝ} {n : ℤ} {φ : ℝ → Fin 3 → ℂ}

theorem liftC_eq_zero {p : Point} (h : φ (dist p) = 0) (i : Fin 3) : liftC a n φ p i = 0 := by
  have : unrot (p.2.1 / dist p) (p.2.2 / dist p) (0 : Fin 3 → ℂ) i = 0 := by fin_cases i <;> simp [unrot]
  simp only [liftC, h, this, zero_mul]

theorem eventually_liftC_eq_zero (h : (pipeCoeff a n).IsTest φ) {p : Point} (hp : ¬ 0 < dist p) :
    ∀ᶠ p' in 𝓝 p, ∀ i, liftC a n φ p' i = 0 := by
  obtain ⟨y₁, y₂, h1, h2, h3⟩ := h.support
  have h0 : dist p < y₁ := (not_lt.1 hp).trans_lt h1
  filter_upwards [continuous_dist.continuousAt.eventually (gt_mem_nhds h0)] with p' hp' i
  exact liftC_eq_zero (h3 _ fun hm => absurd hm.1 (not_le.2 hp')) i

theorem contDiff_liftC (h : (pipeCoeff a n).IsTest φ) (i : Fin 3) : ContDiff ℝ ∞ fun p => liftC a n φ p i := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : 0 < dist p
  · exact contDiffAt_liftC h.smooth hp i
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_liftC_eq_zero h hp] with p' hp'
    exact hp' i

theorem contDiff_liftRe (h : (pipeCoeff a n).IsTest φ) : ContDiff ℝ ∞ (liftRe a n φ) :=
  (contDiff_piLp 2).2 fun i => Complex.reCLM.contDiff.comp (contDiff_liftC h i)

theorem contDiff_liftIm (h : (pipeCoeff a n).IsTest φ) : ContDiff ℝ ∞ (liftIm a n φ) :=
  (contDiff_piLp 2).2 fun i => Complex.imCLM.contDiff.comp (contDiff_liftC h i)

/-! ## The gradient in the rotating frame -/

/-- The phase `exp(i (a x + n ϑ))`. -/
noncomputable def wave (a : ℝ) (n : ℤ) (p : ℝ × ℝ) : ℂ := Complex.exp (Complex.I * (a * p.1 + n * p.2))

theorem conj_wave (a : ℝ) (n : ℤ) (p : ℝ × ℝ) : conj (wave a n p) = phase a n p := by
  unfold wave phase
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- The complex gradient of the field of a test mode. -/
noncomputable def liftG (a : ℝ) (n : ℤ) (φ : ℝ → Fin 3 → ℂ) : Point → Fin 3 → Fin 3 → ℂ :=
  cplxG (gradient (liftRe a n φ)) (gradient (liftIm a n φ))

theorem rot_unrot (ϑ : ℝ) (v : Fin 3 → ℂ) (c : ℂ) (i : Fin 3) :
    rot ϑ (fun j => unrot (Real.cos ϑ) (Real.sin ϑ) v j * c) i = v i * c := by
  have h2 : (Real.sin ϑ : ℂ) ^ 2 + (Real.cos ϑ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq ϑ
  fin_cases i
  · simp [rot, unrot]
  · simp only [rot, unrot, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (v 1 * c) * h2
  · simp only [rot, unrot, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (v 2 * c) * h2

theorem cylU_lift (h : (pipeCoeff a n).IsTest φ) {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) (i : Fin 3) :
    cylU (cplxU (liftRe a n φ) (liftIm a n φ)) i (r, p) = φ r i * wave a n p := by
  have h1 : cplxU (liftRe a n φ) (liftIm a n φ) (cyl (r, p)) =
      fun j => unrot (Real.cos p.2) (Real.sin p.2) (φ r) j * wave a n p := by
    funext j
    rw [cplxU_lift]
    exact liftC_cyl a n φ hr p.1 p.2 j
  simp only [cylU, h1]
  exact rot_unrot _ _ _ _

theorem differentiableAt_lift (h : (pipeCoeff a n).IsTest φ) :
    (∀ i p, DifferentiableAt ℝ (fun x => liftRe a n φ x i) p) ∧
      ∀ i p, DifferentiableAt ℝ (fun x => liftIm a n φ x i) p :=
  ⟨fun i _ => (((contDiff_piLp 2).1 (contDiff_liftRe h) i).differentiable (by simp)).differentiableAt,
    fun i _ => (((contDiff_piLp 2).1 (contDiff_liftIm h) i).differentiable (by simp)).differentiableAt⟩

theorem hasDerivAt_wave_x (a : ℝ) (n : ℤ) (x ϑ : ℝ) :
    HasDerivAt (fun t : ℝ => wave a n (t, ϑ)) (Complex.I * a * wave a n (x, ϑ)) x := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * (a * t + n * ϑ)) (Complex.I * a) x := by
    have := (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (a : ℂ)).add_const (n * ϑ : ℂ)).const_mul Complex.I
    simpa using this
  exact h1.cexp.congr_deriv (mul_comm _ _)

theorem hasDerivAt_wave_ϑ (a : ℝ) (n : ℤ) (x ϑ : ℝ) :
    HasDerivAt (fun t : ℝ => wave a n (x, t)) (Complex.I * n * wave a n (x, ϑ)) ϑ := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * (a * x + n * t)) (Complex.I * n) ϑ := by
    have := (((Complex.ofRealCLM.hasDerivAt (x := ϑ)).const_mul (n : ℂ)).const_add (a * x : ℂ)).const_mul Complex.I
    simpa using this
  exact h1.cexp.congr_deriv (mul_comm _ _)

theorem cplxU_lift_cyl (a : ℝ) (n : ℤ) (φ : ℝ → Fin 3 → ℂ) {r : ℝ} (hr : 0 < r) (x ϑ : ℝ) (i : Fin 3) :
    cplxU (liftRe a n φ) (liftIm a n φ) (cyl (r, x, ϑ)) i =
      unrot (Real.cos ϑ) (Real.sin ϑ) (φ r) i * wave a n (x, ϑ) := by
  rw [cplxU_lift]
  exact liftC_cyl a n φ hr x ϑ i

theorem cylX_lift (h : (pipeCoeff a n).IsTest φ) {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) (i : Fin 3) :
    cylX (liftG a n φ) i (r, p) = Complex.I * a * φ r i * wave a n p := by
  obtain ⟨x, ϑ⟩ := p
  have h1 : liftG a n φ (cyl (r, x, ϑ)) 0 =
      fun j => unrot (Real.cos ϑ) (Real.sin ϑ) (φ r) j * (Complex.I * a * wave a n (x, ϑ)) := by
    funext j
    have d := hasDerivAt_cplxU_x (differentiableAt_lift h).1 (differentiableAt_lift h).2 r x ϑ j
    simp only [cplxU_lift_cyl a n φ hr] at d
    exact d.unique ((hasDerivAt_wave_x a n x ϑ).const_mul _)
  simp only [cylX, h1]
  rw [rot_unrot]
  ring

theorem hasDerivAt_mode (h : (pipeCoeff a n).IsTest φ) (r : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => φ t i) (deriv (fun t => φ t i) r) r :=
  (((contDiff_pi.1 h.smooth i).differentiable (by simp)).differentiableAt).hasDerivAt

theorem cylR_lift (h : (pipeCoeff a n).IsTest φ) {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) (i : Fin 3) :
    cylR (liftG a n φ) i (r, p) = deriv (fun t => φ t i) r * wave a n p := by
  obtain ⟨x, ϑ⟩ := p
  have h1 : (fun j => Real.cos ϑ * liftG a n φ (cyl (r, x, ϑ)) 1 j + Real.sin ϑ * liftG a n φ (cyl (r, x, ϑ)) 2 j) =
      fun j => unrot (Real.cos ϑ) (Real.sin ϑ) (fun j => deriv (fun t => φ t j) r) j * wave a n (x, ϑ) := by
    funext j
    have d := hasDerivAt_cplxU_r (differentiableAt_lift h).1 (differentiableAt_lift h).2 r x ϑ j
    refine d.unique (HasDerivAt.congr_of_eventuallyEq
      (f := fun t => unrot (Real.cos ϑ) (Real.sin ϑ) (φ t) j * wave a n (x, ϑ)) ?_ ?_)
    · refine HasDerivAt.mul_const ?_ _
      have e := hasDerivAt_mode h r
      fin_cases j
      · exact e 0
      · exact ((e 1).const_mul _).fun_sub ((e 2).const_mul _)
      · exact ((e 1).const_mul _).fun_add ((e 2).const_mul _)
    · filter_upwards [lt_mem_nhds hr] with t ht
      exact cplxU_lift_cyl a n φ ht x ϑ j
  simp only [cylR, h1]
  exact rot_unrot _ _ _ _

/-- The angular derivative of the rotated components of a mode. -/
noncomputable def angularMode (n : ℤ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![Complex.I * n * v 0, Complex.I * n * v 1 - v 2, Complex.I * n * v 2 + v 1]

theorem cylT_lift (h : (pipeCoeff a n).IsTest φ) {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) (i : Fin 3) :
    cylT (liftG a n φ) i (r, p) = angularMode n (φ r) i / r * wave a n p := by
  obtain ⟨x, ϑ⟩ := p
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 : (fun j => -Real.sin ϑ * liftG a n φ (cyl (r, x, ϑ)) 1 j + Real.cos ϑ * liftG a n φ (cyl (r, x, ϑ)) 2 j) =
      fun j => unrot (Real.cos ϑ) (Real.sin ϑ) (angularMode n (φ r)) j * (wave a n (x, ϑ) / r) := by
    funext j
    have d := hasDerivAt_cplxU_ϑ (differentiableAt_lift h).1 (differentiableAt_lift h).2 r x ϑ j
    simp only [cplxU_lift_cyl a n φ hr] at d
    have hc := (Real.hasDerivAt_cos ϑ).ofReal_comp
    have hs := (Real.hasDerivAt_sin ϑ).ofReal_comp
    have hw := hasDerivAt_wave_ϑ a n x ϑ
    have key : r * (-Real.sin ϑ * liftG a n φ (cyl (r, x, ϑ)) 1 j + Real.cos ϑ * liftG a n φ (cyl (r, x, ϑ)) 2 j) =
        unrot (Real.cos ϑ) (Real.sin ϑ) (angularMode n (φ r)) j * wave a n (x, ϑ) := by
      refine d.unique ?_
      fin_cases j
      · refine (hw.const_mul (φ r 0)).congr_deriv ?_
        simp only [unrot, angularMode, Fin.zero_eta, Matrix.cons_val_zero]
        ring
      · refine (((hc.mul_const (φ r 1)).fun_sub (hs.mul_const (φ r 2))).fun_mul hw).congr_deriv ?_
        simp only [unrot, angularMode, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val]
        push_cast
        ring
      · refine (((hs.mul_const (φ r 1)).fun_add (hc.mul_const (φ r 2))).fun_mul hw).congr_deriv ?_
        simp only [unrot, angularMode, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val]
        push_cast
        ring
    rw [← mul_div_assoc, ← key]
    field_simp
  simp only [cylT, h1]
  rw [rot_unrot]
  ring

/-! ## The fields are test fields -/

theorem trace_frame (G : Point → Fin 3 → Fin 3 → ℂ) (q : ℝ × ℝ × ℝ) :
    ∑ j, G (cyl q) j j = cylX G 0 q + cylR G 1 q + cylT G 2 q := by
  have h2 : (Real.sin q.2.2 : ℂ) ^ 2 + (Real.cos q.2.2 : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq q.2.2
  rw [Fin.sum_univ_three]
  simp only [cylX, cylR, cylT, rot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination -(G (cyl q) 1 1 + G (cyl q) 2 2) * h2

theorem exists_cyl {p : Point} (hp : 0 < dist p) : ∃ x ϑ, cyl (dist p, x, ϑ) = p := by
  refine ⟨p.1, Complex.arg ⟨p.2.1, p.2.2⟩, ?_⟩
  have h1 : ‖(⟨p.2.1, p.2.2⟩ : ℂ)‖ = dist p := by
    rw [Complex.norm_def, Complex.normSq_mk, dist]; congr 1; ring
  have h2 := Complex.norm_mul_cos_arg (⟨p.2.1, p.2.2⟩ : ℂ)
  have h3 := Complex.norm_mul_sin_arg (⟨p.2.1, p.2.2⟩ : ℂ)
  rw [h1] at h2 h3
  simp only [cyl, h2, h3]

theorem mode_divergence (h : (pipeCoeff a n).IsTest φ) {r : ℝ} (hr : 0 < r) :
    Complex.I * a * φ r 0 + deriv (fun t => φ t 1) r + angularMode n (φ r) 2 / r = 0 := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  by_cases h1 : r < 1
  · have h2 := h.divergence_eq_zero r hr h1
    have h3 : deriv (fun t : ℝ => (((pipeCoeff a n).ρ t : ℝ) : ℂ) * φ t 1) r =
        φ r 1 + r * deriv (fun t => φ t 1) r := by
      have := ((hasDerivAt_id r).ofReal_comp).fun_mul (hasDerivAt_mode h r 1)
      refine this.deriv.trans ?_
      simp
    rw [h3] at h2
    simp only [pipeCoeff, angularMode, Matrix.cons_val] at h2 ⊢
    push_cast at h2
    field_simp at h2 ⊢
    linear_combination h2
  · obtain ⟨y₁, y₂, k1, k2, k3⟩ := h.support
    have k2' : y₂ < 1 := k2
    have h2 : φ =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [lt_mem_nhds (k2'.trans_le (not_lt.1 h1))] with t ht
      exact k3 t fun hm => absurd hm.2 (not_le.2 ht)
    have h3 : deriv (fun t => φ t 1) r = 0 := by
      have : (fun t => φ t 1) =ᶠ[𝓝 r] fun _ => (0 : ℂ) := by
        filter_upwards [h2] with t ht
        rw [ht]; rfl
      rw [this.deriv_eq]; simp
    have h4 : φ r = 0 := h2.self_of_nhds
    simp [h3, h4, angularMode]

theorem liftG_trace (h : (pipeCoeff a n).IsTest φ) (p : Point) : ∑ j, liftG a n φ p j j = 0 := by
  by_cases hp : 0 < dist p
  · obtain ⟨x, ϑ, he⟩ := exists_cyl hp
    rw [← he, trace_frame, cylX_lift h hp, cylR_lift h hp, cylT_lift h hp, ← add_mul, ← add_mul, mode_divergence h hp,
      zero_mul]
  · have hz := eventually_liftC_eq_zero h hp
    have g0 : ∀ j i, gradient (liftRe a n φ) p (j, i) = 0 ∧ gradient (liftIm a n φ) p (j, i) = 0 := by
      intro j i
      have e1 : (fun x => liftRe a n φ x i) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hz] with x hx
        simp [liftRe, hx i]
      have e2 : (fun x => liftIm a n φ x i) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hz] with x hx
        simp [liftIm, hx i]
      rw [gradient_apply, gradient_apply]
      unfold partialD
      rw [e1.fderiv_eq, e2.fderiv_eq]
      simp
    simp [liftG, cplxG, g0]

theorem isTestField_lift {Lx : ℝ} (hLx : 0 < Lx) {m : ℤ} (h : (pipeCoeff (2 * π * m / Lx) n).IsTest φ) :
    IsTestField (.pipe Lx) (liftRe (2 * π * m / Lx) n φ) ∧ IsTestField (.pipe Lx) (liftIm (2 * π * m / Lx) n φ) := by
  set a := 2 * π * m / Lx with ha
  have hper : ∀ p i, liftC a n φ (p + (Lx, 0, 0)) i = liftC a n φ p i := by
    intro p i
    have h1 : dist (p + (Lx, 0, 0)) = dist p := by simp [dist]
    have h2 : Complex.exp (Complex.I * (a * ((p + (Lx, 0, 0) : Point).1 : ℝ))) =
        Complex.exp (Complex.I * (a * p.1)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨m, ?_⟩
      have : (Lx : ℂ) ≠ 0 := by exact_mod_cast hLx.ne'
      rw [ha]
      simp only [Prod.fst_add]
      push_cast
      field_simp
    simp only [liftC, h1, h2]
    simp
  have hdiv : ∀ p, (∑ j, gradient (liftRe a n φ) p (j, j)) = 0 ∧ (∑ j, gradient (liftIm a n φ) p (j, j)) = 0 := by
    intro p
    have h1 := liftG_trace h p
    simp only [liftG, cplxG, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum] at h1
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    constructor
    · simpa using hre
    · simpa using him
  have hwall : ∃ ρ < 1, ∀ p i, ρ ≤ (Domain.pipe Lx).height p → liftC a n φ p i = 0 := by
    obtain ⟨y₁, y₂, k1, k2, k3⟩ := h.support
    have k2' : y₂ < 1 := k2
    refine ⟨(y₂ + 1) / 2, by linarith, fun p i hp => liftC_eq_zero (k3 _ fun hm => ?_) i⟩
    have h1 : (y₂ + 1) / 2 ≤ dist p := hp
    linarith [hm.2]
  constructor
  · refine ⟨contDiff_liftRe h, fun p => ?_, fun p => (hdiv p).1, ?_⟩
    · simp only [liftRe, hper]
    · obtain ⟨ρ, hρ, hz⟩ := hwall
      refine ⟨ρ, hρ, fun p hp => ?_⟩
      simp only [liftRe, hz p _ hp, Complex.zero_re]
      rfl
  · refine ⟨contDiff_liftIm h, fun p => ?_, fun p => (hdiv p).2, ?_⟩
    · simp only [liftIm, hper]
    · obtain ⟨ρ, hρ, hz⟩ := hwall
      refine ⟨ρ, hρ, fun p hp => ?_⟩
      simp only [liftIm, hz p _ hp, Complex.zero_im]
      rfl

end ShearStability.Pipe
