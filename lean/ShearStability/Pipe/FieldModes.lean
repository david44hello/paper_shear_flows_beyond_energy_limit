-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Components

/-!
# The modes of a pipe field

The Fourier coefficients of a test field are modes with the wave numbers `2 π n₁ / L` and `n₂`, and the energy of the field is the sum of the energies of its modes.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Filter Topology Pipe Fourier Cert
open scoped ContDiff ComplexConjugate Interval

variable {L : ℝ} {u : Point → Vec}

/-- The coefficient of a real function. -/
noncomputable def co (L : ℝ) (f : Point → ℝ) (n : ℤ × ℤ) (r : ℝ) : ℂ := coeff L (2 * Real.pi) (fun p => ((f p : ℝ) : ℂ)) n r

/-- The components of a mode; the angular one is multiplied by `i`. -/
noncomputable def mU (L : ℝ) (u : Point → Vec) (n : ℤ × ℤ) (r : ℝ) : ℂ := co L (cu u 0) n r
noncomputable def mV (L : ℝ) (u : Point → Vec) (n : ℤ × ℤ) (r : ℝ) : ℂ := co L (cu u 1) n r
noncomputable def mW (L : ℝ) (u : Point → Vec) (n : ℤ × ℤ) (r : ℝ) : ℂ := Complex.I * co L (cu u 2) n r

theorem two_pi_pos : 0 < 2 * Real.pi := by positivity

theorem contDiff_co {f : Point → ℝ} (hf : IsBoxField L (2 * Real.pi) fun p => ((f p : ℝ) : ℂ)) (n : ℤ × ℤ) : ContDiff ℝ 1 (co L f n) := (contDiff_coeff hf n).of_le (by simp)

theorem zero_co {f : Point → ℝ} (hf : IsBoxField L (2 * Real.pi) fun p => ((f p : ℝ) : ℂ)) (n : ℤ × ℤ) : ZeroNearWalls (co L f n) := by
  obtain ⟨ρ, hρ, h⟩ := hf.zero_near_walls
  exact ⟨ρ, hρ, fun y hy => coeff_eq_zero (fun p hp => h p (by rw [hp]; exact hy)) n⟩

/-- Parseval's equation for real functions, with a weight that depends on the radius. -/
theorem hasSum_co (hL : 0 < L) {f g : Point → ℝ} (hf : IsBoxField L (2 * Real.pi) fun p => ((f p : ℝ) : ℂ)) (hg : IsBoxField L (2 * Real.pi) fun p => ((g p : ℝ) : ℂ))
    {w : ℝ → ℝ} (hw : Continuous w) : HasSum (fun n => ∫ y in (-1 : ℝ)..1, w y * (co L f n y * conj (co L g n y)).re) (meanBox L (2 * Real.pi) fun p => w p.2.1 * (f p * g p)) := by
  have h := Complex.hasSum_re (hasSum_coeff hL two_pi_pos hf hg hw)
  have e1 : (((L * (2 * Real.pi))⁻¹ : ℝ) * ∫ p in (Domain.channel L (2 * Real.pi)).cell, (w p.2.1 : ℂ) * ((f p : ℂ) * conj (g p : ℂ)) : ℂ).re =
      meanBox L (2 * Real.pi) fun p => w p.2.1 * (f p * g p) := by
    have e2 : ∀ p : Point, (w p.2.1 : ℂ) * ((f p : ℂ) * conj (g p : ℂ)) = ((w p.2.1 * (f p * g p) : ℝ) : ℂ) := fun p => by rw [Complex.conj_ofReal]; push_cast; ring
    simp only [e2, integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, meanBox]
  rw [e1] at h
  refine h.congr_fun fun n => ?_
  have hcont : Continuous fun y => (w y : ℂ) * (co L f n y * conj (co L g n y)) :=
    (Complex.continuous_ofReal.comp hw).mul ((contDiff_co hf n).continuous.mul (Complex.continuous_conj.comp (contDiff_co hg n).continuous))
  have e3 := Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) (-1) 1)
  simp only [Complex.reCLM_apply] at e3
  refine Eq.trans ?_ e3
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [Complex.re_ofReal_mul]

/-- A weight with the factor `max r 0` only sees the radius. -/
theorem integral_max {h : ℝ → ℝ} (hh : Continuous h) : ∫ y in (-1 : ℝ)..1, max y 0 * h y = ∫ y in (0 : ℝ)..1, y * h y := by
  have c : Continuous fun y => max y 0 * h y := (continuous_id.max continuous_const).mul hh
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (-1) 0) (c.intervalIntegrable 0 1)]
  have z : ∫ y in (-1 : ℝ)..0, max y 0 * h y = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    simp [max_eq_right hy.2]
  rw [z, zero_add]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le zero_le_one] at hy
  simp only [max_eq_left hy.1]

/-! ## The coefficients of the gradient -/

theorem fderiv_line {f : Point → ℝ} (hf : ContDiff ℝ ∞ f) {x r ϑ d : ℝ} : (HasDerivAt (fun t => f (t, r, ϑ)) d x → fderiv ℝ (fun p => ((f p : ℝ) : ℂ)) (x, r, ϑ) (axis 0) = d) ∧
    (HasDerivAt (fun t => f (x, t, ϑ)) d r → fderiv ℝ (fun p => ((f p : ℝ) : ℂ)) (x, r, ϑ) (axis 1) = d) ∧
    (HasDerivAt (fun t => f (x, r, t)) d ϑ → fderiv ℝ (fun p => ((f p : ℝ) : ℂ)) (x, r, ϑ) (axis 2) = d) := by
  have hd := ((hf.differentiable (by simp)) (x, r, ϑ)).hasFDerivAt
  have e : fderiv ℝ (fun p => ((f p : ℝ) : ℂ)) (x, r, ϑ) = Complex.ofRealCLM.comp (fderiv ℝ f (x, r, ϑ)) := (Complex.ofRealCLM.hasFDerivAt.comp _ hd).fderiv
  rw [e]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' := hd.comp_hasDerivAt x ((hasDerivAt_id x).prodMk ((hasDerivAt_const x r).prodMk (hasDerivAt_const x ϑ)))
    exact congrArg Complex.ofReal (h'.unique h)
  · have h' := hd.comp_hasDerivAt r ((hasDerivAt_const r x).prodMk ((hasDerivAt_id r).prodMk (hasDerivAt_const r ϑ)))
    exact congrArg Complex.ofReal (h'.unique h)
  · have h' := hd.comp_hasDerivAt ϑ ((hasDerivAt_const ϑ x).prodMk ((hasDerivAt_const ϑ r).prodMk (hasDerivAt_id ϑ)))
    exact congrArg Complex.ofReal (h'.unique h)

theorem co_add {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) (n : ℤ × ℤ) (r : ℝ) : co L (fun p => f p + g p) n r = co L f n r + co L g n r := by
  have := coeff_add (P₁ := L) (P₂ := 2 * Real.pi) (Complex.continuous_ofReal.comp hf) (Complex.continuous_ofReal.comp hg) n r
  simpa [co, Function.comp_def] using this

theorem co_radius (f : Point → ℝ) (n : ℤ × ℤ) (r : ℝ) : co L (fun p => p.2.1 * f p) n r = r * co L f n r := by
  have := coeff_const_mul (P₁ := L) (P₂ := 2 * Real.pi) (r : ℂ) (fun p => ((f p : ℝ) : ℂ)) n r
  rw [co, co, ← this]
  simp only [Complex.ofReal_mul]
  rfl

theorem co_neg (f : Point → ℝ) (n : ℤ × ℤ) (r : ℝ) : co L (fun p => -f p) n r = -co L f n r := by
  have := coeff_const_mul (P₁ := L) (P₂ := 2 * Real.pi) (-1 : ℂ) (fun p => ((f p : ℝ) : ℂ)) n r
  simpa [co] using this

theorem co_zero (n : ℤ × ℤ) (r : ℝ) : co L (fun _ => 0) n r = 0 := by
  have := coeff_const_mul (P₁ := L) (P₂ := 2 * Real.pi) (0 : ℂ) (fun _ => (0 : ℂ)) n r
  simpa [co] using this

/-- The coefficients of the nine components of the gradient. -/
theorem co_cg (hL : 0 < L) (hu : IsTestField (.pipe L) u) (n : ℤ × ℤ) (i : Fin 3) (r : ℝ) :
    co L (cg u 0 i) n r = Complex.I * (2 * Real.pi * n.1 / L : ℝ) * co L (cu u i) n r ∧ deriv (co L (cu u i) n) r = co L (cg u 1 i) n r ∧
    r * co L (cg u 2 i) n r + (![0, co L (cu u 2) n r, -co L (cu u 1) n r] : Fin 3 → ℂ) i = Complex.I * n.2 * co L (cu u i) n r := by
  have hb := isBoxField_cu hu i
  have hs := contDiff_cu hu i
  refine ⟨?_, ?_, ?_⟩
  · rw [co, co, ← coeff_deriv_stream hL two_pi_pos hb]
    congr 1; funext p
    exact ((fderiv_line hs).1 (hasDerivAt_cu hu i p.1 p.2.1 p.2.2).1).symm
  · rw [show co L (cu u i) n = coeff L (2 * Real.pi) (fun p => ((cu u i p : ℝ) : ℂ)) n from rfl, deriv_coeff hb, co]
    congr 1; funext p
    exact (fderiv_line hs).2.1 (hasDerivAt_cu hu i p.1 p.2.1 p.2.2).2.1
  · have h := coeff_deriv_span hL two_pi_pos hb n r
    have e : (2 * Real.pi * n.2 / (2 * Real.pi) : ℝ) = n.2 := by field_simp
    rw [e, show (fun p => fderiv ℝ (fun p => ((cu u i p : ℝ) : ℂ)) p (axis 2)) =
      fun p => (((fun p => p.2.1 * cg u 2 i p + (![0, cu u 2 p, -cu u 1 p] : Fin 3 → ℝ) i) p : ℝ) : ℂ) from
        funext fun p => (fderiv_line hs).2.2 (hasDerivAt_cu hu i p.1 p.2.1 p.2.2).2.2] at h
    have c1 : Continuous fun p : Point => p.2.1 * cg u 2 i p := (continuous_fst.comp continuous_snd).mul (contDiff_cg hu 2 i).continuous
    have k : co L (fun p => p.2.1 * cg u 2 i p + (![0, cu u 2 p, -cu u 1 p] : Fin 3 → ℝ) i) n r =
        r * co L (cg u 2 i) n r + (![0, co L (cu u 2) n r, -co L (cu u 1) n r] : Fin 3 → ℂ) i := by
      match i with
      | 0 => rw [co_add c1 (by exact continuous_const), co_radius]; exact congrArg _ (co_zero n r)
      | 1 => rw [co_add c1 (by exact (contDiff_cu hu 2).continuous), co_radius]; rfl
      | 2 => rw [co_add c1 (by exact (contDiff_cu hu 1).continuous.neg), co_radius]; exact congrArg _ (co_neg _ n r)
    rw [← k]
    refine h.trans ?_
    push_cast
    rfl

/-- **The coefficients of a test field are modes of the pipe.** -/
theorem isPipeMode (hL : 0 < L) (hu : IsTestField (.pipe L) u) (n : ℤ × ℤ) : IsPipeMode (2 * Real.pi * n.1 / L) n.2 (mU L u n) (mV L u n) (mW L u n) := by
  have g0 := fun r => co_cg hL hu n 0 r
  have g1 := fun r => co_cg hL hu n 1 r
  have g2 := fun r => co_cg hL hu n 2 r
  have ax : ∀ (i : Fin 3), (![0, co L (cu u 2) n 0, -co L (cu u 1) n 0] : Fin 3 → ℂ) i = Complex.I * n.2 * co L (cu u i) n 0 := fun i => by
    have h := (co_cg hL hu n i 0).2.2
    simpa using h
  have a0 : (0 : ℂ) = Complex.I * n.2 * co L (cu u 0) n 0 := ax 0
  have a1 : co L (cu u 2) n 0 = Complex.I * n.2 * co L (cu u 1) n 0 := ax 1
  have a2 : -co L (cu u 1) n 0 = Complex.I * n.2 * co L (cu u 2) n 0 := ax 2
  have I2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have sq : n.2 ≠ 1 → n.2 ≠ -1 → co L (cu u 1) n 0 = 0 := fun h1 h2 => by
    rw [a1] at a2
    have h3 : co L (cu u 1) n 0 * (((n.2 - 1 : ℤ) : ℂ) * ((n.2 + 1 : ℤ) : ℂ)) = 0 := by
      push_cast; linear_combination a2 + n.2 ^ 2 * co L (cu u 1) n 0 * I2
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd (by exact_mod_cast h) (sub_ne_zero.2 h1)
      · exact absurd (show n.2 + 1 = 0 by exact_mod_cast h) (by omega)
  exact {
    smooth_U := contDiff_co (isBoxField_cu hu 0) n
    smooth_V := contDiff_co (isBoxField_cu hu 1) n
    smooth_W := contDiff_const.mul (contDiff_co (isBoxField_cu hu 2) n)
    zero_U := zero_co (isBoxField_cu hu 0) n
    zero_V := zero_co (isBoxField_cu hu 1) n
    zero_W := (zero_co (isBoxField_cu hu 2) n).map (mul_zero _)
    div := fun r => by
      have h : co L (fun p => cg u 0 0 p + cg u 1 1 p + cg u 2 2 p) n r = 0 := by
        rw [show (fun p => cg u 0 0 p + cg u 1 1 p + cg u 2 2 p) = fun _ => 0 from funext (cg_trace hu)]; exact co_zero n r
      have c01 : Continuous fun p => cg u 0 0 p + cg u 1 1 p := (contDiff_cg hu 0 0).continuous.add (contDiff_cg hu 1 1).continuous
      rw [co_add c01 (contDiff_cg hu 2 2).continuous,
        co_add (contDiff_cg hu 0 0).continuous (contDiff_cg hu 1 1).continuous] at h
      have h0 := (g0 r).1
      have h1 : deriv (mV L u n) r = co L (cg u 1 1) n r := (g1 r).2.1
      have h2 : (r : ℂ) * co L (cg u 2 2) n r + -co L (cu u 1) n r = Complex.I * n.2 * co L (cu u 2) n r := (g2 r).2.2
      rw [h1]
      simp only [mU, mV, mW]
      linear_combination r * h - r * h0 - h2
    axis_U := fun h => by
      have : Complex.I * (n.2 : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
      exact (mul_eq_zero.1 a0.symm).resolve_left this
    axis_V := sq
    axis_W := fun h1 h2 => by rw [mW, a1, sq h1 h2]; ring
    axis_one := fun h => by
      rw [mW, mV, a1, h]
      push_cast
      linear_combination co L (cu u 1) n 0 * I2 }

/-- The density of the energy of a mode. -/
noncomputable def modeDens (L ν : ℝ) (T Sx Sp : ℝ → ℝ) (u : Point → Vec) (n : ℤ × ℤ) (r : ℝ) : ℝ :=
  r * (ν * ∑ j, ∑ i, ‖co L (cg u j i) n r‖ ^ 2 + (T r * (co L (cu u 0) n r * conj (co L (cu u 1) n r)).re - Sx r * ‖co L (cu u 0) n r‖ ^ 2 -
    Sp r * (‖co L (cu u 1) n r‖ ^ 2 + ‖co L (cu u 2) n r‖ ^ 2)))

variable {ν : ℝ} {T Sx Sp : ℝ → ℝ}

theorem continuous_co {f : Point → ℝ} (hf : IsBoxField L (2 * Real.pi) fun p => ((f p : ℝ) : ℂ)) (n : ℤ × ℤ) : Continuous (co L f n) := (contDiff_co hf n).continuous

theorem continuous_modeDens (hu : IsTestField (.pipe L) u) (hT : Continuous T) (hx : Continuous Sx) (hp : Continuous Sp) (n : ℤ × ℤ) :
    Continuous (modeDens L ν T Sx Sp u n) := by
  have c := fun i => continuous_co (isBoxField_cu hu i) n
  have g := fun j i => continuous_co (isBoxField_cg hu j i) n
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  refine continuous_id.mul ((continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => (g j i).norm.pow 2)).add ?_)
  exact ((hT.mul (Complex.continuous_re.comp (c0.mul (Complex.continuous_conj.comp c1)))).sub (hx.mul (c0.norm.pow 2))).sub (hp.mul ((c1.norm.pow 2).add (c2.norm.pow 2)))

theorem radForm_modeDens (hL : 0 < L) (hu : IsTestField (.pipe L) u) (n : ℤ × ℤ) (r : ℝ) :
    r * modeDens L ν T Sx Sp u n r = radForm ν T Sx Sp (2 * Real.pi * n.1 / L) n.2 (mU L u n) (mV L u n) (mW L u n) r := by
  have g := fun i => co_cg hL hu n i r
  have d0 : deriv (mU L u n) r = co L (cg u 1 0) n r := (g 0).2.1
  have d1 : deriv (mV L u n) r = co L (cg u 1 1) n r := (g 1).2.1
  have d2 : deriv (mW L u n) r = Complex.I * co L (cg u 1 2) n r := by
    rw [← (g 2).2.1]
    exact ((((contDiff_co (isBoxField_cu hu 2) n).differentiable (by norm_num)) r).hasDerivAt.const_mul Complex.I).deriv
  have t0 : r * co L (cg u 2 0) n r = Complex.I * (n.2 * mU L u n r) := by
    have h : (r : ℂ) * co L (cg u 2 0) n r + 0 = Complex.I * n.2 * co L (cu u 0) n r := (g 0).2.2
    rw [mU]; linear_combination h
  have t1 : r * co L (cg u 2 1) n r = Complex.I * (n.2 * mV L u n r + mW L u n r) := by
    have h : (r : ℂ) * co L (cg u 2 1) n r + co L (cu u 2) n r = Complex.I * n.2 * co L (cu u 1) n r := (g 1).2.2
    rw [mV, mW]; linear_combination h - co L (cu u 2) n r * Complex.I_mul_I
  have t2 : r * co L (cg u 2 2) n r = n.2 * mW L u n r + mV L u n r := by
    have h : (r : ℂ) * co L (cg u 2 2) n r + -co L (cu u 1) n r = Complex.I * n.2 * co L (cu u 2) n r := (g 2).2.2
    rw [mV, mW]; linear_combination h
  have nI : ∀ z : ℂ, ‖Complex.I * z‖ ^ 2 = ‖z‖ ^ 2 := fun z => by rw [norm_mul, Complex.norm_I, one_mul]
  have nr : ∀ z : ℂ, ‖(r : ℂ) * z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := fun z => by rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have nx : ∀ i, ‖co L (cg u 0 i) n r‖ ^ 2 = (2 * Real.pi * n.1 / L) ^ 2 * ‖co L (cu u i) n r‖ ^ 2 := fun i => by
    rw [(g i).1, mul_assoc, nI, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have nW : ‖mW L u n r‖ ^ 2 = ‖co L (cu u 2) n r‖ ^ 2 := nI _
  have nU : ‖(n.2 : ℂ) * mU L u n r‖ ^ 2 = (n.2 : ℝ) ^ 2 * ‖mU L u n r‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_intCast, sq_abs]
  rw [radForm, modeDens, d0, d1, d2, nr, nr, nr, nI, ← t2, nr, nW, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, nx, nx, nx, ← nU]
  rw [← nI ((n.2 : ℂ) * mU L u n r), ← t0, nr, ← nI ((n.2 : ℂ) * mV L u n r + mW L u n r), ← t1, nr]
  simp only [mU, mV]
  ring

theorem mean_five {P₁ P₂ : ℝ} {f₁ f₂ f₃ f₄ f₅ : Point → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) (h₄ : Continuous f₄) (h₅ : Continuous f₅) :
    meanBox P₁ P₂ (fun p => f₁ p + f₂ p - f₃ p - f₄ p - f₅ p) = meanBox P₁ P₂ f₁ + meanBox P₁ P₂ f₂ - meanBox P₁ P₂ f₃ - meanBox P₁ P₂ f₄ - meanBox P₁ P₂ f₅ := by
  have a := h₁.add h₂
  have b := a.sub h₃
  rw [← meanBox_add h₁ h₂, ← meanBox_sub (f := fun p => f₁ p + f₂ p) a h₃, ← meanBox_sub (f := fun p => f₁ p + f₂ p - f₃ p) b h₄,
    ← meanBox_sub (f := fun p => f₁ p + f₂ p - f₃ p - f₄ p) (b.sub h₄) h₅]

theorem integral_five {a b : ℝ} {f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) (h₄ : Continuous f₄) (h₅ : Continuous f₅) :
    ∫ y in a..b, (f₁ y + f₂ y - f₃ y - f₄ y - f₅ y) = (∫ y in a..b, f₁ y) + (∫ y in a..b, f₂ y) - (∫ y in a..b, f₃ y) - (∫ y in a..b, f₄ y) - ∫ y in a..b, f₅ y := by
  have ii : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume a b := fun hf => hf.intervalIntegrable _ _
  have x := h₁.add h₂
  have y := x.sub h₃
  rw [← intervalIntegral.integral_add (ii h₁) (ii h₂), ← intervalIntegral.integral_sub (f := fun p => f₁ p + f₂ p) (ii x) (ii h₃),
    ← intervalIntegral.integral_sub (f := fun p => f₁ p + f₂ p - f₃ p) (ii y) (ii h₄), ← intervalIntegral.integral_sub (f := fun p => f₁ p + f₂ p - f₃ p - f₄ p) (ii (y.sub h₄)) (ii h₅)]

/-- **The energy of a test field is the sum of the energies of its modes.** -/
theorem hasSum_modes (hL : 0 < L) (hu : IsTestField (.pipe L) u) (hT : Continuous T) (hx : Continuous Sx) (hp : Continuous Sp) :
    HasSum (fun n => ∫ r in (0 : ℝ)..1, modeDens L ν T Sx Sp u n r) (meanBox L (2 * Real.pi) fun p => max p.2.1 0 * (ν * ∑ j, ∑ i, cg u j i p ^ 2 +
      (T p.2.1 * (cu u 0 p * cu u 1 p) - Sx p.2.1 * cu u 0 p ^ 2 - Sp p.2.1 * (cu u 1 p ^ 2 + cu u 2 p ^ 2)))) := by
  have hm : Continuous fun y : ℝ => max y 0 := continuous_id.max continuous_const
  have re : ∀ z : ℂ, (z * conj z).re = ‖z‖ ^ 2 := fun z => by rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have s1 := hasSum_sum (s := Finset.univ) fun (j : Fin 3) _ => hasSum_sum (s := Finset.univ) fun (i : Fin 3) _ => hasSum_co hL (isBoxField_cg hu j i) (isBoxField_cg hu j i) (hm.mul_const ν)
  have s2 := hasSum_co hL (isBoxField_cu hu 0) (isBoxField_cu hu 1) (show Continuous fun y => max y 0 * T y from hm.mul hT)
  have s3 := hasSum_co hL (isBoxField_cu hu 0) (isBoxField_cu hu 0) (show Continuous fun y => max y 0 * Sx y from hm.mul hx)
  have s4 := hasSum_co hL (isBoxField_cu hu 1) (isBoxField_cu hu 1) (show Continuous fun y => max y 0 * Sp y from hm.mul hp)
  have s5 := hasSum_co hL (isBoxField_cu hu 2) (isBoxField_cu hu 2) (show Continuous fun y => max y 0 * Sp y from hm.mul hp)
  have s := (((s1.add s2).sub s3).sub s4).sub s5
  have cr : Continuous fun p : Point => max p.2.1 0 := (continuous_fst.comp continuous_snd).max continuous_const
  have cr' : Continuous fun p : Point => p.2.1 := continuous_fst.comp continuous_snd
  have cc := fun i => (contDiff_cu hu i).continuous
  have cgc := fun j i => (contDiff_cg hu j i).continuous
  have ccx := fun i n => continuous_co (isBoxField_cu hu i) n
  have ccg := fun j i n => continuous_co (isBoxField_cg hu j i) n
  have k1 : ∀ j i, Continuous fun p : Point => max p.2.1 0 * ν * (cg u j i p * cg u j i p) := fun j i => (cr.mul continuous_const).mul ((cgc j i).mul (cgc j i))
  have k2 : ∀ {S : ℝ → ℝ} (i j : Fin 3), Continuous S → Continuous fun p : Point => max p.2.1 0 * S p.2.1 * (cu u i p * cu u j p) := fun i j hS =>
    (cr.mul (hS.comp cr')).mul ((cc i).mul (cc j))
  have q1 : ∀ j i n, Continuous fun y : ℝ => max y 0 * ν * (co L (cg u j i) n y * conj (co L (cg u j i) n y)).re := fun j i n =>
    (hm.mul continuous_const).mul (Complex.continuous_re.comp ((ccg j i n).mul (Complex.continuous_conj.comp (ccg j i n))))
  have q2 : ∀ {S : ℝ → ℝ} (i j : Fin 3) n, Continuous S → Continuous fun y : ℝ => max y 0 * S y * (co L (cu u i) n y * conj (co L (cu u j) n y)).re := fun i j n hS =>
    (hm.mul hS).mul (Complex.continuous_re.comp ((ccx i n).mul (Complex.continuous_conj.comp (ccx j n))))
  have ii : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume (-1) 1 := fun hf => hf.intervalIntegrable _ _
  have mean : (meanBox L (2 * Real.pi) fun p => max p.2.1 0 * (ν * ∑ j, ∑ i, cg u j i p ^ 2 +
      (T p.2.1 * (cu u 0 p * cu u 1 p) - Sx p.2.1 * cu u 0 p ^ 2 - Sp p.2.1 * (cu u 1 p ^ 2 + cu u 2 p ^ 2)))) =
      (∑ j : Fin 3, ∑ i : Fin 3, meanBox L (2 * Real.pi) fun p => max p.2.1 0 * ν * (cg u j i p * cg u j i p)) +
        (meanBox L (2 * Real.pi) fun p => max p.2.1 0 * T p.2.1 * (cu u 0 p * cu u 1 p)) - (meanBox L (2 * Real.pi) fun p => max p.2.1 0 * Sx p.2.1 * (cu u 0 p * cu u 0 p)) -
        (meanBox L (2 * Real.pi) fun p => max p.2.1 0 * Sp p.2.1 * (cu u 1 p * cu u 1 p)) - meanBox L (2 * Real.pi) fun p => max p.2.1 0 * Sp p.2.1 * (cu u 2 p * cu u 2 p) := by
    have c1 : ∀ j, Continuous fun p : Point => ∑ i : Fin 3, max p.2.1 0 * ν * (cg u j i p * cg u j i p) := fun j => continuous_finsetSum _ fun i _ => k1 j i
    have c2 : Continuous fun p : Point => ∑ j : Fin 3, ∑ i : Fin 3, max p.2.1 0 * ν * (cg u j i p * cg u j i p) := continuous_finsetSum _ fun j _ => c1 j
    simp only [← meanBox_sum _ (k1 _)]
    rw [← meanBox_sum _ c1, ← mean_five c2 (k2 0 1 hT) (k2 0 0 hx) (k2 1 1 hp) (k2 2 2 hp)]
    congr 1; funext p
    simp only [Fin.sum_univ_three]
    ring
  rw [mean]
  refine s.congr_fun fun n => ?_
  have c1 : ∀ j, Continuous fun y : ℝ => ∑ i : Fin 3, max y 0 * ν * (co L (cg u j i) n y * conj (co L (cg u j i) n y)).re := fun j => continuous_finsetSum _ fun i _ => q1 j i n
  have c2 : Continuous fun y : ℝ => ∑ j : Fin 3, ∑ i : Fin 3, max y 0 * ν * (co L (cg u j i) n y * conj (co L (cg u j i) n y)).re := continuous_finsetSum _ fun j _ => c1 j
  have e1 : ∑ j : Fin 3, ∑ i : Fin 3, ∫ y in (-1 : ℝ)..1, max y 0 * ν * (co L (cg u j i) n y * conj (co L (cg u j i) n y)).re =
      ∫ y in (-1 : ℝ)..1, ∑ j : Fin 3, ∑ i : Fin 3, max y 0 * ν * (co L (cg u j i) n y * conj (co L (cg u j i) n y)).re := by
    rw [intervalIntegral.integral_finset_sum fun j _ => ii (c1 j)]
    exact Finset.sum_congr rfl fun j _ => (intervalIntegral.integral_finset_sum fun i _ => ii (q1 j i n)).symm
  have hc : Continuous fun y => ν * ∑ j, ∑ i, ‖co L (cg u j i) n y‖ ^ 2 + (T y * (co L (cu u 0) n y * conj (co L (cu u 1) n y)).re - Sx y * ‖co L (cu u 0) n y‖ ^ 2 -
      Sp y * (‖co L (cu u 1) n y‖ ^ 2 + ‖co L (cu u 2) n y‖ ^ 2)) := by
    refine (continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => (ccg j i n).norm.pow 2)).add ?_
    exact ((hT.mul (Complex.continuous_re.comp ((ccx 0 n).mul (Complex.continuous_conj.comp (ccx 1 n))))).sub (hx.mul ((ccx 0 n).norm.pow 2))).sub
      (hp.mul (((ccx 1 n).norm.pow 2).add ((ccx 2 n).norm.pow 2)))
  refine (integral_max hc).symm.trans ?_
  rw [e1, ← integral_five c2 (q2 0 1 n hT) (q2 0 0 n hx) (q2 1 1 n hp) (q2 2 2 n hp)]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [Fin.sum_univ_three, re]
  ring

end ShearStability.Tube
