-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Defs.All
public import ShearStability.Periods.TorusParseval
public import ShearStability.Concrete.Channel.Box
public import ShearStability.Concrete.Integrals
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Fourier coefficients of a field in a periodic box, as functions of the distance from the walls
-/

@[expose] public section

namespace ShearStability.Fourier

open MeasureTheory Set Periods ShearStability.Channel
open scoped ContDiff ComplexConjugate

/-- Smooth complex functions with the periods `P₁` in `x` and `P₂` in `z` that vanish near the walls `y = ±1`. -/
structure IsBoxField (P₁ P₂ : ℝ) (f : Point → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  period₁ : ∀ p, f (p + (P₁, 0, 0)) = f p
  period₂ : ∀ p, f (p + (0, 0, P₂)) = f p
  zero_near_walls : ∃ ρ < 1, ∀ p : Point, ρ ≤ |p.2.1| → f p = 0

/-- The Fourier coefficient with the index `n`, a function of `y`. -/
noncomputable def coeff (P₁ P₂ : ℝ) (f : Point → ℂ) (n : ℤ × ℤ) (y : ℝ) : ℂ := boxCoeff P₁ P₂ (fun h => f (h.1, y, h.2)) n

variable {P₁ P₂ : ℝ} {f g : Point → ℂ}

/-! ### Integrals over the box of periods -/

private theorem box_subset (P₁ P₂ : ℝ) : Ioc 0 P₁ ×ˢ Ioc 0 P₂ ⊆ Icc (0 : ℝ) P₁ ×ˢ Icc (0 : ℝ) P₂ := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

private theorem measurableSet_box (P₁ P₂ : ℝ) : MeasurableSet (Ioc 0 P₁ ×ˢ Ioc 0 P₂) := measurableSet_Ioc.prod measurableSet_Ioc

private theorem isCompact_box (P₁ P₂ : ℝ) : IsCompact (Icc (0 : ℝ) P₁ ×ˢ Icc (0 : ℝ) P₂) := isCompact_Icc.prod isCompact_Icc

private theorem integrableOn_box {g : ℝ × ℝ → ℂ} (hg : Continuous g) : IntegrableOn g (Ioc 0 P₁ ×ˢ Ioc 0 P₂) :=
  (hg.continuousOn.integrableOn_compact (isCompact_box P₁ P₂)).mono_set (box_subset P₁ P₂)

private theorem integral_box_add {F G : ℝ × ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) : ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, (F h + G h) =
    (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, F h) + ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, G h := integral_add (integrableOn_box hF) (integrableOn_box hG)

/-- The derivative of an integral over the box with a parameter. -/
private theorem hasDerivAt_box {F F' : ℝ × (ℝ × ℝ) → ℂ} (hF : Continuous F) (hF' : Continuous F') (hd : ∀ s h, HasDerivAt (fun s => F (s, h)) (F' (s, h)) s)
    (s₀ : ℝ) : HasDerivAt (fun s => ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, F (s, h)) (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, F' (s₀, h)) s₀ := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).prod (isCompact_box P₁ P₂)).exists_bound_of_continuousOn hF'.continuousOn
  have hfin : volume (Ioc 0 P₁ ×ˢ Ioc 0 P₂) ≠ ⊤ := ((measure_mono (box_subset P₁ P₂)).trans_lt (isCompact_box P₁ P₂).measure_lt_top).ne
  have hnhds : Icc (s₀ - 1) (s₀ + 1) ∈ nhds s₀ := Icc_mem_nhds (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc 0 P₁ ×ˢ Ioc 0 P₂)) (F := fun s h => F (s, h)) (F' := fun s h => F' (s, h))
    (bound := fun _ => C) hnhds (Filter.Eventually.of_forall fun s => ?_) (integrableOn_box ?_) ?_ ?_ ?_ ?_).2
  · exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact hF.comp (continuous_const.prodMk continuous_id)
  · exact (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_box P₁ P₂)] with h hh s hs
    exact hC (s, h) ⟨hs, box_subset P₁ P₂ hh⟩
  · exact integrableOn_const hfin
  · exact Filter.Eventually.of_forall fun h s _ => hd s h

/-- The factor of the Fourier coefficient. -/
private noncomputable def factor (P₁ P₂ : ℝ) (n : ℤ × ℤ) (h : ℝ × ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (2 * Real.pi * n.1 / P₁ * h.1 + 2 * Real.pi * n.2 / P₂ * h.2 : ℝ)))

private theorem coeff_def (P₁ P₂ : ℝ) (f : Point → ℂ) (n : ℤ × ℤ) (y : ℝ) :
    coeff P₁ P₂ f n y = ((P₁ * P₂)⁻¹ : ℝ) • ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, factor P₁ P₂ n h * f (h.1, y, h.2) := rfl

private theorem continuous_factor (n : ℤ × ℤ) : Continuous (factor P₁ P₂ n) := by
  unfold factor
  fun_prop

private theorem norm_factor (n : ℤ × ℤ) (h : ℝ × ℝ) : ‖factor P₁ P₂ n h‖ = 1 := by
  rw [factor, Complex.norm_exp]; simp

private theorem factor_period₁ (h₁ : 0 < P₁) (n : ℤ × ℤ) (h : ℝ × ℝ) : factor P₁ P₂ n (h + (P₁, 0)) = factor P₁ P₂ n h := by
  have e : -(Complex.I * ((2 * Real.pi * n.1 / P₁ * (h + (P₁, 0)).1 + 2 * Real.pi * n.2 / P₂ * (h + (P₁, 0)).2 : ℝ) : ℂ)) =
      -(Complex.I * ((2 * Real.pi * n.1 / P₁ * h.1 + 2 * Real.pi * n.2 / P₂ * h.2 : ℝ) : ℂ)) + ((-n.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hP : (P₁ : ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
    push_cast
    field_simp
    ring
  rw [factor, e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, factor]

private theorem factor_period₂ (h₂ : 0 < P₂) (n : ℤ × ℤ) (h : ℝ × ℝ) : factor P₁ P₂ n (h + (0, P₂)) = factor P₁ P₂ n h := by
  have e : -(Complex.I * ((2 * Real.pi * n.1 / P₁ * (h + (0, P₂)).1 + 2 * Real.pi * n.2 / P₂ * (h + (0, P₂)).2 : ℝ) : ℂ)) =
      -(Complex.I * ((2 * Real.pi * n.1 / P₁ * h.1 + 2 * Real.pi * n.2 / P₂ * h.2 : ℝ) : ℂ)) + ((-n.2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hP : (P₂ : ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
    push_cast
    field_simp
    ring
  rw [factor, e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, factor]

/-! ### Derivatives of smooth functions along the axes -/

private theorem hasDerivAt_axis₀ (hf : Differentiable ℝ f) (x y z : ℝ) : HasDerivAt (fun s => f (s, y, z)) (fderiv ℝ f (x, y, z) (axis 0)) x :=
  (hf (x, y, z)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x (y, z)))

private theorem hasDerivAt_axis₁ (hf : Differentiable ℝ f) (x y z : ℝ) : HasDerivAt (fun s => f (x, s, z)) (fderiv ℝ f (x, y, z) (axis 1)) y :=
  (hf (x, y, z)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y z)))

private theorem hasDerivAt_axis₂ (hf : Differentiable ℝ f) (x y z : ℝ) : HasDerivAt (fun s => f (x, y, s)) (fderiv ℝ f (x, y, z) (axis 2)) z :=
  (hf (x, y, z)).hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z x).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id z)))

theorem contDiff_axis (hf : ContDiff ℝ ∞ f) (j : Fin 3) : ContDiff ℝ ∞ fun p => fderiv ℝ f p (axis j) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The derivatives of a box field are box fields. -/
theorem IsBoxField.deriv (hf : IsBoxField P₁ P₂ f) (j : Fin 3) : IsBoxField P₁ P₂ fun p => fderiv ℝ f p (axis j) where
  smooth := contDiff_axis hf.smooth j
  period₁ p := by
    have h : (fun q => f (q + (P₁, 0, 0))) = f := funext hf.period₁
    rw [← fderiv_comp_add_right, h]
  period₂ p := by
    have h : (fun q => f (q + (0, 0, P₂))) = f := funext hf.period₂
    rw [← fderiv_comp_add_right, h]
  zero_near_walls := by
    obtain ⟨ρ, hρ, h0⟩ := hf.zero_near_walls
    refine ⟨(ρ + 1) / 2, by linarith, fun p hp => ?_⟩
    have hopen : IsOpen {q : Point | ρ < |q.2.1|} := isOpen_lt continuous_const (by fun_prop)
    have hev : f =ᶠ[nhds p] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds (show ρ < |p.2.1| by linarith)] with q hq
      exact h0 q (le_of_lt hq)
    rw [hev.fderiv_eq]
    simp

private theorem hasDerivAt_coeff (hf : ContDiff ℝ ∞ f) (n : ℤ × ℤ) (y : ℝ) :
    HasDerivAt (coeff P₁ P₂ f n) (coeff P₁ P₂ (fun p => fderiv ℝ f p (axis 1)) n y) y := by
  have hc := continuous_factor (P₁ := P₁) (P₂ := P₂) n
  have h1 := hf.continuous
  have h2 := (contDiff_axis hf 1).continuous
  exact (hasDerivAt_box (F := fun q => factor P₁ P₂ n q.2 * f (q.2.1, q.1, q.2.2)) (F' := fun q => factor P₁ P₂ n q.2 * fderiv ℝ f (q.2.1, q.1, q.2.2) (axis 1))
    ((hc.comp continuous_snd).mul (h1.comp (by fun_prop))) ((hc.comp continuous_snd).mul (h2.comp (g := fun p => fderiv ℝ f p (axis 1)) (by fun_prop)))
    (fun s h => (hasDerivAt_axis₁ (hf.differentiable (by simp)) h.1 s h.2).const_mul (factor P₁ P₂ n h)) y).const_smul ((P₁ * P₂)⁻¹ : ℝ)

private theorem contDiff_coeff_nat (n : ℤ × ℤ) : ∀ (m : ℕ) (f : Point → ℂ), ContDiff ℝ ∞ f → ContDiff ℝ m (coeff P₁ P₂ f n)
  | 0, f, hf => by
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun y => (hasDerivAt_coeff hf n y).continuousAt
  | m + 1, f, hf => by
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun y => (hasDerivAt_coeff hf n y).differentiableAt, by simp, ?_⟩
    rw [show _root_.deriv (coeff P₁ P₂ f n) = coeff P₁ P₂ (fun p => fderiv ℝ f p (axis 1)) n from funext fun y => (hasDerivAt_coeff hf n y).deriv]
    exact contDiff_coeff_nat n m _ (contDiff_axis hf 1)

/-- The coefficients are linear. -/
theorem coeff_add (hf : Continuous f) (hg : Continuous g) (n : ℤ × ℤ) (y : ℝ) :
    coeff P₁ P₂ (fun p => f p + g p) n y = coeff P₁ P₂ f n y + coeff P₁ P₂ g n y := by
  have hc := continuous_factor (P₁ := P₁) (P₂ := P₂) n
  have h1 : Continuous fun h : ℝ × ℝ => factor P₁ P₂ n h * f (h.1, y, h.2) := by fun_prop
  have h2 : Continuous fun h : ℝ × ℝ => factor P₁ P₂ n h * g (h.1, y, h.2) := by fun_prop
  rw [coeff_def, coeff_def, coeff_def, ← smul_add, ← integral_box_add h1 h2]
  simp only [mul_add]

theorem coeff_const_mul (c : ℂ) (f : Point → ℂ) (n : ℤ × ℤ) (y : ℝ) : coeff P₁ P₂ (fun p => c * f p) n y = c * coeff P₁ P₂ f n y := by
  rw [coeff_def, coeff_def, mul_smul_comm, ← integral_const_mul]
  congr 2
  funext h
  ring

theorem contDiff_coeff (hf : IsBoxField P₁ P₂ f) (n : ℤ × ℤ) : ContDiff ℝ ∞ (coeff P₁ P₂ f n) :=
  contDiff_infty.2 fun m => contDiff_coeff_nat n m f hf.smooth

theorem coeff_eq_zero {y : ℝ} (hy : ∀ p : Point, p.2.1 = y → f p = 0) (n : ℤ × ℤ) : coeff P₁ P₂ f n y = 0 := by
  rw [coeff_def]
  simp [hy]

theorem deriv_coeff (hf : IsBoxField P₁ P₂ f) (n : ℤ × ℤ) (y : ℝ) :
    deriv (coeff P₁ P₂ f n) y = coeff P₁ P₂ (fun p => fderiv ℝ f p (axis 1)) n y :=
  (hasDerivAt_coeff hf.smooth n y).deriv

theorem coeff_deriv_stream (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hf : IsBoxField P₁ P₂ f) (n : ℤ × ℤ) (y : ℝ) :
    coeff P₁ P₂ (fun p => fderiv ℝ f p (axis 0)) n y = Complex.I * (2 * Real.pi * n.1 / P₁ : ℝ) * coeff P₁ P₂ f n y := by
  have hc := continuous_factor (P₁ := P₁) (P₂ := P₂) n
  have h1 := hf.smooth.continuous
  have h2 := (contDiff_axis hf.smooth 0).continuous
  set a : ℝ := 2 * Real.pi * n.1 / P₁ with ha
  let E : ℝ × ℝ → ℂ := fun h => factor P₁ P₂ n h * f (h.1, y, h.2)
  have hE : Continuous E := hc.mul (h1.comp (by fun_prop))
  have hd := hasDerivAt_box (P₁ := P₁) (P₂ := P₂) (F := fun q => E ((q.1, 0) + q.2))
    (F' := fun q => -(Complex.I * a) * E ((q.1, 0) + q.2) + factor P₁ P₂ n ((q.1, 0) + q.2) * fderiv ℝ f (q.1 + q.2.1, y, 0 + q.2.2) (axis 0))
    (hE.comp (by fun_prop)) (((continuous_const.mul (hE.comp (by fun_prop)))).add ((hc.comp (by fun_prop)).mul
      (h2.comp (g := fun p => fderiv ℝ f p (axis 0)) (by fun_prop)))) (fun s h => ?_) 0
  · have hconst : (fun s : ℝ => ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, E ((s, 0) + h)) = fun _ => ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, E h := by
      funext s
      refine integral_box_translate_of_periodic h₁ h₂ E hE (fun q => ?_) (fun q => ?_) (s, 0)
      · change factor P₁ P₂ n (q + (P₁, 0)) * f ((q + (P₁, 0)).1, y, (q + (P₁, 0)).2) = _
        have e : ((q + (P₁, 0)).1, y, (q + (P₁, 0)).2) = ((q.1, y, q.2) + (P₁, 0, 0) : Point) := by ext <;> simp
        rw [factor_period₁ h₁, e, hf.period₁]
      · change factor P₁ P₂ n (q + (0, P₂)) * f ((q + (0, P₂)).1, y, (q + (0, P₂)).2) = _
        have e : ((q + (0, P₂)).1, y, (q + (0, P₂)).2) = ((q.1, y, q.2) + (0, 0, P₂) : Point) := by ext <;> simp
        rw [factor_period₂ h₂, e, hf.period₂]
    rw [hconst] at hd
    have h0 := hd.unique (hasDerivAt_const (0 : ℝ) _)
    have e : ∀ h : ℝ × ℝ, ((0 : ℝ), (0 : ℝ)) + h = h := fun h => zero_add h
    simp only [e, zero_add] at h0
    have k1 : Continuous fun h : ℝ × ℝ => -(Complex.I * a) * E h := continuous_const.mul hE
    have k2 : Continuous fun h : ℝ × ℝ => factor P₁ P₂ n h * fderiv ℝ f (h.1, y, h.2) (axis 0) :=
      hc.mul (h2.comp (g := fun p => fderiv ℝ f p (axis 0)) (f := fun h : ℝ × ℝ => (h.1, y, h.2)) (by fun_prop))
    rw [integral_box_add k1 k2, integral_const_mul] at h0
    rw [coeff_def, coeff_def, mul_smul_comm]
    congr 1
    linear_combination h0
  · have e1 : HasDerivAt (fun s : ℝ => factor P₁ P₂ n ((s, 0) + h)) (-(Complex.I * a) * factor P₁ P₂ n ((s, 0) + h)) s := by
      have k1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * n.1 / P₁ * (s + h.1) + 2 * Real.pi * n.2 / P₂ * (0 + h.2)) a s := by
        have := (((hasDerivAt_id s).add_const h.1).const_mul (2 * Real.pi * n.1 / P₁)).add_const (2 * Real.pi * n.2 / P₂ * (0 + h.2))
        simpa using this
      have k2 := ((k1.ofReal_comp.const_mul Complex.I).neg).cexp
      refine k2.congr_deriv ?_
      change factor P₁ P₂ n ((s, 0) + h) * _ = _
      ring
    have e2 : HasDerivAt (fun s : ℝ => f (s + h.1, y, 0 + h.2)) (fderiv ℝ f (s + h.1, y, 0 + h.2) (axis 0)) s :=
      (hasDerivAt_axis₀ (hf.smooth.differentiable (by simp)) (s + h.1) y (0 + h.2)).comp_add_const s h.1
    refine (e1.mul e2).congr_deriv ?_
    change _ = -(Complex.I * a) * (factor P₁ P₂ n ((s, 0) + h) * f (s + h.1, y, 0 + h.2)) + _
    ring

theorem coeff_deriv_span (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hf : IsBoxField P₁ P₂ f) (n : ℤ × ℤ) (y : ℝ) :
    coeff P₁ P₂ (fun p => fderiv ℝ f p (axis 2)) n y = Complex.I * (2 * Real.pi * n.2 / P₂ : ℝ) * coeff P₁ P₂ f n y := by
  have hc := continuous_factor (P₁ := P₁) (P₂ := P₂) n
  have h1 := hf.smooth.continuous
  have h2' := (contDiff_axis hf.smooth 2).continuous
  set a : ℝ := 2 * Real.pi * n.2 / P₂ with ha
  let E : ℝ × ℝ → ℂ := fun h => factor P₁ P₂ n h * f (h.1, y, h.2)
  have hE : Continuous E := hc.mul (h1.comp (by fun_prop))
  have hd := hasDerivAt_box (P₁ := P₁) (P₂ := P₂) (F := fun q => E ((0, q.1) + q.2))
    (F' := fun q => -(Complex.I * a) * E ((0, q.1) + q.2) + factor P₁ P₂ n ((0, q.1) + q.2) * fderiv ℝ f (0 + q.2.1, y, q.1 + q.2.2) (axis 2))
    (hE.comp (by fun_prop)) (((continuous_const.mul (hE.comp (by fun_prop)))).add ((hc.comp (by fun_prop)).mul
      (h2'.comp (g := fun p => fderiv ℝ f p (axis 2)) (by fun_prop)))) (fun s h => ?_) 0
  · have hconst : (fun s : ℝ => ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, E ((0, s) + h)) = fun _ => ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, E h := by
      funext s
      refine integral_box_translate_of_periodic h₁ h₂ E hE (fun q => ?_) (fun q => ?_) (0, s)
      · change factor P₁ P₂ n (q + (P₁, 0)) * f ((q + (P₁, 0)).1, y, (q + (P₁, 0)).2) = _
        have e : ((q + (P₁, 0)).1, y, (q + (P₁, 0)).2) = ((q.1, y, q.2) + (P₁, 0, 0) : Point) := by ext <;> simp
        rw [factor_period₁ h₁, e, hf.period₁]
      · change factor P₁ P₂ n (q + (0, P₂)) * f ((q + (0, P₂)).1, y, (q + (0, P₂)).2) = _
        have e : ((q + (0, P₂)).1, y, (q + (0, P₂)).2) = ((q.1, y, q.2) + (0, 0, P₂) : Point) := by ext <;> simp
        rw [factor_period₂ h₂, e, hf.period₂]
    rw [hconst] at hd
    have h0 := hd.unique (hasDerivAt_const (0 : ℝ) _)
    have e : ∀ h : ℝ × ℝ, ((0 : ℝ), (0 : ℝ)) + h = h := fun h => zero_add h
    simp only [e, zero_add] at h0
    have k1 : Continuous fun h : ℝ × ℝ => -(Complex.I * a) * E h := continuous_const.mul hE
    have k2 : Continuous fun h : ℝ × ℝ => factor P₁ P₂ n h * fderiv ℝ f (h.1, y, h.2) (axis 2) :=
      hc.mul (h2'.comp (g := fun p => fderiv ℝ f p (axis 2)) (f := fun h : ℝ × ℝ => (h.1, y, h.2)) (by fun_prop))
    rw [integral_box_add k1 k2, integral_const_mul] at h0
    rw [coeff_def, coeff_def, mul_smul_comm]
    congr 1
    linear_combination h0
  · have e1 : HasDerivAt (fun s : ℝ => factor P₁ P₂ n ((0, s) + h)) (-(Complex.I * a) * factor P₁ P₂ n ((0, s) + h)) s := by
      have k1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * n.1 / P₁ * (0 + h.1) + 2 * Real.pi * n.2 / P₂ * (s + h.2)) a s := by
        have := (((hasDerivAt_id s).add_const h.2).const_mul (2 * Real.pi * n.2 / P₂)).const_add (2 * Real.pi * n.1 / P₁ * (0 + h.1))
        simpa using this
      have k2 := ((k1.ofReal_comp.const_mul Complex.I).neg).cexp
      refine k2.congr_deriv ?_
      change factor P₁ P₂ n ((0, s) + h) * _ = _
      ring
    have e2 : HasDerivAt (fun s : ℝ => f (0 + h.1, y, s + h.2)) (fderiv ℝ f (0 + h.1, y, s + h.2) (axis 2)) s :=
      (hasDerivAt_axis₂ (hf.smooth.differentiable (by simp)) (0 + h.1) y (s + h.2)).comp_add_const s h.2
    refine (e1.mul e2).congr_deriv ?_
    change _ = -(Complex.I * a) * (factor P₁ P₂ n ((0, s) + h) * f (0 + h.1, y, s + h.2)) + _
    ring

/-- Multiplication by `exp (2 π i z / P₂)` shifts the coefficients. -/
theorem coeff_shift (n : ℤ × ℤ) (y : ℝ) :
    coeff P₁ P₂ (fun p => Complex.exp (Complex.I * (2 * Real.pi / P₂ * p.2.2 : ℝ)) * f p) n y = coeff P₁ P₂ f (n.1, n.2 - 1) y := by
  rw [coeff_def, coeff_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  change factor P₁ P₂ n h * (Complex.exp (Complex.I * (2 * Real.pi / P₂ * h.2 : ℝ)) * f (h.1, y, h.2)) = factor P₁ P₂ (n.1, n.2 - 1) h * f (h.1, y, h.2)
  rw [← mul_assoc, factor, factor, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem coeff_neg (hreal : ∀ p, conj (f p) = f p) (n : ℤ × ℤ) (y : ℝ) : coeff P₁ P₂ f (-n) y = conj (coeff P₁ P₂ f n y) := by
  rw [coeff_def, coeff_def, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  change factor P₁ P₂ (-n) h * f (h.1, y, h.2) = conj (factor P₁ P₂ n h * f (h.1, y, h.2))
  rw [map_mul, hreal, factor, factor, ← Complex.exp_conj]
  congr 2
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

/-! ### Parseval's equation -/

/-- The integral over the cell, first over the periods. -/
theorem integral_cell {Φ : Point → ℂ} (hΦ : Continuous Φ) :
    ∫ p in (Domain.channel P₁ P₂).cell, Φ p = ∫ y in (-1 : ℝ)..1, ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, Φ (h.1, y, h.2) := by
  have hpres := measurePreserving_sheet P₁ P₂
  have hint : Integrable Φ (Domain.channel P₁ P₂).boxMeasure := by
    obtain ⟨K, hK, hsub⟩ := (Domain.channel P₁ P₂).exists_isCompact_cell_subset trivial
    exact (hΦ.continuousOn.integrableOn_compact hK).mono_set hsub
  have h1 : ∫ p, Φ p ∂(Domain.channel P₁ P₂).boxMeasure = ∫ q, Φ (sheet q) ∂(lineMeasure.prod (faceMeasure P₁ P₂)) :=
    (hpres.integral_comp' Φ).symm
  have hint' : Integrable (fun q => Φ (sheet q)) (lineMeasure.prod (faceMeasure P₁ P₂)) :=
    (hpres.integrable_comp_emb sheet.measurableEmbedding).2 hint
  change ∫ p, Φ p ∂(Domain.channel P₁ P₂).boxMeasure = _
  rw [h1, integral_prod _ hint', intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change ∫ h, Φ (h.1, y, h.2) ∂((volume.restrict (Ioo 0 P₁)).prod (volume.restrict (Ioo 0 P₂))) = _
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.prod_restrict, ← Measure.volume_eq_prod]

private theorem hasSum_sq (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hf : IsBoxField P₁ P₂ f) (y : ℝ) :
    HasSum (fun n => ‖coeff P₁ P₂ f n y‖ ^ 2) ((P₁ * P₂)⁻¹ * ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖f (h.1, y, h.2)‖ ^ 2) := by
  have hc : Continuous fun h : ℝ × ℝ => f (h.1, y, h.2) := hf.smooth.continuous.comp (by fun_prop)
  have h := hasSum_form_boxCoeff (innerSL ℂ) h₁ h₂ (fun h => f (h.1, y, h.2)) hc
    (fun h => by simpa using hf.period₁ (h.1, y, h.2)) (fun h => by simpa using hf.period₂ (h.1, y, h.2))
  have h' := Complex.hasSum_re h
  have e1 : ∀ z : ℂ, (innerSL ℂ z z).re = ‖z‖ ^ 2 := fun z => by
    rw [innerSL_apply_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  have e2 : ∀ z : ℂ, innerSL ℂ z z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [innerSL_apply_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  simp only [e1, e2, integral_complex_ofReal, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re] at h'
  exact h'

private theorem hasSum_sq_integral (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hf : IsBoxField P₁ P₂ f) {w : ℝ → ℝ} (hw : Continuous w) :
    HasSum (fun n : ℤ × ℤ => ∫ y in (-1 : ℝ)..1, w y * ‖coeff P₁ P₂ f n y‖ ^ 2)
      (∫ y in (-1 : ℝ)..1, w y * ((P₁ * P₂)⁻¹ * ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖f (h.1, y, h.2)‖ ^ 2)) := by
  have hcc : ∀ n, Continuous (coeff P₁ P₂ f n) := fun n => (contDiff_coeff_nat n 0 f hf.smooth).continuous
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y ∈ Icc (-1 : ℝ) 1, |w y| * ((P₁ * P₂)⁻¹ * ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖f (h.1, y, h.2)‖ ^ 2) ≤ M := by
    obtain ⟨Cw, hCw⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hw.continuousOn
    obtain ⟨Cf, hCf⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := P₁)).prod ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := P₂)))).exists_bound_of_continuousOn
      hf.smooth.continuous.continuousOn
    have hfin : volume (Ioc 0 P₁ ×ˢ Ioc 0 P₂) ≠ ⊤ := ((measure_mono (box_subset P₁ P₂)).trans_lt (isCompact_box P₁ P₂).measure_lt_top).ne
    refine ⟨|Cw| * ((P₁ * P₂)⁻¹ * ∫ _ in Ioc 0 P₁ ×ˢ Ioc 0 P₂, Cf ^ 2), fun y hy => ?_⟩
    have hpos : 0 ≤ (P₁ * P₂)⁻¹ := by positivity
    refine mul_le_mul ((hCw y hy).trans (le_abs_self _)) (mul_le_mul_of_nonneg_left ?_ hpos) (mul_nonneg hpos (integral_nonneg fun _ => by positivity)) (abs_nonneg _)
    have hc : Continuous fun h : ℝ × ℝ => f (h.1, y, h.2) := hf.smooth.continuous.comp (by fun_prop)
    refine setIntegral_mono_on (((hc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_box P₁ P₂)).mono_set (box_subset P₁ P₂)) (integrableOn_const hfin)
      (measurableSet_box P₁ P₂) fun h hh => ?_
    have hh' := box_subset P₁ P₂ hh
    exact pow_le_pow_left₀ (norm_nonneg _) (hCf (h.1, y, h.2) ⟨hh'.1, hy, hh'.2⟩) 2
  have hint : ∀ n, IntervalIntegrable (fun y => w y * ‖coeff P₁ P₂ f n y‖ ^ 2) volume (-1) 1 := fun n =>
    (hw.mul ((hcc n).norm.pow 2)).intervalIntegrable _ _
  have hint' : ∀ n, IntervalIntegrable (fun y => |w y| * ‖coeff P₁ P₂ f n y‖ ^ 2) volume (-1) 1 := fun n =>
    (hw.abs.mul ((hcc n).norm.pow 2)).intervalIntegrable _ _
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hsum : Summable fun n => ∫ y in Ioc (-1 : ℝ) 1, ‖w y * ‖coeff P₁ P₂ f n y‖ ^ 2‖ := by
    refine summable_of_sum_le (c := M * 2) (fun n => integral_nonneg fun _ => norm_nonneg _) fun s => ?_
    have e : ∀ n y, ‖w y * ‖coeff P₁ P₂ f n y‖ ^ 2‖ = |w y| * ‖coeff P₁ P₂ f n y‖ ^ 2 := fun n y => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖coeff P₁ P₂ f n y‖ ^ 2)]
    simp only [e, ← intervalIntegral.integral_of_le hle]
    rw [← intervalIntegral.integral_finset_sum fun n _ => hint' n]
    calc ∫ y in (-1 : ℝ)..1, ∑ n ∈ s, |w y| * ‖coeff P₁ P₂ f n y‖ ^ 2 ≤ ∫ _ in (-1 : ℝ)..1, M := by
          refine intervalIntegral.integral_mono_on hle ((continuous_finset_sum s fun n _ => hw.abs.mul ((hcc n).norm.pow 2)).intervalIntegrable _ _) (by simp) fun y hy => ?_
          rw [← Finset.mul_sum]
          refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (hM y hy)
          exact sum_le_hasSum s (fun n _ => by positivity) (hasSum_sq h₁ h₂ hf y)
      _ = M * 2 := by rw [intervalIntegral.integral_const]; norm_num; ring
  have key := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioc (-1 : ℝ) 1)) (F := fun n y => w y * ‖coeff P₁ P₂ f n y‖ ^ 2)
    (fun n => (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 (hint n)) hsum
  simp only [intervalIntegral.integral_of_le hle]
  have e : ∀ y, ∑' n, w y * ‖coeff P₁ P₂ f n y‖ ^ 2 = w y * ((P₁ * P₂)⁻¹ * ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖f (h.1, y, h.2)‖ ^ 2) := fun y => by
    rw [tsum_mul_left, (hasSum_sq h₁ h₂ hf y).tsum_eq]
  simp only [e] at key
  exact key

private theorem isBoxField_add (hf : IsBoxField P₁ P₂ f) (hg : IsBoxField P₁ P₂ g) (c : ℂ) : IsBoxField P₁ P₂ fun p => f p + c * g p where
  smooth := hf.smooth.add (contDiff_const.mul hg.smooth)
  period₁ p := by rw [hf.period₁, hg.period₁]
  period₂ p := by rw [hf.period₂, hg.period₂]
  zero_near_walls := by
    obtain ⟨ρ, hρ, h0⟩ := hf.zero_near_walls
    obtain ⟨ρ', hρ', h0'⟩ := hg.zero_near_walls
    exact ⟨max ρ ρ', max_lt hρ hρ', fun p hp => by rw [h0 p ((le_max_left _ _).trans hp), h0' p ((le_max_right _ _).trans hp)]; simp⟩

private theorem polarization (a b : ℂ) : a * conj b = ((‖a + 1 * b‖ ^ 2 : ℝ) - (‖a + -1 * b‖ ^ 2 : ℝ) + Complex.I * (‖a + Complex.I * b‖ ^ 2 : ℝ) -
    Complex.I * (‖a + -Complex.I * b‖ ^ 2 : ℝ)) / 4 := by
  have h : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h, map_add, map_mul, map_neg, map_one, Complex.conj_I]
  linear_combination ((1 / 2 : ℂ) * a * conj b - 1 / 2 * b * conj a) * Complex.I_sq

private theorem integral_polar {a b c d : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    ∫ y in (-1 : ℝ)..1, ((a y : ℂ) - b y + Complex.I * c y - Complex.I * d y) / 4 = (((∫ y in (-1 : ℝ)..1, a y : ℝ) : ℂ) - (∫ y in (-1 : ℝ)..1, b y : ℝ) +
      Complex.I * (∫ y in (-1 : ℝ)..1, c y : ℝ) - Complex.I * (∫ y in (-1 : ℝ)..1, d y : ℝ)) / 4 := by
  have ha' : Continuous fun y => (a y : ℂ) := by fun_prop
  have hb' : Continuous fun y => (b y : ℂ) := by fun_prop
  have hc' : Continuous fun y => Complex.I * (c y : ℂ) := by fun_prop
  have hd' : Continuous fun y => Complex.I * (d y : ℂ) := by fun_prop
  have hab : Continuous fun y => (a y : ℂ) - b y := by fun_prop
  have habc : Continuous fun y => (a y : ℂ) - b y + Complex.I * c y := by fun_prop
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (habc.intervalIntegrable _ _) (hd'.intervalIntegrable _ _),
    intervalIntegral.integral_add (hab.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),
    intervalIntegral.integral_sub (ha'.intervalIntegrable _ _) (hb'.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]

private theorem integral_box_polar {a b c d : ℝ × ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    ∫ y in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ((a y : ℂ) - b y + Complex.I * c y - Complex.I * d y) / 4 = (((∫ y in Ioc 0 P₁ ×ˢ Ioc 0 P₂, a y : ℝ) : ℂ) -
      (∫ y in Ioc 0 P₁ ×ˢ Ioc 0 P₂, b y : ℝ) + Complex.I * (∫ y in Ioc 0 P₁ ×ˢ Ioc 0 P₂, c y : ℝ) - Complex.I * (∫ y in Ioc 0 P₁ ×ˢ Ioc 0 P₂, d y : ℝ)) / 4 := by
  have ha' : Continuous fun y => (a y : ℂ) := by fun_prop
  have hb' : Continuous fun y => (b y : ℂ) := by fun_prop
  have hc' : Continuous fun y => Complex.I * (c y : ℂ) := by fun_prop
  have hd' : Continuous fun y => Complex.I * (d y : ℂ) := by fun_prop
  have hab : Continuous fun y => (a y : ℂ) - b y := by fun_prop
  have habc : Continuous fun y => (a y : ℂ) - b y + Complex.I * c y := by fun_prop
  rw [integral_div, integral_sub (integrableOn_box habc) (integrableOn_box hd'), integral_add (integrableOn_box hab) (integrableOn_box hc'),
    integral_sub (integrableOn_box ha') (integrableOn_box hb'), integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal, integral_complex_ofReal]

/-- Parseval's equation with a weight that depends on the distance from the walls. -/
theorem hasSum_coeff (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hf : IsBoxField P₁ P₂ f) (hg : IsBoxField P₁ P₂ g) {w : ℝ → ℝ} (hw : Continuous w) :
    HasSum (fun n : ℤ × ℤ => ∫ y in (-1 : ℝ)..1, (w y : ℂ) * (coeff P₁ P₂ f n y * conj (coeff P₁ P₂ g n y)))
      (((P₁ * P₂)⁻¹ : ℝ) * ∫ p in (Domain.channel P₁ P₂).cell, (w p.2.1 : ℂ) * (f p * conj (g p))) := by
  have hp : IsBoxField P₁ P₂ fun p => f p + 1 * g p := isBoxField_add hf hg 1
  have hm : IsBoxField P₁ P₂ fun p => f p + -1 * g p := isBoxField_add hf hg (-1)
  have hi : IsBoxField P₁ P₂ fun p => f p + Complex.I * g p := isBoxField_add hf hg Complex.I
  have hj : IsBoxField P₁ P₂ fun p => f p + -Complex.I * g p := isBoxField_add hf hg (-Complex.I)
  have hcf := hf.smooth.continuous
  have hcg := hg.smooth.continuous
  have S := fun {k : Point → ℂ} (hk : IsBoxField P₁ P₂ k) => Complex.hasSum_ofReal.2 (hasSum_sq_integral h₁ h₂ hk hw)
  have hsum := (((S hp).sub (S hm)).add ((S hi).mul_left Complex.I)).sub ((S hj).mul_left Complex.I) |>.div_const 4
  have hcc : ∀ {k : Point → ℂ}, IsBoxField P₁ P₂ k → ∀ n, Continuous (coeff P₁ P₂ k n) := fun hk n => (contDiff_coeff_nat n 0 _ hk.smooth).continuous
  have hlin : ∀ (c : ℂ) (n : ℤ × ℤ) (y : ℝ), coeff P₁ P₂ (fun p => f p + c * g p) n y = coeff P₁ P₂ f n y + c * coeff P₁ P₂ g n y := fun c n y => by
    have hcg' : Continuous fun p => c * g p := continuous_const.mul hcg
    rw [coeff_add hcf hcg', coeff_const_mul]
  have hinner : ∀ {k : Point → ℂ}, IsBoxField P₁ P₂ k → Continuous fun y : ℝ => ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖k (h.1, y, h.2)‖ ^ 2 := by
    intro k hk
    have hkc := hk.smooth.continuous
    have h1 : Continuous fun y : ℝ => ∫ h in Icc (0 : ℝ) P₁ ×ˢ Icc (0 : ℝ) P₂, ‖k (h.1, y, h.2)‖ ^ 2 :=
      continuous_parametric_integral_of_continuous (f := fun y h => ‖k (h.1, y, h.2)‖ ^ 2) (by fun_prop) (isCompact_box P₁ P₂)
    refine h1.congr fun y => ?_
    exact setIntegral_congr_set ((Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc).symm)
  have hterm : (fun n : ℤ × ℤ => ∫ y in (-1 : ℝ)..1, (w y : ℂ) * (coeff P₁ P₂ f n y * conj (coeff P₁ P₂ g n y))) = fun n => (((∫ y in (-1 : ℝ)..1,
      w y * ‖coeff P₁ P₂ (fun p => f p + 1 * g p) n y‖ ^ 2 : ℝ) : ℂ) - (∫ y in (-1 : ℝ)..1, w y * ‖coeff P₁ P₂ (fun p => f p + -1 * g p) n y‖ ^ 2 : ℝ) +
      Complex.I * (∫ y in (-1 : ℝ)..1, w y * ‖coeff P₁ P₂ (fun p => f p + Complex.I * g p) n y‖ ^ 2 : ℝ) -
      Complex.I * (∫ y in (-1 : ℝ)..1, w y * ‖coeff P₁ P₂ (fun p => f p + -Complex.I * g p) n y‖ ^ 2 : ℝ)) / 4 := by
    funext n
    have c1 : Continuous fun y => w y * ‖coeff P₁ P₂ (fun p => f p + 1 * g p) n y‖ ^ 2 := hw.mul ((hcc hp n).norm.pow 2)
    have c2 : Continuous fun y => w y * ‖coeff P₁ P₂ (fun p => f p + -1 * g p) n y‖ ^ 2 := hw.mul ((hcc hm n).norm.pow 2)
    have c3 : Continuous fun y => w y * ‖coeff P₁ P₂ (fun p => f p + Complex.I * g p) n y‖ ^ 2 := hw.mul ((hcc hi n).norm.pow 2)
    have c4 : Continuous fun y => w y * ‖coeff P₁ P₂ (fun p => f p + -Complex.I * g p) n y‖ ^ 2 := hw.mul ((hcc hj n).norm.pow 2)
    rw [← integral_polar c1 c2 c3 c4]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [hlin]
    rw [polarization (coeff P₁ P₂ f n y) (coeff P₁ P₂ g n y)]
    push_cast
    ring
  have hval : (((P₁ * P₂)⁻¹ : ℝ) : ℂ) * ∫ p in (Domain.channel P₁ P₂).cell, (w p.2.1 : ℂ) * (f p * conj (g p)) =
      (((∫ y in (-1 : ℝ)..1, w y * ((P₁ * P₂)⁻¹ * ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖f (h.1, y, h.2) + 1 * g (h.1, y, h.2)‖ ^ 2) : ℝ) : ℂ) -
      (∫ y in (-1 : ℝ)..1, w y * ((P₁ * P₂)⁻¹ * ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖f (h.1, y, h.2) + -1 * g (h.1, y, h.2)‖ ^ 2) : ℝ) +
      Complex.I * (∫ y in (-1 : ℝ)..1, w y * ((P₁ * P₂)⁻¹ * ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖f (h.1, y, h.2) + Complex.I * g (h.1, y, h.2)‖ ^ 2) : ℝ) -
      Complex.I * (∫ y in (-1 : ℝ)..1, w y * ((P₁ * P₂)⁻¹ * ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖f (h.1, y, h.2) + -Complex.I * g (h.1, y, h.2)‖ ^ 2) : ℝ)) / 4 := by
    have hc : Continuous fun p : Point => (w p.2.1 : ℂ) * (f p * conj (g p)) := by
      have := Complex.continuous_conj.comp hcg
      exact (Complex.continuous_ofReal.comp (hw.comp (by fun_prop))).mul (hcf.mul this)
    have C := fun {k : Point → ℂ} (hk : IsBoxField P₁ P₂ k) => show Continuous fun y : ℝ => w y * ((P₁ * P₂)⁻¹ * ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖k (h.1, y, h.2)‖ ^ 2) from
      hw.mul (continuous_const.mul (hinner hk))
    have c1 := C hp
    have c2 := C hm
    have c3 := C hi
    have c4 := C hj
    rw [integral_cell hc, ← integral_polar c1 c2 c3 c4, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have e1 : ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, (w y : ℂ) * (f (h.1, y, h.2) * conj (g (h.1, y, h.2))) =
        (w y : ℂ) * ((((∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖f (h.1, y, h.2) + 1 * g (h.1, y, h.2)‖ ^ 2 : ℝ) : ℂ) -
          (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖f (h.1, y, h.2) + -1 * g (h.1, y, h.2)‖ ^ 2 : ℝ) +
          Complex.I * (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖f (h.1, y, h.2) + Complex.I * g (h.1, y, h.2)‖ ^ 2 : ℝ) -
          Complex.I * (∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, ‖f (h.1, y, h.2) + -Complex.I * g (h.1, y, h.2)‖ ^ 2 : ℝ)) / 4) := by
      rw [integral_const_mul, ← integral_box_polar (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun h => polarization _ _)
    change (((P₁ * P₂)⁻¹ : ℝ) : ℂ) * ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, (w y : ℂ) * (f (h.1, y, h.2) * conj (g (h.1, y, h.2))) = _
    rw [e1]
    push_cast
    ring
  rw [hterm, hval]
  exact hsum

end ShearStability.Fourier
