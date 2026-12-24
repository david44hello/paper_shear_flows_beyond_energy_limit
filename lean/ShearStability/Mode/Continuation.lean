-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Mode.Setup
public import ShearStability.Mode.Volterra
public import ShearStability.Mode.WeakLine

/-!
# Unique continuation for one mode of the critical equation (proof of Theorem 2)

Two families of test modes, `(b χ, 0, -a χ)` and `(i k₀ D, ψ, i k₂ D)` with `D = ψ' + (ρ'/ρ) ψ`, turn the equation into weak
equations of first and second order for two combinations of the tangential components of the derivative. The normal
component comes from the divergence condition. So the mode and its derivative are bounded by their own antiderivative from
a point of the interval of zeros, and Gronwall's lemma gives the claim.
-/

@[expose] public section

namespace ShearStability.Mode

open MeasureTheory Set Filter Topology Asymptotics
open scoped ContDiff ComplexConjugate

/-! ### Modes on compact intervals -/

/-- The squared length of the wavevector is positive in the channel. -/
private theorem mode_wavevector_sq_pos
    {c : Coeff} (hc : c.Regular) {y : ℝ} (hy : c.α < y) :
    0 < c.a ^ 2 + c.b y ^ 2 := by
  rcases hc.wavevector y hy with ha | hb
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)

/-- Each component of the weak derivative is integrable from any interior point to the wall. -/
private theorem mode_intervalIntegrable_to_wall
    {c : Coeff} {f g : ℝ → Fin 3 → ℂ} (hf : c.IsMode f g)
    {x : ℝ} (hx : x ∈ Ioc c.α c.β) (i : Fin 3) :
    IntervalIntegrable (fun t => g t i) volume x c.β := by
  rcases lt_or_eq_of_le hx.2 with hlt | heq
  · exact hf.integrable x hx.1 hlt i
  · simpa [heq]

/-- The weak derivative is integrable between any two points of the half-open interval. -/
private theorem mode_intervalIntegrable
    {c : Coeff} {f g : ℝ → Fin 3 → ℂ} (hf : c.IsMode f g)
    {x y : ℝ} (hx : x ∈ Ioc c.α c.β) (hy : y ∈ Ioc c.α c.β)
    (i : Fin 3) :
    IntervalIntegrable (fun t => g t i) volume x y := by
  exact (mode_intervalIntegrable_to_wall hf hx i).trans
    (mode_intervalIntegrable_to_wall hf hy i).symm

/-- Each component of the weak derivative is integrable on compact subintervals,
including both endpoints. -/
private theorem mode_g_integrableOn_Icc
    {c : Coeff} {f g : ℝ → Fin 3 → ℂ} (hf : c.IsMode f g)
    {l r : ℝ} (hl : l ∈ Ioc c.α c.β) (hr : r ∈ Ioc c.α c.β)
    (i : Fin 3) :
    IntegrableOn (fun t => g t i) (Icc l r) := by
  let d : ℝ := (c.α + l) / 2
  have hdα : c.α < d := by
    dsimp [d]
    linarith [hl.1]
  have hdl : d < l := by
    dsimp [d]
    linarith [hl.1]
  have hdβ : d < c.β := lt_of_lt_of_le hdl hl.2
  have hg : IntegrableOn (fun t => g t i) (Ioc d c.β) :=
    (hf.integrable d hdα hdβ i).1
  apply hg.mono_set
  intro t ht
  exact ⟨lt_of_lt_of_le hdl ht.1, le_trans ht.2 hr.2⟩

/-- Change the base point in the integral representation of a mode. -/
private theorem mode_eq_add_integral
    {c : Coeff} {f g : ℝ → Fin 3 → ℂ} (hf : c.IsMode f g)
    {x y : ℝ} (hx : x ∈ Ioc c.α c.β) (hy : y ∈ Ioc c.α c.β)
    (i : Fin 3) :
    f y i = f x i + ∫ t in x..y, g t i := by
  have hadd :
      (∫ t in x..y, g t i) + (∫ t in y..c.β, g t i) =
        ∫ t in x..c.β, g t i :=
    intervalIntegral.integral_add_adjacent_intervals
      (mode_intervalIntegrable hf hx hy i)
      (mode_intervalIntegrable_to_wall hf hy i)
  rw [hf.eq_integral y hy.1 hy.2 i, hf.eq_integral x hx.1 hx.2 i, ← hadd]
  abel

/-- Each component of a mode is continuous on compact subintervals, including at the wall. -/
private theorem mode_component_continuousOn_Icc
    {c : Coeff} {f g : ℝ → Fin 3 → ℂ} (hf : c.IsMode f g)
    {l r : ℝ} (hl : l ∈ Ioc c.α c.β) (hr : r ∈ Ioc c.α c.β)
    (hlr : l ≤ r) (i : Fin 3) :
    ContinuousOn (fun y => f y i) (Icc l r) := by
  have hprim :
      ContinuousOn (fun y => ∫ t in l..y, g t i) (Icc l r) := by
    simpa only [uIcc_of_le hlr] using
      (intervalIntegral.continuousOn_primitive_interval'
        (mode_intervalIntegrable hf hl hr i)
        (left_mem_uIcc : l ∈ uIcc l r))
  have hsum :
      ContinuousOn (fun y => f l i + ∫ t in l..y, g t i) (Icc l r) :=
    continuousOn_const.add hprim
  apply hsum.congr
  intro y hy
  have hy' : y ∈ Ioc c.α c.β :=
    ⟨lt_of_lt_of_le hl.1 hy.1, le_trans hy.2 hr.2⟩
  first
  | exact mode_eq_add_integral hf hl hy' i
  | exact (mode_eq_add_integral hf hl hy' i).symm

/-- At a zero of the mode, the integral representation has no constant term. -/
private theorem mode_eq_integral_from_zero
    {c : Coeff} {f g : ℝ → Fin 3 → ℂ} (hf : c.IsMode f g)
    {x y : ℝ} (hx : x ∈ Ioc c.α c.β) (hfx : f x = 0)
    (hy : y ∈ Ioc c.α c.β) (i : Fin 3) :
    f y i = ∫ t in x..y, g t i := by
  simpa [hfx] using mode_eq_add_integral hf hx hy i

/-- The integral of the weak derivative between two zeros vanishes. -/
private theorem mode_integral_eq_zero_of_eq_zero
    {c : Coeff} {f g : ℝ → Fin 3 → ℂ} (hf : c.IsMode f g)
    {x y : ℝ} (hx : x ∈ Ioc c.α c.β) (hy : y ∈ Ioc c.α c.β)
    (hfx : f x = 0) (hfy : f y = 0) (i : Fin 3) :
    (∫ t in x..y, g t i) = 0 := by
  have h := mode_eq_integral_from_zero hf hx hfx hy i
  simpa [hfy] using h.symm

/-- At a.e. point of the seed interval, each component of the weak derivative is zero. -/
private theorem mode_g_component_eq_zero_ae_on_seed
    {c : Coeff} {f g : ℝ → Fin 3 → ℂ} (hf : c.IsMode f g)
    {l r : ℝ} (hl : l ∈ Ioc c.α c.β) (hr : r ∈ Ioc c.α c.β)
    (hlr : l < r) (hzero : ∀ y ∈ Icc l r, f y = 0) (i : Fin 3) :
    ∀ᵐ y ∂volume.restrict (Ioo l r), g y i = 0 := by
  have hFTC := (mode_intervalIntegrable hf hl hr i).ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hFTC] with y hder hy
  have hycc : y ∈ uIcc l r := by
    simpa only [uIcc_of_le hlr.le] using
      (show y ∈ Icc l r from ⟨hy.1.le, hy.2.le⟩)
  have hEq :
      (fun z => ∫ t in l..z, g t i) =ᶠ[𝓝 y] (fun _ => (0 : ℂ)) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    have hz' : z ∈ Ioc c.α c.β :=
      ⟨lt_of_lt_of_le hl.1 hz.1.le, le_trans hz.2.le hr.2⟩
    exact mode_integral_eq_zero_of_eq_zero hf hl hz'
      (hzero l ⟨le_rfl, hlr.le⟩)
      (hzero z ⟨hz.1.le, hz.2.le⟩) i
  have hzeroDeriv :
      HasDerivAt (fun z => ∫ t in l..z, g t i) (0 : ℂ) y := by
    first
    | exact (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq hEq
    | exact (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq hEq.symm
  exact (hder hycc l left_mem_uIcc).unique hzeroDeriv

/-- The boundary condition at the wall follows directly from the integral representation. -/
private theorem mode_eq_zero_at_wall
    {c : Coeff} (hc : c.Regular) {f g : ℝ → Fin 3 → ℂ}
    (hf : c.IsMode f g) :
    f c.β = 0 := by
  funext i
  simpa using hf.eq_integral c.β hc.lt le_rfl i

/-! ### The coefficients -/

/-- The first component of the wavevector divided by its squared length. -/
noncomputable def Coeff.k₀ (c : Coeff) (y : ℝ) : ℝ := c.a / (c.a ^ 2 + c.b y ^ 2)

/-- The second component of the wavevector divided by its squared length. -/
noncomputable def Coeff.k₂ (c : Coeff) (y : ℝ) : ℝ := c.b y / (c.a ^ 2 + c.b y ^ 2)

/-- The logarithmic derivative of the weight. -/
noncomputable def Coeff.r (c : Coeff) (y : ℝ) : ℝ := deriv c.ρ y / c.ρ y

section coefficients

variable {c : Coeff} (hc : c.Regular)
include hc

private theorem smooth_k₀ : ContDiffOn ℝ ∞ c.k₀ (Ioi c.α) :=
  contDiffOn_const.div (contDiffOn_const.add (hc.smooth_b.pow 2)) fun _ hy => (mode_wavevector_sq_pos hc hy).ne'

private theorem smooth_k₂ : ContDiffOn ℝ ∞ c.k₂ (Ioi c.α) :=
  hc.smooth_b.div (contDiffOn_const.add (hc.smooth_b.pow 2)) fun _ hy => (mode_wavevector_sq_pos hc hy).ne'

private theorem smooth_r : ContDiffOn ℝ ∞ c.r (Ioi c.α) :=
  (hc.smooth_ρ.deriv_of_isOpen isOpen_Ioi (by simp)).div hc.smooth_ρ fun y hy => (hc.ρ_pos y hy).ne'

end coefficients

private theorem hasDerivAt_of_smooth {k : ℝ → ℝ} {α y : ℝ} (hk : ContDiffOn ℝ ∞ k (Ioi α)) (hy : α < y) :
    HasDerivAt k (deriv k y) y :=
  ((hk.contDiffAt (Ioi_mem_nhds hy)).differentiableAt (by simp)).hasDerivAt

private theorem continuousOn_coe {k : ℝ → ℝ} {α β : ℝ} (hk : ContDiffOn ℝ ∞ k (Ioi α)) :
    ContinuousOn (fun y => (k y : ℂ)) (Ioc α β) :=
  Complex.continuous_ofReal.comp_continuousOn (hk.continuousOn.mono fun _ hy => hy.1)

private theorem continuousOn_deriv_coe {k : ℝ → ℝ} {α β : ℝ} (hk : ContDiffOn ℝ ∞ k (Ioi α)) :
    ContinuousOn (fun y => ((deriv k y : ℝ) : ℂ)) (Ioc α β) :=
  continuousOn_coe (hk.deriv_of_isOpen isOpen_Ioi (by simp))

/-! ### Test modes from real test functions -/

private theorem IsBump.eq_zero_of_notMem {α β : ℝ} {χ : ℝ → ℝ} (h : IsBump α β χ) {y : ℝ} (hy : y ∉ Ioo α β) : χ y = 0 := by
  obtain ⟨-, p, q, hp, -, hq, h0⟩ := h
  exact h0 y fun h => hy ⟨hp.trans h.1, h.2.trans hq⟩

private theorem IsBump.hasDerivAt {α β : ℝ} {χ : ℝ → ℝ} (h : IsBump α β χ) (y : ℝ) : HasDerivAt χ (_root_.deriv χ y) y :=
  ((h.smooth.differentiable (by simp)) y).hasDerivAt

/-- Three real test functions and three complex numbers give a test mode, if the divergence vanishes. -/
private theorem isTest_of_bumps {c : Coeff} (hc : c.Regular) {u : Fin 3 → ℝ → ℝ} (s : Fin 3 → ℂ)
    (hu : ∀ i, IsBump c.α c.β (u i))
    (hdiv : ∀ y, c.α < y → y < c.β → s 1 * (deriv c.ρ y * u 1 y + c.ρ y * deriv (u 1) y)
      + Complex.I * c.ρ y * (c.a * (s 0 * u 0 y) + c.b y * (s 2 * u 2 y)) = 0) :
    c.IsTest fun y i => s i * (u i y : ℂ) := by
  refine ⟨contDiff_pi.2 fun i => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hu i).smooth), ?_, ?_⟩
  · obtain ⟨-, p₀, q₀, hp₀, -, hq₀, h₀⟩ := hu 0
    obtain ⟨-, p₁, q₁, hp₁, -, hq₁, h₁⟩ := hu 1
    obtain ⟨-, p₂, q₂, hp₂, -, hq₂, h₂⟩ := hu 2
    refine ⟨min p₀ (min p₁ p₂), max q₀ (max q₁ q₂), lt_min hp₀ (lt_min hp₁ hp₂), max_lt hq₀ (max_lt hq₁ hq₂),
      fun y hy => ?_⟩
    have e₀ := h₀ y fun h => hy ⟨(min_le_left _ _).trans h.1.le, h.2.le.trans (le_max_left _ _)⟩
    have e₁ := h₁ y fun h => hy ⟨((min_le_right _ _).trans (min_le_left _ _)).trans h.1.le,
      h.2.le.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    have e₂ := h₂ y fun h => hy ⟨((min_le_right _ _).trans (min_le_right _ _)).trans h.1.le,
      h.2.le.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    funext i
    fin_cases i <;> simp [e₀, e₁, e₂]
  · intro y hy hy'
    have h1 := ((hasDerivAt_of_smooth hc.smooth_ρ hy).mul ((hu 1).hasDerivAt y)).ofReal_comp.const_mul (s 1)
    have h2 : deriv (fun t => (c.ρ t : ℂ) * (s 1 * (u 1 t : ℂ))) y =
        s 1 * ((deriv c.ρ y * u 1 y + c.ρ y * deriv (u 1) y : ℝ) : ℂ) := by
      rw [← h1.deriv]
      congr 1
      funext t
      simp only [Pi.mul_apply]
      push_cast
      ring
    rw [h2, ← hdiv y hy hy']
    push_cast
    ring

/-- The equation of a mode, tested with three real test functions, as an integral over the line. -/
private theorem integral_eq_zero_of_bumps {c : Coeff} (hc : c.Regular) {C : ℝ → Fin 3 → Fin 3 → ℂ} {f g : ℝ → Fin 3 → ℂ}
    (hS : ∀ φ, c.IsTest φ → ∫ y in c.α..c.β, (c.ρ y : ℂ) *
      ∑ i, (g y i * conj (deriv (fun t => φ t i) y) + (∑ j, C y i j * f y j) * conj (φ y i)) = 0)
    {u : Fin 3 → ℝ → ℝ} (s : Fin 3 → ℂ) (hu : ∀ i, IsBump c.α c.β (u i))
    (hdiv : ∀ y, c.α < y → y < c.β → s 1 * (deriv c.ρ y * u 1 y + c.ρ y * deriv (u 1) y)
      + Complex.I * c.ρ y * (c.a * (s 0 * u 0 y) + c.b y * (s 2 * u 2 y)) = 0) :
    ∫ y, (c.ρ y : ℂ) * ∑ i, conj (s i) *
      (g y i * ((deriv (u i) y : ℝ) : ℂ) + (∑ j, C y i j * f y j) * (u i y : ℂ)) = 0 := by
  rw [← hS _ (isTest_of_bumps hc s hu hdiv), ← intervalIntegral.integral_eq_integral_of_support_subset
    (a := c.α) (b := c.β)]
  · refine intervalIntegral.integral_congr fun y _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : deriv (fun t => s i * (u i t : ℂ)) y = s i * ((deriv (u i) y : ℝ) : ℂ) :=
      (((hu i).hasDerivAt y).ofReal_comp.const_mul (s i)).deriv
    rw [h1, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    ring
  · intro y hy
    by_contra h
    have h' : y ∉ Ioo c.α c.β := fun h' => h (Ioo_subset_Ioc_self h')
    exact hy (by simp [fun i => (hu i).eq_zero_of_notMem h', fun i => (hu i).deriv.eq_zero_of_notMem h'])

section equations

variable {c : Coeff} (hc : c.Regular) {C : ℝ → Fin 3 → Fin 3 → ℂ} {f g : ℝ → Fin 3 → ℂ}
  (hS : ∀ φ, c.IsTest φ → ∫ y in c.α..c.β, (c.ρ y : ℂ) *
    ∑ i, (g y i * conj (deriv (fun t => φ t i) y) + (∑ j, C y i j * f y j) * conj (φ y i)) = 0)
include hc hS

/-- The test modes `(b χ, 0, -a χ)`. -/
private theorem first_equation {χ : ℝ → ℝ} (hχ : IsBump c.α c.β χ) :
    ∫ y, (((c.ρ y : ℂ) * (c.b y * g y 0) + -(c.ρ y * c.a) * g y 2) * ((deriv χ y : ℝ) : ℂ) +
      ((c.ρ y * (deriv c.b y : ℝ)) * g y 0 + (c.ρ y * c.b y) * (∑ j, C y 0 j * f y j)
        + -(c.ρ y * c.a) * ∑ j, C y 2 j * f y j) * (χ y : ℂ)) = 0 := by
  have hu : ∀ i, IsBump c.α c.β ((![fun y => c.b y * χ y, χ, χ] : Fin 3 → ℝ → ℝ) i) := by
    intro i
    fin_cases i
    · exact hχ.mul_left hc.smooth_b
    · exact hχ
    · exact hχ
  rw [← integral_eq_zero_of_bumps hc hS ![1, 0, -c.a] hu (fun y _ _ => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast
    ring)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Ioo c.α c.β
  · have hd : deriv (fun y => c.b y * χ y) y = deriv c.b y * χ y + c.b y * deriv χ y :=
      ((hasDerivAt_of_smooth hc.smooth_b hy.1).mul (hχ.hasDerivAt y)).deriv
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hd, map_one, map_zero, map_neg, Complex.conj_ofReal]
    push_cast
    ring
  · have h0 := fun i => (hu i).eq_zero_of_notMem hy
    have h1 := fun i => (hu i).deriv.eq_zero_of_notMem hy
    simp only [h0, h1, hχ.eq_zero_of_notMem hy, hχ.deriv.eq_zero_of_notMem hy]
    simp

/-- The test modes `(i k₀ D, ψ, i k₂ D)` with `D = ψ' + (ρ'/ρ) ψ`. -/
private theorem second_equation {ψ : ℝ → ℝ} (hψ : IsBump c.α c.β ψ) {P Q : ℝ → ℂ}
    (hP : ∀ y, P y = -(Complex.I * c.ρ y) * (c.k₀ y * g y 0 + c.k₂ y * g y 2))
    (hQ : ∀ y, Q y = -(Complex.I * c.ρ y) * ((deriv c.k₀ y : ℝ) * g y 0 + (deriv c.k₂ y : ℝ) * g y 2
      + c.k₀ y * (∑ j, C y 0 j * f y j) + c.k₂ y * ∑ j, C y 2 j * f y j)) :
    ∫ y, (P y * ((deriv (deriv ψ) y : ℝ) : ℂ) + (c.r y * P y + Q y + c.ρ y * g y 1) * ((deriv ψ y : ℝ) : ℂ)
      + ((deriv c.r y : ℝ) * P y + c.r y * Q y + c.ρ y * ∑ j, C y 1 j * f y j) * (ψ y : ℂ)) = 0 := by
  have hD : IsBump c.α c.β fun y => deriv ψ y + c.r y * ψ y := hψ.deriv.add (hψ.mul_left (smooth_r hc))
  have hu : ∀ i, IsBump c.α c.β ((![fun y => c.k₀ y * (deriv ψ y + c.r y * ψ y), ψ,
      fun y => c.k₂ y * (deriv ψ y + c.r y * ψ y)] : Fin 3 → ℝ → ℝ) i) := by
    intro i
    fin_cases i
    · exact hD.mul_left (smooth_k₀ hc)
    · exact hψ
    · exact hD.mul_left (smooth_k₂ hc)
  rw [← integral_eq_zero_of_bumps hc hS ![Complex.I, 1, Complex.I] hu (fun y hy _ => by
    have hk : c.a * c.k₀ y + c.b y * c.k₂ y = 1 := by
      have := (mode_wavevector_sq_pos hc hy).ne'
      simp only [Coeff.k₀, Coeff.k₂]; field_simp
    have hr : c.ρ y * c.r y = deriv c.ρ y := by
      have := (hc.ρ_pos y hy).ne'
      simp only [Coeff.r]; field_simp
    have hk' : (c.a : ℂ) * c.k₀ y + c.b y * c.k₂ y = 1 := by exact_mod_cast hk
    have hr' : (c.ρ y : ℂ) * c.r y = (deriv c.ρ y : ℝ) := by exact_mod_cast hr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast
    linear_combination (-(ψ y : ℂ)) * hr' + (c.ρ y * ((deriv ψ y : ℝ) + c.r y * ψ y) : ℂ) *
      ((c.a * c.k₀ y + c.b y * c.k₂ y : ℂ) * Complex.I_sq - hk'))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Ioo c.α c.β
  · have hDd : HasDerivAt (fun y => deriv ψ y + c.r y * ψ y)
        (deriv (deriv ψ) y + (deriv c.r y * ψ y + c.r y * deriv ψ y)) y :=
      (hψ.deriv.hasDerivAt y).add ((hasDerivAt_of_smooth (smooth_r hc) hy.1).mul (hψ.hasDerivAt y))
    have hd₀ := ((hasDerivAt_of_smooth (smooth_k₀ hc) hy.1).mul hDd).deriv
    have hd₂ := ((hasDerivAt_of_smooth (smooth_k₂ hc) hy.1).mul hDd).deriv
    have hd₀ : deriv (fun y => c.k₀ y * (deriv ψ y + c.r y * ψ y)) y = _ := hd₀
    have hd₂ : deriv (fun y => c.k₂ y * (deriv ψ y + c.r y * ψ y)) y = _ := hd₂
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hd₀, hd₂, map_one, Complex.conj_I, hP, hQ]
    push_cast
    ring
  · have h0 := fun i => (hu i).eq_zero_of_notMem hy
    have h1 := fun i => (hu i).deriv.eq_zero_of_notMem hy
    simp only [h0, h1, hψ.eq_zero_of_notMem hy, hψ.deriv.eq_zero_of_notMem hy, hψ.deriv.deriv.eq_zero_of_notMem hy]
    simp

end equations

/-! ### Functions controlled by the mode -/

/-- A locally integrable function that vanishes on the interval `(s, t)` and is bounded by `E` on `(l, r)`. -/
private structure Controlled (α β s t l r : ℝ) (E : ℝ → ℝ) (F : ℝ → ℂ) : Prop where
  locInt : LocallyIntegrableOn F (Ioo α β)
  seed : ∀ᵐ y, y ∈ Ioo s t → F y = 0
  bound : F =O[lineAe l r] E

namespace Controlled

variable {α β s t l r : ℝ} {E : ℝ → ℝ} {F G : ℝ → ℂ}

private theorem add (hF : Controlled α β s t l r E F) (hG : Controlled α β s t l r E G) :
    Controlled α β s t l r E fun y => F y + G y :=
  ⟨hF.locInt.add hG.locInt, by filter_upwards [hF.seed, hG.seed] with y h1 h2 hy; rw [h1 hy, h2 hy, add_zero],
    hF.bound.add hG.bound⟩

private theorem mul (hl : α < l) (hr : r < β) {k : ℝ → ℂ} (hk : ContinuousOn k (Ioc α β))
    (hF : Controlled α β s t l r E F) : Controlled α β s t l r E fun y => k y * F y :=
  ⟨locInt_mul hF.locInt (hk.mono Ioo_subset_Ioc_self),
    by filter_upwards [hF.seed] with y h1 hy; rw [h1 hy, mul_zero],
    isBigO_mul_left (hk.mono fun _ hy => ⟨hl.trans_le hy.1, hy.2.trans hr.le⟩) hF.bound⟩

end Controlled

/-- The estimate: the derivative of the mode vanishes almost everywhere on every compact interval around the zeros. -/
private theorem derivative_ae_eq_zero {c : Coeff} (hc : c.Regular) {C : ℝ → Fin 3 → Fin 3 → ℂ}
    (hC : ∀ i j, ContinuousOn (fun y => C y i j) (Ioc c.α c.β)) {f g : ℝ → Fin 3 → ℂ} (hf : c.IsMode f g)
    (hS : ∀ φ, c.IsTest φ → ∫ y in c.α..c.β, (c.ρ y : ℂ) *
      ∑ i, (g y i * conj (deriv (fun t => φ t i) y) + (∑ j, C y i j * f y j) * conj (φ y i)) = 0)
    {s t l r : ℝ} (hs : c.α < s) (hst : s < t) (ht : t < c.β) (hzero : ∀ y ∈ Icc s t, f y = 0)
    (hl : c.α < l) (hls : l ≤ s) (htr : t ≤ r) (hr : r < c.β) (i : Fin 3) :
    ∀ᵐ y, y ∈ Ioo l r → g y i = 0 := by
  have hsI : s ∈ Ioo c.α c.β := ⟨hs, hst.trans ht⟩
  have hsJ : s ∈ Ioc c.α c.β := Ioo_subset_Ioc_self hsI
  have htJ : t ∈ Ioc c.α c.β := ⟨hs.trans hst, ht.le⟩
  have hslr : s ∈ Icc l r := ⟨hls, hst.le.trans htr⟩
  have hlJ : l ∈ Ioc c.α c.β := ⟨hl, by linarith⟩
  have hrJ : r ∈ Ioc c.α c.β := ⟨by linarith, hr.le⟩
  have hlr : l ≤ r := hslr.1.trans hslr.2
  have hsub : Ioo l r ⊆ Ioo c.α c.β := Ioo_subset_Ioo hl.le hr.le
  let E : ℝ → ℝ := fun y => ∑ i, (‖g y i‖ + ‖f y i‖)
  have hE0 : ∀ y, 0 ≤ E y := fun y => Finset.sum_nonneg fun i _ => by positivity
  have hEg : ∀ y i, ‖g y i‖ ≤ E y := fun y i =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans
      (Finset.single_le_sum (f := fun i => ‖g y i‖ + ‖f y i‖) (fun i _ => by positivity) (Finset.mem_univ i))
  have hEf : ∀ y i, ‖f y i‖ ≤ E y := fun y i =>
    (le_add_of_nonneg_left (norm_nonneg _)).trans
      (Finset.single_le_sum (f := fun i => ‖g y i‖ + ‖f y i‖) (fun i _ => by positivity) (Finset.mem_univ i))
  have hE : IntegrableOn E (Icc l r) := integrable_finset_sum _ fun i _ =>
    (mode_g_integrableOn_Icc hf hlJ hrJ i).norm.add
      (mode_component_continuousOn_Icc hf hlJ hrJ hlr i).integrableOn_Icc.norm
  -- the components of the mode and of its derivative are controlled
  have hg : ∀ i, Controlled c.α c.β s t l r E fun y => g y i := fun i => by
    refine ⟨(locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed).2 fun k hk hkc => ?_, ?_,
      IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)⟩
    · rcases k.eq_empty_or_nonempty with he | hne
      · simp [he]
      · obtain ⟨p, hpk, hp⟩ := hkc.exists_isLeast hne
        obtain ⟨q, hqk, hq⟩ := hkc.exists_isGreatest hne
        exact (mode_g_integrableOn_Icc hf (Ioo_subset_Ioc_self (hk hpk)) (Ioo_subset_Ioc_self (hk hqk)) i).mono_set
          fun y hy => ⟨hp hy, hq hy⟩
    · exact (ae_restrict_iff' measurableSet_Ioo).1 (mode_g_component_eq_zero_ae_on_seed hf hsJ htJ hst hzero i)
    · rw [one_mul, Real.norm_of_nonneg (hE0 y)]
      exact hEg y i
  have hf_int : ∀ i, ∀ y ∈ Ioo c.α c.β, f y i = ∫ u in s..y, g u i := fun i y hy =>
    mode_eq_integral_from_zero hf hsJ (hzero s ⟨le_rfl, hst.le⟩) (Ioo_subset_Ioc_self hy) i
  have hfc : ∀ i, Controlled c.α c.β s t l r E fun y => f y i := fun i => by
    refine ⟨((locInt_continuousOn_primitive (hg i).locInt hsI).congr (hf_int i)).locallyIntegrableOn
      measurableSet_Ioo, ae_of_all _ fun y hy => by simp [hzero y (Ioo_subset_Icc_self hy)],
      IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)⟩
    rw [one_mul, Real.norm_of_nonneg (hE0 y)]
    exact hEf y i
  have hCf : ∀ i, Controlled c.α c.β s t l r E fun y => ∑ j, C y i j * f y j := fun i => by
    simp only [Fin.sum_univ_three]
    exact (((hfc 0).mul hl hr (hC i 0)).add ((hfc 1).mul hl hr (hC i 1))).add ((hfc 2).mul hl hr (hC i 2))
  -- the coefficients are continuous
  have kρ := continuousOn_coe (β := c.β) hc.smooth_ρ
  have kb := continuousOn_coe (β := c.β) hc.smooth_b
  have kb' := continuousOn_deriv_coe (β := c.β) hc.smooth_b
  have k0 := continuousOn_coe (β := c.β) (smooth_k₀ hc)
  have k0' := continuousOn_deriv_coe (β := c.β) (smooth_k₀ hc)
  have k2 := continuousOn_coe (β := c.β) (smooth_k₂ hc)
  have k2' := continuousOn_deriv_coe (β := c.β) (smooth_k₂ hc)
  have kr := continuousOn_coe (β := c.β) (smooth_r hc)
  have kr' := continuousOn_deriv_coe (β := c.β) (smooth_r hc)
  have ka : ContinuousOn (fun _ : ℝ => (c.a : ℂ)) (Ioc c.α c.β) := continuousOn_const
  have kI : ContinuousOn (fun _ : ℝ => Complex.I) (Ioc c.α c.β) := continuousOn_const
  have kρi : ContinuousOn (fun y => (c.ρ y : ℂ)⁻¹) (Ioc c.α c.β) := kρ.inv₀ fun y hy => by
    exact_mod_cast (hc.ρ_pos y hy.1).ne'
  have hsubI : Icc l r ⊆ Ioc c.α c.β := fun y hy => ⟨hl.trans_le hy.1, hy.2.trans hr.le⟩
  let W : ℝ → ℝ := fun y => ∫ u in s..y, E u
  -- the equation of first order
  let F : ℝ → ℂ := fun y => (c.ρ y : ℂ) * (c.b y * g y 0) + -(c.ρ y * c.a) * g y 2
  let H : ℝ → ℂ := fun y => (c.ρ y * (deriv c.b y : ℝ)) * g y 0 + (c.ρ y * c.b y) * (∑ j, C y 0 j * f y j)
    + -(c.ρ y * c.a) * ∑ j, C y 2 j * f y j
  have cF : Controlled c.α c.β s t l r E F :=
    (((hg 0).mul hl hr kb).mul hl hr kρ).add ((hg 2).mul hl hr (kρ.mul ka).neg)
  have cH : Controlled c.α c.β s t l r E H :=
    (((hg 0).mul hl hr (kρ.mul kb')).add ((hCf 0).mul hl hr (kρ.mul kb))).add ((hCf 2).mul hl hr (kρ.mul ka).neg)
  have eF := ae_eq_integral_of_seed cF.locInt cH.locInt hs hst ht cF.seed cH.seed fun χ hχ => first_equation hc hS hχ
  have bF : F =O[lineAe l r] W := by
    refine (isBigO_integral hE hE0 hslr cH.bound).congr' ((ae_restrict_iff' measurableSet_Ioo).2 ?_) EventuallyEq.rfl
    filter_upwards [eF] with y hy hy'
    exact (hy (hsub hy')).symm
  -- the equation of second order
  let P : ℝ → ℂ := fun y => -(Complex.I * c.ρ y) * (c.k₀ y * g y 0 + c.k₂ y * g y 2)
  let Q : ℝ → ℂ := fun y => -(Complex.I * c.ρ y) * ((deriv c.k₀ y : ℝ) * g y 0 + (deriv c.k₂ y : ℝ) * g y 2
      + c.k₀ y * (∑ j, C y 0 j * f y j) + c.k₂ y * ∑ j, C y 2 j * f y j)
  let T : ℝ → ℂ := fun y => c.r y * P y + Q y + c.ρ y * g y 1
  let S : ℝ → ℂ := fun y => (deriv c.r y : ℝ) * P y + c.r y * Q y + c.ρ y * ∑ j, C y 1 j * f y j
  have cP : Controlled c.α c.β s t l r E P :=
    (((hg 0).mul hl hr k0).add ((hg 2).mul hl hr k2)).mul hl hr (kI.mul kρ).neg
  have cQ : Controlled c.α c.β s t l r E Q :=
    ((((hg 0).mul hl hr k0').add ((hg 2).mul hl hr k2')).add ((hCf 0).mul hl hr k0)).add ((hCf 2).mul hl hr k2)
      |>.mul hl hr (kI.mul kρ).neg
  have cT : Controlled c.α c.β s t l r E T := ((cP.mul hl hr kr).add cQ).add ((hg 1).mul hl hr kρ)
  have cS : Controlled c.α c.β s t l r E S := ((cP.mul hl hr kr').add (cQ.mul hl hr kr)).add ((hCf 1).mul hl hr kρ)
  have eP := ae_eq_iterated_integral_of_seed cP.locInt cT.locInt cS.locInt hs hst ht cP.seed cT.seed cS.seed
    fun ψ hψ => second_equation hc hS hψ (P := P) (Q := Q) (fun _ => rfl) (fun _ => rfl)
  have bP : P =O[lineAe l r] W := by
    refine ((isBigO_integral hE hE0 hslr cT.bound).sub
      (isBigO_integral_integral hE hE0 hslr (isBigO_integral hE hE0 hslr cS.bound))).congr'
      ((ae_restrict_iff' measurableSet_Ioo).2 ?_) EventuallyEq.rfl
    filter_upwards [eP] with y hy hy'
    rw [hy (hsub hy')]
    exact (intervalIntegral.integral_sub (locInt_intervalIntegrable cT.locInt hsI (hsub hy'))
      (locInt_intervalIntegrable (locInt_primitive cS.locInt hsI) hsI (hsub hy'))).symm
  -- all components are bounded by the antiderivative
  have bf : ∀ i, (fun y => f y i) =O[lineAe l r] W := fun i =>
    (isBigO_integral hE hE0 hslr (hg i).bound).congr' ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _
      fun y hy => (hf_int i y (hsub hy)).symm)) EventuallyEq.rfl
  have b1 : (fun y => g y 1) =O[lineAe l r] W := by
    refine ((isBigO_mul_left (kr.mono hsubI) (bf 1)).neg_left.sub (isBigO_mul_left (kI.mono hsubI)
      ((isBigO_mul_left (ka.mono hsubI) (bf 0)).add (isBigO_mul_left (kb.mono hsubI) (bf 2))))).congr'
      ((ae_restrict_iff' measurableSet_Ioo).2 ?_) EventuallyEq.rfl
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hf.divergence_eq_zero] with y hy hy'
    have h1 := hy (hsub hy')
    have hρ : (c.ρ y : ℂ) ≠ 0 := by exact_mod_cast (hc.ρ_pos y (hsub hy').1).ne'
    have h2 : (c.r y : ℂ) = ((deriv c.ρ y : ℝ) : ℂ) / c.ρ y := by simp only [Coeff.r]; push_cast; rfl
    simp only [h2]
    field_simp
    linear_combination -h1
  have hk : ∀ y ∈ Ioo l r, (c.a : ℂ) ^ 2 + (c.b y : ℂ) ^ 2 ≠ 0 := fun y hy => by
    exact_mod_cast (mode_wavevector_sq_pos hc (hsub hy).1).ne'
  have hk₀ : ∀ y, (c.k₀ y : ℂ) = c.a / ((c.a : ℂ) ^ 2 + (c.b y : ℂ) ^ 2) := fun y => by
    simp only [Coeff.k₀]; push_cast; rfl
  have hk₂ : ∀ y, (c.k₂ y : ℂ) = c.b y / ((c.a : ℂ) ^ 2 + (c.b y : ℂ) ^ 2) := fun y => by
    simp only [Coeff.k₂]; push_cast; rfl
  have b0 : (fun y => g y 0) =O[lineAe l r] W := by
    refine ((isBigO_mul_left ((k2.mul kρi).mono hsubI) bF).add
      (isBigO_mul_left (((ka.mul kI).mul kρi).mono hsubI) bP)).congr'
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => ?_)) EventuallyEq.rfl
    have hρ : (c.ρ y : ℂ) ≠ 0 := by exact_mod_cast (hc.ρ_pos y (hsub hy).1).ne'
    have hky := hk y hy
    simp only [F, P, hk₀, hk₂, Pi.mul_apply]
    field_simp
    linear_combination (-(c.a : ℂ) * (c.a * g y 0 + c.b y * g y 2)) * Complex.I_sq
  have b2 : (fun y => g y 2) =O[lineAe l r] W := by
    refine ((isBigO_mul_left ((k0.mul kρi).neg.mono hsubI) bF).add
      (isBigO_mul_left (((kb.mul kI).mul kρi).mono hsubI) bP)).congr'
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => ?_)) EventuallyEq.rfl
    have hρ : (c.ρ y : ℂ) ≠ 0 := by exact_mod_cast (hc.ρ_pos y (hsub hy).1).ne'
    have hky := hk y hy
    simp only [F, P, hk₀, hk₂, Pi.mul_apply, Pi.neg_apply]
    field_simp
    linear_combination (-(c.b y : ℂ) * (c.a * g y 0 + c.b y * g y 2)) * Complex.I_sq
  have bg : ∀ i, (fun y => g y i) =O[lineAe l r] W := fun i => by
    fin_cases i
    · exact b0
    · exact b1
    · exact b2
  have hEs : E = ∑ i, fun y => ‖g y i‖ + ‖f y i‖ := by
    funext y
    simp only [E, Finset.sum_apply]
  have bE : E =O[lineAe l r] W := hEs ▸ IsBigO.sum fun i _ => (bg i).norm_left.add (bf i).norm_left
  filter_upwards [ae_eq_zero_of_isBigO_integral hE hE0 hslr bE] with y hy hy'
  exact norm_le_zero_iff.1 ((hEg y i).trans_eq (hy hy'))

/-! ### The theorem -/

/-- Let `f` be a mode with `∫ ρ (f' · φ' + (C f) · φ) = 0` for all test modes, with a continuous matrix `C`. If `f` vanishes
on an interval, it vanishes everywhere. -/
theorem eq_zero_of_eq_zero_on_interval (c : Coeff) (hc : c.Regular) (C : ℝ → Fin 3 → Fin 3 → ℂ)
    (hC : ∀ i j, ContinuousOn (fun y => C y i j) (Ioc c.α c.β)) {f g : ℝ → Fin 3 → ℂ} (hf : c.IsMode f g)
    (hS : ∀ φ, c.IsTest φ → ∫ y in c.α..c.β, (c.ρ y : ℂ) *
      ∑ i, (g y i * conj (deriv (fun t => φ t i) y) + (∑ j, C y i j * f y j) * conj (φ y i)) = 0)
    {y₁ y₂ : ℝ} (h₁ : c.α < y₁) (h₁₂ : y₁ < y₂) (h₂ : y₂ < c.β) (hzero : ∀ y ∈ Icc y₁ y₂, f y = 0) :
    ∀ y ∈ Ioc c.α c.β, f y = 0 := by
  intro y hy
  rcases lt_or_eq_of_le hy.2 with hyβ | rfl
  · obtain ⟨l, hl, hl'⟩ := exists_between (lt_min hy.1 h₁)
    obtain ⟨r, hr', hr⟩ := exists_between (max_lt hyβ h₂)
    have hly := hl'.trans_le (min_le_left _ _)
    have hls := hl'.trans_le (min_le_right _ _)
    have hyr := (le_max_left _ _).trans_lt hr'
    have htr := (le_max_right _ _).trans_lt hr'
    funext i
    rw [mode_eq_integral_from_zero hf ⟨h₁, (h₁₂.trans h₂).le⟩ (hzero y₁ ⟨le_rfl, h₁₂.le⟩) hy i, Pi.zero_apply,
      ← intervalIntegral.integral_zero (a := y₁) (b := y) (μ := volume)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [derivative_ae_eq_zero hc hC hf hS h₁ h₁₂ h₂ hzero hl hls.le htr.le hr i] with u hu hu'
    exact hu ⟨(lt_min hls hly).trans hu'.1, hu'.2.trans_lt (max_lt (h₁₂.trans htr) hyr)⟩
  · exact mode_eq_zero_at_wall hc hf

end ShearStability.Mode
