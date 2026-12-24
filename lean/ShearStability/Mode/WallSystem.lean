-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Mode.Setup
public import ShearStability.Mode.WallWeak
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The equations of a neutral mode

From the weak equation `A f = i θ f` with divergence-free test modes to the pointwise equations with a pressure.
-/

@[expose] public section

namespace ShearStability.Mode

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

/-- `k² = a² + b²`. -/
def Coeff.waveSq (c : Coeff) (y : ℝ) : ℝ := c.a ^ 2 + c.b y ^ 2

theorem Coeff.Regular.waveSq_pos {c : Coeff} (hc : c.Regular) {y : ℝ} (hy : c.α < y) : 0 < c.waveSq y := by
  unfold Coeff.waveSq
  rcases hc.wavevector y hy with h | h
  · have := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (c.b y)]
  · have := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg c.a]

theorem Coeff.Regular.contDiffOn_waveSq {c : Coeff} (hc : c.Regular) : ContDiffOn ℝ ∞ c.waveSq (Ioi c.α) :=
  contDiffOn_const.add (hc.smooth_b.pow 2)

/-! ## Two families of test modes -/

/-- The test mode `(b χ, 0, -a χ)`. -/
noncomputable def crossTest (c : Coeff) (χ : ℝ → ℝ) (y : ℝ) : Fin 3 → ℂ :=
  ![(c.b y : ℂ) * χ y, 0, (-c.a : ℂ) * χ y]

/-- The test mode `(i a χ' / (ρ k²), χ / ρ, i b χ' / (ρ k²))`. -/
noncomputable def pressureTest (c : Coeff) (χ : ℝ → ℝ) (y : ℝ) : Fin 3 → ℂ :=
  ![Complex.I * ((c.a / (c.ρ y * c.waveSq y) : ℝ) : ℂ) * (deriv χ y : ℝ), (((c.ρ y)⁻¹ : ℝ) : ℂ) * χ y,
    Complex.I * ((c.b y / (c.ρ y * c.waveSq y) : ℝ) : ℂ) * (deriv χ y : ℝ)]

theorem isTest_crossTest {c : Coeff} (hc : c.Regular) {χ : ℝ → ℝ} (hχ : IsWallBump c.α c.β χ) :
    c.IsTest (crossTest c χ) where
  smooth := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact hχ.contDiff_mul isOpen_Ioi (fun y hy => hy.1) (Complex.ofRealCLM.contDiff.comp_contDiffOn hc.smooth_b)
    · exact contDiff_const
    · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hχ.smooth)
  support := by
    obtain ⟨y₁, y₂, h1, -, h2, h⟩ := hχ.exists_Icc hc.lt
    refine ⟨y₁, y₂, h1, h2, fun y hy => ?_⟩
    ext i
    fin_cases i <;> simp [crossTest, h y hy]
  divergence_eq_zero := fun y _ _ => by
    simp [crossTest]
    exact Or.inr (by ring)

theorem isTest_pressureTest {c : Coeff} (hc : c.Regular) {χ : ℝ → ℝ} (hχ : IsWallBump c.α c.β χ) :
    c.IsTest (pressureTest c χ) where
  smooth := by
    have hρk : ContDiffOn ℝ ∞ (fun y => c.ρ y * c.waveSq y) (Ioi c.α) := hc.smooth_ρ.mul hc.contDiffOn_waveSq
    have hne : ∀ y ∈ Ioi c.α, c.ρ y * c.waveSq y ≠ 0 := fun y hy =>
      (mul_pos (hc.ρ_pos y hy) (hc.waveSq_pos hy)).ne'
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact hχ.deriv.contDiff_mul isOpen_Ioi (fun y hy => hy.1)
        (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.div hρk hne)))
    · exact hχ.contDiff_mul isOpen_Ioi (fun y hy => hy.1)
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (hc.smooth_ρ.inv fun y hy => (hc.ρ_pos y hy).ne'))
    · exact hχ.deriv.contDiff_mul isOpen_Ioi (fun y hy => hy.1)
        (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (hc.smooth_b.div hρk hne)))
  support := by
    obtain ⟨y₁, y₂, h1, h12, h2, h⟩ := hχ.exists_Icc hc.lt
    have hsupp : tsupport χ ⊆ Icc y₁ y₂ := closure_minimal (fun y hy => by
      by_contra hn
      exact hy (h y hn)) isClosed_Icc
    refine ⟨y₁, y₂, h1, h2, fun y hy => ?_⟩
    have h' : deriv χ y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hsupp (tsupport_deriv_subset hm))
    ext i
    fin_cases i <;> simp [pressureTest, h y hy, h']
  divergence_eq_zero := fun y hy _ => by
    have hρ : ((c.ρ y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc.ρ_pos y hy).ne'
    have hk : ((c.waveSq y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc.waveSq_pos hy).ne'
    have hd : deriv (fun t => (c.ρ t : ℂ) * pressureTest c χ t 1) y = (deriv χ y : ℝ) := by
      refine ((hχ.hasDerivAt_ofReal y).congr_of_eventuallyEq ?_).deriv
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      have hρt : ((c.ρ t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc.ρ_pos t ht).ne'
      simp only [pressureTest, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_inv]
      field_simp
    rw [hd]
    have hk' : ((c.waveSq y : ℝ) : ℂ) = (c.a : ℂ) ^ 2 + (c.b y : ℂ) ^ 2 := by
      simp [Coeff.waveSq]
    simp only [pressureTest, Matrix.cons_val_zero, Matrix.cons_val, Complex.ofReal_div, Complex.ofReal_mul]
    field_simp
    rw [Complex.I_sq, hk']
    ring

/-! ## The pressure -/

/-- A field `F` that is orthogonal to all test modes is a pressure gradient. -/
theorem exists_pressure {c : Coeff} (hc : c.Regular) {F₀ F₁ F₂ : ℝ → ℂ} (h₀ : ContinuousOn F₀ (Ioc c.α c.β))
    (h₁ : ContinuousOn F₁ (Ioc c.α c.β)) (h₂ : ContinuousOn F₂ (Ioc c.α c.β)) (z₀ : F₀ c.β = 0) (z₂ : F₂ c.β = 0)
    (hF : ∀ φ, c.IsTest φ → ∫ y in c.α..c.β, (c.ρ y : ℂ) *
      (F₀ y * conj (φ y 0) + F₁ y * conj (φ y 1) + F₂ y * conj (φ y 2)) = 0) :
    ∀ y ∈ Ioo c.α c.β, F₀ y = -(Complex.I * c.a * ∫ t in c.β..y, -F₁ t) ∧
      F₂ y = -(Complex.I * c.b y * ∫ t in c.β..y, -F₁ t) := by
  have hsub : Ioc c.α c.β ⊆ Ioi c.α := fun y hy => hy.1
  have hρc : ContinuousOn (fun y => (c.ρ y : ℂ)) (Ioc c.α c.β) :=
    Complex.continuous_ofReal.comp_continuousOn (hc.smooth_ρ.continuousOn.mono hsub)
  have hbc : ContinuousOn (fun y => (c.b y : ℂ)) (Ioc c.α c.β) :=
    Complex.continuous_ofReal.comp_continuousOn (hc.smooth_b.continuousOn.mono hsub)
  have hkc : ContinuousOn (fun y => (c.waveSq y : ℂ)) (Ioc c.α c.β) :=
    Complex.continuous_ofReal.comp_continuousOn (hc.contDiffOn_waveSq.continuousOn.mono hsub)
  have hk0 : ∀ y ∈ Ioc c.α c.β, (c.waveSq y : ℂ) ≠ 0 := fun y hy =>
    Complex.ofReal_ne_zero.2 (hc.waveSq_pos hy.1).ne'
  have hcross : ∀ y ∈ Ioo c.α c.β, (c.b y : ℂ) * F₀ y = c.a * F₂ y := by
    have h := eq_zero_of_integral_bump (F := fun y => (c.ρ y : ℂ) * (c.b y * F₀ y - c.a * F₂ y))
      ((hρc.mul ((hbc.mul h₀).sub (continuousOn_const.mul h₂))).mono Ioo_subset_Ioc_self) fun χ hχ => by
        rw [← hF _ (isTest_crossTest hc hχ)]
        refine intervalIntegral.integral_congr fun y _ => ?_
        simp [crossTest]
        ring
    intro y hy
    have h' := h y hy
    have hρ : ((c.ρ y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc.ρ_pos y hy.1).ne'
    exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hρ)
  have hP := eq_primitive_of_weak (P := fun y => Complex.I / c.waveSq y * (c.a * F₀ y + c.b y * F₂ y))
    (G := fun y => -F₁ y) hc.lt
    ((continuousOn_const.div hkc hk0).mul ((continuousOn_const.mul h₀).add (hbc.mul h₂))) h₁.neg
    (by simp [z₀, z₂]) fun χ hχ => by
      rw [← neg_eq_zero, ← intervalIntegral.integral_neg, ← hF _ (isTest_pressureTest hc hχ)]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => ?_)
      rw [uIoc_of_le hc.lt.le] at hy
      have hρ : ((c.ρ y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc.ρ_pos y hy.1).ne'
      have hk := hk0 y hy
      simp [pressureTest]
      field_simp
      ring
  intro y hy
  have hy' := Ioo_subset_Ioc_self hy
  have hk := hk0 y hy'
  have hk' : ((c.waveSq y : ℝ) : ℂ) = (c.a : ℂ) ^ 2 + (c.b y : ℂ) ^ 2 := by simp [Coeff.waveSq]
  have hx := hcross y hy
  rw [← hP y hy']
  constructor
  · field_simp
    rw [Complex.I_sq, hk']
    linear_combination (c.b y : ℂ) * hx
  · field_simp
    rw [Complex.I_sq, hk']
    linear_combination -(c.a : ℂ) * hx

/-! ## The mode itself -/

theorem Coeff.IsMode.continuousOn {c : Coeff} {f g : ℝ → Fin 3 → ℂ} (hf : c.IsMode f g) (i : Fin 3) :
    ContinuousOn (fun y => f y i) (Ioc c.α c.β) := by
  intro y hy
  have h1 : c.α < (c.α + y) / 2 := by linarith [hy.1]
  have h2 : (c.α + y) / 2 < y := by linarith [hy.1]
  have h3 : (c.α + y) / 2 < c.β := h2.trans_le hy.2
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le h3.le).1 (hf.integrable _ h1 h3 i)
  rw [← uIcc_of_le h3.le] at hint
  have hc := (intervalIntegral.continuousOn_primitive_interval_left hint).neg
  rw [uIcc_of_le h3.le] at hc
  have hc' : ContinuousOn (fun y => f y i) (Icc ((c.α + y) / 2) c.β) :=
    hc.congr fun t ht => hf.eq_integral t (h1.trans_le ht.1) ht.2 i
  refine (hc' y ⟨h2.le, hy.2⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h2)] with t ht ht'
  exact ⟨le_of_lt ht', ht.2⟩

theorem Coeff.IsMode.eq_zero_wall {c : Coeff} (hc : c.Regular) {f g : ℝ → Fin 3 → ℂ} (hf : c.IsMode f g)
    (i : Fin 3) : f c.β i = 0 := by
  rw [hf.eq_integral c.β hc.lt le_rfl i, intervalIntegral.integral_same, neg_zero]

/-- The derivative of the normal component, from the divergence condition. -/
noncomputable def normalDeriv (c : Coeff) (f : ℝ → Fin 3 → ℂ) (y : ℝ) : ℂ :=
  -((deriv c.ρ y / c.ρ y : ℝ) : ℂ) * f y 1 - Complex.I * (c.a * f y 0 + c.b y * f y 2)

theorem Coeff.IsMode.continuousOn_normalDeriv {c : Coeff} (hc : c.Regular) {f g : ℝ → Fin 3 → ℂ}
    (hf : c.IsMode f g) : ContinuousOn (normalDeriv c f) (Ioc c.α c.β) := by
  have hsub : Ioc c.α c.β ⊆ Ioi c.α := fun y hy => hy.1
  have hd : ContinuousOn (fun y => deriv c.ρ y / c.ρ y) (Ioc c.α c.β) :=
    ((hc.smooth_ρ.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).mono hsub).div
      (hc.smooth_ρ.continuousOn.mono hsub) fun y hy => (hc.ρ_pos y hy.1).ne'
  have hb : ContinuousOn (fun y => (c.b y : ℂ)) (Ioc c.α c.β) :=
    Complex.continuous_ofReal.comp_continuousOn (hc.smooth_b.continuousOn.mono hsub)
  exact ((Complex.continuous_ofReal.comp_continuousOn hd).neg.mul (hf.continuousOn 1)).sub
    (continuousOn_const.mul ((continuousOn_const.mul (hf.continuousOn 0)).add (hb.mul (hf.continuousOn 2))))

theorem Coeff.IsMode.normal_eq_integral {c : Coeff} (hc : c.Regular) {f g : ℝ → Fin 3 → ℂ} (hf : c.IsMode f g)
    {y : ℝ} (hy : y ∈ Ioo c.α c.β) : f y 1 = ∫ t in c.β..y, normalDeriv c f t := by
  rw [hf.eq_integral y hy.1 hy.2.le 1, ← intervalIntegral.integral_symm]
  have hdiv := (ae_restrict_iff' measurableSet_Ioo).1 hf.divergence_eq_zero
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c.β := by simp [ae_iff, measure_singleton]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hdiv, hne] with t ht ht' hmem
  rw [uIoc_of_ge hy.2.le] at hmem
  have htα : c.α < t := hy.1.trans hmem.1
  have hρ : ((c.ρ t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc.ρ_pos t htα).ne'
  have h := ht ⟨htα, lt_of_le_of_ne hmem.2 ht'⟩
  unfold normalDeriv
  rw [Complex.ofReal_div]
  field_simp
  linear_combination h

end ShearStability.Mode
