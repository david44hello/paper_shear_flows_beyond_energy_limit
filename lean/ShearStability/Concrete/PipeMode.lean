-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.PipeEquations
public import ShearStability.Mode.Wall
public import ShearStability.Mode.Continuation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The modes of a neutral critical field of the pipe that depend on `x` or on the angle vanish
-/

@[expose] public section

namespace ShearStability.Pipe

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Real ComplexConjugate

/-- If all integrals up to the wall vanish, the function vanishes almost everywhere. -/
theorem ae_eq_zero_of_integral_eq_zero {g : ℝ → ℂ} (hg : ∀ y, 0 < y → y < 1 → IntervalIntegrable g volume y 1)
    (h : ∀ y, 0 < y → y < 1 → ∫ s in y..1, g s = 0) : ∀ᵐ r ∂radial, g r = 0 := by
  rw [ae_radial_iff, ae_restrict_iff' measurableSet_Ioo]
  have h1 : ∀ k : ℕ, ∀ᵐ x : ℝ, x ∈ uIcc (1 / ((k : ℝ) + 2)) 1 → ∀ c ∈ uIcc (1 / ((k : ℝ) + 2)) 1,
      HasDerivAt (fun x => ∫ t in c..x, g t) (g x) x := fun k => by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hk1 : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    exact (hg _ hk hk1).ae_hasDerivAt_integral
  filter_upwards [ae_all_iff.2 h1] with x hx hx01
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx01.1
  have hk2 : 1 / ((k : ℝ) + 2) ≤ x :=
    (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hk.le
  have hle : 1 / ((k : ℝ) + 2) ≤ 1 := hk2.trans hx01.2.le
  have hd := hx k (by rw [uIcc_of_le hle]; exact ⟨hk2, hx01.2.le⟩) 1 (by rw [uIcc_of_le hle]; exact ⟨hle, le_rfl⟩)
  have h0 : (fun x => ∫ t in (1 : ℝ)..x, g t) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hx01.1 hx01.2] with y hy
    rw [intervalIntegral.integral_symm, h y hy.1 hy.2, neg_zero]
  exact hd.unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq h0)

/-- The profile as a function of the radius. -/
noncomputable def radialProfile (P : ℝ → ℝ) (r : ℝ) : ℝ := P (r ^ 2)

theorem mapsTo_sq : MapsTo (fun r : ℝ => r ^ 2) (Icc 0 1) (Icc 0 1) := fun r hr =>
  ⟨by positivity, by nlinarith [hr.1, hr.2]⟩

theorem contDiffOn_radialProfile {P : ℝ → ℝ} (hP : ContDiffOn ℝ ∞ P (Icc 0 1)) :
    ContDiffOn ℝ ∞ (radialProfile P) (Icc 0 1) :=
  hP.comp (by fun_prop) mapsTo_sq

theorem contDiffOn_slope {P : ℝ → ℝ} (hP : ContDiffOn ℝ ∞ P (Icc 0 1)) : ContDiffOn ℝ 1 (slope P) (Icc 0 1) := by
  have h1 : ContDiffOn ℝ 1 (derivWithin P (Icc 0 1)) (Icc 0 1) :=
    hP.derivWithin (uniqueDiffOn_Icc zero_lt_one) (WithTop.coe_le_coe.2 (le_top : (1 + 1 : ℕ∞) ≤ ⊤))
  have h2 : ContDiffOn ℝ 1 (fun r : ℝ => derivWithin P (Icc 0 1) (r ^ 2)) (Icc 0 1) :=
    h1.comp (by fun_prop) mapsTo_sq
  exact (by fun_prop : ContDiffOn ℝ 1 (fun r : ℝ => 2 * r) (Icc 0 1)).mul h2

theorem hasDerivWithinAt_wall {P : ℝ → ℝ} (hP : ContDiffOn ℝ ∞ P (Icc 0 1)) :
    HasDerivWithinAt (radialProfile P) (slope P 1) (Iic 1) 1 := by
  have h1 : HasDerivWithinAt P (derivWithin P (Icc 0 1) (1 ^ 2)) (Icc 0 1) (1 ^ 2) :=
    ((hP.differentiableOn (by simp)) (1 ^ 2) (by norm_num)).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun r : ℝ => r ^ 2) (2 * 1) (Icc 0 1) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).hasDerivWithinAt (s := Icc 0 1)
  have h3 := HasDerivWithinAt.comp (h := fun r : ℝ => r ^ 2) 1 h1 h2 mapsTo_sq
  have h4 : HasDerivWithinAt (radialProfile P) (slope P 1) (Icc 0 1) 1 := by
    refine h3.congr_deriv ?_
    simp only [slope]
    ring
  exact h4.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ⟨zero_lt_one, le_rfl⟩)

theorem regular_pipeCoeff {a : ℝ} {n : ℤ} (h : a ≠ 0 ∨ n ≠ 0) : (pipeCoeff a n).Regular where
  lt := zero_lt_one
  smooth_b := contDiffOn_const.div contDiffOn_id fun r hr => ne_of_gt hr
  smooth_ρ := contDiffOn_id
  ρ_pos _ hy := hy
  wavevector y hy := h.imp id fun hn => div_ne_zero (by exact_mod_cast hn) (ne_of_gt hy)

/-- The matrix of the zeroth-order terms of the critical equation for one mode. -/
noncomputable def critMatrix (P : ℝ → ℝ) (ν a : ℝ) (n : ℤ) (r : ℝ) : Fin 3 → Fin 3 → ℂ :=
  ![![(a ^ 2 + n ^ 2 / r ^ 2 : ℝ), (slope P r / (2 * ν) : ℝ), 0],
    ![(slope P r / (2 * ν) : ℝ), (a ^ 2 + (n ^ 2 + 1) / r ^ 2 : ℝ), Complex.I * (2 * n / r ^ 2 : ℝ)],
    ![0, -(Complex.I * (2 * n / r ^ 2 : ℝ)), (a ^ 2 + (n ^ 2 + 1) / r ^ 2 : ℝ)]]

theorem continuousOn_critMatrix {P : ℝ → ℝ} (hP : ContDiffOn ℝ ∞ P (Icc 0 1)) (ν a : ℝ) (n : ℤ) (i j : Fin 3) :
    ContinuousOn (fun r => critMatrix P ν a n r i j) (Ioc 0 1) := by
  have hs : ContinuousOn (fun r => ((slope P r / (2 * ν) : ℝ) : ℂ)) (Ioc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn (((continuousOn_slope hP).mono Ioc_subset_Icc_self).div_const _)
  have hq : ∀ c : ℝ, ContinuousOn (fun r : ℝ => c / r ^ 2) (Ioc 0 1) := fun c =>
    continuousOn_const.div (by fun_prop) fun r hr => pow_ne_zero 2 hr.1.ne'
  have hd : ∀ c : ℝ, ContinuousOn (fun r : ℝ => ((a ^ 2 + c / r ^ 2 : ℝ) : ℂ)) (Ioc 0 1) := fun c =>
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add (hq c))
  have ho : ContinuousOn (fun r : ℝ => Complex.I * ((2 * n / r ^ 2 : ℝ) : ℂ)) (Ioc 0 1) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hq _))
  fin_cases i <;> fin_cases j
  · exact hd _
  · exact hs
  · exact continuousOn_const
  · exact hs
  · exact hd _
  · exact ho
  · exact continuousOn_const
  · exact ho.neg
  · exact hd _

section Modes

variable {Lx : ℝ} {P : ℝ → ℝ} (hF : ShearFlow.Admissible ⟨.pipe Lx, P, 0⟩) {ν θ : ℝ} {w₁ w₂ : Pair (.pipe Lx)}
  (h : ShearFlow.IsNeutral ⟨.pipe Lx, P, 0⟩ ν θ w₁ w₂) (m n : ℤ)

/-- The derivative of a mode of `w₁ + i w₂`. -/
noncomputable def modeG (w₁ w₂ : Pair (.pipe Lx)) (m n : ℤ) (r : ℝ) (i : Fin 3) : ℂ :=
  hat Lx (2 * π * m / Lx) n (cylR (cplxG w₁.snd w₂.snd) i) r

/-- The continuous representative of a mode of `w₁ + i w₂`. -/
noncomputable def modeF (w₁ w₂ : Pair (.pipe Lx)) (m n : ℤ) (r : ℝ) (i : Fin 3) : ℂ :=
  -∫ s in r..1, modeG w₁ w₂ m n s i

theorem integrable_modeG (w₁ w₂ : Pair (.pipe Lx)) (m n : ℤ) (i : Fin 3) :
    Integrable (fun r => modeG w₁ w₂ m n r i) radial :=
  Approx.integrable_hat ((memLp_cylR w₁ w₂ i).integrable one_le_two) _ n

include hF h

/-- The relations between the modes, with the continuous representative. -/
theorem modeRel_modeF : ∀ᵐ r ∂radial,
    (∀ i, hat Lx (2 * π * m / Lx) n (cylU (cplxU w₁.fst w₂.fst) i) r = modeF w₁ w₂ m n r i) ∧
    (∀ i, hat Lx (2 * π * m / Lx) n (cylX (cplxG w₁.snd w₂.snd) i) r =
      Complex.I * (2 * π * m / Lx : ℝ) * modeF w₁ w₂ m n r i) ∧
    (∀ i, hat Lx (2 * π * m / Lx) n (cylT (cplxG w₁.snd w₂.snd) i) r = angularMode n (modeF w₁ w₂ m n r) i / r) ∧
    r * modeG w₁ w₂ m n r 1 + modeF w₁ w₂ m n r 1 +
      Complex.I * r * ((2 * π * m / Lx : ℝ) * modeF w₁ w₂ m n r 0 + (n / r : ℝ) * modeF w₁ w₂ m n r 2) = 0 := by
  filter_upwards [modeRel_of_mem hF.periods h.mem₁ h.mem₂ m n, ae_radial_mem] with r hr hr0
  have hr1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.1.ne'
  have hU : ∀ i, hat Lx (2 * π * m / Lx) n (cylU (cplxU w₁.fst w₂.fst) i) r = modeF w₁ w₂ m n r i := fun i => hr.R i
  have hX := hr.X
  have hT0 := hr.T0
  have hT1 := hr.T1
  have hT2 := hr.T2
  have hD := hr.D
  simp only [hU] at hX hT0 hT1 hT2
  refine ⟨hU, hX, fun i => ?_, ?_⟩
  · rw [eq_div_iff hr1, mul_comm]
    fin_cases i
    · exact hT0
    · exact hT1
    · exact hT2
  · rw [hX 0] at hD
    have hG : modeG w₁ w₂ m n r 1 = hat Lx (2 * π * m / Lx) n (cylR (cplxG w₁.snd w₂.snd) 1) r := rfl
    rw [hG]
    push_cast at hD hT2 ⊢
    field_simp
    field_simp at hD
    linear_combination (r : ℂ) * hD - hT2

theorem isMode_modeF : (pipeCoeff (2 * π * m / Lx) n).IsMode (modeF w₁ w₂ m n) (modeG w₁ w₂ m n) where
  integrable y hy hy1 i := intervalIntegrable_of_radial (integrable_modeG w₁ w₂ m n i) hy (le_of_lt hy1)
  eq_integral _ _ _ _ := rfl
  divergence_eq_zero := by
    have h1 := ae_radial_iff.1 (modeRel_modeF hF h m n)
    filter_upwards [h1] with r hr
    have h2 : deriv (pipeCoeff (2 * π * m / Lx) n).ρ r = 1 := deriv_id r
    rw [h2]
    have h3 := hr.2.2.2
    simp only [pipeCoeff]
    push_cast at h3 ⊢
    linear_combination h3

/-- The equation `A f = i θ f` for one mode. -/
theorem modeF_skew (φ : ℝ → Fin 3 → ℂ) (hφ : (pipeCoeff (2 * π * m / Lx) n).IsTest φ) :
    ∫ y in (0 : ℝ)..1, (y : ℂ) *
      ((Complex.I * (θ + (2 * π * m / Lx : ℝ) * radialProfile P y) * modeF w₁ w₂ m n y 0 +
          (slope P y / 2 : ℝ) * modeF w₁ w₂ m n y 1) * conj (φ y 0)
        + (Complex.I * (θ + (2 * π * m / Lx : ℝ) * radialProfile P y) * modeF w₁ w₂ m n y 1 -
          (slope P y / 2 : ℝ) * modeF w₁ w₂ m n y 0) * conj (φ y 1)
        + Complex.I * (θ + (2 * π * m / Lx : ℝ) * radialProfile P y) * modeF w₁ w₂ m n y 2 * conj (φ y 2)) = 0 := by
  have h1 := mode_skew hF h m n hφ
  rw [← neg_eq_zero, ← integral_neg] at h1
  have h2 := h1
  rw [integral_congr_ae (g := fun y : ℝ =>
      ((Complex.I * (θ + (2 * π * m / Lx : ℝ) * radialProfile P y) * modeF w₁ w₂ m n y 0 +
          (slope P y / 2 : ℝ) * modeF w₁ w₂ m n y 1) * conj (φ y 0)
        + (Complex.I * (θ + (2 * π * m / Lx : ℝ) * radialProfile P y) * modeF w₁ w₂ m n y 1 -
          (slope P y / 2 : ℝ) * modeF w₁ w₂ m n y 0) * conj (φ y 1)
        + Complex.I * (θ + (2 * π * m / Lx : ℝ) * radialProfile P y) * modeF w₁ w₂ m n y 2 * conj (φ y 2)))] at h2
  · rw [integral_radial] at h2
    simpa only [Complex.real_smul] using h2
  · filter_upwards [modeRel_modeF hF h m n] with r hr
    simp only [hr.1, hr.2.1, Fin.sum_univ_three, radialProfile]
    ring

/-- The critical equation for one mode. -/
theorem modeF_critical (hν : 0 < ν) (φ : ℝ → Fin 3 → ℂ) (hφ : (pipeCoeff (2 * π * m / Lx) n).IsTest φ) :
    ∫ y in (0 : ℝ)..1, (y : ℂ) *
      ∑ i, (modeG w₁ w₂ m n y i * conj (deriv (fun t => φ t i) y) +
        (∑ j, critMatrix P ν (2 * π * m / Lx) n y i j * modeF w₁ w₂ m n y j) * conj (φ y i)) = 0 := by
  have hν0 : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have h1 := mode_critical hF h m n hφ
  have h2 := congrArg (fun z => (ν : ℂ)⁻¹ * z) h1
  simp only [mul_zero] at h2
  rw [← integral_const_mul, integral_congr_ae (g := fun y : ℝ =>
      ∑ i, (modeG w₁ w₂ m n y i * conj (deriv (fun t => φ t i) y) +
        (∑ j, critMatrix P ν (2 * π * m / Lx) n y i j * modeF w₁ w₂ m n y j) * conj (φ y i)))] at h2
  · rw [integral_radial] at h2
    simpa only [Complex.real_smul] using h2
  · filter_upwards [modeRel_modeF hF h m n, ae_radial_mem] with r hr hr0
    have hr1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.1.ne'
    have hG : ∀ i, hat Lx (2 * π * m / Lx) n (cylR (cplxG w₁.snd w₂.snd) i) r = modeG w₁ w₂ m n r i := fun i => rfl
    simp only [hr.1, hr.2.1, hr.2.2.1, hG, Fin.sum_univ_three, critMatrix, angularMode, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_div₀, map_sub, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_intCast]
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- A mode that depends on `x`, or on the angle, vanishes. -/
theorem modeF_eq_zero (hν : 0 < ν) (hwall : slope P 1 ≠ 0)
    (hmn : m ≠ 0 ∨ (n ≠ 0 ∧ ∃ r ∈ Ioo (0 : ℝ) 1, slope P r ≠ 0)) :
    ∀ y ∈ Ioc (0 : ℝ) 1, modeF w₁ w₂ m n y = 0 := by
  have hLx : 0 < Lx := hF.periods
  have hP := profile_smooth hF
  have ha : m ≠ 0 → 2 * π * m / Lx ≠ 0 := fun hm => by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have := Real.pi_pos.ne'
    positivity
  have hreg : (pipeCoeff (2 * π * m / Lx) n).Regular := regular_pipeCoeff (hmn.imp ha And.left)
  have hmode := isMode_modeF hF h m n
  obtain ⟨y₁, y₂, h1, h2, h3, h4⟩ := Mode.exists_interval_eq_zero (pipeCoeff (2 * π * m / Lx) n) hreg (radialProfile P)
    (fun r => slope P r / 2) θ (slope P 1)
    (((contDiffOn_radialProfile hP).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).mono Ioc_subset_Icc_self)
    (((contDiffOn_slope hP).div_const 2).mono Ioc_subset_Icc_self) (hasDerivWithinAt_wall hP) hwall
    (hmn.imp ha fun hn => by
      obtain ⟨r, hr, hs⟩ := hn.2
      exact ⟨r, hr, div_ne_zero hs two_ne_zero⟩) hmode (modeF_skew hF h m n)
  exact Mode.eq_zero_of_eq_zero_on_interval (pipeCoeff (2 * π * m / Lx) n) hreg (critMatrix P ν (2 * π * m / Lx) n)
    (continuousOn_critMatrix hP ν _ n) hmode (modeF_critical hF h m n hν) h1 h2 h3 h4

/-- If the continuous representative vanishes, all modes of the field and its gradient vanish. -/
theorem hat_eq_zero_of_modeF (h0 : ∀ y ∈ Ioo (0 : ℝ) 1, modeF w₁ w₂ m n y = 0) : ∀ᵐ r ∂radial, ∀ i,
    hat Lx (2 * π * m / Lx) n (cylU (cplxU w₁.fst w₂.fst) i) r = 0 ∧
    hat Lx (2 * π * m / Lx) n (cylX (cplxG w₁.snd w₂.snd) i) r = 0 ∧
    hat Lx (2 * π * m / Lx) n (cylR (cplxG w₁.snd w₂.snd) i) r = 0 ∧
    hat Lx (2 * π * m / Lx) n (cylT (cplxG w₁.snd w₂.snd) i) r = 0 := by
  have hG : ∀ i, ∀ᵐ r ∂radial, modeG w₁ w₂ m n r i = 0 := fun i =>
    ae_eq_zero_of_integral_eq_zero
      (fun y hy hy1 => intervalIntegrable_of_radial (integrable_modeG w₁ w₂ m n i) hy hy1.le)
      fun y hy hy1 => by
        have := congrFun (h0 y ⟨hy, hy1⟩) i
        simpa [modeF] using this
  filter_upwards [modeRel_modeF hF h m n, ae_radial_mem, ae_all_iff.2 hG] with r hr hr0 hg i
  have hz := h0 r hr0
  refine ⟨by rw [hr.1, hz]; rfl, by rw [hr.2.1, hz]; simp, hg i, ?_⟩
  rw [hr.2.2.1, hz]
  fin_cases i <;> simp [angularMode]

end Modes

end ShearStability.Pipe
