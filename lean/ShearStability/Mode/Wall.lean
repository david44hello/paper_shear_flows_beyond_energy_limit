-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Mode.Setup
public import ShearStability.Mode.WallOde
public import ShearStability.Mode.WallSystem

/-!
# A neutral wave vanishes on an interval (the critical layer at the wall, proof of Theorem 2)
-/

@[expose] public section

namespace ShearStability.Mode

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

/-- What the proof uses about a neutral mode: the normal component `v` and the pressure `p` are `C¹` with derivatives
`v'` and `p'`, both are `O(β - y)`, and the other two components are given by them. -/
structure NeutralSystem (c : Coeff) (U e : ℝ → ℝ) (θ : ℝ) (f : ℝ → Fin 3 → ℂ) (p : ℝ → ℂ) : Prop where
  deriv_normal : ∀ y ∈ Ioo c.α c.β, HasDerivAt (fun t => f t 1) (normalDeriv c f y) y
  deriv_pressure : ∀ y ∈ Ioo c.α c.β,
    HasDerivAt p (-(Complex.I * (θ + c.a * U y) * f y 1 - e y * f y 0)) y
  stream : ∀ y ∈ Ioo c.α c.β, Complex.I * (θ + c.a * U y) * f y 0 + e y * f y 1 = -(Complex.I * c.a * p y)
  span : ∀ y ∈ Ioo c.α c.β, Complex.I * (θ + c.a * U y) * f y 2 = -(Complex.I * c.b y * p y)
  bound : ∃ C, (∀ᶠ y in 𝓝[<] c.β, ‖f y 1‖ ≤ C * (c.β - y)) ∧ ∀ᶠ y in 𝓝[<] c.β, ‖p y‖ ≤ C * (c.β - y)

theorem exists_neutralSystem (c : Coeff) (hc : c.Regular) (U e : ℝ → ℝ) (θ : ℝ) (hU : ContinuousOn U (Ioc c.α c.β))
    (he : ContinuousOn e (Ioc c.α c.β)) {f g : ℝ → Fin 3 → ℂ} (hf : c.IsMode f g)
    (hA : ∀ φ, c.IsTest φ → ∫ y in c.α..c.β, (c.ρ y : ℂ) *
      ((Complex.I * (θ + c.a * U y) * f y 0 + e y * f y 1) * conj (φ y 0)
        + (Complex.I * (θ + c.a * U y) * f y 1 - e y * f y 0) * conj (φ y 1)
        + Complex.I * (θ + c.a * U y) * f y 2 * conj (φ y 2)) = 0) :
    ∃ p, NeutralSystem c U e θ f p := by
  have hUc : ContinuousOn (fun y => (U y : ℂ)) (Ioc c.α c.β) := Complex.continuous_ofReal.comp_continuousOn hU
  have hec : ContinuousOn (fun y => (e y : ℂ)) (Ioc c.α c.β) := Complex.continuous_ofReal.comp_continuousOn he
  have hs : ContinuousOn (fun y => Complex.I * (θ + c.a * U y)) (Ioc c.α c.β) :=
    continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hUc))
  have h₁ := (hs.mul (hf.continuousOn 1)).sub (hec.mul (hf.continuousOn 0))
  have hpr := exists_pressure hc ((hs.mul (hf.continuousOn 0)).add (hec.mul (hf.continuousOn 1))) h₁
    (hs.mul (hf.continuousOn 2)) (by simp [hf.eq_zero_wall hc]) (by simp [hf.eq_zero_wall hc]) hA
  obtain ⟨C₁, hC₁⟩ := exists_bound_primitive hc.lt (hf.continuousOn_normalDeriv hc)
  obtain ⟨C₂, hC₂⟩ := exists_bound_primitive hc.lt h₁.neg
  refine ⟨fun y => ∫ t in c.β..y, -(Complex.I * (θ + c.a * U t) * f t 1 - e t * f t 0),
    ⟨fun y hy => ?_, fun y hy => hasDerivAt_primitive h₁.neg hy, fun y hy => (hpr y hy).1, fun y hy => (hpr y hy).2,
      max C₁ C₂, ?_, ?_⟩⟩
  · refine (hasDerivAt_primitive (hf.continuousOn_normalDeriv hc) hy).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact hf.normal_eq_integral hc ht
  · filter_upwards [hC₁, Ioo_mem_nhdsLT hc.lt] with y hy hy'
    rw [hf.normal_eq_integral hc hy']
    exact hy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_pos.2 hy'.2).le)
  · filter_upwards [hC₂, Ioo_mem_nhdsLT hc.lt] with y hy hy'
    exact hy.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_pos.2 hy'.2).le)

/-- Near the wall: if `s = θ + a U` has no zero near `β` and `(β - y) / s` has a limit, the mode vanishes near `β`. -/
theorem eventually_eq_zero_wall {c : Coeff} (hc : c.Regular) {U e : ℝ → ℝ} {θ m₀ : ℝ}
    (hU : ContinuousOn U (Ioc c.α c.β)) (he : ContinuousOn e (Ioc c.α c.β)) {f : ℝ → Fin 3 → ℂ} {p : ℝ → ℂ}
    (hsys : NeutralSystem c U e θ f p) (hs0 : ∀ᶠ y in 𝓝[<] c.β, θ + c.a * U y ≠ 0)
    (hm : Tendsto (fun y => (c.β - y) / (θ + c.a * U y)) (𝓝[<] c.β) (𝓝 m₀)) :
    ∀ᶠ y in 𝓝[<] c.β, f y = 0 := by
  have hβ : c.β ∈ Ioi c.α := hc.lt
  have hIoo : Ioo c.α c.β ∈ 𝓝[<] c.β := Ioo_mem_nhdsLT hc.lt
  have hle : 𝓝[<] c.β ≤ 𝓝[Ioc c.α c.β] c.β :=
    nhdsWithin_le_iff.2 (mem_of_superset hIoo Ioo_subset_Ioc_self)
  have hlim : ∀ {h : ℝ → ℝ}, ContinuousOn h (Ioc c.α c.β) → Tendsto h (𝓝[<] c.β) (𝓝 (h c.β)) := fun hh =>
    (hh c.β ⟨hc.lt, le_rfl⟩).tendsto.mono_left hle
  have hsub : Ioc c.α c.β ⊆ Ioi c.α := fun y hy => hy.1
  have hsc : ContinuousOn (fun y => θ + c.a * U y) (Ioc c.α c.β) :=
    continuousOn_const.add (continuousOn_const.mul hU)
  have hk := hlim (hc.contDiffOn_waveSq.continuousOn.mono hsub)
  have hτ : Tendsto (fun y => c.β - y) (𝓝[<] c.β) (𝓝 0) := by
    have : Tendsto (fun y => c.β - y) (𝓝 c.β) (𝓝 (c.β - c.β)) := (continuous_const.sub continuous_id).tendsto c.β
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hρ' := hlim (h := fun y => deriv c.ρ y / c.ρ y)
    (((hc.smooth_ρ.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).mono hsub).div
      (hc.smooth_ρ.continuousOn.mono hsub) fun y hy => (hc.ρ_pos y hy.1).ne')
  have hms : m₀ * (θ + c.a * U c.β) = 0 := by
    refine tendsto_nhds_unique ((hm.mul (hlim hsc)).congr' ?_) hτ
    filter_upwards [hs0] with y hy
    exact div_mul_cancel₀ _ hy
  have hms2 : m₀ ^ 2 * (θ + c.a * U c.β) ^ 2 = 0 := by rw [← mul_pow, hms, zero_pow two_ne_zero]
  obtain ⟨C, hvC, hpC⟩ := hsys.bound
  have hzero := eventually_eq_zero_complex (β := c.β) (C := C) (n₁ := m₀ * c.a * e c.β)
    (n₂ := m₀ * c.waveSq c.β) (n₃ := m₀ * (e c.β ^ 2 - (θ + c.a * U c.β) ^ 2)) (v := fun y => f y 1) (p := p)
    (v' := normalDeriv c f) (p' := fun y => -(Complex.I * (θ + c.a * U y) * f y 1 - e y * f y 0))
    (A := fun y => (c.β - y) / (θ + c.a * U y) * c.a * e y - (c.β - y) * (deriv c.ρ y / c.ρ y))
    (B := fun y => (c.β - y) / (θ + c.a * U y) * c.waveSq y)
    (G := fun y => (c.β - y) / (θ + c.a * U y) * (e y ^ 2 - (θ + c.a * U y) ^ 2))
    (A₂ := fun y => (c.β - y) / (θ + c.a * U y) * c.a * e y) ?_
    (mem_of_superset hIoo hsys.deriv_normal) (mem_of_superset hIoo hsys.deriv_pressure) ?_ ?_ ?_
    (hm.mul hk) (hm.mul (((hlim he).pow 2).sub ((hlim hsc).pow 2))) ((hm.mul_const c.a).mul (hlim he)) hvC hpC
  · filter_upwards [hzero, hs0, hIoo] with y hy hsy hmem
    have hsy' : Complex.I * (θ + c.a * U y) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hsy)
    have e0 := hsys.stream y hmem
    have e2 := hsys.span y hmem
    rw [hy.1, hy.2, mul_zero, add_zero, mul_zero, neg_zero] at e0
    rw [hy.2, mul_zero, neg_zero] at e2
    ext i
    fin_cases i
    · exact (mul_eq_zero.1 e0).resolve_left hsy'
    · exact hy.1
    · exact (mul_eq_zero.1 e2).resolve_left hsy'
  · have hk1 : c.waveSq c.β = c.a ^ 2 + c.b c.β ^ 2 := rfl
    rw [hk1]
    nlinarith [sq_nonneg (m₀ * c.b c.β * e c.β), hms2, congrArg (fun r => c.a ^ 2 * r) hms2,
      congrArg (fun r => c.b c.β ^ 2 * r) hms2]
  · filter_upwards [hs0, hIoo] with y hsy hmem
    have hsC : (θ + c.a * U y : ℂ) ≠ 0 := by exact_mod_cast hsy
    have hτs : ((c.β - y : ℝ) : ℂ) = (((c.β - y) / (θ + c.a * U y) : ℝ) : ℂ) * (θ + c.a * U y) := by
      push_cast
      rw [div_mul_cancel₀ _ hsC]
    have e0 := hsys.stream y hmem
    have e2 := hsys.span y hmem
    have hk1 : ((c.waveSq y : ℝ) : ℂ) = (c.a : ℂ) ^ 2 + (c.b y : ℂ) ^ 2 := by simp [Coeff.waveSq]
    generalize (c.β - y) / (θ + c.a * U y) = m at hτs
    unfold normalDeriv
    generalize deriv c.ρ y / c.ρ y = r
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, hk1] at hτs ⊢
    linear_combination (-(Complex.I * (c.a * f y 0 + c.b y * f y 2))) * hτs - (m * c.a : ℂ) * e0
      - (m * c.b y : ℂ) * e2
  · filter_upwards [hs0, hIoo] with y hsy hmem
    have hsC : (θ + c.a * U y : ℂ) ≠ 0 := by exact_mod_cast hsy
    have hτs : ((c.β - y : ℝ) : ℂ) = (((c.β - y) / (θ + c.a * U y) : ℝ) : ℂ) * (θ + c.a * U y) := by
      push_cast
      rw [div_mul_cancel₀ _ hsC]
    have e0 := hsys.stream y hmem
    generalize (c.β - y) / (θ + c.a * U y) = m at hτs
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow] at hτs ⊢
    linear_combination (-(Complex.I * (θ + c.a * U y) * f y 1 - e y * f y 0)) * hτs - (Complex.I * m * e y) * e0
      + (m * e y * (θ + c.a * U y) * f y 0 + m * c.a * e y * p y) * Complex.I_sq
  · have := ((hm.mul_const c.a).mul (hlim he)).sub (hτ.mul hρ')
    rwa [zero_mul, sub_zero] at this

/-- The case `a = 0`, `θ = 0`: the mode vanishes where `e ≠ 0`. -/
theorem eventually_eq_zero_of_tilt {c : Coeff} (hc : c.Regular) {U e : ℝ → ℝ}
    (he : ContinuousOn e (Ioc c.α c.β)) {f : ℝ → Fin 3 → ℂ} {p : ℝ → ℂ} (hsys : NeutralSystem c U e 0 f p)
    (ha : c.a = 0) {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo c.α c.β) (hey : e y₀ ≠ 0) : ∀ᶠ y in 𝓝 y₀, f y = 0 := by
  have hb : ∀ y ∈ Ioo c.α c.β, (c.b y : ℂ) ≠ 0 := fun y hy =>
    Complex.ofReal_ne_zero.2 ((hc.wavevector y hy.1).resolve_left (not_not.2 ha))
  have hp : ∀ y ∈ Ioo c.α c.β, p y = 0 := fun y hy => by
    have h := hsys.span y hy
    simp only [ha, Complex.ofReal_zero, zero_mul, add_zero, mul_zero] at h
    have h' := neg_eq_zero.1 h.symm
    exact (mul_eq_zero.1 h').resolve_left (mul_ne_zero Complex.I_ne_zero (hb y hy))
  have hIoo : ∀ᶠ y in 𝓝 y₀, y ∈ Ioo c.α c.β := isOpen_Ioo.mem_nhds hy₀
  have hne : ∀ᶠ y in 𝓝 y₀, e y ≠ 0 :=
    ((he.mono Ioo_subset_Ioc_self).continuousAt (isOpen_Ioo.mem_nhds hy₀)).eventually_ne hey
  have hv : ∀ᶠ y in 𝓝 y₀, f y 1 = 0 := by
    filter_upwards [hIoo, hne] with y hy hy'
    have h := hsys.stream y hy
    simp only [ha, Complex.ofReal_zero, zero_mul, add_zero, mul_zero, zero_add, neg_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 hy')
  filter_upwards [hIoo, hne, hv, hv.eventually_nhds] with y hy hy' hvy hvn
  have hu : f y 0 = 0 := by
    have h0 : HasDerivAt p 0 y := by
      refine (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
      exact hp t ht
    have h := (hsys.deriv_pressure y hy).unique h0
    simp only [ha, Complex.ofReal_zero, zero_mul, add_zero, mul_zero, zero_sub, neg_neg] at h
    exact (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 hy')
  have hw : f y 2 = 0 := by
    have h0 : HasDerivAt (fun t => f t 1) 0 y := (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq hvn
    have h := (hsys.deriv_normal y hy).unique h0
    unfold normalDeriv at h
    simp only [ha, hvy, Complex.ofReal_zero, zero_mul, mul_zero, zero_add, zero_sub] at h
    have h' := neg_eq_zero.1 h
    exact ((mul_eq_zero.1 ((mul_eq_zero.1 h').resolve_left Complex.I_ne_zero))).resolve_left (hb y hy)
  ext i
  fin_cases i
  · exact hu
  · exact hvy
  · exact hw

/-- Let `f` be a mode with `A f = i θ f`, tested with all test modes. Here `s = θ + a U` and `e = U'/2 - q`. If the slope
`U₁` of the profile at the wall is not zero, and `a ≠ 0` or `e` is not identically zero, then `f` vanishes on some
interval. -/
theorem exists_interval_eq_zero (c : Coeff) (hc : c.Regular) (U e : ℝ → ℝ) (θ U₁ : ℝ)
    (hU : ContDiffOn ℝ 2 U (Ioc c.α c.β)) (he : ContDiffOn ℝ 1 e (Ioc c.α c.β))
    (hwall : HasDerivWithinAt U U₁ (Iic c.β) c.β) (hU₁ : U₁ ≠ 0)
    (htilt : c.a ≠ 0 ∨ ∃ y ∈ Ioo c.α c.β, e y ≠ 0) {f g : ℝ → Fin 3 → ℂ} (hf : c.IsMode f g)
    (hA : ∀ φ, c.IsTest φ → ∫ y in c.α..c.β, (c.ρ y : ℂ) *
      ((Complex.I * (θ + c.a * U y) * f y 0 + e y * f y 1) * conj (φ y 0)
        + (Complex.I * (θ + c.a * U y) * f y 1 - e y * f y 0) * conj (φ y 1)
        + Complex.I * (θ + c.a * U y) * f y 2 * conj (φ y 2)) = 0) :
    ∃ y₁ y₂, c.α < y₁ ∧ y₁ < y₂ ∧ y₂ < c.β ∧ ∀ y ∈ Icc y₁ y₂, f y = 0 := by
  obtain ⟨p, hsys⟩ := exists_neutralSystem c hc U e θ hU.continuousOn he.continuousOn hf hA
  have hIoo : Ioo c.α c.β ∈ 𝓝[<] c.β := Ioo_mem_nhdsLT hc.lt
  have fromWall : (∀ᶠ y in 𝓝[<] c.β, f y = 0) →
      ∃ y₁ y₂, c.α < y₁ ∧ y₁ < y₂ ∧ y₂ < c.β ∧ ∀ y ∈ Icc y₁ y₂, f y = 0 := fun h => by
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (h.and hIoo)
    simp only [mem_Iio] at hl
    have hm : (l + c.β) / 2 ∈ Ioo l c.β := ⟨by linarith, by linarith⟩
    refine ⟨(l + c.β) / 2, (l + 3 * c.β) / 4, (hsub hm).2.1, by linarith, by linarith, fun y hy => ?_⟩
    exact (hsub ⟨hm.1.trans_le hy.1, by linarith [hy.2]⟩).1
  have hτ : Tendsto (fun y => c.β - y) (𝓝[<] c.β) (𝓝 0) := by
    have : Tendsto (fun y => c.β - y) (𝓝 c.β) (𝓝 (c.β - c.β)) := (continuous_const.sub continuous_id).tendsto c.β
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  by_cases hs : θ + c.a * U c.β = 0
  · by_cases ha : c.a = 0
    · have hθ : θ = 0 := by simpa [ha] using hs
      subst hθ
      obtain ⟨y₀, hy₀, hey⟩ := htilt.resolve_left (not_not.2 ha)
      have h := eventually_eq_zero_of_tilt hc he.continuousOn hsys ha hy₀ hey
      obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
        (h.and (isOpen_Ioo.mem_nhds hy₀ : ∀ᶠ y in 𝓝 y₀, y ∈ Ioo c.α c.β))
      have h1 : (y₀ + r) / 2 ∈ Ioo l r := ⟨by linarith [hlr.1, hlr.2], by linarith [hlr.2]⟩
      refine ⟨y₀, (y₀ + r) / 2, hy₀.1, by linarith [hlr.2], (hsub h1).2.2, fun y hy => ?_⟩
      exact (hsub ⟨hlr.1.trans_le hy.1, hy.2.trans_lt h1.2⟩).1
    · have hslope : Tendsto (fun y => (θ + c.a * U y) / (c.β - y)) (𝓝[<] c.β) (𝓝 (-(c.a * U₁))) := by
        have h := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (hwall.mono Iio_subset_Iic_self)
        refine ((h.const_mul c.a).neg).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have h1 : c.β - y ≠ 0 := (sub_pos.2 hy).ne'
        have h2 : y - c.β ≠ 0 := (sub_neg.2 hy).ne
        rw [slope_def_field, eq_div_iff h1]
        field_simp
        linear_combination (c.β - y) * hs
      have hne : -(c.a * U₁) ≠ 0 := neg_ne_zero.2 (mul_ne_zero ha hU₁)
      refine fromWall (eventually_eq_zero_wall (m₀ := (-(c.a * U₁))⁻¹) hc hU.continuousOn he.continuousOn hsys ?_ ?_)
      · filter_upwards [hslope.eventually_ne hne] with y hy h0
        exact hy (by rw [h0, zero_div])
      · refine (hslope.inv₀ hne).congr fun y => ?_
        rw [inv_div]
  · have hlim : Tendsto (fun y => θ + c.a * U y) (𝓝[<] c.β) (𝓝 (θ + c.a * U c.β)) := by
      have hUβ := (hU.continuousOn c.β ⟨hc.lt, le_rfl⟩).tendsto.mono_left
        (nhdsWithin_le_iff.2 (mem_of_superset hIoo Ioo_subset_Ioc_self))
      exact (hUβ.const_mul c.a).const_add θ
    refine fromWall (eventually_eq_zero_wall (m₀ := 0) hc hU.continuousOn he.continuousOn hsys
      (hlim.eventually_ne hs) ?_)
    have h := hτ.div hlim hs
    rw [zero_div] at h
    exact h

end ShearStability.Mode
