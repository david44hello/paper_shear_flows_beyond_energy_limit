-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Tactic

/-!
# Weak equations on an open interval

A locally integrable function `F` on `(α, β)` with weak derivative `H` is a constant plus the antiderivative of `H`. The
version of second order: if `P ψ'' + T ψ' + S ψ` has integral zero for all test functions `ψ`, then `P` is an affine
function plus an iterated antiderivative of `T` and `S`.
-/

@[expose] public section

namespace ShearStability.Mode

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {α β : ℝ}

/-- A smooth real function that vanishes outside a compact subinterval of `(α, β)`. -/
def IsBump (α β : ℝ) (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ ∃ p q, α < p ∧ p < q ∧ q < β ∧ ∀ y, y ∉ Ioo p q → χ y = 0

namespace IsBump

variable {χ η : ℝ → ℝ}

theorem smooth (h : IsBump α β χ) : ContDiff ℝ ∞ χ := h.1

/-- Two test functions and a point have a common compact interval. -/
theorem common (h : IsBump α β χ) (h' : IsBump α β η) {x : ℝ} (hx : x ∈ Ioo α β) :
    ∃ p q, α < p ∧ p < q ∧ q < β ∧ x ∈ Icc p q ∧ (∀ y, y ∉ Ioo p q → χ y = 0) ∧ ∀ y, y ∉ Ioo p q → η y = 0 := by
  obtain ⟨-, p, q, hp, hpq, hq, h0⟩ := h
  obtain ⟨-, p', q', hp', hpq', hq', h0'⟩ := h'
  refine ⟨min (min p p') x, max (max q q') x, lt_min (lt_min hp hp') hx.1, ?_, max_lt (max_lt hq hq') hx.2,
    ⟨min_le_right _ _, le_max_right _ _⟩, fun y hy => h0 y fun h => hy ⟨?_, ?_⟩, fun y hy => h0' y fun h => hy ⟨?_, ?_⟩⟩
  · exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (hpq.trans_le ((le_max_left _ _).trans (le_max_left _ _))))
  · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt h.1
  · exact h.2.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt h.1
  · exact h.2.trans_le ((le_max_right _ _).trans (le_max_left _ _))

theorem deriv (h : IsBump α β χ) : IsBump α β (deriv χ) := by
  obtain ⟨hs, p, q, hp, hpq, hq, h0⟩ := h
  refine ⟨(contDiff_infty_iff_deriv.1 hs).2, (α + p) / 2, (q + β) / 2, by linarith, by linarith, by linarith,
    fun y hy => ?_⟩
  have hy' : y ∈ (Icc p q)ᶜ := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
  have h1 : χ =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy'] with z hz
    exact h0 z fun h => hz (Ioo_subset_Icc_self h)
  rw [h1.deriv_eq, deriv_const]

theorem sub_const_mul (h : IsBump α β χ) (h' : IsBump α β η) (m : ℝ) : IsBump α β fun y => χ y - m * η y := by
  have hαβ : α < β := by obtain ⟨-, p, q, hp, hpq, hq, -⟩ := h; linarith
  obtain ⟨p, q, hp, hpq, hq, -, h1, h2⟩ := h.common h' (x := (α + β) / 2) ⟨by linarith, by linarith⟩
  exact ⟨h.1.sub (contDiff_const.mul h'.1), p, q, hp, hpq, hq, fun y hy => by simp [h1 y hy, h2 y hy]⟩

theorem integrable (h : IsBump α β χ) : Integrable χ := by
  obtain ⟨hs, p, q, -, -, -, h0⟩ := h
  exact hs.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun y hy => h0 y fun h => hy (Ioo_subset_Icc_self h))

/-- A test function with integral zero is the derivative of a test function. -/
theorem exists_primitive (h : IsBump α β χ) (hint : ∫ y, χ y = 0) : ∃ θ, IsBump α β θ ∧ _root_.deriv θ = χ := by
  obtain ⟨hs, p, q, hp, hpq, hq, h0⟩ := h
  have hder : ∀ y, HasDerivAt (fun y => ∫ t in p..y, χ t) (χ y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hs.continuous.intervalIntegrable _ _)
      hs.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hs.continuous.continuousAt
  have hd : _root_.deriv (fun y => ∫ t in p..y, χ t) = χ := funext fun y => (hder y).deriv
  refine ⟨fun y => ∫ t in p..y, χ t, ⟨contDiff_infty_iff_deriv.2 ⟨fun y => (hder y).differentiableAt, by rwa [hd]⟩,
    p, q, hp, hpq, hq, fun y hy => ?_⟩, hd⟩
  rcases le_or_gt y p with hyp | hyp
  · rw [← intervalIntegral.integral_zero (a := p) (b := y) (μ := volume)]
    refine intervalIntegral.integral_congr fun t ht => h0 t fun h => ?_
    rw [uIcc_of_ge hyp] at ht
    exact absurd h.1 (not_lt.2 ht.2)
  · have hqy : q ≤ y := not_lt.1 fun h => hy ⟨hyp, h⟩
    show ∫ t in p..y, χ t = 0
    rw [intervalIntegral.integral_eq_integral_of_support_subset, hint]
    intro t ht
    by_contra h
    exact ht (h0 t fun h' => h ⟨h'.1, h'.2.le.trans hqy⟩)

/-- There is a test function with integral one. -/
theorem exists_unit (hαβ : α < β) : ∃ η, IsBump α β η ∧ ∫ y, η y = 1 := by
  let b : ContDiffBump ((α + β) / 2) := ⟨(β - α) / 8, (β - α) / 4, by linarith, by linarith⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, (α + β) / 2 - (β - α) / 4, (α + β) / 2 + (β - α) / 4,
    by linarith, by linarith, by linarith, fun y hy => ?_⟩, b.integral_normed⟩
  have h := b.support_normed_eq (μ := volume)
  rw [Real.ball_eq_Ioo] at h
  by_contra h0
  exact hy (h ▸ (Function.mem_support.2 h0))

/-- A smooth function on `(α, ∞)` times a test function is a test function. -/
theorem mul_left (h : IsBump α β χ) {k : ℝ → ℝ} (hk : ContDiffOn ℝ ∞ k (Ioi α)) : IsBump α β fun y => k y * χ y := by
  obtain ⟨hs, p, q, hp, hpq, hq, h0⟩ := h
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, p, q, hp, hpq, hq, fun y hy => by simp [h0 y hy]⟩
  rcases lt_or_ge α y with hy | hy
  · exact (hk.contDiffAt (Ioi_mem_nhds hy)).mul hs.contDiffAt
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (hy.trans_lt hp)] with z hz
    rw [h0 z fun h => lt_asymm h.1 hz, mul_zero]

theorem add (h : IsBump α β χ) (h' : IsBump α β η) : IsBump α β fun y => χ y + η y := by
  simpa using h.sub_const_mul h' (-1)

end IsBump

/-! ### Locally integrable functions on the interval -/

variable {F H : ℝ → ℂ}

theorem locInt_intervalIntegrable {E : Type*} [NormedAddCommGroup E] {F : ℝ → E}
    (hF : LocallyIntegrableOn F (Ioo α β)) {x y : ℝ} (hx : x ∈ Ioo α β) (hy : y ∈ Ioo α β) :
    IntervalIntegrable F volume x y := by
  rw [intervalIntegrable_iff]
  exact (hF.integrableOn_compact_subset (ordConnected_Ioo.uIcc_subset hx hy) isCompact_uIcc).mono_set
    uIoc_subset_uIcc

/-- The antiderivative of a locally integrable function is continuous. -/
theorem locInt_continuousOn_primitive (hF : LocallyIntegrableOn F (Ioo α β)) {x : ℝ} (hx : x ∈ Ioo α β) :
    ContinuousOn (fun y => ∫ t in x..y, F t) (Ioo α β) := by
  intro y hy
  obtain ⟨p, hp, hp'⟩ := exists_between (lt_min hx.1 hy.1)
  obtain ⟨q, hq', hq⟩ := exists_between (max_lt hx.2 hy.2)
  have hxp := hp'.trans_le (min_le_left _ _)
  have hyp := hp'.trans_le (min_le_right _ _)
  have hxq := (le_max_left _ _).trans_lt hq'
  have hyq := (le_max_right _ _).trans_lt hq'
  have h := intervalIntegral.continuousOn_primitive_interval' (a := x) (b₁ := p) (b₂ := q)
    (locInt_intervalIntegrable hF ⟨hp, by linarith [hx.2]⟩ ⟨by linarith [hx.1], hq⟩)
    (by rw [uIcc_of_le (hxp.trans hxq).le]; exact ⟨hxp.le, hxq.le⟩)
  rw [uIcc_of_le (hxp.trans hxq).le] at h
  exact (h.continuousAt (Icc_mem_nhds hyp hyq)).continuousWithinAt

theorem locInt_primitive (hF : LocallyIntegrableOn F (Ioo α β)) {x : ℝ} (hx : x ∈ Ioo α β) :
    LocallyIntegrableOn (fun y => ∫ t in x..y, F t) (Ioo α β) :=
  (locInt_continuousOn_primitive hF hx).locallyIntegrableOn measurableSet_Ioo

theorem locInt_mul (hF : LocallyIntegrableOn F (Ioo α β)) {k : ℝ → ℂ} (hk : ContinuousOn k (Ioo α β)) :
    LocallyIntegrableOn (fun y => k y * F y) (Ioo α β) :=
  hF.continuousOn_mul hk isOpen_Ioo.isLocallyClosed

/-- A locally integrable function times a test function is integrable. -/
theorem locInt_integrable_mul (hF : LocallyIntegrableOn F (Ioo α β)) {χ : ℝ → ℝ} (h : IsBump α β χ) :
    Integrable fun y => F y * (χ y : ℂ) := by
  obtain ⟨hs, p, q, hp, hpq, hq, h0⟩ := h
  have hc : ContinuousOn (fun y => (χ y : ℂ)) (Icc p q) := (Complex.continuous_ofReal.comp hs.continuous).continuousOn
  have h1 : IntegrableOn (fun y => F y * (χ y : ℂ)) (Icc p q) :=
    (hF.integrableOn_compact_subset (Icc_subset_Ioo hp hq) isCompact_Icc).mul_continuousOn hc isCompact_Icc
  refine (integrableOn_iff_integrable_of_support_subset fun y hy => ?_).1 h1
  by_contra h
  exact hy (by simp [h0 y fun h' => h (Ioo_subset_Icc_self h')])

/-- Integration by parts for the antiderivative of an integrable real function. -/
theorem integral_primitive_mul_deriv_real {H χ : ℝ → ℝ} {p q x : ℝ} (hH : IntervalIntegrable H volume p q)
    (hx : x ∈ uIcc p q) (hs : ContDiff ℝ ∞ χ) (hp : χ p = 0) (hq : χ q = 0) :
    ∫ y in p..q, (∫ t in x..y, H t) * deriv χ y = -∫ y in p..q, H y * χ y := by
  have h1 := hH.absolutelyContinuousOnInterval_intervalIntegral hx
  have h2 : AbsolutelyContinuousOnInterval χ p q :=
    (hs.contDiffOn.of_le (by simp)).absolutelyContinuousOnInterval
  rw [h1.integral_mul_deriv_eq_deriv_mul h2, hp, hq]
  simp only [mul_zero, sub_zero, zero_sub, neg_inj]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hH.ae_hasDerivAt_integral] with y hy hy'
  rw [(hy (uIoc_subset_uIcc hy') x hx).deriv]

/-- Integration by parts for the antiderivative of a locally integrable function against a test function. -/
theorem integral_primitive_mul_deriv (hH : LocallyIntegrableOn H (Ioo α β)) {x : ℝ} (hx : x ∈ Ioo α β) {χ : ℝ → ℝ}
    (h : IsBump α β χ) :
    ∫ y, (∫ t in x..y, H t) * ((deriv χ y : ℝ) : ℂ) = -∫ y, H y * (χ y : ℂ) := by
  have hL := locInt_integrable_mul (locInt_primitive hH hx) h.deriv
  have hR := locInt_integrable_mul hH h
  obtain ⟨p, q, hp, hpq, hq, hxpq, h1, h2⟩ := h.common h.deriv hx
  have hsub : ∀ {u : ℝ → ℂ}, (∀ y, y ∉ Ioo p q → u y = 0) → ∫ y, u y = ∫ y in p..q, u y := fun {u} hu =>
    (intervalIntegral.integral_eq_integral_of_support_subset fun y hy => by
      by_contra h; exact hy (hu y fun h' => h (Ioo_subset_Ioc_self h'))).symm
  rw [hsub fun y hy => by simp [h2 y hy], hsub fun y hy => by simp [h1 y hy]]
  have hHi : IntervalIntegrable H volume p q :=
    locInt_intervalIntegrable hH ⟨hp, hpq.trans hq⟩ ⟨hp.trans hpq, hq⟩
  have hxu : x ∈ uIcc p q := by rwa [uIcc_of_le hpq.le]
  have hχp : χ p = 0 := h1 p (by simp)
  have hχq : χ q = 0 := h1 q (by simp)
  have hin : ∀ y ∈ uIcc p q, IntervalIntegrable H volume x y := fun y hy => hHi.mono_set (uIcc_subset_uIcc hxu hy)
  apply Complex.ext
  · have e := integral_primitive_mul_deriv_real (H := fun y => (H y).re) ⟨hHi.1.re, hHi.2.re⟩
      hxu h.smooth hχp hχq
    have l := Complex.reCLM.intervalIntegral_comp_comm (hL.intervalIntegrable (a := p) (b := q))
    have r := Complex.reCLM.intervalIntegral_comp_comm (hR.intervalIntegrable (a := p) (b := q))
    simp only [Complex.reCLM_apply, Complex.re_mul_ofReal] at l r
    rw [Complex.neg_re, ← l, ← r, ← e]
    refine intervalIntegral.integral_congr fun y hy => ?_
    have := Complex.reCLM.intervalIntegral_comp_comm (hin y hy)
    simp only [Complex.reCLM_apply] at this
    simp only [this]
  · have e := integral_primitive_mul_deriv_real (H := fun y => (H y).im) ⟨hHi.1.im, hHi.2.im⟩
      hxu h.smooth hχp hχq
    have l := Complex.imCLM.intervalIntegral_comp_comm (hL.intervalIntegrable (a := p) (b := q))
    have r := Complex.imCLM.intervalIntegral_comp_comm (hR.intervalIntegrable (a := p) (b := q))
    simp only [Complex.imCLM_apply, Complex.im_mul_ofReal] at l r
    rw [Complex.neg_im, ← l, ← r, ← e]
    refine intervalIntegral.integral_congr fun y hy => ?_
    have := Complex.imCLM.intervalIntegral_comp_comm (hin y hy)
    simp only [Complex.imCLM_apply] at this
    simp only [this]

/-! ### The weak equations -/

/-- The fundamental lemma on `(α, β)` with real test functions. -/
theorem ae_eq_zero_of_integral_bump (hαβ : α < β) (hF : LocallyIntegrableOn F (Ioo α β))
    (h : ∀ χ, IsBump α β χ → ∫ y, F y * (χ y : ℂ) = 0) : ∀ᵐ y, y ∈ Ioo α β → F y = 0 := by
  refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hF fun χ hχ hc hsupp => ?_
  have hb : IsBump α β χ := by
    refine ⟨hχ, ?_⟩
    rcases (tsupport χ).eq_empty_or_nonempty with he | hne
    · refine ⟨(2 * α + β) / 3, (α + 2 * β) / 3, by linarith, by linarith, by linarith, fun y _ => ?_⟩
      exact image_eq_zero_of_notMem_tsupport (by simp [he])
    · obtain ⟨p, hpm, hp⟩ := hc.isCompact.exists_isLeast hne
      obtain ⟨q, hqm, hq⟩ := hc.isCompact.exists_isGreatest hne
      have h1 := hsupp hpm
      have h2 := hsupp hqm
      have h3 := hp hqm
      refine ⟨(α + p) / 2, (q + β) / 2, by linarith [h1.1], by linarith [h1.1, h2.2], by linarith [h2.2], fun y hy => ?_⟩
      refine image_eq_zero_of_notMem_tsupport fun hy' => hy ⟨?_, ?_⟩
      · linarith [hp hy', h1.1]
      · linarith [hq hy', h2.2]
  rw [← h χ hb]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Complex.real_smul]
  ring

/-- A function `F` with `∫ (F χ' + H χ) = 0` for all test functions is a constant plus the antiderivative of `H`. -/
theorem ae_eq_const_add_integral (hF : LocallyIntegrableOn F (Ioo α β)) (hH : LocallyIntegrableOn H (Ioo α β)) {x : ℝ}
    (hx : x ∈ Ioo α β)
    (h : ∀ χ, IsBump α β χ → ∫ y, (F y * ((deriv χ y : ℝ) : ℂ) + H y * (χ y : ℂ)) = 0) :
    ∃ K : ℂ, ∀ᵐ y, y ∈ Ioo α β → F y = K + ∫ t in x..y, H t := by
  have hαβ : α < β := hx.1.trans hx.2
  obtain ⟨η, hη, hη1⟩ := IsBump.exists_unit hαβ
  have hJ := locInt_primitive hH hx
  have hΦ : LocallyIntegrableOn (fun y => F y - ∫ t in x..y, H t) (Ioo α β) := hF.sub hJ
  let K : ℂ := ∫ y, (F y - ∫ t in x..y, H t) * (η y : ℂ)
  have hK : LocallyIntegrableOn (fun _ : ℝ => K) (Ioo α β) := locallyIntegrableOn_const K
  refine ⟨K, ?_⟩
  have key : ∀ᵐ y, y ∈ Ioo α β → (F y - ∫ t in x..y, H t) - K = 0 := by
    refine ae_eq_zero_of_integral_bump hαβ (hΦ.sub hK) fun χ hχ => ?_
    have hχ0 := hχ.sub_const_mul hη (∫ y, χ y)
    obtain ⟨θ, hθ, hθd⟩ := hχ0.exists_primitive (by
      rw [integral_sub hχ.integrable (hη.integrable.const_mul _), integral_const_mul, hη1, mul_one, sub_self])
    have e := h θ hθ
    have hθ' := hθ.deriv
    rw [integral_add (locInt_integrable_mul hF hθ') (locInt_integrable_mul hH hθ)] at e
    have ibp := integral_primitive_mul_deriv hH hx hθ
    have e1 : ∫ y, (F y - ∫ t in x..y, H t) * ((deriv θ y : ℝ) : ℂ) = 0 := by
      have : (fun y => (F y - ∫ t in x..y, H t) * ((deriv θ y : ℝ) : ℂ)) =
          fun y => F y * ((deriv θ y : ℝ) : ℂ) - (∫ t in x..y, H t) * ((deriv θ y : ℝ) : ℂ) := by funext y; ring
      rw [this, integral_sub (locInt_integrable_mul hF hθ') (locInt_integrable_mul hJ hθ'), ibp, sub_neg_eq_add, e]
    rw [hθd] at e1
    have e2 : (fun y => (F y - ∫ t in x..y, H t) * ((χ y - (∫ y, χ y) * η y : ℝ) : ℂ)) =
        fun y => (F y - ∫ t in x..y, H t) * (χ y : ℂ) -
          ((∫ y, χ y : ℝ) : ℂ) * ((F y - ∫ t in x..y, H t) * (η y : ℂ)) := by
      funext y; push_cast; ring
    rw [e2, integral_sub (locInt_integrable_mul hΦ hχ) ((locInt_integrable_mul hΦ hη).const_mul _),
      integral_const_mul] at e1
    have e3 : (fun y => (F y - (∫ t in x..y, H t) - K) * (χ y : ℂ)) =
        fun y => (F y - ∫ t in x..y, H t) * (χ y : ℂ) - K * (χ y : ℂ) := by
      funext y; ring
    rw [e3, integral_sub (locInt_integrable_mul hΦ hχ) (locInt_integrable_mul hK hχ), integral_const_mul,
      integral_complex_ofReal, mul_comm K]
    exact e1
  filter_upwards [key] with y hy hy'
  linear_combination hy hy'

/-- The equation of second order: if `∫ (P ψ'' + T ψ' + S ψ) = 0` for all test functions, then `P` is an affine function
plus an iterated antiderivative. -/
theorem ae_eq_affine_add_integral {P T S : ℝ → ℂ} (hP : LocallyIntegrableOn P (Ioo α β))
    (hT : LocallyIntegrableOn T (Ioo α β)) (hS : LocallyIntegrableOn S (Ioo α β)) {x : ℝ} (hx : x ∈ Ioo α β)
    (h : ∀ ψ, IsBump α β ψ → ∫ y, (P y * ((deriv (deriv ψ) y : ℝ) : ℂ) + T y * ((deriv ψ y : ℝ) : ℂ)
      + S y * (ψ y : ℂ)) = 0) :
    ∃ K L : ℂ, ∀ᵐ y, y ∈ Ioo α β → P y = K + L * (y - x) + ∫ t in x..y, (T t - ∫ s in x..t, S s) := by
  have hαβ : α < β := hx.1.trans hx.2
  obtain ⟨η, hη, hη1⟩ := IsBump.exists_unit hαβ
  have hJ := locInt_primitive hS hx
  have hV : LocallyIntegrableOn (fun y => T y - ∫ s in x..y, S s) (Ioo α β) := hT.sub hJ
  let L : ℂ := ∫ y, (P y * ((deriv η y : ℝ) : ℂ) + (T y - ∫ s in x..y, S s) * (η y : ℂ))
  have hL : LocallyIntegrableOn (fun _ : ℝ => L) (Ioo α β) := locallyIntegrableOn_const L
  have hVL : LocallyIntegrableOn (fun y => (T y - ∫ s in x..y, S s) - L) (Ioo α β) := hV.sub hL
  obtain ⟨K, hK⟩ := ae_eq_const_add_integral hP hVL hx fun ξ hξ => by
    obtain ⟨ψ, hψ, hψd⟩ := (hξ.sub_const_mul hη (∫ y, ξ y)).exists_primitive (by
      rw [integral_sub hξ.integrable (hη.integrable.const_mul _), integral_const_mul, hη1, mul_one, sub_self])
    have e := h ψ hψ
    have i1 := locInt_integrable_mul hP hψ.deriv.deriv
    have i2 := locInt_integrable_mul hT hψ.deriv
    have i3 := locInt_integrable_mul hS hψ
    have i4 := locInt_integrable_mul hJ hψ.deriv
    have i12 : Integrable fun y => P y * ((deriv (deriv ψ) y : ℝ) : ℂ) + T y * ((deriv ψ y : ℝ) : ℂ) := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2] at e
    have ibp := integral_primitive_mul_deriv hS hx hψ
    have hdd : ∀ y, deriv (deriv ψ) y = deriv ξ y - (∫ y, ξ y) * deriv η y := fun y => by
      rw [hψd]
      exact (((hξ.smooth.differentiable (by simp)) y).hasDerivAt.sub
        (((hη.smooth.differentiable (by simp)) y).hasDerivAt.const_mul _)).deriv
    have j1 := locInt_integrable_mul hP hξ.deriv
    have j2 := locInt_integrable_mul hV hξ
    have j3 := locInt_integrable_mul hP hη.deriv
    have j4 := locInt_integrable_mul hV hη
    have j5 := locInt_integrable_mul hL hξ
    have e1 : (∫ y, P y * ((deriv (deriv ψ) y : ℝ) : ℂ)) + ∫ y, (T y - ∫ s in x..y, S s) * ((deriv ψ y : ℝ) : ℂ) = 0 := by
      have : (fun y => (T y - ∫ s in x..y, S s) * ((deriv ψ y : ℝ) : ℂ)) =
          fun y => T y * ((deriv ψ y : ℝ) : ℂ) - (∫ s in x..y, S s) * ((deriv ψ y : ℝ) : ℂ) := by funext y; ring
      rw [this, integral_sub i2 i4, ibp]
      linear_combination e
    have e2 : ∫ y, P y * ((deriv (deriv ψ) y : ℝ) : ℂ) = (∫ y, P y * ((deriv ξ y : ℝ) : ℂ)) -
        ((∫ y, ξ y : ℝ) : ℂ) * ∫ y, P y * ((deriv η y : ℝ) : ℂ) := by
      rw [← integral_const_mul, ← integral_sub j1 (j3.const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hdd]; push_cast; ring
    have e3 : ∫ y, (T y - ∫ s in x..y, S s) * ((deriv ψ y : ℝ) : ℂ) =
        (∫ y, (T y - ∫ s in x..y, S s) * (ξ y : ℂ)) -
        ((∫ y, ξ y : ℝ) : ℂ) * ∫ y, (T y - ∫ s in x..y, S s) * (η y : ℂ) := by
      rw [← integral_const_mul, ← integral_sub j2 (j4.const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hψd]; push_cast; ring
    have e4 : L = (∫ y, P y * ((deriv η y : ℝ) : ℂ)) + ∫ y, (T y - ∫ s in x..y, S s) * (η y : ℂ) :=
      integral_add j3 j4
    have e5 : ∫ y, (P y * ((deriv ξ y : ℝ) : ℂ) + ((T y - ∫ s in x..y, S s) - L) * (ξ y : ℂ)) =
        (∫ y, P y * ((deriv ξ y : ℝ) : ℂ)) + ((∫ y, (T y - ∫ s in x..y, S s) * (ξ y : ℂ)) -
          L * ((∫ y, ξ y : ℝ) : ℂ)) := by
      have j25 : Integrable fun y => (T y - ∫ s in x..y, S s) * (ξ y : ℂ) - L * (ξ y : ℂ) := j2.sub j5
      rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_sub j2 j5, ← integral_add j1 j25]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      ring
    rw [e5, e4]
    rw [e2, e3] at e1
    linear_combination e1
  refine ⟨K, -L, ?_⟩
  filter_upwards [hK] with y hy hy'
  rw [hy hy']
  have : ∫ t in x..y, ((T t - ∫ s in x..t, S s) - L) =
      (∫ t in x..y, (T t - ∫ s in x..t, S s)) - ∫ _ in x..y, L :=
    intervalIntegral.integral_sub (locInt_intervalIntegrable hV hx hy') (by simp)
  rw [this, intervalIntegral.integral_const, Complex.real_smul]
  push_cast
  ring

/-! ### Constants that vanish on a small interval -/

theorem exists_mem_Ioo_of_ae {p : ℝ → Prop} (hp : ∀ᵐ y, p y) {s t : ℝ} (hst : s < t) : ∃ y ∈ Ioo s t, p y := by
  by_contra! h
  have h0 : volume (Ioo s t) = 0 := measure_mono_null (fun y hy => h y hy) (ae_iff.1 hp)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- An affine function that vanishes almost everywhere on an interval is zero. -/
theorem affine_eq_zero {K L : ℂ} {x s t : ℝ} (hst : s < t) (h : ∀ᵐ y : ℝ, y ∈ Ioo s t → K + L * (y - x) = 0) :
    K = 0 ∧ L = 0 := by
  obtain ⟨y, hy, h1⟩ := exists_mem_Ioo_of_ae h (show s < (s + t) / 2 by linarith)
  obtain ⟨z, hz, h2⟩ := exists_mem_Ioo_of_ae h (show (s + t) / 2 < t by linarith)
  have h1 := h1 ⟨hy.1, by linarith [hy.2]⟩
  have h2 := h2 ⟨by linarith [hz.1], hz.2⟩
  have hyz : (z : ℂ) - y ≠ 0 := by
    rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]; linarith [hy.2, hz.1]
  have hL : L = 0 := by
    have : L * ((z : ℂ) - y) = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.1 this).resolve_right hyz
  exact ⟨by simpa [hL] using h1, hL⟩

theorem integral_eq_zero_of_seed {S : ℝ → ℂ} {s t : ℝ} (hS : ∀ᵐ y, y ∈ Ioo s t → S y = 0) {y : ℝ} (hy : y ∈ Ioo s t) :
    ∫ u in s..y, S u = 0 := by
  rw [← intervalIntegral.integral_zero (a := s) (b := y) (μ := volume)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hS] with u hu hu'
  rw [uIoc_of_le hy.1.le] at hu'
  exact hu ⟨hu'.1, hu'.2.trans_lt hy.2⟩

/-- The equation of first order for functions that vanish on an interval. -/
theorem ae_eq_integral_of_seed (hF : LocallyIntegrableOn F (Ioo α β)) (hH : LocallyIntegrableOn H (Ioo α β)) {s t : ℝ}
    (hs : α < s) (hst : s < t) (ht : t < β) (hF0 : ∀ᵐ y, y ∈ Ioo s t → F y = 0) (hH0 : ∀ᵐ y, y ∈ Ioo s t → H y = 0)
    (h : ∀ χ, IsBump α β χ → ∫ y, (F y * ((deriv χ y : ℝ) : ℂ) + H y * (χ y : ℂ)) = 0) :
    ∀ᵐ y, y ∈ Ioo α β → F y = ∫ u in s..y, H u := by
  obtain ⟨K, hK⟩ := ae_eq_const_add_integral hF hH ⟨hs, hst.trans ht⟩ h
  obtain ⟨hK0, -⟩ := affine_eq_zero (K := K) (L := 0) (x := 0) hst (by
    filter_upwards [hK, hF0] with y h1 h2 hy
    have := h1 ⟨hs.trans hy.1, hy.2.trans ht⟩
    rw [h2 hy, integral_eq_zero_of_seed hH0 hy, add_zero] at this
    rw [← this]; ring)
  filter_upwards [hK] with y hy hy'
  rw [hy hy', hK0, zero_add]

/-- The equation of second order for functions that vanish on an interval. -/
theorem ae_eq_iterated_integral_of_seed {P T S : ℝ → ℂ} (hP : LocallyIntegrableOn P (Ioo α β))
    (hT : LocallyIntegrableOn T (Ioo α β)) (hS : LocallyIntegrableOn S (Ioo α β)) {s t : ℝ}
    (hs : α < s) (hst : s < t) (ht : t < β) (hP0 : ∀ᵐ y, y ∈ Ioo s t → P y = 0) (hT0 : ∀ᵐ y, y ∈ Ioo s t → T y = 0)
    (hS0 : ∀ᵐ y, y ∈ Ioo s t → S y = 0)
    (h : ∀ ψ, IsBump α β ψ → ∫ y, (P y * ((deriv (deriv ψ) y : ℝ) : ℂ) + T y * ((deriv ψ y : ℝ) : ℂ)
      + S y * (ψ y : ℂ)) = 0) :
    ∀ᵐ y, y ∈ Ioo α β → P y = ∫ u in s..y, (T u - ∫ v in s..u, S v) := by
  obtain ⟨K, L, hK⟩ := ae_eq_affine_add_integral hP hT hS ⟨hs, hst.trans ht⟩ h
  have hV0 : ∀ᵐ y, y ∈ Ioo s t → T y - ∫ v in s..y, S v = 0 := by
    filter_upwards [hT0] with y h1 hy
    rw [h1 hy, integral_eq_zero_of_seed hS0 hy, sub_zero]
  obtain ⟨hK0, hL0⟩ := affine_eq_zero (K := K) (L := L) (x := s) hst (by
    filter_upwards [hK, hP0] with y h1 h2 hy
    have := h1 ⟨hs.trans hy.1, hy.2.trans ht⟩
    rw [h2 hy, integral_eq_zero_of_seed hV0 hy, add_zero] at this
    exact this.symm)
  filter_upwards [hK] with y hy hy'
  rw [hy hy', hK0, hL0]
  ring

end ShearStability.Mode
