-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Neutral
public import ShearStability.Concrete.Channel.TestFields

/-!
# The modes of a neutral critical field solve the skew equation and the critical equation
-/

@[expose] public section

namespace ShearStability.Channel

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

variable {Lx Lz a b q : ℝ} {U dU : ℝ → ℝ}

/-- A base flow in the channel. -/
abbrev flow (Lx Lz : ℝ) (U : ℝ → ℝ) (q : ℝ) : ShearFlow := ⟨.channel Lx Lz, U, q⟩

theorem ae_box_mem (Lx Lz : ℝ) : ∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, p.2.1 ∈ Ioo (-1 : ℝ) 1 := by
  rw [boxMeasure_eq]
  exact Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo))

theorem partialD_base (hdU : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt U (dU y) (Icc (-1) 1) y) {p : Point}
    (hp : p.2.1 ∈ Ioo (-1 : ℝ) 1) (j : Fin 3) : partialD j (flow Lx Lz U q).base p = if j = 1 then dU p.2.1 else 0 := by
  have hy : HasFDerivAt (fun p : Point => p.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have hU : HasDerivAt U (dU p.2.1) p.2.1 := (hdU _ (Ioo_subset_Icc_self hp)).hasDerivAt (Icc_mem_nhds hp.1 hp.2)
  have h := hU.comp_hasFDerivAt p hy
  rw [partialD, show (flow Lx Lz U q).base = U ∘ fun p : Point => p.2.1 from rfl, h.fderiv]
  fin_cases j <;> simp [axis]

theorem sum_partialD_base (hdU : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt U (dU y) (Icc (-1) 1) y) {p : Point}
    (hp : p.2.1 ∈ Ioo (-1 : ℝ) 1) (f : Vec) : ∑ j, f j * partialD j (flow Lx Lz U q).base p = f 1 * dU p.2.1 := by
  simp [partialD_base hdU hp]

/-! ## The three densities in terms of modes -/

/-- The product of two modes. -/
noncomputable def massDensity (f φ : ℝ → Fin 3 → ℂ) (y : ℝ) : ℂ := ∑ i, f y i * conj (φ y i)

/-- The skew form of two modes. -/
noncomputable def skewDensity (a q : ℝ) (U dU : ℝ → ℝ) (f φ : ℝ → Fin 3 → ℂ) (y : ℝ) : ℂ :=
  -(Complex.I * a * U y) * (∑ i, f y i * conj (φ y i))
    - (dU y / 2 - q) * (f y 1 * conj (φ y 0) - f y 0 * conj (φ y 1))

/-- The critical form of two modes. -/
noncomputable def criticalDensity (a b ν : ℝ) (dU : ℝ → ℝ) (f g φ : ℝ → Fin 3 → ℂ) (y : ℝ) : ℂ :=
  ν * (∑ i, (g y i * conj (deriv (fun t => φ t i) y) + (a ^ 2 + b ^ 2) * f y i * conj (φ y i)))
    + dU y / 2 * (f y 0 * conj (φ y 1) + f y 1 * conj (φ y 0))

theorem Rep.const_mul {d : Point → ℝ} {h : ℝ → ℂ} (H : Rep Lx Lz d h) (c : ℝ) :
    Rep Lx Lz (fun p => c * d p) (fun y => c * h y) :=
  ⟨H.left.const_mul c, H.right.const_mul _, by rw [integral_const_mul, integral_const_mul, H.eq, Complex.re_ofReal_mul]⟩

theorem rep_mass {φ : ℝ → Fin 3 → ℂ} (hφ : (coeff a b).IsTest φ) (w P : Pair (.channel Lx Lz))
    (hP : ∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, ∀ i, P.fst p i = (φ p.2.1 i * wave a b p).re) :
    Rep Lx Lz (fun p => inner ℝ (w.fst p) (P.fst p)) (massDensity (fieldMode a b w) φ) := by
  have h := Rep.sum Finset.univ fun i => Rep.wave a b (integrable_fst w i) (contDiff_pi.1 hφ.smooth i).continuous.continuousOn
  refine h.congr ?_ (ae_of_all _ fun y => rfl)
  filter_upwards [hP] with p hp
  simp [PiLp.inner_apply, hp, mul_comm]

theorem rep_grad (hfit : Fits Lx Lz a b) {φ : ℝ → Fin 3 → ℂ} (hφ : (coeff a b).IsTest φ) {w : Pair (.channel Lx Lz)}
    (hw : w ∈ spaceV (.channel Lx Lz)) (P : Pair (.channel Lx Lz))
    (hP : ∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, ∀ ji : Fin 3 × Fin 3,
      P.snd p ji = (symbol a b (fun y => φ y ji.2) ji.1 p.2.1 * wave a b p).re) :
    Rep Lx Lz (fun p => inner ℝ (w.snd p) (P.snd p))
      (fun y => ∑ i, (gradMode a b w 1 y i * conj (deriv (fun t => φ t i) y)
        + (a ^ 2 + b ^ 2) * fieldMode a b w y i * conj (φ y i))) := by
  have h := Rep.sum Finset.univ fun ji : Fin 3 × Fin 3 => Rep.wave a b (integrable_snd w ji)
    (continuous_symbol (contDiff_pi.1 hφ.smooth ji.2) a b ji.1).continuousOn
  refine h.congr ?_ ?_
  · filter_upwards [hP] with p hp
    simp only [PiLp.inner_apply, hp]
    exact Finset.sum_congr rfl fun ji _ => by simp [mul_comm]
  · filter_upwards [ae_all_iff.2 (gradMode_zero hfit hw), ae_all_iff.2 (gradMode_two hfit hw)] with y h0 h2
    simp only [gradMode] at h0 h2
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.sum_univ_three, h0, h2]
    simp [symbol, gradMode]
    linear_combination (-(a ^ 2 + b ^ 2) * fieldMode a b w y i * conj (φ y i)) * Complex.I_sq

theorem rep_skew (hfit : Fits Lx Lz a b) (hU : ContinuousOn U (Icc (-1) 1)) (hcd : ContinuousOn dU (Icc (-1) 1))
    (hdU : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt U (dU y) (Icc (-1) 1) y)
    {φ : ℝ → Fin 3 → ℂ} (hφ : (coeff a b).IsTest φ) {w : Pair (.channel Lx Lz)}
    (hw : w ∈ spaceV (.channel Lx Lz)) (P : Pair (.channel Lx Lz))
    (hP : ∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, ∀ i, P.fst p i = (φ p.2.1 i * wave a b p).re) :
    Rep Lx Lz (fun p => -(flow Lx Lz U q).base p * ∑ i, w.snd p (0, i) * P.fst p i
        - ((∑ j, w.fst p j * partialD j (flow Lx Lz U q).base p) * P.fst p 0
          - w.fst p 0 * ∑ j, P.fst p j * partialD j (flow Lx Lz U q).base p) / 2
        + q * (w.fst p 1 * P.fst p 0 - w.fst p 0 * P.fst p 1)) (skewDensity a q U dU (fieldMode a b w) φ) := by
  have hc : ∀ i, ContinuousOn (fun y => φ y i) (Icc (-1) 1) := fun i => (contDiff_pi.1 hφ.smooth i).continuous.continuousOn
  have hU' : ContinuousOn (fun y => -(U y : ℂ)) (Icc (-1) 1) := (Complex.continuous_ofReal.comp_continuousOn hU).neg
  have hcd' : ContinuousOn (fun y => (dU y : ℂ) / 2 - q) (Icc (-1) 1) :=
    ((Complex.continuous_ofReal.comp_continuousOn hcd).div_const _).sub continuousOn_const
  have h := ((Rep.sum Finset.univ fun i => Rep.wave a b (integrable_snd w (0, i)) (hU'.mul (hc i))).add
    (Rep.wave a b (integrable_fst w 1) (hcd'.neg.mul (hc 0)))).add (Rep.wave a b (integrable_fst w 0) (hcd'.mul (hc 1)))
  refine h.congr ?_ ?_
  · filter_upwards [hP, ae_box_mem Lx Lz] with p hp hy
    have h1 : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := Complex.re_ofReal_mul
    have e1 : ∀ i, (-(U p.2.1 : ℂ) * φ p.2.1 i * wave a b p).re = -U p.2.1 * P.fst p i := fun i => by
      rw [hp i, ← h1]; push_cast; ring_nf
    have e2 : (-((dU p.2.1 : ℂ) / 2 - q) * φ p.2.1 0 * wave a b p).re = -(dU p.2.1 / 2 - q) * P.fst p 0 := by
      rw [hp 0, ← h1]; push_cast; ring_nf
    have e3 : (((dU p.2.1 : ℂ) / 2 - q) * φ p.2.1 1 * wave a b p).re = (dU p.2.1 / 2 - q) * P.fst p 1 := by
      rw [hp 1, ← h1]; push_cast; ring_nf
    have hb : (flow Lx Lz U q).base p = U p.2.1 := rfl
    simp only [Pi.mul_apply, Pi.neg_apply, e1, e2, e3]
    rw [sum_partialD_base hdU hy, sum_partialD_base hdU hy, hb]
    simp only [Fin.sum_univ_three]
    ring
  · filter_upwards [ae_all_iff.2 (gradMode_zero hfit hw)] with y h0
    simp only [gradMode] at h0
    simp only [h0, skewDensity, Pi.mul_apply, Pi.neg_apply, Fin.sum_univ_three, map_mul, map_neg, map_sub, map_div₀,
      Complex.conj_ofReal, map_ofNat, fieldMode]
    ring

theorem rep_production (hcd : ContinuousOn dU (Icc (-1) 1))
    (hdU : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt U (dU y) (Icc (-1) 1) y)
    {φ : ℝ → Fin 3 → ℂ} (hφ : (coeff a b).IsTest φ) (w P : Pair (.channel Lx Lz))
    (hP : ∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, ∀ i, P.fst p i = (φ p.2.1 i * wave a b p).re) :
    Rep Lx Lz (fun p => (w.fst p 0 * ∑ j, P.fst p j * partialD j (flow Lx Lz U q).base p
        + P.fst p 0 * ∑ j, w.fst p j * partialD j (flow Lx Lz U q).base p) / 2)
      (fun y => dU y / 2 * (fieldMode a b w y 0 * conj (φ y 1) + fieldMode a b w y 1 * conj (φ y 0))) := by
  have hc : ∀ i, ContinuousOn (fun y => φ y i) (Icc (-1) 1) := fun i => (contDiff_pi.1 hφ.smooth i).continuous.continuousOn
  have hcd' : ContinuousOn (fun y => (dU y : ℂ) / 2) (Icc (-1) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn hcd).div_const _
  have h := (Rep.wave a b (integrable_fst w 0) (hcd'.mul (hc 1))).add (Rep.wave a b (integrable_fst w 1) (hcd'.mul (hc 0)))
  refine h.congr ?_ (ae_of_all _ fun y => ?_)
  · filter_upwards [hP, ae_box_mem Lx Lz] with p hp hy
    have e : ∀ i, ((dU p.2.1 : ℂ) / 2 * φ p.2.1 i * wave a b p).re = dU p.2.1 / 2 * P.fst p i := fun i => by
      rw [hp i, ← Complex.re_ofReal_mul]; push_cast; ring_nf
    simp only [Pi.mul_apply, e]
    rw [sum_partialD_base hdU hy, sum_partialD_base hdU hy]
    ring
  · simp only [Pi.mul_apply, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat, fieldMode]
    ring

/-! ## The equations of one mode -/

variable {ν θ : ℝ}

theorem massDensity_const_mul (c : ℂ) (f φ : ℝ → Fin 3 → ℂ) (y : ℝ) :
    massDensity f (fun y i => c * φ y i) y = conj c * massDensity f φ y := by
  simp only [massDensity, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem skewDensity_const_mul (c : ℂ) (f φ : ℝ → Fin 3 → ℂ) (y : ℝ) :
    skewDensity a q U dU f (fun y i => c * φ y i) y = conj c * skewDensity a q U dU f φ y := by
  simp only [skewDensity, map_mul, Fin.sum_univ_three]
  ring

theorem criticalDensity_const_mul (c : ℂ) (f g : ℝ → Fin 3 → ℂ) {φ : ℝ → Fin 3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (y : ℝ) :
    criticalDensity a b ν dU f g (fun y i => c * φ y i) y = conj c * criticalDensity a b ν dU f g φ y := by
  have hd : ∀ i, deriv (fun t => c * φ t i) y = c * deriv (fun t => φ t i) y := fun i =>
    deriv_const_mul c ((contDiff_pi.1 hφ i).differentiable (by simp)).differentiableAt
  simp only [criticalDensity, hd, map_mul, Fin.sum_univ_three]
  ring

theorem integrable_massDensity {φ : ℝ → Fin 3 → ℂ} (hfit : Fits Lx Lz a b) (hφ : (coeff a b).IsTest φ)
    (w : Pair (.channel Lx Lz)) : Integrable (massDensity (fieldMode a b w) φ) lineMeasure := by
  obtain ⟨P, _, h1, _⟩ := exists_testPair hfit hφ
  exact (rep_mass hφ w P h1).right

/-- `⟨A w, φ⟩ = θ ⟨v, φ⟩` for one mode. -/
theorem skew_mode (hfit : Fits Lx Lz a b) (hU : ContinuousOn U (Icc (-1) 1)) (hcd : ContinuousOn dU (Icc (-1) 1))
    (hdU : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt U (dU y) (Icc (-1) 1) y)
    {w v : Pair (.channel Lx Lz)} (hw : w ∈ spaceV (.channel Lx Lz))
    (h : ∀ φ ∈ spaceV (.channel Lx Lz), (flow Lx Lz U q).skewForm w φ = θ * inner ℝ v.fst φ.fst)
    {φ : ℝ → Fin 3 → ℂ} (hφ : (coeff a b).IsTest φ) :
    Integrable (skewDensity a q U dU (fieldMode a b w) φ) lineMeasure ∧
      ∫ y, skewDensity a q U dU (fieldMode a b w) φ y ∂lineMeasure
        = θ * ∫ y, massDensity (fieldMode a b v) φ y ∂lineMeasure := by
  have hre : ∀ φ, (coeff a b).IsTest φ → Integrable (skewDensity a q U dU (fieldMode a b w) φ) lineMeasure ∧
      (∫ y, skewDensity a q U dU (fieldMode a b w) φ y ∂lineMeasure
        - θ * ∫ y, massDensity (fieldMode a b v) φ y ∂lineMeasure).re = 0 := fun φ hφ => by
    obtain ⟨P, hPV, h1, _⟩ := exists_testPair hfit hφ
    have hs := rep_skew (q := q) hfit hU hcd hdU hφ hw P h1
    have hm := rep_mass hφ v P h1
    refine ⟨hs.right, ?_⟩
    rw [Complex.sub_re, Complex.re_ofReal_mul, ← hs.eq, ← hm.eq, sub_eq_zero]
    exact h P hPV
  refine ⟨(hre φ hφ).1, sub_eq_zero.1 (eq_zero_of_re (hre φ hφ).2 ?_)⟩
  rw [← (hre _ (isTest_const_mul (-Complex.I) hφ)).2]
  simp only [massDensity_const_mul, skewDensity_const_mul, integral_const_mul, map_neg, Complex.conj_I, neg_neg]
  congr 1
  ring

/-- The critical equation for one mode. -/
theorem critical_mode (hfit : Fits Lx Lz a b) (hcd : ContinuousOn dU (Icc (-1) 1))
    (hdU : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt U (dU y) (Icc (-1) 1) y)
    {w : Pair (.channel Lx Lz)} (hw : w ∈ spaceV (.channel Lx Lz))
    (h : ∀ φ ∈ spaceV (.channel Lx Lz), ν * inner ℝ w.snd φ.snd + (flow Lx Lz U q).productionPolar w.fst φ.fst = 0)
    {φ : ℝ → Fin 3 → ℂ} (hφ : (coeff a b).IsTest φ) :
    Integrable (criticalDensity a b ν dU (fieldMode a b w) (gradMode a b w 1) φ) lineMeasure ∧
      ∫ y, criticalDensity a b ν dU (fieldMode a b w) (gradMode a b w 1) φ y ∂lineMeasure = 0 := by
  have hre : ∀ φ, (coeff a b).IsTest φ →
      Integrable (criticalDensity a b ν dU (fieldMode a b w) (gradMode a b w 1) φ) lineMeasure ∧
      (∫ y, criticalDensity a b ν dU (fieldMode a b w) (gradMode a b w 1) φ y ∂lineMeasure).re = 0 := fun φ hφ => by
    obtain ⟨P, hPV, h1, h2⟩ := exists_testPair hfit hφ
    have hg := (rep_grad hfit hφ hw P h2).const_mul ν
    have hp := rep_production (q := q) hcd hdU hφ w P h1
    have hsum := hg.add hp
    refine ⟨hsum.right, ?_⟩
    have := h P hPV
    rw [L2.inner_def, ← integral_const_mul] at this
    rw [← this]
    refine hsum.eq.symm.trans ?_
    rw [integral_add hg.left hp.left]
    rfl
  refine ⟨(hre φ hφ).1, eq_zero_of_re (hre φ hφ).2 ?_⟩
  rw [← (hre _ (isTest_const_mul (-Complex.I) hφ)).2]
  simp only [criticalDensity_const_mul _ _ _ hφ.smooth, integral_const_mul, map_neg, Complex.conj_I, neg_neg]

end ShearStability.Channel
