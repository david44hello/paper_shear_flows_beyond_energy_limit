-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A two-dimensional interpolation inequality on slices
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {X Z : ℝ}

def cross (Z : ℝ) := (volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) Z))

/-- Control the variation of the square along a coordinate line. -/
private theorem slice_variation {f w : Point → ℝ} (hf : ContDiff ℝ 1 f) (hw : Continuous w)
    (j : Fin 3) (h : ∀ p, |f p| * |partialD j f p| ≤ w p)
    (line : ℝ → Point) (hl : ∀ r, HasDerivAt line (axis j) r)
    {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    f (line t) ^ 2 - f (line s) ^ 2 ≤ 2 * ∫ r in Ioo a b, w (line r) := by
  have hc : Continuous line := continuous_iff_continuousAt.2 fun r => (hl r).continuousAt
  let d : ℝ → ℝ := fun r => 2 * f (line r) * partialD j f (line r)
  have hd : Continuous d :=
    (continuous_const.mul (hf.continuous.comp hc)).mul ((continuous_partialD hf j).comp hc)
  have hftc : (∫ r in s..t, d r) = f (line t) ^ 2 - f (line s) ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => f (line r) ^ 2) ?_ (hd.intervalIntegrable s t)
    intro r _
    have hr : HasDerivAt (fun u => f (line u)) (partialD j f (line r)) r :=
      (hf.differentiable one_ne_zero (line r)).hasFDerivAt.comp_hasDerivAt r (hl r)
    simpa [d] using hr.fun_pow 2
  have hb : ∀ r, ‖d r‖ ≤ 2 * w (line r) := by
    intro r
    dsimp only [d]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h (line r)) zero_le_two
  have hi : IntegrableOn (fun r => 2 * w (line r)) (Icc a b) :=
    (continuous_const.mul (hw.comp hc)).integrableOn_Icc
  have hsub : uIoc s t ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
  calc
    _ ≤ ‖∫ r in s..t, d r‖ := by
      rw [hftc, Real.norm_eq_abs]
      exact le_abs_self _
    _ = ‖∫ r in uIoc s t, d r‖ := intervalIntegral.norm_integral_eq_norm_integral_uIoc d
    _ ≤ ∫ r in uIoc s t, 2 * w (line r) :=
      norm_integral_le_of_norm_le (hi.mono_set hsub) (ae_of_all _ hb)
    _ ≤ ∫ r in Icc a b, 2 * w (line r) :=
      setIntegral_mono_set hi (ae_of_all _ fun r => (norm_nonneg (d r)).trans (hb r))
        hsub.eventuallySubset
    _ = _ := by rw [integral_Icc_eq_integral_Ioo, integral_const_mul]

/-- Average the comparison with all starting points of a spanwise line. -/
private theorem slice_span (hZ : 0 < Z) {c : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (h : ∀ s ∈ Ioo 0 Z, c - w s ≤ 2 * ∫ t in Ioo 0 Z, w t) :
    c ≤ (2 + Z⁻¹) * ∫ t in Ioo 0 Z, w t := by
  have hi : IntegrableOn w (Ioo 0 Z) := hw.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hle : ∀ s ∈ Ioo 0 Z, c - 2 * (∫ t in Ioo 0 Z, w t) ≤ w s :=
    fun s hs => sub_le_comm.mp (h s hs)
  have hav := setIntegral_ge_of_const_le_real measurableSet_Ioo
    (by simp : volume (Ioo (0 : ℝ) Z) ≠ ⊤) hle hi
  rw [Real.volume_real_Ioo_of_le hZ.le, sub_zero] at hav
  rw [add_mul, ← sub_le_iff_le_add', inv_mul_eq_div, le_div_iff₀ hZ]
  exact hav

/-- Integrate a line estimate in the streamwise variable and exchange the integrals. -/
private theorem slice_average_line (hX : 0 < X) {a b k : ℝ}
    {u : ℝ → ℝ} {w : ℝ × ℝ → ℝ} (hw : Continuous w)
    (h : ∀ x, u x ^ 2 ≤ k * ∫ t in Ioo a b, w (x, t)) :
    X⁻¹ * (∫ x in Ioo 0 X, u x ^ 2) ≤
      (X⁻¹ * k) * ∫ t in Ioo a b, ∫ x in Ioo 0 X, w (x, t) := by
  have hi : Integrable w ((volume.restrict (Ioo 0 X)).prod (volume.restrict (Ioo a b))) := by
    rw [Measure.prod_restrict]
    have hi' : IntegrableOn w (Icc 0 X ×ˢ Icc a b) (volume.prod volume) :=
      hw.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hi'.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hX.le)
  calc
    _ ≤ ∫ x in Ioo 0 X, k * ∫ t in Ioo a b, w (x, t) :=
      integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg (u x))
        (hi.integral_prod_left.const_mul k) (ae_of_all _ h)
    _ = _ := by
      rw [integral_const_mul, ← integral_prod w hi, integral_prod_symm w hi]

/-- Multiply bounds depending on complementary coordinates and integrate the product. -/
private theorem slice_product {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {F W : ℝ × ℝ → ℝ} {k l : ℝ} (hF : ∀ q, 0 ≤ F q)
    (hW : Integrable W (μ.prod ν))
    (ha : ∀ᵐ q ∂μ.prod ν, F q ≤ k * ∫ z, W (q.1, z) ∂ν)
    (hb : ∀ᵐ q ∂μ.prod ν, F q ≤ l * ∫ y, W (y, q.2) ∂μ) :
    (∫ q, F q ^ 2 ∂μ.prod ν) ≤ k * l * (∫ q, W q ∂μ.prod ν) ^ 2 := by
  let A : ℝ → ℝ := fun y => k * ∫ z, W (y, z) ∂ν
  let B : ℝ → ℝ := fun z => l * ∫ y, W (y, z) ∂μ
  have hA : Integrable A μ := hW.integral_prod_left.const_mul k
  have hB : Integrable B ν := hW.integral_prod_right.const_mul l
  have eA : (∫ y, A y ∂μ) = k * ∫ q, W q ∂μ.prod ν := by
    unfold A
    rw [integral_const_mul, integral_prod W hW]
  have eB : (∫ z, B z ∂ν) = l * ∫ q, W q ∂μ.prod ν := by
    unfold B
    rw [integral_const_mul, integral_prod_symm W hW]
  calc
    _ ≤ ∫ q, A q.1 * B q.2 ∂μ.prod ν := by
      refine integral_mono_of_nonneg (ae_of_all _ fun q => sq_nonneg (F q))
        (hA.mul_prod hB) ?_
      filter_upwards [ha, hb] with q hq₁ hq₂
      change F q ^ 2 ≤ A q.1 * B q.2
      rw [sq]
      exact mul_le_mul hq₁ hq₂ (hF q) ((hF q).trans hq₁)
    _ = _ := by
      rw [integral_prod_mul A B, eA, eB]
      ring

/-- A common density for the two line estimates controls the averaged square. -/
private theorem slice_of_lines (hX : 0 < X) {f w : Point → ℝ} (hw : Continuous w)
    (hy : ∀ x y z : ℝ, y ∈ Ioo (-1 : ℝ) 1 →
      f (x, y, z) ^ 2 ≤ 2 * ∫ t in Ioo (-1 : ℝ) 1, w (x, t, z))
    (hz : ∀ x y z : ℝ, z ∈ Ioo 0 Z →
      f (x, y, z) ^ 2 ≤ (2 + Z⁻¹) * ∫ t in Ioo 0 Z, w (x, y, t)) :
    (∫ yz, (meanX X (fun p => (f p)^2) (0, yz))^2 ∂cross Z) ≤
      (X⁻¹ * (2 + Z⁻¹)) * (X⁻¹ * 2) * (∫ p, w p ∂(D X Z).boxMeasure) ^ 2 := by
  have hbox : (D X Z).boxMeasure = (volume.restrict (Ioo 0 X)).prod (cross Z) :=
    Channel.boxMeasure_eq X Z
  have hi : Integrable w (D X Z).boxMeasure :=
    (memLp_of_continuous (D := D X Z) trivial hw).integrable one_le_two
  have hmem : ∀ᵐ q ∂cross Z, q ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Z := by
    unfold cross
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [hbox] at hi ⊢
  unfold cross at hi hmem ⊢
  rw [integral_prod_symm w hi]
  refine slice_product (F := fun q => meanX X (fun p => f p ^ 2) (0, q))
    (W := fun q => ∫ x in Ioo 0 X, w (x, q))
    (k := X⁻¹ * (2 + Z⁻¹)) (l := X⁻¹ * 2) ?_ hi.integral_prod_right ?_ ?_
  · intro q
    unfold meanX
    exact mul_nonneg (inv_nonneg.mpr hX.le) (integral_nonneg fun x => sq_nonneg (f (x, q)))
  · filter_upwards [hmem] with q hq
    exact slice_average_line hX (a := 0) (b := Z) (k := 2 + Z⁻¹)
      (u := fun x => f (x, q.1, q.2)) (w := fun p => w (p.1, q.1, p.2))
      (by fun_prop) (fun x => hz x q.1 q.2 hq.2)
  · filter_upwards [hmem] with q hq
    exact slice_average_line hX (a := -1) (b := 1) (k := 2)
      (u := fun x => f (x, q.1, q.2)) (w := fun p => w (p.1, p.2, q.2))
      (by fun_prop) (fun x => hy x q.1 q.2 hq.1)

/-- Cauchy–Schwarz for a nonnegative weight on the box. -/
private theorem slice_cauchy {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hg₀ : ∀ p, 0 ≤ g p) :
    (∫ p, |f p| * g p ∂(D X Z).boxMeasure) ^ 2 ≤
      (∫ p, f p ^ 2 ∂(D X Z).boxMeasure) * ∫ p, g p ^ 2 ∂(D X Z).boxMeasure := by
  have hper : (D X Z).IsPeriodic := trivial
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by simp
  have hf' : MemLp (fun p => |f p|) (ENNReal.ofReal 2) (D X Z).boxMeasure := by
    rw [htwo]
    exact memLp_of_continuous hper hf.abs
  have hg' : MemLp g (ENNReal.ofReal 2) (D X Z).boxMeasure := by
    rw [htwo]
    exact memLp_of_continuous hper hg
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (D X Z).boxMeasure)
    Real.HolderConjugate.two_two (f := fun p => |f p|) (g := g)
    (ae_of_all _ fun p => abs_nonneg (f p)) (ae_of_all _ hg₀) hf' hg'
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  have hn : 0 ≤ ∫ p, |f p| * g p ∂(D X Z).boxMeasure :=
    integral_nonneg fun p => mul_nonneg (abs_nonneg (f p)) (hg₀ p)
  have hf₂ : 0 ≤ ∫ p, f p ^ 2 ∂(D X Z).boxMeasure :=
    integral_nonneg fun p => sq_nonneg (f p)
  have hg₂ : 0 ≤ ∫ p, g p ^ 2 ∂(D X Z).boxMeasure :=
    integral_nonneg fun p => sq_nonneg (g p)
  have h' := pow_le_pow_left₀ hn h 2
  rwa [mul_pow, Real.sq_sqrt hf₂, Real.sq_sqrt hg₂] at h'

/-- For each smooth scalar field the L² norm of its streamwise averaged square is controlled by its energy. -/
theorem slice_bound (hX : 0 < X) (hZ : 0 < Z) :
    ∃ C > (0 : ℝ), ∀ f : Point → ℝ, ContDiff ℝ ∞ f → (∀ p : Point, 1 ≤ |p.2.1| → f p = 0) →
    (∫ yz, (meanX X (fun p => (f p)^2) (0, yz))^2 ∂cross Z) ≤
      C * (∫ p, (f p)^2 ∂(D X Z).boxMeasure) *
        (∫ p, (f p)^2 + (partialD 1 f p)^2 + (partialD 2 f p)^2 ∂(D X Z).boxMeasure) := by
  let C := (X⁻¹ * (2 + Z⁻¹)) * (X⁻¹ * 2)
  have hC : 0 < C := by
    unfold C
    positivity
  refine ⟨C, hC, ?_⟩
  intro f hf hwall
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
  let g : Point → ℝ := fun p =>
    Real.sqrt (f p ^ 2 + (partialD 1 f p) ^ 2 + (partialD 2 f p) ^ 2)
  let w : Point → ℝ := fun p => |f p| * g p
  have hg : Continuous g :=
    (((hf.continuous.pow 2).add ((continuous_partialD hf₁ 1).pow 2)).add
      ((continuous_partialD hf₁ 2).pow 2)).sqrt
  have hw : Continuous w := hf.continuous.abs.mul hg
  have hdom (p : Point) (r : ℝ)
      (hr : r ^ 2 ≤ f p ^ 2 + (partialD 1 f p) ^ 2 + (partialD 2 f p) ^ 2) :
      |f p| * |r| ≤ w p :=
    mul_le_mul_of_nonneg_left (Real.abs_le_sqrt hr) (abs_nonneg (f p))
  have h₀ (p : Point) : f p ^ 2 ≤ w p := by
    rw [← sq_abs (f p), sq]
    refine hdom p (f p) ?_
    linarith only [sq_nonneg (partialD 1 f p), sq_nonneg (partialD 2 f p)]
  have h₁ (p : Point) : |f p| * |partialD 1 f p| ≤ w p := by
    refine hdom p (partialD 1 f p) ?_
    linarith only [sq_nonneg (f p), sq_nonneg (partialD 2 f p)]
  have h₂ (p : Point) : |f p| * |partialD 2 f p| ≤ w p := by
    refine hdom p (partialD 2 f p) ?_
    linarith only [sq_nonneg (f p), sq_nonneg (partialD 1 f p)]
  have hgsq : ∀ p, g p ^ 2 = f p ^ 2 + (partialD 1 f p) ^ 2 + (partialD 2 f p) ^ 2 := by
    intro p
    dsimp only [g]
    exact Real.sq_sqrt (by positivity)
  have hcs := slice_cauchy (X := X) (Z := Z) hf.continuous hg
    (fun p => Real.sqrt_nonneg _)
  simp only [hgsq] at hcs
  rw [mul_assoc C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcs hC.le)
  refine slice_of_lines (Z := Z) (f := f) hX hw ?_ ?_
  · intro x y z hy
    have h := slice_variation hf₁ hw 1 h₁ (fun t => (x, t, z))
      (fun t => (hasDerivAt_const t x).prodMk
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t z)))
      (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) (Ioo_subset_Icc_self hy)
    have hzero : f (x, -1, z) = 0 := hwall (x, -1, z) (by norm_num)
    simpa [hzero] using h
  · intro x y z hz
    have hwz : Continuous (fun t : ℝ => w (x, y, t)) :=
      hw.comp (show Continuous (fun t : ℝ => (x, y, t)) by fun_prop)
    refine slice_span hZ hwz ?_
    intro s hs
    have h := slice_variation hf₁ hw 2 h₂ (fun t => (x, y, t))
      (fun t => (hasDerivAt_const t x).prodMk
        ((hasDerivAt_const t y).prodMk (hasDerivAt_id t)))
      (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hz)
    exact (sub_le_sub_left (h₀ (x, y, s)) (f (x, y, z) ^ 2)).trans h

end ShearStability.Near

end
