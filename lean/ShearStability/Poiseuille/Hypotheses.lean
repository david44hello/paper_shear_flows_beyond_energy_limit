-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.JetSquares
public import ShearStability.Poiseuille.Bounds

/-!
# The hypotheses (H1) and (H2) for plane Poiseuille flow
-/

@[expose] public section

namespace ShearStability.Poiseuille

open MeasureTheory Set Filter Topology Cert Couette
open scoped ContDiff ENNReal ComplexConjugate Interval

/-! ## The form as a sum of squares -/

/-- The pairs of test functions. -/
def pairs : Submodule ℂ ((ℝ → ℂ) × (ℝ → ℂ)) where
  carrier := {t | IsLineTest t.1 ∧ IsLineTest t.2}
  zero_mem' := ⟨⟨contDiff_const, 0, one_pos, fun _ _ => rfl⟩, ⟨contDiff_const, 0, one_pos, fun _ _ => rfl⟩⟩
  add_mem' := by
    have h : ∀ {f g : ℝ → ℂ}, IsLineTest f → IsLineTest g → IsLineTest (f + g) := fun hf hg => by
      obtain ⟨ρ, hρ, h1⟩ := hf.zero_near_walls
      obtain ⟨σ, hσ, h2⟩ := hg.zero_near_walls
      exact ⟨hf.smooth.add hg.smooth, max ρ σ, max_lt hρ hσ, fun y hy => by
        rw [Pi.add_apply, h1 y ((le_max_left _ _).trans hy), h2 y ((le_max_right _ _).trans hy), add_zero]⟩
    exact fun {_ _} hs ht => ⟨h hs.1 ht.1, h hs.2 ht.2⟩
  smul_mem' := fun c _ ht => ⟨isLineTest_mul c ht.1, isLineTest_mul c ht.2⟩

/-- The six functions. -/
noncomputable def jet (f η : ℝ → ℂ) (y : ℝ) : EuclideanSpace ℂ (Fin 6) := WithLp.toLp 2 ![deriv (deriv f) y, deriv f y, f y, deriv η y, η y, y * f y]

/-- They depend linearly on the pair. -/
noncomputable def jetL : pairs →ₗ[ℂ] ℝ → EuclideanSpace ℂ (Fin 6) where
  toFun t := jet t.1.1 t.1.2
  map_add' s t := by
    have d : ∀ {f g : ℝ → ℂ}, IsLineTest f → IsLineTest g → deriv (f + g) = deriv f + deriv g := fun hf hg => funext fun y =>
      deriv_add ((hf.smooth.differentiable (by simp)) y) ((hg.smooth.differentiable (by simp)) y)
    funext y
    change jet (s.1.1 + t.1.1) (s.1.2 + t.1.2) y = jet s.1.1 s.1.2 y + jet t.1.1 t.1.2 y
    ext i
    fin_cases i <;> simp [jet, d s.2.1 t.2.1, d s.2.2 t.2.2, d (test_deriv s.2.1) (test_deriv t.2.1), mul_add]
  map_smul' c t := by
    have d : ∀ f : ℝ → ℂ, deriv (c • f) = c • deriv f := fun f => funext fun y => deriv_const_smul_field c f
    funext y
    change jet (c • t.1.1) (c • t.1.2) y = c • jet t.1.1 t.1.2 y
    ext i
    fin_cases i <;> simp [jet, d] <;> ring

/-- The coefficients and the weights. -/
def cf : Fin 8 → Fin 6 → ℂ :=
  ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, -1], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1] ]
def wt (ν b : ℝ) : Fin 8 → ℝ := ![ν, ν * (2 * b ^ 2), ν * b ^ 4, ν, ν * b ^ 2, b, -b, -b]

variable {f η : ℝ → ℂ} {b : ℝ}

theorem sq_value (ν b y : ℝ) (f η : ℝ → ℂ) : sqForm (wt ν b) cf (jet f η y) =
    ν * (‖deriv (deriv f) y‖ ^ 2 + 2 * b ^ 2 * ‖deriv f y‖ ^ 2 + b ^ 4 * ‖f y‖ ^ 2 + ‖deriv η y‖ ^ 2 + b ^ 2 * ‖η y‖ ^ 2) + -2 * y * (b * η y * conj (f y)).re := by
  have hp : ‖η y - y * f y‖ ^ 2 - ‖η y‖ ^ 2 - ‖y * f y‖ ^ 2 = -2 * y * (η y * conj (f y)).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  have hb : (b * η y * conj (f y)).re = b * (η y * conj (f y)).re := by rw [mul_assoc, Complex.re_ofReal_mul]
  have h : ∀ l, ∑ i, cf l i * jet f η y i = (![deriv (deriv f) y, deriv f y, f y, deriv η y, η y, η y - y * f y, η y, y * f y] : Fin 8 → ℂ) l := fun l => by
    fin_cases l <;> simp [cf, jet, Fin.sum_univ_succ] <;> ring
  rw [hb]
  simp only [sqForm, h, wt]
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
  linear_combination b * hp

theorem conts (hf : IsLineTest f) : Continuous f ∧ Continuous (deriv f) ∧ Continuous (deriv (deriv f)) :=
  ⟨hf.smooth.continuous, (test_deriv hf).smooth.continuous, (test_deriv (test_deriv hf)).smooth.continuous⟩

theorem continuous_jet (hf : IsLineTest f) (hη : IsLineTest η) : Continuous (jet f η) := by
  obtain ⟨c0, c1, c2⟩ := conts hf
  obtain ⟨e0, e1, -⟩ := conts hη
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact c2
  · exact c1
  · exact c0
  · exact e1
  · exact e0
  · exact Complex.continuous_ofReal.mul c0

/-- The interval between the walls. -/
noncomputable abbrev μ : Measure ℝ := volume.restrict (Ioc (-1 : ℝ) 1)

theorem integral_μ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) : ∫ y, g y ∂μ = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le (by norm_num)]

theorem memLp_μ {g : ℝ → EuclideanSpace ℂ (Fin 6)} (hg : Continuous g) : MemLp g 2 μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1) hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C ((ae_restrict_mem measurableSet_Ioc).mono fun y hy => hC y (Ioc_subset_Icc_self hy))

/-- The density of the dissipation. -/
noncomputable def dissDens (b : ℝ) (f η : ℝ → ℂ) (y : ℝ) : ℝ :=
  ‖deriv (deriv f) y‖ ^ 2 + 2 * b ^ 2 * ‖deriv f y‖ ^ 2 + b ^ 4 * ‖f y‖ ^ 2 + ‖deriv η y‖ ^ 2 + b ^ 2 * ‖η y‖ ^ 2

theorem continuous_dissDens (hf : IsLineTest f) (hη : IsLineTest η) (b : ℝ) : Continuous (dissDens b f η) := by
  obtain ⟨c0, c1, c2⟩ := conts hf
  obtain ⟨e0, e1, -⟩ := conts hη
  unfold dissDens
  fun_prop

theorem integral_dissDens (hf : IsLineTest f) (hη : IsLineTest η) (b : ℝ) : ∫ y in (-1 : ℝ)..1, dissDens b f η y = pairDiss (b ^ 2) f η := by
  obtain ⟨c0, c1, c2⟩ := conts hf
  obtain ⟨e0, e1, -⟩ := conts hη
  have i : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume (-1) 1 := fun hg => hg.intervalIntegrable _ _
  have j0 : Continuous fun y => ‖deriv (deriv f) y‖ ^ 2 := by fun_prop
  have j1 : Continuous fun y => 2 * b ^ 2 * ‖deriv f y‖ ^ 2 := by fun_prop
  have j2 : Continuous fun y => b ^ 4 * ‖f y‖ ^ 2 := by fun_prop
  have j3 : Continuous fun y => ‖deriv η y‖ ^ 2 := by fun_prop
  have j4 : Continuous fun y => b ^ 2 * ‖η y‖ ^ 2 := by fun_prop
  unfold dissDens
  have k1 : Continuous fun y => ‖deriv (deriv f) y‖ ^ 2 + 2 * b ^ 2 * ‖deriv f y‖ ^ 2 := j0.add j1
  have k2 : Continuous fun y => ‖deriv (deriv f) y‖ ^ 2 + 2 * b ^ 2 * ‖deriv f y‖ ^ 2 + b ^ 4 * ‖f y‖ ^ 2 := k1.add j2
  have k3 : Continuous fun y => ‖deriv (deriv f) y‖ ^ 2 + 2 * b ^ 2 * ‖deriv f y‖ ^ 2 + b ^ 4 * ‖f y‖ ^ 2 + ‖deriv η y‖ ^ 2 := k2.add j3
  rw [intervalIntegral.integral_add (i k3) (i j4), intervalIntegral.integral_add (i k2) (i j3),
    intervalIntegral.integral_add (i k1) (i j2), intervalIntegral.integral_add (i j0) (i j1), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, pairDiss, sqNorm, sqNorm, sqNorm, sqNorm, sqNorm]
  ring

theorem integral_sqForm (hf : IsLineTest f) (hη : IsLineTest η) (ν b : ℝ) : ∫ y, sqForm (wt ν b) cf (jet f η y) ∂μ = ν * pairDiss (b ^ 2) f η + prodW 0 b f η := by
  have c0 := (conts hf).1
  have e0 := (conts hη).1
  have h : ∀ y, sqForm (wt ν b) cf (jet f η y) = ν * dissDens b f η y + -2 * y * (b * η y * conj (f y)).re := fun y => sq_value ν b y f η
  have k1 : Continuous fun y => ν * dissDens b f η y := continuous_const.mul (continuous_dissDens hf hη b)
  have k2 : Continuous fun y : ℝ => -2 * y * (b * η y * conj (f y)).re :=
    (by fun_prop : Continuous fun y : ℝ => -2 * y).mul (Complex.continuous_re.comp ((continuous_const.mul e0).mul (Complex.continuous_conj.comp c0)))
  rw [integral_μ]
  simp only [h]
  rw [intervalIntegral.integral_add (k1.intervalIntegrable _ _) (k2.intervalIntegrable _ _), intervalIntegral.integral_const_mul, integral_dissDens hf hη]
  simp [prodW]

/-! ## The two norms -/

theorem norm_jet_sq (f η : ℝ → ℂ) (y : ℝ) :
    ‖jet f η y‖ ^ 2 = ‖deriv (deriv f) y‖ ^ 2 + ‖deriv f y‖ ^ 2 + ‖f y‖ ^ 2 + ‖deriv η y‖ ^ 2 + ‖η y‖ ^ 2 + y ^ 2 * ‖f y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [jet, Fin.sum_univ_succ, mul_pow]
  ring

theorem jet_le_diss (hf : IsLineTest f) (hη : IsLineTest η) (hb : 0 < b) : ∫ y, ‖jet f η y‖ ^ 2 ∂μ ≤ 2 * (1 + 1 / b ^ 2 + 1 / b ^ 4) * pairDiss (b ^ 2) f η := by
  rw [integral_μ, ← integral_dissDens hf hη, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num) (((continuous_jet hf hη).norm.pow 2).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_dissDens hf hη b)).intervalIntegrable _ _) fun y hy => ?_
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  rw [norm_jet_sq, dissDens]
  have e : 2 * (1 + 1 / b ^ 2 + 1 / b ^ 4) *
      (‖deriv (deriv f) y‖ ^ 2 + 2 * b ^ 2 * ‖deriv f y‖ ^ 2 + b ^ 4 * ‖f y‖ ^ 2 + ‖deriv η y‖ ^ 2 + b ^ 2 * ‖η y‖ ^ 2) =
      2 * (1 + 1 / b ^ 2 + 1 / b ^ 4) * ‖deriv (deriv f) y‖ ^ 2 + 4 * (b ^ 2 + 1 + 1 / b ^ 2) * ‖deriv f y‖ ^ 2 + 2 * (b ^ 4 + b ^ 2 + 1) * ‖f y‖ ^ 2 +
        2 * (1 + 1 / b ^ 2 + 1 / b ^ 4) * ‖deriv η y‖ ^ 2 + 2 * (b ^ 2 + 1 + 1 / b ^ 2) * ‖η y‖ ^ 2 := by field_simp; ring
  rw [e]
  have p2 : 0 ≤ 1 / b ^ 2 := by positivity
  have p4 : 0 ≤ 1 / b ^ 4 := by positivity
  have q2 : 0 ≤ b ^ 2 := by positivity
  have q4 : 0 ≤ b ^ 4 := by positivity
  have t : ∀ (c : ℝ) (z : ℂ), 1 ≤ c → ‖z‖ ^ 2 ≤ c * ‖z‖ ^ 2 := fun c z hc => le_mul_of_one_le_left (sq_nonneg _) hc
  have t0 := t (2 * (1 + 1 / b ^ 2 + 1 / b ^ 4)) (deriv (deriv f) y) (by linarith)
  have t1 := t (4 * (b ^ 2 + 1 + 1 / b ^ 2)) (deriv f y) (by linarith)
  have t3 := t (2 * (1 + 1 / b ^ 2 + 1 / b ^ 4)) (deriv η y) (by linarith)
  have t4 := t (2 * (b ^ 2 + 1 + 1 / b ^ 2)) (η y) (by linarith)
  have t2 : ‖f y‖ ^ 2 + y ^ 2 * ‖f y‖ ^ 2 ≤ 2 * (b ^ 4 + b ^ 2 + 1) * ‖f y‖ ^ 2 := by
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

theorem diss_le_jet (hf : IsLineTest f) (hη : IsLineTest η) (b : ℝ) : pairDiss (b ^ 2) f η ≤ (1 + b ^ 2) ^ 2 * ∫ y, ‖jet f η y‖ ^ 2 ∂μ := by
  rw [integral_μ, ← integral_dissDens hf hη, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num) ((continuous_dissDens hf hη b).intervalIntegrable _ _)
    ((continuous_const.mul ((continuous_jet hf hη).norm.pow 2)).intervalIntegrable _ _) fun y _ => ?_
  rw [norm_jet_sq, dissDens]
  have q2 : 0 ≤ b ^ 2 := by positivity
  have q4 : 0 ≤ b ^ 4 := by positivity
  have hC : (1 + b ^ 2) ^ 2 = 1 + 2 * b ^ 2 + b ^ 4 := by ring
  rw [hC]
  have t : ∀ (c : ℝ) (z : ℂ), c ≤ 1 + 2 * b ^ 2 + b ^ 4 → c * ‖z‖ ^ 2 ≤ (1 + 2 * b ^ 2 + b ^ 4) * ‖z‖ ^ 2 := fun c z hc => mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have t0 := t 1 (deriv (deriv f) y) (by linarith)
  have t1 := t (2 * b ^ 2) (deriv f y) (by linarith)
  have t2 := t (b ^ 4) (f y) (by linarith)
  have t3 := t 1 (deriv η y) (by linarith)
  have t4 := t (b ^ 2) (η y) (by linarith)
  have t5 : 0 ≤ (1 + 2 * b ^ 2 + b ^ 4) * (y ^ 2 * ‖f y‖ ^ 2) := by positivity
  linarith

/-- A form that is nonnegative at `ν = 1 / 50` is coercive in terms of the functions. -/
theorem coercive_jet (hf : IsLineTest f) (hη : IsLineTest η) (hb : 0 < b) (h : 0 ≤ 1 / 50 * pairDiss (b ^ 2) f η + prodW 0 b f η) :
    (flow.supViscosity - 1 / 50) / (2 * (1 + 1 / b ^ 2 + 1 / b ^ 4)) * ∫ y, ‖jet f η y‖ ^ 2 ∂μ ≤ ∫ y, sqForm (wt flow.supViscosity b) cf (jet f η y) ∂μ := by
  rw [integral_sqForm hf hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (jet_le_diss hf hη hb) (sub_pos.2 supViscosity_gt).le
  have h2 : (flow.supViscosity - 1 / 50) * pairDiss (b ^ 2) f η ≤ flow.supViscosity * pairDiss (b ^ 2) f η + prodW 0 b f η := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (1 + 1 / b ^ 2 + 1 / b ^ 4))
  linarith

/-! ## Finitely many critical wavevectors -/

theorem inner_z (f η : ℝ → ℂ) : ∫ y, inner ℂ (EuclideanSpace.single (2 : Fin 6) (1 : ℂ)) (jet f η y) ∂μ = ∫ y in (-1 : ℝ)..1, f y := by
  rw [integral_μ]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  rfl

theorem finite_pos : {b : ℝ | 0 < b ∧ (0, b) ∈ flow.criticalWavevectors}.Finite := by
  have hδ := sub_pos.2 supViscosity_gt
  have hfin := finite_of_squares (μ := μ) jetL (fun t => memLp_μ (continuous_jet t.2.1 t.2.2)) (z := fun _ => EuclideanSpace.single (2 : Fin 6) (1 : ℂ))
    (memLp_μ continuous_const) (fun b => wt flow.supViscosity b) (fun _ => cf)
    (fun l b _ => by
      fin_cases l
      · exact analyticAt_const
      · exact analyticAt_const.mul (analyticAt_const.mul (analyticAt_id.pow 2))
      · exact analyticAt_const.mul (analyticAt_id.pow 4)
      · exact analyticAt_const
      · exact analyticAt_const.mul (analyticAt_id.pow 2)
      · exact analyticAt_id
      · exact analyticAt_id.neg
      · exact analyticAt_id.neg)
    (fun l i b _ => analyticAt_const)
    (fun b hb t => by
      change 0 ≤ ∫ y, sqForm (wt flow.supViscosity b) cf (jet t.1.1 t.1.2 y) ∂μ
      rw [integral_sqForm t.2.1 t.2.2]
      exact nonneg_flow hb.ne' t.2.1 t.2.2)
    (fun b hb => ⟨_, div_pos hδ (by positivity : 0 < 2 * (1 + 1 / b ^ 2 + 1 / b ^ 4)), fun t ht =>
      coercive_jet t.2.1 t.2.2 hb (kernel_nonneg t.2.1 t.2.2 ((inner_z t.1.1 t.1.2).symm.trans ht) b)⟩)
    (b₁ := 3 / 2) (b₂ := 11 / 4) (by norm_num)
    fun b hb hfar => ⟨_, div_pos hδ (by positivity : 0 < 2 * (1 + 1 / b ^ 2 + 1 / b ^ 4)), fun t =>
      coercive_jet t.2.1 t.2.2 hb (far_nonneg t.2.1 t.2.2 (by rw [abs_of_pos hb]; exact hfar.imp le_of_lt le_of_lt))⟩
  refine hfin.subset fun b ⟨hb, hk⟩ => ⟨hb, fun ⟨ε, hε, h⟩ => ?_⟩
  refine not_critical (by positivity) ⟨ε / (1 + b ^ 2) ^ 2, by positivity, fun f η hf hη _ => ?_⟩ hk
  have h1 := h ⟨(f, η), hf, hη⟩
  change ε * ∫ y, ‖jet f η y‖ ^ 2 ∂μ ≤ ∫ y, sqForm (wt flow.supViscosity b) cf (jet f η y) ∂μ at h1
  rw [integral_sqForm hf hη] at h1
  rw [zero_pow two_ne_zero, zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_left (diss_le_jet hf hη b) hε.le
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 + b ^ 2) ^ 2)
  linarith

/-- The reflection `b ↦ -b`. -/
theorem critical_neg {b : ℝ} (hb : b ≠ 0) (hk : (0, b) ∈ flow.criticalWavevectors) : (0, -b) ∈ flow.criticalWavevectors := by
  by_contra hcon
  have h0 : ((0 : ℝ), -b) ≠ 0 := fun h => hb (neg_eq_zero.1 (congrArg Prod.snd h))
  rw [mem_criticalWavevectors_iff flow flow_admissible (fun h => h.elim) h0, not_not] at hcon
  obtain ⟨ε, hε, h⟩ := hcon
  refine not_critical (by positivity) ⟨ε, hε, fun f η hf hη _ => ?_⟩ hk
  obtain ⟨φ, hφ, h1, h2, h3⟩ := exists_waveField_weight (C := flow.domain) (fun h => h) (neg_ne_zero.2 hb) hf (isLineTest_neg hη)
  have h4 := h φ hφ trivial
  rw [waveEnergy_re_eq flow flow_admissible hφ] at h4
  simp only [production_flow] at h4
  have h5 := h3 fun y => -2 * y
  have e : prodW 0 (-b) f (fun y => -η y) = ∫ y in (-1 : ℝ)..1, -2 * y * (((-b : ℝ) : ℂ) * -η y * conj (f y)).re := by simp [prodW]
  rw [neg_sq] at h2 h5
  rw [zero_pow two_ne_zero, zero_add, ← prod_neg, e, ← diss_neg, ← h2, ← h5]
  have := mul_le_mul_of_nonneg_left h4 (sq_nonneg b)
  linarith

theorem finite_flow : flow.criticalWavevectors.Finite := by
  refine ((finite_pos.image fun b => ((0 : ℝ), b)).union (finite_pos.image fun b => ((0 : ℝ), -b))).subset fun k hk => ?_
  have hb := snd_ne_zero hk
  have hk' := mem_zero hk
  rcases lt_or_gt_of_ne hb with h | h
  · exact Or.inr ⟨-k.2, ⟨by linarith, critical_neg hb hk'⟩, Prod.ext (fst_eq_zero hk).symm (neg_neg _)⟩
  · exact Or.inl ⟨k.2, ⟨h, hk'⟩, Prod.ext (fst_eq_zero hk).symm rfl⟩

theorem hypothesisH1_flow : flow.HypothesisH1 := ⟨criticalWavevectors_nonempty flow flow_admissible, finite_flow, fun _ hk => simple_flow hk⟩

/-! ## All boxes -/

private theorem isWaveField_channel (Lx Lz : ℝ) (k : ℝ × ℝ) (φ : Point → CVec) :
    IsWaveField (.channel Lx Lz) k φ ↔ IsWaveField (.channel 1 1) k φ :=
  ⟨fun h => ⟨h.smooth, h.wavevector, h.divergence_eq_zero, h.zero_near_walls⟩, fun h => ⟨h.smooth, h.wavevector, h.divergence_eq_zero, h.zero_near_walls⟩⟩

private theorem spaceVk_channel (Lx Lz : ℝ) (k : ℝ × ℝ) :
    (spaceVk (.channel Lx Lz) k : Submodule ℂ (WavePair (.channel 1 1))) = spaceVk (.channel 1 1) k := by
  have h : {w : WavePair (.channel 1 1) | ∃ φ, IsWaveField (.channel Lx Lz) k φ ∧ w.fst =ᵐ[(Domain.channel 1 1).unitMeasure] φ ∧
      w.snd =ᵐ[(Domain.channel 1 1).unitMeasure] gradientC φ} = {w | ∃ φ, IsWaveField (.channel 1 1) k φ ∧
        w.fst =ᵐ[(Domain.channel 1 1).unitMeasure] φ ∧ w.snd =ᵐ[(Domain.channel 1 1).unitMeasure] gradientC φ} := by
    simp only [isWaveField_channel Lx Lz]
  change (Submodule.span ℂ {w : WavePair (.channel 1 1) | ∃ φ, IsWaveField (.channel Lx Lz) k φ ∧
    w.fst =ᵐ[(Domain.channel 1 1).unitMeasure] φ ∧ w.snd =ᵐ[(Domain.channel 1 1).unitMeasure] gradientC φ}).topologicalClosure = _
  rw [h]
  rfl

private theorem waveViscosity_channel (Lx Lz q : ℝ) (k : ℝ × ℝ) : (poiseuille Lx Lz q).waveViscosity k = flow.waveViscosity k := by
  change sSup {r | ∃ w ∈ (spaceVk (.channel Lx Lz) k : Submodule ℂ (WavePair (.channel 1 1))), w ≠ 0 ∧ r = -(flow.waveProduction w.fst w.fst).re / ‖w.snd‖ ^ 2} = _
  rw [spaceVk_channel]
  rfl

theorem supViscosity_channel (Lx Lz q : ℝ) : (poiseuille Lx Lz q).supViscosity = flow.supViscosity := by
  rw [ShearFlow.supViscosity, ShearFlow.supViscosity]
  simp only [waveViscosity_channel]
  rfl

theorem criticalWavevectors_channel (Lx Lz q : ℝ) : (poiseuille Lx Lz q).criticalWavevectors = flow.criticalWavevectors := by
  rw [ShearFlow.criticalWavevectors, ShearFlow.criticalWavevectors]
  simp only [waveViscosity_channel, supViscosity_channel]
  rfl

theorem hypothesis_channel (Lx Lz q : ℝ) : (poiseuille Lx Lz q).HypothesisH1 ∧ (poiseuille Lx Lz q).HypothesisH2 := by
  obtain ⟨h1, h2, h3⟩ := hypothesisH1_flow
  refine ⟨⟨?_, ?_, fun k hk => ?_⟩, ?_⟩
  · rwa [criticalWavevectors_channel]
  · rwa [criticalWavevectors_channel]
  · rw [criticalWavevectors_channel] at hk
    have h := h3 k hk
    rw [← supViscosity_channel Lx Lz q,
      ← show (spaceVk (.channel Lx Lz) k : Submodule ℂ (WavePair (.channel 1 1))) = spaceVk flow.domain k from spaceVk_channel Lx Lz k] at h
    exact h
  · rw [ShearFlow.HypothesisH2, criticalWavevectors_channel]
    exact hypothesisH2_flow

end Poiseuille

/-- **Proposition 1**, plane Poiseuille flow. -/
theorem prop_H1_poiseuille_proof (Lx Lz q : ℝ) : (poiseuille Lx Lz q).HypothesisH1 ∧ (poiseuille Lx Lz q).HypothesisH2 :=
  Poiseuille.hypothesis_channel Lx Lz q

theorem prop_H1_poiseuille_numbers_proof (Lx Lz q : ℝ) :
    49.45 < (poiseuille Lx Lz q).leastEnergyLimit ∧ (poiseuille Lx Lz q).leastEnergyLimit < 49.72 ∧
      ∀ k ∈ (poiseuille Lx Lz q).criticalWavevectors, k.1 = 0 ∧ 3 / 2 < |k.2| ∧ |k.2| < 11 / 4 := by
  have h1 := Poiseuille.supViscosity_gt'
  have h2 := Poiseuille.supViscosity_le
  have h0 : 0 < Poiseuille.flow.supViscosity := lt_trans (by norm_num) h1
  rw [ShearFlow.leastEnergyLimit, Poiseuille.supViscosity_channel, Poiseuille.criticalWavevectors_channel]
  refine ⟨?_, ?_, fun k hk => ⟨Poiseuille.fst_eq_zero hk, Poiseuille.snd_abs hk⟩⟩
  · rw [lt_div_iff₀ h0]; linarith
  · rw [div_lt_iff₀ h0]; rw [div_lt_iff₀ (by norm_num)] at h1; linarith

theorem poiseuille_shearAtWall (Lx Lz q : ℝ) : (poiseuille Lx Lz q).ShearAtWall := by
  refine Or.inl ⟨fun h => h, Or.inl ?_⟩
  have h : HasDerivWithinAt (fun y : ℝ => 1 - y ^ 2) (-(2 * -1)) (Set.Icc (-1) 1) (-1) := (hasDerivAt_poiseuille (-1)).hasDerivWithinAt
  change derivWithin (fun y : ℝ => 1 - y ^ 2) (Set.Icc (-1) 1) (-1) ≠ 0
  rw [h.derivWithin (uniqueDiffOn_Icc (by norm_num) (-1) ⟨le_rfl, by norm_num⟩)]
  norm_num

theorem poiseuille_tiltNonzero (Lx Lz q : ℝ) : (poiseuille Lx Lz q).TiltNonzero := by
  refine Or.inl ⟨fun h => h, ?_⟩
  have hd : ∀ y : ℝ, deriv (poiseuille Lx Lz q).profile y / 2 - (poiseuille Lx Lz q).rotation = -y - q := by
    intro y
    change deriv (fun y : ℝ => 1 - y ^ 2) y / 2 - q = _
    rw [(hasDerivAt_poiseuille _).deriv]; ring
  rcases eq_or_ne q 0 with h | h
  · exact ⟨1 / 2, by norm_num, by rw [hd, h]; norm_num⟩
  · exact ⟨0, by norm_num, by rw [hd]; simpa using h⟩

end ShearStability
