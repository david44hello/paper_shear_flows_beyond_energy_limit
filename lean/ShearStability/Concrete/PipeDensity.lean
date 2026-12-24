-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.PipeTest

/-!
# The modes of a complex field of `V`

The relations between the modes of a smooth field pass to the closure of the test fields, for almost every radius.
-/

@[expose] public section

namespace ShearStability.Pipe

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Real

/-! ## The measure `r dr` -/

theorem ae_radial_iff {p : ℝ → Prop} : (∀ᵐ r ∂radial, p r) ↔ ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), p r := by
  unfold radial
  rw [ae_withDensity_iff (by fun_prop)]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with r hr hr0
    exact hr (by simpa using hr0.1)
  · intro h
    filter_upwards [h] with r hr _
    exact hr

theorem ae_radial_mem : ∀ᵐ r ∂radial, r ∈ Ioo (0 : ℝ) 1 :=
  ae_radial_iff.2 (ae_restrict_mem measurableSet_Ioo)

theorem restrict_le_radial {y : ℝ} (hy : 0 < y) :
    volume.restrict (Ioo y 1) ≤ ENNReal.ofReal y⁻¹ • radial := by
  refine Measure.le_iff.2 fun s hs => ?_
  unfold radial
  rw [Measure.smul_apply, withDensity_apply _ hs, Measure.restrict_restrict hs, smul_eq_mul,
    ← lintegral_const_mul _ (by fun_prop), Measure.restrict_apply hs, ← setLIntegral_one]
  refine le_trans ?_ (lintegral_mono_set (inter_subset_inter_right s (Ioo_subset_Ioo_left hy.le)))
  refine setLIntegral_mono (by fun_prop) fun r hr => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_eq_div, le_div_iff₀ hy, one_mul]
  exact hr.2.1.le

theorem integrableOn_of_radial {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Integrable f radial) {y : ℝ}
    (hy : 0 < y) : IntegrableOn f (Ioo y 1) :=
  (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure (restrict_le_radial hy)

theorem intervalIntegrable_of_radial {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Integrable f radial) {y : ℝ}
    (hy : 0 < y) (hy1 : y ≤ 1) : IntervalIntegrable f volume y 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hy1]
  exact integrableOn_of_radial hf hy

theorem setIntegral_le_radial {f : ℝ → ℝ} (hf : Integrable f radial) (h0 : ∀ r, 0 ≤ f r) {y : ℝ} (hy : 0 < y) :
    ∫ r in Ioo y 1, f r ≤ y⁻¹ * ∫ r, f r ∂radial := by
  refine (integral_mono_measure (restrict_le_radial hy) (ae_of_all _ h0)
    (hf.smul_measure ENNReal.ofReal_ne_top)).trans ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem integral_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ r, f r ∂radial = ∫ r in (0 : ℝ)..1, r • f r := by
  unfold radial
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [ENNReal.toReal_ofReal hr.1.le]

/-! ## Convergence of modes -/

theorem exists_subseq_section {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {e : ℕ → α × β → ℝ} (h0 : ∀ k q, 0 ≤ e k q)
    (hi : ∀ k, Integrable (e k) (μ.prod ν)) (hlim : Tendsto (fun k => ∫ q, e k q ∂μ.prod ν) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun k => ∫ y, e (ns k) (x, y) ∂ν) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => eLpNorm ((fun x => ∫ y, e k (x, y) ∂ν) - fun _ => (0 : ℝ)) 1 μ) atTop (𝓝 0) := by
    have h2 : ∀ k, eLpNorm ((fun x => ∫ y, e k (x, y) ∂ν) - fun _ => (0 : ℝ)) 1 μ =
        ENNReal.ofReal (∫ q, e k q ∂μ.prod ν) := by
      intro k
      have h3 : ((fun x => ∫ y, e k (x, y) ∂ν) - fun _ => (0 : ℝ)) = fun x => ∫ y, e k (x, y) ∂ν := by
        funext x; simp
      rw [h3, eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hi k).integral_prod_left,
        integral_prod _ (hi k)]
      · congr 1
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        exact Real.norm_of_nonneg (integral_nonneg fun y => h0 k _)
      · exact (hi k).integral_prod_left.aestronglyMeasurable
    simp only [h2]
    simpa using ENNReal.tendsto_ofReal hlim
  exact (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h1).exists_seq_tendsto_ae

theorem norm_hat_sub_le {Lx a : ℝ} {n : ℤ} {F F' : ℝ × ℝ × ℝ → ℂ} {e : ℝ × ℝ × ℝ → ℝ} {r : ℝ}
    (hle : ∀ q, ‖F q - F' q‖ ≤ e q) (h1 : Integrable (fun p => F (r, p)) (around Lx))
    (h2 : Integrable (fun p => F' (r, p)) (around Lx)) (h3 : Integrable (fun p => e (r, p)) (around Lx)) :
    ‖hat Lx a n F r - hat Lx a n F' r‖ ≤ ∫ p, e (r, p) ∂around Lx := by
  have hp : ∀ F : ℝ × ℝ × ℝ → ℂ, Integrable (fun p => F (r, p)) (around Lx) →
      Integrable (fun p => phase a n p * F (r, p)) (around Lx) := fun F hF =>
    hF.bdd_mul (c := 1) (continuous_phase _ _).aestronglyMeasurable (ae_of_all _ fun p => (norm_phase _ _ p).le)
  unfold hat
  rw [← integral_sub (hp F h1) (hp F' h2)]
  refine norm_integral_le_of_norm_le h3 (ae_of_all _ fun p => ?_)
  rw [← mul_sub, norm_mul, norm_phase, one_mul]
  exact hle _

/-- A sequence of functions that converges in the mean, with a common bound `e k` for the errors. -/
structure Approx (Lx : ℝ) (e : ℕ → ℝ × ℝ × ℝ → ℝ) : Prop where
  nonneg : ∀ k q, 0 ≤ e k q
  integrable : ∀ k, Integrable (e k) (cylMeasure Lx)
  tendsto : Tendsto (fun k => ∫ q, e k q ∂cylMeasure Lx) atTop (𝓝 0)
  tendsto_section : ∀ᵐ r ∂radial, Tendsto (fun k => ∫ p, e k (r, p) ∂around Lx) atTop (𝓝 0)

namespace Approx

variable {Lx : ℝ} {e : ℕ → ℝ × ℝ × ℝ → ℝ}

theorem tendsto_hat (h : Approx Lx e) {F : ℕ → ℝ × ℝ × ℝ → ℂ} {F' : ℝ × ℝ × ℝ → ℂ} (hF : ∀ k, Continuous (F k))
    (hF' : Integrable F' (cylMeasure Lx)) (hle : ∀ k q, ‖F k q - F' q‖ ≤ e k q) (a : ℝ) (n : ℤ) :
    ∀ᵐ r ∂radial, Tendsto (fun k => hat Lx a n (F k) r) atTop (𝓝 (hat Lx a n F' r)) := by
  have h3 : ∀ᵐ r ∂radial, ∀ k, Integrable (fun p => e k (r, p)) (around Lx) :=
    ae_all_iff.2 fun k => (h.integrable k).prod_right_ae
  filter_upwards [h.tendsto_section, hF'.prod_right_ae, h3] with r h1 h2 h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h1
  exact norm_hat_sub_le (hle k) (integrable_around ((hF k).comp (by fun_prop))) h2 (h3 k)

theorem integrable_hat {F : ℝ × ℝ × ℝ → ℂ} (hF : Integrable F (cylMeasure Lx)) (a : ℝ) (n : ℤ) :
    Integrable (hat Lx a n F) radial := by
  have h1 : Integrable (fun q : ℝ × ℝ × ℝ => phase a n q.2 * F q) (cylMeasure Lx) :=
    hF.bdd_mul (c := 1) ((continuous_phase _ _).comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun p => (norm_phase _ _ p.2).le)
  exact h1.integral_prod_left

theorem tendsto_integral_hat (h : Approx Lx e) {F : ℕ → ℝ × ℝ × ℝ → ℂ} {F' : ℝ × ℝ × ℝ → ℂ}
    (hF : ∀ k, Continuous (F k)) (hFi : ∀ k, Integrable (F k) (cylMeasure Lx))
    (hF' : Integrable F' (cylMeasure Lx)) (hle : ∀ k q, ‖F k q - F' q‖ ≤ e k q) (a : ℝ) (n : ℤ) {y : ℝ} (hy : 0 < y)
    (hy1 : y ≤ 1) : Tendsto (fun k => ∫ s in y..1, hat Lx a n (F k) s) atTop (𝓝 (∫ s in y..1, hat Lx a n F' s)) := by
  have h3 : ∀ᵐ r ∂radial, ∀ k, Integrable (fun p => e k (r, p)) (around Lx) :=
    ae_all_iff.2 fun k => (h.integrable k).prod_right_ae
  have h4 : ∀ᵐ r ∂volume.restrict (Ioo y 1), Integrable (fun p => F' (r, p)) (around Lx) ∧
      ∀ k, Integrable (fun p => e k (r, p)) (around Lx) := by
    have := ae_radial_iff.1 (hF'.prod_right_ae.and h3)
    exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hy.le) le_rfl) this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k => y⁻¹ * ∫ q, e k q ∂cylMeasure Lx) atTop (𝓝 0) := by
    simpa using h.tendsto.const_mul y⁻¹
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hlim
  have hE : Integrable (fun r => ∫ p, e k (r, p) ∂around Lx) radial := (h.integrable k).integral_prod_left
  have i1 := integrable_hat (hFi k) a n
  have i2 := integrable_hat hF' a n
  rw [← intervalIntegral.integral_sub (intervalIntegrable_of_radial i1 hy hy1) (intervalIntegrable_of_radial i2 hy hy1),
    intervalIntegral.integral_of_le hy1, integral_Ioc_eq_integral_Ioo]
  refine (norm_integral_le_of_norm_le (integrableOn_of_radial hE hy) ?_).trans
    ((setIntegral_le_radial hE (fun r => integral_nonneg fun p => h.nonneg k _) hy).trans_eq ?_)
  · filter_upwards [h4] with r hr
    exact norm_hat_sub_le (hle k) (integrable_around ((hF k).comp (by fun_prop))) hr.1 (hr.2 k)
  · rw [cylMeasure, integral_prod _ (h.integrable k)]

end Approx

/-! ## The frame does not change integrability -/

theorem memLp_cos_mul {Lx : ℝ} {F : ℝ × ℝ × ℝ → ℂ} (hF : MemLp F 2 (cylMeasure Lx)) :
    MemLp (fun q => (Real.cos q.2.2 : ℂ) * F q) 2 (cylMeasure Lx) := by
  refine hF.of_le ((by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => (Real.cos q.2.2 : ℂ)).aestronglyMeasurable.mul
    hF.aestronglyMeasurable) (ae_of_all _ fun q => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

theorem memLp_sin_mul {Lx : ℝ} {F : ℝ × ℝ × ℝ → ℂ} (hF : MemLp F 2 (cylMeasure Lx)) :
    MemLp (fun q => (Real.sin q.2.2 : ℂ) * F q) 2 (cylMeasure Lx) := by
  refine hF.of_le ((by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => (Real.sin q.2.2 : ℂ)).aestronglyMeasurable.mul
    hF.aestronglyMeasurable) (ae_of_all _ fun q => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

theorem memLp_rot {Lx : ℝ} {v : ℝ × ℝ × ℝ → Fin 3 → ℂ} (hv : ∀ j, MemLp (fun q => v q j) 2 (cylMeasure Lx))
    (i : Fin 3) : MemLp (fun q => rot q.2.2 (v q) i) 2 (cylMeasure Lx) := by
  fin_cases i
  · exact hv 0
  · exact (memLp_cos_mul (hv 1)).add (memLp_sin_mul (hv 2))
  · refine ((memLp_sin_mul (hv 1)).neg.add (memLp_cos_mul (hv 2))).congr_norm ?_ (ae_of_all _ fun q => ?_)
    · have h1 := memLp_sin_mul (hv 1)
      have h2 := memLp_cos_mul (hv 2)
      exact (h1.neg.add h2).aestronglyMeasurable.congr (ae_of_all _ fun q => by simp [rot])
    · simp [rot]

theorem memLp_cplxU {Lx : ℝ} (w₁ w₂ : Pair (.pipe Lx)) (i : Fin 3) :
    MemLp (fun q => cplxU w₁.fst w₂.fst (cyl q) i) 2 (cylMeasure Lx) := by
  have h : ∀ f : L2Vec (.pipe Lx), MemLp (fun q => ((f (cyl q) i : ℝ) : ℂ)) 2 (cylMeasure Lx) := fun f =>
    (((Lp.memLp f).comp_measurePreserving (measurePreserving_cyl Lx)).continuousLinearMap_comp
      (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)).ofReal
  exact (h w₁.fst).add ((h w₂.fst).const_mul Complex.I)

theorem memLp_cplxG {Lx : ℝ} (w₁ w₂ : Pair (.pipe Lx)) (j i : Fin 3) :
    MemLp (fun q => cplxG w₁.snd w₂.snd (cyl q) j i) 2 (cylMeasure Lx) := by
  have h : ∀ f : L2Mat (.pipe Lx), MemLp (fun q => ((f (cyl q) (j, i) : ℝ) : ℂ)) 2 (cylMeasure Lx) := fun f =>
    (((Lp.memLp f).comp_measurePreserving (measurePreserving_cyl Lx)).continuousLinearMap_comp
      (EuclideanSpace.proj (j, i) : Mat →L[ℝ] ℝ)).ofReal
  exact (h w₁.snd).add ((h w₂.snd).const_mul Complex.I)

theorem memLp_cylU {Lx : ℝ} (w₁ w₂ : Pair (.pipe Lx)) (i : Fin 3) :
    MemLp (cylU (cplxU w₁.fst w₂.fst) i) 2 (cylMeasure Lx) := memLp_rot (memLp_cplxU w₁ w₂) i

theorem memLp_cylX {Lx : ℝ} (w₁ w₂ : Pair (.pipe Lx)) (i : Fin 3) :
    MemLp (cylX (cplxG w₁.snd w₂.snd) i) 2 (cylMeasure Lx) := memLp_rot (memLp_cplxG w₁ w₂ 0) i

theorem memLp_cylR {Lx : ℝ} (w₁ w₂ : Pair (.pipe Lx)) (i : Fin 3) :
    MemLp (cylR (cplxG w₁.snd w₂.snd) i) 2 (cylMeasure Lx) :=
  memLp_rot (fun j => (memLp_cos_mul (memLp_cplxG w₁ w₂ 1 j)).add (memLp_sin_mul (memLp_cplxG w₁ w₂ 2 j))) i

theorem memLp_cylT {Lx : ℝ} (w₁ w₂ : Pair (.pipe Lx)) (i : Fin 3) :
    MemLp (cylT (cplxG w₁.snd w₂.snd) i) 2 (cylMeasure Lx) := by
  refine memLp_rot (v := fun q j => -(Real.sin q.2.2 : ℂ) * cplxG w₁.snd w₂.snd (cyl q) 1 j +
    Real.cos q.2.2 * cplxG w₁.snd w₂.snd (cyl q) 2 j) (fun j => ?_) i
  have h := (memLp_sin_mul (memLp_cplxG w₁ w₂ 1 j)).neg.add (memLp_cos_mul (memLp_cplxG w₁ w₂ 2 j))
  refine h.congr_norm (h.aestronglyMeasurable.congr (ae_of_all _ fun q => ?_)) (ae_of_all _ fun q => ?_) <;> simp

/-! ## Errors -/

theorem norm_rot_sub_le {ϑ B : ℝ} {v v' : Fin 3 → ℂ} (h : ∀ j, ‖v j - v' j‖ ≤ B) (i : Fin 3) :
    ‖rot ϑ v i - rot ϑ v' i‖ ≤ 2 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h 0)
  have hc := Real.abs_cos_le_one ϑ
  have hs := Real.abs_sin_le_one ϑ
  have key : ∀ c s : ℝ, |c| ≤ 1 → |s| ≤ 1 →
      ‖(c : ℂ) * (v 1 - v' 1) + (s : ℂ) * (v 2 - v' 2)‖ ≤ 2 * B := by
    intro c s hc hs
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |c| * ‖v 1 - v' 1‖ ≤ 1 * B := mul_le_mul hc (h 1) (norm_nonneg _) zero_le_one
    have h2 : |s| * ‖v 2 - v' 2‖ ≤ 1 * B := mul_le_mul hs (h 2) (norm_nonneg _) zero_le_one
    linarith
  fin_cases i
  · exact (h 0).trans (by linarith)
  · refine le_trans (le_of_eq ?_) (key _ _ hc hs)
    congr 1
    simp only [rot, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · refine le_trans (le_of_eq ?_) (key (-Real.sin ϑ) _ (by rwa [abs_neg]) hc)
    congr 1
    simp only [rot, Fin.reduceFinMk, Matrix.cons_val]
    push_cast
    ring

/-- The error of an approximation of the pair of fields `w₁, w₂` by `φ₁, φ₂`. -/
noncomputable def err {Lx : ℝ} (w₁ w₂ : Pair (.pipe Lx)) (φ₁ φ₂ : Point → Vec) (p : Point) : ℝ :=
  ‖φ₁ p - w₁.fst p‖ + ‖gradient φ₁ p - w₁.snd p‖ + ‖φ₂ p - w₂.fst p‖ + ‖gradient φ₂ p - w₂.snd p‖

theorem err_nonneg {Lx : ℝ} (w₁ w₂ : Pair (.pipe Lx)) (φ₁ φ₂ : Point → Vec) (p : Point) : 0 ≤ err w₁ w₂ φ₁ φ₂ p := by
  unfold err; positivity

theorem norm_cplxU_sub_le {Lx : ℝ} (w₁ w₂ : Pair (.pipe Lx)) (φ₁ φ₂ : Point → Vec) (p : Point) (i : Fin 3) :
    ‖cplxU φ₁ φ₂ p i - cplxU w₁.fst w₂.fst p i‖ ≤ err w₁ w₂ φ₁ φ₂ p := by
  have h : cplxU φ₁ φ₂ p i - cplxU w₁.fst w₂.fst p i =
      ((φ₁ p - w₁.fst p) i : ℝ) + Complex.I * ((φ₂ p - w₂.fst p) i : ℝ) := by
    simp only [cplxU, PiLp.sub_apply]; push_cast; ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
  have h1 := PiLp.norm_apply_le (φ₁ p - w₁.fst p) i
  have h2 := PiLp.norm_apply_le (φ₂ p - w₂.fst p) i
  unfold err
  linarith [norm_nonneg (gradient φ₁ p - w₁.snd p), norm_nonneg (gradient φ₂ p - w₂.snd p)]

theorem norm_cplxG_sub_le {Lx : ℝ} (w₁ w₂ : Pair (.pipe Lx)) (φ₁ φ₂ : Point → Vec) (p : Point) (j i : Fin 3) :
    ‖cplxG (gradient φ₁) (gradient φ₂) p j i - cplxG w₁.snd w₂.snd p j i‖ ≤ err w₁ w₂ φ₁ φ₂ p := by
  have h : cplxG (gradient φ₁) (gradient φ₂) p j i - cplxG w₁.snd w₂.snd p j i =
      ((gradient φ₁ p - w₁.snd p) (j, i) : ℝ) + Complex.I * ((gradient φ₂ p - w₂.snd p) (j, i) : ℝ) := by
    simp only [cplxG, PiLp.sub_apply]; push_cast; ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
  have h1 := PiLp.norm_apply_le (gradient φ₁ p - w₁.snd p) (j, i)
  have h2 := PiLp.norm_apply_le (gradient φ₂ p - w₂.snd p) (j, i)
  unfold err
  linarith [norm_nonneg (φ₁ p - w₁.fst p), norm_nonneg (φ₂ p - w₂.fst p)]

/-! ## The approximation -/

instance (Lx : ℝ) : IsFiniteMeasure (Domain.pipe Lx).boxMeasure := by
  rw [← (measurePreserving_cyl Lx).map_eq]
  infer_instance

theorem integral_cyl {Lx : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Point → E}
    (hg : AEStronglyMeasurable g (Domain.pipe Lx).boxMeasure) :
    ∫ q, g (cyl q) ∂cylMeasure Lx = ∫ p, g p ∂(Domain.pipe Lx).boxMeasure := by
  have h := (measurePreserving_cyl Lx).map_eq
  rw [← h] at hg
  rw [← integral_map (measurePreserving_cyl Lx).aemeasurable hg, h]

theorem integral_norm_le_norm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} [IsFiniteMeasure μ] (f : Lp E 2 μ) : ∫ a, ‖f a‖ ∂μ ≤ √(μ.real univ) * ‖f‖ := by
  have h1 := sq_integral_norm_le (Lp.memLp f)
  have h2 : ∫ a, ‖f a‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [real_inner_self_eq_norm_sq]
  rw [h2] at h1
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt measureReal_nonneg]

theorem integral_norm_sub_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} [IsFiniteMeasure μ] {f g : Lp E 2 μ} {φ : α → E} (hφ : f =ᵐ[μ] φ) :
    Integrable (fun a => ‖φ a - g a‖) μ ∧ ∫ a, ‖φ a - g a‖ ∂μ ≤ √(μ.real univ) * ‖f - g‖ := by
  have h : (fun a => ‖(f - g) a‖) =ᵐ[μ] fun a => ‖φ a - g a‖ := by
    filter_upwards [Lp.coeFn_sub f g, hφ] with a h1 h2
    rw [h1, Pi.sub_apply, h2]
  exact ⟨((Lp.memLp (f - g)).integrable one_le_two).norm.congr h, (integral_congr_ae h).symm.trans_le
    (integral_norm_le_norm _)⟩

theorem integral_add4 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ a, (f₁ a + f₂ a + f₃ a + f₄ a) ∂μ = ∫ a, f₁ a ∂μ + ∫ a, f₂ a ∂μ + ∫ a, f₃ a ∂μ + ∫ a, f₄ a ∂μ := by
  have h12 : Integrable (fun a => f₁ a + f₂ a) μ := h₁.add h₂
  have h123 : Integrable (fun a => f₁ a + f₂ a + f₃ a) μ := h12.add h₃
  rw [integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

/-- Two elements of `V` are approximated by test fields at the same time, in cylindrical coordinates. -/
theorem exists_approx {Lx : ℝ} {w₁ w₂ : Pair (.pipe Lx)} (h₁ : w₁ ∈ spaceV (.pipe Lx)) (h₂ : w₂ ∈ spaceV (.pipe Lx)) :
    ∃ φ₁ φ₂ : ℕ → Point → Vec, (∀ k, IsTestField (.pipe Lx) (φ₁ k)) ∧ (∀ k, IsTestField (.pipe Lx) (φ₂ k)) ∧
      Approx Lx fun k q => 4 * err w₁ w₂ (φ₁ k) (φ₂ k) (cyl q) := by
  obtain ⟨φ₁, v₁, t₁, a₁, b₁, l₁⟩ := exists_seq_test h₁
  obtain ⟨φ₂, v₂, t₂, a₂, b₂, l₂⟩ := exists_seq_test h₂
  set μ := (Domain.pipe Lx).boxMeasure with hμ
  set c := √(μ.real univ) with hc
  have hint : ∀ k, Integrable (err w₁ w₂ (φ₁ k) (φ₂ k)) μ := fun k =>
    (((integral_norm_sub_le (a₁ k)).1.add (integral_norm_sub_le (b₁ k)).1).add (integral_norm_sub_le (a₂ k)).1).add
      (integral_norm_sub_le (b₂ k)).1
  have hbound : ∀ k, ∫ p, err w₁ w₂ (φ₁ k) (φ₂ k) p ∂μ ≤ c * ‖(v₁ k).fst - w₁.fst‖ + c * ‖(v₁ k).snd - w₁.snd‖ +
      c * ‖(v₂ k).fst - w₂.fst‖ + c * ‖(v₂ k).snd - w₂.snd‖ := by
    intro k
    unfold err
    have i1 := integral_norm_sub_le (g := w₁.fst) (a₁ k)
    have i2 := integral_norm_sub_le (g := w₁.snd) (b₁ k)
    have i3 := integral_norm_sub_le (g := w₂.fst) (a₂ k)
    have i4 := integral_norm_sub_le (g := w₂.snd) (b₂ k)
    rw [integral_add4 i1.1 i2.1 i3.1 i4.1]
    linarith [i1.2, i2.2, i3.2, i4.2]
  have hfst : ∀ (v : ℕ → Pair (.pipe Lx)) (w : Pair (.pipe Lx)), Tendsto v atTop (𝓝 w) →
      Tendsto (fun k => c * ‖(v k).fst - w.fst‖) atTop (𝓝 0) ∧
        Tendsto (fun k => c * ‖(v k).snd - w.snd‖) atTop (𝓝 0) := by
    intro v w hv
    have hv' := tendsto_iff_norm_sub_tendsto_zero.1 hv
    have hz : Tendsto (fun k => c * ‖v k - w‖) atTop (𝓝 0) := by simpa using hv'.const_mul c
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    exact ⟨squeeze_zero (fun k => by positivity)
        (fun k => mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ (v k - w)) hc0) hz,
      squeeze_zero (fun k => by positivity)
        (fun k => mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ (v k - w)) hc0) hz⟩
  have hlim : Tendsto (fun k => ∫ p, err w₁ w₂ (φ₁ k) (φ₂ k) p ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => integral_nonneg fun p => err_nonneg _ _ _ _ _) hbound ?_
    simpa using (((hfst v₁ w₁ l₁).1.add (hfst v₁ w₁ l₁).2).add (hfst v₂ w₂ l₂).1).add (hfst v₂ w₂ l₂).2
  have hint' : ∀ k, Integrable (fun q => 4 * err w₁ w₂ (φ₁ k) (φ₂ k) (cyl q)) (cylMeasure Lx) := fun k =>
    ((measurePreserving_cyl Lx).integrable_comp_of_integrable (hint k)).const_mul 4
  have hlim' : Tendsto (fun k => ∫ q, 4 * err w₁ w₂ (φ₁ k) (φ₂ k) (cyl q) ∂cylMeasure Lx) atTop (𝓝 0) := by
    have : ∀ k, ∫ q, 4 * err w₁ w₂ (φ₁ k) (φ₂ k) (cyl q) ∂cylMeasure Lx =
        4 * ∫ p, err w₁ w₂ (φ₁ k) (φ₂ k) p ∂μ := fun k => by
      rw [integral_const_mul, integral_cyl (hint k).aestronglyMeasurable]
    simp only [this]
    simpa using hlim.const_mul 4
  have h0 : ∀ k q, 0 ≤ 4 * err w₁ w₂ (φ₁ k) (φ₂ k) (cyl q) := fun k q =>
    mul_nonneg (by norm_num) (err_nonneg _ _ _ _ _)
  obtain ⟨ns, hns, hsec⟩ := exists_subseq_section (μ := radial) (ν := around Lx) h0 hint' hlim'
  exact ⟨fun k => φ₁ (ns k), fun k => φ₂ (ns k), fun k => t₁ _, fun k => t₂ _, fun k => h0 _, fun k => hint' _,
    hlim'.comp hns.tendsto_atTop, hsec⟩

/-- The relations between the modes of a complex field of `V`: `f` are the modes of the field, `gX`, `gR`, `gT` those of
the derivatives along the stream, along the radius, and along the angle (divided by the radius). -/
structure ModeRel (a : ℝ) (n : ℤ) (f gX gR gT : Fin 3 → ℝ → ℂ) (r : ℝ) : Prop where
  X : ∀ i, gX i r = Complex.I * a * f i r
  T0 : r * gT 0 r = Complex.I * n * f 0 r
  T1 : r * gT 1 r = Complex.I * n * f 1 r - f 2 r
  T2 : r * gT 2 r = Complex.I * n * f 2 r + f 1 r
  D : gX 0 r + gR 1 r + gT 2 r = 0
  R : ∀ i, f i r = -∫ s in r..1, gR i s

theorem modeRel_smooth {Lx : ℝ} (hLx : 0 < Lx) {u : Point → Fin 3 → ℂ} {G : Point → Fin 3 → Fin 3 → ℂ}
    (h : IsSmoothPair Lx u G) (m n : ℤ) {r : ℝ} (hr : r ≤ 1) :
    ModeRel (2 * π * m / Lx) n (fun i => hat Lx (2 * π * m / Lx) n (cylU u i))
      (fun i => hat Lx (2 * π * m / Lx) n (cylX G i)) (fun i => hat Lx (2 * π * m / Lx) n (cylR G i))
      (fun i => hat Lx (2 * π * m / Lx) n (cylT G i)) r where
  X i := h.hat_X hLx m n r i
  T0 := h.hat_T0 _ n r
  T1 := h.hat_T1 _ n r
  T2 := h.hat_T2 _ n r
  D := h.hat_D _ n r
  R i := h.hat_R _ n hr i

theorem modeRel_of_mem {Lx : ℝ} (hLx : 0 < Lx) {w₁ w₂ : Pair (.pipe Lx)} (h₁ : w₁ ∈ spaceV (.pipe Lx))
    (h₂ : w₂ ∈ spaceV (.pipe Lx)) (m n : ℤ) :
    ∀ᵐ r ∂radial, ModeRel (2 * π * m / Lx) n (fun i => hat Lx (2 * π * m / Lx) n (cylU (cplxU w₁.fst w₂.fst) i))
      (fun i => hat Lx (2 * π * m / Lx) n (cylX (cplxG w₁.snd w₂.snd) i))
      (fun i => hat Lx (2 * π * m / Lx) n (cylR (cplxG w₁.snd w₂.snd) i))
      (fun i => hat Lx (2 * π * m / Lx) n (cylT (cplxG w₁.snd w₂.snd) i)) r := by
  obtain ⟨φ₁, φ₂, t₁, t₂, happ⟩ := exists_approx h₁ h₂
  set a := 2 * π * m / Lx with ha
  have hs : ∀ k, IsSmoothPair Lx (cplxU (φ₁ k) (φ₂ k)) (cplxG (gradient (φ₁ k)) (gradient (φ₂ k))) := fun k =>
    isSmoothPair_of_test (t₁ k) (t₂ k)
  have eU : ∀ i k q, ‖cylU (cplxU (φ₁ k) (φ₂ k)) i q - cylU (cplxU w₁.fst w₂.fst) i q‖ ≤
      4 * err w₁ w₂ (φ₁ k) (φ₂ k) (cyl q) := fun i k q =>
    (norm_rot_sub_le (fun j => norm_cplxU_sub_le w₁ w₂ (φ₁ k) (φ₂ k) (cyl q) j) i).trans
      (by linarith [err_nonneg w₁ w₂ (φ₁ k) (φ₂ k) (cyl q)])
  have eX : ∀ i k q, ‖cylX (cplxG (gradient (φ₁ k)) (gradient (φ₂ k))) i q - cylX (cplxG w₁.snd w₂.snd) i q‖ ≤
      4 * err w₁ w₂ (φ₁ k) (φ₂ k) (cyl q) := fun i k q =>
    (norm_rot_sub_le (fun j => norm_cplxG_sub_le w₁ w₂ (φ₁ k) (φ₂ k) (cyl q) 0 j) i).trans
      (by linarith [err_nonneg w₁ w₂ (φ₁ k) (φ₂ k) (cyl q)])
  have aux : ∀ (c s : ℝ), |c| ≤ 1 → |s| ≤ 1 → ∀ k q j,
      ‖((c : ℂ) * cplxG (gradient (φ₁ k)) (gradient (φ₂ k)) (cyl q) 1 j +
          s * cplxG (gradient (φ₁ k)) (gradient (φ₂ k)) (cyl q) 2 j) -
        (c * cplxG w₁.snd w₂.snd (cyl q) 1 j + s * cplxG w₁.snd w₂.snd (cyl q) 2 j)‖ ≤
      2 * err w₁ w₂ (φ₁ k) (φ₂ k) (cyl q) := by
    intro c s hc hs k q j
    have e1 := norm_cplxG_sub_le w₁ w₂ (φ₁ k) (φ₂ k) (cyl q) 1 j
    have e2 := norm_cplxG_sub_le w₁ w₂ (φ₁ k) (φ₂ k) (cyl q) 2 j
    have e0 := err_nonneg w₁ w₂ (φ₁ k) (φ₂ k) (cyl q)
    rw [show ∀ x y z t : ℂ, (c * x + s * y) - (c * z + s * t) = c * (x - z) + s * (y - t) by intros; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := mul_le_mul hc e1 (norm_nonneg _) zero_le_one
    have h2 := mul_le_mul hs e2 (norm_nonneg _) zero_le_one
    linarith
  have eR : ∀ i k q, ‖cylR (cplxG (gradient (φ₁ k)) (gradient (φ₂ k))) i q - cylR (cplxG w₁.snd w₂.snd) i q‖ ≤
      4 * err w₁ w₂ (φ₁ k) (φ₂ k) (cyl q) := fun i k q =>
    (norm_rot_sub_le (fun j => aux _ _ (Real.abs_cos_le_one q.2.2) (Real.abs_sin_le_one q.2.2) k q j) i).trans
      (by linarith)
  have eT : ∀ i k q, ‖cylT (cplxG (gradient (φ₁ k)) (gradient (φ₂ k))) i q - cylT (cplxG w₁.snd w₂.snd) i q‖ ≤
      4 * err w₁ w₂ (φ₁ k) (φ₂ k) (cyl q) := fun i k q =>
    (norm_rot_sub_le (fun j => by
      have := aux (-Real.sin q.2.2) _ (by rw [abs_neg]; exact Real.abs_sin_le_one q.2.2)
        (Real.abs_cos_le_one q.2.2) k q j
      simpa only [Complex.ofReal_neg] using this) i).trans (by linarith)
  have lU := fun i => happ.tendsto_hat (fun k => continuous_cylU (hs k).continuous_u i)
    ((memLp_cylU w₁ w₂ i).integrable one_le_two) (eU i) a n
  have lX := fun i => happ.tendsto_hat (fun k => continuous_cylX (hs k).continuous_G i)
    ((memLp_cylX w₁ w₂ i).integrable one_le_two) (eX i) a n
  have lR := fun i => happ.tendsto_hat (fun k => continuous_cylR (hs k).continuous_G i)
    ((memLp_cylR w₁ w₂ i).integrable one_le_two) (eR i) a n
  have lT := fun i => happ.tendsto_hat (fun k => continuous_cylT (hs k).continuous_G i)
    ((memLp_cylT w₁ w₂ i).integrable one_le_two) (eT i) a n
  have hiR : ∀ i k, Integrable (cylR (cplxG (gradient (φ₁ k)) (gradient (φ₂ k))) i) (cylMeasure Lx) := by
    intro i k
    have h1 := (memLp_cylR w₁ w₂ i).integrable one_le_two
    have h2 : Integrable (fun q => cylR (cplxG (gradient (φ₁ k)) (gradient (φ₂ k))) i q -
        cylR (cplxG w₁.snd w₂.snd) i q) (cylMeasure Lx) :=
      (happ.integrable k).mono' ((continuous_cylR (hs k).continuous_G i).aestronglyMeasurable.sub
        h1.aestronglyMeasurable) (ae_of_all _ (eR i k))
    exact (h2.add h1).congr (ae_of_all _ fun q => by simp)
  filter_upwards [ae_all_iff.2 lU, ae_all_iff.2 lX, ae_all_iff.2 lR, ae_all_iff.2 lT, ae_radial_mem] with
    r kU kX kR kT hr
  have hrel := fun k => modeRel_smooth hLx (hs k) m n hr.2.le
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩
  · exact tendsto_nhds_unique (kX i) (((kU i).const_mul (Complex.I * a)).congr fun k => ((hrel k).X i).symm)
  · exact tendsto_nhds_unique ((kT 0).const_mul (r : ℂ))
      (((kU 0).const_mul (Complex.I * n)).congr fun k => (hrel k).T0.symm)
  · exact tendsto_nhds_unique ((kT 1).const_mul (r : ℂ))
      ((((kU 1).const_mul (Complex.I * n)).sub (kU 2)).congr fun k => (hrel k).T1.symm)
  · exact tendsto_nhds_unique ((kT 2).const_mul (r : ℂ))
      ((((kU 2).const_mul (Complex.I * n)).add (kU 1)).congr fun k => (hrel k).T2.symm)
  · exact tendsto_nhds_unique (((kX 0).add (kR 1)).add (kT 2)) (tendsto_const_nhds.congr fun k => (hrel k).D.symm)
  · have hlim := happ.tendsto_integral_hat (fun k => continuous_cylR (hs k).continuous_G i) (hiR i)
      ((memLp_cylR w₁ w₂ i).integrable one_le_two) (eR i) a n hr.1 hr.2.le
    exact tendsto_nhds_unique (kU i) (hlim.neg.congr fun k => ((hrel k).R i).symm)

end ShearStability.Pipe
