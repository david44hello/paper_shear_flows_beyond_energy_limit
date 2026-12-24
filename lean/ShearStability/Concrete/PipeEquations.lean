-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.PipePairing

/-!
# The equations for one mode of a neutral critical field of the pipe
-/

@[expose] public section

namespace ShearStability.Pipe

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Real ComplexConjugate

/-! ## Coefficients that depend on the radius only -/

/-- A function that is continuous on a compact interval inside `(0, 1)` and zero outside of it. -/
def Inner (c : ℝ → ℂ) : Prop :=
  ∃ y₁ y₂, 0 < y₁ ∧ y₂ < 1 ∧ ContinuousOn c (Icc y₁ y₂) ∧ ∀ y, y ∉ Icc y₁ y₂ → c y = 0

theorem Inner.measurable {c : ℝ → ℂ} (h : Inner c) : Measurable c := by
  classical
  obtain ⟨y₁, y₂, _, _, h3, h4⟩ := h
  have h5 : c = (Icc y₁ y₂).piecewise c fun _ => 0 := by
    funext y
    by_cases hy : y ∈ Icc y₁ y₂
    · rw [piecewise_eq_of_mem _ _ _ hy]
    · rw [piecewise_eq_of_notMem _ _ _ hy, h4 y hy]
  rw [h5]
  exact h3.measurable_piecewise continuousOn_const measurableSet_Icc

theorem Inner.bounded {c : ℝ → ℂ} (h : Inner c) : ∃ C, ∀ y, ‖c y‖ ≤ C := by
  obtain ⟨y₁, y₂, _, _, h3, h4⟩ := h
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h3
  refine ⟨max C 0, fun y => ?_⟩
  by_cases hy : y ∈ Icc y₁ y₂
  · exact (hC y hy).trans (le_max_left _ _)
  · rw [h4 y hy, norm_zero]; exact le_max_right _ _

/-- A continuous coefficient times a component of a test mode. -/
theorem inner_mul_conj {a : ℝ} {n : ℤ} {φ : ℝ → Fin 3 → ℂ} (h : (pipeCoeff a n).IsTest φ) {k : ℝ → ℂ}
    (hk : ContinuousOn k (Ioo 0 1)) (i : Fin 3) : Inner fun r => k r * conj (φ r i) := by
  obtain ⟨y₁, y₂, h1, h2, h3⟩ := h.support
  have h1' : 0 < y₁ := h1
  have h2' : y₂ < 1 := h2
  refine ⟨y₁, y₂, h1', h2', ?_, fun y hy => by simp [h3 y hy]⟩
  have hc : Continuous fun r => conj (φ r i) :=
    Complex.continuous_conj.comp ((continuous_apply i).comp h.smooth.continuous)
  exact (hk.mono fun y hy => ⟨h1'.trans_le hy.1, hy.2.trans_lt h2'⟩).mul hc.continuousOn

theorem inner_conj_deriv {a : ℝ} {n : ℤ} {φ : ℝ → Fin 3 → ℂ} (h : (pipeCoeff a n).IsTest φ) (i : Fin 3) :
    Inner fun r => conj (deriv (fun t => φ t i) r) := by
  obtain ⟨y₁, y₂, h1, h2, h3⟩ := h.support
  have h1' : 0 < y₁ := h1
  have h2' : y₂ < 1 := h2
  refine ⟨y₁, y₂, h1', h2', ?_, fun y hy => ?_⟩
  · have := ((contDiff_pi.1 h.smooth i).continuous_deriv (by simp))
    exact (Complex.continuous_conj.comp this).continuousOn
  · have h4 : (fun t => φ t i) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with t ht
      rw [h3 t ht]; rfl
    simp only
    rw [h4.deriv_eq]
    simp

theorem inner_conj_angular {a : ℝ} {n : ℤ} {φ : ℝ → Fin 3 → ℂ} (h : (pipeCoeff a n).IsTest φ) (i : Fin 3) :
    Inner fun r => conj (angularMode n (φ r) i / r) := by
  obtain ⟨y₁, y₂, h1, h2, h3⟩ := h.support
  have h1' : 0 < y₁ := h1
  have h2' : y₂ < 1 := h2
  refine ⟨y₁, y₂, h1', h2', ?_, fun y hy => ?_⟩
  · have hc : ∀ j, Continuous fun r => φ r j := fun j => (continuous_apply j).comp h.smooth.continuous
    have c0 := hc 0
    have c1 := hc 1
    have c2 := hc 2
    have hA : Continuous fun r => angularMode n (φ r) i := by
      fin_cases i <;> simp only [angularMode, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
    have hd : ContinuousOn (fun r : ℝ => angularMode n (φ r) i / (r : ℂ)) (Icc y₁ y₂) :=
      hA.continuousOn.div Complex.continuous_ofReal.continuousOn fun r hr => by
        exact_mod_cast (h1'.trans_le hr.1).ne'
    exact Complex.continuous_conj.comp_continuousOn hd
  · simp only [h3 y hy]
    fin_cases i <;> simp [angularMode]

/-- The integral over the box of modes times functions of the radius. -/
theorem integral_hat_mul {Lx a : ℝ} {n : ℤ} {X : ℝ × ℝ × ℝ → ℂ} (hX : MemLp X 2 (cylMeasure Lx)) {c : ℝ → ℂ}
    (hc : Inner c) : Integrable (fun q => X q * (c q.1 * phase a n q.2)) (cylMeasure Lx) ∧
      Integrable (fun r => hat Lx a n X r * c r) radial ∧
      ∫ q, X q * (c q.1 * phase a n q.2) ∂cylMeasure Lx = ∫ r, hat Lx a n X r * c r ∂radial := by
  obtain ⟨C, hC⟩ := hc.bounded
  have hi := hX.integrable one_le_two
  have h1 : Integrable (fun q : ℝ × ℝ × ℝ => X q * (c q.1 * phase a n q.2)) (cylMeasure Lx) := by
    refine hi.mul_bdd (c := C) ?_ (ae_of_all _ fun q => ?_)
    · exact ((hc.measurable.comp measurable_fst).mul
        ((continuous_phase a n).measurable.comp measurable_snd)).aestronglyMeasurable
    · rw [norm_mul, norm_phase, mul_one]; exact hC _
  have h2 : ∀ r, ∫ p, X (r, p) * (c r * phase a n p) ∂around Lx = hat Lx a n X r * c r := by
    intro r
    unfold hat
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun p => by ring)
  refine ⟨h1, ?_, ?_⟩
  · have := h1.integral_prod_left
    simp only [h2] at this
    exact this
  · have := integral_prod _ h1
    simp only [h2] at this
    exact this

theorem integral_sum_hat {Lx a : ℝ} {n : ℤ} {ι : Type*} [Fintype ι] {X : ι → ℝ × ℝ × ℝ → ℂ}
    (hX : ∀ k, MemLp (X k) 2 (cylMeasure Lx)) {c : ι → ℝ → ℂ} (hc : ∀ k, Inner (c k)) :
    Integrable (fun q => ∑ k, X k q * (c k q.1 * phase a n q.2)) (cylMeasure Lx) ∧
      Integrable (fun r => ∑ k, hat Lx a n (X k) r * c k r) radial ∧
      ∫ q, ∑ k, X k q * (c k q.1 * phase a n q.2) ∂cylMeasure Lx = ∫ r, ∑ k, hat Lx a n (X k) r * c k r ∂radial := by
  have h := fun k => integral_hat_mul (a := a) (n := n) (hX k) (hc k)
  refine ⟨integrable_finsetSum _ fun k _ => (h k).1, integrable_finsetSum _ fun k _ => (h k).2.1, ?_⟩
  rw [integral_finsetSum _ fun k _ => (h k).1, integral_finsetSum _ fun k _ => (h k).2.1]
  exact Finset.sum_congr rfl fun k _ => (h k).2.2

theorem integral_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ : α → ℂ} (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ a, (f₁ a + f₂ a + f₃ a) ∂μ = ∫ a, f₁ a ∂μ + ∫ a, f₂ a ∂μ + ∫ a, f₃ a ∂μ := by
  have h12 : Integrable (fun a => f₁ a + f₂ a) μ := h₁.add h₂
  rw [integral_add h12 h₃, integral_add h₁ h₂]

theorem integral_add_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ : α → ℂ} (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ a, (f₁ a + (f₂ a - f₃ a)) ∂μ = ∫ a, f₁ a ∂μ + (∫ a, f₂ a ∂μ - ∫ a, f₃ a ∂μ) := by
  have h23 : Integrable (fun a => f₂ a - f₃ a) μ := h₂.sub h₃
  rw [integral_add h₁ h23, integral_sub h₂ h₃]

/-! ## The test fields as elements of `V` -/

theorem mem_spaceV_of_test {Lx : ℝ} {φ : Point → Vec} (h : IsTestField (.pipe Lx) φ) :
    ∃ v ∈ spaceV (.pipe Lx), v.fst =ᵐ[(Domain.pipe Lx).boxMeasure] φ ∧
      v.snd =ᵐ[(Domain.pipe Lx).boxMeasure] gradient φ := by
  obtain ⟨m1, m2⟩ := h.memLp (show (Domain.pipe Lx).IsPeriodic from trivial)
  refine ⟨WithLp.toLp 2 (m1.toLp φ, m2.toLp (gradient φ)), ?_, m1.coeFn_toLp, m2.coeFn_toLp⟩
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, h, m1.coeFn_toLp, m2.coeFn_toLp⟩)

/-- The real and the imaginary part of the field of a test mode as elements of `V`, in the rotating frame. -/
theorem exists_lift_pair {Lx : ℝ} (hLx : 0 < Lx) {m n : ℤ} {φ : ℝ → Fin 3 → ℂ}
    (h : (pipeCoeff (2 * π * m / Lx) n).IsTest φ) :
    ∃ v₁ ∈ spaceV (.pipe Lx), ∃ v₂ ∈ spaceV (.pipe Lx), ∀ᵐ q ∂cylMeasure Lx, ∀ i,
      conj (cylU (cplxU v₁.fst v₂.fst) i q) = conj (φ q.1 i) * phase (2 * π * m / Lx) n q.2 ∧
      conj (cylX (cplxG v₁.snd v₂.snd) i q) =
        -(Complex.I * (2 * π * m / Lx : ℝ)) * conj (φ q.1 i) * phase (2 * π * m / Lx) n q.2 ∧
      conj (cylR (cplxG v₁.snd v₂.snd) i q) =
        conj (deriv (fun t => φ t i) q.1) * phase (2 * π * m / Lx) n q.2 ∧
      conj (cylT (cplxG v₁.snd v₂.snd) i q) =
        conj (angularMode n (φ q.1) i / q.1) * phase (2 * π * m / Lx) n q.2 := by
  set a := 2 * π * m / Lx with ha
  obtain ⟨t₁, t₂⟩ := isTestField_lift hLx h
  obtain ⟨v₁, hv₁, a₁, b₁⟩ := mem_spaceV_of_test t₁
  obtain ⟨v₂, hv₂, a₂, b₂⟩ := mem_spaceV_of_test t₂
  refine ⟨v₁, hv₁, v₂, hv₂, ?_⟩
  filter_upwards [ae_cyl_mem Lx, ae_cyl a₁, ae_cyl a₂, ae_cyl b₁, ae_cyl b₂] with q hq e1 e2 e3 e4 i
  have eU : cylU (cplxU v₁.fst v₂.fst) i q = cylU (cplxU (liftRe a n φ) (liftIm a n φ)) i q := by
    simp only [cylU]
    congr 1
    funext j
    simp only [cplxU, e1, e2]
    rfl
  have eG : cplxG v₁.snd v₂.snd (cyl q) = liftG a n φ (cyl q) := by
    funext j i
    simp only [cplxG, e3, e4, liftG]
    rfl
  have eX : cylX (cplxG v₁.snd v₂.snd) i q = cylX (liftG a n φ) i q := by simp only [cylX, eG]
  have eR : cylR (cplxG v₁.snd v₂.snd) i q = cylR (liftG a n φ) i q := by simp only [cylR, eG]
  have eT : cylT (cplxG v₁.snd v₂.snd) i q = cylT (liftG a n φ) i q := by simp only [cylT, eG]
  obtain ⟨r, p⟩ := q
  have hr : 0 < r := hq.1
  rw [eU, eX, eR, eT, cylU_lift h hr, cylX_lift h hr, cylR_lift h hr, cylT_lift h hr]
  simp only [map_mul, conj_wave, Complex.conj_I, Complex.conj_ofReal]
  refine ⟨trivial, ?_, trivial, trivial⟩
  ring

/-! ## The two equations -/

theorem continuousOn_slope {P : ℝ → ℝ} (hP : ContDiffOn ℝ ∞ P (Icc 0 1)) : ContinuousOn (slope P) (Icc 0 1) := by
  have h1 : ContinuousOn (derivWithin P (Icc 0 1)) (Icc 0 1) :=
    hP.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  have h2 : ContinuousOn (fun r : ℝ => derivWithin P (Icc 0 1) (r ^ 2)) (Icc 0 1) :=
    h1.comp (by fun_prop) fun r hr => ⟨by positivity, by nlinarith [hr.1, hr.2]⟩
  unfold slope
  fun_prop

section Equations

variable {Lx : ℝ} {P : ℝ → ℝ} (hF : ShearFlow.Admissible ⟨.pipe Lx, P, 0⟩) {ν θ : ℝ} {w₁ w₂ : Pair (.pipe Lx)}
  (h : ShearFlow.IsNeutral ⟨.pipe Lx, P, 0⟩ ν θ w₁ w₂) (m n : ℤ) {φ : ℝ → Fin 3 → ℂ}
  (hφ : (pipeCoeff (2 * π * m / Lx) n).IsTest φ)

include hF h hφ

/-- The critical equation tested with a test mode. -/
theorem mode_critical :
    ∫ r, ((ν : ℂ) * (∑ i, hat Lx (2 * π * m / Lx) n (cylX (cplxG w₁.snd w₂.snd) i) r *
            (-(Complex.I * (2 * π * m / Lx : ℝ)) * conj (φ r i)) +
          ∑ i, hat Lx (2 * π * m / Lx) n (cylR (cplxG w₁.snd w₂.snd) i) r * conj (deriv (fun t => φ t i) r) +
          ∑ i, hat Lx (2 * π * m / Lx) n (cylT (cplxG w₁.snd w₂.snd) i) r * conj (angularMode n (φ r) i / r)) +
        (hat Lx (2 * π * m / Lx) n (cylU (cplxU w₁.fst w₂.fst) 0) r * ((slope P r / 2 : ℝ) * conj (φ r 1)) +
          hat Lx (2 * π * m / Lx) n (cylU (cplxU w₁.fst w₂.fst) 1) r * ((slope P r / 2 : ℝ) * conj (φ r 0))))
      ∂radial = 0 := by
  have hLx : 0 < Lx := hF.periods
  have hP := profile_smooth hF
  obtain ⟨v₁, hv₁, v₂, hv₂, hv⟩ := exists_lift_pair hLx hφ
  set a := 2 * π * m / Lx with ha
  have p1 := pairing_snd w₁ w₂ v₁ v₂
  have p2 := pairing_production hF w₁ w₂ v₁ v₂
  have hslope : ContinuousOn (fun r => ((slope P r / 2 : ℝ) : ℂ)) (Ioo 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn (((continuousOn_slope hP).mono Ioo_subset_Icc_self).div_const 2)
  have iX := integral_sum_hat (a := a) (n := n) (fun i => memLp_cylX w₁ w₂ i)
    (fun i => inner_mul_conj hφ (k := fun _ => -(Complex.I * a)) continuousOn_const i)
  have iR := integral_sum_hat (a := a) (n := n) (fun i => memLp_cylR w₁ w₂ i) (fun i => inner_conj_deriv hφ i)
  have iT := integral_sum_hat (a := a) (n := n) (fun i => memLp_cylT w₁ w₂ i) (fun i => inner_conj_angular hφ i)
  have i0 := integral_hat_mul (a := a) (n := n) (memLp_cylU w₁ w₂ 0) (inner_mul_conj hφ hslope 1)
  have i1 := integral_hat_mul (a := a) (n := n) (memLp_cylU w₁ w₂ 1) (inner_mul_conj hφ hslope 0)
  have q1 : ∫ q, (∑ i, cylX (cplxG w₁.snd w₂.snd) i q * conj (cylX (cplxG v₁.snd v₂.snd) i q) +
        ∑ i, cylR (cplxG w₁.snd w₂.snd) i q * conj (cylR (cplxG v₁.snd v₂.snd) i q) +
        ∑ i, cylT (cplxG w₁.snd w₂.snd) i q * conj (cylT (cplxG v₁.snd v₂.snd) i q)) ∂cylMeasure Lx =
      ∫ r, (∑ i, hat Lx a n (cylX (cplxG w₁.snd w₂.snd) i) r * (-(Complex.I * a) * conj (φ r i)) +
          ∑ i, hat Lx a n (cylR (cplxG w₁.snd w₂.snd) i) r * conj (deriv (fun t => φ t i) r) +
          ∑ i, hat Lx a n (cylT (cplxG w₁.snd w₂.snd) i) r * conj (angularMode n (φ r) i / r)) ∂radial := by
    rw [integral_add3 iX.2.1 iR.2.1 iT.2.1, ← iX.2.2, ← iR.2.2, ← iT.2.2, ← integral_add3 iX.1 iR.1 iT.1]
    refine integral_congr_ae ?_
    filter_upwards [hv] with q hq
    simp only [(hq _).2.1, (hq _).2.2.1, (hq _).2.2.2]
  have q2 : ∫ q, (slope P q.1 / 2 : ℝ) * (cylU (cplxU w₁.fst w₂.fst) 0 q * conj (cylU (cplxU v₁.fst v₂.fst) 1 q) +
        cylU (cplxU w₁.fst w₂.fst) 1 q * conj (cylU (cplxU v₁.fst v₂.fst) 0 q)) ∂cylMeasure Lx =
      ∫ r, (hat Lx a n (cylU (cplxU w₁.fst w₂.fst) 0) r * ((slope P r / 2 : ℝ) * conj (φ r 1)) +
          hat Lx a n (cylU (cplxU w₁.fst w₂.fst) 1) r * ((slope P r / 2 : ℝ) * conj (φ r 0))) ∂radial := by
    rw [integral_add i0.2.1 i1.2.1, ← i0.2.2, ← i1.2.2, ← integral_add i0.1 i1.1]
    refine integral_congr_ae ?_
    filter_upwards [hv] with q hq
    simp only [(hq _).1]
    ring
  have j1 : Integrable (fun r => ∑ i, hat Lx a n (cylX (cplxG w₁.snd w₂.snd) i) r * (-(Complex.I * a) * conj (φ r i)) +
          ∑ i, hat Lx a n (cylR (cplxG w₁.snd w₂.snd) i) r * conj (deriv (fun t => φ t i) r) +
          ∑ i, hat Lx a n (cylT (cplxG w₁.snd w₂.snd) i) r * conj (angularMode n (φ r) i / r)) radial :=
    (iX.2.1.add iR.2.1).add iT.2.1
  have j2 : Integrable (fun r => hat Lx a n (cylU (cplxU w₁.fst w₂.fst) 0) r * ((slope P r / 2 : ℝ) * conj (φ r 1)) +
          hat Lx a n (cylU (cplxU w₁.fst w₂.fst) 1) r * ((slope P r / 2 : ℝ) * conj (φ r 0))) radial :=
    i0.2.1.add i1.2.1
  rw [integral_add (j1.const_mul _) j2, integral_const_mul, ← q1, ← q2, ← p1, ← p2]
  have c11 := h.critical₁ v₁ hv₁
  have c12 := h.critical₁ v₂ hv₂
  have c21 := h.critical₂ v₁ hv₁
  have c22 := h.critical₂ v₂ hv₂
  have e1 : ν * (inner ℝ w₁.snd v₁.snd + inner ℝ w₂.snd v₂.snd) +
      (ShearFlow.productionPolar ⟨.pipe Lx, P, 0⟩ w₁.fst v₁.fst +
        ShearFlow.productionPolar ⟨.pipe Lx, P, 0⟩ w₂.fst v₂.fst) = 0 := by linear_combination c11 + c22
  have e2 : ν * (inner ℝ w₂.snd v₁.snd - inner ℝ w₁.snd v₂.snd) +
      (ShearFlow.productionPolar ⟨.pipe Lx, P, 0⟩ w₂.fst v₁.fst -
        ShearFlow.productionPolar ⟨.pipe Lx, P, 0⟩ w₁.fst v₂.fst) = 0 := by linear_combination c21 - c12
  have e1' := congrArg (fun x : ℝ => (x : ℂ)) e1
  have e2' := congrArg (fun x : ℝ => (x : ℂ)) e2
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_zero] at e1' e2' ⊢
  linear_combination e1' + Complex.I * e2'

/-- The equation of the skew part tested with a test mode. -/
theorem mode_skew :
    ∫ r, (∑ i, hat Lx (2 * π * m / Lx) n (cylX (cplxG w₁.snd w₂.snd) i) r * (-(P (r ^ 2) : ℂ) * conj (φ r i)) +
        (hat Lx (2 * π * m / Lx) n (cylU (cplxU w₁.fst w₂.fst) 0) r * ((slope P r / 2 : ℝ) * conj (φ r 1)) -
          hat Lx (2 * π * m / Lx) n (cylU (cplxU w₁.fst w₂.fst) 1) r * ((slope P r / 2 : ℝ) * conj (φ r 0))) -
        Complex.I * θ * ∑ i, hat Lx (2 * π * m / Lx) n (cylU (cplxU w₁.fst w₂.fst) i) r * conj (φ r i))
      ∂radial = 0 := by
  have hLx : 0 < Lx := hF.periods
  have hP := profile_smooth hF
  obtain ⟨v₁, hv₁, v₂, hv₂, hv⟩ := exists_lift_pair hLx hφ
  set a := 2 * π * m / Lx with ha
  have p1 := pairing_fst w₁ w₂ v₁ v₂
  have p2 := pairing_skew hF w₁ w₂ v₁ v₂
  have hslope : ContinuousOn (fun r => ((slope P r / 2 : ℝ) : ℂ)) (Ioo 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn (((continuousOn_slope hP).mono Ioo_subset_Icc_self).div_const 2)
  have hprof : ContinuousOn (fun r : ℝ => -(P (r ^ 2) : ℂ)) (Ioo 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn (hP.continuousOn.comp (by fun_prop)
      fun r hr => ⟨by positivity, by nlinarith [hr.1, hr.2]⟩)).neg
  have iX := integral_sum_hat (a := a) (n := n) (fun i => memLp_cylX w₁ w₂ i) (fun i => inner_mul_conj hφ hprof i)
  have iU := integral_sum_hat (a := a) (n := n) (fun i => memLp_cylU w₁ w₂ i)
    (fun i => inner_mul_conj hφ (k := fun _ => 1) continuousOn_const i)
  have i0 := integral_hat_mul (a := a) (n := n) (memLp_cylU w₁ w₂ 0) (inner_mul_conj hφ hslope 1)
  have i1 := integral_hat_mul (a := a) (n := n) (memLp_cylU w₁ w₂ 1) (inner_mul_conj hφ hslope 0)
  simp only [one_mul] at iU
  have q1 : ∫ q, ∑ i, cylU (cplxU w₁.fst w₂.fst) i q * conj (cylU (cplxU v₁.fst v₂.fst) i q) ∂cylMeasure Lx =
      ∫ r, ∑ i, hat Lx a n (cylU (cplxU w₁.fst w₂.fst) i) r * conj (φ r i) ∂radial := by
    rw [← iU.2.2]
    refine integral_congr_ae ?_
    filter_upwards [hv] with q hq
    simp only [(hq _).1]
  have q2 : ∫ q, (-(P (q.1 ^ 2) : ℂ) * ∑ i, cylX (cplxG w₁.snd w₂.snd) i q * conj (cylU (cplxU v₁.fst v₂.fst) i q) -
        (slope P q.1 / 2 : ℝ) * (cylU (cplxU w₁.fst w₂.fst) 1 q * conj (cylU (cplxU v₁.fst v₂.fst) 0 q) -
          cylU (cplxU w₁.fst w₂.fst) 0 q * conj (cylU (cplxU v₁.fst v₂.fst) 1 q))) ∂cylMeasure Lx =
      ∫ r, (∑ i, hat Lx a n (cylX (cplxG w₁.snd w₂.snd) i) r * (-(P (r ^ 2) : ℂ) * conj (φ r i)) +
        (hat Lx a n (cylU (cplxU w₁.fst w₂.fst) 0) r * ((slope P r / 2 : ℝ) * conj (φ r 1)) -
          hat Lx a n (cylU (cplxU w₁.fst w₂.fst) 1) r * ((slope P r / 2 : ℝ) * conj (φ r 0)))) ∂radial := by
    rw [integral_add_sub iX.2.1 i0.2.1 i1.2.1, ← iX.2.2, ← i0.2.2, ← i1.2.2, ← integral_add_sub iX.1 i0.1 i1.1]
    refine integral_congr_ae ?_
    filter_upwards [hv] with q hq
    simp only [(hq _).1, Finset.mul_sum, Fin.sum_univ_three]
    ring
  have j1 : Integrable (fun r => ∑ i, hat Lx a n (cylX (cplxG w₁.snd w₂.snd) i) r * (-(P (r ^ 2) : ℂ) * conj (φ r i)) +
        (hat Lx a n (cylU (cplxU w₁.fst w₂.fst) 0) r * ((slope P r / 2 : ℝ) * conj (φ r 1)) -
          hat Lx a n (cylU (cplxU w₁.fst w₂.fst) 1) r * ((slope P r / 2 : ℝ) * conj (φ r 0)))) radial :=
    iX.2.1.add (i0.2.1.sub i1.2.1)
  rw [integral_sub j1 (iU.2.1.const_mul _), integral_const_mul, ← q1, ← p1]
  have q2' := p2.trans q2
  rw [← q2']
  have c11 := h.skew₁ v₁ hv₁
  have c12 := h.skew₁ v₂ hv₂
  have c21 := h.skew₂ v₁ hv₁
  have c22 := h.skew₂ v₂ hv₂
  rw [c11, c12, c21, c22]
  push_cast
  linear_combination (θ * (inner ℝ w₂.fst v₁.fst - inner ℝ w₁.fst v₂.fst : ℂ)) * (-Complex.I_sq)

end Equations

end ShearStability.Pipe
