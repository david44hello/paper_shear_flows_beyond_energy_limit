-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.NeutralBox
public import ShearStability.Periods.WaveBox
public import ShearStability.Concrete.Neutral
public import ShearStability.Concrete.TestPairs

/-!
# The real and the imaginary part of a field with one wavevector, on the box of periods
-/

@[expose] public section

namespace ShearStability.NoNeutral

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C D : Domain}

/-! ## The parts as bounded maps -/

/-- Restriction to a smaller measure is bounded on `L²`. -/
theorem exists_restrictL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ κ : Measure Point} (h : μ ≤ κ) :
    ∃ T : Lp E 2 κ →L[ℝ] Lp E 2 μ, ∀ f, T f =ᵐ[μ] f := by
  have hm : ∀ f : Lp E 2 κ, MemLp f 2 μ := fun f => (Lp.memLp f).mono_measure h
  let T₀ : Lp E 2 κ →ₗ[ℝ] Lp E 2 μ :=
    { toFun := fun f => (hm f).toLp f
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(hm (f + g)).coeFn_toLp, (hm f).coeFn_toLp, (hm g).coeFn_toLp, ae_mono h (Lp.coeFn_add f g),
          Lp.coeFn_add ((hm f).toLp f) ((hm g).toLp g)] with p h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(hm (c • f)).coeFn_toLp, (hm f).coeFn_toLp, ae_mono h (Lp.coeFn_smul c f),
          Lp.coeFn_smul c ((hm f).toLp f)] with p h1 h2 h4 h5
        rw [h1, RingHom.id_apply, h5, Pi.smul_apply, h2, h4, Pi.smul_apply] }
  refine ⟨T₀.mkContinuous 1 fun f => ?_, fun f => (hm f).coeFn_toLp⟩
  rw [one_mul]
  change ‖(hm f).toLp f‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ h)

/-- A real linear function of the components. -/
noncomputable def partL {ι : Type*} [Fintype ι] (e : ℂ →L[ℝ] ℝ) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => e.comp ((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).restrictScalars ℝ))

theorem partL_apply {ι : Type*} [Fintype ι] (e : ℂ →L[ℝ] ℝ) (f : EuclideanSpace ℂ ι) (i : ι) : partL e f i = e (f i) := rfl

theorem exists_partMap (e : ℂ →L[ℝ] ℝ) {L : ℝ} (hL : D.cell ⊆ C.window L) : ∃ R : WinPair C L →L[ℝ] Pair D, ∀ W,
    (R W).fst =ᵐ[D.boxMeasure] (fun p => partL e (W.fst p)) ∧ (R W).snd =ᵐ[D.boxMeasure] fun p => partL e (W.snd p) := by
  have hμ : D.boxMeasure ≤ C.windowMeasure L := Measure.restrict_mono hL le_rfl
  obtain ⟨A, hA⟩ := exists_restrictL (E := CVec) hμ
  obtain ⟨B, hB⟩ := exists_restrictL (E := CMat) hμ
  let A' : Lp CVec 2 (C.windowMeasure L) →L[ℝ] L2Vec D := ((partL e : CVec →L[ℝ] Vec).compLpL 2 D.boxMeasure).comp A
  let B' : Lp CMat 2 (C.windowMeasure L) →L[ℝ] L2Mat D := ((partL e : CMat →L[ℝ] Mat).compLpL 2 D.boxMeasure).comp B
  let R : WinPair C L →L[ℝ] Pair D := (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Vec D) (L2Mat D)).symm.toContinuousLinearMap.comp
    ((A'.comp (WithLp.fstL 2 ℝ _ _)).prod (B'.comp (WithLp.sndL 2 ℝ _ _)))
  refine ⟨R, fun W => ⟨?_, ?_⟩⟩
  · filter_upwards [(partL e : CVec →L[ℝ] Vec).coeFn_compLpL (A W.fst), hA W.fst] with p h1 h2
    rw [← h2]
    exact h1
  · filter_upwards [(partL e : CMat →L[ℝ] Mat).coeFn_compLpL (B W.snd), hB W.snd] with p h1 h2
    rw [← h2]
    exact h1

variable {k : ℝ × ℝ} {w : Point → CVec} {G : Point → CMat}

theorem exists_part (e : ℂ →L[ℝ] ℝ) {L : ℝ} (hL : D.cell ⊆ C.window L) (hw : IsWeakWave C k w G)
    (htest : ∀ ψ, IsWaveField C k ψ → IsTestField D (fun p => partL e (ψ p)) ∧
      ∀ p, gradient (fun p => partL e (ψ p)) p = partL e (gradientC ψ p)) :
    ∃ v ∈ spaceV D, v.fst =ᵐ[D.boxMeasure] (fun p => partL e (w p)) ∧ v.snd =ᵐ[D.boxMeasure] fun p => partL e (G p) := by
  have hμ : D.boxMeasure ≤ C.windowMeasure L := Measure.restrict_mono hL le_rfl
  obtain ⟨R, hR⟩ := exists_partMap (C := C) (D := D) e hL
  have key : ∀ x y, MemLp x 2 (C.windowMeasure L) → MemLp y 2 (C.windowMeasure L) →
      (R (winOf C L x y)).fst =ᵐ[D.boxMeasure] (fun p => partL e (x p)) ∧
        (R (winOf C L x y)).snd =ᵐ[D.boxMeasure] fun p => partL e (y p) := fun x y hx hy => by
    obtain ⟨h1, h2⟩ := hR (winOf C L x y)
    obtain ⟨h3, h4⟩ := winOf_ae hx hy
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · filter_upwards [ae_mono hμ h3] with p hp using by rw [hp]
    · filter_upwards [ae_mono hμ h4] with p hp using by rw [hp]
  obtain ⟨hmem, ψ, hψ, hlim⟩ := hw
  refine ⟨R (winOf C L w G), ?_, key w G (hmem L).1 (hmem L).2⟩
  refine (isClosed_spaceV D).mem_of_tendsto ((R.continuous.tendsto _).comp (hlim L)) (Eventually.of_forall fun n => ?_)
  obtain ⟨h1, h2⟩ := key (ψ n) (gradientC (ψ n)) (memLp_window_of_continuous _ _ (hψ n).smooth.continuous) (memLp_gradientC (hψ n).smooth)
  obtain ⟨h3, h4⟩ := htest (ψ n) (hψ n)
  exact testPairs_le_spaceV D ⟨_, h3, h1, h2.trans (Eventually.of_forall fun p => (h4 p).symm)⟩

/-! ## Real test fields as complex ones -/

theorem gradientC_toC {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) (p : Point) : gradientC (fun p => toC (φ p)) p = toCMat (gradient φ p) := by
  ext ⟨j, i⟩
  have h1 := (Complex.ofRealCLM.hasFDerivAt (x := φ p i)).comp p (differentiableAt_component hφ i p).hasFDerivAt
  change fderiv ℝ (Complex.ofRealCLM ∘ fun x => φ x i) p (axis j) = _
  rw [h1.fderiv]
  rfl

/-- The weights of the critical equation. -/
noncomputable def critW (ν : ℝ) : Weights := ⟨ν, (0 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)⟩

/-- The weights of the equation of an eigenvector of the skew part. -/
noncomputable def skewW (z : ℂ) : Weights := ⟨(0 : ℝ), (-1 : ℝ), (-(1 / 2) : ℝ), (1 / 2 : ℝ), (1 : ℝ), -z⟩

variable {E : ShearFlow}

theorem dens_critW (ν : ℝ) (f : CVec) (H : CMat) (x : Vec) (y : Mat) (p : Point) :
    (dens E (critW ν) f H (toC x) (toCMat y) p).re = ν * inner ℝ (partL Complex.reCLM H) y + E.symmDensity p (partL Complex.reCLM f) x ∧
      (dens E (critW ν) f H (toC x) (toCMat y) p).im = ν * inner ℝ (partL Complex.imCLM H) y + E.symmDensity p (partL Complex.imCLM f) x := by
  constructor <;>
  · simp only [dens, critW, toC, toCMat, inner_eq_sum_mul, partL_apply, ShearFlow.symmDensity, ShearFlow.shear, Fintype.sum_prod_type,
      Fin.sum_univ_three, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.reCLM_apply, Complex.imCLM_apply]
    ring

theorem dens_skewW (z : ℂ) (f : CVec) (H : CMat) (x : Vec) (y : Mat) (p : Point) :
    (dens E (skewW z) f H (toC x) (toCMat y) p).re = E.advectionDensity p (partL Complex.reCLM H) x + E.tiltDensity p (partL Complex.reCLM f) x
        - z.re * inner ℝ (partL Complex.reCLM f) x + z.im * inner ℝ (partL Complex.imCLM f) x ∧
      (dens E (skewW z) f H (toC x) (toCMat y) p).im = E.advectionDensity p (partL Complex.imCLM H) x + E.tiltDensity p (partL Complex.imCLM f) x
        - z.re * inner ℝ (partL Complex.imCLM f) x - z.im * inner ℝ (partL Complex.reCLM f) x := by
  constructor <;>
  · simp only [dens, skewW, toC, toCMat, inner_eq_sum_mul, partL_apply, ShearFlow.advectionDensity, ShearFlow.tiltDensity, ShearFlow.shear,
      Fintype.sum_prod_type, Fin.sum_univ_three, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.reCLM_apply, Complex.imCLM_apply]
    ring

/-! ## From the test fields to all of `V` -/

theorem eq_zero_on_V (S : Pair D →L[ℝ] ℝ) (h : ∀ φ, IsTestField D φ → ∀ v : Pair D, v.fst =ᵐ[D.boxMeasure] φ →
    v.snd =ᵐ[D.boxMeasure] gradient φ → S v = 0) {v : Pair D} (hv : v ∈ spaceV D) : S v = 0 := by
  have hle : spaceV D ≤ LinearMap.ker S.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) S.isClosed_ker
    rintro v ⟨φ, hφ, h1, h2⟩
    exact h φ hφ v h1 h2
  exact hle hv

theorem crit_on_V (hE : E.Admissible) (hper : E.domain.IsPeriodic) (ν : ℝ) (u : Pair E.domain)
    (h : ∀ φ, IsTestField E.domain φ → ∀ v : Pair E.domain, v.fst =ᵐ[E.domain.boxMeasure] φ → v.snd =ᵐ[E.domain.boxMeasure] gradient φ →
      ν * inner ℝ u.snd v.snd + E.productionPolar u.fst v.fst = 0) :
    ∀ v ∈ spaceV E.domain, ν * inner ℝ u.snd v.snd + E.productionPolar u.fst v.fst = 0 := by
  obtain ⟨B, -, -, hB⟩ := E.exists_productionForm hE hper
  let S : Pair E.domain →L[ℝ] ℝ := ν • (innerSL ℝ u.snd).comp (WithLp.sndL 2 ℝ (L2Vec E.domain) (L2Mat E.domain))
    + (B u.fst).comp (WithLp.fstL 2 ℝ (L2Vec E.domain) (L2Mat E.domain))
  have hS : ∀ v, S v = ν * inner ℝ u.snd v.snd + E.productionPolar u.fst v.fst := fun v => congrArg (_ + ·) (hB u.fst v.fst)
  intro v hv
  rw [← hS]
  exact eq_zero_on_V S (fun φ hφ v h1 h2 => (hS v).trans (h φ hφ v h1 h2)) hv

theorem skew_on_V (hE : E.Admissible) (hper : E.domain.IsPeriodic) (a b : ℝ) (u u' : Pair E.domain)
    (h : ∀ φ, IsTestField E.domain φ → ∀ v : Pair E.domain, v.fst =ᵐ[E.domain.boxMeasure] φ → v.snd =ᵐ[E.domain.boxMeasure] gradient φ →
      E.skewForm u v - (a * inner ℝ u.fst v.fst + b * inner ℝ u'.fst v.fst) = 0) :
    ∀ v ∈ spaceV E.domain, E.skewForm u v - (a * inner ℝ u.fst v.fst + b * inner ℝ u'.fst v.fst) = 0 := by
  obtain ⟨B, hB, -⟩ := E.exists_skewForm hE hper
  let S : Pair E.domain →L[ℝ] ℝ := (B u - (a • innerSL ℝ u.fst + b • innerSL ℝ u'.fst)).comp
    (WithLp.fstL 2 ℝ (L2Vec E.domain) (L2Mat E.domain))
  have hS : ∀ v, S v = E.skewForm u v - (a * inner ℝ u.fst v.fst + b * inner ℝ u'.fst v.fst) := fun v => congrArg (· - _) (hB u v)
  intro v hv
  rw [← hS]
  exact eq_zero_on_V S (fun φ hφ v h1 h2 => (hS v).trans (h φ hφ v h1 h2)) hv

/-! ## The equations of the pair -/

theorem integral_re_im {μ : Measure Point} {f : Point → ℂ} (hf : Integrable f μ) (h0 : ∫ p, f p ∂μ = 0) :
    ∫ p, (f p).re ∂μ = 0 ∧ ∫ p, (f p).im ∂μ = 0 := by
  have h1 := integral_re (𝕜 := ℂ) hf
  have h2 := integral_im (𝕜 := ℂ) hf
  rw [h0] at h1 h2
  exact ⟨h1.trans rfl, h2.trans rfl⟩

theorem integral_crit (hE : E.Admissible) (ν : ℝ) (u v : Pair E.domain) :
    ∫ p, (ν * inner ℝ (u.snd p) (v.snd p) + E.symmDensity p (u.fst p) (v.fst p)) ∂E.domain.boxMeasure
      = ν * inner ℝ u.snd v.snd + E.productionPolar u.fst v.fst := by
  obtain ⟨K, -, hb⟩ := E.isBilinearDensity_symm hE
  have h1 : Integrable (fun p => inner ℝ (u.snd p) (v.snd p)) E.domain.boxMeasure := L2.integrable_inner u.snd v.snd
  rw [integral_add (h1.const_mul ν) (hb.integrable u.fst v.fst), integral_const_mul, L2.inner_def]
  rfl

theorem integral_skew (hE : E.Admissible) (a b : ℝ) (u u' v : Pair E.domain) :
    ∫ p, (E.advectionDensity p (u.snd p) (v.fst p) + E.tiltDensity p (u.fst p) (v.fst p)
      - a * inner ℝ (u.fst p) (v.fst p) - b * inner ℝ (u'.fst p) (v.fst p)) ∂E.domain.boxMeasure
      = E.skewForm u v - (a * inner ℝ u.fst v.fst + b * inner ℝ u'.fst v.fst) := by
  obtain ⟨K₁, -, hb₁⟩ := E.isBilinearDensity_advection hE
  obtain ⟨K₂, -, hb₂⟩ := E.isBilinearDensity_tilt hE
  have h1 : ∀ u : Pair E.domain, Integrable (fun p => inner ℝ (u.fst p) (v.fst p)) E.domain.boxMeasure := fun u =>
    L2.integrable_inner u.fst v.fst
  have h2 : Integrable (fun p => E.advectionDensity p (u.snd p) (v.fst p) + E.tiltDensity p (u.fst p) (v.fst p)) E.domain.boxMeasure :=
    (hb₁.integrable u.snd v.fst).add (hb₂.integrable u.fst v.fst)
  have h3 : Integrable (fun p => E.advectionDensity p (u.snd p) (v.fst p) + E.tiltDensity p (u.fst p) (v.fst p)
      - a * inner ℝ (u.fst p) (v.fst p)) E.domain.boxMeasure := h2.sub ((h1 u).const_mul a)
  rw [integral_sub h3 ((h1 u').const_mul b), integral_sub h2 ((h1 u).const_mul a),
    integral_add (hb₁.integrable u.snd v.fst) (hb₂.integrable u.fst v.fst), integral_const_mul, integral_const_mul, E.skewForm_eq_add hE,
    L2.inner_def, L2.inner_def]
  ring

/-- The equations on the box, tested with test fields, make the pair neutral. The skew part has only imaginary eigenvalues. -/
theorem isNeutral_of_box (hE : E.Admissible) (hper : E.domain.IsPeriodic) {ν : ℝ} {z : ℂ} {w₁ w₂ : Pair E.domain}
    (m₁ : w₁ ∈ spaceV E.domain) (m₂ : w₂ ∈ spaceV E.domain)
    (e₁ : w₁.fst =ᵐ[E.domain.boxMeasure] fun p => partL Complex.reCLM (w p))
    (e₁' : w₁.snd =ᵐ[E.domain.boxMeasure] fun p => partL Complex.reCLM (G p))
    (e₂ : w₂.fst =ᵐ[E.domain.boxMeasure] fun p => partL Complex.imCLM (w p))
    (e₂' : w₂.snd =ᵐ[E.domain.boxMeasure] fun p => partL Complex.imCLM (G p))
    (hint : ∀ m φ, IsTestField E.domain φ →
      Integrable (fun p => dens E m (w p) (G p) (toC (φ p)) (gradientC (fun p => toC (φ p)) p) p) E.domain.boxMeasure)
    (hcrit : ∀ φ, IsTestField E.domain φ →
      ∫ p in E.domain.cell, dens E (critW ν) (w p) (G p) (toC (φ p)) (gradientC (fun p => toC (φ p)) p) p = 0)
    (hskew : ∀ φ, IsTestField E.domain φ →
      ∫ p in E.domain.cell, dens E (skewW z) (w p) (G p) (toC (φ p)) (gradientC (fun p => toC (φ p)) p) p = 0) :
    E.IsNeutral ν z.im w₁ w₂ := by
  have c₁ := crit_on_V hE hper ν w₁ fun φ hφ v h1 h2 => by
    rw [← integral_crit hE, ← (integral_re_im (hint _ φ hφ) (hcrit φ hφ)).1]
    refine integral_congr_ae ?_
    filter_upwards [e₁, e₁', h1, h2] with p a1 a2 a3 a4
    rw [a1, a2, a3, a4, gradientC_toC hφ.smooth, (dens_critW _ _ _ _ _ _).1]
  have c₂ := crit_on_V hE hper ν w₂ fun φ hφ v h1 h2 => by
    rw [← integral_crit hE, ← (integral_re_im (hint _ φ hφ) (hcrit φ hφ)).2]
    refine integral_congr_ae ?_
    filter_upwards [e₂, e₂', h1, h2] with p a1 a2 a3 a4
    rw [a1, a2, a3, a4, gradientC_toC hφ.smooth, (dens_critW _ _ _ _ _ _).2]
  have s₁ := skew_on_V hE hper z.re (-z.im) w₁ w₂ fun φ hφ v h1 h2 => by
    rw [← integral_skew hE, ← (integral_re_im (hint _ φ hφ) (hskew φ hφ)).1]
    refine integral_congr_ae ?_
    filter_upwards [e₁, e₁', e₂, h1] with p a1 a2 a3 a4
    rw [a1, a2, a3, a4, gradientC_toC hφ.smooth, (dens_skewW _ _ _ _ _ _).1]
    ring
  have s₂ := skew_on_V hE hper z.re z.im w₂ w₁ fun φ hφ v h1 h2 => by
    rw [← integral_skew hE, ← (integral_re_im (hint _ φ hφ) (hskew φ hφ)).2]
    refine integral_congr_ae ?_
    filter_upwards [e₂, e₂', e₁, h1] with p a1 a2 a3 a4
    rw [a1, a2, a3, a4, gradientC_toC hφ.smooth, (dens_skewW _ _ _ _ _ _).2]
  obtain ⟨-, -, hanti⟩ := E.exists_skewForm hE hper
  have t₁ := s₁ w₁ m₁
  have t₂ := s₂ w₂ m₂
  have t₃ := hanti w₁ m₁ w₁ m₁
  have t₄ := hanti w₂ m₂ w₂ m₂
  rw [real_inner_comm w₂.fst w₁.fst] at t₂
  have h0 : z.re * (inner ℝ w₁.fst w₁.fst + inner ℝ w₂.fst w₂.fst) = 0 := by linarith
  have hz : ∀ v : Pair E.domain, z.re * inner ℝ w₁.fst v.fst = 0 ∧ z.re * inner ℝ w₂.fst v.fst = 0 := fun v => by
    rcases mul_eq_zero.1 h0 with h | h
    · simp [h]
    · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
      have h1 : w₁.fst = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖w₁.fst‖, sq_nonneg ‖w₂.fst‖]))
      have h2 : w₂.fst = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖w₁.fst‖, sq_nonneg ‖w₂.fst‖]))
      simp [h1, h2]
  exact ⟨m₁, m₂, c₁, c₂, fun v hv => by linarith [s₁ v hv, (hz v).1], fun v hv => by linarith [s₂ v hv, (hz v).2]⟩

end ShearStability.NoNeutral
