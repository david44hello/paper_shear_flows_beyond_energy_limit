-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Couette.Pairs
public import ShearStability.Periods.WaveBasics
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fields with one wavevector in the channel and their normal velocity and normal vorticity
-/

@[expose] public section

namespace ShearStability.Couette

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

variable {C : Domain}

private theorem channel_height (hC : ¬ C.IsPipe) (p : Point) :
    C.height p = |p.2.1| := by
  cases C <;> simp_all [Domain.IsPipe, Domain.height]

private theorem channel_component_isLineTest (hC : ¬ C.IsPipe)
    {k : ℝ × ℝ} {φ : Point → CVec} (hφ : IsWaveField C k φ) (i : Fin 3) :
    IsLineTest (fun y => φ (0, y, 0) i) := by
  constructor
  · have hπ : ContDiff ℝ ∞ (fun p : Point => fun j : Fin 3 => φ p j) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).contDiff.comp
        hφ.smooth
    have hi : ContDiff ℝ ∞ (fun p : Point => φ p i) :=
      (contDiff_pi.mp hπ) i
    exact hi.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  · obtain ⟨ρ, hρ, hz⟩ := hφ.zero_near_walls
    refine ⟨ρ, hρ, ?_⟩
    intro y hy
    have hwall : ρ ≤ C.height (0, y, 0) := by
      rw [channel_height hC]
      exact hy
    have hzero : φ (0, y, 0) = 0 := hz (0, y, 0) hwall
    simpa using congrArg (fun z : CVec => z i) hzero

private theorem lineTest_linearCombination (c d : ℂ) {f g : ℝ → ℂ}
    (hf : IsLineTest f) (hg : IsLineTest g) :
    IsLineTest (fun y => c * f y - d * g y) := by
  constructor
  · exact (contDiff_const.mul hf.smooth).sub (contDiff_const.mul hg.smooth)
  · obtain ⟨ρ, hρ, hfzero⟩ := hf.zero_near_walls
    obtain ⟨σ, hσ, hgzero⟩ := hg.zero_near_walls
    refine ⟨max ρ σ, max_lt_iff.mpr ⟨hρ, hσ⟩, ?_⟩
    intro y hy
    have hfy : f y = 0 := hfzero y ((le_max_left ρ σ).trans hy)
    have hgy : g y = 0 := hgzero y ((le_max_right ρ σ).trans hy)
    simp [hfy, hgy]

private theorem lineTest_deriv {v : ℝ → ℂ} (hv : IsLineTest v) :
    IsLineTest (deriv v) := by
  constructor
  · exact (contDiff_infty_iff_deriv.mp hv.smooth).2
  · obtain ⟨ρ, hρ, hz⟩ := hv.zero_near_walls
    refine ⟨(ρ + 1) / 2, by linarith, ?_⟩
    intro y hy
    have hρy : ρ < |y| := by
      linarith
    have hneigh : ∀ᶠ z : ℝ in 𝓝 y, ρ < |z| :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hρy
    have heq : v =ᶠ[𝓝 y] (fun _ : ℝ => (0 : ℂ)) := by
      filter_upwards [hneigh] with z hz'
      exact hz z hz'.le
    simpa using heq.deriv_eq

private theorem channel_trace_phase (hC : ¬ C.IsPipe) {a b : ℝ}
    {φ : Point → CVec} (hφ : IsWaveField C (a, b) φ) (p : Point) :
    (φ p = phaseOf (a, b) (p.1, p.2.2) • φ (0, p.2.1, 0)) ∧
      (gradientC φ p =
        phaseOf (a, b) (p.1, p.2.2) • gradientC φ (0, p.2.1, 0)) := by
  have hpoint : (0, p.2.1, 0) + (p.1, 0, p.2.2) = p := by
    ext <;> simp
  have h := hφ.seen_eq_channel hC (p.1, p.2.2) (0, p.2.1, 0)
  rw [hpoint] at h
  exact h

private theorem channel_gradient_norm_trace (hC : ¬ C.IsPipe) {a b : ℝ}
    {φ : Point → CVec} (hφ : IsWaveField C (a, b) φ) (p : Point) :
    ‖gradientC φ p‖ ^ 2 = ‖gradientC φ (0, p.2.1, 0)‖ ^ 2 := by
  rw [(channel_trace_phase hC hφ p).2, norm_smul, wave_norm_phaseOf, one_mul]

private noncomputable def streamwiseField (b : ℝ) (v η : ℝ → ℂ)
    (p : Point) : CVec :=
  Complex.exp (Complex.I * (b * p.2.2 : ℝ)) •
    WithLp.toLp 2 ![
      η p.2.1 / (b : ℂ),
      v p.2.1,
      (Complex.I / (b : ℂ)) * deriv v p.2.1
    ]

private theorem streamwiseField_normal_trace (b : ℝ) (v η : ℝ → ℂ) :
    (fun y => streamwiseField b v η (0, y, 0) 1) = v := by
  funext y
  change Complex.exp (Complex.I * ((b * (0 : ℝ) : ℝ) : ℂ)) * v y = v y
  simp

private theorem streamwiseField_vorticity_trace {b : ℝ} (hb : b ≠ 0)
    (v η : ℝ → ℂ) :
    (fun y => (b : ℂ) * streamwiseField b v η (0, y, 0) 0) = η := by
  funext y
  change (b : ℂ) *
    (Complex.exp (Complex.I * ((b * (0 : ℝ) : ℝ) : ℂ)) *
      (η y / (b : ℂ))) = η y
  simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  have hbC : (b : ℂ) ≠ 0 := by
    exact_mod_cast hb
  calc
    (b : ℂ) * (η y / (b : ℂ)) = (η y / (b : ℂ)) * (b : ℂ) :=
      mul_comm _ _
    _ = η y := div_mul_cancel₀ _ hbC

private theorem streamwiseField_wavevector (hC : ¬ C.IsPipe)
    (b : ℝ) (v η : ℝ → ℂ) :
    C.HasWavevector (0, b) (streamwiseField b v η) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h p
    simp [streamwiseField]
  · intro _ h p
    have hexp :
        Complex.exp (Complex.I * (b * (p.2.2 + h) : ℝ)) =
          Complex.exp (Complex.I * (b * h : ℝ)) *
            Complex.exp (Complex.I * (b * p.2.2 : ℝ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [streamwiseField, Prod.fst_add, Prod.snd_add, add_zero]
    rw [hexp, mul_smul]
  · intro hpipe
    exact (hC hpipe).elim

private theorem streamwiseField_smooth (b : ℝ) {v η : ℝ → ℂ}
    (hv : IsLineTest v) (hη : IsLineTest η) :
    ContDiff ℝ ∞ (streamwiseField b v η) := by
  have hy : ContDiff ℝ ∞ (fun p : Point => p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hdv : ContDiff ℝ ∞ (deriv v) :=
    (contDiff_infty_iff_deriv.mp hv.smooth).2
  have hcoords : ContDiff ℝ ∞
      (fun p : Point =>
        (![η p.2.1 / (b : ℂ), v p.2.1,
          (Complex.I / (b : ℂ)) * deriv v p.2.1] : Fin 3 → ℂ)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun p : Point => η p.2.1 / (b : ℂ))
      exact (hη.smooth.comp hy).div_const (b : ℂ)
    · change ContDiff ℝ ∞ (fun p : Point => v p.2.1)
      exact hv.smooth.comp hy
    · change ContDiff ℝ ∞
        (fun p : Point => (Complex.I / (b : ℂ)) * deriv v p.2.1)
      exact contDiff_const.mul (hdv.comp hy)
  have hamp : ContDiff ℝ ∞
      (fun p : Point =>
        WithLp.toLp 2 ![η p.2.1 / (b : ℂ), v p.2.1,
          (Complex.I / (b : ℂ)) * deriv v p.2.1]) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).symm.contDiff.comp
      hcoords
  have hreal : ContDiff ℝ ∞ (fun p : Point => b * p.2.2) :=
    contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  have hcast : ContDiff ℝ ∞
      (fun p : Point => ((b * p.2.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hreal
  have harg : ContDiff ℝ ∞
      (fun p : Point => Complex.I * ((b * p.2.2 : ℝ) : ℂ)) :=
    contDiff_const.mul hcast
  have hphase : ContDiff ℝ ∞
      (fun p : Point => Complex.exp (Complex.I * (b * p.2.2 : ℝ))) :=
    harg.cexp
  exact hphase.smul hamp

private theorem streamwiseField_zero_near_walls (hC : ¬ C.IsPipe)
    (b : ℝ) {v η : ℝ → ℂ} (hv : IsLineTest v) (hη : IsLineTest η) :
    ∃ ρ < 1, ∀ p, ρ ≤ C.height p → streamwiseField b v η p = 0 := by
  obtain ⟨ρ, hρ, hvzero⟩ := hv.zero_near_walls
  obtain ⟨σ, hσ, hηzero⟩ := hη.zero_near_walls
  obtain ⟨τ, hτ, hdzero⟩ := (lineTest_deriv hv).zero_near_walls
  refine ⟨max (max ρ σ) τ,
    max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨hρ, hσ⟩, hτ⟩, ?_⟩
  intro p hp
  rw [channel_height hC] at hp
  have hρp : ρ ≤ |p.2.1| :=
    ((le_max_left ρ σ).trans (le_max_left (max ρ σ) τ)).trans hp
  have hσp : σ ≤ |p.2.1| :=
    ((le_max_right ρ σ).trans (le_max_left (max ρ σ) τ)).trans hp
  have hτp : τ ≤ |p.2.1| :=
    (le_max_right (max ρ σ) τ).trans hp
  have hvp : v p.2.1 = 0 := hvzero p.2.1 hρp
  have hηp : η p.2.1 = 0 := hηzero p.2.1 hσp
  have hdp : deriv v p.2.1 = 0 := hdzero p.2.1 hτp
  have hvec :
      (WithLp.toLp 2 ![η p.2.1 / (b : ℂ), v p.2.1,
        (Complex.I / (b : ℂ)) * deriv v p.2.1] : CVec) = 0 := by
    apply cvec_ext
    · change η p.2.1 / (b : ℂ) = 0
      simp [hηp]
    · change v p.2.1 = 0
      exact hvp
    · change (Complex.I / (b : ℂ)) * deriv v p.2.1 = 0
      simp [hdp]
  unfold streamwiseField
  rw [hvec, smul_zero]

/-- Compute a gradient entry by differentiating along its coordinate line. -/
private theorem gradientC_line_deriv {φ : Point → CVec}
    (hφ : ContDiff ℝ ∞ φ) (p : Point) (j i : Fin 3) :
    gradientC φ p (j, i) =
      deriv (fun t : ℝ => φ (p + t • axis j) i) 0 := by
  have hπ : ContDiff ℝ ∞ (fun q : Point => fun m : Fin 3 => φ q m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).contDiff.comp hφ
  have hi : ContDiff ℝ ∞ (fun q : Point => φ q i) :=
    (contDiff_pi.mp hπ) i
  have hline : HasDerivAt (fun t : ℝ => p + t • axis j) (axis j) 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (axis j)).const_add p
  have houter :
      HasFDerivAt (fun q : Point => φ q i)
        (fderiv ℝ (fun q : Point => φ q i) p)
        (p + (0 : ℝ) • axis j) := by
    simpa only [zero_smul, add_zero] using
      ((hi.differentiable (by simp)) p).hasFDerivAt
  have hchain := houter.comp_hasDerivAt (0 : ℝ) hline
  change fderiv ℝ (fun q : Point => φ q i) p (axis j) =
    deriv (fun t : ℝ => φ (p + t • axis j) i) 0
  simpa only [Function.comp_def] using hchain.deriv.symm

private theorem line_hasDerivAt_shift {f : ℝ → ℂ}
    (hf : Differentiable ℝ f) (x : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t)) (deriv f x) 0 := by
  have ht : HasDerivAt (fun t : ℝ => x + t) 1 0 := by
    simpa only [id_eq] using
      (hasDerivAt_id (0 : ℝ)).const_add x
  have h := (hf (x + (0 : ℝ))).hasDerivAt.scomp (0 : ℝ) ht
  simpa only [Function.comp_def, add_zero, one_smul] using h

private theorem phase_line_hasDerivAt (a : ℝ) :
    HasDerivAt
      (fun t : ℝ => Complex.exp (Complex.I * (a * t : ℝ)))
      (Complex.I * (a : ℂ)) 0 := by
  have hr : HasDerivAt (fun t : ℝ => a * t) a 0 := by
    simpa only [id_eq, mul_one] using
      (hasDerivAt_id (0 : ℝ)).const_mul a
  have hc :
      HasDerivAt (fun t : ℝ => ((a * t : ℝ) : ℂ)) (a : ℂ) 0 := by
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hr
  simpa only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul] using
    (hc.const_mul Complex.I).cexp

private theorem channel_gradient_streamwise {a b : ℝ}
    {φ : Point → CVec} (hφ : IsWaveField C (a, b) φ)
    (p : Point) (i : Fin 3) :
    gradientC φ p (0, i) = Complex.I * (a : ℂ) * φ p i := by
  rw [gradientC_line_deriv hφ.smooth p 0 i]
  have hline :
      (fun t : ℝ => φ (p + t • axis 0) i) =
        (fun t : ℝ =>
          Complex.exp (Complex.I * (a * t : ℝ)) * φ p i) := by
    funext t
    have h := congrArg (fun z : CVec => z i) (hφ.wavevector.1 t p)
    simpa [axis] using h
  rw [hline]
  exact ((phase_line_hasDerivAt a).mul_const (φ p i)).deriv

private theorem channel_gradient_spanwise (hC : ¬ C.IsPipe) {a b : ℝ}
    {φ : Point → CVec} (hφ : IsWaveField C (a, b) φ)
    (p : Point) (i : Fin 3) :
    gradientC φ p (2, i) = Complex.I * (b : ℂ) * φ p i := by
  rw [gradientC_line_deriv hφ.smooth p 2 i]
  have hline :
      (fun t : ℝ => φ (p + t • axis 2) i) =
        (fun t : ℝ =>
          Complex.exp (Complex.I * (b * t : ℝ)) * φ p i) := by
    funext t
    have h := congrArg (fun z : CVec => z i)
      (hφ.wavevector.2.1 hC t p)
    simpa [axis] using h
  rw [hline]
  exact ((phase_line_hasDerivAt b).mul_const (φ p i)).deriv

private theorem channel_gradient_normal_trace (hC : ¬ C.IsPipe) {a b : ℝ}
    {φ : Point → CVec} (hφ : IsWaveField C (a, b) φ)
    (y : ℝ) (i : Fin 3) :
    gradientC φ (0, y, 0) (1, i) =
      deriv (fun t : ℝ => φ (0, t, 0) i) y := by
  rw [gradientC_line_deriv hφ.smooth (0, y, 0) 1 i]
  have hline :
      (fun t : ℝ => φ ((0, y, 0) + t • axis 1) i) =
        (fun t : ℝ => φ (0, y + t, 0) i) := by
    funext t
    simp [axis]
  rw [hline]
  exact (line_hasDerivAt_shift
    ((channel_component_isLineTest hC hφ i).smooth.differentiable (by simp))
    y).deriv

private theorem channel_trace_divergence (hC : ¬ C.IsPipe) {a b : ℝ}
    {φ : Point → CVec} (hφ : IsWaveField C (a, b) φ) (y : ℝ) :
    Complex.I * (a : ℂ) * φ (0, y, 0) 0 +
        deriv (fun t : ℝ => φ (0, t, 0) 1) y +
        Complex.I * (b : ℂ) * φ (0, y, 0) 2 = 0 := by
  have h := hφ.divergence_eq_zero (0, y, 0)
  rw [Fin.sum_univ_three, channel_gradient_streamwise hφ,
    channel_gradient_normal_trace hC hφ,
    channel_gradient_spanwise hC hφ] at h
  exact h

private theorem channel_trace_reconstruction (hC : ¬ C.IsPipe) {a b : ℝ}
    {φ : Point → CVec} (hφ : IsWaveField C (a, b) φ) (y : ℝ) :
    (((a ^ 2 + b ^ 2 : ℝ) : ℂ) * φ (0, y, 0) 0 =
      (b : ℂ) * ((b : ℂ) * φ (0, y, 0) 0 -
        (a : ℂ) * φ (0, y, 0) 2) +
      Complex.I * (a : ℂ) *
        deriv (fun t : ℝ => φ (0, t, 0) 1) y) ∧
    (((a ^ 2 + b ^ 2 : ℝ) : ℂ) * φ (0, y, 0) 2 =
      Complex.I * (b : ℂ) *
        deriv (fun t : ℝ => φ (0, t, 0) 1) y -
      (a : ℂ) * ((b : ℂ) * φ (0, y, 0) 0 -
        (a : ℂ) * φ (0, y, 0) 2)) := by
  have hd := channel_trace_divergence hC hφ y
  have hi := congrArg (fun z : ℂ => Complex.I * z) hd
  simp only [mul_add, ← mul_assoc, Complex.I_mul_I, neg_mul, one_mul,
    mul_zero] at hi
  have hcomb :
      (a : ℂ) * φ (0, y, 0) 0 + (b : ℂ) * φ (0, y, 0) 2 =
        Complex.I * deriv (fun t : ℝ => φ (0, t, 0) 1) y := by
    linear_combination -hi
  constructor
  · push_cast
    calc
      ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * φ (0, y, 0) 0 =
          (b : ℂ) * ((b : ℂ) * φ (0, y, 0) 0 -
            (a : ℂ) * φ (0, y, 0) 2) +
          (a : ℂ) * ((a : ℂ) * φ (0, y, 0) 0 +
            (b : ℂ) * φ (0, y, 0) 2) := by ring
      _ = _ := by
        rw [hcomb]
        ring
  · push_cast
    calc
      ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * φ (0, y, 0) 2 =
          (b : ℂ) * ((a : ℂ) * φ (0, y, 0) 0 +
            (b : ℂ) * φ (0, y, 0) 2) -
          (a : ℂ) * ((b : ℂ) * φ (0, y, 0) 0 -
            (a : ℂ) * φ (0, y, 0) 2) := by ring
      _ = _ := by
        rw [hcomb]
        ring

private theorem channel_trace_production (hC : ¬ C.IsPipe) {a b : ℝ}
    {φ : Point → CVec} (hφ : IsWaveField C (a, b) φ) (y : ℝ) :
    ((Complex.I * (a : ℂ) *
        deriv (fun t : ℝ => φ (0, t, 0) 1) y +
      (b : ℂ) * ((b : ℂ) * φ (0, y, 0) 0 -
        (a : ℂ) * φ (0, y, 0) 2)) *
      conj (φ (0, y, 0) 1)).re =
    (a ^ 2 + b ^ 2) *
      (φ (0, y, 0) 0 * conj (φ (0, y, 0) 1)).re := by
  have h := (channel_trace_reconstruction hC hφ y).1
  have heq :
      Complex.I * (a : ℂ) *
          deriv (fun t : ℝ => φ (0, t, 0) 1) y +
        (b : ℂ) * ((b : ℂ) * φ (0, y, 0) 0 -
          (a : ℂ) * φ (0, y, 0) 2) =
      ((a ^ 2 + b ^ 2 : ℝ) : ℂ) * φ (0, y, 0) 0 := by
    linear_combination -h
  rw [heq, mul_assoc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private theorem streamwiseField_divergence {b : ℝ}
    (hb : b ≠ 0) {v η : ℝ → ℂ} (hv : IsLineTest v) (hη : IsLineTest η) :
    ∀ p, ∑ j, gradientC (streamwiseField b v η) p (j, j) = 0 := by
  intro p
  let e : ℂ := Complex.exp (Complex.I * (b * p.2.2 : ℝ))
  have hsmooth : ContDiff ℝ ∞ (streamwiseField b v η) :=
    streamwiseField_smooth b hv hη
  have hbC : (b : ℂ) ≠ 0 := by
    exact_mod_cast hb
  have hcancel :
      (Complex.I * (b : ℂ)) * (Complex.I / (b : ℂ)) = -1 := by
    calc
      (Complex.I * (b : ℂ)) * (Complex.I / (b : ℂ)) =
          (Complex.I * Complex.I) * ((b : ℂ) / (b : ℂ)) := by
        ring
      _ = -1 := by
        simp [hbC]
  have hd0 : gradientC (streamwiseField b v η) p (0, 0) = 0 := by
    rw [gradientC_line_deriv hsmooth p 0 0]
    have hline :
        (fun t : ℝ => streamwiseField b v η (p + t • axis 0) 0) =
          (fun _ : ℝ => e * (η p.2.1 / (b : ℂ))) := by
      funext t
      simp [streamwiseField, axis, e]
    rw [hline]
    simp
  have hd1 :
      gradientC (streamwiseField b v η) p (1, 1) =
        e * deriv v p.2.1 := by
    rw [gradientC_line_deriv hsmooth p 1 1]
    have hline :
        (fun t : ℝ => streamwiseField b v η (p + t • axis 1) 1) =
          (fun t : ℝ => e * v (p.2.1 + t)) := by
      funext t
      simp [streamwiseField, axis, e]
    rw [hline]
    exact
      ((line_hasDerivAt_shift
        (hv.smooth.differentiable (by simp)) p.2.1).const_mul e).deriv
  have hd2 :
      gradientC (streamwiseField b v η) p (2, 2) =
        -(e * deriv v p.2.1) := by
    rw [gradientC_line_deriv hsmooth p 2 2]
    have hline :
        (fun t : ℝ => streamwiseField b v η (p + t • axis 2) 2) =
          (fun t : ℝ =>
            Complex.exp (Complex.I * (b * (p.2.2 + t) : ℝ)) *
              ((Complex.I / (b : ℂ)) * deriv v p.2.1)) := by
      funext t
      simp [streamwiseField, axis]
    rw [hline]
    have ht : HasDerivAt (fun t : ℝ => p.2.2 + t) 1 0 := by
      simpa only [id_eq] using
        (hasDerivAt_id (0 : ℝ)).const_add p.2.2
    have hreal :
        HasDerivAt (fun t : ℝ => b * (p.2.2 + t)) b 0 := by
      simpa only [mul_one] using ht.const_mul b
    have hcomplex :
        HasDerivAt
          (fun t : ℝ => ((b * (p.2.2 + t) : ℝ) : ℂ))
          (b : ℂ) 0 := by
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hreal
    have hphase := (hcomplex.const_mul Complex.I).cexp
    calc
      deriv
          (fun t : ℝ =>
            Complex.exp (Complex.I * (b * (p.2.2 + t) : ℝ)) *
              ((Complex.I / (b : ℂ)) * deriv v p.2.1)) 0 =
          (e * (Complex.I * (b : ℂ))) *
            ((Complex.I / (b : ℂ)) * deriv v p.2.1) := by
        simpa only [add_zero, e] using
          (hphase.mul_const
            ((Complex.I / (b : ℂ)) * deriv v p.2.1)).deriv
      _ = e * ((Complex.I * (b : ℂ)) * (Complex.I / (b : ℂ))) *
          deriv v p.2.1 := by
        ring
      _ = -(e * deriv v p.2.1) := by
        rw [hcancel]
        ring
  rw [Fin.sum_univ_three, hd0, hd1, hd2]
  ring

/-- The remaining analytic properties of the explicit reconstructed field. -/
private theorem streamwiseField_analytic (hC : ¬ C.IsPipe) {b : ℝ}
    (hb : b ≠ 0) {v η : ℝ → ℂ} (hv : IsLineTest v) (hη : IsLineTest η) :
    ContDiff ℝ ∞ (streamwiseField b v η) ∧
      (∀ p, ∑ j, gradientC (streamwiseField b v η) p (j, j) = 0) ∧
      (∃ ρ < 1, ∀ p, ρ ≤ C.height p → streamwiseField b v η p = 0) := by
  exact ⟨streamwiseField_smooth b hv hη,
    streamwiseField_divergence hb hv hη,
    streamwiseField_zero_near_walls hC b hv hη⟩

private theorem wavevector_norm_identity (a b : ℝ) (u w : ℂ) :
    (a ^ 2 + b ^ 2) * (‖u‖ ^ 2 + ‖w‖ ^ 2) =
      ‖(a : ℂ) * u + (b : ℂ) * w‖ ^ 2 +
        ‖(b : ℂ) * u - (a : ℂ) * w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    mul_zero, add_zero, sub_zero]
  ring

private theorem norm_I_real_mul_sq (a : ℝ) (z : ℂ) :
    ‖Complex.I * (a : ℂ) * z‖ ^ 2 = a ^ 2 * ‖z‖ ^ 2 := by
  simp [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem channel_trace_combination (hC : ¬ C.IsPipe) {a b : ℝ}
    {φ : Point → CVec} (hφ : IsWaveField C (a, b) φ) (y : ℝ) :
    (a : ℂ) * φ (0, y, 0) 0 + (b : ℂ) * φ (0, y, 0) 2 =
      Complex.I * deriv (fun t : ℝ => φ (0, t, 0) 1) y := by
  have hd := channel_trace_divergence hC hφ y
  have hi := congrArg (fun z : ℂ => Complex.I * z) hd
  simp only [mul_add, ← mul_assoc, Complex.I_mul_I, neg_mul, one_mul,
    mul_zero] at hi
  linear_combination -hi

private theorem channel_trace_tangential_norms (hC : ¬ C.IsPipe) {a b : ℝ}
    {φ : Point → CVec} (hφ : IsWaveField C (a, b) φ) (y : ℝ) :
    ((a ^ 2 + b ^ 2) *
        (‖φ (0, y, 0) 0‖ ^ 2 + ‖φ (0, y, 0) 2‖ ^ 2) =
      ‖deriv (fun t : ℝ => φ (0, t, 0) 1) y‖ ^ 2 +
        ‖(b : ℂ) * φ (0, y, 0) 0 - (a : ℂ) * φ (0, y, 0) 2‖ ^ 2) ∧
    ((a ^ 2 + b ^ 2) *
        (‖deriv (fun t : ℝ => φ (0, t, 0) 0) y‖ ^ 2 +
          ‖deriv (fun t : ℝ => φ (0, t, 0) 2) y‖ ^ 2) =
      ‖deriv (deriv (fun t : ℝ => φ (0, t, 0) 1)) y‖ ^ 2 +
        ‖deriv (fun t : ℝ =>
          (b : ℂ) * φ (0, t, 0) 0 - (a : ℂ) * φ (0, t, 0) 2) y‖ ^ 2) := by
  let f : Fin 3 → ℝ → ℂ := fun i t => φ (0, t, 0) i
  let η : ℝ → ℂ := fun t => (b : ℂ) * f 0 t - (a : ℂ) * f 2 t
  have hf (i : Fin 3) : IsLineTest (f i) :=
    channel_component_isLineTest hC hφ i
  have hrel (t : ℝ) :
      (a : ℂ) * f 0 t + (b : ℂ) * f 2 t =
        Complex.I * deriv (f 1) t :=
    channel_trace_combination hC hφ t
  have hdf (i : Fin 3) : HasDerivAt (f i) (deriv (f i) y) y :=
    (((hf i).smooth.differentiable (by simp)) y).hasDerivAt
  have hdn :
      HasDerivAt (deriv (f 1)) (deriv (deriv (f 1)) y) y :=
    (((lineTest_deriv (hf 1)).smooth.differentiable (by simp)) y).hasDerivAt
  have hdrel :
      (a : ℂ) * deriv (f 0) y + (b : ℂ) * deriv (f 2) y =
        Complex.I * deriv (deriv (f 1)) y := by
    have hl := ((hdf 0).const_mul (a : ℂ)).add
      ((hdf 2).const_mul (b : ℂ))
    have hr := hdn.const_mul Complex.I
    have heq :
        (fun t : ℝ => (a : ℂ) * f 0 t + (b : ℂ) * f 2 t) =
          (fun t : ℝ => Complex.I * deriv (f 1) t) :=
      funext hrel
    change HasDerivAt
      (fun t : ℝ => (a : ℂ) * f 0 t + (b : ℂ) * f 2 t)
      ((a : ℂ) * deriv (f 0) y + (b : ℂ) * deriv (f 2) y) y at hl
    rw [heq] at hl
    exact hl.unique hr
  have hdη :
      deriv η y =
        (b : ℂ) * deriv (f 0) y - (a : ℂ) * deriv (f 2) y := by
    exact (((hdf 0).const_mul (b : ℂ)).sub
      ((hdf 2).const_mul (a : ℂ))).deriv
  change
    ((a ^ 2 + b ^ 2) * (‖f 0 y‖ ^ 2 + ‖f 2 y‖ ^ 2) =
      ‖deriv (f 1) y‖ ^ 2 + ‖η y‖ ^ 2) ∧
    ((a ^ 2 + b ^ 2) *
        (‖deriv (f 0) y‖ ^ 2 + ‖deriv (f 2) y‖ ^ 2) =
      ‖deriv (deriv (f 1)) y‖ ^ 2 + ‖deriv η y‖ ^ 2)
  constructor
  · calc
      (a ^ 2 + b ^ 2) * (‖f 0 y‖ ^ 2 + ‖f 2 y‖ ^ 2) =
          ‖(a : ℂ) * f 0 y + (b : ℂ) * f 2 y‖ ^ 2 + ‖η y‖ ^ 2 :=
        wavevector_norm_identity a b (f 0 y) (f 2 y)
      _ = _ := by
        rw [hrel y, norm_mul]
        simp only [Complex.norm_I, one_mul]
  · calc
      (a ^ 2 + b ^ 2) *
          (‖deriv (f 0) y‖ ^ 2 + ‖deriv (f 2) y‖ ^ 2) =
          ‖(a : ℂ) * deriv (f 0) y + (b : ℂ) * deriv (f 2) y‖ ^ 2 +
            ‖(b : ℂ) * deriv (f 0) y - (a : ℂ) * deriv (f 2) y‖ ^ 2 :=
        wavevector_norm_identity a b (deriv (f 0) y) (deriv (f 2) y)
      _ = _ := by
        rw [hdrel, ← hdη, norm_mul]
        simp only [Complex.norm_I, one_mul]

private theorem channel_trace_dissipation (hC : ¬ C.IsPipe) {a b : ℝ}
    {φ : Point → CVec} (hφ : IsWaveField C (a, b) φ) (y : ℝ) :
    (a ^ 2 + b ^ 2) * ‖gradientC φ (0, y, 0)‖ ^ 2 =
      ‖deriv (deriv (fun t : ℝ => φ (0, t, 0) 1)) y‖ ^ 2 +
        2 * (a ^ 2 + b ^ 2) *
          ‖deriv (fun t : ℝ => φ (0, t, 0) 1) y‖ ^ 2 +
        (a ^ 2 + b ^ 2) ^ 2 * ‖φ (0, y, 0) 1‖ ^ 2 +
        ‖deriv (fun t : ℝ =>
          (b : ℂ) * φ (0, t, 0) 0 - (a : ℂ) * φ (0, t, 0) 2) y‖ ^ 2 +
        (a ^ 2 + b ^ 2) *
          ‖(b : ℂ) * φ (0, y, 0) 0 - (a : ℂ) * φ (0, y, 0) 2‖ ^ 2 := by
  let f : Fin 3 → ℝ → ℂ := fun i t => φ (0, t, 0) i
  let η : ℝ → ℂ := fun t => (b : ℂ) * f 0 t - (a : ℂ) * f 2 t
  let s : ℝ := a ^ 2 + b ^ 2
  have hgrad :
      ‖gradientC φ (0, y, 0)‖ ^ 2 =
        s * (‖f 0 y‖ ^ 2 + ‖f 1 y‖ ^ 2 + ‖f 2 y‖ ^ 2) +
          (‖deriv (f 0) y‖ ^ 2 + ‖deriv (f 1) y‖ ^ 2 +
            ‖deriv (f 2) y‖ ^ 2) := by
    dsimp only [f, s]
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, channel_gradient_streamwise hφ,
      channel_gradient_normal_trace hC hφ, channel_gradient_spanwise hC hφ,
      norm_I_real_mul_sq]
    ring
  have hnorm := channel_trace_tangential_norms hC hφ y
  change
    (s * (‖f 0 y‖ ^ 2 + ‖f 2 y‖ ^ 2) =
      ‖deriv (f 1) y‖ ^ 2 + ‖η y‖ ^ 2) ∧
    (s * (‖deriv (f 0) y‖ ^ 2 + ‖deriv (f 2) y‖ ^ 2) =
      ‖deriv (deriv (f 1)) y‖ ^ 2 + ‖deriv η y‖ ^ 2) at hnorm
  change
    s * ‖gradientC φ (0, y, 0)‖ ^ 2 =
      ‖deriv (deriv (f 1)) y‖ ^ 2 +
        2 * s * ‖deriv (f 1) y‖ ^ 2 +
        s ^ 2 * ‖f 1 y‖ ^ 2 + ‖deriv η y‖ ^ 2 + s * ‖η y‖ ^ 2
  calc
    s * ‖gradientC φ (0, y, 0)‖ ^ 2 =
        s * (‖deriv (f 0) y‖ ^ 2 + ‖deriv (f 2) y‖ ^ 2) +
          s * (s * (‖f 0 y‖ ^ 2 + ‖f 2 y‖ ^ 2)) +
          s * ‖deriv (f 1) y‖ ^ 2 + s ^ 2 * ‖f 1 y‖ ^ 2 := by
      rw [hgrad]
      ring
    _ = _ := by
      rw [hnorm.1, hnorm.2]
      ring

private theorem channel_production_trace (hC : ¬ C.IsPipe) {a b : ℝ}
    {φ : Point → CVec} (hφ : IsWaveField C (a, b) φ) (p : Point) :
    (φ p 0 * conj (φ p 1)).re =
      (φ (0, p.2.1, 0) 0 * conj (φ (0, p.2.1, 0) 1)).re := by
  let e : ℂ := phaseOf (a, b) (p.1, p.2.2)
  have he : e * conj e = 1 := by
    dsimp only [e]
    rw [Complex.mul_conj', wave_norm_phaseOf]
    norm_num
  rw [(channel_trace_phase hC hφ p).1]
  change
    ((e * φ (0, p.2.1, 0) 0) *
      conj (e * φ (0, p.2.1, 0) 1)).re =
      (φ (0, p.2.1, 0) 0 * conj (φ (0, p.2.1, 0) 1)).re
  rw [map_mul]
  calc
    ((e * φ (0, p.2.1, 0) 0) *
        (conj e * conj (φ (0, p.2.1, 0) 1))).re =
        ((e * conj e) *
          (φ (0, p.2.1, 0) 0 * conj (φ (0, p.2.1, 0) 1))).re := by
      congr 1
      ring
    _ = _ := by
      rw [he, one_mul]

/-- Integrating a function of the normal coordinate over a channel unit cell. -/
private theorem channel_integral_y (hC : ¬ C.IsPipe) (g : ℝ → ℝ) :
    (∫ p in C.unitCell, g p.2.1) = ∫ y in (-1 : ℝ)..1, g y := by
  have hcell :
      C.unitCell =
        Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    ext p
    simp [Domain.unitCell, channel_height hC, hC, abs_lt]
  have houter :
      (∫ p : Point in
          Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        g p.2.1) =
        (∫ x : ℝ in Ioo 0 1, (1 : ℝ)) *
          (∫ q : ℝ × ℝ in Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, g q.1) := by
    rw [Measure.volume_eq_prod]
    simpa only [one_mul] using
      (setIntegral_prod_mul (μ := volume) (ν := volume)
        (fun _ : ℝ => (1 : ℝ)) (fun q : ℝ × ℝ => g q.1)
        (Ioo (0 : ℝ) 1) (Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
  have hinner :
      (∫ q : ℝ × ℝ in Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, g q.1) =
        (∫ y in Ioo (-1 : ℝ) 1, g y) *
          (∫ z : ℝ in Ioo 0 1, (1 : ℝ)) := by
    rw [Measure.volume_eq_prod]
    simpa only [mul_one] using
      (setIntegral_prod_mul (μ := volume) (ν := volume)
        g (fun _ : ℝ => (1 : ℝ)) (Ioo (-1 : ℝ) 1) (Ioo (0 : ℝ) 1))
  have hunit : (∫ x : ℝ in Ioo 0 1, (1 : ℝ)) = 1 := by
    simp
  rw [hcell, houter, hinner, hunit, one_mul, mul_one]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hne : ∀ᵐ y : ℝ ∂volume, y ≠ (1 : ℝ) := by
    rw [ae_iff]
    simp
  have hsets :
      (Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc (-1 : ℝ) 1 := by
    filter_upwards [hne] with y hy
    apply propext
    change (-1 < y ∧ y < 1) ↔ (-1 < y ∧ y ≤ 1)
    constructor
    · intro h
      exact ⟨h.1, h.2.le⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨hlo, ?_⟩
      rcases lt_or_eq_of_le hhi with hlt | heq
      · exact hlt
      · exact (hy heq).elim
  rw [Measure.restrict_congr_set hsets]

private theorem lineTest_sq_intervalIntegrable {f : ℝ → ℂ}
    (hf : IsLineTest f) :
    IntervalIntegrable (fun y : ℝ => ‖f y‖ ^ 2) volume (-1) 1 := by
  exact (hf.smooth.continuous.norm.pow 2).intervalIntegrable _ _

/-- The integral calculation, with the vorticity amplitude specified explicitly. -/
private theorem channel_pair_integrals (hC : ¬ C.IsPipe) {a b : ℝ}
    (h0 : a ^ 2 + b ^ 2 ≠ 0) {φ : Point → CVec}
    (hφ : IsWaveField C (a, b) φ) :
    ((a ^ 2 + b ^ 2) * ∫ p in C.unitCell, ‖gradientC φ p‖ ^ 2 =
      pairDiss (a ^ 2 + b ^ 2) (fun y => φ (0, y, 0) 1)
        (fun y => (b : ℂ) * φ (0, y, 0) 0 - (a : ℂ) * φ (0, y, 0) 2)) ∧
    ((a ^ 2 + b ^ 2) * ∫ p in C.unitCell, (φ p 0 * conj (φ p 1)).re =
      pairProd a b (fun y => φ (0, y, 0) 1)
        (fun y => (b : ℂ) * φ (0, y, 0) 0 - (a : ℂ) * φ (0, y, 0) 2)) := by
  let s : ℝ := a ^ 2 + b ^ 2
  let v : ℝ → ℂ := fun y => φ (0, y, 0) 1
  let η : ℝ → ℂ :=
    fun y => (b : ℂ) * φ (0, y, 0) 0 - (a : ℂ) * φ (0, y, 0) 2
  have hv : IsLineTest v := channel_component_isLineTest hC hφ 1
  have hη : IsLineTest η :=
    lineTest_linearCombination (b : ℂ) (a : ℂ)
      (channel_component_isLineTest hC hφ 0)
      (channel_component_isLineTest hC hφ 2)
  have hdred :
      (∫ p in C.unitCell, ‖gradientC φ p‖ ^ 2) =
        ∫ y in (-1 : ℝ)..1, ‖gradientC φ (0, y, 0)‖ ^ 2 := by
    calc
      (∫ p in C.unitCell, ‖gradientC φ p‖ ^ 2) =
          ∫ p in C.unitCell, ‖gradientC φ (0, p.2.1, 0)‖ ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun p => channel_gradient_norm_trace hC hφ p)
      _ = _ := channel_integral_y hC
        (fun y : ℝ => ‖gradientC φ (0, y, 0)‖ ^ 2)
  have hpred :
      (∫ p in C.unitCell, (φ p 0 * conj (φ p 1)).re) =
        ∫ y in (-1 : ℝ)..1, (φ (0, y, 0) 0 * conj (φ (0, y, 0) 1)).re := by
    calc
      (∫ p in C.unitCell, (φ p 0 * conj (φ p 1)).re) =
          ∫ p in C.unitCell,
            (φ (0, p.2.1, 0) 0 * conj (φ (0, p.2.1, 0) 1)).re := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun p => channel_production_trace hC hφ p)
      _ = _ := channel_integral_y hC
        (fun y : ℝ => (φ (0, y, 0) 0 * conj (φ (0, y, 0) 1)).re)
  change
    (s * ∫ p in C.unitCell, ‖gradientC φ p‖ ^ 2 = pairDiss s v η) ∧
    (s * ∫ p in C.unitCell, (φ p 0 * conj (φ p 1)).re = pairProd a b v η)
  constructor
  · have hi₀ :=
      lineTest_sq_intervalIntegrable (lineTest_deriv (lineTest_deriv hv))
    have hi₁ :=
      (lineTest_sq_intervalIntegrable (lineTest_deriv hv)).const_mul (2 * s)
    have hi₂ :=
      (lineTest_sq_intervalIntegrable hv).const_mul (s ^ 2)
    have hi₃ :=
      lineTest_sq_intervalIntegrable (lineTest_deriv hη)
    have hi₄ :=
      (lineTest_sq_intervalIntegrable hη).const_mul s
    calc
      s * (∫ p in C.unitCell, ‖gradientC φ p‖ ^ 2) =
          ∫ y in (-1 : ℝ)..1, s * ‖gradientC φ (0, y, 0)‖ ^ 2 := by
        rw [hdred, intervalIntegral.integral_const_mul]
      _ = ∫ y in (-1 : ℝ)..1,
          ‖deriv (deriv v) y‖ ^ 2 + 2 * s * ‖deriv v y‖ ^ 2 +
            s ^ 2 * ‖v y‖ ^ 2 + ‖deriv η y‖ ^ 2 + s * ‖η y‖ ^ 2 := by
        apply intervalIntegral.integral_congr
        intro y hy
        exact channel_trace_dissipation hC hφ y
      _ = pairDiss s v η := by
        unfold pairDiss sqNorm
        rw [intervalIntegral.integral_add (((hi₀.add hi₁).add hi₂).add hi₃) hi₄,
          intervalIntegral.integral_add ((hi₀.add hi₁).add hi₂) hi₃,
          intervalIntegral.integral_add (hi₀.add hi₁) hi₂,
          intervalIntegral.integral_add hi₀ hi₁]
        simp only [intervalIntegral.integral_const_mul]
  · calc
      s * (∫ p in C.unitCell, (φ p 0 * conj (φ p 1)).re) =
          ∫ y in (-1 : ℝ)..1,
            s * (φ (0, y, 0) 0 * conj (φ (0, y, 0) 1)).re := by
        rw [hpred, intervalIntegral.integral_const_mul]
      _ = pairProd a b v η := by
        unfold pairProd
        apply intervalIntegral.integral_congr
        intro y hy
        exact (channel_trace_production hC hφ y).symm

/-- A field with the wavevector `(a, b)` gives a pair: the normal velocity and the amplitude of the normal vorticity. -/
theorem exists_pair (hC : ¬ C.IsPipe) {a b : ℝ} (h0 : a ^ 2 + b ^ 2 ≠ 0) {φ : Point → CVec} (hφ : IsWaveField C (a, b) φ) :
    IsLineTest (fun y => φ (0, y, 0) 1) ∧ ∃ η, IsLineTest η ∧
      (a ^ 2 + b ^ 2) * ∫ p in C.unitCell, ‖gradientC φ p‖ ^ 2 = pairDiss (a ^ 2 + b ^ 2) (fun y => φ (0, y, 0) 1) η ∧
      (a ^ 2 + b ^ 2) * ∫ p in C.unitCell, (φ p 0 * conj (φ p 1)).re = pairProd a b (fun y => φ (0, y, 0) 1) η := by
  refine ⟨channel_component_isLineTest hC hφ 1,
    (fun y => (b : ℂ) * φ (0, y, 0) 0 - (a : ℂ) * φ (0, y, 0) 2),
    ?_, ?_⟩
  · exact lineTest_linearCombination (b : ℂ) (a : ℂ)
      (channel_component_isLineTest hC hφ 0)
      (channel_component_isLineTest hC hφ 2)
  · exact channel_pair_integrals hC h0 hφ

/-- Every pair comes from a field that does not depend on `x`. -/
theorem exists_waveField (hC : ¬ C.IsPipe) {b : ℝ} (hb : b ≠ 0) {v η : ℝ → ℂ} (hv : IsLineTest v) (hη : IsLineTest η) :
    ∃ φ, IsWaveField C (0, b) φ ∧ b ^ 2 * ∫ p in C.unitCell, ‖gradientC φ p‖ ^ 2 = pairDiss (b ^ 2) v η ∧
      b ^ 2 * ∫ p in C.unitCell, (φ p 0 * conj (φ p 1)).re = pairProd 0 b v η := by
  obtain ⟨hsmooth, hdiv, hwalls⟩ := streamwiseField_analytic hC hb hv hη
  have hfield : IsWaveField C (0, b) (streamwiseField b v η) :=
    ⟨hsmooth, streamwiseField_wavevector hC b v η, hdiv, hwalls⟩
  refine ⟨streamwiseField b v η, hfield, ?_⟩
  have hzero : (0 : ℝ) ^ 2 + b ^ 2 ≠ 0 := by
    simpa using (pow_ne_zero 2 hb)
  have h := channel_pair_integrals hC hzero hfield
  have hs : (0 : ℝ) ^ 2 + b ^ 2 = b ^ 2 := by
    ring
  simp only [hs, Complex.ofReal_zero, zero_mul, sub_zero] at h
  rw [streamwiseField_normal_trace b v η,
    streamwiseField_vorticity_trace hb v η] at h
  exact h

/-- The production with a weight that depends on the height. -/
private theorem channel_pair_weight (hC : ¬ C.IsPipe) {a b : ℝ} {φ : Point → CVec} (hφ : IsWaveField C (a, b) φ) (g : ℝ → ℝ) :
    (a ^ 2 + b ^ 2) * ∫ p in C.unitCell, g p.2.1 * (φ p 0 * conj (φ p 1)).re = ∫ y in (-1 : ℝ)..1, g y * ((Complex.I * (a : ℂ) *
      deriv (fun t : ℝ => φ (0, t, 0) 1) y + (b : ℂ) * ((b : ℂ) * φ (0, y, 0) 0 - (a : ℂ) * φ (0, y, 0) 2)) * conj (φ (0, y, 0) 1)).re := by
  have h1 : ∫ p in C.unitCell, g p.2.1 * (φ p 0 * conj (φ p 1)).re = ∫ y in (-1 : ℝ)..1, g y * (φ (0, y, 0) 0 * conj (φ (0, y, 0) 1)).re := by
    refine (integral_congr_ae (Eventually.of_forall fun p => ?_)).trans (channel_integral_y hC fun y => g y * (φ (0, y, 0) 0 * conj (φ (0, y, 0) 1)).re)
    exact congrArg (g p.2.1 * ·) (channel_production_trace hC hφ p)
  rw [h1, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [channel_trace_production hC hφ y]
  ring

/-- As `exists_pair`, for the production of any profile. -/
theorem exists_pair_weight (hC : ¬ C.IsPipe) {a b : ℝ} (h0 : a ^ 2 + b ^ 2 ≠ 0) {φ : Point → CVec} (hφ : IsWaveField C (a, b) φ) :
    IsLineTest (fun y => φ (0, y, 0) 1) ∧ ∃ η, IsLineTest η ∧
      (a ^ 2 + b ^ 2) * ∫ p in C.unitCell, ‖gradientC φ p‖ ^ 2 = pairDiss (a ^ 2 + b ^ 2) (fun y => φ (0, y, 0) 1) η ∧
      ∀ g : ℝ → ℝ, (a ^ 2 + b ^ 2) * ∫ p in C.unitCell, g p.2.1 * (φ p 0 * conj (φ p 1)).re =
        ∫ y in (-1 : ℝ)..1, g y * ((Complex.I * a * deriv (fun y => φ (0, y, 0) 1) y + b * η y) * conj (φ (0, y, 0) 1)).re :=
  ⟨channel_component_isLineTest hC hφ 1, fun y => (b : ℂ) * φ (0, y, 0) 0 - (a : ℂ) * φ (0, y, 0) 2,
    lineTest_linearCombination (b : ℂ) (a : ℂ) (channel_component_isLineTest hC hφ 0) (channel_component_isLineTest hC hφ 2), (channel_pair_integrals hC h0 hφ).1,
    channel_pair_weight hC hφ⟩

/-- As `exists_waveField`, for the production of any profile. -/
theorem exists_waveField_weight (hC : ¬ C.IsPipe) {b : ℝ} (hb : b ≠ 0) {v η : ℝ → ℂ} (hv : IsLineTest v) (hη : IsLineTest η) :
    ∃ φ, IsWaveField C (0, b) φ ∧ (∀ y, φ (0, y, 0) 1 = v y) ∧ b ^ 2 * ∫ p in C.unitCell, ‖gradientC φ p‖ ^ 2 = pairDiss (b ^ 2) v η ∧
      ∀ g : ℝ → ℝ, b ^ 2 * ∫ p in C.unitCell, g p.2.1 * (φ p 0 * conj (φ p 1)).re = ∫ y in (-1 : ℝ)..1, g y * (b * η y * conj (v y)).re := by
  obtain ⟨hsmooth, hdiv, hwalls⟩ := streamwiseField_analytic hC hb hv hη
  have hfield : IsWaveField C (0, b) (streamwiseField b v η) := ⟨hsmooth, streamwiseField_wavevector hC b v η, hdiv, hwalls⟩
  have hzero : (0 : ℝ) ^ 2 + b ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 hb
  have hs : (0 : ℝ) ^ 2 + b ^ 2 = b ^ 2 := by ring
  have h := (channel_pair_integrals hC hzero hfield).1
  simp only [hs, Complex.ofReal_zero, zero_mul, sub_zero] at h
  have hv' := streamwiseField_normal_trace b v η
  have hη' := streamwiseField_vorticity_trace hb v η
  rw [hv', hη'] at h
  refine ⟨streamwiseField b v η, hfield, fun y => congrFun hv' y, h, fun g => ?_⟩
  have h2 := channel_pair_weight hC hfield g
  simp only [hs, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, zero_add] at h2
  rw [h2]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have e1 : streamwiseField b v η (0, y, 0) 1 = v y := congrFun hv' y
  have e2 : (b : ℂ) * streamwiseField b v η (0, y, 0) 0 = η y := congrFun hη' y
  simp only [e1, e2]

end ShearStability.Couette
