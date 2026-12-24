-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.PipePolar
public import ShearStability.Periods.BoxAverage
public import ShearStability.Periods.CutWave

/-!
# Cutting off a mean flow without net flux
-/

@[expose] public section

namespace ShearStability.CutMean

open MeasureTheory Set Filter Topology ShearStability.CutWave
open scoped ContDiff ENNReal ComplexConjugate

variable {C : Domain} {g : Point → CVec}

theorem phaseOf_zero (h : ℝ × ℝ) : phaseOf 0 h = 1 := by simp [phaseOf]

/-- The velocity along the stream. -/
theorem contDiff_stream (hg : IsWaveField C 0 g) : ContDiff ℝ ∞ fun p => g p 0 := (contDiff_piLp 2).1 hg.smooth 0

theorem stream_shift (hg : IsWaveField C 0 g) (p : Point) : g p 0 = g (0, p.2.1, p.2.2) 0 := by
  have h := hg.wavevector.1 p.1 (0, p.2.1, p.2.2)
  have e : ((0, p.2.1, p.2.2) + (p.1, 0, 0) : Point) = p := by ext <;> simp
  rw [e] at h
  simpa using congrArg (fun f : CVec => f 0) h

/-! ## The channel -/

/-- A primitive of a smooth function is smooth. -/
theorem contDiff_primitive {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (a : ℝ) : ContDiff ℝ ∞ fun y => ∫ s in a..y, f s := by
  have hd : ∀ y, HasDerivAt (fun y => ∫ s in a..y, f s) (f y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _) (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  refine contDiff_infty_iff_deriv.2 ⟨fun y => (hd y).differentiableAt, ?_⟩
  have e : deriv (fun y => ∫ s in a..y, f s) = f := funext fun y => (hd y).deriv
  rwa [e]

theorem integral_unitCell_channel (hC : ¬ C.IsPipe) (hg : IsWaveField C 0 g) :
    ∫ p in C.unitCell, g p 0 = ∫ y in (-1 : ℝ)..1, g (0, y, 0) 0 := by
  have hcell : C.unitCell = Ioo (0 : ℝ) 1 ×ˢ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    ext p
    cases C <;> first
      | exact absurd trivial hC
      | simp [Domain.unitCell, Domain.height, Domain.IsPipe, abs_lt, and_assoc]
  have hprof : ∀ p, g p 0 = 1 * (g (0, p.2.1, 0) 0 * 1) := fun p => by
    have h := hg.wavevector.2.1 hC p.2.2 (0, p.2.1, 0)
    have e : ((0, p.2.1, 0) + (0, 0, p.2.2) : Point) = (0, p.2.1, p.2.2) := by ext <;> simp
    rw [e] at h
    rw [stream_shift hg p, one_mul, mul_one]
    simpa using congrArg (fun f : CVec => f 0) h
  have hone : (∫ x : ℝ in Ioo 0 1, (1 : ℂ)) = 1 := by simp
  rw [hcell, setIntegral_congr_fun (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)) fun p _ => hprof p, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun _ : ℝ => (1 : ℂ)) (fun q : ℝ × ℝ => g (0, q.1, 0) 0 * 1), hone, one_mul, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun y : ℝ => g (0, y, 0) 0) (fun _ : ℝ => (1 : ℂ)), hone, mul_one, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]

theorem exists_local_channel_mean (hC : ¬ C.IsPipe) (hg : IsWaveField C 0 g) (h₁ : ∀ p, g p 1 = 0 ∧ g p 2 = 0)
    (hflux : ∫ p in C.unitCell, g p 0 = 0) : ∃ φ, IsLocalTest C 1 φ ∧ average C 0 φ = g := by
  obtain ⟨ζ, hζ⟩ := exists_cut
  have s := hζ.smooth
  have s' := hζ.smooth_deriv
  have hvol : C.turnVol = 1 := by cases C <;> first | exact absurd trivial hC | rfl
  let γ : ℝ → ℂ := fun y => g (0, y, 0) 0
  have hγ : ContDiff ℝ ∞ γ := (contDiff_stream hg).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have hprof : ∀ p, g p 0 = γ p.2.1 := fun p => by
    have h := hg.wavevector.2.1 hC p.2.2 (0, p.2.1, 0)
    have e : ((0, p.2.1, 0) + (0, 0, p.2.2) : Point) = (0, p.2.1, p.2.2) := by ext <;> simp
    rw [e] at h
    rw [stream_shift hg p]
    simpa using congrArg (fun f : CVec => f 0) h
  let H : ℝ → ℂ := fun y => ∫ s in (-1 : ℝ)..y, γ s
  have hH : ContDiff ℝ ∞ H := contDiff_primitive hγ (-1)
  have hHd : ∀ y, HasDerivAt H (γ y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hγ.continuous.intervalIntegrable _ _) (hγ.continuous.stronglyMeasurableAtFilter _ _) hγ.continuous.continuousAt
  have hflux' : H 1 = 0 := (integral_unitCell_channel hC hg).symm.trans hflux
  have hheight : ∀ p, C.height p = |p.2.1| := fun p => by cases C <;> first | exact absurd trivial hC | rfl
  obtain ⟨ρ, hρ, hwall⟩ := hg.zero_near_walls
  have hγ0 : ∀ y, ρ ≤ |y| → γ y = 0 := fun y hy => by
    have := hwall (0, y, 0) (by rw [hheight]; exact hy)
    simp [γ, this]
  have hH0 : ∀ y, max ρ 0 ≤ |y| → H y = 0 := fun y hy => by
    have hy1 := (le_max_left _ _).trans hy
    rcases le_total 0 y with h | h
    · have hadd : H 1 + ∫ s in (1 : ℝ)..y, γ s = H y :=
        intervalIntegral.integral_add_adjacent_intervals (hγ.continuous.intervalIntegrable _ _) (hγ.continuous.intervalIntegrable _ _)
      have hzero : ∫ s in (1 : ℝ)..y, γ s = 0 := by
        refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun x hx => hγ0 x ?_)
        rw [abs_of_nonneg h] at hy1
        have := (Set.uIoc_subset_uIcc hx).1
        have h3 : min 1 y ≤ x := this
        have h4 : ρ ≤ min 1 y := le_min hρ.le hy1
        exact (h4.trans h3).trans (le_abs_self x)
      rw [← hadd, hflux', hzero, add_zero]
    · refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun x hx => hγ0 x ?_)
      rw [abs_of_nonpos h] at hy1
      have h3 : x ≤ max (-1) y := (Set.uIoc_subset_uIcc hx).2
      have h4 : max (-1) y ≤ -ρ := max_le (by linarith) (by linarith)
      have h5 : ρ ≤ -x := by linarith
      exact h5.trans (neg_le_abs x)
  let χ : Point → CVec := fun p => -(H p.2.1) • EuclideanSpace.single 1 (1 : ℂ)
  have hχ : ContDiff ℝ ∞ χ := (hH.comp contDiff_snd.fst).neg.smul contDiff_const
  have hχd : ∀ p v, fderiv ℝ χ p v = -(v.2.1 * γ p.2.1) • EuclideanSpace.single 1 (1 : ℂ) := fun p v => by
    have h1 := Retune.hasDerivAt_line (hχ.differentiable (by simp)) p v
    have hy : HasDerivAt (fun t : ℝ => p.2.1 + t * v.2.1) v.2.1 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add p.2.1
    have hd : HasDerivAt H (γ p.2.1) (p.2.1 + 0 * v.2.1) := by rw [zero_mul, add_zero]; exact hHd _
    have h2 := ((hd.scomp (0 : ℝ) hy).neg).smul_const (EuclideanSpace.single 1 (1 : ℂ) : CVec)
    have h3 := h1.unique h2
    rw [h3, Complex.real_smul]
  have c₁ := contDiff_term (M := ContinuousLinearMap.id ℂ CVec) s s hg.smooth
  have c₂ := contDiff_term (M := ContinuousLinearMap.id ℂ CVec) s' s hχ
  have c₃ := contDiff_term (M := (0 : CVec →L[ℂ] CVec)) s s hg.smooth
  have a0 : (axis 0).1 = 1 ∧ (axis 0).2.1 = 0 ∧ (axis 0).2.2 = 0 := by simp [axis]
  have a1 : (axis 1).1 = 0 ∧ (axis 1).2.1 = 1 ∧ (axis 1).2.2 = 0 := by simp [axis]
  have a2 : (axis 2).1 = 0 ∧ (axis 2).2.1 = 0 ∧ (axis 2).2.2 = 1 := by simp [axis]
  have t : ∀ c f, C.turn c f = f := fun c f => by cases C <;> first | exact absurd trivial hC | rfl
  have hmy : ∀ h p, (C.move h p).2.1 = p.2.1 := fun h p => by cases C <;> first | exact absurd trivial hC | simp [Domain.move]
  refine ⟨fun p => term ζ ζ (ContinuousLinearMap.id ℂ _) g p + term (deriv ζ) ζ (ContinuousLinearMap.id ℂ _) χ p + term ζ ζ 0 g p,
    ⟨(c₁.add c₂).add c₃, fun p => ?_, ?_, 3 / 4, by norm_num, fun p hp => ?_⟩, ?_⟩
  · rw [divergence_eq ((c₁.add c₂).add c₃)]
    simp only [fderiv_sum3 c₁ c₂ c₃, PiLp.add_apply]
    have e := hg.divergence_row p
    rw [Fin.sum_univ_three] at e ⊢
    simp only [fderiv_term s s hg.smooth, fderiv_term s' s hχ, a0.1, a0.2.2, a1.1, a1.2.2, a2.1, a2.2.2, PiLp.add_apply, PiLp.smul_apply,
      Complex.real_smul, ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply, PiLp.zero_apply, hχd, a0.2.1, a1.2.1, a2.2.1, (h₁ p).2, hprof p]
    simp only [χ, PiLp.smul_apply, smul_eq_mul]
    simp
    linear_combination (ζ p.1 : ℂ) * (ζ p.2.2 : ℂ) * e
  · refine ⟨max ρ 0, max_lt hρ one_pos, fun p hp => ?_⟩
    rw [hheight] at hp
    have e1 : g p = 0 := hwall p (by rw [hheight]; exact (le_max_left _ _).trans hp)
    simp [term, e1, χ, hH0 _ hp]
  · rcases hp with hp | ⟨-, hp⟩
    · simp [term, hζ.zero' hp, hζ.zero_deriv hp]
    · simp [term, hζ.zero' hp]
  · have hs₁ := hasWavevector_iff.1 hg.wavevector
    have hs₂ : ∀ h p, C.seen h χ p = phaseOf 0 h • χ p := fun h p => by
      rw [Domain.seen, t, phaseOf_zero, one_smul]
      simp only [χ, hmy]
    have hs₃ : ∀ h p, C.seen h (fun _ : Point => (0 : CVec)) p = phaseOf 0 h • (0 : CVec) := fun h p => by
      rw [Domain.seen, Avg.turn_zero, smul_zero]
    have key := average_sum (C := C) (k := 0) (f₁ := fun p => ζ p.1 * ζ p.2.2) (f₂ := fun p => deriv ζ p.1 * ζ p.2.2)
      (f₃ := fun p => deriv ζ p.1 * ζ p.2.2) hs₁ hs₂ hs₃ (integrable_channel hC hζ.integrable hζ.integrable)
      (integrable_channel hC hζ.integrable_deriv hζ.integrable) (integrable_channel hC hζ.integrable_deriv hζ.integrable)
      (fun p => by rw [integral_channel hC, hζ.mass, hvol, one_mul]) (fun p => by rw [integral_channel hC, hζ.mass_deriv, zero_mul])
      (fun p => by rw [integral_channel hC, hζ.mass_deriv, zero_mul])
    refine Eq.trans ?_ key
    congr 1
    funext p
    simp [term]

/-! ## The pipe -/

/-- The integrand of the radial potential, with a second variable that plays no role. -/
noncomputable def ray (g : Point → CVec) (q : Point × (ℝ × ℝ)) : ℂ := (q.2.1 : ℂ) * g (0, q.2.1 * q.1.2.1, q.2.1 * q.1.2.2) 0

/-- `G p = ∫₀¹ t g₀(t y, t z) dt`. The field `G (0, y, z)` has the divergence `g₀`. -/
noncomputable def potential (g : Point → CVec) (p : Point) : ℂ := ∫ h in BoxAvg.box 1 1, ray g (p, h)

theorem contDiff_ray (hg : IsWaveField C 0 g) : ContDiff ℝ ∞ (ray g) := by
  refine (Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul ((contDiff_stream hg).comp (contDiff_const.prodMk (ContDiff.prodMk ?_ ?_)))
  · exact contDiff_snd.fst.mul contDiff_fst.snd.fst
  · exact contDiff_snd.fst.mul contDiff_fst.snd.snd

theorem contDiff_potential (hg : IsWaveField C 0 g) : ContDiff ℝ ∞ (potential g) :=
  Avg.contDiff_integral (contDiff_ray hg) (BoxAvg.isCompact_frame 1 1) (BoxAvg.ae_mem_box 1 1)

theorem potential_eq (g : Point → CVec) (p : Point) : potential g p = ∫ t in (0 : ℝ)..1, (t : ℂ) * g (0, t * p.2.1, t * p.2.2) 0 := by
  have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (fun t : ℝ => (t : ℂ) * g (0, t * p.2.1, t * p.2.2) 0)
    (fun _ : ℝ => (1 : ℂ)) (Ioc (0 : ℝ) 1) (Ioc (0 : ℝ) 1)
  have hone : (∫ x : ℝ in Ioc 0 1, (1 : ℂ)) = 1 := by simp
  simp only [mul_one, hone] at h
  rw [potential, intervalIntegral.integral_of_le zero_le_one, ← h, Measure.volume_eq_prod]
  rfl

/-- The potential along a ray. -/
theorem sq_mul_potential (g : Point → CVec) (p : Point) (r : ℝ) :
    (r : ℂ) ^ 2 * potential g (p.1, r * p.2.1, r * p.2.2) = ∫ s in (0 : ℝ)..r, (s : ℂ) * g (0, s * p.2.1, s * p.2.2) 0 := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun s : ℝ => (s : ℂ) * g (0, s * p.2.1, s * p.2.2) 0) r
  rw [mul_zero, mul_one] at h
  rw [← h, potential_eq, Complex.real_smul, pow_two, mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only
  rw [show r * t * p.2.1 = t * (r * p.2.1) by ring, show r * t * p.2.2 = t * (r * p.2.2) by ring]
  push_cast; ring

/-- The divergence of `G (0, y, z)`. -/
theorem potential_divergence (hg : IsWaveField C 0 g) (p : Point) :
    2 * potential g p + fderiv ℝ (potential g) p (0, p.2.1, p.2.2) = g p 0 := by
  have hG := (contDiff_potential hg).differentiable (by simp)
  have hf : Continuous fun s : ℝ => (s : ℂ) * g (0, s * p.2.1, s * p.2.2) 0 :=
    Complex.continuous_ofReal.mul ((contDiff_stream hg).continuous.comp (by fun_prop))
  have h1 : HasDerivAt (fun r : ℝ => ∫ s in (0 : ℝ)..r, (s : ℂ) * g (0, s * p.2.1, s * p.2.2) 0)
      (((1 : ℝ) : ℂ) * g (0, 1 * p.2.1, 1 * p.2.2) 0) 1 :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hP : HasDerivAt (fun r : ℝ => ((p.1, r * p.2.1, r * p.2.2) : Point)) (0, p.2.1, p.2.2) 1 := by
    have a1 : HasDerivAt (fun r : ℝ => r * p.2.1) p.2.1 1 := by simpa using (hasDerivAt_id (1 : ℝ)).mul_const p.2.1
    have a2 : HasDerivAt (fun r : ℝ => r * p.2.2) p.2.2 1 := by simpa using (hasDerivAt_id (1 : ℝ)).mul_const p.2.2
    exact (hasDerivAt_const (1 : ℝ) p.1).prodMk (a1.prodMk a2)
  have h2 : HasDerivAt (fun r : ℝ => potential g (p.1, r * p.2.1, r * p.2.2)) (fderiv ℝ (potential g) p (0, p.2.1, p.2.2)) 1 := by
    have hd : HasFDerivAt (potential g) (fderiv ℝ (potential g) p) (p.1, 1 * p.2.1, 1 * p.2.2) := by
      rw [one_mul, one_mul]
      exact (hG p).hasFDerivAt
    exact hd.comp_hasDerivAt (1 : ℝ) hP
  have h3 : HasDerivAt (fun r : ℝ => (r : ℂ) ^ 2) 2 1 := by
    have := ((hasDerivAt_id (1 : ℝ)).ofReal_comp).fun_pow 2
    simpa using this
  have h4 := h3.mul h2
  have h5 : (fun r : ℝ => (r : ℂ) ^ 2 * potential g (p.1, r * p.2.1, r * p.2.2)) =
      fun r : ℝ => ∫ s in (0 : ℝ)..r, (s : ℂ) * g (0, s * p.2.1, s * p.2.2) 0 := funext fun r => sq_mul_potential g p r
  rw [← h5] at h1
  have h6 := h4.unique h1
  rw [stream_shift hg p]
  simpa using h6

theorem stream_rotate (hC : C.IsPipe) (hg : IsWaveField C 0 g) (ϑ : ℝ) (p : Point) : g (rotatePoint ϑ p) 0 = g p 0 := by
  have h := congrArg (fun f : CVec => f 0) (hg.wavevector.2.2 hC ϑ p)
  simpa [rotateVec] using h

/-- The flux of a mean flow in polar coordinates. -/
theorem integral_unitCell_pipe (hC : C.IsPipe) (hg : IsWaveField C 0 g) :
    ∫ p in C.unitCell, g p 0 = (∫ r in (0 : ℝ)..1, (r : ℂ) * g (0, r, 0) 0) * (2 * Real.pi) := by
  have hcell : volume.restrict C.unitCell = (Domain.pipe 1).boxMeasure := by
    have : C.unitCell = (Domain.pipe 1).cell := by
      ext p
      cases C <;> first
        | exact hC.elim
        | simp only [Domain.unitCell, Domain.cell, Domain.height, Domain.IsPipe, sqrt_lt_one_iff, mem_setOf_eq, not_true_eq_false, false_implies, and_true]
    rw [this]; rfl
  have hc : Continuous fun p => g p 0 := (contDiff_stream hg).continuous
  have hpt : ∀ q : ℝ × ℝ × ℝ, g (Pipe.cyl q) 0 = g (0, q.1, 0) 0 * 1 := fun q => by
    have e : Pipe.cyl q = rotatePoint q.2.2 (q.2.1, q.1, 0) := by ext <;> simp [Pipe.cyl, rotatePoint, mul_comm]
    rw [e, stream_rotate hC hg, stream_shift hg, mul_one]
  have hpol : ∫ p, g p 0 ∂(Domain.pipe 1).boxMeasure = ∫ q, g (Pipe.cyl q) 0 ∂Pipe.cylMeasure 1 := by
    rw [← (Pipe.measurePreserving_cyl 1).map_eq, integral_map (Pipe.measurePreserving_cyl 1).aemeasurable hc.aestronglyMeasurable]
  have hround : ∫ _q : ℝ × ℝ, (1 : ℂ) ∂Pipe.around 1 = 2 * Real.pi := by
    have h := integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1)) (ν := Pipe.angular) (fun _ : ℝ => (1 : ℂ)) (fun _ : ℝ => (1 : ℂ))
    simp only [mul_one] at h
    have hπ := Real.pi_pos
    rw [Pipe.around, h, Pipe.angular]
    simp [hπ.le]
    ring
  have hrad : ∫ r, g (0, r, 0) 0 ∂Pipe.radial = ∫ r in (0 : ℝ)..1, (r : ℂ) * g (0, r, 0) 0 := by
    rw [Pipe.radial, integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    simp only [ENNReal.toReal_ofReal hr.1.le, Complex.real_smul]
  rw [hcell, hpol]
  simp only [hpt]
  rw [Pipe.cylMeasure, integral_prod_mul (fun r : ℝ => g (0, r, 0) 0) fun _ : ℝ × ℝ => (1 : ℂ), hround, hrad]

theorem exists_local_pipe_mean (hC : C.IsPipe) (hg : IsWaveField C 0 g) (h₁ : ∀ p, g p 1 = 0 ∧ g p 2 = 0)
    (hflux : ∫ p in C.unitCell, g p 0 = 0) : ∃ φ, IsLocalTest C 1 φ ∧ average C 0 φ = g := by
  obtain ⟨ζ, hζ⟩ := exists_cut
  have hG := contDiff_potential hg
  have hheight : ∀ p, C.height p = √(p.2.1 ^ 2 + p.2.2 ^ 2) := fun p => by cases C <;> first | exact hC.elim | rfl
  obtain ⟨ρ, hρ, hwall⟩ := hg.zero_near_walls
  have hray : ∀ p r, g (0, r * p.2.1, r * p.2.2) 0 = g (0, r * C.height p, 0) 0 := fun p r => by
    obtain ⟨ϑ, h1, h2⟩ : ∃ ϑ : ℝ, C.height p * Real.cos ϑ = p.2.1 ∧ C.height p * Real.sin ϑ = p.2.2 := by
      have hn : C.height p = ‖(⟨p.2.1, p.2.2⟩ : ℂ)‖ := by rw [hheight, Complex.norm_def, Complex.normSq_mk]; ring_nf
      refine ⟨Complex.arg ⟨p.2.1, p.2.2⟩, ?_, ?_⟩
      · rw [hn, Complex.norm_mul_cos_arg]
      · rw [hn, Complex.norm_mul_sin_arg]
    have e : ((0, r * p.2.1, r * p.2.2) : Point) = rotatePoint ϑ (0, r * C.height p, 0) := by
      ext <;> simp [rotatePoint, ← h1, ← h2] <;> ring
    rw [e, stream_rotate hC hg]
  have hflux' : ∫ r in (0 : ℝ)..1, (r : ℂ) * g (0, r, 0) 0 = 0 := by
    have h := (integral_unitCell_pipe hC hg).symm.trans hflux
    have hπ : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    exact (mul_eq_zero.1 h).resolve_right hπ
  have hγ0 : ∀ r : ℝ, ρ ≤ |r| → g (0, r, 0) 0 = 0 := fun r hr => by
    have := hwall (0, r, 0) (by rw [hheight]; simpa [Real.sqrt_sq_eq_abs] using hr)
    simp [this]
  -- near the wall the potential vanishes
  have hG0 : ∀ p, max ρ (1 / 2) ≤ C.height p → potential g p = 0 := fun p hp => by
    have hr1 : ρ ≤ C.height p := (le_max_left _ _).trans hp
    have hr2 : 0 < C.height p := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hp)
    set r := C.height p with hr
    have e1 : potential g p = potential g (0, r, 0) := by
      rw [potential_eq, potential_eq]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only
      rw [hray p t, mul_zero]
    have e2 := sq_mul_potential g (0, 1, 0) r
    simp only [mul_one, mul_zero] at e2
    have hc : Continuous fun s : ℝ => (s : ℂ) * g (0, s, 0) 0 := Complex.continuous_ofReal.mul ((contDiff_stream hg).continuous.comp (by fun_prop))
    have e3 : (∫ s in (0 : ℝ)..1, (s : ℂ) * g (0, s, 0) 0) + ∫ s in (1 : ℝ)..r, (s : ℂ) * g (0, s, 0) 0 = ∫ s in (0 : ℝ)..r, (s : ℂ) * g (0, s, 0) 0 :=
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    have e4 : ∫ s in (1 : ℝ)..r, (s : ℂ) * g (0, s, 0) 0 = 0 := by
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun x hx => ?_)
      have h3 : min 1 r ≤ x := (Set.uIoc_subset_uIcc hx).1
      rw [hγ0 x (((le_min hρ.le hr1).trans h3).trans (le_abs_self x)), mul_zero]
    rw [← e3, e4, hflux', add_zero] at e2
    rw [e1]
    exact (mul_eq_zero.1 e2).resolve_left (pow_ne_zero _ (by exact_mod_cast hr2.ne'))
  let E : Point →L[ℝ] CVec := LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 ![0, (p.2.1 : ℂ), (p.2.2 : ℂ)]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun a p => by
        ext i
        fin_cases i <;> simp }
  have hE : ∀ p, E p = WithLp.toLp 2 ![0, (p.2.1 : ℂ), (p.2.2 : ℂ)] := fun _ => rfl
  have hχ : ContDiff ℝ ∞ fun p => (-potential g p) • E p := hG.neg.smul E.contDiff
  have hder : ∀ p v, fderiv ℝ (fun p => (-potential g p) • E p) p v = (-potential g p) • E v + (-fderiv ℝ (potential g) p v) • E p := fun p v => by
    have h1 := Retune.hasDerivAt_line (hG.differentiable (by simp)) p v
    have h2 := Retune.hasDerivAt_line E.differentiable p v
    rw [ContinuousLinearMap.fderiv] at h2
    have h4 := (Retune.hasDerivAt_line (hχ.differentiable (by simp)) p v).unique (h1.neg.smul h2)
    simpa using h4
  refine exists_local_of_two hC hζ hg hχ ⟨max ρ (1 / 2), max_lt hρ (by norm_num), fun p hp => by rw [hG0 p hp, neg_zero, zero_smul]⟩ (fun h p => ?_)
    (fun p => ?_) fun p => by simp [hE]
  · have emove : (C.move h p).2 = (Real.cos h.2 * p.2.1 - Real.sin h.2 * p.2.2, Real.sin h.2 * p.2.1 + Real.cos h.2 * p.2.2) := by
      cases C <;> first | exact hC.elim | simp [Domain.move, rotatePoint]
    have e1 : potential g (C.move h p) = potential g p := by
      rw [potential_eq, potential_eq]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only
      rw [hray, hray, C.height_move]
    have hcs' : Complex.sin (h.2 : ℂ) ^ 2 + Complex.cos (h.2 : ℂ) ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
    rw [seen_pipe hC, e1, phaseOf_zero, one_smul]
    ext i
    fin_cases i
    · simp [hE, rotateVec]
    · simp [hE, rotateVec, emove]
      linear_combination (-(potential g p * p.2.1)) * hcs'
    · simp [hE, rotateVec, emove]
      linear_combination (-(potential g p * p.2.2)) * hcs'
  · have a1 : (axis 1).2.1 = 1 ∧ (axis 1).2.2 = 0 := by simp [axis]
    have a2 : (axis 2).2.1 = 0 ∧ (axis 2).2.2 = 1 := by simp [axis]
    have e := potential_divergence hg p
    have hsplit : fderiv ℝ (potential g) p (0, p.2.1, p.2.2) = p.2.1 * fderiv ℝ (potential g) p (axis 1) + p.2.2 * fderiv ℝ (potential g) p (axis 2) := by
      have : ((0, p.2.1, p.2.2) : Point) = p.2.1 • axis 1 + p.2.2 • axis 2 := by ext <;> simp [axis]
      rw [this, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    rw [hsplit] at e
    rw [Fin.sum_univ_three]
    simp only [hder]
    simp only [hE, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a1.1, a2.2]
    push_cast
    linear_combination -e

end ShearStability.CutMean
