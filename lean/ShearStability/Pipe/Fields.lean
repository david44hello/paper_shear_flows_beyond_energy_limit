-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.FieldModes
public import ShearStability.Concrete.PipeLift

/-!
# Fields with one wavevector

A profile consists of three smooth functions of `s = r²`. It gives a smooth divergence free field with the factor `exp (i (a x + σ ϑ))`, `σ = 1` or `σ = -1`, here its real
part. The imaginary part is the field of the profile multiplied by `-i`. In the turning frame the components of the field and of its gradient are explicit.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Filter Topology Pipe Fourier Cert Complex
open scoped ContDiff ComplexConjugate Interval

/-- Three functions of `s = r²` that give a divergence free field. -/
structure IsProfile (a : ℝ) (gp gm gx : ℝ → ℂ) : Prop where
  smooth_p : ContDiff ℝ ∞ gp
  smooth_m : ContDiff ℝ ∞ gm
  smooth_x : ContDiff ℝ ∞ gx
  div : ∀ s : ℝ, a * gx s = 2 * gp s + s * deriv gp s + deriv gm s

/-- The square of the distance from the axis. -/
noncomputable def ds (p : Point) : ℝ := p.2.1 ^ 2 + p.2.2 ^ 2

/-- The complex field. -/
noncomputable def waveC (a σ : ℝ) (gp gm gx : ℝ → ℂ) (p : Point) : Fin 3 → ℂ :=
  ![I * gx (ds p) * (p.2.1 + I * σ * p.2.2) * exp (I * (a * p.1)), 1 / 2 * (gp (ds p) * (p.2.1 + I * σ * p.2.2) ^ 2 + gm (ds p)) * exp (I * (a * p.1)),
    -(I * σ / 2) * (gp (ds p) * (p.2.1 + I * σ * p.2.2) ^ 2 - gm (ds p)) * exp (I * (a * p.1))]

/-- The real field. -/
noncomputable def waveF (a σ : ℝ) (gp gm gx : ℝ → ℂ) (p : Point) : Vec := WithLp.toLp 2 fun i => (waveC a σ gp gm gx p i).re

/-- The components in the turning frame. -/
noncomputable def wq (σ : ℝ) (gp gm gx : ℝ → ℂ) (r : ℝ) : Fin 3 → ℂ :=
  ![I * r * gx (r ^ 2), 1 / 2 * (r ^ 2 * gp (r ^ 2) + gm (r ^ 2)), -(I * σ / 2) * (r ^ 2 * gp (r ^ 2) - gm (r ^ 2))]

/-- Their derivatives. -/
noncomputable def wq' (σ : ℝ) (gp gm gx : ℝ → ℂ) (r : ℝ) : Fin 3 → ℂ :=
  ![I * (gx (r ^ 2) + 2 * r ^ 2 * deriv gx (r ^ 2)), r * (gp (r ^ 2) + r ^ 2 * deriv gp (r ^ 2) + deriv gm (r ^ 2)),
    -(I * σ) * (r * (gp (r ^ 2) + r ^ 2 * deriv gp (r ^ 2) - deriv gm (r ^ 2)))]

/-- The gradient in the turning frame. -/
noncomputable def wg (a σ : ℝ) (gp gm gx : ℝ → ℂ) (r : ℝ) : Fin 3 → Fin 3 → ℂ :=
  ![fun i => I * a * wq σ gp gm gx r i, wq' σ gp gm gx r, ![-(σ * gx (r ^ 2)), I * σ * (r * gp (r ^ 2)), r * gp (r ^ 2)] ]

/-- The wave. -/
noncomputable def ew (a σ x ϑ : ℝ) : ℂ := exp (I * (a * x + σ * ϑ))

variable {a σ : ℝ} {gp gm gx : ℝ → ℂ}

theorem ew_eq (hσ : σ = 1 ∨ σ = -1) (x ϑ : ℝ) : ew a σ x ϑ = exp (I * (a * x)) * (Real.cos ϑ + I * σ * Real.sin ϑ) := by
  have h : exp (I * (σ * ϑ)) = Real.cos ϑ + I * σ * Real.sin ϑ := by
    rw [show I * ((σ : ℂ) * ϑ) = ((σ * ϑ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    rcases hσ with rfl | rfl
    · simp [mul_comm]
    · simp [mul_comm]
  rw [ew, ← h, ← exp_add]; congr 1; ring

theorem ds_tube (x r ϑ : ℝ) : ds (tube (x, r, ϑ)) = r ^ 2 := by
  have := Real.sin_sq_add_cos_sq ϑ
  simp only [ds, tube]; linear_combination r ^ 2 * this

theorem contDiff_ds : ContDiff ℝ ∞ ds := by unfold ds; fun_prop

theorem IsProfile.contDiff_waveC (h : IsProfile a gp gm gx) (σ : ℝ) (i : Fin 3) : ContDiff ℝ ∞ fun p => waveC a σ gp gm gx p i := by
  have cp : ContDiff ℝ ∞ fun p => gp (ds p) := h.smooth_p.comp contDiff_ds
  have cm : ContDiff ℝ ∞ fun p => gm (ds p) := h.smooth_m.comp contDiff_ds
  have cx : ContDiff ℝ ∞ fun p => gx (ds p) := h.smooth_x.comp contDiff_ds
  have c1 : ContDiff ℝ ∞ fun p : Point => (p.1 : ℂ) := ofRealCLM.contDiff.comp contDiff_fst
  have c2 : ContDiff ℝ ∞ fun p : Point => (p.2.1 : ℂ) := ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have c3 : ContDiff ℝ ∞ fun p : Point => (p.2.2 : ℂ) := ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have cz : ContDiff ℝ ∞ fun p : Point => (p.2.1 : ℂ) + I * σ * p.2.2 := c2.add (contDiff_const.mul c3)
  have ce : ContDiff ℝ ∞ fun p : Point => exp (I * (a * p.1)) := (contDiff_const.mul (contDiff_const.mul c1)).cexp
  match i with
  | 0 => exact ((contDiff_const.mul cx).mul cz).mul ce
  | 1 => exact (contDiff_const.mul ((cp.mul (cz.pow 2)).add cm)).mul ce
  | 2 => exact (contDiff_const.mul ((cp.mul (cz.pow 2)).sub cm)).mul ce

theorem IsProfile.contDiff_waveF (h : IsProfile a gp gm gx) (σ : ℝ) : ContDiff ℝ ∞ (waveF a σ gp gm gx) :=
  (contDiff_piLp 2).2 fun i => reCLM.contDiff.comp (h.contDiff_waveC σ i)

/-- The components of the field in the turning frame. -/
theorem cu_waveF (hσ : σ = 1 ∨ σ = -1) (gp gm gx : ℝ → ℂ) (i : Fin 3) (x r ϑ : ℝ) : cu (waveF a σ gp gm gx) i (x, r, ϑ) = (wq σ gp gm gx r i * ew a σ x ϑ).re := by
  have hs : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> simp
  have h1 : (Real.sin ϑ : ℂ) * Real.sin ϑ + Real.cos ϑ * Real.cos ϑ = 1 := by
    have := Real.sin_sq_add_cos_sq ϑ
    exact_mod_cast (by nlinarith : Real.sin ϑ * Real.sin ϑ + Real.cos ϑ * Real.cos ϑ = 1)
  have hI := I_mul_I
  have key : ∀ (c s : ℝ) (z w : ℂ), c * z.re + s * w.re = (c * z + s * w).re := fun c s z w => by simp
  rw [ew_eq hσ]
  match i with
  | 0 =>
    change (waveC a σ gp gm gx (tube (x, r, ϑ)) 0).re = _
    congr 1
    simp only [waveC, wq, ds_tube, Matrix.cons_val_zero]
    simp only [tube]; push_cast; ring
  | 1 =>
    change Real.cos ϑ * (waveC a σ gp gm gx (tube (x, r, ϑ)) 1).re + Real.sin ϑ * (waveC a σ gp gm gx (tube (x, r, ϑ)) 2).re = _
    rw [key]
    congr 1
    simp only [waveC, wq, ds_tube, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [tube]; push_cast
    push_cast at h1
    set c : ℂ := Complex.cos ϑ
    set s : ℂ := Complex.sin ϑ
    linear_combination (1 / 2 * exp (I * (a * x)) * gp ((r : ℝ) ^ 2) * r ^ 2 * (c + I * σ * s)) * (h1 - s ^ 2 * (σ ^ 2 * hI - hs))
  | 2 =>
    change -Real.sin ϑ * (waveC a σ gp gm gx (tube (x, r, ϑ)) 1).re + Real.cos ϑ * (waveC a σ gp gm gx (tube (x, r, ϑ)) 2).re = _
    rw [key]
    congr 1
    simp only [waveC, wq, ds_tube, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [tube]; push_cast
    push_cast at h1
    set c : ℂ := Complex.cos ϑ
    set s : ℂ := Complex.sin ϑ
    linear_combination (-(I * σ / 2) * r ^ 2 * gp ((r : ℝ) ^ 2) * exp (I * (a * x)) * (c + I * σ * s)) * (h1 - s ^ 2 * (σ ^ 2 * hI - hs)) -
      1 / 2 * s * (r ^ 2 * (c + I * σ * s) ^ 2 * gp ((r : ℝ) ^ 2) + gm ((r : ℝ) ^ 2)) * exp (I * (a * x)) * (σ ^ 2 * hI - hs)

/-! ## The gradient -/

theorem hasDerivAt_comp_sq {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (r : ℝ) : HasDerivAt (fun r : ℝ => g (r ^ 2)) (2 * r * deriv g (r ^ 2)) r := by
  have h1 := ((hg.differentiable (by simp)) (r ^ 2)).hasDerivAt
  have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  refine (HasDerivAt.scomp (h := fun r : ℝ => r ^ 2) r h1 h2).congr_deriv ?_
  rw [real_smul]; push_cast; ring

theorem IsProfile.hasDerivAt_wq (h : IsProfile a gp gm gx) (σ : ℝ) (i : Fin 3) (r : ℝ) : HasDerivAt (fun r => wq σ gp gm gx r i) (wq' σ gp gm gx r i) r := by
  have hp := hasDerivAt_comp_sq h.smooth_p r
  have hm := hasDerivAt_comp_sq h.smooth_m r
  have hx := hasDerivAt_comp_sq h.smooth_x r
  have hr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := ofRealCLM.hasDerivAt
  have hr2 : HasDerivAt (fun r : ℝ => (r : ℂ) ^ 2) (2 * r) r := (hr.pow 2).congr_deriv (by simp)
  match i with
  | 0 => exact ((hr.const_mul I).mul hx).congr_deriv (by simp [wq']; ring)
  | 1 => exact (((hr2.mul hp).add hm).const_mul (1 / 2 : ℂ)).congr_deriv (by simp [wq']; ring)
  | 2 => exact (((hr2.mul hp).sub hm).const_mul (-(I * σ / 2))).congr_deriv (by simp [wq']; ring)

theorem hasDerivAt_ew (a σ x ϑ : ℝ) : HasDerivAt (fun t => ew a σ t ϑ) (I * a * ew a σ x ϑ) x ∧ HasDerivAt (fun t => ew a σ x t) (I * σ * ew a σ x ϑ) ϑ := by
  have hr : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := fun r => ofRealCLM.hasDerivAt
  constructor
  · exact ((((hr x).const_mul (a : ℂ)).add_const ((σ : ℂ) * ϑ)).const_mul I).cexp.congr_deriv (by simp [ew]; ring)
  · exact ((((hr ϑ).const_mul (σ : ℂ)).const_add ((a : ℂ) * x)).const_mul I).cexp.congr_deriv (by simp [ew]; ring)

theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) : HasDerivAt (fun t => (f t).re) f'.re t :=
  (reCLM.hasFDerivAt.comp_hasDerivAt t h).congr_deriv (by simp)

theorem continuous_wg (h : IsProfile a gp gm gx) (σ : ℝ) (j i : Fin 3) : Continuous fun r => wg a σ gp gm gx r j i := by
  have hr : Continuous fun r : ℝ => (r : ℂ) := continuous_ofReal
  have sq : Continuous fun r : ℝ => r ^ 2 := continuous_pow 2
  have cp := h.smooth_p.continuous.comp sq
  have cm := h.smooth_m.continuous.comp sq
  have cx := h.smooth_x.continuous.comp sq
  have dp := (h.smooth_p.continuous_deriv (by simp)).comp sq
  have dm := (h.smooth_m.continuous_deriv (by simp)).comp sq
  have dx := (h.smooth_x.continuous_deriv (by simp)).comp sq
  have cq : ∀ i, Continuous fun r => wq σ gp gm gx r i := fun i => continuous_iff_continuousAt.2 fun r => (h.hasDerivAt_wq σ i r).continuousAt
  match j, i with
  | 0, i => exact continuous_const.mul (cq i)
  | 1, 0 => exact continuous_const.mul (cx.add ((continuous_const.mul (hr.pow 2)).mul dx))
  | 1, 1 => exact hr.mul ((cp.add ((hr.pow 2).mul dp)).add dm)
  | 1, 2 => exact continuous_const.mul (hr.mul ((cp.add ((hr.pow 2).mul dp)).sub dm))
  | 2, 0 => exact (continuous_const.mul cx).neg
  | 2, 1 => exact continuous_const.mul (hr.mul cp)
  | 2, 2 => exact hr.mul cp

/-- **The gradient of the field in the turning frame.** -/
theorem IsProfile.cg_waveF (h : IsProfile a gp gm gx) (hσ : σ = 1 ∨ σ = -1) (j i : Fin 3) (x r ϑ : ℝ) :
    cg (waveF a σ gp gm gx) j i (x, r, ϑ) = (wg a σ gp gm gx r j i * ew a σ x ϑ).re := by
  have hs := h.contDiff_waveF σ
  have hσ2 : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨d0, d1, d2⟩ := hasDerivAt_cu_of_smooth hs i x r ϑ
  match j with
  | 0 =>
    have e := hasDerivAt_re (((hasDerivAt_ew a σ x ϑ).1).const_mul (wq σ gp gm gx r i))
    rw [show (fun t => cu (waveF a σ gp gm gx) i (t, r, ϑ)) = fun t => (wq σ gp gm gx r i * ew a σ t ϑ).re from funext fun t => cu_waveF hσ gp gm gx i t r ϑ] at d0
    rw [d0.unique e]; congr 1
    change _ = I * a * wq σ gp gm gx r i * ew a σ x ϑ; ring
  | 1 =>
    have e := hasDerivAt_re ((h.hasDerivAt_wq σ i r).mul_const (ew a σ x ϑ))
    rw [show (fun t => cu (waveF a σ gp gm gx) i (x, t, ϑ)) = fun t => (wq σ gp gm gx t i * ew a σ x ϑ).re from funext fun t => cu_waveF hσ gp gm gx i x t ϑ] at d1
    exact d1.unique e
  | 2 =>
    -- first for `r ≠ 0`
    have key : ∀ r : ℝ, r ≠ 0 → cg (waveF a σ gp gm gx) 2 i (x, r, ϑ) = (wg a σ gp gm gx r 2 i * ew a σ x ϑ).re := fun r hr => by
      obtain ⟨-, -, d2⟩ := hasDerivAt_cu_of_smooth hs i x r ϑ
      have e := hasDerivAt_re (((hasDerivAt_ew a σ x ϑ).2).const_mul (wq σ gp gm gx r i))
      rw [show (fun t => cu (waveF a σ gp gm gx) i (x, r, t)) = fun t => (wq σ gp gm gx r i * ew a σ x t).re from funext fun t => cu_waveF hσ gp gm gx i x r t] at d2
      have u := d2.unique e
      rw [cu_waveF hσ, cu_waveF hσ] at u
      refine mul_left_cancel₀ hr ?_
      have re_r : ∀ z : ℂ, r * z.re = ((r : ℂ) * z).re := fun z => by simp
      rw [re_r]
      match i with
      | 0 =>
        have u' : r * cg (waveF a σ gp gm gx) 2 0 (x, r, ϑ) + 0 = (wq σ gp gm gx r 0 * (I * σ * ew a σ x ϑ)).re := u
        rw [add_zero] at u'
        rw [u']; congr 1
        simp only [wq, wg, Matrix.cons_val_zero, Matrix.cons_val]
        linear_combination (r * gx (r ^ 2) * σ * ew a σ x ϑ) * I_mul_I
      | 1 =>
        have u' : r * cg (waveF a σ gp gm gx) 2 1 (x, r, ϑ) + (wq σ gp gm gx r 2 * ew a σ x ϑ).re = (wq σ gp gm gx r 1 * (I * σ * ew a σ x ϑ)).re := u
        rw [eq_sub_of_add_eq u', ← sub_re]; congr 1
        simp only [wq, wg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      | 2 =>
        have u' : r * cg (waveF a σ gp gm gx) 2 2 (x, r, ϑ) + -(wq σ gp gm gx r 1 * ew a σ x ϑ).re = (wq σ gp gm gx r 2 * (I * σ * ew a σ x ϑ)).re := u
        rw [eq_sub_of_add_eq u', sub_neg_eq_add, ← add_re]; congr 1
        simp only [wq, wg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (-(1 / 2) * (r ^ 2 * gp (r ^ 2) - gm (r ^ 2)) * ew a σ x ϑ) * (σ ^ 2 * I_mul_I - hσ2)
    have c1 : Continuous fun r : ℝ => cg (waveF a σ gp gm gx) 2 i (x, r, ϑ) := (contDiff_cg_of_smooth hs 2 i).continuous.comp (by fun_prop)
    have c2 : Continuous fun r : ℝ => (wg a σ gp gm gx r 2 i * ew a σ x ϑ).re := continuous_re.comp ((continuous_wg h σ 2 i).mul continuous_const)
    exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) c1 c2 fun r hr => key r hr) r

theorem exists_tube (p : Point) : ∃ x r ϑ, tube (x, r, ϑ) = p := by
  by_cases hp : 0 < Pipe.dist p
  · obtain ⟨x, ϑ, h⟩ := exists_cyl hp
    exact ⟨x, Pipe.dist p, ϑ, h⟩
  · have h0 : p.2.1 ^ 2 + p.2.2 ^ 2 = 0 := by
      have h1 : Pipe.dist p = 0 := le_antisymm (not_lt.1 hp) (Real.sqrt_nonneg _)
      exact (Real.sqrt_eq_zero (by positivity)).1 h1
    have h1 : p.2.1 = 0 := by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]
    have h2 : p.2.2 = 0 := by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]
    refine ⟨p.1, 0, 0, ?_⟩
    ext <;> simp [tube, h1, h2]

theorem IsProfile.divergence_waveF (h : IsProfile a gp gm gx) (hσ : σ = 1 ∨ σ = -1) (p : Point) : divergence (waveF a σ gp gm gx) p = 0 := by
  obtain ⟨x, r, ϑ, rfl⟩ := exists_tube p
  rw [← cg_trace_eq, h.cg_waveF hσ, h.cg_waveF hσ, h.cg_waveF hσ, ← add_re, ← add_re, ← add_mul, ← add_mul]
  have e : wg a σ gp gm gx r 0 0 + wg a σ gp gm gx r 1 1 + wg a σ gp gm gx r 2 2 = 0 := by
    have hd := h.div (r ^ 2)
    simp only [wg, wq, wq', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast at hd ⊢
    linear_combination (-(r : ℂ)) * hd + (a * r * gx (r ^ 2)) * I_mul_I
  rw [e]; simp

end ShearStability.Tube
