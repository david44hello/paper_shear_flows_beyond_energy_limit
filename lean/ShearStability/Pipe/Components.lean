-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cylinder
public import ShearStability.Pipe.Cert.Modes

/-!
# The components of a pipe field along the stream, the radius and the angle

For a test field `u` of the pipe, `cu u i` are its three components and `cg u j i` the nine components of its gradient in the frame that turns with the angle, as functions
of `(x, r, ϑ)`. They are smooth, have the periods `L` and `2 π`, and vanish near `|r| = 1`. Their Fourier coefficients are the modes of the certificates.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Filter Topology Pipe Fourier Cert
open scoped ContDiff ComplexConjugate Interval

/-- The turning frame. -/
noncomputable def frame (ϑ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, Real.cos ϑ * v 1 + Real.sin ϑ * v 2, -Real.sin ϑ * v 1 + Real.cos ϑ * v 2]

/-- The components of the field. -/
noncomputable def cu (u : Point → Vec) (i : Fin 3) (p : Point) : ℝ := frame p.2.2 (fun j => u (tube p) j) i

/-- The components of the gradient, first index: direction of the derivative. -/
noncomputable def cg (u : Point → Vec) (j i : Fin 3) (p : Point) : ℝ := frame p.2.2 (fun l => frame p.2.2 (fun k => gradient u (tube p) (l, k)) i) j

theorem frame_norm (ϑ : ℝ) (v : Fin 3 → ℝ) : frame ϑ v 0 ^ 2 + frame ϑ v 1 ^ 2 + frame ϑ v 2 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  have h := Real.sin_sq_add_cos_sq ϑ
  simp only [frame, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (v 1 ^ 2 + v 2 ^ 2) * h

theorem contDiff_frame {v : Point → Fin 3 → ℝ} (hv : ∀ i, ContDiff ℝ ∞ fun p => v p i) (i : Fin 3) : ContDiff ℝ ∞ fun p : Point => frame p.2.2 (v p) i := by
  have c : ContDiff ℝ ∞ fun p : Point => Real.cos p.2.2 := Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd)
  have s : ContDiff ℝ ∞ fun p : Point => Real.sin p.2.2 := Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)
  fin_cases i
  · exact hv 0
  · exact (c.mul (hv 1)).add (s.mul (hv 2))
  · exact (s.neg.mul (hv 1)).add (c.mul (hv 2))

variable {L : ℝ} {u : Point → Vec}

theorem contDiff_cpt (hs : ContDiff ℝ ∞ u) (i : Fin 3) : ContDiff ℝ ∞ fun p => u p i := (contDiff_piLp 2).1 hs i

theorem contDiff_gradient_of_smooth (hs : ContDiff ℝ ∞ u) (j i : Fin 3) : ContDiff ℝ ∞ fun p => gradient u p (j, i) := by
  have h : ContDiff ℝ ∞ (fun p => fderiv ℝ (fun x => u x i) p) := (contDiff_cpt hs i).fderiv_right (by simp)
  exact h.clm_apply contDiff_const

theorem contDiff_cu_of_smooth (hs : ContDiff ℝ ∞ u) (i : Fin 3) : ContDiff ℝ ∞ (cu u i) := contDiff_frame (fun j => (contDiff_cpt hs j).comp contDiff_tube) i
theorem contDiff_cg_of_smooth (hs : ContDiff ℝ ∞ u) (j i : Fin 3) : ContDiff ℝ ∞ (cg u j i) :=
  contDiff_frame (fun l => contDiff_frame (fun k => (contDiff_gradient_of_smooth hs l k).comp contDiff_tube) i) j

theorem contDiff_gradient (hu : IsTestField (.pipe L) u) (j i : Fin 3) : ContDiff ℝ ∞ fun p => gradient u p (j, i) := contDiff_gradient_of_smooth hu.smooth j i
theorem contDiff_cu (hu : IsTestField (.pipe L) u) (i : Fin 3) : ContDiff ℝ ∞ (cu u i) := contDiff_cu_of_smooth hu.smooth i
theorem contDiff_cg (hu : IsTestField (.pipe L) u) (j i : Fin 3) : ContDiff ℝ ∞ (cg u j i) := contDiff_cg_of_smooth hu.smooth j i

theorem gradient_period (hu : IsTestField (.pipe L) u) (p : Point) : gradient u (p + (L, 0, 0)) = gradient u p := by
  ext ⟨j, i⟩
  rw [gradient_apply, gradient_apply, partialD, partialD, ← fderiv_comp_add_right]
  congr 2
  funext x
  exact congrArg (fun v : Vec => v i) (hu.repeats x)

theorem gradient_near_wall (hu : IsTestField (.pipe L) u) : ∃ ρ < 1, ∀ p, ρ ≤ (Domain.pipe L).height p → u p = 0 ∧ gradient u p = 0 := by
  obtain ⟨ρ, h1, h2⟩ := hu.zero_near_walls
  refine ⟨(ρ + 1) / 2, by linarith, fun p hp => ⟨h2 p (by linarith), ?_⟩⟩
  have hc : Continuous fun p : Point => (Domain.pipe L).height p := by unfold Domain.height; fun_prop
  have hev : ∀ᶠ q in 𝓝 p, u q = 0 := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show ρ < (Domain.pipe L).height p by linarith))] with q hq
    exact h2 q hq.le
  ext ⟨j, i⟩
  rw [gradient_apply, partialD]
  have : (fun x => u x i) =ᶠ[𝓝 p] fun _ => 0 := hev.mono fun q hq => by simp [hq]
  rw [this.fderiv_eq]; simp

theorem height_tube (p : Point) : (Domain.pipe L).height (tube p) = |p.2.1| := height_cyl L (p.2.1, p.1, p.2.2)

theorem frame_zero (ϑ : ℝ) (i : Fin 3) : frame ϑ (fun _ => 0) i = 0 := by fin_cases i <;> simp [frame]

theorem tube_shift (p : Point) : tube (p + (L, 0, 0)) = tube p + (L, 0, 0) := by simp [tube]
theorem tube_turn (p : Point) : tube (p + (0, 0, 2 * Real.pi)) = tube p := by simp [tube]

/-- A smooth real function with the periods and the zeros of a test field. -/
theorem isBoxField_ofReal {f : Point → ℝ} (h1 : ContDiff ℝ ∞ f) (h2 : ∀ p, f (p + (L, 0, 0)) = f p) (h3 : ∀ p, f (p + (0, 0, 2 * Real.pi)) = f p)
    (h4 : ∃ ρ < 1, ∀ p : Point, ρ ≤ |p.2.1| → f p = 0) : IsBoxField L (2 * Real.pi) fun p => ((f p : ℝ) : ℂ) where
  smooth := Complex.ofRealCLM.contDiff.comp h1
  period₁ p := by rw [h2]
  period₂ p := by rw [h3]
  zero_near_walls := by
    obtain ⟨ρ, h, h'⟩ := h4
    exact ⟨ρ, h, fun p hp => by rw [h' p hp]; simp⟩

theorem cu_props (hu : IsTestField (.pipe L) u) (i : Fin 3) : (∀ p, cu u i (p + (L, 0, 0)) = cu u i p) ∧ (∀ p, cu u i (p + (0, 0, 2 * Real.pi)) = cu u i p) ∧
    ∃ ρ < 1, ∀ p : Point, ρ ≤ |p.2.1| → cu u i p = 0 := by
  refine ⟨fun p => ?_, fun p => ?_, ?_⟩
  · have h := hu.repeats (tube p)
    simp only [cu, tube_shift, h]; simp
  · simp only [cu, tube_turn]; simp [frame]
  · obtain ⟨ρ, h1, h2⟩ := hu.zero_near_walls
    refine ⟨ρ, h1, fun p hp => ?_⟩
    rw [cu, h2 (tube p) (by rwa [height_tube])]
    exact frame_zero _ i

theorem cg_props (hu : IsTestField (.pipe L) u) (j i : Fin 3) : (∀ p, cg u j i (p + (L, 0, 0)) = cg u j i p) ∧ (∀ p, cg u j i (p + (0, 0, 2 * Real.pi)) = cg u j i p) ∧
    ∃ ρ < 1, ∀ p : Point, ρ ≤ |p.2.1| → cg u j i p = 0 := by
  refine ⟨fun p => ?_, fun p => ?_, ?_⟩
  · simp only [cg, tube_shift, gradient_period hu]; simp
  · simp only [cg, tube_turn]; simp [frame]
  · obtain ⟨ρ, h1, h2⟩ := gradient_near_wall hu
    refine ⟨ρ, h1, fun p hp => ?_⟩
    rw [cg, (h2 (tube p) (by rwa [height_tube])).2]
    simp only [PiLp.zero_apply, frame_zero]

theorem isBoxField_cu (hu : IsTestField (.pipe L) u) (i : Fin 3) : IsBoxField L (2 * Real.pi) fun p => ((cu u i p : ℝ) : ℂ) :=
  isBoxField_ofReal (contDiff_cu hu i) (cu_props hu i).1 (cu_props hu i).2.1 (cu_props hu i).2.2
theorem isBoxField_cg (hu : IsTestField (.pipe L) u) (j i : Fin 3) : IsBoxField L (2 * Real.pi) fun p => ((cg u j i p : ℝ) : ℂ) :=
  isBoxField_ofReal (contDiff_cg hu j i) (cg_props hu j i).1 (cg_props hu j i).2.1 (cg_props hu j i).2.2

/-- The derivatives of a component along the stream, the radius and the angle. -/
theorem hasDerivAt_cu_of_smooth (hs : ContDiff ℝ ∞ u) (i : Fin 3) (x r ϑ : ℝ) :
    HasDerivAt (fun t => cu u i (t, r, ϑ)) (cg u 0 i (x, r, ϑ)) x ∧ HasDerivAt (fun t => cu u i (x, t, ϑ)) (cg u 1 i (x, r, ϑ)) r ∧
    HasDerivAt (fun t => cu u i (x, r, t)) (r * cg u 2 i (x, r, ϑ) + (![0, cu u 2 (x, r, ϑ), -cu u 1 (x, r, ϑ)] : Fin 3 → ℝ) i) ϑ := by
  have hd : ∀ k p, DifferentiableAt ℝ (fun x => u x k) p := fun k p => ((contDiff_cpt hs k).differentiable (by simp)) p
  have hx : ∀ k, HasDerivAt (fun t => u (tube (t, r, ϑ)) k) (gradient u (tube (x, r, ϑ)) (0, k)) x := fun k =>
    (hasDerivAt_curve (hd k _) (hasDerivAt_cyl_x r x ϑ)).congr_deriv (by simp only [gradient_apply, tube_eq]; ring)
  have hr : ∀ k, HasDerivAt (fun t => u (tube (x, t, ϑ)) k) (Real.cos ϑ * gradient u (tube (x, r, ϑ)) (1, k) + Real.sin ϑ * gradient u (tube (x, r, ϑ)) (2, k)) r := fun k =>
    (hasDerivAt_curve (hd k _) (hasDerivAt_cyl_r r x ϑ)).congr_deriv (by simp only [gradient_apply, tube_eq]; ring)
  have ht : ∀ k, HasDerivAt (fun t => u (tube (x, r, t)) k) (r * (-Real.sin ϑ * gradient u (tube (x, r, ϑ)) (1, k) + Real.cos ϑ * gradient u (tube (x, r, ϑ)) (2, k))) ϑ := fun k =>
    (hasDerivAt_curve (hd k _) (hasDerivAt_cyl_ϑ r x ϑ)).congr_deriv (by simp only [gradient_apply, tube_eq]; ring)
  have hc := Real.hasDerivAt_cos ϑ
  have hsin := Real.hasDerivAt_sin ϑ
  have key : ∀ {f g : ℝ → ℝ} {f' g' t y : ℝ} (c s : ℝ), HasDerivAt f f' t → HasDerivAt g g' t → c * f' + s * g' = y → HasDerivAt (fun t => c * f t + s * g t) y t :=
    fun c s h1 h2 h3 => ((h1.const_mul c).add (h2.const_mul s)).congr_deriv h3
  have key' : ∀ {c s f g : ℝ → ℝ} {c' s' f' g' t y : ℝ}, HasDerivAt c c' t → HasDerivAt s s' t → HasDerivAt f f' t → HasDerivAt g g' t →
      c' * f t + c t * f' + (s' * g t + s t * g') = y → HasDerivAt (fun t => c t * f t + s t * g t) y t :=
    fun h1 h2 h3 h4 h5 => ((h1.mul h3).add (h2.mul h4)).congr_deriv h5
  match i with
  | 0 => exact ⟨hx 0, (hr 0).congr_deriv (by simp [cg, frame]), (ht 0).congr_deriv (by simp [cg, frame])⟩
  | 1 => exact ⟨key (Real.cos ϑ) (Real.sin ϑ) (hx 1) (hx 2) (by simp [cg, frame]), key (Real.cos ϑ) (Real.sin ϑ) (hr 1) (hr 2) (by simp [cg, frame]; ring),
      key' hc hsin (ht 1) (ht 2) (by simp [cg, cu, frame]; ring)⟩
  | 2 => exact ⟨key (-Real.sin ϑ) (Real.cos ϑ) (hx 1) (hx 2) (by simp [cg, frame]), key (-Real.sin ϑ) (Real.cos ϑ) (hr 1) (hr 2) (by simp [cg, frame]; ring),
      key' hsin.neg hc (ht 1) (ht 2) (by simp [cg, cu, frame]; ring)⟩

theorem hasDerivAt_cu (hu : IsTestField (.pipe L) u) (i : Fin 3) (x r ϑ : ℝ) :
    HasDerivAt (fun t => cu u i (t, r, ϑ)) (cg u 0 i (x, r, ϑ)) x ∧ HasDerivAt (fun t => cu u i (x, t, ϑ)) (cg u 1 i (x, r, ϑ)) r ∧
    HasDerivAt (fun t => cu u i (x, r, t)) (r * cg u 2 i (x, r, ϑ) + (![0, cu u 2 (x, r, ϑ), -cu u 1 (x, r, ϑ)] : Fin 3 → ℝ) i) ϑ :=
  hasDerivAt_cu_of_smooth hu.smooth i x r ϑ

/-- The divergence in the turning frame. -/
theorem cg_trace_eq (u : Point → Vec) (p : Point) : cg u 0 0 p + cg u 1 1 p + cg u 2 2 p = divergence u (tube p) := by
  rw [divergence_eq, Fin.sum_univ_three]
  have e := Real.sin_sq_add_cos_sq p.2.2
  simp only [cg, frame, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (gradient u (tube p) (1, 1) + gradient u (tube p) (2, 2)) * e

theorem cg_trace (hu : IsTestField (.pipe L) u) (p : Point) : cg u 0 0 p + cg u 1 1 p + cg u 2 2 p = 0 := by
  rw [cg_trace_eq]; exact hu.divergence_eq_zero _

theorem norm_sq_cu (u : Point → Vec) (p : Point) : ‖u (tube p)‖ ^ 2 = cu u 0 p ^ 2 + cu u 1 p ^ 2 + cu u 2 p ^ 2 := by
  rw [norm_sq_field]; exact (frame_norm p.2.2 fun j => u (tube p) j).symm

theorem norm_sq_cg (u : Point → Vec) (p : Point) : ‖gradient u (tube p)‖ ^ 2 = ∑ j, ∑ i, cg u j i p ^ 2 := by
  rw [norm_sq_grad]
  have h1 : ∀ l, ∑ i, gradient u (tube p) (l, i) ^ 2 = ∑ i, frame p.2.2 (fun k => gradient u (tube p) (l, k)) i ^ 2 := fun l => by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]; exact (frame_norm p.2.2 fun k => gradient u (tube p) (l, k)).symm
  simp only [h1]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => cg u j i p ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  exact (frame_norm p.2.2 fun l => frame p.2.2 (fun k => gradient u (tube p) (l, k)) i).symm

end ShearStability.Tube
