-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Cert.Zero
public import ShearStability.Couette.Line

/-!
# Symmetries and simple bounds for modes

Reflection in `z`, complex conjugation and multiplication by a phase map modes to modes and keep the energy density and the coupling. Modes with large wave numbers
have a positive energy density.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval ComplexConjugate

namespace ShearStability.Cert

variable {a b : ℝ} {u v o : ℝ → ℂ}

/-! ## Symmetries of modes -/

theorem deriv_conj {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (y : ℝ) : deriv (fun y => conj (f y)) y = conj (deriv f y) :=
  (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y (hf.differentiable one_ne_zero y).hasDerivAt).deriv

theorem contDiff_conj_comp {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 fun y => conj (f y) :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.comp hf

theorem ZeroNearWalls.map {E E' : Type*} [Zero E] [Zero E'] {f : ℝ → E} (hf : ZeroNearWalls f) {φ : E → E'} (hφ : φ 0 = 0) : ZeroNearWalls fun y => φ (f y) :=
  let ⟨ρ, h, h0⟩ := hf; ⟨ρ, h, fun y hy => by change φ (f y) = 0; rw [h0 y hy, hφ]⟩

theorem ZeroNearWalls.at_wall {E : Type*} [Zero E] {f : ℝ → E} (hf : ZeroNearWalls f) : f 1 = 0 ∧ f (-1) = 0 :=
  let ⟨_, h, h0⟩ := hf; ⟨h0 1 (by rw [abs_one]; exact h.le), h0 (-1) (by rw [abs_neg, abs_one]; exact h.le)⟩

theorem IsMode.mirror (h : IsMode a b u v o) : IsMode a (-b) u v (fun y => -o y) where
  smooth_u := h.smooth_u
  smooth_v := h.smooth_v
  smooth_o := h.smooth_o.neg
  zero_u := h.zero_u
  zero_v := h.zero_v
  zero_o := h.zero_o.map neg_zero
  div y := by rw [h.div]; push_cast; ring

theorem IsMode.conj (h : IsMode a b u v o) : IsMode (-a) b (fun y => conj (u y)) (fun y => conj (v y)) (fun y => conj (o y)) where
  smooth_u := contDiff_conj_comp h.smooth_u
  smooth_v := contDiff_conj_comp h.smooth_v
  smooth_o := contDiff_conj_comp h.smooth_o
  zero_u := h.zero_u.map (map_zero _)
  zero_v := h.zero_v.map (map_zero _)
  zero_o := h.zero_o.map (map_zero _)
  div y := by
    rw [deriv_conj h.smooth_v, h.div]
    simp only [map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring

theorem IsMode.smul (h : IsMode a b u v o) (ζ : ℂ) : IsMode a b (fun y => ζ * u y) (fun y => ζ * v y) (fun y => ζ * o y) where
  smooth_u := contDiff_const.mul h.smooth_u
  smooth_v := contDiff_const.mul h.smooth_v
  smooth_o := contDiff_const.mul h.smooth_o
  zero_u := h.zero_u.map (mul_zero ζ)
  zero_v := h.zero_v.map (mul_zero ζ)
  zero_o := h.zero_o.map (mul_zero ζ)
  div y := by
    rw [deriv_const_mul_field, h.div]
    ring

/-! ## The densities -/

theorem dens_mirror (ν r : ℝ) (W s : ℝ → ℝ) (a b : ℝ) (u v o : ℝ → ℂ) (y : ℝ) : dens ν r W s a (-b) u v (fun y => -o y) y = dens ν r W s a b u v o y := by
  simp only [dens, deriv.fun_neg, norm_neg, neg_sq]

theorem dens_conj (h : IsMode a b u v o) (ν r : ℝ) (W s : ℝ → ℝ) (y : ℝ) :
    dens ν r W s (-a) b (fun y => conj (u y)) (fun y => conj (v y)) (fun y => conj (o y)) y = dens ν r W s a b u v o y := by
  simp only [dens, deriv_conj h.smooth_u, deriv_conj h.smooth_v, deriv_conj h.smooth_o, RCLike.norm_conj, neg_sq, Complex.conj_conj]
  rw [show (conj (u y) * v y).re = (u y * conj (v y)).re by simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring]

theorem dens_smul {ζ : ℂ} (hζ : ‖ζ‖ = 1) (ν r : ℝ) (W s : ℝ → ℝ) (a b : ℝ) (u v o : ℝ → ℂ) (y : ℝ) :
    dens ν r W s a b (fun y => ζ * u y) (fun y => ζ * v y) (fun y => ζ * o y) y = dens ν r W s a b u v o y := by
  have h : ζ * u y * conj (ζ * v y) = u y * conj (v y) := by
    have h1 : ζ * conj ζ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num
    calc ζ * u y * conj (ζ * v y) = ζ * conj ζ * (u y * conj (v y)) := by rw [map_mul]; ring
      _ = _ := by rw [h1, one_mul]
  simp only [dens, deriv_const_mul_field, norm_mul, hζ, one_mul, h]

/-- The coupling as a complex number; `link` is its real part. -/
noncomputable def linkC (T B : ℝ → ℝ) (v o v' o' : ℝ → ℂ) (y : ℝ) : ℂ :=
  T y * (v' y * conj (v y) - o' y * conj (o y)) - B y * (v' y * conj (o y) - o' y * conj (v y))

theorem linkC_re (T B : ℝ → ℝ) (v o v' o' : ℝ → ℂ) (y : ℝ) : (linkC T B v o v' o' y).re = link T B v o v' o' y := by
  simp only [linkC, link, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.sub_im]
  ring

theorem linkC_smul (ζ ξ : ℂ) (T B : ℝ → ℝ) (v o v' o' : ℝ → ℂ) (y : ℝ) :
    linkC T B (fun y => ζ * v y) (fun y => ζ * o y) (fun y => ξ * v' y) (fun y => ξ * o' y) y = ξ * conj ζ * linkC T B v o v' o' y := by
  simp only [linkC, map_mul]
  ring

theorem link_mirror (T B : ℝ → ℝ) (v o v' o' : ℝ → ℂ) (y : ℝ) : link T B v' (fun y => -o' y) v (fun y => -o y) y = link T B v o v' o' y := by
  simp only [link, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

theorem link_conj (T B : ℝ → ℝ) (v o v' o' : ℝ → ℂ) (y : ℝ) :
    link T B (fun y => conj (v y)) (fun y => conj (o y)) (fun y => conj (v' y)) (fun y => conj (o' y)) y = link T B v o v' o' y := by
  simp only [link, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem link_neg_right (T B : ℝ → ℝ) (v o v' o' : ℝ → ℂ) (y : ℝ) : link T B v o (fun y => -v' y) (fun y => -o' y) y = -link T B v o v' o' y := by
  simp only [link, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

theorem link_neg_left (T B : ℝ → ℝ) (v o v' o' : ℝ → ℂ) (y : ℝ) : link T B (fun y => -v y) (fun y => -o y) v' o' y = -link T B v o v' o' y := by
  simp only [link, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

theorem link_const_mul (A : ℝ) (T B : ℝ → ℝ) (v o v' o' : ℝ → ℂ) (y : ℝ) :
    link (fun y => A * T y) (fun y => A * B y) v o v' o' y = A * link T B v o v' o' y := by
  simp only [link]
  ring

theorem norm_linkC_le (T B : ℝ → ℝ) (v o v' o' : ℝ → ℂ) (y : ℝ) :
    ‖linkC T B v o v' o' y‖ ≤ (|T y| + |B y|) / 2 * (‖v y‖ ^ 2 + ‖o y‖ ^ 2) + (|T y| + |B y|) / 2 * (‖v' y‖ ^ 2 + ‖o' y‖ ^ 2) := by
  have h1 : ‖v' y * conj (v y) - o' y * conj (o y)‖ ≤ ‖v' y‖ * ‖v y‖ + ‖o' y‖ * ‖o y‖ := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
  have h2 : ‖v' y * conj (o y) - o' y * conj (v y)‖ ≤ ‖v' y‖ * ‖o y‖ + ‖o' y‖ * ‖v y‖ := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
  have h3 : ‖linkC T B v o v' o' y‖ ≤ |T y| * (‖v' y‖ * ‖v y‖ + ‖o' y‖ * ‖o y‖) + |B y| * (‖v' y‖ * ‖o y‖ + ‖o' y‖ * ‖v y‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have h4 : ‖v' y‖ * ‖v y‖ + ‖o' y‖ * ‖o y‖ ≤ (‖v y‖ ^ 2 + ‖o y‖ ^ 2) / 2 + (‖v' y‖ ^ 2 + ‖o' y‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖v' y‖ - ‖v y‖), sq_nonneg (‖o' y‖ - ‖o y‖)]
  have h5 : ‖v' y‖ * ‖o y‖ + ‖o' y‖ * ‖v y‖ ≤ (‖v y‖ ^ 2 + ‖o y‖ ^ 2) / 2 + (‖v' y‖ ^ 2 + ‖o' y‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖v' y‖ - ‖o y‖), sq_nonneg (‖o' y‖ - ‖v y‖)]
  have h6 := mul_le_mul_of_nonneg_left h4 (abs_nonneg (T y))
  have h7 := mul_le_mul_of_nonneg_left h5 (abs_nonneg (B y))
  linarith

theorem abs_link_le (T B : ℝ → ℝ) (v o v' o' : ℝ → ℂ) (y : ℝ) :
    |link T B v o v' o' y| ≤ (|T y| + |B y|) / 2 * (‖v y‖ ^ 2 + ‖o y‖ ^ 2) + (|T y| + |B y|) / 2 * (‖v' y‖ ^ 2 + ‖o' y‖ ^ 2) := by
  rw [← linkC_re]
  exact (Complex.abs_re_le_norm _).trans (norm_linkC_le T B v o v' o' y)

/-! ## Continuity -/

theorem IsMode.continuous_dens (h : IsMode a b u v o) {W s : ℝ → ℝ} (hW : Continuous W) (hs : Continuous s) (ν r : ℝ) :
    Continuous fun y => dens ν r W s a b u v o y := by
  have h1 := h.smooth_u.continuous
  have h2 := h.smooth_v.continuous
  have h3 := h.smooth_o.continuous
  have h4 := h.smooth_u.continuous_deriv le_rfl
  have h5 := h.smooth_v.continuous_deriv le_rfl
  have h6 := h.smooth_o.continuous_deriv le_rfl
  have h7 : Continuous fun y => (u y * conj (v y)).re := Complex.continuous_re.comp (h1.mul (Complex.continuous_conj.comp h2))
  unfold dens
  fun_prop

theorem continuous_linkC {T B : ℝ → ℝ} (hT : Continuous T) (hB : Continuous B) {v o v' o' : ℝ → ℂ} (h1 : Continuous v) (h2 : Continuous o) (h3 : Continuous v')
    (h4 : Continuous o') : Continuous fun y => linkC T B v o v' o' y := by
  have c1 := Complex.continuous_conj.comp h1
  have c2 := Complex.continuous_conj.comp h2
  have t := Complex.continuous_ofReal.comp hT
  have t' := Complex.continuous_ofReal.comp hB
  exact (t.mul ((h3.mul c1).sub (h4.mul c2))).sub (t'.mul ((h3.mul c2).sub (h4.mul c1)))

theorem continuous_link {T B : ℝ → ℝ} (hT : Continuous T) (hB : Continuous B) {v o v' o' : ℝ → ℂ} (h1 : Continuous v) (h2 : Continuous o) (h3 : Continuous v')
    (h4 : Continuous o') : Continuous fun y => link T B v o v' o' y := by
  have h := Complex.continuous_re.comp (continuous_linkC hT hB h1 h2 h3 h4)
  exact h.congr fun y => linkC_re T B v o v' o' y

/-! ## Large wave numbers -/

theorem dens_nonneg_of_large {ν r : ℝ} {W s : ℝ → ℝ} {y : ℝ} (hν : 0 ≤ ν) (hs : 0 ≤ s y) (h : |W y| / 2 + r + s y ≤ ν * (a ^ 2 + b ^ 2)) (u v o : ℝ → ℂ) :
    0 ≤ dens ν r W s a b u v o y := by
  have h1 : |(u y * conj (v y)).re| ≤ ‖u y‖ * ‖v y‖ := by
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, RCLike.norm_conj]
  have h2 : -(|W y| * (‖u y‖ * ‖v y‖)) ≤ W y * (u y * conj (v y)).re := by
    have := (neg_abs_le (W y * (u y * conj (v y)).re))
    rw [abs_mul] at this
    have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (W y))
    linarith
  have h4 : ‖u y‖ * ‖v y‖ ≤ (‖u y‖ ^ 2 + ‖v y‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖u y‖ - ‖v y‖)]
  have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg (W y))
  have h6 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ‖u y‖ ^ 2 + ‖v y‖ ^ 2 + ‖o y‖ ^ 2)
  have h7 : 0 ≤ ν * (‖deriv u y‖ ^ 2 + ‖deriv v y‖ ^ 2 + ‖deriv o y‖ ^ 2) := by positivity
  have h8 : 0 ≤ s y * ‖u y‖ ^ 2 := by positivity
  have h9 : 0 ≤ |W y| * ‖o y‖ ^ 2 := by positivity
  unfold dens
  nlinarith

/-! ## Real and imaginary parts of modes with `a = 0` -/

theorem IsMode.realPart (h : IsMode 0 b u v o) : IsRealMode b (fun y => (u y).re) (fun y => (v y).re) (fun y => (o y).re) where
  smooth_u := contDiff_re h.smooth_u
  smooth_v := contDiff_re h.smooth_v
  smooth_o := contDiff_re h.smooth_o
  zero_u := h.zero_u.re
  zero_v := h.zero_v.re
  zero_o := h.zero_o.re
  div y := by rw [deriv_re h.smooth_v, h.div]; simp

theorem IsMode.imagPart (h : IsMode 0 b u v o) : IsRealMode b (fun y => (u y).im) (fun y => (v y).im) (fun y => (o y).im) where
  smooth_u := contDiff_im h.smooth_u
  smooth_v := contDiff_im h.smooth_v
  smooth_o := contDiff_im h.smooth_o
  zero_u := h.zero_u.im
  zero_v := h.zero_v.im
  zero_o := h.zero_o.im
  div y := by rw [deriv_im h.smooth_v, h.div]; simp

theorem IsMode.dens_eq_parts (h : IsMode 0 b u v o) (ν r : ℝ) (W s : ℝ → ℝ) (y : ℝ) : dens ν r W s 0 b u v o y =
    densR ν r W s b (fun y => (u y).re) (fun y => (v y).re) (fun y => (o y).re) y + densR ν r W s b (fun y => (u y).im) (fun y => (v y).im) (fun y => (o y).im) y := by
  simp only [dens, densR, deriv_re h.smooth_u, deriv_re h.smooth_v, deriv_re h.smooth_o, deriv_im h.smooth_u, deriv_im h.smooth_v, deriv_im h.smooth_o, norm_sq_eq,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem link_eq_parts (T B : ℝ → ℝ) (v o v' o' : ℝ → ℂ) (y : ℝ) : link T B v o v' o' y =
    linkR T B (fun y => (v y).re) (fun y => (o y).re) (fun y => (v' y).re) (fun y => (o' y).re) y +
      linkR T B (fun y => (v y).im) (fun y => (o y).im) (fun y => (v' y).im) (fun y => (o' y).im) y := by
  simp only [link, linkR, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem IsRealMode.smul {u v o : ℝ → ℝ} (h : IsRealMode b u v o) (t : ℝ) : IsRealMode b (fun y => t * u y) (fun y => t * v y) (fun y => t * o y) where
  smooth_u := contDiff_const.mul h.smooth_u
  smooth_v := contDiff_const.mul h.smooth_v
  smooth_o := contDiff_const.mul h.smooth_o
  zero_u := h.zero_u.const_mul t
  zero_v := h.zero_v.const_mul t
  zero_o := h.zero_o.const_mul t
  div y := by rw [deriv_const_mul_field, h.div]; ring

theorem IsRealMode.continuous_densR {u v o : ℝ → ℝ} (h : IsRealMode b u v o) {W s : ℝ → ℝ} (hW : Continuous W) (hs : Continuous s) (ν r : ℝ) :
    Continuous fun y => densR ν r W s b u v o y := by
  have h1 := h.smooth_u.continuous
  have h2 := h.smooth_v.continuous
  have h3 := h.smooth_o.continuous
  have h4 := h.smooth_u.continuous_deriv le_rfl
  have h5 := h.smooth_v.continuous_deriv le_rfl
  have h6 := h.smooth_o.continuous_deriv le_rfl
  unfold densR
  fun_prop

theorem continuous_linkR {T B : ℝ → ℝ} (hT : Continuous T) (hB : Continuous B) {v o v' o' : ℝ → ℝ} (h1 : Continuous v) (h2 : Continuous o) (h3 : Continuous v')
    (h4 : Continuous o') : Continuous fun y => linkR T B v o v' o' y := by
  unfold linkR
  fun_prop

/-- The mean flow has no component normal to the walls. -/
theorem IsMode.normal_eq_zero (h : IsMode 0 0 u v o) (y : ℝ) : v y = 0 := by
  have h1 : ∀ y, deriv v y = 0 := fun y => by rw [h.div]; simp
  have h2 := is_const_of_deriv_eq_zero (h.smooth_v.differentiable one_ne_zero) h1 y 1
  rw [h2, h.zero_v.at_wall.1]

/-- A Poincaré inequality for functions that vanish near the walls. -/
theorem poincare {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (h0 : ZeroNearWalls f) : 9 / 4 * ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv f y‖ ^ 2 := by
  have h := ShearStability.Couette.wirtinger (l := -1) (r := 1) (θ := 3 / 2) (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three]) hf h0.at_wall.2 h0.at_wall.1
  norm_num at h
  exact h

end ShearStability.Cert
