-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Defs.All
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The field that can be checked by hand
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set
open scoped ContDiff

set_option backward.isDefEq.respectTransparency false in
private lemma hand_partialD_eq_deriv
    (j : Fin 3) (f : Point → ℝ) (p : Point)
    (hf : DifferentiableAt ℝ f p) :
    partialD j f p = deriv (fun t : ℝ => f (p + t • axis j)) 0 := by
  have hline :
      HasDerivAt (fun t : ℝ => p + t • axis j) (axis j) 0 := by
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (axis j)).const_add p)
  have hf' :
      HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • axis j) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  simpa only [partialD, Function.comp_def] using
    (hf'.comp_hasDerivAt 0 hline).deriv.symm

private lemma handField_component_differentiable
    (i : Fin 3) (p : Point) :
    DifferentiableAt ℝ (fun q : Point => handField q i) p := by
  fin_cases i <;> dsimp [handField] <;> fun_prop

private lemma handField_partialD_x (i : Fin 3) (p : Point) :
    partialD 0 (fun q => handField q i) p = 0 := by
  rw [hand_partialD_eq_deriv 0 (fun q => handField q i) p
    (handField_component_differentiable i p)]
  simp [handField, axis, smul_eq_mul]

private lemma handField_partialD_y_u (p : Point) :
    partialD 1 (fun q => handField q 0) p =
      4 * p.2.1 * Real.cos (3 * p.2.2 / 2) := by
  have hd :
      HasDerivAt
        (fun t : ℝ =>
          -2 * (1 - (p.2.1 + t) ^ 2) *
            Real.cos (3 * p.2.2 / 2))
        (4 * p.2.1 * Real.cos (3 * p.2.2 / 2)) 0 := by
    have hcoord :=
      (hasDerivAt_const (0 : ℝ) p.2.1).add
        (hasDerivAt_id (0 : ℝ))
    have hprofile :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hcoord.pow 2)
    convert
      (hprofile.const_mul (-2)).mul_const
        (Real.cos (3 * p.2.2 / 2))
      using 1 <;> dsimp <;>
      simp only [add_zero, zero_add, mul_one, one_mul, pow_one] <;> ring
  rw [hand_partialD_eq_deriv 1 (fun q => handField q 0) p
    (handField_component_differentiable 0 p)]
  simpa [handField, axis, smul_eq_mul] using hd.deriv

private lemma handField_partialD_y_v (p : Point) :
    partialD 1 (fun q => handField q 1) p =
      -4 * p.2.1 * (1 - p.2.1 ^ 2) *
        Real.cos (3 * p.2.2 / 2) := by
  have hd :
      HasDerivAt
        (fun t : ℝ =>
          (1 - (p.2.1 + t) ^ 2) ^ 2 *
            Real.cos (3 * p.2.2 / 2))
        (-4 * p.2.1 * (1 - p.2.1 ^ 2) *
          Real.cos (3 * p.2.2 / 2)) 0 := by
    have hcoord :=
      (hasDerivAt_const (0 : ℝ) p.2.1).add
        (hasDerivAt_id (0 : ℝ))
    have hprofile :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hcoord.pow 2)
    convert
      (hprofile.pow 2).mul_const (Real.cos (3 * p.2.2 / 2))
      using 1 <;> dsimp <;>
      simp only [add_zero, zero_add, mul_one, one_mul, pow_one] <;> ring
  rw [hand_partialD_eq_deriv 1 (fun q => handField q 1) p
    (handField_component_differentiable 1 p)]
  simpa [handField, axis, smul_eq_mul] using hd.deriv

private lemma handField_partialD_y_w (p : Point) :
    partialD 1 (fun q => handField q 2) p =
      (8 / 3 : ℝ) * (1 - 3 * p.2.1 ^ 2) *
        Real.sin (3 * p.2.2 / 2) := by
  have hd :
      HasDerivAt
        (fun t : ℝ =>
          (8 / 3 : ℝ) * (p.2.1 + t) *
            (1 - (p.2.1 + t) ^ 2) *
            Real.sin (3 * p.2.2 / 2))
        ((8 / 3 : ℝ) * (1 - 3 * p.2.1 ^ 2) *
          Real.sin (3 * p.2.2 / 2)) 0 := by
    have hcoord :=
      (hasDerivAt_const (0 : ℝ) p.2.1).add
        (hasDerivAt_id (0 : ℝ))
    have hprofile :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hcoord.pow 2)
    convert
      ((hcoord.const_mul (8 / 3 : ℝ)).mul hprofile).mul_const
        (Real.sin (3 * p.2.2 / 2))
      using 1 <;> dsimp <;>
      simp only [add_zero, zero_add, mul_one, one_mul, pow_one] <;> ring
  rw [hand_partialD_eq_deriv 1 (fun q => handField q 2) p
    (handField_component_differentiable 2 p)]
  simpa [handField, axis, smul_eq_mul] using hd.deriv

private lemma handField_partialD_z_u (p : Point) :
    partialD 2 (fun q => handField q 0) p =
      3 * (1 - p.2.1 ^ 2) *
        Real.sin (3 * p.2.2 / 2) := by
  have hd :
      HasDerivAt
        (fun t : ℝ =>
          -2 * (1 - p.2.1 ^ 2) *
            Real.cos (3 * (p.2.2 + t) / 2))
        (3 * (1 - p.2.1 ^ 2) *
          Real.sin (3 * p.2.2 / 2)) 0 := by
    have hcoord :=
      (hasDerivAt_const (0 : ℝ) p.2.2).add
        (hasDerivAt_id (0 : ℝ))
    have hphase := (hcoord.const_mul (3 : ℝ)).div_const (2 : ℝ)
    convert
      hphase.cos.const_mul (-2 * (1 - p.2.1 ^ 2))
      using 1 <;> dsimp <;>
      simp only [add_zero, zero_add, mul_one, one_mul, pow_one] <;> ring
  rw [hand_partialD_eq_deriv 2 (fun q => handField q 0) p
    (handField_component_differentiable 0 p)]
  simpa [handField, axis, smul_eq_mul] using hd.deriv

private lemma handField_partialD_z_v (p : Point) :
    partialD 2 (fun q => handField q 1) p =
      -(3 / 2 : ℝ) * (1 - p.2.1 ^ 2) ^ 2 *
        Real.sin (3 * p.2.2 / 2) := by
  have hd :
      HasDerivAt
        (fun t : ℝ =>
          (1 - p.2.1 ^ 2) ^ 2 *
            Real.cos (3 * (p.2.2 + t) / 2))
        (-(3 / 2 : ℝ) * (1 - p.2.1 ^ 2) ^ 2 *
          Real.sin (3 * p.2.2 / 2)) 0 := by
    have hcoord :=
      (hasDerivAt_const (0 : ℝ) p.2.2).add
        (hasDerivAt_id (0 : ℝ))
    have hphase := (hcoord.const_mul (3 : ℝ)).div_const (2 : ℝ)
    convert
      hphase.cos.const_mul ((1 - p.2.1 ^ 2) ^ 2)
      using 1 <;> dsimp <;>
      simp only [add_zero, zero_add, mul_one, one_mul, pow_one] <;> ring
  rw [hand_partialD_eq_deriv 2 (fun q => handField q 1) p
    (handField_component_differentiable 1 p)]
  simpa [handField, axis, smul_eq_mul] using hd.deriv

private lemma handField_partialD_z_w (p : Point) :
    partialD 2 (fun q => handField q 2) p =
      4 * p.2.1 * (1 - p.2.1 ^ 2) *
        Real.cos (3 * p.2.2 / 2) := by
  have hd :
      HasDerivAt
        (fun t : ℝ =>
          (8 / 3 : ℝ) * p.2.1 * (1 - p.2.1 ^ 2) *
            Real.sin (3 * (p.2.2 + t) / 2))
        (4 * p.2.1 * (1 - p.2.1 ^ 2) *
          Real.cos (3 * p.2.2 / 2)) 0 := by
    have hcoord :=
      (hasDerivAt_const (0 : ℝ) p.2.2).add
        (hasDerivAt_id (0 : ℝ))
    have hphase := (hcoord.const_mul (3 : ℝ)).div_const (2 : ℝ)
    convert
      hphase.sin.const_mul
        ((8 / 3 : ℝ) * p.2.1 * (1 - p.2.1 ^ 2))
      using 1 <;> dsimp <;>
      simp only [add_zero, zero_add, mul_one, one_mul, pow_one] <;> ring
  rw [hand_partialD_eq_deriv 2 (fun q => handField q 2) p
    (handField_component_differentiable 2 p)]
  simpa [handField, axis, smul_eq_mul] using hd.deriv

private lemma handField_divergence_zero :
    ∀ p : Point, divergence handField p = 0 := by
  intro p
  simp only [divergence, Fin.sum_univ_three, handField_partialD_x,
    handField_partialD_y_v, handField_partialD_z_w]
  ring

private lemma handField_zero_at_walls :
    ∀ p : Point, |p.2.1| = 1 → handField p = 0 := by
  intro p hp
  have hy : p.2.1 ^ 2 = 1 := by
    calc
      p.2.1 ^ 2 = |p.2.1| ^ 2 := (sq_abs p.2.1).symm
      _ = 1 := by rw [hp]; norm_num
  ext i
  fin_cases i <;> simp [handField, hy]

private lemma handField_repeats (Lx : ℝ) (n : ℕ) :
    (∀ p, handField (p + (Lx, 0, 0)) = handField p) ∧
      ∀ p, handField (p + (0, 0, n * (4 * Real.pi / 3))) =
        handField p := by
  have hangle (z : ℝ) :
      3 * (z + (n : ℝ) * (4 * Real.pi / 3)) / 2 =
        3 * z / 2 + (n : ℝ) * (2 * Real.pi) := by
    ring
  have hc (z : ℝ) :
      Real.cos (3 * (z + (n : ℝ) * (4 * Real.pi / 3)) / 2) =
        Real.cos (3 * z / 2) := by
    rw [hangle]
    exact Real.cos_add_nat_mul_two_pi _ _
  have hs (z : ℝ) :
      Real.sin (3 * (z + (n : ℝ) * (4 * Real.pi / 3)) / 2) =
        Real.sin (3 * z / 2) := by
    rw [hangle]
    exact Real.sin_add_nat_mul_two_pi _ _
  constructor
  · intro p
    simp [handField]
  · intro p
    simp [handField, hc, hs]

private noncomputable def handField_gradCos (y : ℝ) : ℝ :=
  16 * y ^ 2 + 32 * y ^ 2 * (1 - y ^ 2) ^ 2

private noncomputable def handField_gradSin (y : ℝ) : ℝ :=
  9 * (1 - y ^ 2) ^ 2 +
    (9 / 4 : ℝ) * (1 - y ^ 2) ^ 4 +
    (64 / 9 : ℝ) * (1 - 3 * y ^ 2) ^ 2

private lemma handField_gradient_norm_sq (p : Point) :
    ‖gradient handField p‖ ^ 2 =
      handField_gradCos p.2.1 * Real.cos (3 * p.2.2 / 2) ^ 2 +
        handField_gradSin p.2.1 * Real.sin (3 * p.2.2 / 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change
    (∑ ji : Fin 3 × Fin 3,
      (partialD ji.1 (fun q => handField q ji.2) p) ^ 2) = _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three,
    handField_partialD_x, handField_partialD_y_u,
    handField_partialD_y_v, handField_partialD_y_w,
    handField_partialD_z_u, handField_partialD_z_v,
    handField_partialD_z_w]
  dsimp [handField_gradCos, handField_gradSin]
  ring

private lemma handField_profile_cube_integral :
    (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ 3) = 32 / 35 := by
  have hpoly :
      (fun y : ℝ => (1 - y ^ 2) ^ 3) =
        (fun y : ℝ => 1 - 3 * y ^ 2 + 3 * y ^ 4 - y ^ 6) := by
    funext y
    ring
  rw [hpoly]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_sub]
  · norm_num [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, integral_pow,
      smul_eq_mul]
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

private lemma handField_gradCos_integral :
    (∫ y in (-1 : ℝ)..1, handField_gradCos y) = 544 / 35 := by
  have hpoly :
      handField_gradCos =
        (fun y : ℝ => 48 * y ^ 2 - 64 * y ^ 4 + 32 * y ^ 6) := by
    funext y
    dsimp [handField_gradCos]
    ring
  rw [hpoly]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub]
  · norm_num [intervalIntegral.integral_const_mul,
      integral_pow]
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

private lemma handField_gradSin_integral :
    (∫ y in (-1 : ℝ)..1, handField_gradSin y) = 7184 / 315 := by
  have hpoly :
      handField_gradSin =
        (fun y : ℝ =>
          (661 / 36 : ℝ) - (209 / 3 : ℝ) * y ^ 2 +
            (173 / 2 : ℝ) * y ^ 4 - 9 * y ^ 6 +
            (9 / 4 : ℝ) * y ^ 8) := by
    funext y
    dsimp [handField_gradSin]
    ring
  rw [hpoly]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_add, intervalIntegral.integral_sub]
  · norm_num [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, integral_pow,
      smul_eq_mul]
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

private lemma handField_cos_three_integral (n : ℕ) :
    (∫ z in (0 : ℝ)..n * (4 * Real.pi / 3),
      Real.cos (3 * z)) = 0 := by
  have hangle :
      3 * ((n : ℝ) * (4 * Real.pi / 3)) =
        ((2 * n : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  have hs :
      Real.sin (3 * ((n : ℝ) * (4 * Real.pi / 3))) = 0 := by
    rw [hangle]
    simpa only [zero_add, Real.sin_zero] using
      (Real.sin_add_nat_mul_two_pi (0 : ℝ) (2 * n))
  rw [intervalIntegral.integral_comp_mul_left
    (fun z : ℝ => Real.cos z) (by norm_num : (3 : ℝ) ≠ 0)]
  simp only [integral_cos, mul_zero, Real.sin_zero, hs, sub_self, smul_zero]

private lemma handField_cos_sq_integral (n : ℕ) :
    (∫ z in (0 : ℝ)..n * (4 * Real.pi / 3),
      Real.cos (3 * z / 2) ^ 2) =
        (n * (4 * Real.pi / 3)) / 2 := by
  have hpoint (z : ℝ) :
      Real.cos (3 * z / 2) ^ 2 =
        (1 / 2 : ℝ) * (1 + Real.cos (3 * z)) := by
    have h := Real.cos_two_mul (3 * z / 2)
    rw [show 2 * (3 * z / 2) = 3 * z by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (3 * z / 2)]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add]
  · rw [handField_cos_three_integral]
    simp [intervalIntegral.integral_const, smul_eq_mul] <;> ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

private lemma handField_sin_sq_integral (n : ℕ) :
    (∫ z in (0 : ℝ)..n * (4 * Real.pi / 3),
      Real.sin (3 * z / 2) ^ 2) =
        (n * (4 * Real.pi / 3)) / 2 := by
  have hpoint (z : ℝ) :
      Real.sin (3 * z / 2) ^ 2 =
        1 - Real.cos (3 * z / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (3 * z / 2)]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_sub]
  · rw [handField_cos_sq_integral]
    simp [intervalIntegral.integral_const, smul_eq_mul] <;> ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

private lemma handField_channel_cell (Lx Lz : ℝ) :
    (Domain.channel Lx Lz).cell =
      Ioo (0 : ℝ) Lx ×ˢ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Lz) := by
  ext p
  simp [Domain.cell, abs_lt]

private lemma handField_channel_measure (Lx Lz : ℝ) :
    (volume : Measure Point).restrict (Domain.channel Lx Lz).cell =
      (volume.restrict (Ioo (0 : ℝ) Lx)).prod
        ((volume.restrict (Ioo (-1 : ℝ) 1)).prod
          (volume.restrict (Ioo (0 : ℝ) Lz))) := by
  rw [handField_channel_cell, Measure.volume_eq_prod,
    Measure.volume_eq_prod, Measure.prod_restrict, Measure.prod_restrict]

private lemma handField_integral_Ioo
    (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    (∫ x in Ioo a b, f x) = ∫ x in a..b, f x := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]

private lemma handField_separated_integral
    (Lx Lz : ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz)
    (a c : ℝ → ℝ) :
    (∫ p in (Domain.channel Lx Lz).cell, a p.2.1 * c p.2.2) =
      Lx * ((∫ y in (-1 : ℝ)..1, a y) *
        (∫ z in (0 : ℝ)..Lz, c z)) := by
  have hprod :
      (∫ p : Point,
        (1 : ℝ) * (a p.2.1 * c p.2.2)
        ∂((volume.restrict (Ioo (0 : ℝ) Lx)).prod
          ((volume.restrict (Ioo (-1 : ℝ) 1)).prod
            (volume.restrict (Ioo (0 : ℝ) Lz))))) =
      (∫ x in Ioo (0 : ℝ) Lx, (1 : ℝ)) *
        ((∫ y in Ioo (-1 : ℝ) 1, a y) *
          (∫ z in Ioo (0 : ℝ) Lz, c z)) := by
    calc
      _ = (∫ x in Ioo (0 : ℝ) Lx, (1 : ℝ)) *
          (∫ q : ℝ × ℝ, a q.1 * c q.2
            ∂((volume.restrict (Ioo (-1 : ℝ) 1)).prod
              (volume.restrict (Ioo (0 : ℝ) Lz)))) :=
        integral_prod_mul (fun _ : ℝ => (1 : ℝ))
          (fun q : ℝ × ℝ => a q.1 * c q.2)
      _ = _ := by
        rw [integral_prod_mul a c]
  calc
    _ = (∫ x in Ioo (0 : ℝ) Lx, (1 : ℝ)) *
        ((∫ y in Ioo (-1 : ℝ) 1, a y) *
          (∫ z in Ioo (0 : ℝ) Lz, c z)) := by
      rw [handField_channel_measure]
      simpa only [one_mul] using hprod
    _ = _ := by
      rw [handField_integral_Ioo (fun _ : ℝ => (1 : ℝ)) 0 Lx hLx.le,
        handField_integral_Ioo a (-1) 1 (by norm_num),
        handField_integral_Ioo c 0 Lz hLz.le]
      simp [intervalIntegral.integral_const, smul_eq_mul]

private lemma handField_cell_volume_real
    (Lx Lz : ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz) :
    (((volume : Measure Point).restrict
      (Domain.channel Lx Lz).cell) univ).toReal = 2 * Lx * Lz := by
  have hv :
      (∫ p in (Domain.channel Lx Lz).cell, (1 : ℝ)) =
        Lx * ((∫ y in (-1 : ℝ)..1, (1 : ℝ)) *
          (∫ z in (0 : ℝ)..Lz, (1 : ℝ))) := by
    simpa only [one_mul] using
      (handField_separated_integral Lx Lz hLx hLz
        (fun _ : ℝ => (1 : ℝ)) (fun _ : ℝ => (1 : ℝ)))
  calc
    _ = ∫ p in (Domain.channel Lx Lz).cell, (1 : ℝ) := by
      simp only [integral_const, smul_eq_mul, mul_one, Measure.real]
    _ = Lx * ((∫ y in (-1 : ℝ)..1, (1 : ℝ)) *
        (∫ z in (0 : ℝ)..Lz, (1 : ℝ))) := hv
    _ = 2 * Lx * Lz := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring

private lemma handField_cell_integrable
    (Lx Lz : ℝ) (f : Point → ℝ) (hf : Continuous f) :
    IntegrableOn f (Domain.channel Lx Lz).cell := by
  have hK :
      IsCompact
        (Icc (0 : ℝ) Lx ×ˢ
          (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) Lz)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub :
      (Domain.channel Lx Lz).cell ⊆
        Icc (0 : ℝ) Lx ×ˢ
          (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) Lz) := by
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    exact ⟨Ioo_subset_Icc_self hx, abs_le.1 hy.le,
      Ioo_subset_Icc_self hz⟩
  have hfi :
      IntegrableOn f
        (Icc (0 : ℝ) Lx ×ˢ
          (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) Lz)) := by
    first
    | exact hf.continuousOn.integrableOn_compact hK
    | exact ContinuousOn.integrableOn_compact hK hf.continuousOn
    | exact hK.integrableOn_of_continuousOn hf.continuousOn
  exact hfi.mono_set hsub

/-- Product-cell integration and normalization by the cell volume.
This step does not involve trigonometric identities. -/
private lemma handField_separated_average
    (Lx Lz : ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz)
    (a b c d : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    (⨍ p in (Domain.channel Lx Lz).cell,
      a p.2.1 * c p.2.2 + b p.2.1 * d p.2.2) =
      ((∫ y in (-1 : ℝ)..1, a y) * (∫ z in (0 : ℝ)..Lz, c z) +
        (∫ y in (-1 : ℝ)..1, b y) * (∫ z in (0 : ℝ)..Lz, d z)) /
          (2 * Lz) := by
  have hac :
      IntegrableOn (fun p : Point => a p.2.1 * c p.2.2)
        (Domain.channel Lx Lz).cell :=
    handField_cell_integrable Lx Lz _ (by fun_prop)
  have hbd :
      IntegrableOn (fun p : Point => b p.2.1 * d p.2.2)
        (Domain.channel Lx Lz).cell :=
    handField_cell_integrable Lx Lz _ (by fun_prop)
  have hint :
      (∫ p in (Domain.channel Lx Lz).cell,
        a p.2.1 * c p.2.2 + b p.2.1 * d p.2.2) =
        Lx * ((∫ y in (-1 : ℝ)..1, a y) *
          (∫ z in (0 : ℝ)..Lz, c z)) +
        Lx * ((∫ y in (-1 : ℝ)..1, b y) *
          (∫ z in (0 : ℝ)..Lz, d z)) := by
    rw [integral_add hac hbd,
      handField_separated_integral Lx Lz hLx hLz a c,
      handField_separated_integral Lx Lz hLx hLz b d]
  rw [average, integral_smul_measure]
  simp only [ENNReal.toReal_inv, smul_eq_mul]
  rw [handField_cell_volume_real Lx Lz hLx hLz, hint]
  field_simp [ne_of_gt hLx, ne_of_gt hLz] <;> ring

/-- Product-cell integration and the averages of the two squared
trigonometric factors over whole periods. -/
private lemma handField_trig_average
    (Lx : ℝ) (hLx : 0 < Lx) (n : ℕ) (hn : 0 < n)
    (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) :
    (⨍ p in (Domain.channel Lx (n * (4 * Real.pi / 3))).cell,
      a p.2.1 * Real.cos (3 * p.2.2 / 2) ^ 2 +
        b p.2.1 * Real.sin (3 * p.2.2 / 2) ^ 2) =
      ((∫ y in (-1 : ℝ)..1, a y) +
        (∫ y in (-1 : ℝ)..1, b y)) / 4 := by
  have hLz : 0 < (n : ℝ) * (4 * Real.pi / 3) := by
    positivity
  rw [handField_separated_average Lx
    ((n : ℝ) * (4 * Real.pi / 3)) hLx hLz a b
    (fun z : ℝ => Real.cos (3 * z / 2) ^ 2)
    (fun z : ℝ => Real.sin (3 * z / 2) ^ 2)
    ha hb (by fun_prop) (by fun_prop)]
  rw [handField_cos_sq_integral, handField_sin_sq_integral]
  have halgebra (A B T : ℝ) (hT : T ≠ 0) :
      (A * (T / 2) + B * (T / 2)) / (2 * T) =
        (A + B) / 4 := by
    field_simp [hT] <;> ring
  exact halgebra _ _ _ (ne_of_gt hLz)

private lemma handField_production_average
    (Lx : ℝ) (hLx : 0 < Lx) (n : ℕ) (hn : 0 < n) :
    -(⨍ p in (Domain.channel Lx (n * (4 * Real.pi / 3))).cell,
      handField p 0 * handField p 1) = 16 / 35 := by
  have hfun :
      (fun p : Point => handField p 0 * handField p 1) =
        (fun p : Point =>
          (-2 * (1 - p.2.1 ^ 2) ^ 3) *
              Real.cos (3 * p.2.2 / 2) ^ 2 +
            (0 : ℝ) * Real.sin (3 * p.2.2 / 2) ^ 2) := by
    funext p
    change
      (-2 * (1 - p.2.1 ^ 2) * Real.cos (3 * p.2.2 / 2)) *
        ((1 - p.2.1 ^ 2) ^ 2 * Real.cos (3 * p.2.2 / 2)) = _
    ring
  have hav := handField_trig_average Lx hLx n hn
    (fun y : ℝ => -2 * (1 - y ^ 2) ^ 3)
    (fun _ : ℝ => 0)
    (by fun_prop) (by fun_prop)
  rw [hfun, hav, intervalIntegral.integral_const_mul,
    handField_profile_cube_integral]
  norm_num

private lemma handField_gradient_average
    (Lx : ℝ) (hLx : 0 < Lx) (n : ℕ) (hn : 0 < n) :
    (⨍ p in (Domain.channel Lx (n * (4 * Real.pi / 3))).cell,
      ‖gradient handField p‖ ^ 2) = 604 / 63 := by
  have hcos : Continuous handField_gradCos := by
    change Continuous
      (fun y : ℝ => 16 * y ^ 2 + 32 * y ^ 2 * (1 - y ^ 2) ^ 2)
    fun_prop
  have hsin : Continuous handField_gradSin := by
    change Continuous
      (fun y : ℝ =>
        9 * (1 - y ^ 2) ^ 2 +
          (9 / 4 : ℝ) * (1 - y ^ 2) ^ 4 +
          (64 / 9 : ℝ) * (1 - 3 * y ^ 2) ^ 2)
    fun_prop
  have hav := handField_trig_average Lx hLx n hn
    handField_gradCos handField_gradSin hcos hsin
  simp_rw [handField_gradient_norm_sq]
  rw [hav, handField_gradCos_integral, handField_gradSin_integral]
  norm_num

private lemma handField_rate_positive_iff (R : ℝ) (hR : 0 < R) :
    (0 < (16 / 35 : ℝ) - 1 / R * (604 / 63 : ℝ) ↔
      (755 / 36 : ℝ) < R) := by
  rw [sub_pos]
  rw [show 1 / R * (604 / 63 : ℝ) = (604 / 63 : ℝ) / R by ring]
  rw [div_lt_iff₀ hR]
  constructor <;> intro h <;> nlinarith

/-- The field is divergence free, zero at both walls, and in every box whose spanwise period is a multiple of `4π/3` it has
the averages `-⟨u v⟩ = 16/35` and `⟨|∇u|²⟩ = 604/63`. So `-⟨u v⟩ - ⟨|∇u|²⟩ / R`, the initial rate of change of its energy in
plane Couette flow, is positive if and only if `R > 755/36`. -/
theorem hand_field_proof (Lx : ℝ) (hLx : 0 < Lx) (n : ℕ) (hn : 0 < n) :
    (∀ p, divergence handField p = 0) ∧ (∀ p : Point, |p.2.1| = 1 → handField p = 0) ∧
      ((∀ p, handField (p + (Lx, 0, 0)) = handField p) ∧
        ∀ p, handField (p + (0, 0, n * (4 * Real.pi / 3))) = handField p) ∧
      -(⨍ p in (Domain.channel Lx (n * (4 * Real.pi / 3))).cell, handField p 0 * handField p 1) = 16 / 35 ∧
      (⨍ p in (Domain.channel Lx (n * (4 * Real.pi / 3))).cell, ‖gradient handField p‖ ^ 2) = 604 / 63 ∧
      ∀ R : ℝ, 0 < R →
        (0 < -(⨍ p in (Domain.channel Lx (n * (4 * Real.pi / 3))).cell, handField p 0 * handField p 1) -
          1 / R * ⨍ p in (Domain.channel Lx (n * (4 * Real.pi / 3))).cell, ‖gradient handField p‖ ^ 2 ↔
          755 / 36 < R) := by
  have hprod := handField_production_average Lx hLx n hn
  have hgrad := handField_gradient_average Lx hLx n hn
  refine ⟨handField_divergence_zero, handField_zero_at_walls,
    handField_repeats Lx n, hprod, hgrad, ?_⟩
  intro R hR
  rw [hprod, hgrad]
  exact handField_rate_positive_iff R hR

end ShearStability
