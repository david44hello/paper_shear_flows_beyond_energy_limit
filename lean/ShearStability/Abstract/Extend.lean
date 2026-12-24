-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.Setup

/-!
# More test fields

The equation of a solution is given for test fields. It then holds for every field that is the limit of test fields, if the nonlinear terms converge as well. So the class
of test fields can be enlarged without a change of the solutions, for example by smooth fields that vanish at the wall but not near it.
-/

@[expose] public section

namespace ShearStability.Abstract.EnergySystem

open MeasureTheory Set Filter Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] (E : EnergySystem H V)

/-- The field is a limit of test fields, and the nonlinear terms converge. -/
structure Near (φ : V) : Prop where
  cont : Continuous (E.conv φ)
  bound : ∃ C, ∀ h, |E.conv φ h| ≤ C * ‖h‖ ^ 2
  approx : ∀ ε > 0, ∃ φ' ∈ E.test, ‖φ' - φ‖ ≤ ε ∧ ∀ v, |E.conv φ' (E.emb v) - E.conv φ (E.emb v)| ≤ ε * ‖v‖ ^ 2

/-- The system with more test fields. -/
def extend (T : Submodule ℝ V) (hle : E.test ≤ T) (hT : ∀ φ ∈ T, E.Near φ) : EnergySystem H V :=
  { E with
    test := T
    test_dense := E.test_dense.mono hle
    conv_continuous := fun φ hφ => (hT φ hφ).cont
    conv_bound := fun φ hφ => (hT φ hφ).bound
    exists_shift := fun c hc => by
      obtain ⟨g, hg, h⟩ := E.exists_shift c hc
      exact ⟨g, hle hg, h⟩ }

variable {E}

/-- The linearized operator is bounded. -/
theorem exists_lin_bound (E : EnergySystem H V) (ν : ℝ) : ∃ C, 0 ≤ C ∧ ∀ v φ, |E.lin ν v φ| ≤ C * ‖v‖ * ‖φ‖ := by
  refine ⟨|ν| * ‖E.dir‖ + ‖E.prod‖ + ‖E.skw‖, by positivity, fun v φ => ?_⟩
  have h1 : |E.dir v φ| ≤ ‖E.dir‖ * ‖v‖ * ‖φ‖ := E.dir.le_opNorm₂ v φ
  have h2 : |E.prod v φ| ≤ ‖E.prod‖ * ‖v‖ * ‖φ‖ := E.prod.le_opNorm₂ v φ
  have h3 : |E.skw v φ| ≤ ‖E.skw‖ * ‖v‖ * ‖φ‖ := E.skw.le_opNorm₂ v φ
  have h4 : |E.lin ν v φ| ≤ |ν| * |E.dir v φ| + |E.prod v φ| + |E.skw v φ| := by
    rw [lin]
    calc _ ≤ |-ν * E.dir v φ - E.prod v φ| + |E.skw v φ| := abs_add_le _ _
      _ ≤ |-ν * E.dir v φ| + |E.prod v φ| + |E.skw v φ| := by gcongr; exact abs_sub _ _
      _ = _ := by rw [abs_mul, abs_neg]
  have h5 := mul_le_mul_of_nonneg_left h1 (abs_nonneg ν)
  nlinarith

theorem lin_sub (ν : ℝ) (v φ ψ : V) : E.lin ν v (φ - ψ) = E.lin ν v φ - E.lin ν v ψ := by simp only [lin, map_sub]; ring

theorem integrableOn_right {ν : ℝ} {u : ℝ → H} {w : ℝ → V} (hu : E.IsSolution ν u w) {φ : V} (hc : Continuous (E.conv φ)) (hb : ∃ C, ∀ h, |E.conv φ h| ≤ C * ‖h‖ ^ 2)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : IntervalIntegrable (fun r => E.lin ν (w r) φ + E.conv φ (u r)) volume s t := by
  obtain ⟨C, hC⟩ := hb
  have m1 : MemLp w 2 (volume.restrict (Ioc s t)) := (hu.square_integrable t).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left hs) le_rfl)
  have lift : ∀ᵐ r ∂volume.restrict (Ioc s t), E.emb (w r) = u r :=
    ae_restrict_of_ae_restrict_of_subset (fun r hr => lt_of_le_of_lt hs hr.1) hu.lift
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  refine Integrable.add ?_ ?_
  · have h : MemLp (fun r => E.lin ν (w r) φ) 2 (volume.restrict (Ioc s t)) := by
      let ℓ : V →L[ℝ] ℝ := (-ν) • E.dir.flip φ - E.prod.flip φ + E.skw.flip φ
      exact ℓ.comp_memLp' m1
    exact h.integrable (by norm_num)
  · have hsq : Integrable (fun r => |C| * (‖E.emb‖ ^ 2 * ‖w r‖ ^ 2)) (volume.restrict (Ioc s t)) := (m1.integrable_norm_pow (by norm_num)).const_mul _ |>.const_mul _
    have hm : AEStronglyMeasurable (fun r => E.conv φ (u r)) (volume.restrict (Ioc s t)) := by
      refine (hc.comp_aestronglyMeasurable (E.emb.continuous.comp_aestronglyMeasurable m1.aestronglyMeasurable)).congr ?_
      filter_upwards [lift] with r hr
      simp only [Function.comp, hr]
    refine hsq.mono' hm ?_
    filter_upwards [lift] with r hr
    have h1 : ‖u r‖ ≤ ‖E.emb‖ * ‖w r‖ := by rw [← hr]; exact E.emb.le_opNorm _
    have h2 : ‖u r‖ ^ 2 ≤ ‖E.emb‖ ^ 2 * ‖w r‖ ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [Real.norm_eq_abs]
    calc |E.conv φ (u r)| ≤ C * ‖u r‖ ^ 2 := hC _
      _ ≤ |C| * ‖u r‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
      _ ≤ |C| * (‖E.emb‖ ^ 2 * ‖w r‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)

/-- **The equation holds for limits of test fields.** -/
theorem equation_near {ν : ℝ} {u : ℝ → H} {w : ℝ → V} (hu : E.IsSolution ν u w) {φ : V} (hφ : E.Near φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    inner ℝ (u t) (E.emb φ) - inner ℝ (u s) (E.emb φ) = ∫ r in s..t, (E.lin ν (w r) φ + E.conv φ (u r)) := by
  obtain ⟨C, hC, hlin⟩ := exists_lin_bound E ν
  have m1 : MemLp w 2 (volume.restrict (Ioc s t)) := (hu.square_integrable t).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left hs) le_rfl)
  have lift : ∀ᵐ r ∂volume.restrict (Ioc s t), E.emb (w r) = u r :=
    ae_restrict_of_ae_restrict_of_subset (fun r hr => lt_of_le_of_lt hs hr.1) hu.lift
  have i1 : Integrable (fun r => ‖w r‖ ^ 2) (volume.restrict (Ioc s t)) := m1.integrable_norm_pow (by norm_num)
  set A := ∫ r in Ioc s t, ‖w r‖ ^ 2 with hA
  have hA0 : 0 ≤ A := integral_nonneg fun r => sq_nonneg _
  set K := ‖u t‖ * ‖E.emb‖ + ‖u s‖ * ‖E.emb‖ + (C * (A + (t - s)) + A) with hK
  have hK0 : 0 ≤ K := by have := sub_nonneg.2 hst; positivity
  have key : ∀ ε > 0, |(inner ℝ (u t) (E.emb φ) - inner ℝ (u s) (E.emb φ)) - ∫ r in s..t, (E.lin ν (w r) φ + E.conv φ (u r))| ≤ K * ε := fun ε hε => by
    obtain ⟨φ', h1, h2, h3⟩ := hφ.approx ε hε
    have e := hu.equation φ' h1 s t hs hst
    have j1 := integrableOn_right hu (E.conv_continuous φ' h1) (E.conv_bound φ' h1) hs hst
    have j2 := integrableOn_right hu hφ.cont hφ.bound hs hst
    have e2 : (inner ℝ (u t) (E.emb φ) - inner ℝ (u s) (E.emb φ)) - ∫ r in s..t, (E.lin ν (w r) φ + E.conv φ (u r)) =
        -(inner ℝ (u t) (E.emb (φ' - φ))) + inner ℝ (u s) (E.emb (φ' - φ)) +
          ∫ r in s..t, ((E.lin ν (w r) φ' + E.conv φ' (u r)) - (E.lin ν (w r) φ + E.conv φ (u r))) := by
      rw [intervalIntegral.integral_sub j1 j2, ← e, map_sub, inner_sub_right, inner_sub_right]; ring
    have b0 : ∀ h : H, |inner ℝ h (E.emb (φ' - φ))| ≤ ‖h‖ * ‖E.emb‖ * ε := fun h =>
      (abs_real_inner_le_norm _ _).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((E.emb.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) (norm_nonneg _))
    have b1 : |∫ r in s..t, ((E.lin ν (w r) φ' + E.conv φ' (u r)) - (E.lin ν (w r) φ + E.conv φ (u r)))| ≤ (C * (A + (t - s)) + A) * ε := by
      have g : ∀ᵐ r ∂volume.restrict (Ioc s t), ‖(E.lin ν (w r) φ' + E.conv φ' (u r)) - (E.lin ν (w r) φ + E.conv φ (u r))‖ ≤ ε * (C * (‖w r‖ ^ 2 + 1) + ‖w r‖ ^ 2) := by
        filter_upwards [lift] with r hr
        have c1 := hlin (w r) (φ' - φ)
        rw [lin_sub] at c1
        have c2 := h3 (w r)
        rw [hr] at c2
        have c3 : ‖w r‖ ≤ ‖w r‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖w r‖ - 1)]
        have c4 : C * ‖w r‖ * ‖φ' - φ‖ ≤ C * (‖w r‖ ^ 2 + 1) * ε := by gcongr
        rw [Real.norm_eq_abs, show (E.lin ν (w r) φ' + E.conv φ' (u r)) - (E.lin ν (w r) φ + E.conv φ (u r)) =
          (E.lin ν (w r) φ' - E.lin ν (w r) φ) + (E.conv φ' (u r) - E.conv φ (u r)) by ring]
        exact (abs_add_le _ _).trans (by linarith)
      have i2 : Integrable (fun r => ε * (C * (‖w r‖ ^ 2 + 1) + ‖w r‖ ^ 2)) (volume.restrict (Ioc s t)) := (((i1.add (integrable_const _)).const_mul C).add i1).const_mul ε
      rw [intervalIntegral.integral_of_le hst, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le i2 g).trans (le_of_eq ?_)
      have i3 : Integrable (fun r => C * (‖w r‖ ^ 2 + 1)) (volume.restrict (Ioc s t)) := (i1.add (integrable_const _)).const_mul C
      rw [integral_const_mul, integral_add i3 i1, integral_const_mul, integral_add i1 (integrable_const _), integral_const, ← hA]
      simp [Measure.real, ENNReal.toReal_ofReal (sub_nonneg.2 hst)]
      ring
    rw [e2]
    have t1 := abs_add_le (-(inner ℝ (u t) (E.emb (φ' - φ))) + inner ℝ (u s) (E.emb (φ' - φ)))
      (∫ r in s..t, ((E.lin ν (w r) φ' + E.conv φ' (u r)) - (E.lin ν (w r) φ + E.conv φ (u r))))
    have t2 := abs_add_le (-(inner ℝ (u t) (E.emb (φ' - φ)))) (inner ℝ (u s) (E.emb (φ' - φ)))
    rw [abs_neg] at t2
    have t3 := b0 (u t)
    have t4 := b0 (u s)
    rw [hK]
    linarith
  have hz : |(inner ℝ (u t) (E.emb φ) - inner ℝ (u s) (E.emb φ)) - ∫ r in s..t, (E.lin ν (w r) φ + E.conv φ (u r))| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := key (ε / (K + 1)) (by positivity)
    have h' : K * (ε / (K + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hz (abs_nonneg _)))

/-- **Solutions are solutions with more test fields.** -/
theorem isSolution_extend {T : Submodule ℝ V} {hle : E.test ≤ T} {hT : ∀ φ ∈ T, E.Near φ} {ν : ℝ} {u : ℝ → H} {w : ℝ → V} (hu : E.IsSolution ν u w) :
    (E.extend T hle hT).IsSolution ν u w where
  weakly_continuous := hu.weakly_continuous
  bounded := hu.bounded
  initial := hu.initial
  lift := hu.lift
  square_integrable := hu.square_integrable
  equation φ hφ s t hs hst := equation_near hu (hT φ hφ) hs hst
  energy_initial := hu.energy_initial
  energy := hu.energy

theorem stable_of_extend {T : Submodule ℝ V} {hle : E.test ≤ T} {hT : ∀ φ ∈ T, E.Near φ} {ν : ℝ} (h : (E.extend T hle hT).Stable ν) : E.Stable ν := by
  refine ⟨fun ε hε => ?_, fun u w hu => h.2 u w (isSolution_extend hu)⟩
  obtain ⟨δ, hδ, h'⟩ := h.1 ε hε
  exact ⟨δ, hδ, fun u w hu => h' u w (isSolution_extend hu)⟩

end ShearStability.Abstract.EnergySystem
