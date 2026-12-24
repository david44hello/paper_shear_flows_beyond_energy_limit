-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Place
public import ShearStability.Periods.WinForm

/-!
# The same base flow in domains with other periods: general facts
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {F : ShearFlow} {D : Domain}

theorem ShearFlow.withDomain_admissible (hF : F.Admissible) (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe) :
    (F.withDomain D).Admissible where
  periods := hD
  smooth_channel h := hF.smooth_channel fun h' => h (hk.2 h')
  smooth_pipe h := hF.smooth_pipe (hk.1 h)
  shear_channel h := hF.shear_channel fun h' => h (hk.2 h')
  shear_pipe h := hF.shear_pipe (hk.1 h)
  no_rotation_pipe h := hF.no_rotation_pipe (hk.1 h)

theorem withDomain_base (hk : D.IsPipe ↔ F.domain.IsPipe) : (F.withDomain D).base = F.base := by
  obtain ⟨C, P, q⟩ := F
  cases D <;> cases C <;> first | rfl | exact absurd hk (by simp [Domain.IsPipe])

/-- The production is a bounded form on the energy space, with a bound that does not depend on the periods. -/
theorem exists_production_bound (hF : F.Admissible) : ∃ S, 0 ≤ S ∧ ∀ D : Domain, D.PosPeriods → (D.IsPipe ↔ F.domain.IsPipe) →
    ∀ f : L2Vec D, |(F.withDomain D).production f| ≤ S * ‖f‖ ^ 2 := by
  obtain ⟨S, hS0, hS⟩ := F.exists_gradient_bound hF
  refine ⟨3 * S, by positivity, fun D hD hk f => ?_⟩
  have hreg : D.region = F.domain.region := by
    ext p
    obtain ⟨C, P, q⟩ := F
    cases D <;> cases C <;> first | rfl | exact absurd hk (by simp [Domain.IsPipe])
  have hf : Integrable (fun p => ‖f p‖ ^ 2) D.boxMeasure := (Lp.memLp f).integrable_norm_pow (by norm_num)
  have h1 : ‖f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂D.boxMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun p => real_inner_self_eq_norm_sq _)
  rw [h1, ← integral_const_mul]
  change ‖∫ p, (F.withDomain D).productionDensity (f p) p ∂D.boxMeasure‖ ≤ _
  refine (norm_integral_le_of_norm_le (hf.const_mul (3 * S)) ?_)
  filter_upwards [D.ae_mem_cell] with p hp
  have hp' : p ∈ F.domain.region := hreg ▸ D.cell_subset_region hp
  rw [ShearFlow.productionDensity, withDomain_base hk, Real.norm_eq_abs, abs_mul]
  have h2 : |∑ j, f p j * partialD j F.base p| ≤ 3 * S * ‖f p‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |f p j * partialD j F.base p| ≤ ∑ _j : Fin 3, ‖f p‖ * S := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul (abs_component_le _ j) (hS p hp' j) (abs_nonneg _) (norm_nonneg _)
      _ = 3 * S * ‖f p‖ := by simp; ring
  calc |f p 0| * |∑ j, f p j * partialD j F.base p| ≤ ‖f p‖ * (3 * S * ‖f p‖) :=
        mul_le_mul (abs_component_le _ 0) h2 (abs_nonneg _) (norm_nonneg _)
    _ = 3 * S * ‖f p‖ ^ 2 := by ring

theorem continuous_production (hF : F.Admissible) (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe) :
    Continuous (F.withDomain D).production := by
  obtain ⟨C, hC, h⟩ := (F.withDomain D).isBilinearDensity_symm (ShearFlow.withDomain_admissible hF hD hk)
  obtain ⟨B, hB⟩ := h.exists_form hC
  have h1 : (F.withDomain D).production = fun f => B f f := by
    funext f
    rw [hB, ShearFlow.production]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [ShearFlow.productionDensity, ShearFlow.symmDensity, ShearFlow.shear]
    ring
  rw [h1]
  exact B.continuous.clm_apply continuous_id

theorem Domain.windowVol_pos (C : Domain) {L : ℝ} (hL : 0 < L) : 0 < C.windowVol L := by
  cases C <;> simp only [Domain.windowVol] <;> positivity

theorem Domain.measurableSet_places (D : Domain) : MeasurableSet D.places := by
  cases D
  · exact measurableSet_Ioc.prod measurableSet_Ioc
  · exact measurableSet_Ioc.prod measurableSet_Ioc
  · exact MeasurableSet.univ
  · exact MeasurableSet.univ.prod measurableSet_Ioc

/-- The energy form is continuous. -/
theorem continuous_energyForm (hF : F.Admissible) (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe) (ν : ℝ) :
    Continuous fun w : Pair D => (F.withDomain D).energyForm ν w :=
  (continuous_const.mul ((WithLp.sndL 2 ℝ (L2Vec D) (L2Mat D)).continuous.norm.pow 2)).add
    ((continuous_production hF hD hk).comp (WithLp.fstL 2 ℝ (L2Vec D) (L2Mat D)).continuous)

end ShearStability
