-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Forms
public import ShearStability.Concrete.TestPairs
public import ShearStability.Concrete.Solutions

/-!
# The right side of the equation is integrable in time, in every domain
-/

@[expose] public section

namespace ShearStability.LocalEq

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

theorem hasCompactSupport_gradient' {Φ : Point → Vec} (hc : HasCompactSupport Φ) : HasCompactSupport (gradient Φ) := by
  refine HasCompactSupport.intro hc fun p hp => ?_
  ext ⟨j, i⟩
  have h : (fun x => Φ x i) =ᶠ[𝓝 p] fun _ => 0 := (notMem_tsupport_iff_eventuallyEq.1 hp).mono fun x hx => by simp [hx]
  simp only [gradient_apply, partialD]
  rw [h.fderiv_eq]
  simp

/-- A test field and its gradient are square integrable on the box, and the gradient is bounded there. This includes the domains without
periods. -/
theorem testField_bounds {D : Domain} {Φ : Point → Vec} (hΦ : IsTestField D Φ) : MemLp Φ 2 D.boxMeasure ∧
    MemLp (gradient Φ) 2 D.boxMeasure ∧ ∃ C, 0 ≤ C ∧ ∀ p ∈ D.cell, ‖gradient Φ p‖ ≤ C := by
  have hcont := continuous_gradient hΦ.smooth
  have hcompact : HasCompactSupport Φ → MemLp Φ 2 D.boxMeasure ∧ MemLp (gradient Φ) 2 D.boxMeasure ∧
      ∃ C, 0 ≤ C ∧ ∀ p ∈ D.cell, ‖gradient Φ p‖ ≤ C := fun hc => by
    have hc' := hasCompactSupport_gradient' hc
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hc'
    exact ⟨(hΦ.smooth.continuous.memLp_of_hasCompactSupport hc).restrict _, (hcont.memLp_of_hasCompactSupport hc').restrict _,
      C, (norm_nonneg _).trans (hC 0), fun p _ => hC p⟩
  have hrep := hΦ.repeats
  by_cases hper : D.IsPeriodic
  · exact ⟨(hΦ.memLp hper).1, (hΦ.memLp hper).2, exists_bound_of_continuous hper hcont⟩
  · cases D with
    | channel Lx Lz => exact absurd trivial hper
    | pipe Lx => exact absurd trivial hper
    | infiniteChannel => exact hcompact hrep
    | infinitePipe => exact hcompact hrep

theorem isBilinearDensity_stress' {D : Domain} {Φ : Point → Vec} (hΦ : IsTestField D Φ) :
    ∃ C, 0 ≤ C ∧ IsBilinearDensity D.boxMeasure (stressDensity Φ) C := by
  have hcont := continuous_gradient hΦ.smooth
  obtain ⟨-, -, C, hC, hbd⟩ := testField_bounds hΦ
  refine ⟨9 * C, by positivity, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p e e' f
    simp only [stressDensity, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  · intro p c e f
    simp only [stressDensity, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  · intro p e f f'
    simp only [stressDensity, PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · intro p c e f
    simp only [stressDensity, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm c]
  · filter_upwards [D.ae_mem_cell] with p hp e f
    calc |stressDensity Φ p e f| ≤ ∑ l, |∑ i, e i * f l * gradient Φ p (l, i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, ∑ i, |e i * f l * gradient Φ p (l, i)| :=
        Finset.sum_le_sum fun l _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin 3, ∑ _i : Fin 3, ‖e‖ * ‖f‖ * C := by
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (abs_component_le e i) (abs_component_le f l) (abs_nonneg _) (norm_nonneg _))
          ((abs_component_le _ _).trans (hbd p hp)) (abs_nonneg _) (by positivity)
      _ = 9 * C * (‖e‖ * ‖f‖) := by simp; ring
  · intro f g
    refine Finset.aestronglyMeasurable_fun_sum _ fun l _ => Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    refine ((aestronglyMeasurable_component f i).mul (aestronglyMeasurable_component g l)).mul ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (l, i)).continuous.comp hcont).aestronglyMeasurable

/-- The linearized operator tested with a fixed pair is a bounded linear functional. -/
theorem exists_linearForm (F : ShearFlow) (hF : F.Admissible) (ν : ℝ) (Ψ : Pair F.domain) :
    ∃ Λ : Pair F.domain →L[ℝ] ℝ, ∀ w, Λ w = F.linearForm ν w Ψ := by
  obtain ⟨C₀, hC₀, h₀⟩ := F.isBilinearDensity_symm hF
  obtain ⟨C₁, hC₁, h₁⟩ := F.isBilinearDensity_advection hF
  obtain ⟨C₂, hC₂, h₂⟩ := F.isBilinearDensity_tilt hF
  obtain ⟨B₀, hB₀⟩ := h₀.exists_form hC₀
  obtain ⟨B₁, hB₁⟩ := h₁.exists_form hC₁
  obtain ⟨B₂, hB₂⟩ := h₂.exists_form hC₂
  let fst := WithLp.fstL 2 ℝ (L2Vec F.domain) (L2Mat F.domain)
  let snd := WithLp.sndL 2 ℝ (L2Vec F.domain) (L2Mat F.domain)
  refine ⟨(-ν) • (innerSL ℝ Ψ.snd).comp snd - (B₀.flip Ψ.fst).comp fst + ((B₁.flip Ψ.fst).comp snd + (B₂.flip Ψ.fst).comp fst),
    fun w => ?_⟩
  have hi₀ := h₀.integrable w.fst Ψ.fst
  have hi₁ := h₁.integrable w.snd Ψ.fst
  have hi₂ := h₂.integrable w.fst Ψ.fst
  have hi : Integrable (fun p => inner ℝ (w.snd p) (Ψ.snd p)) F.domain.boxMeasure := L2.integrable_inner w.snd Ψ.snd
  have hval : (-ν • (innerSL ℝ Ψ.snd).comp snd - (B₀.flip Ψ.fst).comp fst
      + ((B₁.flip Ψ.fst).comp snd + (B₂.flip Ψ.fst).comp fst)) w
      = -ν * inner ℝ Ψ.snd w.snd - B₀ w.fst Ψ.fst + (B₁ w.snd Ψ.fst + B₂ w.fst Ψ.fst) := rfl
  rw [hval, hB₀, hB₁, hB₂, real_inner_comm, L2.inner_def, ← integral_const_mul, ← integral_sub (hi.const_mul (-ν)) hi₀,
    ← integral_add hi₁ hi₂]
  refine (integral_add ((hi.const_mul (-ν)).sub hi₀) (hi₁.add hi₂)).symm.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
  simp only [ShearFlow.linearDensity, ShearFlow.symmDensity, ShearFlow.advectionDensity, ShearFlow.tiltDensity, ShearFlow.shear,
    inner_eq_sum_mul, Pi.add_apply, Pi.sub_apply]
  ring

/-- The right side of the equation of a solution. -/
noncomputable def rhs (F : ShearFlow) (ν : ℝ) (Φ : Point → Vec) (f : L2Vec F.domain) (G : L2Mat F.domain) : ℝ :=
  ∫ p, (F.linearDensity ν (f p) (G p) (Φ p) (gradient Φ p) p + ShearFlow.convectionDensity Φ (f p) p) ∂F.domain.boxMeasure

theorem rhs_split (F : ShearFlow) (hF : F.Admissible) (ν : ℝ) {Φ : Point → Vec} (hΦ : IsTestField F.domain Φ) (f : L2Vec F.domain)
    (G : L2Mat F.domain) : rhs F ν Φ f G = ∫ p, F.linearDensity ν (f p) (G p) (Φ p) (gradient Φ p) p ∂F.domain.boxMeasure
      + ∫ p, ShearFlow.convectionDensity Φ (f p) p ∂F.domain.boxMeasure := by
  obtain ⟨h₁, h₂, -⟩ := testField_bounds hΦ
  obtain ⟨C, -, hb⟩ := isBilinearDensity_stress' hΦ
  refine integral_add ?_ (hb.integrable f f)
  refine (F.integrable_linearDensity hF ν (WithLp.toLp 2 (f, G)) (WithLp.toLp 2 (h₁.toLp Φ, h₂.toLp (gradient Φ)))).congr ?_
  filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with p hp hq
  change F.linearDensity ν (f p) (G p) (h₁.toLp Φ p) (h₂.toLp (gradient Φ) p) p = _
  rw [hp, hq]

theorem exists_rhs_forms (F : ShearFlow) (hF : F.Admissible) (ν : ℝ) {Φ : Point → Vec} (hΦ : IsTestField F.domain Φ) :
    ∃ (Λ : Pair F.domain →L[ℝ] ℝ) (B : L2Vec F.domain →L[ℝ] L2Vec F.domain →L[ℝ] ℝ),
      ∀ f G, rhs F ν Φ f G = Λ (WithLp.toLp 2 (f, G)) + B f f := by
  obtain ⟨h₁, h₂, -⟩ := testField_bounds hΦ
  obtain ⟨C, hC, hb⟩ := isBilinearDensity_stress' hΦ
  obtain ⟨B, hB⟩ := hb.exists_form hC
  obtain ⟨Λ, hΛ⟩ := exists_linearForm F hF ν (WithLp.toLp 2 (h₁.toLp Φ, h₂.toLp (gradient Φ)))
  refine ⟨Λ, B, fun f G => ?_⟩
  rw [rhs_split F hF ν hΦ, hΛ, hB]
  refine congrArg₂ (· + ·) (integral_congr_ae ?_) rfl
  filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with p hp hq
  change _ = F.linearDensity ν (f p) (G p) (h₁.toLp Φ p) (h₂.toLp (gradient Φ) p) p
  rw [hp, hq]

/-- The right side of the equation is integrable on every bounded interval of times. -/
theorem intervalIntegrable_rhs (F : ShearFlow) (hF : F.Admissible) {ν : ℝ} {u : ℝ → L2Vec F.domain} {G : ℝ → L2Mat F.domain}
    (hu : F.IsLerayHopf ν u G) {Φ : Point → Vec} (hΦ : IsTestField F.domain Φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => rhs F ν Φ (u r) (G r)) volume s t := by
  obtain ⟨Λ, B, hrhs⟩ := exists_rhs_forms F hF ν hΦ
  obtain ⟨C, hC⟩ := hu.bounded t
  have hum : AEStronglyMeasurable u (volume.restrict (Ioc 0 t)) := aestronglyMeasurable_of_weaklyContinuousOn hu.weakly_continuous t
  have hbound : ∀ᵐ r ∂volume.restrict (Ioc 0 t), ‖u r‖ ≤ C :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hC r (Ioc_subset_Icc_self hr)
  have hui : Integrable u (volume.restrict (Ioc 0 t)) := Integrable.of_bound hum C hbound
  have hGi : Integrable G (volume.restrict (Ioc 0 t)) := (hu.gradient_L2 t).integrable one_le_two
  have hΛ : Integrable (fun r => Λ (WithLp.toLp 2 (u r, G r))) (volume.restrict (Ioc 0 t)) :=
    Λ.integrable_comp ((WithLp.prodContinuousLinearEquiv 2 ℝ (L2Vec F.domain) (L2Mat F.domain)).symm.toContinuousLinearMap.integrable_comp
      (hui.prodMk hGi))
  have hB : Integrable (fun r => B (u r) (u r)) (volume.restrict (Ioc 0 t)) := by
    have hcont : Continuous fun f => B f f := B.continuous.clm_apply continuous_id
    refine Integrable.of_bound (hcont.comp_aestronglyMeasurable hum) (‖B‖ * C * C) (hbound.mono fun r hr => ?_)
    refine (B.le_opNorm₂ (u r) (u r)).trans ?_
    have hC' : 0 ≤ C := (norm_nonneg _).trans hr
    gcongr
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  have hall : IntegrableOn (fun r => rhs F ν Φ (u r) (G r)) (Ioc 0 t) :=
    (hΛ.add hB).congr (Eventually.of_forall fun r => (hrhs (u r) (G r)).symm)
  exact hall.mono_set (Ioc_subset_Ioc_left hs)

end ShearStability.LocalEq
