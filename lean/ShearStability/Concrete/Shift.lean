-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Forms
public import ShearStability.Concrete.NormalMean
public import ShearStability.Concrete.StreamField
public import ShearStability.Concrete.WallCutoff
public import ShearStability.Concrete.WallLayer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The shifted profile (Lemma 3 of the paper), and a field that takes energy from the shear
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-! ## Densities in terms of the slope along the wall coordinate -/

/-- The component along `∇s`, where `s` is the wall coordinate. -/
noncomputable def Domain.normalPart (D : Domain) (f : Vec) (p : Point) : ℝ := ∑ j, f j * partialD j D.wallCoord p

theorem Domain.normalPart_meanFlow (D : Domain) (Q : ℝ → ℝ) (p : Point) : D.normalPart (D.meanFlow Q p) p = 0 := by
  rw [normalPart, Fin.sum_univ_three, D.meanFlow_one, D.meanFlow_two, D.partialD_zero_wallCoord]
  ring

theorem Domain.normalPart_add_smul (D : Domain) (f g : Vec) (a : ℝ) (p : Point) :
    D.normalPart (f + a • g) p = D.normalPart f p + a * D.normalPart g p := by
  simp only [normalPart, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Domain.abs_normalPart_le (D : Domain) (f : Vec) {p : Point} (hp : p ∈ D.region) :
    |D.normalPart f p| ≤ 12 * ‖f‖ := by
  calc |D.normalPart f p| ≤ ∑ j, |f j * partialD j D.wallCoord p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, ‖f‖ * 4 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul (abs_component_le f j) (D.abs_partialD_wallCoord_le hp j) (abs_nonneg _) (norm_nonneg _)
    _ = 12 * ‖f‖ := by simp; ring

/-- The slope of the profile, one-sided at the ends of its interval. -/
noncomputable def ShearFlow.slope (F : ShearFlow) (s : ℝ) : ℝ := derivWithin F.profile F.domain.profileInterval s

/-- The slope of the profile with the cut-off. -/
noncomputable def ShearFlow.cutSlope (F : ShearFlow) (δ s : ℝ) : ℝ :=
  derivWithin (F.cutProfile δ) F.domain.profileInterval s

theorem ShearFlow.continuousOn_slope (F : ShearFlow) (hF : F.Admissible) :
    ContinuousOn F.slope F.domain.profileInterval :=
  (F.contDiffOn_profile hF).continuousOn_derivWithin F.domain.uniqueDiffOn_profileInterval (by simp)

theorem ShearFlow.continuousOn_cutSlope (F : ShearFlow) (hF : F.Admissible) (δ : ℝ) :
    ContinuousOn (F.cutSlope δ) F.domain.profileInterval :=
  (F.contDiffOn_cutProfile hF δ).continuousOn_derivWithin F.domain.uniqueDiffOn_profileInterval (by simp)

theorem ShearFlow.sum_partialD_base (F : ShearFlow) (hF : F.Admissible) (f : Vec) {p : Point}
    (hp : p ∈ F.domain.region) :
    ∑ j, f j * partialD j F.base p = F.slope (F.domain.wallCoord p) * F.domain.normalPart f p := by
  rw [Domain.normalPart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F.partialD_base hF hp, slope]
  ring

theorem ShearFlow.productionDensity_eq (F : ShearFlow) (hF : F.Admissible) (f : Vec) {p : Point}
    (hp : p ∈ F.domain.region) :
    F.productionDensity f p = f 0 * (F.slope (F.domain.wallCoord p) * F.domain.normalPart f p) := by
  rw [productionDensity, F.sum_partialD_base hF f hp]

theorem ShearFlow.convectionDensity_meanFlow (F : ShearFlow) (hF : F.Admissible) (δ : ℝ) (f : Vec) {p : Point}
    (hp : p ∈ F.domain.region) : convectionDensity (F.domain.meanFlow (F.cutProfile δ)) f p =
      f 0 * (F.cutSlope δ (F.domain.wallCoord p) * F.domain.normalPart f p) := by
  have h := gradient_meanFlow (F.contDiffOn_cutProfile hF δ) hp
  simp only [convectionDensity, Domain.normalPart, Fin.sum_univ_three, (h _).1, (h _).2.1, (h _).2.2, cutSlope]
  ring

theorem ShearFlow.rotation_mul_component (F : ShearFlow) (hF : F.Admissible) (f : Vec) (p : Point) :
    F.rotation * f 1 = F.rotation * F.domain.normalPart f p := by
  have hrot := hF.no_rotation_pipe
  have hch : f 1 = ∑ j, f j * partialD j (fun p : Point => p.2.1) p := by
    simp only [partialD_snd_fst, Fin.sum_univ_three]
    simp [axis]
  obtain ⟨D, P, q⟩ := F
  cases D with
  | channel Lx Lz => exact congrArg (q * ·) hch
  | pipe Lx =>
    have hq : q = 0 := hrot trivial
    simp [hq]
  | infiniteChannel => exact congrArg (q * ·) hch
  | infinitePipe =>
    have hq : q = 0 := hrot trivial
    simp [hq]

/-! ## The mean flow with the cut-off -/

section MeanFlow

variable (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) {δ : ℝ}

include hF hper

theorem ShearFlow.isTestField_cut (hδ : 0 < δ) : IsTestField F.domain (F.domain.meanFlow (F.cutProfile δ)) :=
  isTestField_meanFlow hper (F.contDiffOn_cutProfile hF δ) (half_pos hδ) fun s hs => by
    rw [cutProfile, F.domain.cutoff_eq_zero hδ hs, zero_mul]

/-- The symmetric production form of `w` and the mean flow vanishes. -/
theorem ShearFlow.integral_symm_meanFlow (δ : ℝ) {w : Pair F.domain} (hw : w ∈ spaceV F.domain) :
    ∫ p, (F.domain.meanFlow (F.cutProfile δ) p 0 * ∑ j, w.fst p j * partialD j F.base p
      + w.fst p 0 * ∑ j, F.domain.meanFlow (F.cutProfile δ) p j * partialD j F.base p) / 2
        ∂F.domain.boxMeasure = 0 := by
  rw [← integral_normal_eq_zero F.domain hF.periods hper (τ := fun s => F.cutProfile δ s * F.slope s / 2)
    (((F.contDiffOn_cutProfile hF δ).continuousOn.mul (F.continuousOn_slope hF)).div_const 2) hw]
  refine integral_congr_ae ?_
  filter_upwards [F.domain.ae_mem_cell] with p hp
  have hreg := F.domain.cell_subset_region hp
  rw [F.sum_partialD_base hF _ hreg, F.sum_partialD_base hF _ hreg, F.domain.normalPart_meanFlow,
    F.domain.meanFlow_zero]
  change _ = _ * F.domain.normalPart _ p
  ring

/-- The skew form of `w` and the mean flow vanishes. -/
theorem ShearFlow.skewForm_meanFlow (hδ : 0 < δ) {w : Pair F.domain} (hw : w ∈ spaceV F.domain) {G : Pair F.domain}
    (hG : G.fst =ᵐ[F.domain.boxMeasure] F.domain.meanFlow (F.cutProfile δ)) : F.skewForm w G = 0 := by
  have htest := F.isTestField_cut hF hper hδ
  have hmem := (htest.memLp hper).2
  obtain ⟨B, hB, hskew⟩ := F.exists_skewForm hF hper
  let K : Pair F.domain := WithLp.toLp 2 (G.fst, hmem.toLp _)
  have hK : K.snd =ᵐ[F.domain.boxMeasure] gradient (F.domain.meanFlow (F.cutProfile δ)) := hmem.coeFn_toLp
  have hKV : K ∈ spaceV F.domain :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, htest, hG, hK⟩)
  have hGK : F.skewForm w G = F.skewForm w K := by
    rw [← hB, ← hB]
    rfl
  rw [hGK, hskew w hw K hKV, neg_eq_zero, ← integral_normal_eq_zero F.domain hF.periods hper
    (τ := fun s => F.cutProfile δ s * F.slope s / 2 - F.rotation * F.cutProfile δ s)
    ((((F.contDiffOn_cutProfile hF δ).continuousOn.mul (F.continuousOn_slope hF)).div_const 2).sub
      (continuousOn_const.mul (F.contDiffOn_cutProfile hF δ).continuousOn)) hw]
  refine integral_congr_ae ?_
  filter_upwards [F.domain.ae_mem_cell, hG, hK] with p hp h₁ h₂
  have hreg := F.domain.cell_subset_region hp
  have hgrad := gradient_meanFlow (F.contDiffOn_cutProfile hF δ) hreg 0
  have h₁' : K.fst p = F.domain.meanFlow (F.cutProfile δ) p := h₁
  rw [h₁', h₂, F.sum_partialD_base hF _ hreg, F.sum_partialD_base hF _ hreg, F.domain.normalPart_meanFlow,
    F.domain.meanFlow_zero, F.domain.meanFlow_one, Fin.sum_univ_three, hgrad.1, hgrad.2.1, hgrad.2.2,
    F.domain.partialD_zero_wallCoord]
  have hrot := F.rotation_mul_component hF (w.fst p) p
  change _ = _ * F.domain.normalPart _ p
  linear_combination (-F.cutProfile δ (F.domain.wallCoord p)) * hrot

/-- The nonlinear term tested with the mean flow does not change if a multiple of the mean flow is added. -/
theorem ShearFlow.convection_add_meanFlow (hδ : 0 < δ) {w : Pair F.domain} (hw : w ∈ spaceV F.domain)
    {G : L2Vec F.domain} (hG : G =ᵐ[F.domain.boxMeasure] F.domain.meanFlow (F.cutProfile δ)) (a : ℝ) :
    convection F.domain (F.domain.meanFlow (F.cutProfile δ)) (w.fst + a • G)
      = convection F.domain (F.domain.meanFlow (F.cutProfile δ)) w.fst := by
  have htest := F.isTestField_cut hF hper hδ
  rw [← sub_eq_zero, convection, convection, ← integral_sub (integrable_convectionDensity hper htest _)
    (integrable_convectionDensity hper htest _), ← integral_normal_eq_zero F.domain hF.periods hper
    (τ := fun s => a * F.cutProfile δ s * F.cutSlope δ s)
    ((continuousOn_const.mul (F.contDiffOn_cutProfile hF δ).continuousOn).mul (F.continuousOn_cutSlope hF δ)) hw]
  refine integral_congr_ae ?_
  filter_upwards [F.domain.ae_mem_cell, hG, Lp.coeFn_add w.fst (a • G), Lp.coeFn_smul a G] with p hp h₁ h₂ h₃
  have hreg := F.domain.cell_subset_region hp
  rw [h₂, Pi.add_apply, h₃, Pi.smul_apply, h₁, F.convectionDensity_meanFlow hF δ _ hreg,
    F.convectionDensity_meanFlow hF δ _ hreg, F.domain.normalPart_add_smul, F.domain.normalPart_meanFlow]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, F.domain.meanFlow_zero]
  change _ = _ * F.domain.normalPart _ p
  ring

/-- Hopf's estimate: the cut-off changes the production by a small multiple of the dissipation. -/
theorem ShearFlow.abs_production_sub_convection_le (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ s ∈ F.domain.profileInterval, |F.slope s - F.cutSlope δ s| ≤ K / δ) {w : Pair F.domain}
    (hw : w ∈ spaceV F.domain) :
    |F.production w.fst - convection F.domain (F.domain.meanFlow (F.cutProfile δ)) w.fst|
      ≤ 48 * K * δ * ‖w.snd‖ ^ 2 := by
  have htest := F.isTestField_cut hF hper hδ
  obtain ⟨B, -, hB, -⟩ := F.exists_productionForm hF hper
  obtain ⟨C, -, hsymm⟩ := F.isBilinearDensity_symm hF
  have hcont : Continuous F.production := by
    rw [← funext hB]
    exact B.continuous.clm_apply continuous_id
  have hfst : Continuous fun w : Pair F.domain => w.fst :=
    (WithLp.fstL 2 ℝ (L2Vec F.domain) (L2Mat F.domain)).continuous
  have hsnd : Continuous fun w : Pair F.domain => w.snd :=
    (WithLp.sndL 2 ℝ (L2Vec F.domain) (L2Mat F.domain)).continuous
  refine spaceV_induction (P := fun w => |F.production w.fst - convection F.domain
    (F.domain.meanFlow (F.cutProfile δ)) w.fst| ≤ 48 * K * δ * ‖w.snd‖ ^ 2) ?_ (fun w φ hφ h₁ h₂ => ?_) hw
  · exact isClosed_le ((hcont.comp hfst).sub ((continuous_convection hper htest).comp hfst)).abs
      (continuous_const.mul (hsnd.norm.pow 2))
  have hint : Integrable (fun p => F.productionDensity (w.fst p) p) F.domain.boxMeasure := by
    refine (hsymm.integrable w.fst w.fst).congr (Eventually.of_forall fun p => ?_)
    simp only [symmDensity, productionDensity, shear]
    ring
  rw [production, convection, ← integral_sub hint (integrable_convectionDensity hper htest _)]
  have hpoint : ∀ᵐ p ∂F.domain.boxMeasure, ‖F.productionDensity (w.fst p) p
      - convectionDensity (F.domain.meanFlow (F.cutProfile δ)) (w.fst p) p‖ₑ
        ≤ (F.domain.layer δ).indicator (fun p => ENNReal.ofReal (12 * K / δ) * ‖φ p‖ₑ ^ 2) p := by
    filter_upwards [F.domain.ae_mem_cell, h₁] with p hp h₁
    have hreg := F.domain.cell_subset_region hp
    rw [F.productionDensity_eq hF _ hreg, F.convectionDensity_meanFlow hF δ _ hreg, h₁]
    have e : φ p 0 * (F.slope (F.domain.wallCoord p) * F.domain.normalPart (φ p) p)
        - φ p 0 * (F.cutSlope δ (F.domain.wallCoord p) * F.domain.normalPart (φ p) p)
        = φ p 0 * ((F.slope (F.domain.wallCoord p) - F.cutSlope δ (F.domain.wallCoord p))
          * F.domain.normalPart (φ p) p) := by ring
    rw [e]
    by_cases hlayer : p ∈ F.domain.layer δ
    · rw [indicator_of_mem hlayer, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc _ ≤ ‖φ p‖ * (K / δ * (12 * ‖φ p‖)) :=
            mul_le_mul (abs_component_le _ 0) (mul_le_mul (hbd _ (F.domain.mapsTo_wallCoord hreg))
              (F.domain.abs_normalPart_le _ hreg) (abs_nonneg _) (by positivity)) (by positivity) (norm_nonneg _)
        _ = _ := by ring
    · have hin : F.domain.wallSq (F.domain.wallCoord p) < 1 - δ := not_le.1 fun h => hlayer ⟨hp, h⟩
      have hzero : F.slope (F.domain.wallCoord p) - F.cutSlope δ (F.domain.wallCoord p) = 0 :=
        sub_eq_zero.2 (F.derivWithin_cutProfile_eq hδ hin).symm
      rw [hzero, zero_mul, mul_zero, enorm_zero]
      exact zero_le
  have hlayer := F.domain.measurableSet_layer δ
  have hrestrict : F.domain.boxMeasure.restrict (F.domain.layer δ) = volume.restrict (F.domain.layer δ) := by
    rw [Domain.boxMeasure, Measure.restrict_restrict hlayer, inter_eq_left.2 fun p hp => hp.1]
  have htotal : ‖∫ p, (F.productionDensity (w.fst p) p
      - convectionDensity (F.domain.meanFlow (F.cutProfile δ)) (w.fst p) p) ∂F.domain.boxMeasure‖ₑ
        ≤ ENNReal.ofReal (12 * K / δ) * (4 * ENNReal.ofReal δ ^ 2 * ‖w.snd‖ₑ ^ 2) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae hpoint).trans ?_)
    rw [lintegral_indicator hlayer, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hrestrict]
    gcongr
    exact lintegral_layer_le F.domain hper hδ hδ' hφ h₂
  have hright : ENNReal.ofReal (12 * K / δ) * (4 * ENNReal.ofReal δ ^ 2 * ‖w.snd‖ₑ ^ 2)
      = ENNReal.ofReal (48 * K * δ * ‖w.snd‖ ^ 2) := by
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    rw [← ofReal_norm_eq_enorm, h4, ← ENNReal.ofReal_pow hδ.le, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [hright, ← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff (by positivity), Real.norm_eq_abs] at htotal
  exact htotal

end MeanFlow

/-- A smooth mean flow `g e_x`, zero near the walls, that replaces the shear up to a small multiple of the dissipation. -/
theorem exists_shift (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) {c : ℝ} (hc : 0 < c) :
    ∃ g : Point → Vec, IsTestField F.domain g ∧
      (∀ w ∈ spaceV F.domain, ∫ p, (g p 0 * ∑ j, w.fst p j * partialD j F.base p
        + w.fst p 0 * ∑ j, g p j * partialD j F.base p) / 2 ∂F.domain.boxMeasure = 0) ∧
      (∀ w ∈ spaceV F.domain, ∀ G : Pair F.domain, G.fst =ᵐ[F.domain.boxMeasure] g → F.skewForm w G = 0) ∧
      (∀ w ∈ spaceV F.domain, ∀ G : L2Vec F.domain, G =ᵐ[F.domain.boxMeasure] g → ∀ a : ℝ,
        convection F.domain g (w.fst + a • G) = convection F.domain g w.fst) ∧
      ∀ w ∈ spaceV F.domain, |F.production w.fst - convection F.domain g w.fst| ≤ c * ‖w.snd‖ ^ 2 := by
  obtain ⟨K, hK, hbd⟩ := F.exists_bound_cutProfile hF
  obtain ⟨δ, hδ, hδ', hsmall⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 48 * K * δ ≤ c := by
    refine ⟨min (1 / 2) (c / (48 * K + 1)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    calc 48 * K * min (1 / 2) (c / (48 * K + 1)) ≤ (48 * K + 1) * (c / (48 * K + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) (le_min (by norm_num) (by positivity)) (by positivity)
      _ = c := by field_simp
  refine ⟨F.domain.meanFlow (F.cutProfile δ), F.isTestField_cut hF hper hδ,
    fun w hw => F.integral_symm_meanFlow hF hper δ hw, fun w hw G hG => F.skewForm_meanFlow hF hper hδ hw hG,
    fun w hw G hG a => F.convection_add_meanFlow hF hper hδ hw hG a, fun w hw => ?_⟩
  refine (F.abs_production_sub_convection_le hF hper hδ hδ' hK (hbd δ hδ (by linarith)) hw).trans ?_
  exact mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)

/-! ## A field that takes energy from the shear -/

theorem exists_production_neg_channel {Lx Lz q : ℝ} {P : ℝ → ℝ}
    (hF : (ShearFlow.mk (.channel Lx Lz) P q).Admissible) :
    ∃ φ, IsTestField (.channel Lx Lz) φ ∧
      ∫ p, (ShearFlow.mk (.channel Lx Lz) P q).productionDensity (φ p) p ∂(Domain.channel Lx Lz).boxMeasure < 0 := by
  obtain ⟨hLx, hLz⟩ : 0 < Lx ∧ 0 < Lz := hF.periods
  obtain ⟨y₀, hy₀, hne⟩ := hF.shear_channel fun h => h
  change deriv P y₀ ≠ 0 at hne
  set F : ShearFlow := ⟨.channel Lx Lz, P, q⟩ with hFdef
  have hyabs : |y₀| < 1 := abs_lt.2 hy₀
  have hysq : y₀ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 hyabs
  let δ : ℝ := 1 - y₀ ^ 2
  have hδ : 0 < δ := sub_pos.2 hysq
  let b : ℝ := 2 * Real.pi / Lz
  have hb : 0 < b := by positivity
  let C : ℝ → ℝ := (Domain.channel Lx Lz).cutoff δ
  have hC : ContDiff ℝ ∞ C := (Domain.channel Lx Lz).contDiff_cutoff δ
  let Ψ : Point → ℝ := fun p => C p.2.1 * Real.sin (b * p.2.2)
  have hΨ : ContDiff ℝ ∞ Ψ := by
    refine (hC.comp (by fun_prop : ContDiff ℝ ∞ fun p : Point => p.2.1)).mul ?_
    exact Real.contDiff_sin.comp (by fun_prop : ContDiff ℝ ∞ fun p : Point => b * p.2.2)
  have hrep : (Domain.channel Lx Lz).RepeatsScalar Ψ := by
    refine ⟨fun p => by simp [Ψ], fun p => ?_⟩
    have h : b * (p.2.2 + Lz) = b * p.2.2 + 2 * Real.pi := by
      simp only [b]
      field_simp
    change C (p.2.1 + 0) * Real.sin (b * (p.2.2 + Lz)) = _
    rw [h, Real.sin_add_two_pi, add_zero]
  have hwall : ∃ ρ < 1, ∀ p, ρ ≤ (Domain.channel Lx Lz).height p → Ψ p = 0 := by
    refine ⟨√(1 - δ / 2), sqrt_lt_one_iff.2 (by linarith), fun p hp => ?_⟩
    rw [Domain.height_eq_sqrt] at hp
    have hnonneg : 0 ≤ (Domain.channel Lx Lz).wallSq ((Domain.channel Lx Lz).wallCoord p) := sq_nonneg _
    have h : C p.2.1 = 0 := (Domain.channel Lx Lz).cutoff_eq_zero hδ ((Real.sqrt_le_sqrt_iff hnonneg).1 hp)
    simp only [Ψ, h, zero_mul]
  have htest := F.isTestField_liftField hF trivial hΨ hrep (fun p t => by simp [Ψ]) hwall
  let p₀ : Point := (Lx / 2, y₀, Lz / 2)
  have hp₀ : p₀ ∈ (Domain.channel Lx Lz).cell :=
    ⟨⟨by simp only [p₀]; linarith, by simp only [p₀]; linarith⟩, hyabs,
      ⟨by simp only [p₀]; linarith, by simp only [p₀]; linarith⟩⟩
  have hreg := (Domain.channel Lx Lz).cell_subset_region hp₀
  refine ⟨F.liftField Ψ, htest, F.integral_production_liftField_neg hF trivial htest hp₀ ?_⟩
  have hI : (Domain.channel Lx Lz).profileInterval ∈ 𝓝 y₀ := Icc_mem_nhds hy₀.1 hy₀.2
  have hbase : ∀ j, partialD j F.base p₀ = deriv P y₀ * (axis j).2.1 := fun j => by
    rw [F.partialD_base hF hreg]
    change derivWithin P (Domain.channel Lx Lz).profileInterval y₀ * partialD j (fun p : Point => p.2.1) p₀ = _
    rw [derivWithin_of_mem_nhds hI, partialD_snd_fst]
  have hcut : C y₀ = 1 := (Domain.channel Lx Lz).cutoff_eq_one hδ (by
    change y₀ ^ 2 ≤ 1 - (1 - y₀ ^ 2)
    linarith)
  have hΨz : partialD 2 Ψ p₀ = -b := by
    have hline : HasDerivAt (fun s : ℝ => ((Lx / 2, y₀, s) : Point)) (axis 2) (Lz / 2) :=
      (hasDerivAt_const (Lz / 2) (Lx / 2)).prodMk ((hasDerivAt_const (Lz / 2) y₀).prodMk (hasDerivAt_id (Lz / 2)))
    have h₁ := ((hΨ.differentiable (by simp) p₀).hasFDerivAt.comp_hasDerivAt (Lz / 2) hline).deriv
    have h₂ : HasDerivAt (fun s : ℝ => C y₀ * Real.sin (b * s)) (C y₀ * (Real.cos (b * (Lz / 2)) * b)) (Lz / 2) := by
      have := ((hasDerivAt_id (Lz / 2)).const_mul b).sin
      simpa using this.const_mul (C y₀)
    have h₃ : b * (Lz / 2) = Real.pi := by
      simp only [b]
      field_simp
    rw [partialD, ← h₁]
    change deriv (fun s : ℝ => C y₀ * Real.sin (b * s)) (Lz / 2) = _
    rw [h₂.deriv, hcut, h₃, Real.cos_pi]
    ring
  have hval : F.liftField Ψ p₀ 0 = b * deriv P y₀ := by
    change -(partialD 2 Ψ p₀ * partialD 1 F.base p₀ - partialD 1 Ψ p₀ * partialD 2 F.base p₀) = _
    rw [hbase, hbase, hΨz]
    simp [axis]
  rw [hval]
  exact mul_ne_zero hb.ne' hne

theorem exists_production_neg_pipe {Lx q : ℝ} {P : ℝ → ℝ} (hF : (ShearFlow.mk (.pipe Lx) P q).Admissible) :
    ∃ φ, IsTestField (.pipe Lx) φ ∧
      ∫ p, (ShearFlow.mk (.pipe Lx) P q).productionDensity (φ p) p ∂(Domain.pipe Lx).boxMeasure < 0 := by
  have hLx : 0 < Lx := hF.periods
  obtain ⟨s₀, hs₀, hne⟩ := hF.shear_pipe trivial
  change deriv P s₀ ≠ 0 at hne
  set F : ShearFlow := ⟨.pipe Lx, P, q⟩ with hFdef
  let δ : ℝ := 1 - s₀
  have hδ : 0 < δ := sub_pos.2 hs₀.2
  let C : ℝ → ℝ := (Domain.pipe Lx).cutoff δ
  have hC : ContDiff ℝ ∞ C := (Domain.pipe Lx).contDiff_cutoff δ
  let Ψ : Point → ℝ := fun p => C (p.2.1 ^ 2 + p.2.2 ^ 2) * p.2.2
  have hΨ : ContDiff ℝ ∞ Ψ :=
    (hC.comp (by fun_prop : ContDiff ℝ ∞ fun p : Point => p.2.1 ^ 2 + p.2.2 ^ 2)).mul
      (by fun_prop : ContDiff ℝ ∞ fun p : Point => p.2.2)
  have hwall : ∃ ρ < 1, ∀ p, ρ ≤ (Domain.pipe Lx).height p → Ψ p = 0 := by
    refine ⟨√(1 - δ / 2), sqrt_lt_one_iff.2 (by linarith), fun p hp => ?_⟩
    rw [Domain.height_eq_sqrt] at hp
    have hnonneg : 0 ≤ (Domain.pipe Lx).wallSq ((Domain.pipe Lx).wallCoord p) :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h : C (p.2.1 ^ 2 + p.2.2 ^ 2) = 0 :=
      (Domain.pipe Lx).cutoff_eq_zero hδ ((Real.sqrt_le_sqrt_iff hnonneg).1 hp)
    simp only [Ψ, h, zero_mul]
  have htest := F.isTestField_liftField hF trivial hΨ (fun p => by simp [Ψ]) (fun p t => by simp [Ψ]) hwall
  have hroot : 0 < √s₀ := Real.sqrt_pos.2 hs₀.1
  have hsq : √s₀ ^ 2 = s₀ := Real.sq_sqrt hs₀.1.le
  let p₀ : Point := (Lx / 2, √s₀, 0)
  have hcoord : p₀.2.1 ^ 2 + p₀.2.2 ^ 2 = s₀ := by simp [p₀, hsq]
  have hp₀ : p₀ ∈ (Domain.pipe Lx).cell :=
    ⟨⟨by simp only [p₀]; linarith, by simp only [p₀]; linarith⟩, hcoord.trans_lt hs₀.2⟩
  have hreg := (Domain.pipe Lx).cell_subset_region hp₀
  refine ⟨F.liftField Ψ, htest, F.integral_production_liftField_neg hF trivial htest hp₀ ?_⟩
  have hI : (Domain.pipe Lx).profileInterval ∈ 𝓝 s₀ := Icc_mem_nhds hs₀.1 hs₀.2
  have hbase : ∀ j, partialD j F.base p₀ = deriv P s₀ * (2 * √s₀ * (axis j).2.1) := fun j => by
    rw [F.partialD_base hF hreg]
    change derivWithin P (Domain.pipe Lx).profileInterval (p₀.2.1 ^ 2 + p₀.2.2 ^ 2)
      * partialD j (fun p : Point => p.2.1 ^ 2 + p.2.2 ^ 2) p₀ = _
    rw [hcoord, derivWithin_of_mem_nhds hI, partialD_radius_sq]
    simp [p₀]
  have hcut : C s₀ = 1 := (Domain.pipe Lx).cutoff_eq_one hδ (by
    change s₀ ≤ 1 - (1 - s₀)
    linarith)
  have hΨz : partialD 2 Ψ p₀ = 1 := by
    have hline : HasDerivAt (fun s : ℝ => ((Lx / 2, √s₀, s) : Point)) (axis 2) 0 :=
      (hasDerivAt_const (0 : ℝ) (Lx / 2)).prodMk ((hasDerivAt_const (0 : ℝ) √s₀).prodMk (hasDerivAt_id (0 : ℝ)))
    have h₁ := ((hΨ.differentiable (by simp) p₀).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).deriv
    have hd : DifferentiableAt ℝ (fun s : ℝ => C (√s₀ ^ 2 + s ^ 2)) 0 :=
      ((hC.comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => √s₀ ^ 2 + s ^ 2)).differentiable (by simp)) 0
    have h₂ := (hd.hasDerivAt.mul (hasDerivAt_id (0 : ℝ))).deriv
    rw [partialD, ← h₁]
    change deriv ((fun s : ℝ => C (√s₀ ^ 2 + s ^ 2)) * id) 0 = _
    rw [h₂]
    simp [hsq, hcut]
  have hval : F.liftField Ψ p₀ 0 = -(2 * √s₀ * deriv P s₀) := by
    change -(partialD 2 Ψ p₀ * partialD 1 F.base p₀ - partialD 1 Ψ p₀ * partialD 2 F.base p₀) = _
    rw [hbase, hbase, hΨz]
    simp [axis]
    ring
  rw [hval]
  exact neg_ne_zero.2 (mul_ne_zero (by positivity) hne)

/-- Some test field takes energy from the shear. -/
theorem exists_production_neg (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) :
    ∃ φ, IsTestField F.domain φ ∧ ∫ p, F.productionDensity (φ p) p ∂F.domain.boxMeasure < 0 := by
  obtain ⟨D, P, q⟩ := F
  cases D with
  | channel Lx Lz => exact exists_production_neg_channel hF
  | pipe Lx => exact exists_production_neg_pipe hF
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

end ShearStability
