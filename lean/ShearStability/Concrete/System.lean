-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.Setup
public import ShearStability.Concrete.Shift
public import ShearStability.Concrete.TestPairs

/-!
# The flows of the paper are energy systems
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ## The nonlinear term as a function of a pair -/

/-- The nonlinear term tested with the field of a pair. -/
noncomputable def convPair (D : Domain) (φ : Pair D) (f : L2Vec D) : ℝ :=
  ∫ p, ∑ l, ∑ i, f p i * f p l * φ.snd p (l, i) ∂D.boxMeasure

theorem convPair_eq {D : Domain} {φ : Pair D} {ψ : Point → Vec} (h : φ.snd =ᵐ[D.boxMeasure] gradient ψ)
    (f : L2Vec D) : convPair D φ f = convection D ψ f := by
  refine integral_congr_ae ?_
  filter_upwards [h] with p hp
  simp only [ShearFlow.convectionDensity, hp]

/-! ## The production and the skew form -/

namespace ShearFlow

variable (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic)

/-- The symmetric production form on `L²`. -/
noncomputable def prodForm : L2Vec F.domain →L[ℝ] L2Vec F.domain →L[ℝ] ℝ :=
  (F.exists_productionForm hF hper).choose

theorem prodForm_symm (f g : L2Vec F.domain) : F.prodForm hF hper f g = F.prodForm hF hper g f :=
  (F.exists_productionForm hF hper).choose_spec.1 f g

theorem prodForm_self (f : L2Vec F.domain) : F.prodForm hF hper f f = F.production f :=
  (F.exists_productionForm hF hper).choose_spec.2.1 f

theorem prodForm_apply (f g : L2Vec F.domain) : F.prodForm hF hper f g =
    ∫ p, (f p 0 * ∑ j, g p j * partialD j F.base p + g p 0 * ∑ j, f p j * partialD j F.base p) / 2
      ∂F.domain.boxMeasure :=
  (F.exists_productionForm hF hper).choose_spec.2.2 f g

/-- The skew form as a bounded form on pairs and fields. -/
noncomputable def skewFormL : Pair F.domain →L[ℝ] L2Vec F.domain →L[ℝ] ℝ :=
  (F.exists_skewForm hF hper).choose

theorem skewFormL_apply (w φ : Pair F.domain) : F.skewFormL hF hper w φ.fst = F.skewForm w φ :=
  (F.exists_skewForm hF hper).choose_spec.1 w φ

include hF hper in
theorem skewForm_skew {w φ : Pair F.domain} (hw : w ∈ spaceV F.domain) (hφ : φ ∈ spaceV F.domain) :
    F.skewForm w φ = -F.skewForm φ w :=
  (F.exists_skewForm hF hper).choose_spec.2 w hw φ hφ

/-! ## The forms on `V` -/

/-- The velocity of a pair of `V`. -/
noncomputable def fstV : spaceV F.domain →L[ℝ] L2Vec F.domain :=
  (WithLp.fstL 2 ℝ (L2Vec F.domain) (L2Mat F.domain)).comp (spaceV F.domain).subtypeL

/-- The gradient of a pair of `V`. -/
noncomputable def sndV : spaceV F.domain →L[ℝ] L2Mat F.domain :=
  (WithLp.sndL 2 ℝ (L2Vec F.domain) (L2Mat F.domain)).comp (spaceV F.domain).subtypeL

theorem fstV_apply (w : spaceV F.domain) : F.fstV w = (w : Pair F.domain).fst := rfl

theorem sndV_apply (w : spaceV F.domain) : F.sndV w = (w : Pair F.domain).snd := rfl

/-- The Dirichlet form on `V`. -/
noncomputable def dirV : spaceV F.domain →L[ℝ] spaceV F.domain →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp F.sndV F.sndV

/-- The production form on `V`. -/
noncomputable def prodV : spaceV F.domain →L[ℝ] spaceV F.domain →L[ℝ] ℝ :=
  (F.prodForm hF hper).bilinearComp F.fstV F.fstV

/-- The skew form on `V`. -/
noncomputable def skwV : spaceV F.domain →L[ℝ] spaceV F.domain →L[ℝ] ℝ :=
  (F.skewFormL hF hper).bilinearComp (spaceV F.domain).subtypeL F.fstV

theorem dirV_apply (w φ : spaceV F.domain) :
    F.dirV w φ = inner ℝ (w : Pair F.domain).snd (φ : Pair F.domain).snd := rfl

theorem prodV_apply (w φ : spaceV F.domain) :
    F.prodV hF hper w φ = F.prodForm hF hper (w : Pair F.domain).fst (φ : Pair F.domain).fst := rfl

theorem skwV_apply (w φ : spaceV F.domain) : F.skwV hF hper w φ = F.skewForm w φ :=
  F.skewFormL_apply hF hper w φ

theorem prodV_self (w : spaceV F.domain) : F.prodV hF hper w w = F.production (w : Pair F.domain).fst :=
  F.prodForm_self hF hper _

theorem dirV_self (w : spaceV F.domain) : F.dirV w w = ‖(w : Pair F.domain).snd‖ ^ 2 := by
  rw [dirV_apply, real_inner_self_eq_norm_sq]

theorem prodV_bound (w φ : spaceV F.domain) :
    |F.prodV hF hper w φ| ≤ ‖F.prodForm hF hper‖ * ‖embVH F.domain w‖ * ‖embVH F.domain φ‖ :=
  (F.prodForm hF hper).le_opNorm₂ _ _

theorem skwV_bound (w φ : spaceV F.domain) :
    |F.skwV hF hper w φ| ≤ ‖F.skewFormL hF hper‖ * ‖w‖ * ‖embVH F.domain φ‖ :=
  (F.skewFormL hF hper).le_opNorm₂ _ _

include hF hper in
theorem exists_prodV_neg : ∃ w : spaceV F.domain, F.prodV hF hper w w < 0 := by
  obtain ⟨φ, hφ, hneg⟩ := exists_production_neg F hF hper
  obtain ⟨w, hw, h₁, -⟩ := hφ.exists_pair hper
  refine ⟨⟨w, testPairs_le_spaceV _ hw⟩, ?_⟩
  rw [prodV_self]
  refine lt_of_eq_of_lt (integral_congr_ae ?_) hneg
  filter_upwards [h₁] with p hp
  simp only [hp]

theorem exists_shiftV {c : ℝ} (hc : 0 < c) : ∃ g ∈ testV F.domain, (∀ u, F.prodV hF hper g u = 0) ∧
    (∀ u, F.skwV hF hper u g = 0) ∧
    (∀ (u : spaceV F.domain) (a : ℝ), convPair F.domain g (embVH F.domain u + a • embVH F.domain g : spaceH F.domain)
      = convPair F.domain g (embVH F.domain u)) ∧
    ∀ u, |F.prodV hF hper u u - convPair F.domain g (embVH F.domain u)| ≤ c * F.dirV u u := by
  obtain ⟨g, hg, h₁, h₂, h₃, h₄⟩ := ShearStability.exists_shift F hF hper hc
  obtain ⟨w, hw, hw₁, hw₂⟩ := hg.exists_pair hper
  refine ⟨⟨w, testPairs_le_spaceV _ hw⟩, hw, fun u => ?_, fun u => ?_, fun u a => ?_, fun u => ?_⟩
  · rw [prodV_apply, prodForm_apply, ← h₁ u u.2]
    refine integral_congr_ae ?_
    filter_upwards [hw₁] with p hp
    simp only [hp]
  · rw [skwV_apply]
    exact h₂ u u.2 w hw₁
  · rw [convPair_eq hw₂, convPair_eq hw₂]
    exact h₃ u u.2 w.fst hw₁ a
  · rw [convPair_eq hw₂, prodV_self, dirV_self]
    exact h₄ u u.2

/-! ## The energy system -/

/-- The flow as an energy system. -/
noncomputable def system : Abstract.EnergySystem (spaceH F.domain) (spaceV F.domain) where
  emb := embVH F.domain
  emb_dense := denseRange_embVH hper
  emb_compact := isCompactOperator_embVH hF.periods hper
  dir := F.dirV
  dir_symm w φ := by rw [dirV_apply, dirV_apply, real_inner_comm]
  dir_coercive := ⟨1 / 5, by norm_num, fun w => by
    rw [dirV_self]
    exact norm_sq_le_snd hF.periods hper w.2⟩
  prod := F.prodV hF hper
  prod_symm w φ := F.prodForm_symm hF hper _ _
  prod_bound := ⟨_, F.prodV_bound hF hper⟩
  prod_neg := F.exists_prodV_neg hF hper
  skw := F.skwV hF hper
  skw_skew w φ := by
    rw [skwV_apply, skwV_apply]
    exact F.skewForm_skew hF hper w.2 φ.2
  skw_bound := ⟨_, F.skwV_bound hF hper⟩
  test := testV F.domain
  test_dense := dense_testV F.domain
  conv φ h := convPair F.domain φ h
  conv_continuous := by
    rintro φ ⟨ψ, hψ, -, h₂⟩
    exact ((continuous_convection hper hψ).comp continuous_subtype_val).congr fun h => (convPair_eq h₂ h).symm
  conv_bound := by
    rintro φ ⟨ψ, hψ, -, h₂⟩
    obtain ⟨C, hC⟩ := exists_convection_bound hper hψ
    refine ⟨C, fun h => ?_⟩
    exact (congrArg abs (convPair_eq h₂ h)).trans_le (hC h)
  exists_shift _ hc := F.exists_shiftV hF hper hc

/-! ## Translation of the energy, the critical fields and the linear problem -/

theorem system_emb (w : spaceV F.domain) : (((F.system hF hper).emb w : spaceH F.domain) : L2Vec F.domain) =
    (w : Pair F.domain).fst := rfl

theorem inner_system_emb (h : spaceH F.domain) (φ : spaceV F.domain) :
    inner ℝ h ((F.system hF hper).emb φ) = inner ℝ (h : L2Vec F.domain) (φ : Pair F.domain).fst := rfl

theorem system_energy (ν : ℝ) (w : spaceV F.domain) : (F.system hF hper).energy ν w = F.energyForm ν w := by
  change ν * F.dirV w w + F.prodV hF hper w w = _
  rw [dirV_self, prodV_self, energyForm]

theorem system_nuE : (F.system hF hper).nuE = F.criticalViscosity := by
  refine congrArg sSup (Set.ext fun r => ?_)
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w, w.2, fun h => hw (Subtype.ext h), ?_⟩
    change -F.prodV hF hper w w / F.dirV w w = _
    rw [dirV_self, prodV_self]
  · rintro ⟨w, hw, h0, rfl⟩
    refine ⟨⟨w, hw⟩, fun h => h0 (congrArg Subtype.val h), ?_⟩
    change _ = -F.prodV hF hper ⟨w, hw⟩ ⟨w, hw⟩ / F.dirV ⟨w, hw⟩ ⟨w, hw⟩
    rw [dirV_self, prodV_self]

theorem mem_system_critical (w : spaceV F.domain) :
    w ∈ (F.system hF hper).critical ↔ (w : Pair F.domain) ∈ F.criticalFields := by
  change (F.system hF hper).energy (F.system hF hper).nuE w = 0 ↔ _
  rw [system_energy, system_nuE]
  exact ⟨fun h => ⟨w.2, h⟩, fun h => h.2⟩

theorem system_skw (w φ : spaceV F.domain) : (F.system hF hper).skw w φ = F.skewForm w φ :=
  F.skwV_apply hF hper w φ

theorem system_lin (ν : ℝ) (w φ : spaceV F.domain) : (F.system hF hper).lin ν w φ = F.linearForm ν w φ := by
  change -ν * F.dirV w φ - F.prodV hF hper w φ + F.skwV hF hper w φ = _
  rw [F.linearForm_eq hF hper, dirV_apply, prodV_apply, prodForm_apply, skwV_apply]

theorem system_hasNeutral : (F.system hF hper).HasNeutral ↔ F.HasCriticalEigenvector := by
  constructor
  · rintro ⟨θ, k₁, hk₁, k₂, hk₂, hne, h⟩
    refine ⟨θ, k₁, (F.mem_system_critical hF hper k₁).1 hk₁, k₂, (F.mem_system_critical hF hper k₂).1 hk₂,
      hne.imp (fun h0 h1 => h0 (Subtype.ext h1)) (fun h0 h1 => h0 (Subtype.ext h1)), fun φ hφ => ?_⟩
    have hh := h ⟨φ, hφ⟩
    rwa [system_skw, system_skw] at hh
  · rintro ⟨θ, w₁, hw₁, w₂, hw₂, hne, h⟩
    refine ⟨θ, ⟨w₁, hw₁.1⟩, (F.mem_system_critical hF hper _).2 hw₁, ⟨w₂, hw₂.1⟩,
      (F.mem_system_critical hF hper _).2 hw₂,
      hne.imp (fun h0 h1 => h0 (congrArg Subtype.val h1)) (fun h0 h1 => h0 (congrArg Subtype.val h1)), fun φ => ?_⟩
    rw [system_skw, system_skw]
    exact h φ φ.2

/-- The resolvent equation at one test field: the same in the energy system and for the flow. -/
theorem system_resolvent_iff (ν : ℝ) (z : ℂ) (h₁ h₂ : spaceH F.domain) (w₁ w₂ φ : spaceV F.domain) :
    (z.re * inner ℝ ((F.system hF hper).emb w₁) ((F.system hF hper).emb φ)
        - z.im * inner ℝ ((F.system hF hper).emb w₂) ((F.system hF hper).emb φ) - (F.system hF hper).lin ν w₁ φ
        = inner ℝ h₁ ((F.system hF hper).emb φ) ∧
      z.im * inner ℝ ((F.system hF hper).emb w₁) ((F.system hF hper).emb φ)
        + z.re * inner ℝ ((F.system hF hper).emb w₂) ((F.system hF hper).emb φ) - (F.system hF hper).lin ν w₂ φ
        = inner ℝ h₂ ((F.system hF hper).emb φ)) ↔
    (z.re * inner ℝ (w₁ : Pair F.domain).fst (φ : Pair F.domain).fst
        - z.im * inner ℝ (w₂ : Pair F.domain).fst (φ : Pair F.domain).fst - F.linearForm ν w₁ φ
        = inner ℝ (h₁ : L2Vec F.domain) (φ : Pair F.domain).fst ∧
      z.im * inner ℝ (w₁ : Pair F.domain).fst (φ : Pair F.domain).fst
        + z.re * inner ℝ (w₂ : Pair F.domain).fst (φ : Pair F.domain).fst - F.linearForm ν w₂ φ
        = inner ℝ (h₂ : L2Vec F.domain) (φ : Pair F.domain).fst) := by
  rw [system_lin, system_lin]
  simp only [inner_system_emb, system_emb]

theorem system_isRegular (ν : ℝ) (z : ℂ) : (F.system hF hper).IsRegular ν z ↔ z ∈ F.resolventSet ν := by
  constructor
  · intro h h₁ hh₁ h₂ hh₂
    obtain ⟨⟨w₁, w₂⟩, hw, huniq⟩ := h ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    refine ⟨((w₁ : Pair F.domain), (w₂ : Pair F.domain)), ⟨w₁.2, w₂.2, fun φ hφ =>
      (F.system_resolvent_iff hF hper ν z ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ w₁ w₂ ⟨φ, hφ⟩).1 (hw ⟨φ, hφ⟩)⟩, ?_⟩
    rintro ⟨v₁, v₂⟩ ⟨hv₁, hv₂, hv⟩
    have hh := huniq (⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩) fun φ =>
      (F.system_resolvent_iff hF hper ν z ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ φ).2 (hv φ φ.2)
    have e₁ : v₁ = w₁ := congrArg (fun x => (x.1 : Pair F.domain)) hh
    have e₂ : v₂ = w₂ := congrArg (fun x => (x.2 : Pair F.domain)) hh
    rw [e₁, e₂]
  · intro h h₁ h₂
    obtain ⟨⟨w₁, w₂⟩, ⟨hw₁, hw₂, hw⟩, huniq⟩ := h h₁ h₁.2 h₂ h₂.2
    refine ⟨(⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩), fun φ =>
      (F.system_resolvent_iff hF hper ν z h₁ h₂ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ φ).2 (hw φ φ.2), ?_⟩
    rintro ⟨v₁, v₂⟩ hv
    have hh := huniq ((v₁ : Pair F.domain), (v₂ : Pair F.domain)) ⟨v₁.2, v₂.2, fun φ hφ =>
      (F.system_resolvent_iff hF hper ν z h₁ h₂ v₁ v₂ ⟨φ, hφ⟩).1 (hv ⟨φ, hφ⟩)⟩
    have e₁ : v₁ = ⟨w₁, hw₁⟩ := Subtype.ext (congrArg Prod.fst hh)
    have e₂ : v₂ = ⟨w₂, hw₂⟩ := Subtype.ext (congrArg Prod.snd hh)
    rw [e₁, e₂]

end ShearFlow

end ShearStability
