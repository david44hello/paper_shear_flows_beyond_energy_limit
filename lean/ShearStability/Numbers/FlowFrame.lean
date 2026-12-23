-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.FlowTerms

/-!
# The frame for plane Couette flow

`couette_stable_of_fields`: the two inequalities for test fields, with profiles that vanish near the walls, give global stability.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval ContDiff

namespace ShearStability.Cert

variable {P₁ P₂ : ℝ}

/-- A closed property of the fields of `V` that holds for test fields holds for all. -/
theorem V_induction {D : Domain} {p : spaceV D → Prop} (hc : IsClosed {v | p v}) (h : ∀ v ∈ testV D, p v) (v : spaceV D) : p v :=
  closure_minimal (s := (testV D : Set (spaceV D))) (fun v hv => h v hv) hc (dense_testV D v)

/-- The energy system of plane Couette flow. -/
noncomputable def sys (h₁ : 0 < P₁) (h₂ : 0 < P₂) : Abstract.EnergySystem (spaceH (.channel P₁ P₂)) (spaceV (.channel P₁ P₂)) :=
  (couette P₁ P₂ 0).system (Roll.admissible_couette h₁ h₂ 0) trivial

section Sys

variable (h₁ : 0 < P₁) (h₂ : 0 < P₂)

theorem sys_norm (v : spaceV (.channel P₁ P₂)) : ‖(sys h₁ h₂).emb v‖ = ‖(v : Pair (.channel P₁ P₂)).fst‖ := rfl

theorem sys_inner (v φ : spaceV (.channel P₁ P₂)) : inner ℝ ((sys h₁ h₂).emb v) ((sys h₁ h₂).emb φ) = inner ℝ (v : Pair (.channel P₁ P₂)).fst (φ : Pair (.channel P₁ P₂)).fst := rfl

theorem sys_dir (v φ : spaceV (.channel P₁ P₂)) : (sys h₁ h₂).dir v φ = inner ℝ (v : Pair (.channel P₁ P₂)).snd (φ : Pair (.channel P₁ P₂)).snd := rfl

theorem sys_prod (v φ : spaceV (.channel P₁ P₂)) : (sys h₁ h₂).prod v φ =
    (couette P₁ P₂ 0).prodForm (Roll.admissible_couette h₁ h₂ 0) trivial (v : Pair (.channel P₁ P₂)).fst (φ : Pair (.channel P₁ P₂)).fst := rfl

theorem sys_skw (v φ : spaceV (.channel P₁ P₂)) : (sys h₁ h₂).skw v φ = (couette P₁ P₂ 0).skewForm (v : Pair (.channel P₁ P₂)) (φ : Pair (.channel P₁ P₂)) :=
  (couette P₁ P₂ 0).system_skw (Roll.admissible_couette h₁ h₂ 0) trivial v φ

theorem sys_energy (ν : ℝ) (v : spaceV (.channel P₁ P₂)) : (sys h₁ h₂).energy ν v =
    ν * ‖(v : Pair (.channel P₁ P₂)).snd‖ ^ 2 + (couette P₁ P₂ 0).production (v : Pair (.channel P₁ P₂)).fst :=
  (couette P₁ P₂ 0).system_energy (Roll.admissible_couette h₁ h₂ 0) trivial ν v

theorem sys_conv {φ : spaceV (.channel P₁ P₂)} {ψ : Point → Vec} (h : (φ : Pair (.channel P₁ P₂)).snd =ᵐ[(Domain.channel P₁ P₂).boxMeasure] gradient ψ)
    (f : spaceH (.channel P₁ P₂)) : (sys h₁ h₂).conv φ f = convection (.channel P₁ P₂) ψ f := convPair_eq h f

/-- The terms are continuous on `V`. -/
theorem continuous_energy (ν : ℝ) : Continuous fun v => (sys h₁ h₂).energy ν v := by
  have h1 : Continuous fun v => (sys h₁ h₂).dir v v := (sys h₁ h₂).dir.continuous.clm_apply continuous_id
  have h2 : Continuous fun v => (sys h₁ h₂).prod v v := (sys h₁ h₂).prod.continuous.clm_apply continuous_id
  exact (continuous_const.mul h1).add h2

theorem continuous_dir_left (φ : spaceV (.channel P₁ P₂)) : Continuous fun v => (sys h₁ h₂).dir v φ := (sys h₁ h₂).dir.continuous.clm_apply continuous_const
theorem continuous_dir_self : Continuous fun v => (sys h₁ h₂).dir v v := (sys h₁ h₂).dir.continuous.clm_apply continuous_id
theorem continuous_inner_left (φ : spaceV (.channel P₁ P₂)) : Continuous fun v => inner ℝ ((sys h₁ h₂).emb v) ((sys h₁ h₂).emb φ) :=
  ((sys h₁ h₂).emb.continuous).inner continuous_const
theorem continuous_conv_emb {φ : spaceV (.channel P₁ P₂)} (hφ : φ ∈ (sys h₁ h₂).test) : Continuous fun v => (sys h₁ h₂).conv φ ((sys h₁ h₂).emb v) :=
  ((sys h₁ h₂).conv_continuous φ hφ).comp (sys h₁ h₂).emb.continuous
theorem continuous_norm_emb : Continuous fun v => ‖(sys h₁ h₂).emb v‖ ^ 2 := ((sys h₁ h₂).emb.continuous).norm.pow 2

end Sys

/-! ## The nonlinear term is linear in the test field and quadratic in the flow -/

theorem convection_smul_left {D : Domain} {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) (θ : ℝ) (f : L2Vec D) : convection D (θ • φ) f = θ * convection D φ f := by
  rw [convection, convection, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [ShearFlow.convectionDensity, gradient_smul hφ, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring

theorem convection_smul_right {D : Domain} (φ : Point → Vec) (θ : ℝ) (f : L2Vec D) : convection D φ (θ • f) = θ ^ 2 * convection D φ f := by
  rw [convection, convection, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul θ f] with p hp
  rw [hp]
  simp only [ShearFlow.convectionDensity, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring

/-! ## The hypotheses of the frame -/

/-- A field of `V` is given by a smooth field. -/
structure IsRep (v : spaceV (.channel P₁ P₂)) (u : Point → Vec) : Prop where
  fst : (v : Pair (.channel P₁ P₂)).fst =ᵐ[(Domain.channel P₁ P₂).boxMeasure] u
  snd : (v : Pair (.channel P₁ P₂)).snd =ᵐ[(Domain.channel P₁ P₂).boxMeasure] gradient u

theorem exists_rep {u : Point → Vec} (hu : IsTestField (.channel P₁ P₂) u) : ∃ v ∈ testV (.channel P₁ P₂), IsRep v u := by
  obtain ⟨g, hg, g1, g2⟩ := IsTestField.exists_pair (D := .channel P₁ P₂) trivial hu
  exact ⟨⟨g, testPairs_le_spaceV _ hg⟩, hg, g1, g2⟩

theorem rep_of_mem {v : spaceV (.channel P₁ P₂)} (hv : v ∈ testV (.channel P₁ P₂)) : ∃ u, IsTestField (.channel P₁ P₂) u ∧ IsRep v u := by
  obtain ⟨u, hu, w1, w2⟩ := hv
  exact ⟨u, hu, w1, w2⟩

section Hypotheses

variable (h₁ : 0 < P₁) (h₂ : 0 < P₂)

theorem sys_test : (sys h₁ h₂).test = testV (.channel P₁ P₂) := rfl

theorem sys_dir_self {v : spaceV (.channel P₁ P₂)} {u : Point → Vec} (w : IsRep v u) : (sys h₁ h₂).dir v v = P₁ * P₂ * meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2 := by
  rw [sys_dir, real_inner_self_eq_norm_sq, norm_snd_sq h₁ h₂ w.snd]

theorem sys_energy_rep (ν : ℝ) {v : spaceV (.channel P₁ P₂)} {u : Point → Vec} (w : IsRep v u) :
    (sys h₁ h₂).energy ν v = P₁ * P₂ * (ν * (meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2) + meanBox P₁ P₂ fun p => u p 0 * u p 1) := by
  rw [sys_energy, norm_snd_sq h₁ h₂ w.snd, production_eq h₁ h₂ w.fst]
  ring

theorem sys_norm_rep {v : spaceV (.channel P₁ P₂)} {u : Point → Vec} (w : IsRep v u) : ‖(sys h₁ h₂).emb v‖ ^ 2 = P₁ * P₂ * meanBox P₁ P₂ fun p => ‖u p‖ ^ 2 := by
  rw [sys_norm, norm_fst_sq h₁ h₂ w.fst]

theorem sys_nonneg {ν₂ : ℝ} (hE : (couette P₁ P₂ 0).criticalViscosity ≤ ν₂) (v : spaceV (.channel P₁ P₂)) : 0 ≤ (sys h₁ h₂).energy ν₂ v := by
  have hmin := (energy_method_proof (couette P₁ P₂ 0) (Roll.admissible_couette h₁ h₂ 0) trivial).2.2.1 (couette P₁ P₂ 0).criticalViscosity (v : Pair (.channel P₁ P₂)) v.2
  rw [sub_self, zero_mul] at hmin
  have h3 := mul_le_mul_of_nonneg_right hE (sq_nonneg ‖(v : Pair (.channel P₁ P₂)).snd‖)
  have hmin' : 0 ≤ (couette P₁ P₂ 0).criticalViscosity * ‖(v : Pair (.channel P₁ P₂)).snd‖ ^ 2 + (couette P₁ P₂ 0).production (v : Pair (.channel P₁ P₂)).fst := hmin
  rw [sys_energy]
  linarith

variable {G G₁ G₂ S S₁ S₂ : ℝ → ℝ}

theorem sys_prod_shift (HG : Profile G G₁ G₂) {g : spaceV (.channel P₁ P₂)} (hg : IsRep g (shiftField G)) : ∀ v, (sys h₁ h₂).prod g v = 0 :=
  V_induction (isClosed_eq ((sys h₁ h₂).prod g).continuous continuous_const) fun v hv => by
    obtain ⟨u, hu, w⟩ := rep_of_mem hv
    rw [sys_prod]
    exact prod_shift h₁ h₂ _ _ HG hu w.fst hg.fst

theorem sys_skw_shift (HG : Profile G G₁ G₂) {g : spaceV (.channel P₁ P₂)} (hg : IsRep g (shiftField G)) : ∀ v, (sys h₁ h₂).skw v g = 0 :=
  V_induction (isClosed_eq ((sys h₁ h₂).skw.continuous.clm_apply continuous_const) continuous_const) fun v hv => by
    obtain ⟨u, hu, w⟩ := rep_of_mem hv
    rw [sys_skw]
    exact skew_shift h₁ h₂ HG hu w.fst w.snd hg.fst

theorem sys_skw_roll (HS : Profile S S₁ S₂) {φ : spaceV (.channel P₁ P₂)} {t : ℝ} (hφ : IsRep φ (rollAt (2 * Real.pi / P₂) S S₁ t)) :
    ∀ v, (sys h₁ h₂).skw v φ = (sys h₁ h₂).prod v φ :=
  V_induction (isClosed_eq ((sys h₁ h₂).skw.continuous.clm_apply continuous_const) ((sys h₁ h₂).prod.continuous.clm_apply continuous_const)) fun v hv => by
    obtain ⟨u, hu, w⟩ := rep_of_mem hv
    rw [sys_skw, sys_prod]
    exact skew_roll h₁ h₂ _ _ HS hu w.fst w.snd hφ.fst

theorem sys_lin_shift (HG : Profile G G₁ G₂) {g : spaceV (.channel P₁ P₂)} (hg : IsRep g (shiftField G)) (ν : ℝ) (v : spaceV (.channel P₁ P₂)) :
    (sys h₁ h₂).lin ν v g = -ν * (sys h₁ h₂).dir v g := by
  rw [Abstract.EnergySystem.lin, (sys h₁ h₂).prod_symm v g, sys_prod_shift h₁ h₂ HG hg, sys_skw_shift h₁ h₂ HG hg]
  ring

theorem sys_conv_smul_left {g : spaceV (.channel P₁ P₂)} {ψ : Point → Vec} (hψ : ContDiff ℝ ∞ ψ) (hg : IsRep g ψ) (θ : ℝ) (f : spaceH (.channel P₁ P₂)) :
    (sys h₁ h₂).conv (θ • g) f = θ * (sys h₁ h₂).conv g f := by
  have e2 : ((θ • g : spaceV (.channel P₁ P₂)) : Pair (.channel P₁ P₂)).snd =ᵐ[(Domain.channel P₁ P₂).boxMeasure] gradient (θ • ψ) := by
    rw [gradient_smul hψ]
    exact (Lp.coeFn_smul θ (g : Pair (.channel P₁ P₂)).snd).trans (hg.snd.const_smul θ)
  rw [sys_conv h₁ h₂ e2, sys_conv h₁ h₂ hg.snd, convection_smul_left hψ]

theorem sys_conv_smul_right {g : spaceV (.channel P₁ P₂)} {ψ : Point → Vec} (hg : IsRep g ψ) (θ : ℝ) (f : spaceH (.channel P₁ P₂)) :
    (sys h₁ h₂).conv g (θ • f) = θ ^ 2 * (sys h₁ h₂).conv g f := by
  have e : ((θ • f : spaceH (.channel P₁ P₂)) : L2Vec (.channel P₁ P₂)) = θ • (f : L2Vec (.channel P₁ P₂)) := rfl
  rw [sys_conv h₁ h₂ hg.snd (θ • f), sys_conv h₁ h₂ hg.snd f, e, convection_smul_right]

/-- The energy around the shift for a test field. -/
theorem mean_split {u : Point → Vec} (hu : IsTestField (.channel P₁ P₂) u) (c1 : Continuous G₁) (ν₁ ℓ : ℝ) :
    (meanBox P₁ P₂ fun p => ν₁ * ‖gradient u p‖ ^ 2 + (1 - G₁ p.2.1) * (u p 0 * u p 1) - ℓ / 2 * ‖u p‖ ^ 2) = ν₁ * (meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2) +
      ((meanBox P₁ P₂ fun p => u p 0 * u p 1) - meanBox P₁ P₂ fun p => G₁ p.2.1 * (u p 0 * u p 1)) - ℓ / 2 * meanBox P₁ P₂ fun p => ‖u p‖ ^ 2 := by
  have k : Continuous fun p : Point => p.2.1 := by fun_prop
  have q1 : Continuous fun p => ν₁ * ‖gradient u p‖ ^ 2 := continuous_const.mul (continuous_norm_grad hu)
  have q2 : Continuous fun p => u p 0 * u p 1 := (continuous_cpt hu 0).mul (continuous_cpt hu 1)
  have q3 : Continuous fun p : Point => G₁ p.2.1 * (u p 0 * u p 1) := (c1.comp k).mul q2
  have q4 : Continuous fun p => ℓ / 2 * ‖u p‖ ^ 2 := continuous_const.mul ((continuous_field hu).norm.pow 2)
  have q5 : Continuous fun p : Point => u p 0 * u p 1 - G₁ p.2.1 * (u p 0 * u p 1) := q2.sub q3
  have q6 : Continuous fun p : Point => ν₁ * ‖gradient u p‖ ^ 2 + (u p 0 * u p 1 - G₁ p.2.1 * (u p 0 * u p 1)) := q1.add q5
  have s1 := meanBox_sub (P₁ := P₁) (P₂ := P₂) q6 q4
  have s2 := meanBox_add (P₁ := P₁) (P₂ := P₂) q1 q5
  have s3 := meanBox_sub (P₁ := P₁) (P₂ := P₂) q2 q3
  have s4 := meanBox_const_mul (P₁ := P₁) (P₂ := P₂) ν₁ fun p => ‖gradient u p‖ ^ 2
  have s5 := meanBox_const_mul (P₁ := P₁) (P₂ := P₂) (ℓ / 2) fun p => ‖u p‖ ^ 2
  rw [s2, s3, s4, s5] at s1
  refine Eq.trans (congrArg _ (funext fun p => ?_)) s1
  ring

theorem sys_norm_add_shift (HG : Profile G G₁ G₂) {g : spaceV (.channel P₁ P₂)} (hg : IsRep g (shiftField G)) {v : spaceV (.channel P₁ P₂)} {u : Point → Vec} (w : IsRep v u) :
    ‖(sys h₁ h₂).emb v + (sys h₁ h₂).emb g‖ ^ 2 =
      P₁ * P₂ * ((meanBox P₁ P₂ fun p => ‖u p‖ ^ 2) + 2 * (meanBox P₁ P₂ fun p => G p.2.1 * u p 0) + ∫ y in (-1 : ℝ)..1, G y ^ 2) := by
  rw [norm_add_sq_real, sys_inner, sys_norm_rep h₁ h₂ w, sys_norm_rep h₁ h₂ hg, inner_shift h₁ h₂ w.fst hg.fst]
  have : (meanBox P₁ P₂ fun p => ‖shiftField G p‖ ^ 2) = ∫ y in (-1 : ℝ)..1, G y ^ 2 := by
    refine Eq.trans (congrArg _ (funext fun p => ?_)) (meanBox_height h₁ h₂ (w := fun y => G y ^ 2) (HG.smooth.continuous.pow 2))
    rw [norm_sq_field]
    simp [shiftField]
  rw [this]
  ring

theorem sys_trap {ν₁ ℓ C₁ : ℝ} (HG : Profile G G₁ G₂) {g : spaceV (.channel P₁ P₂)} (mg : g ∈ testV (.channel P₁ P₂)) (hg : IsRep g (shiftField G))
    (hA : ∀ u, IsTestField (.channel P₁ P₂) u → -C₁ ≤ (meanBox P₁ P₂ fun p => ν₁ * ‖gradient u p‖ ^ 2 + (1 - G₁ p.2.1) * (u p 0 * u p 1) - ℓ / 2 * ‖u p‖ ^ 2) +
      ν₁ * (meanBox P₁ P₂ fun p => G₁ p.2.1 * gradient u p (1, 0)) - ℓ / 2 * (2 * (meanBox P₁ P₂ fun p => G p.2.1 * u p 0) + ∫ y in (-1 : ℝ)..1, G y ^ 2)) :
    ∀ v, ℓ / 2 * ‖(sys h₁ h₂).emb v + (sys h₁ h₂).emb g‖ ^ 2 - P₁ * P₂ * C₁ ≤
      (sys h₁ h₂).energy ν₁ v - (sys h₁ h₂).lin ν₁ v g - (sys h₁ h₂).conv g ((sys h₁ h₂).emb v) := by
  simp only [sys_lin_shift h₁ h₂ HG hg]
  refine V_induction ?_ fun v hv => ?_
  · exact isClosed_le ((continuous_const.mul (((sys h₁ h₂).emb.continuous.add continuous_const).norm.pow 2)).sub continuous_const)
      (((continuous_energy h₁ h₂ ν₁).sub (continuous_const.mul (continuous_dir_left h₁ h₂ g))).sub (continuous_conv_emb h₁ h₂ mg))
  obtain ⟨u, hu, w⟩ := rep_of_mem hv
  have hPP : 0 < P₁ * P₂ := mul_pos h₁ h₂
  have a1 := hA u hu
  have e3 : (sys h₁ h₂).conv g ((sys h₁ h₂).emb v) = P₁ * P₂ * meanBox P₁ P₂ fun p => G₁ p.2.1 * (u p 0 * u p 1) := (sys_conv h₁ h₂ hg.snd _).trans (conv_shift h₁ h₂ w.fst HG)
  rw [sys_norm_add_shift h₁ h₂ HG hg w, sys_energy_rep h₁ h₂ ν₁ w, sys_dir, inner_grad_shift h₁ h₂ w.snd HG hg.snd, e3]
  rw [mean_split hu HG.smooth₁.continuous] at a1
  have := mul_le_mul_of_nonneg_left a1 hPP.le
  linarith

theorem sys_dir_shift (HG : Profile G G₁ G₂) {g : spaceV (.channel P₁ P₂)} (hg : IsRep g (shiftField G)) : (sys h₁ h₂).dir g g = P₁ * P₂ * ∫ y in (-1 : ℝ)..1, G₁ y ^ 2 := by
  rw [sys_dir, inner_grad_shift h₁ h₂ hg.snd HG hg.snd]
  refine congrArg (P₁ * P₂ * ·) (Eq.trans (congrArg _ (funext fun p => ?_)) (meanBox_height h₁ h₂ (w := fun y => G₁ y ^ 2) (HG.smooth₁.continuous.pow 2)))
  rw [HG.gradient_shift]
  simp
  ring

/-- The terms with the two rolls for a test field. -/
theorem sys_rolls (HS : Profile S S₁ S₂) {φ ψ : spaceV (.channel P₁ P₂)} (hφ : IsRep φ (rollAt (2 * Real.pi / P₂) S S₁ 0)) (hψ : IsRep ψ (rollAt (2 * Real.pi / P₂) S S₁ (Real.pi / 2)))
    {v : spaceV (.channel P₁ P₂)} {u : Point → Vec} (hu : IsTestField (.channel P₁ P₂) u) (w : IsRep v u) :
    inner ℝ ((sys h₁ h₂).emb v) ((sys h₁ h₂).emb φ) = P₁ * P₂ * projC P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u ∧
    inner ℝ ((sys h₁ h₂).emb v) ((sys h₁ h₂).emb ψ) = P₁ * P₂ * projS P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u ∧
    (sys h₁ h₂).dir v φ = P₁ * P₂ * gradC P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) S₁ (fun y => S₂ y / (2 * Real.pi / P₂)) u ∧ (sys h₁ h₂).dir v ψ = P₁ * P₂ * gradS P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) S₁ (fun y => S₂ y / (2 * Real.pi / P₂)) u ∧
    (sys h₁ h₂).conv φ ((sys h₁ h₂).emb v) = P₁ * P₂ * couplingC P₁ P₂ S₁ (fun y => (2 * Real.pi / P₂ * S y + S₂ y / (2 * Real.pi / P₂)) / 2) u ∧
    (sys h₁ h₂).conv ψ ((sys h₁ h₂).emb v) = P₁ * P₂ * couplingS P₁ P₂ S₁ (fun y => (2 * Real.pi / P₂ * S y + S₂ y / (2 * Real.pi / P₂)) / 2) u := by
  have i1 := inner_roll h₁ h₂ hu w.fst HS hφ.fst
  have i2 := inner_roll h₁ h₂ hu w.fst HS hψ.fst
  have j1 := inner_grad_roll h₁ h₂ hu w.snd HS hφ.snd
  have j2 := inner_grad_roll h₁ h₂ hu w.snd HS hψ.snd
  have t1 := conv_roll h₁ h₂ hu w.fst HS 0
  have t2 := conv_roll h₁ h₂ hu w.fst HS (Real.pi / 2)
  rw [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero] at i1 j1 t1
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, one_mul, zero_mul, zero_add] at i2 j2 t2
  exact ⟨i1, i2, j1, j2, (sys_conv h₁ h₂ hφ.snd _).trans t1, (sys_conv h₁ h₂ hψ.snd _).trans t2⟩

theorem decrease_all {D : Domain} {n e a b g k t t' d : spaceV D → ℝ} (hn : Continuous n) (he : Continuous e) (ha : Continuous a) (hb : Continuous b)
    (hg : Continuous g) (hk : Continuous k) (ht : Continuous t) (ht' : Continuous t') (hd : Continuous d) {r κ₁ ν₀ κ A' δ c s : ℝ}
    (h : ∀ v ∈ testV D, r * n v ≤ e v + κ₁ * ν₀ * ((c * a v + s * b v) * (c * g v + s * k v)) + κ * (s * a v - c * b v) ^ 2 - A' * (c * t v + s * t' v) + δ * d v) (v : spaceV D) :
    r * n v ≤ e v + κ₁ * ν₀ * ((c * a v + s * b v) * (c * g v + s * k v)) + κ * (s * a v - c * b v) ^ 2 - A' * (c * t v + s * t' v) + δ * d v :=
  V_induction (p := fun v => r * n v ≤ e v + κ₁ * ν₀ * ((c * a v + s * b v) * (c * g v + s * k v)) + κ * (s * a v - c * b v) ^ 2 - A' * (c * t v + s * t' v) + δ * d v)
    (isClosed_le (by fun_prop) (by fun_prop)) h v

theorem decrease_all' {D : Domain} {a b g k d : spaceV D → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hg : Continuous g) (hk : Continuous k) (hd : Continuous d) {κ₁ c s : ℝ} (h : ∀ v ∈ testV D, -(1 / 2) * d v ≤ κ₁ * ((c * a v + s * b v) * (c * g v + s * k v))) (v : spaceV D) :
    -(1 / 2) * d v ≤ κ₁ * ((c * a v + s * b v) * (c * g v + s * k v)) :=
  V_induction (p := fun v => -(1 / 2) * d v ≤ κ₁ * ((c * a v + s * b v) * (c * g v + s * k v))) (isClosed_le (by fun_prop) (by fun_prop)) h v

/-- The inequality for mean values, multiplied by the periods. -/
theorem decrease_scale {m a b g k e n d t t' c s ν₀ κ₁ κ A' r δ N E X Y G K T T' D : ℝ} (hP : 0 < m) (eN : N = m * n) (eE : E = m * e) (eX : X = m * a) (eY : Y = m * b)
    (eG : G = m * g) (eK : K = m * k) (eT : T = m * t) (eT' : T' = m * t') (eD : D = m * d)
    (h : r * n ≤ e + κ₁ * ν₀ * ((c * a + s * b) * (c * g + s * k)) + κ * (s * a - c * b) ^ 2 - A' * (c * t + s * t') + δ * d) :
    r * N ≤ E + κ₁ / m * ν₀ * ((c * X + s * Y) * (c * G + s * K)) + κ / m * (s * X - c * Y) ^ 2 - A' * (c * T + s * T') + δ * D := by
  subst eN eE eX eY eG eK eT eT' eD
  have h1 := mul_le_mul_of_nonneg_left h hP.le
  refine le_trans (le_of_eq (by ring)) (h1.trans (le_of_eq ?_))
  field_simp

theorem decrease_scale' {m a b g k d c s κ₁ X Y G K D : ℝ} (hP : 0 < m) (eX : X = m * a) (eY : Y = m * b) (eG : G = m * g) (eK : K = m * k) (eD : D = m * d)
    (h : -(1 / 2) * d ≤ κ₁ * ((c * a + s * b) * (c * g + s * k))) : -(1 / 2) * D ≤ κ₁ / m * ((c * X + s * Y) * (c * G + s * K)) := by
  subst eX eY eG eK eD
  have h1 := mul_le_mul_of_nonneg_left h hP.le
  refine le_trans (le_of_eq (by ring)) (h1.trans (le_of_eq ?_))
  field_simp

theorem sys_decrease {ν₀ κ₁ κ A r δ : ℝ} (HS : Profile S S₁ S₂) {φ ψ : spaceV (.channel P₁ P₂)} (mφ : φ ∈ testV (.channel P₁ P₂)) (mψ : ψ ∈ testV (.channel P₁ P₂))
    (hφ : IsRep φ (rollAt (2 * Real.pi / P₂) S S₁ 0)) (hψ : IsRep ψ (rollAt (2 * Real.pi / P₂) S S₁ (Real.pi / 2)))
    (hB : ∀ u, IsTestField (.channel P₁ P₂) u → ∀ c s A', c ^ 2 + s ^ 2 = 1 → 0 ≤ A' → A' ≤ A → r * (meanBox P₁ P₂ fun p => ‖u p‖ ^ 2) ≤
      (ν₀ * (meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2) + meanBox P₁ P₂ fun p => u p 0 * u p 1) +
      κ₁ * ν₀ * ((c * projC P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u + s * projS P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u) *
        (c * gradC P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) S₁ (fun y => S₂ y / (2 * Real.pi / P₂)) u +
          s * gradS P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) S₁ (fun y => S₂ y / (2 * Real.pi / P₂)) u)) +
      κ * (s * projC P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u - c * projS P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u) ^ 2 -
      A' * (c * couplingC P₁ P₂ S₁ (fun y => (2 * Real.pi / P₂ * S y + S₂ y / (2 * Real.pi / P₂)) / 2) u +
        s * couplingS P₁ P₂ S₁ (fun y => (2 * Real.pi / P₂ * S y + S₂ y / (2 * Real.pi / P₂)) / 2) u) + δ * meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2)
    (c s A' : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (h0 : 0 ≤ A') (h1 : A' ≤ A) : ∀ v, r * ‖(sys h₁ h₂).emb v‖ ^ 2 ≤ (sys h₁ h₂).energy ν₀ v +
      κ₁ / (P₁ * P₂) * ν₀ * ((c * inner ℝ ((sys h₁ h₂).emb v) ((sys h₁ h₂).emb φ) + s * inner ℝ ((sys h₁ h₂).emb v) ((sys h₁ h₂).emb ψ)) *
        (c * (sys h₁ h₂).dir v φ + s * (sys h₁ h₂).dir v ψ)) +
      κ / (P₁ * P₂) * (s * inner ℝ ((sys h₁ h₂).emb v) ((sys h₁ h₂).emb φ) - c * inner ℝ ((sys h₁ h₂).emb v) ((sys h₁ h₂).emb ψ)) ^ 2 -
      A' * (c * (sys h₁ h₂).conv φ ((sys h₁ h₂).emb v) + s * (sys h₁ h₂).conv ψ ((sys h₁ h₂).emb v)) + δ * (sys h₁ h₂).dir v v := by
  refine decrease_all (n := fun v => ‖(sys h₁ h₂).emb v‖ ^ 2) (e := fun v => (sys h₁ h₂).energy ν₀ v) (a := fun v => inner ℝ ((sys h₁ h₂).emb v) ((sys h₁ h₂).emb φ)) (b := fun v => inner ℝ ((sys h₁ h₂).emb v) ((sys h₁ h₂).emb ψ))
    (g := fun v => (sys h₁ h₂).dir v φ) (k := fun v => (sys h₁ h₂).dir v ψ) (t := fun v => (sys h₁ h₂).conv φ ((sys h₁ h₂).emb v)) (t' := fun v => (sys h₁ h₂).conv ψ ((sys h₁ h₂).emb v))
    (d := fun v => (sys h₁ h₂).dir v v)
    (continuous_norm_emb h₁ h₂) (continuous_energy h₁ h₂ ν₀) (continuous_inner_left h₁ h₂ φ) (continuous_inner_left h₁ h₂ ψ) (continuous_dir_left h₁ h₂ φ) (continuous_dir_left h₁ h₂ ψ)
    (continuous_conv_emb h₁ h₂ mφ) (continuous_conv_emb h₁ h₂ mψ) (continuous_dir_self h₁ h₂) fun v hv => ?_
  obtain ⟨u, hu, w⟩ := rep_of_mem hv
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := sys_rolls h₁ h₂ HS hφ hψ hu w
  exact decrease_scale (mul_pos h₁ h₂) (sys_norm_rep h₁ h₂ w) (sys_energy_rep h₁ h₂ ν₀ w) e1 e2 e3 e4 e5 e6 (sys_dir_self h₁ h₂ w) (hB u hu c s A' hcs h0 h1)

theorem sys_decrease' {κ₁ : ℝ} (HS : Profile S S₁ S₂) {φ ψ : spaceV (.channel P₁ P₂)}
    (hφ : IsRep φ (rollAt (2 * Real.pi / P₂) S S₁ 0)) (hψ : IsRep ψ (rollAt (2 * Real.pi / P₂) S S₁ (Real.pi / 2)))
    (hB' : ∀ u, IsTestField (.channel P₁ P₂) u → ∀ c s, c ^ 2 + s ^ 2 = 1 → -(1 / 2) * (meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2) ≤
      κ₁ * ((c * projC P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u + s * projS P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u) *
        (c * gradC P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) S₁ (fun y => S₂ y / (2 * Real.pi / P₂)) u +
          s * gradS P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) S₁ (fun y => S₂ y / (2 * Real.pi / P₂)) u)))
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : ∀ v, -(1 / 2) * (sys h₁ h₂).dir v v ≤
      κ₁ / (P₁ * P₂) * ((c * inner ℝ ((sys h₁ h₂).emb v) ((sys h₁ h₂).emb φ) + s * inner ℝ ((sys h₁ h₂).emb v) ((sys h₁ h₂).emb ψ)) *
        (c * (sys h₁ h₂).dir v φ + s * (sys h₁ h₂).dir v ψ)) := by
  refine decrease_all' (a := fun v => inner ℝ ((sys h₁ h₂).emb v) ((sys h₁ h₂).emb φ)) (b := fun v => inner ℝ ((sys h₁ h₂).emb v) ((sys h₁ h₂).emb ψ))
    (g := fun v => (sys h₁ h₂).dir v φ) (k := fun v => (sys h₁ h₂).dir v ψ) (d := fun v => (sys h₁ h₂).dir v v)
    (continuous_inner_left h₁ h₂ φ) (continuous_inner_left h₁ h₂ ψ) (continuous_dir_left h₁ h₂ φ) (continuous_dir_left h₁ h₂ ψ) (continuous_dir_self h₁ h₂) fun v hv => ?_
  obtain ⟨u, hu, w⟩ := rep_of_mem hv
  obtain ⟨e1, e2, e3, e4, -, -⟩ := sys_rolls h₁ h₂ HS hφ hψ hu w
  exact decrease_scale' (mul_pos h₁ h₂) e1 e2 e3 e4 (sys_dir_self h₁ h₂ w) (hB' u hu c s hcs)

end Hypotheses

/-- **Global stability of plane Couette flow from two inequalities for test fields.** -/
theorem couette_stable_of_fields (h₁ : 0 < P₁) (h₂ : 0 < P₂) {ν₀ ν₁ ν₂ ν ℓ C₁ κ₁ κ A r δ n : ℝ} (hν₀ : 0 ≤ ν₀) (hδ : 0 ≤ δ) (hν₁ : ν₀ + 2 * δ < ν₁) (hν : ν₁ ≤ ν) (hν' : ν < ν₂)
    (hE : (couette P₁ P₂ 0).criticalViscosity ≤ ν₂) (hℓ : 0 < ℓ) {G G₁ G₂ : ℝ → ℝ} (HG : Profile G G₁ G₂)
    (hA : ∀ u, IsTestField (.channel P₁ P₂) u → -C₁ ≤ (meanBox P₁ P₂ fun p => ν₁ * ‖gradient u p‖ ^ 2 + (1 - G₁ p.2.1) * (u p 0 * u p 1) - ℓ / 2 * ‖u p‖ ^ 2) +
      ν₁ * (meanBox P₁ P₂ fun p => G₁ p.2.1 * gradient u p (1, 0)) - ℓ / 2 * (2 * (meanBox P₁ P₂ fun p => G p.2.1 * u p 0) + ∫ y in (-1 : ℝ)..1, G y ^ 2))
    (hC : ν₂ * (∫ y in (-1 : ℝ)..1, G₁ y ^ 2) ≤ 8 * C₁) (hC₀ : 0 ≤ C₁) {S S₁ S₂ : ℝ → ℝ} (HS : Profile S S₁ S₂)
    (hn : (∫ y in (-1 : ℝ)..1, (S y ^ 2 + (S₁ y / (2 * Real.pi / P₂)) ^ 2)) / 2 ≤ n) (hκ₁ : 0 < κ₁) (hA₀ : 0 < A) (hr : 0 < r)
    (hB : ∀ u, IsTestField (.channel P₁ P₂) u → ∀ c s A', c ^ 2 + s ^ 2 = 1 → 0 ≤ A' → A' ≤ A → r * (meanBox P₁ P₂ fun p => ‖u p‖ ^ 2) ≤
      (ν₀ * (meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2) + meanBox P₁ P₂ fun p => u p 0 * u p 1) +
      κ₁ * ν₀ * ((c * projC P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u + s * projS P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u) *
        (c * gradC P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) S₁ (fun y => S₂ y / (2 * Real.pi / P₂)) u +
          s * gradS P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) S₁ (fun y => S₂ y / (2 * Real.pi / P₂)) u)) +
      κ * (s * projC P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u - c * projS P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u) ^ 2 -
      A' * (c * couplingC P₁ P₂ S₁ (fun y => (2 * Real.pi / P₂ * S y + S₂ y / (2 * Real.pi / P₂)) / 2) u +
        s * couplingS P₁ P₂ S₁ (fun y => (2 * Real.pi / P₂ * S y + S₂ y / (2 * Real.pi / P₂)) / 2) u) + δ * meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2)
    (hB' : ∀ u, IsTestField (.channel P₁ P₂) u → ∀ c s, c ^ 2 + s ^ 2 = 1 → -(1 / 2) * (meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2) ≤
      κ₁ * ((c * projC P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u + s * projS P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) u) *
        (c * gradC P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) S₁ (fun y => S₂ y / (2 * Real.pi / P₂)) u +
          s * gradS P₁ P₂ S (fun y => S₁ y / (2 * Real.pi / P₂)) S₁ (fun y => S₂ y / (2 * Real.pi / P₂)) u)))
    (hnum : κ₁ ^ 2 * n * (2 * C₁ / ℓ) < A ^ 2) : (couette P₁ P₂ 0).GloballyStable ν := by
  have hPP : 0 < P₁ * P₂ := mul_pos h₁ h₂
  have hβ : 2 * Real.pi / P₂ ≠ 0 := by positivity
  have hper : 2 * Real.pi / P₂ * P₂ = 2 * Real.pi := by field_simp
  have tg := HG.isTestField_shift P₁ P₂
  obtain ⟨g, mg, hg⟩ := exists_rep tg
  obtain ⟨φ, mφ, hφ⟩ := exists_rep (HS.isTestField_roll (P₁ := P₁) hβ hper 0)
  obtain ⟨ψ, mψ, hψ⟩ := exists_rep (HS.isTestField_roll (P₁ := P₁) hβ hper (Real.pi / 2))
  have key : (sys h₁ h₂).Stable ν :=
    (sys h₁ h₂).stable_of_numbers (ν₀ := ν₀) (ν₁ := ν₁) (ν₂ := ν₂) (ℓ := ℓ) (C := P₁ * P₂ * C₁) (κ₁ := κ₁ / (P₁ * P₂)) (κ := κ / (P₁ * P₂)) (A := A) (r := r) (δ := δ)
      (N := P₁ * P₂ * n) hν₀ hδ hν₁ hν hν' hℓ mg (sys_prod_shift h₁ h₂ HG hg) (sys_skw_shift h₁ h₂ HG hg) (sys_conv_smul_left h₁ h₂ tg.smooth hg) (sys_conv_smul_right h₁ h₂ hg)
      (sys_trap h₁ h₂ HG mg hg hA) (sys_nonneg h₁ h₂ hE)
      (by rw [sys_dir_shift h₁ h₂ HG hg]; have := mul_le_mul_of_nonneg_left hC hPP.le; linarith) (by positivity) mφ mψ (sys_skw_roll h₁ h₂ HS hφ) (sys_skw_roll h₁ h₂ HS hψ)
      (by rw [sys_inner]; exact inner_shift_roll hg.fst hφ.fst) (by rw [sys_inner]; exact inner_shift_roll hg.fst hψ.fst)
      (by rw [sys_inner]; exact inner_rolls h₁ h₂ HS hφ.fst hψ.fst)
      (by rw [sys_norm, integral_roll_sq h₁ h₂ HS (Or.inl rfl) hφ.fst]; exact mul_le_mul_of_nonneg_left hn hPP.le)
      (by rw [sys_norm, integral_roll_sq h₁ h₂ HS (Or.inr rfl) hψ.fst]; exact mul_le_mul_of_nonneg_left hn hPP.le)
      (div_pos hκ₁ hPP) hA₀ hr (fun v c s A' hcs h0 h1 => sys_decrease h₁ h₂ HS mφ mψ hφ hψ hB c s A' hcs h0 h1 v)
      (fun v c s hcs => sys_decrease' h₁ h₂ HS hφ hψ hB' c s hcs v)
      (lt_of_eq_of_lt (by field_simp) hnum)
  exact ((couette P₁ P₂ 0).system_stable (Roll.admissible_couette h₁ h₂ 0) trivial).1 key

end ShearStability.Cert
