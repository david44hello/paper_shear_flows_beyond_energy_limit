-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.System
public import ShearStability.Concrete.WeakMeasurable
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Leray-Hopf solutions of the flow are the solutions of its energy system
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ## The equation, integrated over the box -/

theorem memLp_component {D : Domain} (f : L2Vec D) (i : Fin 3) : MemLp (fun p => f p i) 2 D.boxMeasure :=
  (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).comp_memLp f

theorem memLp_entry {D : Domain} (G : L2Mat D) (ji : Fin 3 × Fin 3) : MemLp (fun p => G p ji) 2 D.boxMeasure :=
  (EuclideanSpace.proj ji : Mat →L[ℝ] ℝ).comp_memLp G

namespace ShearFlow

theorem integrable_linearDensity (F : ShearFlow) (hF : F.Admissible) (ν : ℝ) (w φ : Pair F.domain) :
    Integrable (fun p => F.linearDensity ν (w.fst p) (w.snd p) (φ.fst p) (φ.snd p) p) F.domain.boxMeasure := by
  obtain ⟨C, hC⟩ := F.exists_base_bound hF
  obtain ⟨hU, hDU⟩ := F.measurable_base hF
  have hb : ∀ᵐ p ∂F.domain.boxMeasure, ‖F.base p‖ ≤ C :=
    ae_restrict_of_forall_mem F.domain.measurableSet_cell fun p hp => (hC p hp).1
  have hDb : ∀ j, ∀ᵐ p ∂F.domain.boxMeasure, ‖partialD j F.base p‖ ≤ C := fun j =>
    ae_restrict_of_forall_mem F.domain.measurableSet_cell fun p hp => (hC p hp).2 j
  have h₁ : Integrable (fun p => ∑ ji, w.snd p ji * φ.snd p ji) F.domain.boxMeasure :=
    integrable_finset_sum _ fun ji _ => (memLp_entry w.snd ji).integrable_mul (memLp_entry φ.snd ji)
  have h₂ : Integrable (fun p => ∑ i, w.snd p (0, i) * φ.fst p i) F.domain.boxMeasure :=
    integrable_finset_sum _ fun i _ => (memLp_entry w.snd (0, i)).integrable_mul (memLp_component φ.fst i)
  have hff : ∀ i j, Integrable (fun p => w.fst p i * φ.fst p j) F.domain.boxMeasure := fun i j =>
    (memLp_component w.fst i).integrable_mul (memLp_component φ.fst j)
  have h₃ : Integrable (fun p => (∑ j, w.fst p j * partialD j F.base p) * φ.fst p 0) F.domain.boxMeasure := by
    have h := integrable_finset_sum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      (hff j 0).bdd_mul (hDU j) (hDb j)
    refine h.congr (Eventually.of_forall fun p => ?_)
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h₄ := ((h₁.const_mul (-ν)).sub (h₂.bdd_mul hU hb)).sub h₃
  exact h₄.add (((hff 1 0).sub (hff 0 1)).const_mul F.rotation)

/-- The right side of the equation for a test field, integrated over the box. -/
theorem integral_rhs (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) (ν : ℝ) (w φ : Pair F.domain)
    {ψ : Point → Vec} (hψ : IsTestField F.domain ψ) (h₁ : φ.fst =ᵐ[F.domain.boxMeasure] ψ)
    (h₂ : φ.snd =ᵐ[F.domain.boxMeasure] gradient ψ) :
    ∫ p, (F.linearDensity ν (w.fst p) (w.snd p) (ψ p) (gradient ψ p) p + convectionDensity ψ (w.fst p) p)
      ∂F.domain.boxMeasure = F.linearForm ν w φ + convPair F.domain φ w.fst := by
  rw [convPair_eq h₂, linearForm, convection,
    ← integral_add (F.integrable_linearDensity hF ν w φ) (integrable_convectionDensity hper hψ w.fst)]
  refine integral_congr_ae ?_
  filter_upwards [h₁, h₂] with p hp₁ hp₂
  rw [hp₁, hp₂]

theorem inner_fst_eq {D : Domain} (f : L2Vec D) {φ : Pair D} {ψ : Point → Vec} (h₁ : φ.fst =ᵐ[D.boxMeasure] ψ) :
    inner ℝ f φ.fst = ∫ p, inner ℝ (f p) (ψ p) ∂D.boxMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h₁] with p hp
  rw [hp]

end ShearFlow

/-! ## Paths in `H` and `V` -/

open Classical in
/-- A path in `L²` as a path in `H`, zero where it leaves `H`. -/
noncomputable def pathH (D : Domain) (u : ℝ → L2Vec D) (t : ℝ) : spaceH D :=
  if h : u t ∈ spaceH D then ⟨u t, h⟩ else 0

open Classical in
/-- A path of pairs as a path in `V`, zero where it leaves `V`. -/
noncomputable def pathV (D : Domain) (u : ℝ → L2Vec D) (G : ℝ → L2Mat D) (t : ℝ) : spaceV D :=
  if h : WithLp.toLp 2 (u t, G t) ∈ spaceV D then ⟨WithLp.toLp 2 (u t, G t), h⟩ else 0

theorem coe_pathH {D : Domain} {u : ℝ → L2Vec D} {t : ℝ} (h : u t ∈ spaceH D) : (pathH D u t : L2Vec D) = u t := by
  rw [pathH, dif_pos h]

theorem coe_pathV {D : Domain} {u : ℝ → L2Vec D} {G : ℝ → L2Mat D} {t : ℝ}
    (h : WithLp.toLp 2 (u t, G t) ∈ spaceV D) : (pathV D u G t : Pair D) = WithLp.toLp 2 (u t, G t) := by
  rw [pathV, dif_pos h]

theorem intervalIntegral_congr_pos {f g : ℝ → ℝ} (h : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), f r = g r) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : ∫ r in s..t, f r = ∫ r in s..t, g r := by
  rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (fun r hr => lt_of_le_of_lt hs hr.1) h)

instance instSFiniteBoxMeasure (D : Domain) : SFinite D.boxMeasure :=
  inferInstanceAs (SFinite (volume.restrict D.cell))

instance instSeparableSpaceL2Vec (D : Domain) : TopologicalSpace.SeparableSpace (L2Vec D) :=
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (L2Vec D) := Lp.SecondCountableTopology
  inferInstance

theorem memLp_pathV {D : Domain} {u : ℝ → L2Vec D} {G : ℝ → L2Mat D}
    (hw : ∀ g : L2Vec D, ContinuousOn (fun t => inner ℝ (u t) g) (Ici 0))
    (hb : ∀ T, ∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C)
    (hV : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), WithLp.toLp 2 (u t, G t) ∈ spaceV D) {T : ℝ}
    (hG : MemLp G 2 (volume.restrict (Ioc 0 T))) : MemLp (pathV D u G) 2 (volume.restrict (Ioc 0 T)) := by
  have hum : AEStronglyMeasurable u (volume.restrict (Ioc 0 T)) := aestronglyMeasurable_of_weaklyContinuousOn hw T
  have hu : MemLp u 2 (volume.restrict (Ioc 0 T)) := by
    obtain ⟨C, hC⟩ := hb T
    exact MemLp.of_bound hum C (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hC t (Ioc_subset_Icc_self ht))
  have hpair : AEStronglyMeasurable (fun t => (WithLp.toLp 2 (u t, G t) : Pair D)) (volume.restrict (Ioc 0 T)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Vec D) (L2Mat D)).symm.continuous.comp_aestronglyMeasurable
      (hum.prodMk hG.aestronglyMeasurable)
  have hcoe : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (pathV D u G t : Pair D) = WithLp.toLp 2 (u t, G t) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hV] with t ht
    exact coe_pathV ht
  have hmeas : AEStronglyMeasurable (pathV D u G) (volume.restrict (Ioc 0 T)) :=
    Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1
      (hpair.congr (hcoe.mono fun t ht => ht.symm))
  refine (hu.norm.add hG.norm).mono' hmeas (hcoe.mono fun t ht => ?_)
  have hsq : ‖(pathV D u G t : Pair D)‖ ^ 2 = ‖u t‖ ^ 2 + ‖G t‖ ^ 2 := by
    rw [ht]
    exact WithLp.prod_norm_sq_eq_of_L2 _
  change ‖(pathV D u G t : Pair D)‖ ≤ ‖u t‖ + ‖G t‖
  nlinarith [norm_nonneg (u t), norm_nonneg (G t), norm_nonneg (pathV D u G t : Pair D)]

/-! ## From Leray-Hopf solutions to solutions of the energy system, and back -/

namespace ShearFlow

variable {F : ShearFlow} (hF : F.Admissible) (hper : F.domain.IsPeriodic) {ν : ℝ}

theorem IsLerayHopf.isSolution {u : ℝ → L2Vec F.domain} {G : ℝ → L2Mat F.domain} (h : F.IsLerayHopf ν u G) :
    (F.system hF hper).IsSolution ν (pathH F.domain u) (pathV F.domain u G) := by
  have hcoe : ∀ t, 0 ≤ t → (pathH F.domain u t : L2Vec F.domain) = u t := fun t ht => coe_pathH (h.mem_H t ht)
  have hnorm : ∀ t, 0 ≤ t → ‖pathH F.domain u t‖ = ‖u t‖ := fun t ht => congrArg norm (hcoe t ht)
  have hcoeV : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ t ∧ (pathV F.domain u G t : Pair F.domain) = WithLp.toLp 2 (u t, G t) := by
    filter_upwards [h.mem_V, ae_restrict_mem measurableSet_Ioi] with t ht ht0
    exact ⟨le_of_lt ht0, coe_pathV ht⟩
  have henergy : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (F.system hF hper).energy ν (pathV F.domain u G t) = F.energyForm ν (WithLp.toLp 2 (u t, G t)) :=
    hcoeV.mono fun t ht => by rw [system_energy, ht.2]
  refine ⟨fun g => ?_, fun T => ?_, ?_, ?_, fun T => ?_, ?_, fun t ht => ?_, ?_⟩
  · refine (h.weakly_continuous g).congr fun t ht => ?_
    change inner ℝ (pathH F.domain u t : L2Vec F.domain) (g : L2Vec F.domain) = _
    rw [hcoe t ht]
  · obtain ⟨C, hC⟩ := h.bounded T
    exact ⟨C, fun t ht => (hnorm t ht.1).trans_le (hC t ht)⟩
  · rw [tendsto_subtype_rng, hcoe 0 le_rfl]
    refine h.initial.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hcoe t (le_of_lt ht)).symm
  · filter_upwards [hcoeV] with t ht
    refine Subtype.ext ?_
    exact (congrArg WithLp.fst ht.2).trans (hcoe t ht.1).symm
  · exact memLp_pathV h.weakly_continuous h.bounded h.mem_V (h.gradient_L2 T)
  · rintro φ ⟨ψ, hψ, h₁, h₂⟩ s t hs hst
    change (φ : Pair F.domain).fst =ᵐ[F.domain.boxMeasure] ψ at h₁
    change (φ : Pair F.domain).snd =ᵐ[F.domain.boxMeasure] gradient ψ at h₂
    rw [inner_system_emb, inner_system_emb, hcoe s hs, hcoe t (hs.trans hst), inner_fst_eq _ h₁, inner_fst_eq _ h₁,
      h.equation ψ hψ s t hs hst]
    refine intervalIntegral_congr_pos ?_ hs hst
    filter_upwards [hcoeV] with r hr
    rw [system_lin, hr.2]
    change _ = _ + convPair F.domain φ (pathH F.domain u r)
    rw [hcoe r hr.1]
    exact F.integral_rhs hF hper ν (WithLp.toLp 2 (u r, G r)) φ hψ h₁ h₂
  · rw [hnorm t ht, hnorm 0 le_rfl, intervalIntegral_congr_pos henergy le_rfl ht]
    exact h.energy_initial t ht
  · filter_upwards [h.energy, ae_restrict_mem measurableSet_Ioi] with s hs hs0 t hst
    have hs0' : 0 ≤ s := le_of_lt hs0
    rw [hnorm t (hs0'.trans hst), hnorm s hs0', intervalIntegral_congr_pos henergy hs0' hst]
    exact hs t hst

theorem isLerayHopf_of_isSolution {u : ℝ → spaceH F.domain} {w : ℝ → spaceV F.domain}
    (h : (F.system hF hper).IsSolution ν u w) :
    F.IsLerayHopf ν (fun t => (u t : L2Vec F.domain)) (fun t => (w t : Pair F.domain).snd) := by
  have hpair : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (WithLp.toLp 2 ((u t : L2Vec F.domain), (w t : Pair F.domain).snd) : Pair F.domain) = w t := by
    filter_upwards [h.lift] with t ht
    rw [← ht]
    rfl
  have henergy : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      F.energyForm ν (WithLp.toLp 2 ((u t : L2Vec F.domain), (w t : Pair F.domain).snd)) =
        (F.system hF hper).energy ν (w t) :=
    hpair.mono fun t ht => by rw [system_energy, ht]
  refine ⟨fun t _ => (u t).2, fun g => ?_, h.bounded, ?_, ?_, fun T => ?_, ?_, fun t ht => ?_, ?_⟩
  · refine (h.weakly_continuous ((spaceH F.domain).orthogonalProjectionOnto g)).congr fun t _ => ?_
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (u t) g).symm
  · exact (continuous_subtype_val.tendsto (u 0)).comp h.initial
  · filter_upwards [hpair] with t ht
    rw [ht]
    exact (w t).2
  · exact F.sndV.comp_memLp' (h.square_integrable T)
  · intro ψ hψ s t hs hst
    obtain ⟨φ, hφ, h₁, h₂⟩ := hψ.exists_pair hper
    have heq := h.equation ⟨φ, testPairs_le_spaceV _ hφ⟩ hφ s t hs hst
    rw [inner_system_emb, inner_system_emb, inner_fst_eq _ h₁, inner_fst_eq _ h₁] at heq
    rw [heq]
    refine intervalIntegral_congr_pos ?_ hs hst
    filter_upwards [hpair] with r hr
    have hrhs := F.integral_rhs hF hper ν (WithLp.toLp 2 ((u r : L2Vec F.domain), (w r : Pair F.domain).snd)) φ
      hψ h₁ h₂
    refine Eq.trans ?_ hrhs.symm
    rw [system_lin, hr]
    exact congrArg (fun f => F.linearForm ν (w r) φ + convPair F.domain φ f) (congrArg WithLp.fst hr)
  · rw [intervalIntegral_congr_pos henergy le_rfl ht]
    exact h.energy_initial t ht
  · filter_upwards [h.energy, ae_restrict_mem measurableSet_Ioi] with s hs hs0 t hst
    rw [intervalIntegral_congr_pos henergy (le_of_lt hs0) hst]
    exact hs t hst

/-! ## Stability -/

theorem system_stable : (F.system hF hper).Stable ν ↔ F.GloballyStable ν := by
  constructor
  · rintro ⟨hL, hA⟩
    refine ⟨fun ε hε => ?_, fun u G h => ?_⟩
    · obtain ⟨δ, hδ, hstab⟩ := hL ε hε
      refine ⟨δ, hδ, fun u G h h0 t ht => ?_⟩
      have hnorm : ∀ t, 0 ≤ t → ‖pathH F.domain u t‖ = ‖u t‖ := fun t ht => congrArg norm (coe_pathH (h.mem_H t ht))
      rw [← hnorm t ht]
      exact hstab _ _ (h.isSolution hF hper) ((hnorm 0 le_rfl).trans_lt h0) t ht
    · have hlim := (continuous_subtype_val.tendsto (0 : spaceH F.domain)).comp (hA _ _ (h.isSolution hF hper))
      refine Tendsto.congr' ?_ hlim
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact coe_pathH (h.mem_H t ht)
  · rintro ⟨hL, hA⟩
    refine ⟨fun ε hε => ?_, fun u w h => ?_⟩
    · obtain ⟨δ, hδ, hstab⟩ := hL ε hε
      exact ⟨δ, hδ, fun u w h h0 t ht => hstab _ _ (isLerayHopf_of_isSolution hF hper h) h0 t ht⟩
    · exact tendsto_subtype_rng.2 (hA _ _ (isLerayHopf_of_isSolution hF hper h))

/-- The existence of Leray-Hopf solutions, for the energy system. -/
theorem system_existence (hex : F.LerayHopfExistence ν) (u₀ : spaceH F.domain) :
    ∃ u w, (F.system hF hper).IsSolution ν u w ∧ u 0 = u₀ := by
  obtain ⟨u, G, h, h0⟩ := hex u₀ u₀.2
  refine ⟨_, _, h.isSolution hF hper, Subtype.ext ?_⟩
  rw [coe_pathH (h.mem_H 0 le_rfl), h0]

end ShearFlow

end ShearStability
