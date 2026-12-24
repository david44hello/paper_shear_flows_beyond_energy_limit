-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Place
public import ShearStability.Concrete.TestPairs

/-!
# A field of compact support, repeated with the periods of a domain

The translates of the box of periods fill the flow region up to a null set. A smooth field of compact support, repeated with the periods, is a
test field of the domain, and an integral over the flow region against a periodic coefficient is an integral over the box.
-/

@[expose] public section

namespace ShearStability.LocalEq

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- The translates of the box of periods by the vectors `v n` fill the flow region. Without periods there is only one of them. -/
structure Tiling (D : Domain) {ι : Type} (v : ι → Point) : Prop where
  inj : Function.Injective v
  wrap_add : ∀ p ∈ D.cell, ∀ n, D.wrap (p + v n) = p
  height_add : ∀ p n, D.height (p + v n) = D.height p
  cover : ∀ᵐ q : Point, q ∈ D.region → ∃ n, q - v n ∈ D.cell
  finite : ∀ K : Set Point, IsCompact K → {n | v n ∈ K}.Finite
  finite_cell : ∀ K : Set Point, IsCompact K → {n | ∃ p ∈ D.cell, p + v n ∈ K}.Finite
  repeats : ∀ ψ : Point → Vec, HasCompactSupport ψ → D.Repeats fun p => ∑' n, ψ (p + v n)

/-- The field `ψ`, repeated with the periods. -/
noncomputable def repeated {ι : Type} (v : ι → Point) (ψ : Point → Vec) (p : Point) : Vec := ∑' n, ψ (p + v n)

section Repeated

variable {D : Domain} {ι : Type} {v : ι → Point} {ψ : Point → Vec}

/-- Near every point only finitely many translates of a field of compact support are not zero. -/
theorem exists_finset (T : Tiling D v) (hc : HasCompactSupport ψ) (p₀ : Point) :
    ∃ S : Finset ι, ∀ᶠ p in 𝓝 p₀, ∀ n ∉ S, ψ (p + v n) = 0 := by
  have hK : IsCompact ((fun q : Point × Point => q.1 - q.2) '' (tsupport ψ ×ˢ Metric.closedBall p₀ 1)) :=
    (IsCompact.prod hc (isCompact_closedBall p₀ 1)).image (by fun_prop)
  refine ⟨(T.finite _ hK).toFinset, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds p₀ one_pos] with p hp n hn
  by_contra hne
  refine hn ((T.finite _ hK).mem_toFinset.2 ⟨(p + v n, p), ⟨subset_tsupport _ hne, hp⟩, ?_⟩)
  simp

/-- In the box of periods only finitely many translates are not zero. -/
theorem exists_finset_cell (T : Tiling D v) (hc : HasCompactSupport ψ) :
    ∃ S : Finset ι, ∀ n ∉ S, ∀ p ∈ D.cell, ψ (p + v n) = 0 := by
  refine ⟨(T.finite_cell _ hc).toFinset, fun n hn p hp => ?_⟩
  by_contra hne
  exact hn ((T.finite_cell _ hc).mem_toFinset.2 ⟨p, hp, subset_tsupport _ hne⟩)

theorem repeated_eq_sum {S : Finset ι} {p : Point} (h : ∀ n ∉ S, ψ (p + v n) = 0) :
    repeated v ψ p = ∑ n ∈ S, ψ (p + v n) := tsum_eq_sum h

theorem contDiff_translate (hψ : ContDiff ℝ ∞ ψ) (a : Point) : ContDiff ℝ ∞ fun p => ψ (p + a) :=
  hψ.comp (contDiff_id.add contDiff_const)

theorem gradient_translate (ψ : Point → Vec) (a p : Point) : gradient (fun p => ψ (p + a)) p = gradient ψ (p + a) := by
  ext ⟨j, i⟩
  simp only [gradient_apply, partialD]
  rw [fderiv_comp_add_right (f := fun x => ψ x i) a]

theorem gradient_sum (S : Finset ι) {f : ι → Point → Vec} (hf : ∀ n, ContDiff ℝ ∞ (f n)) (p : Point) :
    gradient (fun p => ∑ n ∈ S, f n p) p = ∑ n ∈ S, gradient (f n) p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun gradient_zero p
  | insert m S hm ih =>
    simp only [Finset.sum_insert hm]
    rw [← ih]
    exact congrFun (gradient_add (hf m) (ContDiff.sum fun n _ => hf n)) p

theorem gradient_congr {φ χ : Point → Vec} {p : Point} (h : φ =ᶠ[𝓝 p] χ) : gradient φ p = gradient χ p := by
  ext ⟨j, i⟩
  simp only [gradient_apply, partialD]
  have hi : (fun x => φ x i) =ᶠ[𝓝 p] fun x => χ x i := h.mono fun x hx => by simp only [hx]
  rw [hi.fderiv_eq]

theorem gradient_repeated {S : Finset ι} {p₀ : Point} (hψ : ContDiff ℝ ∞ ψ) (h : ∀ᶠ p in 𝓝 p₀, ∀ n ∉ S, ψ (p + v n) = 0) :
    gradient (repeated v ψ) p₀ = ∑ n ∈ S, gradient ψ (p₀ + v n) := by
  have he : repeated v ψ =ᶠ[𝓝 p₀] fun p => ∑ n ∈ S, ψ (p + v n) := h.mono fun p hp => repeated_eq_sum hp
  rw [gradient_congr he, gradient_sum S (fun n => contDiff_translate hψ (v n))]
  exact Finset.sum_congr rfl fun n _ => gradient_translate ψ (v n) p₀

/-- A smooth divergence-free field of compact support, zero near the walls, gives a test field of the domain. -/
theorem isTestField_repeated (T : Tiling D v) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hdiv : ∀ p, divergence ψ p = 0)
    (hwall : ∃ ρ < 1, ∀ p, ρ ≤ D.height p → ψ p = 0) : IsTestField D (repeated v ψ) where
  smooth := by
    refine contDiff_iff_contDiffAt.2 fun p₀ => ?_
    obtain ⟨S, hS⟩ := exists_finset T hc p₀
    have he : repeated v ψ =ᶠ[𝓝 p₀] fun p => ∑ n ∈ S, ψ (p + v n) := hS.mono fun p hp => repeated_eq_sum hp
    exact (ContDiff.sum fun n _ => contDiff_translate hψ (v n)).contDiffAt.congr_of_eventuallyEq he
  repeats := T.repeats ψ hc
  divergence_eq_zero := fun p₀ => by
    obtain ⟨S, hS⟩ := exists_finset T hc p₀
    rw [divergence_eq_sum_gradient, gradient_repeated hψ hS]
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun n _ => hdiv (p₀ + v n)
  zero_near_walls := by
    obtain ⟨ρ, hρ, hzero⟩ := hwall
    refine ⟨ρ, hρ, fun p hp => ?_⟩
    rw [repeated_eq_sum (S := ∅) fun n _ => hzero _ (by rwa [T.height_add]), Finset.sum_empty]

end Repeated

/-! ## Unfolding of integrals -/

section Unfold

variable {D : Domain} {ι : Type} {v : ι → Point}

theorem mem_region_of_sub_mem_cell (T : Tiling D v) {q : Point} {n : ι} (h : q - v n ∈ D.cell) : q ∈ D.region := by
  have := D.cell_subset_region h
  rw [Domain.region, mem_setOf_eq, ← T.height_add (q - v n) n, sub_add_cancel] at this
  exact this

theorem isAddRightInvariant_volume : (volume : Measure Point).IsAddRightInvariant :=
  inferInstanceAs ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddRightInvariant

theorem unfold (T : Tiling D v) (S : Finset ι) {A : Point → ℝ} (hzero : ∀ n ∉ S, ∀ p ∈ D.cell, A (p + v n) = 0)
    (hint : ∀ n ∈ S, Integrable (fun p => A (p + v n)) D.boxMeasure) :
    IntegrableOn A D.region ∧ ∫ q in D.region, A q = ∫ p, ∑ n ∈ S, A (p + v n) ∂D.boxMeasure := by
  have := isAddRightInvariant_volume
  let U : ι → Set Point := fun n => {q | q - v n ∈ D.cell}
  have hU : ∀ n, MeasurableSet (U n) := fun n => D.measurableSet_cell.preimage (measurable_id.sub_const (v n))
  have hpre : ∀ n, (fun p : Point => p + v n) ⁻¹' U n = D.cell := fun n => by
    ext p
    simp [U]
  have hmp : ∀ n, MeasurePreserving (fun p : Point => p + v n) volume volume := fun n => measurePreserving_add_right volume (v n)
  have hemb : ∀ n, MeasurableEmbedding fun p : Point => p + v n := fun n => measurableEmbedding_addRight (v n)
  have hintU : ∀ n ∈ S, IntegrableOn A (U n) := fun n hn => by
    rw [← (hmp n).integrableOn_comp_preimage (hemb n), hpre n]
    exact hint n hn
  have hdisj : Pairwise (Function.onFun Disjoint U) := fun m n hmn => by
    refine Set.disjoint_left.2 fun q hm hn => hmn (T.inj ?_)
    have h₁ := T.wrap_add _ hm m
    have h₂ := T.wrap_add _ hn n
    rw [sub_add_cancel] at h₁ h₂
    exact sub_right_injective (h₁.symm.trans h₂)
  have hsub : (⋃ n ∈ S, U n) ⊆ D.region := iUnion₂_subset fun n _ q hq => mem_region_of_sub_mem_cell T hq
  have hreg : NullMeasurableSet D.region (volume : Measure Point) := D.isOpen_region.measurableSet.nullMeasurableSet
  have hout : ∀ᵐ q : Point, q ∈ D.region \ ⋃ n ∈ S, U n → A q = 0 := by
    filter_upwards [T.cover] with q hq hmem
    obtain ⟨n, hn⟩ := hq hmem.1
    have hnS : n ∉ S := fun h => hmem.2 (mem_iUnion₂.2 ⟨n, h, hn⟩)
    simpa using hzero n hnS _ hn
  have hunion : IntegrableOn A (⋃ n ∈ S, U n) := integrableOn_finset_iUnion.2 hintU
  refine ⟨hunion.of_ae_sdiff_eq_zero hreg hout, ?_⟩
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hreg hsub hout,
    integral_biUnion_finset S (fun n _ => hU n) (fun m _ n _ hmn => hdisj hmn) hintU, integral_finset_sum S hint]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← (hmp n).setIntegral_preimage_emb (hemb n), hpre n]
  rfl

theorem integrable_mul_translate {μ : Measure Point} {a g : Point → ℝ} (ha : LocallyIntegrable a μ) (hg : Continuous g)
    (hc : HasCompactSupport g) (x : Point) : Integrable (fun p => a p * g (p + x)) μ :=
  ha.integrable_smul_right_of_hasCompactSupport (hg.comp (continuous_id.add continuous_const))
    (hc.comp_homeomorph (Homeomorph.addRight x))

theorem hasCompactSupport_component {ψ : Point → Vec} (hc : HasCompactSupport ψ) (i : Fin 3) :
    HasCompactSupport fun p => ψ p i := hc.comp_left (g := fun f : Vec => f i) rfl

theorem gradient_eq_zero_of_notMem {ψ : Point → Vec} {p : Point} (hp : p ∉ tsupport ψ) : gradient ψ p = 0 := by
  rw [gradient_congr (notMem_tsupport_iff_eventuallyEq.1 hp)]
  exact congrFun gradient_zero p

theorem hasCompactSupport_gradient {ψ : Point → Vec} (hc : HasCompactSupport ψ) : HasCompactSupport (gradient ψ) :=
  HasCompactSupport.intro hc fun _ hp => gradient_eq_zero_of_notMem hp

theorem hasCompactSupport_entry {ψ : Point → Vec} (hc : HasCompactSupport ψ) (ji : Fin 3 × Fin 3) :
    HasCompactSupport fun p => gradient ψ p ji := (hasCompactSupport_gradient hc).comp_left (g := fun f : Mat => f ji) rfl

/-- The density `a · ψ + b : ∇ψ`. -/
noncomputable def testDensity (a : Fin 3 → ℝ) (b : Fin 3 × Fin 3 → ℝ) (g : Vec) (H : Mat) : ℝ := ∑ i, a i * g i + ∑ ji, b ji * H ji

theorem testDensity_sum {S : Finset ι} (a : Fin 3 → ℝ) (b : Fin 3 × Fin 3 → ℝ) (g : ι → Vec) (H : ι → Mat) :
    ∑ n ∈ S, testDensity a b (g n) (H n) = testDensity a b (∑ n ∈ S, g n) (∑ n ∈ S, H n) := by
  simp only [testDensity, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_comm

/-- An integral over the flow region, of a periodic coefficient against a field of compact support, is the integral over the box against the
repeated field. -/
theorem unfold_test (T : Tiling D v) {a : Fin 3 → Point → ℝ} {b : Fin 3 × Fin 3 → Point → ℝ}
    (ha : ∀ i, LocallyIntegrable (a i) D.boxMeasure) (hb : ∀ ji, LocallyIntegrable (b ji) D.boxMeasure) {ψ : Point → Vec}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    IntegrableOn (fun q => testDensity (fun i => a i (D.wrap q)) (fun ji => b ji (D.wrap q)) (ψ q) (gradient ψ q)) D.region ∧
      ∫ q in D.region, testDensity (fun i => a i (D.wrap q)) (fun ji => b ji (D.wrap q)) (ψ q) (gradient ψ q) =
        ∫ p, testDensity (fun i => a i p) (fun ji => b ji p) (repeated v ψ p) (gradient (repeated v ψ) p) ∂D.boxMeasure := by
  obtain ⟨S, hS⟩ := exists_finset_cell T hc
  have hnear : ∀ p ∈ D.cell, ∀ᶠ q in 𝓝 p, ∀ n ∉ S, ψ (q + v n) = 0 := fun p hp =>
    Filter.mem_of_superset (D.isOpen_cell.mem_nhds hp) fun q hq n hn => hS n hn q hq
  have hgrad : ∀ n ∉ S, ∀ p ∈ D.cell, gradient ψ (p + v n) = 0 := fun n hn p hp => by
    rw [← gradient_translate, gradient_congr (χ := 0) ((hnear p hp).mono fun q hq => hq n hn)]
    exact congrFun gradient_zero p
  have hcont : ∀ i, Continuous fun p => ψ p i := fun i => (contDiff_component hψ i).continuous
  have hcont' : ∀ ji, Continuous fun p => gradient ψ p ji := fun ji =>
    (EuclideanSpace.proj (𝕜 := ℝ) ji).continuous.comp (continuous_gradient hψ)
  have hwrap : ∀ n, ∀ᵐ p ∂D.boxMeasure, D.wrap (p + v n) = p := fun n => D.ae_mem_cell.mono fun p hp => T.wrap_add p hp n
  obtain ⟨h₁, h₂⟩ := unfold T S
    (A := fun q => testDensity (fun i => a i (D.wrap q)) (fun ji => b ji (D.wrap q)) (ψ q) (gradient ψ q))
    (fun n hn p hp => by simp [testDensity, hS n hn p hp, hgrad n hn p hp]) fun n _ => by
      have h : Integrable (fun p => testDensity (fun i => a i p) (fun ji => b ji p) (ψ (p + v n)) (gradient ψ (p + v n)))
          D.boxMeasure :=
        (integrable_finset_sum _ fun i _ => integrable_mul_translate (ha i) (hcont i) (hasCompactSupport_component hc i) _).add
          (integrable_finset_sum _ fun ji _ => integrable_mul_translate (hb ji) (hcont' ji) (hasCompactSupport_entry hc ji) _)
      refine h.congr ((hwrap n).mono fun p hp => ?_)
      simp only [hp]
  refine ⟨h₁, h₂.trans (integral_congr_ae ?_)⟩
  filter_upwards [D.ae_mem_cell] with p hp
  simp only [T.wrap_add p hp]
  rw [testDensity_sum, repeated_eq_sum fun n hn => hS n hn p hp, gradient_repeated hψ (hnear p hp)]

end Unfold

end ShearStability.LocalEq
