-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.Critical
public import ShearStability.Abstract.Observability

/-!
# The critical fields as a finite-dimensional subspace of `H`, and finite sums of products of linear forms

The skew part of the operator acts on the critical fields as a skew map `rot`. The main result of this file is
`exists_gap_form`: on the fields that are orthogonal to an invariant space `K₁` of critical fields, twice the energy form
minus the derivative of a small finite sum of squares is coercive, if no critical field orthogonal to `K₁` is a neutral
wave.
-/

@[expose] public section

namespace ShearStability.Abstract

open MeasureTheory Set Filter Topology

section Forms

variable {X Y H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The bilinear form `⟨T x, S y⟩`. -/
noncomputable def pair (T : X →L[ℝ] H) (S : Y →L[ℝ] H) : X →L[ℝ] Y →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp (innerSL ℝ) T S

theorem pair_apply (T : X →L[ℝ] H) (S : Y →L[ℝ] H) (x : X) (y : Y) : pair T S x y = inner ℝ (T x) (S y) := rfl

/-- The bilinear form `2 Σ σ_i p(u, φ_i) q(v, φ_i)`. -/
noncomputable def sumForm {ι : Type*} [Fintype ι] (p q : X →L[ℝ] Y →L[ℝ] ℝ) (σ : ι → ℝ) (φ : ι → Y) (u v : X) : ℝ :=
  2 * ∑ i, σ i * p u (φ i) * q v (φ i)

theorem sumForm_add_left {ι : Type*} [Fintype ι] (p q : X →L[ℝ] Y →L[ℝ] ℝ) (σ : ι → ℝ) (φ : ι → Y) (u w v : X) :
    sumForm p q σ φ (u + w) v = sumForm p q σ φ u v + sumForm p q σ φ w v := by
  simp only [sumForm, ← mul_add, ← Finset.sum_add_distrib, map_add, ContinuousLinearMap.add_apply]
  exact congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => by ring)

theorem sumForm_add_right {ι : Type*} [Fintype ι] (p q : X →L[ℝ] Y →L[ℝ] ℝ) (σ : ι → ℝ) (φ : ι → Y) (u v w : X) :
    sumForm p q σ φ u (v + w) = sumForm p q σ φ u v + sumForm p q σ φ u w := by
  simp only [sumForm, ← mul_add, ← Finset.sum_add_distrib, map_add, ContinuousLinearMap.add_apply]

theorem abs_apply_le (p : X →L[ℝ] Y →L[ℝ] ℝ) (u : X) (y : Y) : |p u y| ≤ ‖p‖ * ‖u‖ * ‖y‖ := p.le_opNorm₂ u y

/-- The form `sumForm` is bounded. -/
theorem exists_sumForm_bound {ι : Type*} [Fintype ι] (p q : X →L[ℝ] Y →L[ℝ] ℝ) (σ : ι → ℝ) (φ : ι → Y) :
    ∃ C, 0 ≤ C ∧ ∀ u v, |sumForm p q σ φ u v| ≤ C * ‖u‖ * ‖v‖ := by
  refine ⟨2 * ∑ i, |σ i| * (‖p‖ * ‖φ i‖) * (‖q‖ * ‖φ i‖), by positivity, fun u v => ?_⟩
  rw [sumForm, abs_mul, abs_two, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) two_pos.le
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_mul]
  calc |σ i| * |p u (φ i)| * |q v (φ i)| ≤ |σ i| * (‖p‖ * ‖u‖ * ‖φ i‖) * (‖q‖ * ‖v‖ * ‖φ i‖) := by
        gcongr <;> exact abs_apply_le _ _ _
    _ = _ := by ring

/-- The form `sumForm` changes little if the vectors `φ_i` change little. -/
theorem eventually_sumForm_near {ι : Type*} [Fintype ι] (p q : X →L[ℝ] Y →L[ℝ] ℝ) (σ : ι → ℝ) (v : ι → Y) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ φ in 𝓝 v, ∀ u, |sumForm p q σ φ u u - sumForm p q σ v u u| ≤ ε * ‖u‖ ^ 2 := by
  let F : (ι → Y) → ℝ := fun φ =>
    2 * ∑ i, |σ i| * (‖p‖ * ‖q‖ * (‖φ i - v i‖ * ‖φ i‖ + ‖v i‖ * ‖φ i - v i‖))
  have hF : Continuous F := by fun_prop
  have hF0 : F v = 0 := by simp [F]
  have h1 : ∀ᶠ φ in 𝓝 v, F φ < ε := by
    have h2 := hF.tendsto v
    rw [hF0] at h2
    exact h2.eventually_lt_const hε
  filter_upwards [h1] with φ hφ u
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hφ.le (by positivity))
  simp only [sumForm, F]
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) two_pos.le
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h3 : σ i * p u (φ i) * q u (φ i) - σ i * p u (v i) * q u (v i)
      = σ i * (p u (φ i - v i) * q u (φ i) + p u (v i) * q u (φ i - v i)) := by
    simp only [map_sub]; ring
  rw [h3, abs_mul]
  calc |σ i| * |p u (φ i - v i) * q u (φ i) + p u (v i) * q u (φ i - v i)|
      ≤ |σ i| * (|p u (φ i - v i)| * |q u (φ i)| + |p u (v i)| * |q u (φ i - v i)|) := by
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ |σ i| * ((‖p‖ * ‖u‖ * ‖φ i - v i‖) * (‖q‖ * ‖u‖ * ‖φ i‖) + (‖p‖ * ‖u‖ * ‖v i‖) * (‖q‖ * ‖u‖ * ‖φ i - v i‖)) := by
        gcongr <;> exact abs_apply_le _ _ _
    _ = _ := by ring

end Forms

/-- A form that is coercive in `y` only, plus a small multiple of a form that is coercive in `x`. -/
theorem exists_small_combination {c₁ δ C : ℝ} (hc : 0 < c₁) (hδ : 0 < δ) (hC : 0 ≤ C) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ c > 0, ∀ x y : ℝ,
      c * (x ^ 2 + y ^ 2) ≤ 2 * (c₁ * y ^ 2) + ε * (δ * x ^ 2 - C * x * y - C * y ^ 2) := by
  set D : ℝ := C + C ^ 2 / (2 * δ) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨c₁ / (D + 1), by positivity, fun ε hε hle => ⟨min (ε * δ / 2) c₁, by positivity, fun x y => ?_⟩⟩
  have h1 : C * x * y ≤ δ / 2 * x ^ 2 + C ^ 2 / (2 * δ) * y ^ 2 := by
    have h2 : δ / 2 * x ^ 2 + C ^ 2 / (2 * δ) * y ^ 2 - C * x * y = (δ * x - C * y) ^ 2 / (2 * δ) := by
      field_simp; ring
    have h3 : 0 ≤ (δ * x - C * y) ^ 2 / (2 * δ) := by positivity
    linarith
  have h4 : ε * D ≤ c₁ := by
    rw [le_div_iff₀ (by positivity)] at hle
    nlinarith
  have h5 : δ / 2 * x ^ 2 - D * y ^ 2 ≤ δ * x ^ 2 - C * x * y - C * y ^ 2 := by rw [hD]; linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hε.le
  have hx : 0 ≤ x ^ 2 := by positivity
  have hy : 0 ≤ y ^ 2 := by positivity
  have h7 := mul_le_mul_of_nonneg_right h4 hy
  have h8 := mul_le_mul_of_nonneg_right (min_le_left (ε * δ / 2) c₁) hx
  have h9 := mul_le_mul_of_nonneg_right (min_le_right (ε * δ / 2) c₁) hy
  linarith

namespace EnergySystem

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (E : EnergySystem H V)

/-- The linearized operator as a continuous bilinear form. -/
noncomputable def linL (ν : ℝ) : V →L[ℝ] V →L[ℝ] ℝ := -ν • E.dir - E.prod + E.skw

theorem linL_apply (ν : ℝ) (u φ : V) : E.linL ν u φ = E.lin ν u φ := by
  simp [linL, lin]

/-- How the derivative of a sum of squares depends on the viscosity. -/
theorem sumForm_linL {ι : Type*} [Fintype ι] (p : V →L[ℝ] V →L[ℝ] ℝ)
    (σ : ι → ℝ) (φ : ι → V) (ν ν' : ℝ) (u v : V) :
    sumForm p (E.linL ν) σ φ u v = sumForm p (E.linL ν') σ φ u v - (ν - ν') * sumForm p E.dir σ φ u v := by
  simp only [sumForm, linL_apply, lin, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Finitely many fields can be replaced by test fields, for every property that holds near the given fields. -/
theorem exists_test_near {ι : Type*} (v : ι → V) {P : (ι → V) → Prop} (h : ∀ᶠ φ in 𝓝 v, P φ) :
    ∃ φ : ι → V, (∀ i, φ i ∈ E.test) ∧ P φ := by
  have hd : Dense (Set.pi univ fun _ : ι => (E.test : Set V)) := dense_pi univ fun _ _ => E.test_dense
  obtain ⟨φ, h1, h2⟩ := ((mem_closure_iff_frequently.1 (hd v)).and_eventually h).exists
  exact ⟨φ, fun i => h1 i (mem_univ i), h2⟩

/-- A test form with any finite index type. -/
theorem exists_testForm {ι : Type*} [Fintype ι] (σ : ι → ℝ) (φ : ι → V) (hφ : ∀ i, φ i ∈ E.test) :
    ∃ Q : E.TestForm, (∀ h, Q.val h = ∑ i, σ i * inner ℝ h (E.emb (φ i)) ^ 2) ∧
      ∀ ν u, Q.rate ν u = sumForm (pair E.emb E.emb) (E.linL ν) σ φ u u := by
  let e := Fintype.equivFin ι
  refine ⟨⟨Fintype.card ι, σ ∘ e.symm, φ ∘ e.symm, fun i => hφ _⟩, fun h => ?_, fun ν u => ?_⟩
  · simp only [TestForm.val, Function.comp_apply]
    exact Equiv.sum_comp e.symm fun i => σ i * inner ℝ h (E.emb (φ i)) ^ 2
  · simp only [sumForm, linL_apply, pair_apply, TestForm.rate, Function.comp_apply]
    rw [← Equiv.sum_comp e.symm fun i => σ i * inner ℝ (E.emb u) (E.emb (φ i)) * E.lin ν u (φ i)]

/-- A finite sum of squares changes little if the fields change little. -/
theorem eventually_val_near {ι : Type*} [Fintype ι] (σ : ι → ℝ) (v : ι → V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ φ in 𝓝 v, ∀ h : H, |∑ i, σ i * inner ℝ h (E.emb (φ i)) ^ 2 - ∑ i, σ i * inner ℝ h (E.emb (v i)) ^ 2|
      ≤ ε * ‖h‖ ^ 2 := by
  let p : H →L[ℝ] V →L[ℝ] ℝ := pair (ContinuousLinearMap.id ℝ H) E.emb
  filter_upwards [eventually_sumForm_near p p σ v (mul_pos two_pos hε)] with φ hφ h
  have h2 := hφ h
  have h3 : ∀ φ : ι → V, sumForm p p σ φ h h = 2 * ∑ i, σ i * inner ℝ h (E.emb (φ i)) ^ 2 := by
    intro φ
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [p, pair_apply, ContinuousLinearMap.id_apply]; ring
  rw [h3, h3, ← mul_sub, abs_mul, abs_two] at h2
  linarith

/-- The critical fields as a finite-dimensional subspace of `H`, with the inverse `lift` of the embedding, and the skew map
`rot` that represents the skew form on it. -/
structure CriticalSpace where
  space : Submodule ℝ H
  finite : FiniteDimensional ℝ space
  lift : space →L[ℝ] V
  rot : space →L[ℝ] H
  lift_critical : ∀ k, lift k ∈ E.critical
  emb_lift : ∀ k, E.emb (lift k) = k
  exists_lift : ∀ v ∈ E.critical, ∃ k, lift k = v
  inner_rot : ∀ k φ, inner ℝ (rot k) (E.emb φ) = E.skw (lift k) φ

/-- Adding a critical field does not change the energy form at `ν_E`. -/
theorem energy_critical_add [CompleteSpace H] [CompleteSpace V] {k : V} (hk : k ∈ E.critical) (w : V) :
    E.energy E.nuE (k + w) = E.energy E.nuE w := by
  have hk' : E.energy E.nuE k = 0 := hk
  rw [E.energy_add, hk', E.critical_equation hk w]; ring

/-- The linearized operator at `ν_E` on a critical field is the skew part. -/
theorem lin_critical [CompleteSpace H] [CompleteSpace V] {k : V} (hk : k ∈ E.critical) (φ : V) :
    E.lin E.nuE k φ = E.skw k φ := by
  have h := E.critical_equation hk φ
  simp only [lin]; linarith

theorem nonempty_criticalSpace [CompleteSpace H] [CompleteSpace V] : Nonempty E.CriticalSpace := by
  obtain ⟨K, hK, hfin⟩ := E.exists_criticalSpace
  obtain ⟨A, hA⟩ := E.exists_skw_vector
  let f : K →ₗ[ℝ] H := (E.emb : V →ₗ[ℝ] H).domRestrict K
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    exact Subtype.ext (E.critical_eq_zero ((hK _).1 k.2) hk)
  let e : K ≃ₗ[ℝ] LinearMap.range f := LinearEquiv.ofInjective f hf
  have hfin' : FiniteDimensional ℝ (LinearMap.range f) := inferInstance
  let j : LinearMap.range f →ₗ[ℝ] V := K.subtype ∘ₗ (e.symm : LinearMap.range f →ₗ[ℝ] K)
  refine ⟨⟨LinearMap.range f, hfin', LinearMap.toContinuousLinearMap j, LinearMap.toContinuousLinearMap (A ∘ₗ j),
    fun k => (hK _).1 (e.symm k).2, fun k => ?_, fun v hv => ⟨e ⟨v, (hK v).2 hv⟩, ?_⟩, fun k φ => hA _ φ⟩⟩
  · exact congrArg Subtype.val (e.apply_symm_apply k)
  · exact congrArg Subtype.val (e.symm_apply_apply ⟨v, (hK v).2 hv⟩)

namespace CriticalSpace

variable {E}
variable (D : E.CriticalSpace)

theorem rot_skew (k l : D.space) : inner ℝ (D.rot k) (l : H) = -inner ℝ (k : H) (D.rot l) := by
  rw [← D.emb_lift l, D.inner_rot, E.skw_skew, ← D.inner_rot, D.emb_lift, real_inner_comm]

theorem inner_rot_self (k : D.space) : inner ℝ (D.rot k) (k : H) = 0 := by
  have h1 := D.rot_skew k k
  rw [real_inner_comm (D.rot k) (k : H)] at h1
  linarith

theorem lin_lift [CompleteSpace H] [CompleteSpace V] (k : D.space) (φ : V) :
    E.lin E.nuE (D.lift k) φ = inner ℝ (D.rot k) (E.emb φ) := by
  rw [E.lin_critical (D.lift_critical k), D.inner_rot]

/-- Two vectors with `rot k = -θ l` and `rot l = θ k`, one of them not zero, give a neutral wave. -/
theorem hasNeutral {θ : ℝ} {k l : D.space} (hk : D.rot k = -θ • (l : H)) (hl : D.rot l = θ • (k : H))
    (h : k ≠ 0 ∨ l ≠ 0) : E.HasNeutral := by
  have hne : ∀ m : D.space, m ≠ 0 → D.lift m ≠ 0 := by
    intro m hm h0
    have h1 := D.emb_lift m
    rw [h0, map_zero] at h1
    exact hm (Subtype.ext h1.symm)
  refine ⟨θ, D.lift k, D.lift_critical k, D.lift l, D.lift_critical l, h.imp (hne k) (hne l), fun φ => ⟨?_, ?_⟩⟩
  · rw [← D.inner_rot, hk, real_inner_smul_left, D.emb_lift]
  · rw [← D.inner_rot, hl, real_inner_smul_left, D.emb_lift]

/-- A neutral wave in terms of the map `rot`. -/
theorem exists_of_hasNeutral (h : E.HasNeutral) : ∃ θ : ℝ, ∃ k l : D.space,
    D.rot k = -θ • (l : H) ∧ D.rot l = θ • (k : H) ∧ (k ≠ 0 ∨ l ≠ 0) := by
  obtain ⟨θ, k₁, hk₁, k₂, hk₂, hne, heq⟩ := h
  obtain ⟨k, rfl⟩ := D.exists_lift k₁ hk₁
  obtain ⟨l, rfl⟩ := D.exists_lift k₂ hk₂
  have huniq : ∀ x y : H, (∀ φ, inner ℝ x (E.emb φ) = inner ℝ y (E.emb φ)) → x = y := by
    intro x y hxy
    refine ext_inner_right ℝ fun h => ?_
    exact E.emb_dense.induction_on (p := fun h => inner ℝ x h = inner ℝ y h) h
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) hxy
  refine ⟨θ, k, l, huniq _ _ fun φ => ?_, huniq _ _ fun φ => ?_, hne.imp ?_ ?_⟩
  · rw [D.inner_rot, (heq φ).1, real_inner_smul_left, D.emb_lift]
  · rw [D.inner_rot, (heq φ).2, real_inner_smul_left, D.emb_lift]
  · rintro h rfl; exact h (map_zero _)
  · rintro h rfl; exact h (map_zero _)

variable [CompleteSpace H] [CompleteSpace V]

/-- A field orthogonal to a space `K₁` of critical fields is a critical field orthogonal to `K₁` plus a field that is
controlled by the energy form. -/
theorem exists_split {K₁ : Submodule ℝ H} (hK₁ : K₁ ≤ D.space) : ∃ c > 0, ∀ w, E.emb w ∈ K₁ᗮ →
    ∃ k : D.space, (k : H) ∈ K₁ᗮ ∧ c * ‖w - D.lift k‖ ^ 2 ≤ E.energy E.nuE w := by
  have hfin := D.finite
  have hfin₁ : FiniteDimensional ℝ K₁ := Submodule.finiteDimensional_of_le hK₁
  obtain ⟨c₀, hc₀, hgap⟩ := E.exists_gap
  set M : ℝ := ‖D.lift‖ * ‖E.emb‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨c₀ / M ^ 2, by positivity, fun w hw => ?_⟩
  obtain ⟨f, hf, hort⟩ := E.exists_critical_part w
  obtain ⟨m, rfl⟩ := D.exists_lift f hf
  let m₁ : D.space := ⟨K₁.starProjection m, hK₁ (K₁.starProjection_apply_mem _)⟩
  set w' := w - D.lift m with hw'
  have hm : (m : H) = E.emb w - E.emb w' := by rw [hw', map_sub, D.emb_lift]; abel
  have hP : K₁.starProjection (m : H) = -K₁.starProjection (E.emb w') := by
    rw [hm, map_sub, K₁.starProjection_apply_eq_zero_iff.2 hw, zero_sub]
  have hm₁ : ‖m₁‖ ≤ ‖E.emb‖ * ‖w'‖ := by
    have h1 : ‖m₁‖ = ‖K₁.starProjection (m : H)‖ := rfl
    rw [h1, hP, norm_neg]
    calc ‖K₁.starProjection (E.emb w')‖ ≤ ‖K₁.starProjection‖ * ‖E.emb w'‖ := K₁.starProjection.le_opNorm _
      _ ≤ 1 * (‖E.emb‖ * ‖w'‖) := by
          gcongr
          · exact K₁.starProjection_norm_le
          · exact E.emb.le_opNorm _
      _ = _ := one_mul _
  refine ⟨m - m₁, K₁.sub_starProjection_mem_orthogonal _, ?_⟩
  have h2 : w - D.lift (m - m₁) = w' + D.lift m₁ := by rw [map_sub, hw']; abel
  have h3 : ‖w - D.lift (m - m₁)‖ ≤ M * ‖w'‖ := by
    rw [h2]
    calc ‖w' + D.lift m₁‖ ≤ ‖w'‖ + ‖D.lift‖ * ‖m₁‖ := (norm_add_le _ _).trans (by gcongr; exact D.lift.le_opNorm _)
      _ ≤ ‖w'‖ + ‖D.lift‖ * (‖E.emb‖ * ‖w'‖) := by gcongr
      _ = M * ‖w'‖ := by rw [hM]; ring
  have h4 : E.energy E.nuE w = E.energy E.nuE w' := by
    rw [← E.energy_critical_add (D.lift_critical m) w', hw', add_sub_cancel]
  calc c₀ / M ^ 2 * ‖w - D.lift (m - m₁)‖ ^ 2 ≤ c₀ / M ^ 2 * (M * ‖w'‖) ^ 2 := by gcongr
    _ = c₀ * ‖w'‖ ^ 2 := by field_simp
    _ ≤ _ := by rw [h4]; exact hgap _ hort

/-- The observer of the skew map on the critical fields orthogonal to `K₁`, made from elements of `V`. -/
theorem exists_field_observer {K₁ : Submodule ℝ H} (hK₁ : K₁ ≤ D.space)
    (hrot : ∀ k : D.space, (k : H) ∈ K₁ → D.rot k ∈ K₁)
    (hno : ∀ θ : ℝ, ∀ k l : D.space, (k : H) ∈ K₁ᗮ → (l : H) ∈ K₁ᗮ → D.rot k = -θ • (l : H) → D.rot l = θ • (k : H) →
      k = 0 ∧ l = 0) :
    ∃ (n : ℕ) (σ : Fin n → ℝ) (ψ : Fin n → V), (∀ i, E.emb (ψ i) ∈ K₁ᗮ) ∧ ∃ δ > 0, ∀ k : D.space, (k : H) ∈ K₁ᗮ →
      2 * ∑ i, σ i * inner ℝ (k : H) (E.emb (ψ i)) * inner ℝ (D.rot k) (E.emb (ψ i)) ≤ -δ * ‖k‖ ^ 2 := by
  have hfin := D.finite
  have hfin₁ : FiniteDimensional ℝ K₁ := Submodule.finiteDimensional_of_le hK₁
  let K₂ : Submodule ℝ H := K₁ᗮ ⊓ D.space
  have hK₂ : K₂ ≤ D.space := inf_le_right
  have hfin₂ : FiniteDimensional ℝ K₂ := Submodule.finiteDimensional_of_le hK₂
  let B : K₂ →ₗ[ℝ] H := (D.rot : D.space →ₗ[ℝ] H) ∘ₗ Submodule.inclusion hK₂
  have hB : ∀ k : K₂, B k = D.rot ⟨k, hK₂ k.2⟩ := fun k => rfl
  obtain ⟨n, σ, a, ha, δ, hδ, hobs⟩ := exists_observer K₂ B (fun k l => D.rot_skew ⟨k, hK₂ k.2⟩ ⟨l, hK₂ l.2⟩)
    (fun θ k l h1 h2 => by
      obtain ⟨h3, h4⟩ := hno θ ⟨k, hK₂ k.2⟩ ⟨l, hK₂ l.2⟩ k.2.1 l.2.1 h1 h2
      exact ⟨Subtype.ext (congrArg (fun x : D.space => (x : H)) h3), Subtype.ext (congrArg (fun x : D.space => (x : H)) h4)⟩)
  have hle : K₂ ⊔ LinearMap.range B ≤ K₁ᗮ := by
    refine sup_le inf_le_left ?_
    rintro _ ⟨k, rfl⟩
    rw [Submodule.mem_orthogonal']
    intro l hl
    have h1 := D.rot_skew ⟨k, hK₂ k.2⟩ ⟨l, hK₁ hl⟩
    rw [(Submodule.mem_orthogonal' _ _).1 k.2.1 _ (hrot ⟨l, hK₁ hl⟩ hl), neg_zero] at h1
    exact h1
  let T : (Fin n → H) → (Fin n → H) := fun x i => x i - K₁.starProjection (x i)
  have hT : Continuous T := by fun_prop
  have hTa : T a = a := funext fun i => by
    simp only [T]
    rw [K₁.starProjection_apply_eq_zero_iff.2 (hle (ha i)), sub_zero]
  let p : K₂ →L[ℝ] H →L[ℝ] ℝ := pair K₂.subtypeL (ContinuousLinearMap.id ℝ H)
  let q : K₂ →L[ℝ] H →L[ℝ] ℝ := pair (LinearMap.toContinuousLinearMap B) (ContinuousLinearMap.id ℝ H)
  have hev : ∀ᶠ x in 𝓝 a, ∀ u, |sumForm p q σ (T x) u u - sumForm p q σ a u u| ≤ δ / 2 * ‖u‖ ^ 2 := by
    have h1 := hT.tendsto a
    rw [hTa] at h1
    exact h1.eventually (eventually_sumForm_near p q σ a (half_pos hδ))
  have hd : DenseRange (Pi.map fun _ : Fin n => (E.emb : V → H)) := DenseRange.piMap fun _ => E.emb_dense
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := ((mem_closure_iff_frequently.1 (hd a)).and_eventually hev).exists
  let ψ : Fin n → V := fun i =>
    v i - D.lift ⟨K₁.starProjection (E.emb (v i)), hK₁ (K₁.starProjection_apply_mem _)⟩
  have hψ : ∀ i, E.emb (ψ i) = T (Pi.map (fun _ : Fin n => (E.emb : V → H)) v) i := by
    intro i
    simp only [ψ, T, map_sub, D.emb_lift, Pi.map_apply]
  refine ⟨n, σ, ψ, fun i => ?_, δ / 2, half_pos hδ, fun k hk => ?_⟩
  · rw [hψ i]; exact K₁.sub_starProjection_mem_orthogonal _
  · have h1 := hv ⟨k, hk, k.2⟩
    have h2 := hobs ⟨k, hk, k.2⟩
    have h3 := (abs_le.1 h1).2
    have h4 : sumForm p q σ a ⟨k, hk, k.2⟩ ⟨k, hk, k.2⟩
        = 2 * ∑ i, σ i * inner ℝ (k : H) (a i) * inner ℝ (B ⟨k, hk, k.2⟩) (a i) := rfl
    have h5 : sumForm p q σ (T (Pi.map (fun _ : Fin n => (E.emb : V → H)) v)) ⟨k, hk, k.2⟩ ⟨k, hk, k.2⟩
        = 2 * ∑ i, σ i * inner ℝ (k : H) (E.emb (ψ i)) * inner ℝ (D.rot k) (E.emb (ψ i)) := by
      simp only [hψ]; rfl
    have h6 : ‖(⟨k, hk, k.2⟩ : K₂)‖ = ‖k‖ := rfl
    rw [h4, h5, h6] at h3
    rw [h6] at h2
    linarith

/-- On the fields orthogonal to an invariant space `K₁` of critical fields, the energy form minus the derivative of a small
sum of squares is coercive, if no critical field orthogonal to `K₁` is a neutral wave. -/
theorem exists_gap_form {K₁ : Submodule ℝ H} (hK₁ : K₁ ≤ D.space)
    (hrot : ∀ k : D.space, (k : H) ∈ K₁ → D.rot k ∈ K₁)
    (hno : ∀ θ : ℝ, ∀ k l : D.space, (k : H) ∈ K₁ᗮ → (l : H) ∈ K₁ᗮ → D.rot k = -θ • (l : H) → D.rot l = θ • (k : H) →
      k = 0 ∧ l = 0) :
    ∃ (n : ℕ) (σ : Fin n → ℝ) (ψ : Fin n → V), (∀ i, E.emb (ψ i) ∈ K₁ᗮ) ∧
      (∀ h : H, |∑ i, σ i * inner ℝ h (E.emb (ψ i)) ^ 2| ≤ ‖h‖ ^ 2 / 4) ∧
      ∃ c > 0, ∀ w, E.emb w ∈ K₁ᗮ →
        c * ‖w‖ ^ 2 ≤ 2 * E.energy E.nuE w - sumForm (pair E.emb E.emb) (E.linL E.nuE) σ ψ w w := by
  obtain ⟨n, σ, ψ, hψ, δ, hδ, hobs⟩ := D.exists_field_observer hK₁ hrot hno
  obtain ⟨c₁, hc₁, hsplit⟩ := D.exists_split hK₁
  set S := sumForm (pair E.emb E.emb) (E.linL E.nuE) σ ψ with hS
  obtain ⟨C, hC, hCS⟩ := exists_sumForm_bound (pair E.emb E.emb) (E.linL E.nuE) σ ψ
  rw [← hS] at hCS
  have hobs' : ∀ k : D.space, (k : H) ∈ K₁ᗮ → S (D.lift k) (D.lift k) ≤ -δ * ‖k‖ ^ 2 := by
    intro k hk
    refine le_of_eq_of_le ?_ (hobs k hk)
    simp only [hS, sumForm, pair_apply, linL_apply, D.emb_lift, D.lin_lift]
  obtain ⟨ε₀, hε₀, hcomb⟩ := exists_small_combination hc₁ hδ (C := C * (2 * ‖D.lift‖ + 1)) (by positivity)
  set M : ℝ := ∑ i, |σ i| * ‖E.emb (ψ i)‖ ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  set ε : ℝ := min ε₀ (1 / (4 * (M + 1))) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨c, hc, hcc⟩ := hcomb ε hε0 (min_le_left _ _)
  refine ⟨n, fun i => ε * σ i, ψ, hψ, fun h => ?_, c / (2 * (‖D.lift‖ ^ 2 + 1)), by positivity, fun w hw => ?_⟩
  · have h1 : ε * M ≤ 1 / 4 := by
      calc ε * M ≤ 1 / (4 * (M + 1)) * (M + 1) := by
            gcongr
            · exact min_le_right _ _
            · linarith
        _ = 1 / 4 := by field_simp
    calc |∑ i, ε * σ i * inner ℝ h (E.emb (ψ i)) ^ 2|
        ≤ ∑ i, |ε * σ i * inner ℝ h (E.emb (ψ i)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ε * (|σ i| * ‖E.emb (ψ i)‖ ^ 2) * ‖h‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos hε0, abs_pow]
          calc ε * |σ i| * |inner ℝ h (E.emb (ψ i))| ^ 2 ≤ ε * |σ i| * (‖h‖ * ‖E.emb (ψ i)‖) ^ 2 := by
                gcongr; exact abs_real_inner_le_norm _ _
            _ = _ := by ring
      _ = ε * M * ‖h‖ ^ 2 := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 1 / 4 * ‖h‖ ^ 2 := by gcongr
      _ = _ := by ring
  · obtain ⟨k, hk, hkw⟩ := hsplit w hw
    set y := w - D.lift k with hy
    have hw' : w = D.lift k + y := by rw [hy]; abel
    have h1 : sumForm (pair E.emb E.emb) (E.linL E.nuE) (fun i => ε * σ i) ψ w w = ε * S w w := by
      simp only [hS, sumForm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hl : ‖D.lift k‖ ≤ ‖D.lift‖ * ‖k‖ := D.lift.le_opNorm k
    have h2 : S w w ≤ -(δ * ‖k‖ ^ 2 - C * (2 * ‖D.lift‖ + 1) * ‖k‖ * ‖y‖ - C * (2 * ‖D.lift‖ + 1) * ‖y‖ ^ 2) := by
      have h3 : S w w = S (D.lift k) (D.lift k) + S (D.lift k) y + S y (D.lift k) + S y y := by
        rw [hw', hS, sumForm_add_left, sumForm_add_right, sumForm_add_right]; ring
      have h4 : S (D.lift k) y ≤ C * (‖D.lift‖ * ‖k‖) * ‖y‖ :=
        (le_abs_self _).trans ((hCS _ _).trans (by gcongr))
      have h5 : S y (D.lift k) ≤ C * ‖y‖ * (‖D.lift‖ * ‖k‖) :=
        (le_abs_self _).trans ((hCS _ _).trans (by gcongr))
      have h6 : S y y ≤ C * ‖y‖ * ‖y‖ := (le_abs_self _).trans (hCS _ _)
      have h7 := hobs' k hk
      have h8 : 0 ≤ C * ‖k‖ * ‖y‖ := by positivity
      have h9 : 0 ≤ C * ‖D.lift‖ * ‖y‖ ^ 2 := by positivity
      rw [h3]; nlinarith
    have h10 := hcc ‖k‖ ‖y‖
    have h11 := mul_le_mul_of_nonneg_left h2 hε0.le
    have h12 : ‖w‖ ^ 2 ≤ 2 * (‖D.lift‖ ^ 2 + 1) * (‖k‖ ^ 2 + ‖y‖ ^ 2) := by
      have h13 : ‖w‖ ≤ ‖D.lift‖ * ‖k‖ + ‖y‖ := by
        calc ‖w‖ = ‖D.lift k + y‖ := by rw [← hw']
          _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
      calc ‖w‖ ^ 2 ≤ (‖D.lift‖ * ‖k‖ + ‖y‖) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (‖D.lift‖ * ‖k‖ - ‖y‖), sq_nonneg ‖k‖, sq_nonneg (‖D.lift‖ * ‖y‖)]
    rw [h1]
    calc c / (2 * (‖D.lift‖ ^ 2 + 1)) * ‖w‖ ^ 2
        ≤ c / (2 * (‖D.lift‖ ^ 2 + 1)) * (2 * (‖D.lift‖ ^ 2 + 1) * (‖k‖ ^ 2 + ‖y‖ ^ 2)) := by gcongr
      _ = c * (‖k‖ ^ 2 + ‖y‖ ^ 2) := by field_simp
      _ ≤ _ := by linarith

/-- The space spanned by the neutral waves among the critical fields. -/
theorem exists_neutralSpace : ∃ K₁ : Submodule ℝ H, K₁ ≤ D.space ∧ (∀ k : D.space, (k : H) ∈ K₁ → D.rot k ∈ K₁) ∧
    (∀ θ : ℝ, ∀ k l : D.space, (k : H) ∈ K₁ᗮ → (l : H) ∈ K₁ᗮ → D.rot k = -θ • (l : H) → D.rot l = θ • (k : H) →
      k = 0 ∧ l = 0) ∧ (E.HasNeutral → ∃ h ∈ K₁, h ≠ 0) := by
  let s : Set H := {h | ∃ θ : ℝ, ∃ k l : D.space, (k : H) = h ∧ D.rot k = -θ • (l : H) ∧ D.rot l = θ • (k : H)}
  have hfst : ∀ (θ : ℝ) (k l : D.space), D.rot k = -θ • (l : H) → D.rot l = θ • (k : H) →
      (k : H) ∈ Submodule.span ℝ s := fun θ k l h1 h2 => Submodule.subset_span ⟨θ, k, l, rfl, h1, h2⟩
  have hsnd : ∀ (θ : ℝ) (k l : D.space), D.rot k = -θ • (l : H) → D.rot l = θ • (k : H) →
      (l : H) ∈ Submodule.span ℝ s := fun θ k l h1 h2 => hfst (-θ) l k (by rw [neg_neg]; exact h2) h1
  have hzero : ∀ k : D.space, (k : H) ∈ (Submodule.span ℝ s)ᗮ → (k : H) ∈ Submodule.span ℝ s → k = 0 := by
    intro k h1 h2
    exact Subtype.ext (inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 h1 _ h2))
  refine ⟨Submodule.span ℝ s, ?_, ?_, ?_, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨θ, k, l, rfl, -, -⟩
    exact k.2
  · have h1 : Submodule.span ℝ s ≤ ((Submodule.span ℝ s).comap (D.rot : D.space →ₗ[ℝ] H)).map D.space.subtype := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨θ, k, l, rfl, h2, h3⟩
      refine ⟨k, ?_, rfl⟩
      change D.rot k ∈ Submodule.span ℝ s
      rw [h2]
      exact Submodule.smul_mem _ _ (hsnd θ k l h2 h3)
    intro k hk
    obtain ⟨k', hk', heq⟩ := h1 hk
    have h4 : k' = k := Subtype.ext heq
    rw [← h4]; exact hk'
  · intro θ k l hk hl h1 h2
    exact ⟨hzero k hk (hfst θ k l h1 h2), hzero l hl (hsnd θ k l h1 h2)⟩
  · intro h
    obtain ⟨θ, k, l, h1, h2, h3⟩ := D.exists_of_hasNeutral h
    rcases h3 with h3 | h3
    · exact ⟨k, hfst θ k l h1 h2, fun h0 => h3 (Subtype.ext h0)⟩
    · exact ⟨l, hsnd θ k l h1 h2, fun h0 => h3 (Subtype.ext h0)⟩

end CriticalSpace

end EnergySystem

end ShearStability.Abstract
