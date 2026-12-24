-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.Setup
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The energy limit is attained, the critical fields have finite dimension, and the energy form has a gap
-/

@[expose] public section

namespace ShearStability.Abstract

open MeasureTheory Set Filter Topology

namespace EnergySystem

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V] (E : EnergySystem H V)

theorem exists_dir_coercive : ∃ c > 0, ∀ u : V, c * ‖u‖ ^ 2 ≤ E.dir u u := E.dir_coercive

theorem dir_nonneg (u : V) : 0 ≤ E.dir u u := by
  obtain ⟨c, hc, h⟩ := E.dir_coercive
  exact le_trans (by positivity) (h u)

theorem dir_pos {u : V} (hu : u ≠ 0) : 0 < E.dir u u := by
  obtain ⟨c, hc, h⟩ := E.dir_coercive
  have : 0 < ‖u‖ := norm_pos_iff.2 hu
  exact lt_of_lt_of_le (by positivity) (h u)

/-- The production is bounded by the energy. -/
theorem exists_prod_le : ∃ C, 0 ≤ C ∧ ∀ u : V, |E.prod u u| ≤ C * ‖E.emb u‖ ^ 2 := by
  obtain ⟨C, hC⟩ := E.prod_bound
  refine ⟨max C 0, le_max_right _ _, fun u => (hC u u).trans ?_⟩
  have h : 0 ≤ ‖E.emb u‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left C 0) h]

/-- The production is bounded by the dissipation. -/
theorem exists_prod_le_dir : ∃ C, 0 ≤ C ∧ ∀ u : V, |E.prod u u| ≤ C * E.dir u u := by
  obtain ⟨C, hC0, hC⟩ := E.exists_prod_le
  obtain ⟨c, hc, h⟩ := E.dir_coercive
  refine ⟨C * ‖E.emb‖ ^ 2 / c, by positivity, fun u => (hC u).trans ?_⟩
  have h1 : ‖E.emb u‖ ^ 2 ≤ (‖E.emb‖ * ‖u‖) ^ 2 := by
    gcongr; exact E.emb.le_opNorm u
  calc C * ‖E.emb u‖ ^ 2 ≤ C * (‖E.emb‖ * ‖u‖) ^ 2 := by gcongr
    _ = C * ‖E.emb‖ ^ 2 / c * (c * ‖u‖ ^ 2) := by field_simp
    _ ≤ C * ‖E.emb‖ ^ 2 / c * E.dir u u := by gcongr; exact h u

theorem bddAbove_quotients : BddAbove {r | ∃ u : V, u ≠ 0 ∧ r = -E.prod u u / E.dir u u} := by
  obtain ⟨C, hC0, hC⟩ := E.exists_prod_le_dir
  refine ⟨C, ?_⟩
  rintro r ⟨u, hu, rfl⟩
  rw [div_le_iff₀ (E.dir_pos hu)]
  exact (neg_le_abs _).trans (hC u)

theorem nuE_pos : 0 < E.nuE := by
  obtain ⟨u, hu⟩ := E.prod_neg
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  exact lt_of_lt_of_le (div_pos (neg_pos.2 hu) (E.dir_pos hu0)) (le_csSup E.bddAbove_quotients ⟨u, hu0, rfl⟩)

theorem energy_nuE_nonneg (u : V) : 0 ≤ E.energy E.nuE u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [energy]
  have h := le_csSup E.bddAbove_quotients ⟨u, hu, rfl⟩
  rw [div_le_iff₀ (E.dir_pos hu)] at h
  simp only [energy]; unfold nuE; linarith

/-- The energy of a sum. -/
theorem energy_add (ν : ℝ) (u w : V) :
    E.energy ν (u + w) = E.energy ν u + 2 * (ν * E.dir u w + E.prod u w) + E.energy ν w := by
  simp only [energy, map_add, ContinuousLinearMap.add_apply, E.dir_symm w u, E.prod_symm w u]; ring

theorem energy_smul (ν a : ℝ) (u : V) : E.energy ν (a • u) = a ^ 2 * E.energy ν u := by
  simp only [energy, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

theorem continuous_energy (ν : ℝ) : Continuous (E.energy ν) := by
  have h1 : Continuous fun u : V => E.dir u u := E.dir.continuous.clm_apply continuous_id
  have h2 : Continuous fun u : V => E.prod u u := E.prod.continuous.clm_apply continuous_id
  exact (continuous_const.mul h1).add h2

/-- A critical field solves the linear critical equation. -/
theorem critical_equation {k : V} (hk : k ∈ E.critical) (φ : V) : E.nuE * E.dir k φ + E.prod k φ = 0 := by
  have hk' : E.energy E.nuE k = 0 := hk
  set g := E.nuE * E.dir k φ + E.prod k φ with hg
  have h : ∀ a : ℝ, 0 ≤ 2 * a * g + E.energy E.nuE φ := by
    intro a
    have h1 := E.energy_nuE_nonneg (a • k + φ)
    rw [E.energy_add, E.energy_smul, hk'] at h1
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at h1
    calc (0 : ℝ) ≤ _ := h1
      _ = _ := by rw [hg]; ring
  by_contra hne
  have h1 := h (-(E.energy E.nuE φ + 1) / (2 * g))
  have h2 : 2 * (-(E.energy E.nuE φ + 1) / (2 * g)) * g = -(E.energy E.nuE φ + 1) := by field_simp
  rw [h2] at h1
  linarith

/-- A bounded sequence whose energy form tends to zero has a convergent subsequence. -/
theorem exists_subseq_tendsto {w : ℕ → V} {B : ℝ} (hB : ∀ n, ‖w n‖ ≤ B)
    (h : Tendsto (fun n => E.energy E.nuE (w n)) atTop (𝓝 0)) :
    ∃ (u : V) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (fun n => w (s n)) atTop (𝓝 u) := by
  obtain ⟨S, hS, hsub⟩ := IsCompactOperator.image_closedBall_subset_compact (f := (E.emb : V →ₗ[ℝ] H)) E.emb_compact B
  have hmem : ∀ n, E.emb (w n) ∈ S := fun n => hsub ⟨w n, by simpa using hB n, rfl⟩
  obtain ⟨a, -, s, hs, hlim⟩ := hS.tendsto_subseq hmem
  obtain ⟨c, hc, hcoer⟩ := E.dir_coercive
  obtain ⟨C, hC0, hC⟩ := E.exists_prod_le
  have hN := E.nuE_pos
  have hcauchy : CauchySeq fun n => w (s n) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set η : ℝ := E.nuE * c * ε ^ 2 / (2 * (4 + C)) with hη
    have hη0 : 0 < η := by positivity
    have h1 : ∀ᶠ n in atTop, E.energy E.nuE (w (s n)) < η :=
      (h.comp hs.tendsto_atTop).eventually_lt_const hη0
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 h1
    obtain ⟨n₂, hn₂⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (√η) (Real.sqrt_pos.2 hη0)
    refine ⟨max n₁ n₂, fun m hm n hn => ?_⟩
    have hGm := hn₁ m (le_trans (le_max_left _ _) hm)
    have hGn := hn₁ n (le_trans (le_max_left _ _) hn)
    have hd := hn₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    rw [dist_eq_norm] at hd ⊢
    set x := w (s m); set y := w (s n)
    have hd2 : ‖E.emb (x - y)‖ ^ 2 ≤ η := by
      have h2 : ‖E.emb (x - y)‖ < √η := by rw [map_sub]; exact hd
      calc ‖E.emb (x - y)‖ ^ 2 ≤ (√η) ^ 2 := by gcongr
        _ = η := Real.sq_sqrt hη0.le
    have hpar : E.energy E.nuE (x - y) ≤ 2 * E.energy E.nuE x + 2 * E.energy E.nuE y := by
      have h3 := E.energy_nuE_nonneg (x + y)
      have h4 : E.energy E.nuE (x - y) = 2 * E.energy E.nuE x + 2 * E.energy E.nuE y - E.energy E.nuE (x + y) := by
        have h5 := E.energy_add E.nuE x ((-1 : ℝ) • y)
        rw [E.energy_smul] at h5
        have h6 : x + (-1 : ℝ) • y = x - y := by rw [neg_one_smul, sub_eq_add_neg]
        rw [h6] at h5
        simp only [map_smul, smul_eq_mul] at h5
        rw [h5, E.energy_add]; ring
      linarith
    have h7 : E.nuE * E.dir (x - y) (x - y) = E.energy E.nuE (x - y) - E.prod (x - y) (x - y) := by
      simp only [energy]; ring
    have h8 : -E.prod (x - y) (x - y) ≤ C * η :=
      (neg_le_abs _).trans ((hC _).trans (mul_le_mul_of_nonneg_left hd2 hC0))
    have h9 : E.nuE * (c * ‖x - y‖ ^ 2) ≤ (4 + C) * η := by
      calc E.nuE * (c * ‖x - y‖ ^ 2) ≤ E.nuE * E.dir (x - y) (x - y) := by gcongr; exact hcoer _
        _ ≤ (4 + C) * η := by rw [h7]; linarith
    have h10 : (4 + C) * η = E.nuE * c * ε ^ 2 / 2 := by rw [hη]; field_simp
    have h11 : ‖x - y‖ ^ 2 < ε ^ 2 := by
      have h12 : 0 < E.nuE * c := by positivity
      have h13 : E.nuE * c * ‖x - y‖ ^ 2 ≤ E.nuE * c * (ε ^ 2 / 2) := by rw [h10] at h9; linarith
      have h14 := le_of_mul_le_mul_left h13 h12
      have h15 : 0 < ε ^ 2 := by positivity
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h11
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨u, s, hs, hu⟩

theorem isClosed_critical : IsClosed E.critical :=
  isClosed_eq (E.continuous_energy _) continuous_const

/-- The critical fields form a linear space. -/
theorem exists_criticalSpace : ∃ K : Submodule ℝ V, (∀ k, k ∈ K ↔ k ∈ E.critical) ∧ FiniteDimensional ℝ K := by
  let K : Submodule ℝ V :=
    { carrier := E.critical
      add_mem' := by
        intro k l hk hl
        have hk' : E.energy E.nuE k = 0 := hk
        have hl' : E.energy E.nuE l = 0 := hl
        change E.energy E.nuE (k + l) = 0
        rw [E.energy_add, hk', hl', E.critical_equation hk l]; ring
      zero_mem' := by change E.energy E.nuE 0 = 0; simp [energy]
      smul_mem' := by
        intro a k hk
        have hk' : E.energy E.nuE k = 0 := hk
        change E.energy E.nuE (a • k) = 0
        rw [E.energy_smul, hk', mul_zero] }
  refine ⟨K, fun k => Iff.rfl, ?_⟩
  refine FiniteDimensional.of_isCompact_closedBall₀ ℝ (r := 1) zero_lt_one ?_
  refine IsSeqCompact.isCompact fun x hx => ?_
  have hx1 : ∀ n, ‖(x n : V)‖ ≤ 1 := fun n => by simpa using hx n
  have hx0 : Tendsto (fun n => E.energy E.nuE (x n : V)) atTop (𝓝 0) := by
    have : (fun n => E.energy E.nuE (x n : V)) = fun _ => 0 := funext fun n => (x n).2
    rw [this]; exact tendsto_const_nhds
  obtain ⟨u, s, hs, hu⟩ := E.exists_subseq_tendsto hx1 hx0
  have huK : u ∈ K := E.isClosed_critical.mem_of_tendsto hu (Eventually.of_forall fun n => (x (s n)).2)
  refine ⟨⟨u, huK⟩, ?_, s, hs, tendsto_subtype_rng.2 hu⟩
  have : ‖u‖ ≤ 1 := le_of_tendsto hu.norm (Eventually.of_forall fun n => hx1 (s n))
  simpa using this

theorem exists_critical_ne_zero : ∃ k ∈ E.critical, k ≠ 0 := by
  obtain ⟨c, hc, hcoer⟩ := E.dir_coercive
  have hne : {r | ∃ u : V, u ≠ 0 ∧ r = -E.prod u u / E.dir u u}.Nonempty := by
    obtain ⟨u, hu⟩ := E.prod_neg
    exact ⟨_, u, by rintro rfl; simp at hu, rfl⟩
  have hseq : ∀ n : ℕ, ∃ v : V, E.dir v v = 1 ∧ E.energy E.nuE v ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : E.nuE - 1 / ((n : ℝ) + 1) < sSup {r | ∃ u : V, u ≠ 0 ∧ r = -E.prod u u / E.dir u u} := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      change E.nuE - _ < E.nuE; linarith
    obtain ⟨r, ⟨u, hu, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
    have hd := E.dir_pos hu
    refine ⟨(√(E.dir u u))⁻¹ • u, ?_, ?_⟩
    · simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hd.le, inv_mul_cancel₀ hd.ne']
    · rw [E.energy_smul, inv_pow, Real.sq_sqrt hd.le]
      have h1 : (E.dir u u)⁻¹ * E.energy E.nuE u = E.nuE - -E.prod u u / E.dir u u := by
        simp only [energy]; field_simp; ring
      rw [h1]; linarith
  choose v hv1 hv2 using hseq
  have hvB : ∀ n, ‖v n‖ ≤ √(1 / c) := by
    intro n
    have h1 := hcoer (v n)
    rw [hv1 n] at h1
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hc]; linarith
  have hv0 : Tendsto (fun n => E.energy E.nuE (v n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => E.energy_nuE_nonneg _) hv2 tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨u, s, hs, hu⟩ := E.exists_subseq_tendsto hvB hv0
  refine ⟨u, ?_, ?_⟩
  · exact tendsto_nhds_unique (((E.continuous_energy _).tendsto u).comp hu) (hv0.comp hs.tendsto_atTop)
  · rintro rfl
    have h1 : Continuous fun u : V => E.dir u u := E.dir.continuous.clm_apply continuous_id
    have h2 := (h1.tendsto 0).comp hu
    have h3 : (fun u : V => E.dir u u) ∘ (fun n => v (s n)) = fun _ => 1 := funext fun n => hv1 (s n)
    rw [h3] at h2
    have h4 := tendsto_nhds_unique h2 tendsto_const_nhds
    simp at h4

/-- Every field is a critical field plus a field that is orthogonal to all critical fields in the Dirichlet product. -/
theorem exists_critical_part (u : V) : ∃ k ∈ E.critical, ∀ l ∈ E.critical, E.dir (u - k) l = 0 := by
  obtain ⟨K, hK, hfin⟩ := E.exists_criticalSpace
  let T : K →ₗ[ℝ] Module.Dual ℝ K :=
    { toFun := fun k => ((E.dir (k : V)).toLinearMap).comp K.subtype
      map_add' := by intro k l; ext x; simp
      map_smul' := by intro a k; ext x; simp }
  have hT : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    have h1 : E.dir (k : V) (k : V) = 0 := by simpa [T] using LinearMap.congr_fun hk k
    by_contra hne
    exact (E.dir_pos (u := (k : V)) (by simpa using hne)).ne' h1
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := ℝ) (V := K)).symm).1 hT
  obtain ⟨k, hk⟩ := hsurj (((E.dir u).toLinearMap).comp K.subtype)
  refine ⟨k, (hK _).1 k.2, fun l hl => ?_⟩
  have h1 : E.dir (k : V) l = E.dir u l := by
    simpa [T] using LinearMap.congr_fun hk ⟨l, (hK l).2 hl⟩
  rw [map_sub, ContinuousLinearMap.sub_apply, h1, sub_self]

/-- The energy form is coercive on the fields that are orthogonal to the critical fields. -/
theorem exists_gap : ∃ c > 0, ∀ u, (∀ l ∈ E.critical, E.dir u l = 0) → c * ‖u‖ ^ 2 ≤ E.energy E.nuE u := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ v : V, ‖v‖ = 1 ∧ (∀ l ∈ E.critical, E.dir v l = 0) ∧
      E.energy E.nuE v ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨u, hu, hlt⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp [energy] at hlt
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
    refine ⟨‖u‖⁻¹ • u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], fun l hl => ?_, ?_⟩
    · simp [hu l hl]
    · rw [E.energy_smul, inv_pow, inv_mul_le_iff₀ (by positivity)]
      linarith
  choose v hv1 hv2 hv3 using hseq
  have hv0 : Tendsto (fun n => E.energy E.nuE (v n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => E.energy_nuE_nonneg _) hv3 tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨u, s, hs, hu⟩ := E.exists_subseq_tendsto (fun n => (hv1 n).le) hv0
  have hcrit : u ∈ E.critical :=
    tendsto_nhds_unique (((E.continuous_energy _).tendsto u).comp hu) (hv0.comp hs.tendsto_atTop)
  have h1 : E.dir u u = 0 := by
    have h2 : Continuous fun x : V => E.dir x u := (E.dir.flip u).continuous
    refine tendsto_nhds_unique ((h2.tendsto u).comp hu) ?_
    have h3 : (fun x : V => E.dir x u) ∘ (fun n => v (s n)) = fun _ => 0 := funext fun n => hv2 (s n) u hcrit
    rw [h3]; exact tendsto_const_nhds
  have h4 : ‖u‖ = 1 := by
    refine tendsto_nhds_unique hu.norm ?_
    simp only [hv1]; exact tendsto_const_nhds
  have h5 : u ≠ 0 := by rintro rfl; simp at h4
  exact (E.dir_pos h5).ne' h1

/-- A critical field without finite energy is zero. -/
theorem critical_eq_zero {k : V} (hk : k ∈ E.critical) (h : E.emb k = 0) : k = 0 := by
  obtain ⟨C, hC0, hC⟩ := E.exists_prod_le
  have h1 : E.prod k k = 0 := by
    have h2 := hC k
    rw [h, norm_zero] at h2
    have h3 : |E.prod k k| ≤ 0 := by simpa using h2
    exact abs_nonpos_iff.1 h3
  have h4 := E.critical_equation hk k
  rw [h1, add_zero] at h4
  by_contra hne
  exact (mul_pos E.nuE_pos (E.dir_pos hne)).ne' h4

/-- The skew form on `V` is given by a vector of `H`. -/
theorem exists_skw_vector : ∃ A : V →ₗ[ℝ] H, ∀ u φ, inner ℝ (A u) (E.emb φ) = E.skw u φ := by
  obtain ⟨C, hC⟩ := E.skw_bound
  have hdense : DenseRange (E.emb : V →ₗ[ℝ] H) := E.emb_dense
  have hex : ∀ u : V, ∃ a : H, ∀ φ, inner ℝ a (E.emb φ) = E.skw u φ := by
    intro u
    let f : H →L[ℝ] ℝ := ((E.skw u : V →ₗ[ℝ] ℝ)).extendOfNorm (E.emb : V →ₗ[ℝ] H)
    refine ⟨(InnerProductSpace.toDual ℝ H).symm f, fun φ => ?_⟩
    rw [InnerProductSpace.toDual_symm_apply]
    exact LinearMap.extendOfNorm_eq hdense ⟨C * ‖u‖, fun x => by simpa using hC u x⟩ φ
  choose a ha using hex
  have huniq : ∀ x y : H, (∀ φ, inner ℝ x (E.emb φ) = inner ℝ y (E.emb φ)) → x = y := by
    intro x y hxy
    refine ext_inner_right ℝ fun h => ?_
    exact E.emb_dense.induction_on (p := fun h => inner ℝ x h = inner ℝ y h) h
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) hxy
  refine ⟨{ toFun := a, map_add' := fun u v => huniq _ _ fun φ => ?_, map_smul' := fun r u => huniq _ _ fun φ => ?_ }, ha⟩
  · rw [inner_add_left, ha, ha, ha, map_add, ContinuousLinearMap.add_apply]
  · rw [RingHom.id_apply, real_inner_smul_left, ha, ha, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

end EnergySystem

end ShearStability.Abstract
