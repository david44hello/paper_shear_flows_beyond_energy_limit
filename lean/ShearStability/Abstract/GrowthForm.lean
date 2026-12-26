-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.CriticalSpace

/-!
# The quadratic functional that grows when a critical field is a neutral wave
-/

@[expose] public section

namespace ShearStability.Abstract

open MeasureTheory Set Filter Topology

/-- The final estimate: for small `η` the gain on the neutral part, of size `η`, absorbs all errors. -/
theorem exists_growth_constant {c₀ c₂ A C : ℝ} (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ δ > 0, ∀ η, 0 < η → η < δ → ∃ c > 0, ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → z ≤ x + y →
      c * z ^ 2 ≤ η * (2 * (c₀ * x ^ 2) - 2 * (A * y ^ 2) - C * y * z) + c₂ * y ^ 2 := by
  set M : ℝ := 2 * A + C + C ^ 2 / (4 * c₀) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨c₂ / (2 * (M + 1)), by positivity, fun η hη hlt => ⟨min (η * c₀) (c₂ / 2) / 2, by positivity, ?_⟩⟩
  intro x y z hx hy hz hzxy
  have h1 : C * y * x ≤ c₀ * x ^ 2 + C ^ 2 / (4 * c₀) * y ^ 2 := by
    have h2 : c₀ * x ^ 2 + C ^ 2 / (4 * c₀) * y ^ 2 - C * y * x = (2 * c₀ * x - C * y) ^ 2 / (4 * c₀) := by
      field_simp; ring
    have h3 : 0 ≤ (2 * c₀ * x - C * y) ^ 2 / (4 * c₀) := by positivity
    linarith
  have h4 : C * y * z ≤ C * y * x + C * y ^ 2 := by
    calc C * y * z ≤ C * y * (x + y) := by gcongr
      _ = _ := by ring
  have h5 : c₀ * x ^ 2 - M * y ^ 2 ≤ 2 * (c₀ * x ^ 2) - 2 * (A * y ^ 2) - C * y * z := by rw [hM]; linarith
  have h6 : η * M ≤ c₂ / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hlt
    nlinarith
  have hx2 : 0 ≤ x ^ 2 := by positivity
  have hy2 : 0 ≤ y ^ 2 := by positivity
  have h7 := mul_le_mul_of_nonneg_left h5 hη.le
  have h8 := mul_le_mul_of_nonneg_right h6 hy2
  have h9 := mul_le_mul_of_nonneg_right (min_le_left (η * c₀) (c₂ / 2)) hx2
  have h10 := mul_le_mul_of_nonneg_right (min_le_right (η * c₀) (c₂ / 2)) hy2
  have h11 : z ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    calc z ^ 2 ≤ (x + y) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (x - y)]
  have h12 : 0 ≤ min (η * c₀) (c₂ / 2) / 2 := by positivity
  have h13 := mul_le_mul_of_nonneg_left h11 h12
  linarith

namespace EnergySystem

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V] (E : EnergySystem H V)

/-- The linearized operator tested with the neutral part of the field itself: only the change of the viscosity remains. -/
theorem lin_neutral_part (D : E.CriticalSpace) {K₁ : Submodule ℝ H}
    (hrot : ∀ k : D.space, (k : H) ∈ K₁ → D.rot k ∈ K₁) (ν : ℝ) (u : V) {g : D.space} (hg : (g : H) ∈ K₁)
    (hu : E.emb u - g ∈ K₁ᗮ) : E.lin ν u (D.lift g) = (E.nuE - ν) * E.dir u (D.lift g) := by
  have h1 := E.critical_equation (D.lift_critical g) u
  have h2 : E.skw u (D.lift g) = 0 := by
    rw [E.skw_skew, ← D.inner_rot]
    have h3 := (Submodule.mem_orthogonal _ _).1 hu _ (hrot g hg)
    rw [inner_sub_right, D.inner_rot_self, sub_zero] at h3
    rw [h3, neg_zero]
  rw [E.dir_symm, E.prod_symm] at h1
  simp only [lin, h2]
  linarith

/-- The derivative of the squares of the coordinates with respect to an orthonormal basis of `K₁`. -/
theorem sumForm_basis (D : E.CriticalSpace) {K₁ : Submodule ℝ H} [FiniteDimensional ℝ K₁] (hK₁ : K₁ ≤ D.space)
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ K₁) (ν : ℝ) (u : V) :
    ∑ j, inner ℝ (E.emb u) (E.emb (D.lift ⟨b j, hK₁ (b j).2⟩)) * E.lin ν u (D.lift ⟨b j, hK₁ (b j).2⟩)
      = E.lin ν u (D.lift ⟨K₁.starProjection (E.emb u), hK₁ (K₁.starProjection_apply_mem _)⟩) := by
  have h1 : (⟨K₁.starProjection (E.emb u), hK₁ (K₁.starProjection_apply_mem _)⟩ : D.space)
      = ∑ j, inner ℝ (E.emb u) (b j : H) • (⟨b j, hK₁ (b j).2⟩ : D.space) := by
    refine Subtype.ext ?_
    have h2 := congrArg (fun x : K₁ => (x : H)) (b.orthogonalProjectionOnto_apply_eq_sum (E.emb u))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2 ⊢
    refine Eq.trans h2 (Finset.sum_congr rfl fun j _ => ?_)
    rw [real_inner_comm]
  rw [h1]
  simp only [← linL_apply, map_sum, map_smul, smul_eq_mul, D.emb_lift]

/-- The growth estimate for the functional built from the neutral waves, not yet with test fields. -/
theorem exists_growth_estimate (D : E.CriticalSpace) {K₁ : Submodule ℝ H} [FiniteDimensional ℝ K₁] (hK₁ : K₁ ≤ D.space)
    (hrot : ∀ k : D.space, (k : H) ∈ K₁ → D.rot k ∈ K₁) {d n : ℕ} (b : OrthonormalBasis (Fin d) ℝ K₁)
    (σ : Fin n → ℝ) (ψ : Fin n → V) (hψ : ∀ i, E.emb (ψ i) ∈ K₁ᗮ) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hgap : ∀ w, E.emb w ∈ K₁ᗮ →
      c₂ * ‖w‖ ^ 2 ≤ 2 * E.energy E.nuE w - sumForm (pair E.emb E.emb) (E.linL E.nuE) σ ψ w w) :
    ∃ δ > 0, ∀ ν, E.nuE - δ < ν → ν < E.nuE → ∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤
      sumForm (pair E.emb E.emb) (E.linL ν) (Sum.elim (fun _ : Fin d => (2 : ℝ)) fun i => -σ i)
        (Sum.elim (fun j => D.lift ⟨b j, hK₁ (b j).2⟩) ψ) u u + 2 * E.energy ν u := by
  obtain ⟨c₀, hc₀, hcoer⟩ := E.dir_coercive
  obtain ⟨C, hC, hCS⟩ := exists_sumForm_bound (pair E.emb E.emb) E.dir σ ψ
  obtain ⟨δ, hδ, hest⟩ := exists_growth_constant hc₀ hc₂ (norm_nonneg E.dir) hC
  refine ⟨δ, hδ, fun ν hν1 hν2 => ?_⟩
  obtain ⟨c, hc, hcc⟩ := hest (E.nuE - ν) (by linarith) (by linarith)
  refine ⟨c, hc, fun u => ?_⟩
  let g : D.space := ⟨K₁.starProjection (E.emb u), hK₁ (K₁.starProjection_apply_mem _)⟩
  have hg : (g : H) ∈ K₁ := K₁.starProjection_apply_mem _
  have hu : E.emb u - g ∈ K₁ᗮ := K₁.sub_starProjection_mem_orthogonal _
  set g' := D.lift g with hg'
  set w := u - g' with hw
  have huw : u = g' + w := by rw [hw]; abel
  have hw1 : E.emb w ∈ K₁ᗮ := by rw [hw, map_sub, hg', D.emb_lift]; exact hu
  have h1 : sumForm (pair E.emb E.emb) (E.linL ν) (Sum.elim (fun _ : Fin d => (2 : ℝ)) fun i => -σ i)
        (Sum.elim (fun j => D.lift ⟨b j, hK₁ (b j).2⟩) ψ) u u
      = 4 * ((E.nuE - ν) * E.dir u g') - sumForm (pair E.emb E.emb) (E.linL ν) σ ψ u u := by
    rw [← E.lin_neutral_part D hrot ν u hg hu, ← E.sumForm_basis D hK₁ b ν u]
    simp only [sumForm, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, pair_apply, linL_apply, neg_mul,
      Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  have hpair : ∀ i, pair E.emb E.emb u (ψ i) = pair E.emb E.emb w (ψ i) := by
    intro i
    have h2 := (Submodule.mem_orthogonal _ _).1 (hψ i) _ hg
    rw [pair_apply, pair_apply, huw, map_add, inner_add_left, hg', D.emb_lift, h2, zero_add]
  have hlin : ∀ i, E.linL E.nuE u (ψ i) = E.linL E.nuE w (ψ i) := by
    intro i
    have h2 := (Submodule.mem_orthogonal _ _).1 (hψ i) _ (hrot g hg)
    rw [huw, map_add, ContinuousLinearMap.add_apply, linL_apply, hg', D.lin_lift, h2, zero_add]
  have h3 : sumForm (pair E.emb E.emb) (E.linL ν) σ ψ u u = sumForm (pair E.emb E.emb) (E.linL E.nuE) σ ψ w w
      - (ν - E.nuE) * sumForm (pair E.emb E.emb) E.dir σ ψ w u := by
    rw [E.sumForm_linL _ σ ψ ν E.nuE]
    simp only [sumForm, hpair, hlin]
  have h4 : E.energy ν u = E.energy E.nuE w - (E.nuE - ν) * E.dir u u := by
    rw [← E.energy_critical_add (D.lift_critical g) w, ← hg', ← huw]; simp only [energy]; ring
  have h5 : 4 * E.dir u g' - 2 * E.dir u u = 2 * E.dir g' g' - 2 * E.dir w w := by
    have h6 : E.dir u g' = E.dir g' g' + E.dir g' w := by
      rw [huw, map_add, ContinuousLinearMap.add_apply, E.dir_symm w g']
    have h7 : E.dir u u = E.dir g' g' + 2 * E.dir g' w + E.dir w w := by
      conv_lhs => rw [huw]
      simp only [map_add, ContinuousLinearMap.add_apply, E.dir_symm w g']; ring
    rw [h6, h7]; ring
  have h8 : E.dir w w ≤ ‖E.dir‖ * ‖w‖ ^ 2 := by
    calc E.dir w w ≤ ‖E.dir‖ * ‖w‖ * ‖w‖ := (le_abs_self _).trans (abs_apply_le _ _ _)
      _ = _ := by ring
  have h9 := (abs_le.1 (hCS w u)).2
  have h10 : ‖u‖ ≤ ‖g'‖ + ‖w‖ := by
    calc ‖u‖ = ‖g' + w‖ := by rw [← huw]
      _ ≤ _ := norm_add_le _ _
  refine (hcc ‖g'‖ ‖w‖ ‖u‖ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h10).trans ?_
  have h11 : 2 * (c₀ * ‖g'‖ ^ 2) - 2 * (‖E.dir‖ * ‖w‖ ^ 2) - C * ‖w‖ * ‖u‖
      ≤ 4 * E.dir u g' - 2 * E.dir u u - sumForm (pair E.emb E.emb) E.dir σ ψ w u := by
    rw [h5]; linarith [hcoer g']
  have h12 := mul_le_mul_of_nonneg_left h11 (by linarith : 0 ≤ E.nuE - ν)
  rw [h1, h3, h4]
  linarith [hgap w hw1]

/-- If a critical field is an eigenvector of the skew part, then for every viscosity slightly below `ν_E` a functional
`Q(u) - ‖u‖²` with a finite sum of squares `Q` of test fields grows along the linearized flow, and it is positive
at a critical field. -/
theorem exists_growth_form_on_critical (h : E.HasNeutral) : ∃ δ > 0, ∀ ν, E.nuE - δ < ν → ν < E.nuE → ∃ Q : E.TestForm,
    (∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ Q.rate ν u + 2 * E.energy ν u) ∧ ∃ k ∈ E.critical, ‖E.emb k‖ ^ 2 < Q.val (E.emb k) := by
  obtain ⟨D⟩ := E.nonempty_criticalSpace
  obtain ⟨K₁, hK₁, hrot, hno, hne⟩ := D.exists_neutralSpace
  obtain ⟨h₀, hh₀, hh₀0⟩ := hne h
  have hfin := D.finite
  have hfin₁ : FiniteDimensional ℝ K₁ := Submodule.finiteDimensional_of_le hK₁
  obtain ⟨n, σ, ψ, hψ, -, c₂, hc₂, hgap⟩ := D.exists_gap_form hK₁ hrot hno
  let b := stdOrthonormalBasis ℝ K₁
  obtain ⟨δ, hδ, hest⟩ := E.exists_growth_estimate D hK₁ hrot b σ ψ hψ hc₂ hgap
  refine ⟨δ, hδ, fun ν hν1 hν2 => ?_⟩
  obtain ⟨c, hc, hcc⟩ := hest ν hν1 hν2
  set coef : Fin _ ⊕ Fin n → ℝ := Sum.elim (fun _ => (2 : ℝ)) fun i => -σ i with hcoef
  set v : Fin _ ⊕ Fin n → V := Sum.elim (fun j => D.lift ⟨b j, hK₁ (b j).2⟩) ψ with hv
  obtain ⟨φ, hφ, h1, h2⟩ := E.exists_test_near v
    ((eventually_sumForm_near (pair E.emb E.emb) (E.linL ν) coef v (half_pos hc)).and
      (E.eventually_val_near coef v (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨Q, hQval, hQrate⟩ := E.exists_testForm coef φ hφ
  refine ⟨Q, ⟨c / 2, half_pos hc, fun u => ?_⟩, D.lift ⟨h₀, hK₁ hh₀⟩, D.lift_critical _, ?_⟩
  · rw [hQrate]
    linarith [(abs_le.1 (h1 u)).1, hcc u]
  · rw [D.emb_lift]
    change ‖h₀‖ ^ 2 < Q.val h₀
    have h3 : ∑ i, coef i * inner ℝ h₀ (E.emb (v i)) ^ 2 = 2 * ‖h₀‖ ^ 2 := by
      have h4 : ∑ j, inner ℝ h₀ (b j : H) ^ 2 = ‖h₀‖ ^ 2 := by
        have h5 := b.sum_sq_norm_inner_left ⟨h₀, hh₀⟩
        simpa [Real.norm_eq_abs, sq_abs] using h5
      have h6 : ∀ i, inner ℝ h₀ (E.emb (ψ i)) = 0 := fun i => (Submodule.mem_orthogonal _ _).1 (hψ i) _ hh₀
      simp only [hcoef, hv, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, D.emb_lift, h6, ← Finset.mul_sum, h4]
      simp
    have h7 := (abs_le.1 (h2 h₀)).1
    rw [h3, ← hQval] at h7
    have h8 : 0 < ‖h₀‖ ^ 2 := by have := norm_pos_iff.2 hh₀0; positivity
    linarith

/-- If a critical field is an eigenvector of the skew part, then for every viscosity slightly below `ν_E` a functional
`Q(u) - ‖u‖²` with a finite sum of squares `Q` of test fields grows along the linearized flow, and it is positive
somewhere. -/
theorem exists_growth_form (h : E.HasNeutral) : ∃ δ > 0, ∀ ν, E.nuE - δ < ν → ν < E.nuE → ∃ Q : E.TestForm,
    (∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ Q.rate ν u + 2 * E.energy ν u) ∧ ∃ h : H, ‖h‖ ^ 2 < Q.val h := by
  obtain ⟨δ, hδ, hp⟩ := E.exists_growth_form_on_critical h
  refine ⟨δ, hδ, fun ν hν hν' => ?_⟩
  obtain ⟨Q, hQ, k, -, hk⟩ := hp ν hν hν'
  exact ⟨Q, hQ, E.emb k, hk⟩

end EnergySystem

end ShearStability.Abstract
