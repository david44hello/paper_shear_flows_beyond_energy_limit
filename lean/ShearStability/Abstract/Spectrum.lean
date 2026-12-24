-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.Critical
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The spectrum of the linearized operator
-/

@[expose] public section

namespace ShearStability.Abstract

open MeasureTheory Set Filter Topology

namespace EnergySystem

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V] (E : EnergySystem H V)

/-- A form that is coercive up to a compact perturbation, and injective, is an isomorphism (Fredholm). -/
theorem existsUnique_of_compact_perturbation {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (b : X →L[ℝ] X →L[ℝ] ℝ) (J : X →L[ℝ] X) (hJ : IsCompactOperator J) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ w, c * ‖w‖ ^ 2 ≤ b w w + inner ℝ (J w) w) (hinj : ∀ w, (∀ φ, b w φ = 0) → w = 0)
    (ℓ : X →L[ℝ] ℝ) : ∃! w, ∀ φ, b w φ = ℓ φ := by
  let I₀ : X →L[ℝ] X →L[ℝ] ℝ := (innerSL ℝ).bilinearComp J (ContinuousLinearMap.id ℝ X)
  have hI₀ : ∀ w φ, I₀ w φ = inner ℝ (J w) φ := fun w φ => by simp [I₀]
  set B : X →L[ℝ] X →L[ℝ] ℝ := b + I₀ with hB
  have hBapp : ∀ w φ, B w φ = b w φ + inner ℝ (J w) φ := fun w φ => by
    rw [hB, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, hI₀]
  have hBc : IsCoercive B := ⟨c, hc, fun w => by rw [hBapp]; have := hcoer w; rw [sq, ← mul_assoc] at this; exact this⟩
  set e := hBc.continuousLinearEquivOfBilin with he
  have heapp : ∀ w φ, inner ℝ (e w) φ = b w φ + inner ℝ (J w) φ := fun w φ => by
    rw [he, hBc.continuousLinearEquivOfBilin_apply, hBapp]
  set T : X →L[ℝ] X := (e.symm : X →L[ℝ] X).comp J with hT
  have hTc : IsCompactOperator T := hJ.clm_comp (e.symm : X →L[ℝ] X)
  have hnot : ¬ Module.End.HasEigenvalue (T : Module.End ℝ X) 1 := by
    intro h
    obtain ⟨w, hw⟩ := h.exists_hasEigenvector
    have h1 : T w = w := by simpa using hw.apply_eq_smul
    have h2 : J w = e w := by
      have h3 : e (T w) = J w := by simp [hT]
      rw [← h3, h1]
    refine hw.2 (hinj w fun φ => ?_)
    have h4 := heapp w φ
    rw [h2] at h4
    linarith
  have hres := (hTc.hasEigenvalue_or_mem_resolventSet (one_ne_zero (α := ℝ))).resolve_left hnot
  rw [spectrum.mem_resolventSet_iff] at hres
  obtain ⟨S, hS⟩ := hres
  have hS1 : ∀ w, (S : X →L[ℝ] X) w = w - T w := fun w => by rw [hS]; simp
  set f := (InnerProductSpace.toDual ℝ X).symm ℓ with hf
  have hfapp : ∀ φ, inner ℝ f φ = ℓ φ := fun φ => by rw [hf, InnerProductSpace.toDual_symm_apply]
  set w₀ : X := (↑S⁻¹ : X →L[ℝ] X) (e.symm f) with hw₀
  have hSw : (S : X →L[ℝ] X) w₀ = e.symm f := by
    rw [hw₀, ← ContinuousLinearMap.mul_apply, Units.mul_inv, ContinuousLinearMap.one_apply]
  have hkey : ∀ w, e (w - T w) = e w - J w := fun w => by simp [hT]
  refine ⟨w₀, fun φ => ?_, fun w hw => ?_⟩
  · have h1 : e w₀ - J w₀ = f := by rw [← hkey, ← hS1, hSw]; simp
    have h2 := heapp w₀ φ
    rw [← hfapp, ← h1, inner_sub_left]; linarith
  · have h1 : e w₀ - J w₀ = f := by rw [← hkey, ← hS1, hSw]; simp
    refine sub_eq_zero.1 (hinj _ fun φ => ?_)
    have h2 := heapp w₀ φ
    have h3 : b w₀ φ = ℓ φ := by rw [← hfapp, ← h1, inner_sub_left]; linarith
    rw [map_sub, ContinuousLinearMap.sub_apply, hw φ, h3, sub_self]

/-- The linearized operator as a continuous bilinear form. -/
noncomputable def linCLM (ν : ℝ) : V →L[ℝ] V →L[ℝ] ℝ := (-ν) • E.dir - E.prod + E.skw

theorem linCLM_apply (ν : ℝ) (u φ : V) : E.linCLM ν u φ = E.lin ν u φ := by
  simp [linCLM, lin]

/-- The inner product of `H` on `V`. -/
noncomputable def innerEmb : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).bilinearComp E.emb E.emb

theorem innerEmb_apply (u φ : V) : E.innerEmb u φ = inner ℝ (E.emb u) (E.emb φ) := by
  simp [innerEmb]

theorem skw_self (u : V) : E.skw u u = 0 := by
  have := E.skw_skew u u; linarith

theorem lin_self (ν : ℝ) (u : V) : E.lin ν u u = -E.energy ν u := by
  simp only [lin, energy, E.skw_self]; ring

/-- The same for any Hilbert space `X` that is the product of two copies of `V`. -/
theorem isRegular_aux {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (p₁ p₂ : X →L[ℝ] V) (hnorm : ∀ w, ‖w‖ ^ 2 = ‖p₁ w‖ ^ 2 + ‖p₂ w‖ ^ 2)
    (hpair : ∀ u v, ∃ w, p₁ w = u ∧ p₂ w = v) {ν : ℝ} (hν : 0 < ν) (z : ℂ) (h : ¬ E.IsEigenvalue ν z) :
    E.IsRegular ν z := by
  obtain ⟨C, hC0, hC⟩ := E.exists_prod_le
  obtain ⟨c₀, hc₀, hcoer⟩ := E.dir_coercive
  set x := z.re with hx
  set y := z.im with hy
  have hext : ∀ w w' : X, p₁ w = p₁ w' → p₂ w = p₂ w' → w = w' := by
    intro w w' h1 h2
    have h3 := hnorm (w - w')
    rw [map_sub, map_sub, h1, h2, sub_self, sub_self, norm_zero] at h3
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by simpa using h3)))
  let L := E.linCLM ν
  let I := E.innerEmb
  let b : X →L[ℝ] X →L[ℝ] ℝ := (x • I - L).bilinearComp p₁ p₁ - y • I.bilinearComp p₂ p₁
    + y • I.bilinearComp p₁ p₂ + (x • I - L).bilinearComp p₂ p₂
  have hb : ∀ w φ : X, b w φ = (x * inner ℝ (E.emb (p₁ w)) (E.emb (p₁ φ)) - y * inner ℝ (E.emb (p₂ w)) (E.emb (p₁ φ))
      - E.lin ν (p₁ w) (p₁ φ)) + (y * inner ℝ (E.emb (p₁ w)) (E.emb (p₂ φ)) + x * inner ℝ (E.emb (p₂ w)) (E.emb (p₂ φ))
      - E.lin ν (p₂ w) (p₂ φ)) := by
    intro w φ
    simp only [b, L, I, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.bilinearComp_apply, innerEmb_apply, linCLM_apply, smul_eq_mul]
    ring
  set m : ℝ := |x| + C with hm
  let R : V →L[ℝ] V := (ContinuousLinearMap.adjoint E.emb).comp E.emb
  have hR : ∀ u φ : V, inner ℝ (R u) φ = inner ℝ (E.emb u) (E.emb φ) := fun u φ => by
    simp [R, ContinuousLinearMap.adjoint_inner_left]
  have hRc : IsCompactOperator R := E.emb_compact.clm_comp _
  let J : X →L[ℝ] X := m • ((ContinuousLinearMap.adjoint p₁).comp (R.comp p₁)
    + (ContinuousLinearMap.adjoint p₂).comp (R.comp p₂))
  have hJapp : ∀ w φ : X, inner ℝ (J w) φ = m * (inner ℝ (E.emb (p₁ w)) (E.emb (p₁ φ))
      + inner ℝ (E.emb (p₂ w)) (E.emb (p₂ φ))) := by
    intro w φ
    simp only [J, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      real_inner_smul_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left, hR]
  have hJc : IsCompactOperator J := by
    have h1 : IsCompactOperator ((ContinuousLinearMap.adjoint p₁).comp (R.comp p₁)) :=
      (hRc.comp_clm p₁).clm_comp _
    have h2 : IsCompactOperator ((ContinuousLinearMap.adjoint p₂).comp (R.comp p₂)) :=
      (hRc.comp_clm p₂).clm_comp _
    exact (h1.add h2).smul m
  have hcoerb : ∀ w : X, ν * c₀ * ‖w‖ ^ 2 ≤ b w w + inner ℝ (J w) w := by
    intro w
    rw [hb, hJapp, hnorm, E.lin_self, E.lin_self, real_inner_comm (E.emb (p₁ w)) (E.emb (p₂ w))]
    simp only [real_inner_self_eq_norm_sq, energy]
    have h1 := (neg_le_abs _).trans (hC (p₁ w))
    have h2 := (neg_le_abs _).trans (hC (p₂ w))
    have h3 := mul_le_mul_of_nonneg_left (hcoer (p₁ w)) hν.le
    have h4 := mul_le_mul_of_nonneg_left (hcoer (p₂ w)) hν.le
    have h5 := mul_le_mul_of_nonneg_right (neg_abs_le x) (sq_nonneg ‖E.emb (p₁ w)‖)
    have h6 := mul_le_mul_of_nonneg_right (neg_abs_le x) (sq_nonneg ‖E.emb (p₂ w)‖)
    rw [hm]
    nlinarith
  have hinj : ∀ w : X, (∀ φ, b w φ = 0) → w = 0 := by
    intro w hw
    by_contra hne
    refine h ⟨(p₁ w), (p₂ w), ?_, fun φ => ?_⟩
    · by_contra hcon
      push Not at hcon
      exact hne (hext w 0 (by simp [hcon.1]) (by simp [hcon.2]))
    · obtain ⟨φ₁, h11, h12⟩ := hpair φ 0
      obtain ⟨φ₂, h21, h22⟩ := hpair 0 φ
      have h1 := hw φ₁
      have h2 := hw φ₂
      rw [hb] at h1 h2
      have h0 : ∀ u, E.lin ν u 0 = 0 := fun u => by simp [lin]
      simp only [h11, h12, h21, h22, map_zero, inner_zero_right, mul_zero, h0] at h1 h2
      constructor <;> linarith
  intro h₁ h₂
  let ℓ : X →L[ℝ] ℝ := ((innerSL ℝ h₁).comp E.emb).comp p₁ + ((innerSL ℝ h₂).comp E.emb).comp p₂
  have hℓ : ∀ φ : X, ℓ φ = inner ℝ h₁ (E.emb (p₁ φ)) + inner ℝ h₂ (E.emb (p₂ φ)) := fun φ => by simp [ℓ]
  obtain ⟨w, hw, huniq⟩ := existsUnique_of_compact_perturbation b J hJc (by positivity) hcoerb hinj ℓ
  refine ⟨((p₁ w), (p₂ w)), fun φ => ?_, fun v hv => ?_⟩
  · obtain ⟨φ₁, h11, h12⟩ := hpair φ 0
    obtain ⟨φ₂, h21, h22⟩ := hpair 0 φ
    have h1 := hw φ₁
    have h2 := hw φ₂
    rw [hb, hℓ] at h1 h2
    have h0 : ∀ u, E.lin ν u 0 = 0 := fun u => by simp [lin]
    simp only [h11, h12, h21, h22, map_zero, inner_zero_right, mul_zero, h0] at h1 h2
    constructor <;> linarith
  · obtain ⟨v', hv1, hv2⟩ := hpair v.1 v.2
    have h1 := huniq v' fun φ => by
      rw [hb, hℓ, hv1, hv2]
      have h2 := (hv (p₁ φ)).1
      have h3 := (hv (p₂ φ)).2
      linarith
    rw [← h1, hv1, hv2]

/-- The spectrum consists of eigenvalues, because the embedding of `V` in `H` is compact. -/
theorem isRegular_of_not_isEigenvalue {ν : ℝ} (hν : 0 < ν) (z : ℂ) (h : ¬ E.IsEigenvalue ν z) : E.IsRegular ν z :=
  E.isRegular_aux (X := WithLp 2 (V × V)) (WithLp.fstL 2 ℝ V V) (WithLp.sndL 2 ℝ V V)
    (fun w => WithLp.prod_norm_sq_eq_of_L2 w) (fun u v => ⟨WithLp.toLp 2 (u, v), rfl, rfl⟩) hν z h

theorem not_isRegular_of_isEigenvalue {ν : ℝ} (z : ℂ) (h : E.IsEigenvalue ν z) : ¬ E.IsRegular ν z := by
  obtain ⟨w₁, w₂, hne, hw⟩ := h
  intro hreg
  obtain ⟨v, -, hv⟩ := hreg 0 0
  have h0 : ∀ φ, E.lin ν 0 φ = 0 := fun φ => by simp [lin]
  have h1 := hv (0, 0) fun φ => by simp [h0]
  have h2 := hv (w₁, w₂) fun φ => by
    have := hw φ
    simp only [inner_zero_left]
    constructor <;> linarith [this.1, this.2]
  have h3 : (w₁, w₂) = ((0 : V), (0 : V)) := h2.trans h1.symm
  rw [Prod.mk.injEq] at h3
  rcases hne with h4 | h4
  · exact h4 h3.1
  · exact h4 h3.2

/-- Where the functional decreases, every eigenvalue has negative real part. -/
theorem IsEigenvalue.re_neg {E : EnergySystem H V} {ν : ℝ} (Q : E.TestForm) (hQ : ∀ h, |Q.val h| ≤ ‖h‖ ^ 2 / 2) {c : ℝ}
    (hc : 0 < c) (hrate : ∀ u, -2 * E.energy ν u + Q.rate ν u ≤ -c * ‖u‖ ^ 2) {z : ℂ} (h : E.IsEigenvalue ν z) :
    z.re < 0 := by
  obtain ⟨w₁, w₂, hne, hw⟩ := h
  have h1 := (hw w₁).1
  have h2 := (hw w₂).2
  rw [E.lin_self, real_inner_self_eq_norm_sq] at h1 h2
  rw [real_inner_comm (E.emb w₁) (E.emb w₂)] at h1
  have h3 : Q.rate ν w₁ + Q.rate ν w₂ = 2 * z.re * (Q.val (E.emb w₁) + Q.val (E.emb w₂)) := by
    simp only [TestForm.rate, TestForm.val, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hw (Q.field i)).1, (hw (Q.field i)).2]
    ring
  have h4 := hrate w₁
  have h5 := hrate w₂
  have h6 := neg_abs_le (Q.val (E.emb w₁))
  have h7 := neg_abs_le (Q.val (E.emb w₂))
  have h8 := hQ (E.emb w₁)
  have h9 := hQ (E.emb w₂)
  have h10 : 0 < ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 := by
    rcases hne with h | h
    · have := norm_pos_iff.2 h; positivity
    · have := norm_pos_iff.2 h; positivity
  set P := ‖E.emb w₁‖ ^ 2 + ‖E.emb w₂‖ ^ 2 + (Q.val (E.emb w₁) + Q.val (E.emb w₂)) with hP
  have hP0 : 0 ≤ P := by
    have h11 : 0 ≤ ‖E.emb w₁‖ ^ 2 := by positivity
    have h12 : 0 ≤ ‖E.emb w₂‖ ^ 2 := by positivity
    rw [hP]; linarith
  have h13 : 2 * z.re * P ≤ -c * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) := by
    have h14 : 2 * z.re * P = 2 * (z.re * ‖E.emb w₁‖ ^ 2 + z.re * ‖E.emb w₂‖ ^ 2)
        + 2 * z.re * (Q.val (E.emb w₁) + Q.val (E.emb w₂)) := by rw [hP]; ring
    rw [h14, ← h3]
    linarith
  by_contra hcon
  push Not at hcon
  have h15 : 0 ≤ 2 * z.re * P := by positivity
  have h16 : 0 < c * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) := by positivity
  linarith

/-- Above the critical viscosity every eigenvalue has negative real part. -/
theorem IsEigenvalue.re_neg_of_lt {E : EnergySystem H V} {ν : ℝ} (hν : E.nuE < ν) {z : ℂ} (h : E.IsEigenvalue ν z) :
    z.re < 0 := by
  obtain ⟨w₁, w₂, hne, hw⟩ := h
  have h1 := (hw w₁).1
  have h2 := (hw w₂).2
  rw [E.lin_self, real_inner_self_eq_norm_sq] at h1 h2
  rw [real_inner_comm (E.emb w₁) (E.emb w₂)] at h1
  have hexp : ∀ v, E.energy ν v = E.energy E.nuE v + (ν - E.nuE) * E.dir v v := fun v => by simp only [energy]; ring
  have h3 := E.energy_nuE_nonneg w₁
  have h4 := E.energy_nuE_nonneg w₂
  have hd : 0 < ν - E.nuE := sub_pos.2 hν
  have h5 : 0 < E.dir w₁ w₁ + E.dir w₂ w₂ := by
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (E.dir_pos h) (E.dir_nonneg _)
    · exact add_pos_of_nonneg_of_pos (E.dir_nonneg _) (E.dir_pos h)
  have h6 := mul_pos hd h5
  rw [hexp] at h1 h2
  by_contra hcon
  push Not at hcon
  have h7 : 0 ≤ z.re * ‖E.emb w₁‖ ^ 2 := by positivity
  have h8 : 0 ≤ z.re * ‖E.emb w₂‖ ^ 2 := by positivity
  nlinarith

/-- A critical field that is an eigenvector of the skew part is an eigenvector of the linearized operator at `ν_E`. -/
theorem HasNeutral.exists_isEigenvalue {E : EnergySystem H V} (h : E.HasNeutral) :
    ∃ z : ℂ, E.IsEigenvalue E.nuE z ∧ z.re = 0 := by
  obtain ⟨θ, k₁, hk₁, k₂, hk₂, hne, hθ⟩ := h
  refine ⟨⟨0, θ⟩, ⟨k₁, k₂, hne, fun φ => ?_⟩, rfl⟩
  have h1 := E.critical_equation hk₁ φ
  have h2 := E.critical_equation hk₂ φ
  have h3 := hθ φ
  simp only [lin]
  constructor <;> linarith [h3.1, h3.2]

end EnergySystem

end ShearStability.Abstract
