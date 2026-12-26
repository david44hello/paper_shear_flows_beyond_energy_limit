-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Frame

/-!
# The two parts of the linearized equation in weighted coordinates
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {B E : EnergySystem H V} {M : Split B} {s b : ℝ}

namespace Split

theorem W_apply (M : Split B) (s : ℝ) (v : V) : M.W s v = M.P v + (s - 1) • M.J v := rfl

theorem W_mean (M : Split B) (s : ℝ) (v : V) : M.P (M.W s v) = M.W s v := by
  simp only [W_apply, map_add, map_smul, M.pp, M.pj]

theorem W_twice (M : Split B) (s t : ℝ) (v : V) :
    M.W s (M.W t v) = M.P v + (s * t - 1) • M.J v := by
  rw [M.W_apply, M.W_mean, M.W_apply t, map_add, map_smul, M.jp, M.jj]
  module

theorem W_inv (M : Split B) {s : ℝ} (hs : 0 < s) (v : V) : M.W s (M.W s⁻¹ v) = M.P v := by
  rw [M.W_twice, mul_inv_cancel₀ hs.ne', sub_self, zero_smul, add_zero]

theorem W_symm (M : Split B) (s : ℝ) (v w : V) :
    inner ℝ (B.emb (M.W s v)) (B.emb w) = inner ℝ (B.emb v) (B.emb (M.W s w)) := by
  simp only [W_apply, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, M.pH, ← M.jEmb, M.jH]

theorem W_weight (M : Split B) (s : ℝ) {v : V} (hv : M.P v = v) :
    ‖B.emb (M.W s v)‖ ^ 2 = weight M.j (s ^ 2 - 1) (B.emb v) := by
  have he : inner ℝ (B.emb v) (B.emb (M.J v)) = ‖M.j (B.emb v)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, M.jH, M.jEmb, M.jEmb, M.jj]
  rw [← real_inner_self_eq_norm_sq, M.W_symm, M.W_twice, hv, map_add, map_smul,
    inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he, ← pow_two, weight]

theorem W_test (M : Split B) (s : ℝ) {v : V} (hv : v ∈ B.test) : M.W s v ∈ B.test :=
  B.test.add_mem (M.pTest v hv) (B.test.smul_mem _ (M.jTest v hv))

theorem perp_gap (M : Split B) (hK : ∀ k ∈ B.critical, M.P k = k) :
    ∃ g > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ν > B.nuE - δ, ∀ v,
      g * ‖v - M.P v‖ ^ 2 ≤ B.energy ν (v - M.P v) := by
  obtain ⟨c, hc, gap⟩ := B.exists_gap
  refine ⟨c / 2, half_pos hc, c / (2 * (‖B.dir‖ + 1)), by positivity, ?_⟩
  intro ν hν v
  let y := v - M.P v
  have hy : M.P y = 0 := by simp [y, M.pp]
  have hg := gap y (fun k hk => by
    calc B.dir y k = B.dir y (M.P k) := by rw [hK k hk]
      _ = 0 := by rw [← M.pDir, hy, map_zero]; rfl)
  have hd : B.dir y y ≤ (‖B.dir‖ + 1) * ‖y‖ ^ 2 := by
    have h := (le_abs_self _).trans (show |B.dir y y| ≤ ‖B.dir‖ * ‖y‖ * ‖y‖ from B.dir.le_opNorm₂ y y)
    nlinarith [sq_nonneg ‖y‖]
  have ha : (B.nuE - ν) * B.dir y y ≤ c / 2 * ‖y‖ ^ 2 := by
    calc (B.nuE - ν) * B.dir y y ≤ c / (2 * (‖B.dir‖ + 1)) * B.dir y y :=
           mul_le_mul_of_nonneg_right (by linarith) (B.dir_nonneg _)
      _ ≤ c / (2 * (‖B.dir‖ + 1)) * ((‖B.dir‖ + 1) * ‖y‖ ^ 2) := by gcongr
      _ = _ := by field_simp
  change c / 2 * ‖y‖ ^ 2 ≤ B.energy ν y
  unfold EnergySystem.energy at hg ⊢
  linarith

end Split

namespace Rotation
variable (R : Rotation B E M s b)
include R

theorem split_loss (N : V → ℝ) (ν : ℝ) (v : V) :
    loss E M.J N (s ^ 2 - 1) ν v =
      B.energy ν (v - M.P v) + b * B.energy (ν / b) (M.W s v) - (s ^ 2 - 1) * N v := by
  have hp := R.rescale ν v (M.W s v)
  rw [M.W_twice, B.lin_self, ← E.linCLM_apply, map_add, map_smul, smul_eq_mul,
    E.linCLM_apply, E.linCLM_apply, ← pow_two] at hp
  have hr := E.lin_self ν (v - M.P v)
  rw [R.forms, ← E.linCLM_apply, map_sub (E.linCLM ν), ContinuousLinearMap.sub_apply,
    E.linCLM_apply, E.linCLM_apply, R.uncoupled, sub_zero, ← E.linCLM_apply, map_sub,
    E.linCLM_apply, E.linCLM_apply, E.lin_self] at hr
  unfold loss
  linarith

theorem pull_test (Q : B.TestForm) :
    ∃ T : E.TestForm, (∀ v, T.val (E.emb v) = Q.val (B.emb (M.W s v))) ∧
      (∀ ν v, T.rate ν v = b * Q.rate (ν / b) (M.W s v)) := by
  let T : E.TestForm := ⟨Q.n, Q.coef, fun i => M.W s (Q.field i), fun i => by
    rw [R.test]; exact M.W_test s (Q.mem i)⟩
  refine ⟨T, fun v => ?_, fun ν v => ?_⟩
  · simp only [EnergySystem.TestForm.val, T, R.emb, M.W_symm]
  · simp only [EnergySystem.TestForm.rate, T, R.emb, M.W_symm, R.rescale]
    rw [mul_left_comm b, Finset.mul_sum _ _ b]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem zero_mode (k : V) (hk : M.P k = k) (hne : k ≠ 0)
    (hlin : ∀ φ, B.lin B.nuE k φ = 0) : ¬ E.LinearlyStable (b * B.nuE) := by
  have hs : 0 < s := by linarith [R.scale]
  have hb : 0 < b := by linarith [R.factor]
  let v := M.W s⁻¹ k
  have hv : M.W s v = k := (M.W_inv hs k).trans hk
  have hn : v ≠ 0 := fun h => hne (by rw [← hv, h, map_zero])
  have hz : ∀ φ, E.lin (b * B.nuE) v φ = 0 := by
    intro φ
    have h₁ := R.rescale (b * B.nuE) v (M.W s⁻¹ φ)
    rw [hv, M.W_inv hs, mul_div_cancel_left₀ _ hb.ne', hlin, mul_zero] at h₁
    have h₂ := R.uncoupled (b * B.nuE) v φ
    rw [show M.P v = v from M.W_mean _ _, ← E.linCLM_apply, map_sub, E.linCLM_apply,
      E.linCLM_apply, h₁, sub_zero] at h₂
    exact h₂
  have he : E.IsEigenvalue (b * B.nuE) 0 := by
    refine ⟨v, 0, .inl hn, fun φ => ?_⟩
    simp [hz, ← E.linCLM_apply]
  intro hl
  exact (lt_irrefl (0 : ℝ)) (hl 0 (E.not_isRegular_of_isEigenvalue _ he))

end Rotation

end ShearStability.Near

end
