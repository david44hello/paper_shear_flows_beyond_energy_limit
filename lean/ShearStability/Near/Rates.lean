-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Bounds

/-!
# Loss above the proposed threshold and gain below it
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {B E : EnergySystem H V} {M : Split B} {s b : ℝ}

private theorem combine_sq {c d x y z : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hz : z ^ 2 ≤ 8 * (x ^ 2 + y ^ 2)) :
    min c d / 8 * z ^ 2 ≤ c * x ^ 2 + d * y ^ 2 := by
  have h := mul_le_mul_of_nonneg_left hz (le_min hc.le hd.le)
  linarith [mul_le_mul_of_nonneg_right (min_le_left c d) (sq_nonneg x),
    mul_le_mul_of_nonneg_right (min_le_right c d) (sq_nonneg y)]

/-- The radius depends on the reference flow, not on the margin above the threshold. -/
theorem positive_loss {N : V → ℝ} (hN : Controlled M N) {g : ℝ} (hg : 0 < g) :
    ∃ r > (0 : ℝ), ∀ {E : EnergySystem H V} {s b : ℝ}, Rotation B E M s b →
      ∀ ν > b * B.nuE, (∀ v, g * ‖v - M.P v‖ ^ 2 ≤ B.energy ν (v - M.P v)) →
      ∃ c > (0 : ℝ), ∀ v, c * ‖v‖ ^ 2 ≤ loss E M.J (fun _ => 0) (s ^ 2 - 1) ν v ∧
        (‖E.emb v‖ ≤ r → c * ‖v‖ ^ 2 ≤ loss E M.J N (s ^ 2 - 1) ν v) := by
  obtain ⟨K, hK, bound⟩ := controlled_bound hN
  obtain ⟨d, hd, Hdir⟩ := B.dir_coercive
  let m := min (g / 2) (1 / 2)
  have hm : 0 < m := by unfold m; positivity
  refine ⟨m / K, by positivity, ?_⟩
  intro E s b R ν hν hgap
  have hb : 0 < b := by linarith [R.factor]
  have hν' : 0 < ν - b * B.nuE := by linarith
  refine ⟨min (g / 2) ((ν - b * B.nuE) * d) / 8, by positivity, fun v => ?_⟩
  let x := v - M.P v
  let y := M.W s v
  have hy : b * B.energy (ν / b) y =
      b * B.energy B.nuE y + (ν - b * B.nuE) * B.dir y y := by
    simp only [EnergySystem.energy]
    field_simp
    ring
  have hG := B.energy_nuE_nonneg y
  have hm₁ : m ≤ g / 2 := min_le_left _ _
  have hm₂ : m ≤ b := (min_le_right _ _).trans R.factor
  have lower : min (g / 2) ((ν - b * B.nuE) * d) / 8 * ‖v‖ ^ 2 +
      m * (‖x‖ ^ 2 + B.energy B.nuE y) ≤ B.energy ν x + b * B.energy (ν / b) y := by
    have hxy := combine_sq (half_pos hg) (mul_pos hν' hd) (M.size s R.scale v)
    have h₁ := mul_le_mul_of_nonneg_right hm₁ (sq_nonneg ‖x‖)
    have h₂ := mul_le_mul_of_nonneg_right hm₂ hG
    have h₃ := mul_le_mul_of_nonneg_left (Hdir y) hν'.le
    have h₄ : g * ‖x‖ ^ 2 ≤ B.energy ν x := hgap v
    change _ ≤ g / 2 * ‖x‖ ^ 2 + (ν - b * B.nuE) * d * ‖y‖ ^ 2 at hxy
    linarith
  constructor
  · rw [R.split_loss, mul_zero, sub_zero]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hm.le (add_nonneg (sq_nonneg _) hG))) lower
  · intro hv
    rw [R.emb] at hv
    have h₁ : (s ^ 2 - 1) * N v ≤ |N v| := by
      calc (s ^ 2 - 1) * N v ≤ |(s ^ 2 - 1) * N v| := le_abs_self _
        _ = |s ^ 2 - 1| * |N v| := abs_mul _ _
        _ ≤ |N v| := mul_le_of_le_one_left (abs_nonneg _) (by linarith [R.small])
    have h₂ : K * ‖B.emb v‖ ≤ m := by
      rw [mul_comm]; exact (le_div_iff₀ hK).mp hv
    have h₃ := (h₁.trans (bound s R.scale R.small v)).trans
      (mul_le_mul_of_nonneg_right h₂ (add_nonneg (sq_nonneg _) hG))
    rw [R.split_loss]
    exact le_sub_iff_add_le.mpr ((add_le_add le_rfl h₃).trans lower)

/-- Pull the growing form back from the mean in the new units. -/
theorem negative_loss {N : V → ℝ} (hN : Controlled M N) (R : Rotation B E M s b)
    (hK : ∀ k ∈ B.critical, M.P k = k) {ν g : ℝ} (hg : 0 < g)
    (gap : ∀ v, g * ‖v - M.P v‖ ^ 2 ≤ B.energy ν (v - M.P v))
    (Q : B.TestForm) {d : ℝ} (hd : 0 < d)
    (gain : ∀ u, d * ‖u‖ ^ 2 ≤ Q.rate (ν / b) u + 2 * B.energy (ν / b) u)
    (witness : ∃ k ∈ B.critical, ‖B.emb k‖ ^ 2 < Q.val (B.emb k)) :
    ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∃ T : E.TestForm,
      (∀ v, ‖E.emb v‖ ≤ r → c * ‖v‖ ^ 2 ≤ T.rate ν v + 2 * loss E M.J N (s ^ 2 - 1) ν v) ∧
      ∃ h, weight M.j (s ^ 2 - 1) h < T.val h := by
  obtain ⟨K, hK', bound⟩ := controlled_coarse hN
  obtain ⟨T, val, rate⟩ := R.pull_test Q
  have hb : 0 < b := by linarith [R.factor]
  let c := min (2 * g) (b * d) / 8
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c / (2 * K), by positivity, c / 2, half_pos hc, T, ?_, ?_⟩
  · intro v hv
    rw [R.emb, le_div_iff₀ (by positivity)] at hv
    have h₁ : 2 * ((s ^ 2 - 1) * N v) ≤ c / 2 * ‖v‖ ^ 2 := by
      have h := le_abs_self ((s ^ 2 - 1) * N v)
      rw [abs_mul] at h
      have h' := mul_le_mul_of_nonneg_right R.small (abs_nonneg (N v))
      linarith [bound v, mul_le_mul_of_nonneg_right hv (sq_nonneg ‖v‖)]
    have h₂ := combine_sq (show 0 < 2 * g by positivity) (mul_pos hb hd) (M.size s R.scale v)
    have h₃ := mul_le_mul_of_nonneg_left (gain (M.W s v)) hb.le
    rw [rate, R.split_loss]
    unfold c at *
    linarith [gap v]
  · obtain ⟨k, hk, h⟩ := witness
    let v := M.W s⁻¹ k
    have hv := M.W_inv (show 0 < s by linarith [R.scale]) k
    rw [hK k hk] at hv
    refine ⟨E.emb v, ?_⟩
    rw [val, R.emb, ← M.W_weight s (show M.P v = v from M.W_mean _ _)]
    change ‖B.emb (M.W s (M.W s⁻¹ k))‖ ^ 2 < Q.val (B.emb (M.W s (M.W s⁻¹ k)))
    rwa [hv]

end ShearStability.Near

end
