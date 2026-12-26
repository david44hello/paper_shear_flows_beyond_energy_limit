-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Rates
public import ShearStability.Near.Stable
public import ShearStability.Near.Unstable

/-!
# A common global and linear stability threshold
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {B E : EnergySystem H V} {M : Split B} {s b : ℝ}

/-- Coercivity in the modified norm rules out spectrum in the closed right half-plane. -/
theorem regular_half_plane {J : V →L[ℝ] V} {j : H →L[ℝ] H} (hj : ∀ h, ‖j h‖ ≤ ‖h‖)
    (hje : ∀ v, j (E.emb v) = E.emb (J v)) (hjs : ∀ u h, inner ℝ (j u) h = inner ℝ u (j h))
    {ν a c : ℝ} (hν : 0 < ν) (ha : |a| ≤ 1 / 2) (hc : 0 < c)
    (hl : ∀ v, c * ‖v‖ ^ 2 ≤ loss E J (fun _ => 0) a ν v) : E.LinearlyStable ν := by
  intro z hz
  by_contra! hre
  apply hz
  refine E.isRegular_of_not_isEigenvalue hν z ?_
  rintro ⟨u, v, hne, eq⟩
  have hu := (eq u).1
  have hv := (eq v).2
  rw [E.lin_self] at hu hv
  have hu' := (eq (J u)).1
  have hv' := (eq (J v)).2
  have heq : inner ℝ (E.emb v) (E.emb (J u)) = inner ℝ (E.emb u) (E.emb (J v)) := by
    rw [← hje, ← hje, ← hjs, real_inner_comm]
  rw [heq] at hu'
  rw [real_inner_comm (E.emb u) (E.emb v)] at hu
  have hpos (w : V) :
      0 ≤ z.re * (inner ℝ (E.emb w) (E.emb w) + a * inner ℝ (E.emb w) (E.emb (J w))) := by
    apply mul_nonneg hre
    have h : |a * inner ℝ (E.emb w) (E.emb (J w))| ≤ 1 / 2 * ‖E.emb w‖ ^ 2 := by
      rw [abs_mul, ← hje, pow_two]
      refine mul_le_mul ha ?_ (abs_nonneg _) (by norm_num)
      calc |inner ℝ (E.emb w) (j (E.emb w))| ≤ ‖E.emb w‖ * ‖j (E.emb w)‖ :=
              by simpa using norm_inner_le_norm (𝕜 := ℝ) (E.emb w) (j (E.emb w))
        _ ≤ _ := mul_le_mul_of_nonneg_left (hj _) (norm_nonneg _)
    rw [real_inner_self_eq_norm_sq]
    linarith [(abs_le.mp h).1, sq_nonneg ‖E.emb w‖]
  have h₁ := hl u
  have h₂ := hl v
  simp only [loss, add_zero] at h₁ h₂
  have hp : 0 < c * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    apply mul_pos hc
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h))
  linarith only [hp, hu, hv, congrArg (fun x => a * x) hu', congrArg (fun x => a * x) hv',
    h₁, h₂, hpos u, hpos v]

/-- The gap, stress and critical-space hypotheses involve the reference system only. -/
theorem threshold {N : V → ℝ} (hN : Controlled M N)
    (hK : ∀ k ∈ B.critical, M.P k = k) (hz : ∀ k ∈ B.critical, ∀ φ, B.skw k φ = 0) :
    ∃ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ {E : EnergySystem H V} {s b : ℝ},
      Rotation B E M s b → Balance E M.j M.J N → B.nuE - δ < b * B.nuE →
      (∀ ν > b * B.nuE, ν ≤ E.nuE → ∀ u w, E.IsSolution ν u w → ∃ T, ∀ t ≥ T, ‖u t‖ ≤ r) →
      (∀ ν > 0, ∀ h, ∃ u w, E.IsSolution ν u w ∧ u 0 = h) →
      (∀ ν > b * B.nuE, E.Stable ν ∧ E.LinearlyStable ν) ∧
      (¬ E.LinearlyStable (b * B.nuE)) ∧
      ∀ μ < b * B.nuE, ∃ ν, 0 < ν ∧ μ < ν ∧ ν ≤ b * B.nuE ∧ ¬ E.Stable ν := by
  obtain ⟨g, hg, δ, hδ, gap⟩ := M.perp_gap hK
  obtain ⟨r, hr, pos⟩ := positive_loss hN hg
  refine ⟨δ, hδ, r / 4, by positivity, ?_⟩
  intro E s b R bal hbδ ball ex
  have hb : 0 < b := by linarith [R.factor]
  have hn := mul_pos hb B.nuE_pos
  obtain ⟨k, hk, hne⟩ := B.exists_critical_ne_zero
  refine ⟨?_, R.zero_mode k (hK k hk) hne (fun φ => by rw [B.lin_critical hk, hz k hk]), ?_⟩
  · intro ν hν
    rcases lt_or_ge E.nuE ν with h | hle
    · exact E.stable_above h
    obtain ⟨c, hc, h⟩ := pos R ν hν (gap ν (hbδ.trans hν))
    have hν0 := hn.trans hν
    exact ⟨stable_of_balance bal M.jNorm R.small hν0 hr hc (fun v => (h v).2) (ball ν hν hle),
      regular_half_plane M.jNorm (fun v => by rw [R.emb, M.jEmb]) M.jH hν0 R.small hc (fun v => (h v).1)⟩
  · intro μ hμ
    have hneut : B.HasNeutral := by
      refine ⟨0, k, hk, k, hk, .inl hne, fun φ => ?_⟩
      simp [hz k hk]
    obtain ⟨d, hd, forms⟩ := B.exists_growth_form_on_critical hneut
    obtain ⟨ν, high, low⟩ := exists_between
      (max_lt (max_lt hμ hn) (max_lt hbδ (show b * (B.nuE - d) < b * B.nuE by
        nlinarith [mul_pos hb hd])))
    obtain ⟨⟨hm, hv⟩, hd', he⟩ := (show (μ < ν ∧ 0 < ν) ∧ B.nuE - δ < ν ∧ b * (B.nuE - d) < ν by
      simpa only [max_lt_iff] using high)
    obtain ⟨Q, ⟨d', hd'', hgain⟩, hw⟩ := forms (ν / b)
      ((lt_div_iff₀ hb).mpr (by rwa [mul_comm])) ((div_lt_iff₀ hb).mpr (by rwa [mul_comm]))
    obtain ⟨ρ, hρ, c, hc, T, hT, ht⟩ := negative_loss hN R hK hg (gap ν hd') Q hd'' hgain hw
    exact ⟨ν, hv, hm, low.le, unstable_of_balance bal hρ hc T hT ht (ex ν hv)⟩

end ShearStability.Near

end
