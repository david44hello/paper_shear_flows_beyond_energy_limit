-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Transform

/-!
# Controlling the stress by the dissipation off the critical space
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {B E : EnergySystem H V} {M : Split B} {s b : ℝ}

theorem Split.norm_sub_P_sq (M : Split B) (v : V) :
    ‖v - M.P v‖ ^ 2 + ‖M.P v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hp := M.pV v (M.P v)
  rw [M.pp, real_inner_self_eq_norm_sq] at hp
  rw [norm_sub_sq_real, ← hp]
  ring

theorem Split.emb_sub_P_sq (M : Split B) (v : V) :
    ‖B.emb (v - M.P v)‖ ^ 2 + ‖B.emb (M.P v)‖ ^ 2 = ‖B.emb v‖ ^ 2 := by
  have hp := M.pH v (M.P v)
  rw [M.pp, real_inner_self_eq_norm_sq] at hp
  rw [map_sub, norm_sub_sq_real, ← hp]
  ring

theorem Split.size (M : Split B) (s : ℝ) (hs : 1 / 2 ≤ s) (v : V) :
    ‖v‖ ^ 2 ≤ 8 * (‖v - M.P v‖ ^ 2 + ‖M.W s v‖ ^ 2) := by
  have hj := M.jV (M.P v) (M.J v)
  rw [M.jp, M.jj, real_inner_self_eq_norm_sq] at hj
  have hpj : ‖M.J v‖ ^ 2 ≤ ‖M.P v‖ ^ 2 := by
    have h := sq_nonneg ‖M.P v - M.J v‖
    rw [norm_sub_sq_real, ← hj] at h
    linarith only [h]
  have hs2 : (1 : ℝ) / 4 ≤ s ^ 2 := by
    linarith only [hs, sq_nonneg (s - 1 / 2)]
  have hw : ‖M.P v‖ ^ 2 ≤ 4 * ‖M.W s v‖ ^ 2 := by
    rw [M.W_apply, norm_add_sq_real, real_inner_smul_right, ← hj, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
    linarith only [hpj, mul_le_mul_of_nonneg_right hs2 (sq_nonneg ‖M.J v‖)]
  linarith only [M.norm_sub_P_sq v, hw, sq_nonneg ‖v - M.P v‖, sq_nonneg ‖M.W s v‖]

theorem Split.emb_W_sq_le (M : Split B) (s : ℝ) (hs : |s ^ 2 - 1| ≤ 1 / 2) (v : V) :
    ‖B.emb (M.W s v)‖ ^ 2 ≤ 2 * ‖B.emb v‖ ^ 2 := by
  have hp : ‖B.emb (M.P v)‖ ^ 2 ≤ ‖B.emb v‖ ^ 2 := by
    linarith only [M.emb_sub_P_sq v, sq_nonneg ‖B.emb (v - M.P v)‖]
  have hj := pow_le_pow_left₀ (norm_nonneg _) (M.jNorm (B.emb (M.P v))) 2
  have hs' : s ^ 2 - 1 ≤ 1 := by
    linarith only [(abs_le.mp hs).2]
  have hwp : M.W s (M.P v) = M.W s v := by
    simp only [M.W_apply, M.pp, M.jp]
  have hw := M.W_weight s (M.pp v)
  rw [hwp, weight] at hw
  linarith only [hw, hp, hj,
    mul_le_mul_of_nonneg_right hs' (sq_nonneg ‖M.j (B.emb (M.P v))‖)]

theorem Split.exists_size_bound (M : Split B) :
    ∃ A > (0 : ℝ), ∀ s : ℝ, 1 / 2 ≤ s → |s ^ 2 - 1| ≤ 1 / 2 → ∀ v,
      ‖v‖ ^ 2 ≤ A * (‖v - M.P v‖ ^ 2 + B.energy B.nuE (M.W s v) + ‖B.emb v‖ ^ 2) := by
  obtain ⟨c, hc, hdir⟩ := B.dir_coercive
  obtain ⟨p, hp, hprod⟩ := B.exists_prod_le
  have hn := B.nuE_pos
  let a := B.nuE * c
  have ha : 0 < a := mul_pos hn hc
  refine ⟨8 * (a + 1 + 2 * p) / a, by positivity, ?_⟩
  intro s hs hsmall v
  have hprod' : -B.prod (M.W s v) (M.W s v) ≤ p * (2 * ‖B.emb v‖ ^ 2) :=
    (neg_le_abs _).trans ((hprod _).trans
      (mul_le_mul_of_nonneg_left (M.emb_W_sq_le s hsmall v) hp))
  have hcoer : a * ‖M.W s v‖ ^ 2 ≤
      B.energy B.nuE (M.W s v) + 2 * p * ‖B.emb v‖ ^ 2 := by
    dsimp only [a, EnergySystem.energy]
    linarith only [mul_le_mul_of_nonneg_left (hdir (M.W s v)) hn.le, hprod']
  have hG := B.energy_nuE_nonneg (M.W s v)
  have hx := sq_nonneg ‖v - M.P v‖
  have hh := sq_nonneg ‖B.emb v‖
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_left (M.size s hs v) ha.le, hcoer,
    hx, hh, mul_nonneg ha.le (add_nonneg hG hh), mul_nonneg hp (add_nonneg hx hG)]

theorem controlled_product_le {A L h d x y z : ℝ}
    (hA : 0 ≤ A) (hh : 0 ≤ h) (hx : x ^ 2 ≤ d) (hz : z ^ 2 ≤ h ^ 2)
    (hzx : z ^ 2 ≤ L ^ 2 * x ^ 2) (hy : y ^ 2 ≤ A * (d + h ^ 2)) :
    z * x * y ≤ Real.sqrt (A * (1 + L ^ 2)) * h * d := by
  have hd : 0 ≤ d := (sq_nonneg x).trans hx
  have hzd : z ^ 2 ≤ L ^ 2 * d :=
    hzx.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg L))
  have hsum : z ^ 2 * (d + h ^ 2) ≤ (1 + L ^ 2) * h ^ 2 * d := by
    linarith only [mul_le_mul_of_nonneg_right hz hd,
      mul_le_mul_of_nonneg_right hzd (sq_nonneg h)]
  have hzy : z ^ 2 * y ^ 2 ≤ A * (1 + L ^ 2) * h ^ 2 * d := by
    linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg z),
      mul_le_mul_of_nonneg_left hsum hA]
  have hc : 0 ≤ A * (1 + L ^ 2) := by positivity
  have hm := mul_le_mul hzy hx (sq_nonneg x) (by positivity)
  refine le_of_sq_le_sq ?_ (by positivity)
  simp only [mul_pow, Real.sq_sqrt hc]
  linarith only [hm]

theorem controlled_bound {N : V → ℝ} (hN : Controlled M N) :
    ∃ K > (0 : ℝ), ∀ s : ℝ, 1 / 2 ≤ s → |s ^ 2 - 1| ≤ 1 / 2 → ∀ v,
      |N v| ≤ K * ‖B.emb v‖ * (‖v - M.P v‖ ^ 2 + B.energy B.nuE (M.W s v)) := by
  obtain ⟨C, hC, hN'⟩ := hN
  obtain ⟨A, hA, hsize⟩ := M.exists_size_bound
  refine ⟨C * Real.sqrt (A * (1 + ‖B.emb‖ ^ 2)), by positivity, ?_⟩
  intro s hs hsmall v
  have hx : ‖v - M.P v‖ ^ 2 ≤ ‖v - M.P v‖ ^ 2 + B.energy B.nuE (M.W s v) :=
    le_add_of_nonneg_right (B.energy_nuE_nonneg _)
  have hz : ‖B.emb (v - M.P v)‖ ^ 2 ≤ ‖B.emb v‖ ^ 2 := by
    linarith only [M.emb_sub_P_sq v, sq_nonneg ‖B.emb (M.P v)‖]
  have hzx : ‖B.emb (v - M.P v)‖ ^ 2 ≤ ‖B.emb‖ ^ 2 * ‖v - M.P v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.emb.le_opNorm _) 2
  have h := controlled_product_le hA.le (norm_nonneg (B.emb v)) hx hz hzx
    (hsize s hs hsmall v)
  refine (hN' v).trans ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h hC.le

theorem controlled_coarse {N : V → ℝ} (hN : Controlled M N) :
    ∃ K > (0 : ℝ), ∀ v, |N v| ≤ K * ‖B.emb v‖ * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, hN'⟩ := hN
  refine ⟨C, hC, ?_⟩
  intro v
  have hx : ‖v - M.P v‖ ≤ ‖v‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    linarith only [M.norm_sub_P_sq v, sq_nonneg ‖M.P v‖]
  have hz : ‖B.emb (v - M.P v)‖ ≤ ‖B.emb v‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    linarith only [M.emb_sub_P_sq v, sq_nonneg ‖B.emb (M.P v)‖]
  calc
    |N v| ≤ C * ‖B.emb (v - M.P v)‖ * ‖v - M.P v‖ * ‖v‖ := hN' v
    _ ≤ C * ‖B.emb v‖ * ‖v‖ * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hz hC.le) hx
          (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = _ := by ring

end ShearStability.Near

end
