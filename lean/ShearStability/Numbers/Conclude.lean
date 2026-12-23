-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Final
public import ShearStability.Couette.Hypotheses

/-!
# Global stability of plane Couette flow in one box, from its certificates

`couette_stable_of_certs`: the kernel checks of one box, collected in a `RollCert` and a `ShiftCert`, and a few inequalities between numbers give global stability for all
`ν ≥ ν₁`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Interval ContDiff

namespace ShearStability.Cert

variable {P₁ P₂ : ℝ} {u : Point → Vec}

/-- The arithmetic of the decrease with a cut-off. -/
private theorem cut_arith {D E M r a κ A A' p ε δ X X' Z Z' T T' S S' c s : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (h0 : 0 ≤ A') (h1 : A' ≤ A) (hcs : c ^ 2 + s ^ 2 = 1)
    (hε : 0 ≤ ε) (exact_ : 0 ≤ E - r * M + a * X + κ * Z - A' * (c * T + s * S)) (dX : |X - X'| ≤ p * D) (dZ : |Z - Z'| ≤ p * D) (dT : |T' - T| ≤ ε * D) (dS : |S' - S| ≤ ε * D)
    (small : (a + κ) * p + 2 * A * ε ≤ δ) : r * M ≤ E + a * X' + κ * Z' - A' * (c * T' + s * S') + δ * D := by
  have r1 := mul_le_mul_of_nonneg_left (abs_le.1 dX).2 ha
  have r2 := mul_le_mul_of_nonneg_left (abs_le.1 dZ).2 hκ
  have hc : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg s])
  have hs : |s| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg c])
  have r3 : c * (T' - T) ≤ ε * D := (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_mul hc dT (abs_nonneg _) zero_le_one).trans (one_mul _).le)
  have r4 : s * (S' - S) ≤ ε * D := (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_mul hs dS (abs_nonneg _) zero_le_one).trans (one_mul _).le)
  have r5 := mul_le_mul_of_nonneg_left (add_le_add r3 r4) h0
  have r6 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ε * D + ε * D)
  have r7 := mul_le_mul_of_nonneg_right small hD
  linarith

/-- **Global stability from the certificates of one box.** -/
theorem couette_stable_of_certs (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hβ : 1 ≤ 2 * Real.pi / P₂) {ν₀ ν₁ ν₂ ν ℓ C₁ C₂ r A K κ q κ₁ Λ η n : ℝ} {h hd Qh R R₁ R₂ R₃ R₄ Qr B σ : ℝ → ℝ}
    (Sc : ShiftCert (2 * Real.pi / P₁) (2 * Real.pi / P₂) ν₀ ℓ C₁ h hd) (hQh : ContDiff ℝ ∞ Qh) (hh : ∀ y, h y = (1 - y ^ 2) * Qh y)
    (H : RollProfile R R₁ R₂ R₃ R₄) (hQr : ContDiff ℝ ∞ Qr) (hR : ∀ y, R y = (1 - y ^ 2) ^ 2 * Qr y)
    (Rc : RollCert (2 * Real.pi / P₁) (2 * Real.pi / P₂) ν₀ r A K κ q R (fun y => R₁ y / (2 * Real.pi / P₂)) R₁ B σ)
    (hBe : ∀ y, (2 * Real.pi / P₂ * R y + R₂ y / (2 * Real.pi / P₂)) / 2 = B y)
    (hν : ν₀ < ν₁) (hν₁ : ν₁ ≤ ν) (hν₂ : ν < ν₂) (hE : (couette P₁ P₂ 0).criticalViscosity ≤ ν₂) (hℓ : 0 < ℓ) (hr : 0 < r) (hκ : 0 ≤ κ) (hκ₁ : 0 < κ₁) (hΛ : 0 < Λ) (hη : 0 < η)
    (hη1 : η ≤ 1) (hK : 2 * K ≤ κ₁ * ν₀ * (Λ * (1 - η)))
    (hq : κ₁ * ν₀ * ((∫ y in (-1 : ℝ)..1, rollRest (2 * Real.pi / P₂) Λ R R₂ R₄ y ^ 2) / (4 * Λ * η)) ≤ 2 * q)
    (hrest : κ₁ * ((∫ y in (-1 : ℝ)..1, rollRest (2 * Real.pi / P₂) Λ R R₂ R₄ y ^ 2) / (4 * Λ * η)) * 4 ≤ 1 / 4)
    (hn : (∫ y in (-1 : ℝ)..1, (R y ^ 2 + (R₁ y / (2 * Real.pi / P₂)) ^ 2)) / 2 < n)
    (hC₂ : C₁ + (ν₁ - ν₀) / 2 * (∫ y in (-1 : ℝ)..1, hd y ^ 2) < C₂) (hH : ν₂ * (∫ y in (-1 : ℝ)..1, hd y ^ 2) < 8 * C₂)
    (hnum : κ₁ ^ 2 * n * (2 * C₂ / ℓ) < A ^ 2) : (couette P₁ P₂ 0).GloballyStable ν := by
  obtain rfl : B = fun y => (2 * Real.pi / P₂ * R y + R₂ y / (2 * Real.pi / P₂)) / 2 := funext fun y => (hBe y).symm
  have hν₀ := Rc.nonneg_ν
  have hν₂0 : 0 ≤ ν₂ := by linarith
  have hC₂0 : 0 ≤ C₂ := by
    have : 0 ≤ ν₂ * ∫ y in (-1 : ℝ)..1, hd y ^ 2 := mul_nonneg hν₂0 (intervalIntegral.integral_nonneg (by norm_num) fun y _ => sq_nonneg _)
    linarith
  obtain ⟨G, G₁, G₂, HG, hC, hA⟩ := shift_with_cut h₁ h₂ Sc hQh hh hν hℓ hC₂ hH hν₂0
  have cR := H.cont₀
  have cR₁ := H.cont₁
  have cR₂ := H.cont₂
  have cZ := cR₁.div_const (2 * Real.pi / P₂)
  have cZ₁ := cR₂.div_const (2 * Real.pi / P₂)
  have hβ0 : 0 < 2 * Real.pi / P₂ := by positivity
  set N₀ := ∫ y in (-1 : ℝ)..1, (R y ^ 2 + (R₁ y / (2 * Real.pi / P₂)) ^ 2) with hN₀
  set N₁ := ∫ y in (-1 : ℝ)..1, (R₁ y ^ 2 + (R₂ y / (2 * Real.pi / P₂)) ^ 2) with hN₁
  have n0 : 0 ≤ N₀ := intervalIntegral.integral_nonneg (by norm_num) fun y _ => by positivity
  have n1 : 0 ≤ N₁ := intervalIntegral.integral_nonneg (by norm_num) fun y _ => by positivity
  -- the constants
  obtain ⟨L, hL, hbound⟩ : ∃ L : ℝ, 0 ≤ L ∧ 8 * N₀ + 4 * N₁ + 4 * (2 * Real.pi / P₂) ^ 2 * N₀ ≤ L ^ 2 := by
    have h3 : 0 ≤ 8 * N₀ + 4 * N₁ + 4 * (2 * Real.pi / P₂) ^ 2 * N₀ := by positivity
    exact ⟨8 * N₀ + 4 * N₁ + 4 * (2 * Real.pi / P₂) ^ 2 * N₀ + 1, by linarith, by nlinarith⟩
  obtain ⟨g, hg, hg2⟩ : ∃ g : ℝ, 0 ≤ g ∧ 12 + 4 * (2 * Real.pi / P₂) ^ 2 ≤ g ^ 2 := by
    have h3 : 0 ≤ (2 * Real.pi / P₂) ^ 2 := sq_nonneg _
    exact ⟨12 + 4 * (2 * Real.pi / P₂) ^ 2, by linarith, by nlinarith⟩
  -- a small number
  obtain ⟨e, he, s1, s2, s3⟩ : ∃ e : ℝ, 0 < e ∧ (κ₁ * ν₀ + 2 * κ) * (g * e * (2 * L + g * e)) + 2 * A * e ^ 2 < (ν₁ - ν₀) / 4 ∧ κ₁ * (g * e * (2 * L + g * e)) < 1 / 4 ∧
      ((1 + e) * N₀ + (e ^ 2 + e)) / 2 < n := by
    have t1 : ∀ᶠ e : ℝ in 𝓝 0, (κ₁ * ν₀ + 2 * κ) * (g * e * (2 * L + g * e)) + 2 * A * e ^ 2 < (ν₁ - ν₀) / 4 := by
      refine (Continuous.tendsto (by fun_prop : Continuous fun e : ℝ => (κ₁ * ν₀ + 2 * κ) * (g * e * (2 * L + g * e)) + 2 * A * e ^ 2) 0).eventually_lt_const ?_
      norm_num; linarith
    have t2 : ∀ᶠ e : ℝ in 𝓝 0, κ₁ * (g * e * (2 * L + g * e)) < 1 / 4 := by
      refine (Continuous.tendsto (by fun_prop : Continuous fun e : ℝ => κ₁ * (g * e * (2 * L + g * e))) 0).eventually_lt_const ?_
      norm_num
    have t3 : ∀ᶠ e : ℝ in 𝓝 0, ((1 + e) * N₀ + (e ^ 2 + e)) / 2 < n := by
      refine (Continuous.tendsto (by fun_prop : Continuous fun e : ℝ => ((1 + e) * N₀ + (e ^ 2 + e)) / 2) 0).eventually_lt_const ?_
      norm_num; linarith
    have t := ((t1.and (t2.and t3)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)
    obtain ⟨e, ⟨a, b, c⟩, d⟩ := t.exists
    exact ⟨e, d, a, b, c⟩
  obtain ⟨S, S₁, S₂, HS, d0, d1, ηc, Kc, hηc, hηc4, hKc, hsmall, inside, bK⟩ := exists_cut_roll hQr hR H.d₁ H.d₂ cR₂ hβ (sq_pos_of_pos he)
  have cS := HS.smooth.continuous
  have cS₁ := HS.smooth₁.continuous
  have cS₂ := HS.smooth₂.continuous
  have cW := cS₁.div_const (2 * Real.pi / P₂)
  have cW₁ := cS₂.div_const (2 * Real.pi / P₂)
  have cB : Continuous fun y => (2 * Real.pi / P₂ * R y + R₂ y / (2 * Real.pi / P₂)) / 2 := ((continuous_const.mul cR).add cZ₁).div_const 2
  have cB' : Continuous fun y => (2 * Real.pi / P₂ * S y + S₂ y / (2 * Real.pi / P₂)) / 2 := ((continuous_const.mul cS).add cW₁).div_const 2
  have change_ : ∀ {u : Point → Vec}, IsTestField (.channel P₁ P₂) u → ∀ {c s : ℝ}, c ^ 2 + s ^ 2 = 1 →
      RollChange P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) R₁ (fun y => R₂ y / (2 * Real.pi / P₂)) S (fun y => S₁ y / (2 * Real.pi / P₂)) S₁ (fun y => S₂ y / (2 * Real.pi / P₂)) u c s
        (g * e * (2 * L + g * e)) := fun hu _ _ hcs =>
    rollChange h₁ h₂ hu cR cZ cR₁ cZ₁ cS cW cS₁ cW₁ hcs hL he.le hbound hg hg2 d0 d1
  refine couette_stable_of_fields h₁ h₂ (ν₀ := ν₀) (ν₁ := ν₁) (ν₂ := ν₂) (C₁ := C₂) (κ₁ := κ₁) (κ := 2 * κ) (A := A) (r := r) (δ := (ν₁ - ν₀) / 4) (n := n) hν₀ (by linarith)
    (by linarith) hν₁ hν₂ hE hℓ HG hA hC hC₂0 HS ?_ hκ₁ Rc.pos_A hr ?_ ?_ hnum
  · -- the norm of the roll
    have i1 := integral_sq_close cS cR he
    have i2 := integral_sq_close cW cZ he
    have hee : (1 + 1 / e) * e ^ 2 = e ^ 2 + e := by field_simp
    have hinv : 0 ≤ 1 + 1 / e := by positivity
    have j1 : ∫ y in (-1 : ℝ)..1, (S y ^ 2 + (S₁ y / (2 * Real.pi / P₂)) ^ 2) = (∫ y in (-1 : ℝ)..1, S y ^ 2) + ∫ y in (-1 : ℝ)..1, (S₁ y / (2 * Real.pi / P₂)) ^ 2 :=
      intervalIntegral.integral_add ((cS.pow 2).intervalIntegrable _ _) ((cW.pow 2).intervalIntegrable _ _)
    have j2 : N₀ = (∫ y in (-1 : ℝ)..1, R y ^ 2) + ∫ y in (-1 : ℝ)..1, (R₁ y / (2 * Real.pi / P₂)) ^ 2 :=
      intervalIntegral.integral_add ((cR.pow 2).intervalIntegrable _ _) ((cZ.pow 2).intervalIntegrable _ _)
    have j3 : ∫ y in (-1 : ℝ)..1, ((S y - R y) ^ 2 + (S₁ y / (2 * Real.pi / P₂) - R₁ y / (2 * Real.pi / P₂)) ^ 2) =
        (∫ y in (-1 : ℝ)..1, (S y - R y) ^ 2) + ∫ y in (-1 : ℝ)..1, (S₁ y / (2 * Real.pi / P₂) - R₁ y / (2 * Real.pi / P₂)) ^ 2 :=
      intervalIntegral.integral_add (((cS.sub cR).pow 2).intervalIntegrable _ _) (((cW.sub cZ).pow 2).intervalIntegrable _ _)
    rw [j3] at d0
    have j4 := mul_le_mul_of_nonneg_left d0 hinv
    rw [hee] at j4
    rw [j1]
    rw [j2] at s3
    linarith
  · -- the decrease
    intro u hu c s A' hcs a0 a1
    have ex := Rc.field_nonneg H h₁ h₂ hu hΛ hη hκ₁.le hK hq hcs a0 a1
    rw [mean_split_plain hu] at ex
    have D0 : 0 ≤ meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2 := meanBox_nonneg h₁ h₂ fun p => sq_nonneg _
    have ch := change_ hu hcs
    obtain ⟨t1, t2⟩ := abs_coupling_le h₁ h₂ hu hηc hηc4 hKc (cS₁.sub cR₁) (cB'.sub cB) inside bK
    have t1' := (congrArg abs (couplingC_sub hu cS₁ cB' cR₁ cB)).trans_le (t1.trans (mul_le_mul_of_nonneg_right hsmall D0))
    have t2' := (congrArg abs (couplingS_sub hu cS₁ cB' cR₁ cB)).trans_le (t2.trans (mul_le_mul_of_nonneg_right hsmall D0))
    exact cut_arith D0 (mul_nonneg hκ₁.le hν₀) (by linarith) a0 a1 hcs (sq_nonneg e) (by linarith) ch.xy ch.zz t1' t2' s1.le
  · -- the gradient term is small
    intro u hu c s hcs
    have D0 : 0 ≤ meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2 := meanBox_nonneg h₁ h₂ fun p => sq_nonneg _
    have ch := change_ hu hcs
    have pg := H.product_ge h₁ h₂ hu hcs hΛ hη
    have i1 := (integral_coefV_sq_le h₁ h₂ hu hcs).trans (mean_sq_le h₁ h₂ hu)
    have hI : 0 ≤ (∫ y in (-1 : ℝ)..1, rollRest (2 * Real.pi / P₂) Λ R R₂ R₄ y ^ 2) / (4 * Λ * η) :=
      div_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun y _ => sq_nonneg _) (by positivity)
    have i2 := mul_le_mul_of_nonneg_left i1 hI
    have i3 : 0 ≤ Λ * (1 - η) * (c * projC P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u + s * projS P₁ P₂ R (fun y => R₁ y / (2 * Real.pi / P₂)) u) ^ 2 :=
      mul_nonneg (mul_nonneg hΛ.le (by linarith)) (sq_nonneg _)
    have i4 := mul_le_mul_of_nonneg_left ((sub_le_sub_right i3 _).trans pg) hκ₁.le
    have i5 := mul_le_mul_of_nonneg_left i2 hκ₁.le
    have i6 := mul_le_mul_of_nonneg_right hrest D0
    have i7 := mul_le_mul_of_nonneg_left (abs_le.1 ch.xy).2 hκ₁.le
    have i8 := mul_le_mul_of_nonneg_right s2.le D0
    linarith

end ShearStability.Cert
