-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Cut
public import ShearStability.Numbers.FlowFrame

/-!
# From the certificates of one box to global stability

The certificates hold for the exact profiles at a viscosity `ν₀` slightly below `ν₁`. The difference `ν₁ - ν₀` pays for the cut-off near the walls.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Interval ContDiff

namespace ShearStability.Cert

variable {P₁ P₂ : ℝ} {u : Point → Vec}

/-! ## Differences of the terms -/

theorem projC_sub (k1 : Continuous fun p => u p 1) (k2 : Continuous fun p => u p 2) {P Z P' Z' : ℝ → ℝ} (hP : Continuous P) (hZ : Continuous Z) (hP' : Continuous P')
    (hZ' : Continuous Z') : projC P₁ P₂ P Z u - projC P₁ P₂ P' Z' u = projC P₁ P₂ (fun y => P y - P' y) (fun y => Z y - Z' y) u := by
  rw [projC, projC, ← meanBox_sub (continuous_waveC hP hZ k1 k2 _) (continuous_waveC hP' hZ' k1 k2 _), projC]
  exact congrArg _ (funext fun p => by ring)

theorem projS_sub (k1 : Continuous fun p => u p 1) (k2 : Continuous fun p => u p 2) {P Z P' Z' : ℝ → ℝ} (hP : Continuous P) (hZ : Continuous Z) (hP' : Continuous P')
    (hZ' : Continuous Z') : projS P₁ P₂ P Z u - projS P₁ P₂ P' Z' u = projS P₁ P₂ (fun y => P y - P' y) (fun y => Z y - Z' y) u := by
  rw [projS, projS, ← meanBox_sub (continuous_waveS hP hZ k1 k2 _) (continuous_waveS hP' hZ' k1 k2 _), projS]
  exact congrArg _ (funext fun p => by ring)

theorem couplingC_sub (hu : IsTestField (.channel P₁ P₂) u) {T B T' B' : ℝ → ℝ} (hT : Continuous T) (hB : Continuous B) (hT' : Continuous T') (hB' : Continuous B') :
    couplingC P₁ P₂ T B u - couplingC P₁ P₂ T' B' u = couplingC P₁ P₂ (fun y => T y - T' y) (fun y => B y - B' y) u := by
  have k1 := continuous_cpt hu 1
  have k2 := continuous_cpt hu 2
  have b2 : Continuous fun y => 2 * B y := continuous_const.mul hB
  have b2' : Continuous fun y => 2 * B' y := continuous_const.mul hB'
  have h := meanBox_sub (P₁ := P₁) (P₂ := P₂) (continuous_waveC hT b2 ((k1.pow 2).sub (k2.pow 2)) (k1.mul k2) (2 * Real.pi / P₂))
    (continuous_waveC hT' b2' ((k1.pow 2).sub (k2.pow 2)) (k1.mul k2) (2 * Real.pi / P₂))
  refine h.symm.trans (congrArg _ (funext fun p => ?_))
  simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
  ring

theorem couplingS_sub (hu : IsTestField (.channel P₁ P₂) u) {T B T' B' : ℝ → ℝ} (hT : Continuous T) (hB : Continuous B) (hT' : Continuous T') (hB' : Continuous B') :
    couplingS P₁ P₂ T B u - couplingS P₁ P₂ T' B' u = couplingS P₁ P₂ (fun y => T y - T' y) (fun y => B y - B' y) u := by
  have k1 := continuous_cpt hu 1
  have k2 := continuous_cpt hu 2
  have b2 : Continuous fun y => 2 * B y := continuous_const.mul hB
  have b2' : Continuous fun y => 2 * B' y := continuous_const.mul hB'
  have h := meanBox_sub (P₁ := P₁) (P₂ := P₂) (continuous_waveS hT b2 ((k1.pow 2).sub (k2.pow 2)) (k1.mul k2) (2 * Real.pi / P₂))
    (continuous_waveS hT' b2' ((k1.pow 2).sub (k2.pow 2)) (k1.mul k2) (2 * Real.pi / P₂))
  refine h.symm.trans (congrArg _ (funext fun p => ?_))
  simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
  ring

/-! ## Bounds of the terms by the dissipation -/

/-- The four linear terms of the roll, combined with a phase, are bounded by the root of the dissipation. `N₀` and `N₁` are the squares of the profile and of its derivative. -/
structure RollBound (P₁ P₂ : ℝ) (V Z V₁ Z₁ : ℝ → ℝ) (u : Point → Vec) (c s b : ℝ) : Prop where
  x : (c * projC P₁ P₂ V Z u + s * projS P₁ P₂ V Z u) ^ 2 ≤ b * meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2
  z : (s * projC P₁ P₂ V Z u - c * projS P₁ P₂ V Z u) ^ 2 ≤ b * meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2
  y : (c * gradC P₁ P₂ V Z V₁ Z₁ u + s * gradS P₁ P₂ V Z V₁ Z₁ u) ^ 2 ≤ b * meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2

private theorem phase_sq (c s x y : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (c * x + s * y) ^ 2 ≤ x ^ 2 + y ^ 2 := by
  have : x ^ 2 + y ^ 2 - (c * x + s * y) ^ 2 = (s * x - c * y) ^ 2 := by linear_combination (-(x ^ 2) - y ^ 2) * h
  nlinarith [sq_nonneg (s * x - c * y)]

theorem rollBound (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) {V Z V₁ Z₁ : ℝ → ℝ} (hV : Continuous V) (hZ : Continuous Z) (hV₁ : Continuous V₁)
    (hZ₁ : Continuous Z₁) {c s N₀ N₁ b : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hN₀ : ∫ y in (-1 : ℝ)..1, (V y ^ 2 + Z y ^ 2) ≤ N₀) (hN₁ : ∫ y in (-1 : ℝ)..1, (V₁ y ^ 2 + Z₁ y ^ 2) ≤ N₁)
    (hb : 8 * N₀ + 4 * N₁ + 4 * (2 * Real.pi / P₂) ^ 2 * N₀ ≤ b) : RollBound P₁ P₂ V Z V₁ Z₁ u c s b := by
  have k1 := continuous_cpt hu 1
  have k2 := continuous_cpt hu 2
  set D := meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2 with hD
  have D0 : 0 ≤ D := meanBox_nonneg h₁ h₂ fun p => sq_nonneg _
  have I0 : 0 ≤ ∫ y in (-1 : ℝ)..1, (V y ^ 2 + Z y ^ 2) := intervalIntegral.integral_nonneg (by norm_num) fun y _ => by positivity
  have I1 : 0 ≤ ∫ y in (-1 : ℝ)..1, (V₁ y ^ 2 + Z₁ y ^ 2) := intervalIntegral.integral_nonneg (by norm_num) fun y _ => by positivity
  have n0 := I0.trans hN₀
  have n1 := I1.trans hN₁
  have cr := (mean_cross_le h₁ h₂ hu).trans (mean_sq_le h₁ h₂ hu)
  have g1 := mean_grad_cross_le h₁ h₂ hu 1
  have g2 := mean_grad_cross_le h₁ h₂ hu 2
  have general : ∀ {X I N m M : ℝ}, X ^ 2 ≤ I * m → 0 ≤ I → I ≤ N → m ≤ M → 0 ≤ M → X ^ 2 ≤ N * M := fun h hI hN hm hM =>
    h.trans ((mul_le_mul_of_nonneg_left hm hI).trans (mul_le_mul_of_nonneg_right hN hM))
  have a1 := general (projC_sq_le h₁ h₂ hV hZ k1 k2) I0 hN₀ cr (by positivity)
  have a2 := general (projS_sq_le h₁ h₂ hV hZ k1 k2) I0 hN₀ cr (by positivity)
  have b1 := general (projC_sq_le h₁ h₂ hV₁ hZ₁ (continuous_dField hu 1 1) (continuous_dField hu 1 2)) I1 hN₁ g1 D0
  have b2 := general (projS_sq_le h₁ h₂ hV₁ hZ₁ (continuous_dField hu 1 1) (continuous_dField hu 1 2)) I1 hN₁ g1 D0
  have b3 := general (projC_sq_le h₁ h₂ hV hZ (continuous_dField hu 2 1) (continuous_dField hu 2 2)) I0 hN₀ g2 D0
  have b4 := general (projS_sq_le h₁ h₂ hV hZ (continuous_dField hu 2 1) (continuous_dField hu 2 2)) I0 hN₀ g2 D0
  have hb' := mul_le_mul_of_nonneg_right hb D0
  have q0 : 0 ≤ N₀ * D := mul_nonneg n0 D0
  have q1 : 0 ≤ N₁ * D := mul_nonneg n1 D0
  have qβ : 0 ≤ (2 * Real.pi / P₂) ^ 2 * (N₀ * D) := mul_nonneg (sq_nonneg _) q0
  refine ⟨?_, ?_, ?_⟩
  · refine (phase_sq c s _ _ hcs).trans ?_
    nlinarith
  · have := phase_sq s (-c) (projC P₁ P₂ V Z u) (projS P₁ P₂ V Z u) (by linarith)
    refine le_trans (le_of_eq (by ring)) (this.trans ?_)
    nlinarith
  · refine (phase_sq c s _ _ hcs).trans ?_
    have c1 : gradC P₁ P₂ V Z V₁ Z₁ u ^ 2 ≤ 2 * (N₁ * D) + 2 * ((2 * Real.pi / P₂) ^ 2 * (N₀ * D)) := by
      rw [gradC]
      have := mul_le_mul_of_nonneg_left b4 (sq_nonneg (2 * Real.pi / P₂))
      nlinarith [sq_nonneg (projC P₁ P₂ V₁ Z₁ (dField 1 u) + 2 * Real.pi / P₂ * projS P₁ P₂ V Z (dField 2 u))]
    have c2 : gradS P₁ P₂ V Z V₁ Z₁ u ^ 2 ≤ 2 * (N₁ * D) + 2 * ((2 * Real.pi / P₂) ^ 2 * (N₀ * D)) := by
      rw [gradS]
      have := mul_le_mul_of_nonneg_left b3 (sq_nonneg (2 * Real.pi / P₂))
      nlinarith [sq_nonneg (projS P₁ P₂ V₁ Z₁ (dField 1 u) - 2 * Real.pi / P₂ * projC P₁ P₂ V Z (dField 2 u))]
    nlinarith

/-- Products change little if the factors change little. -/
theorem product_change {x x' y y' L e D : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) (he : 0 ≤ e) (hx : x ^ 2 ≤ L ^ 2 * D) (hy : y ^ 2 ≤ L ^ 2 * D) (dx : (x - x') ^ 2 ≤ e ^ 2 * D)
    (dy : (y - y') ^ 2 ≤ e ^ 2 * D) : |x * y - x' * y'| ≤ e * (2 * L + e) * D := by
  have hd := Real.sqrt_nonneg D
  have hd2 := Real.sq_sqrt hD
  set d := √D
  have bound : ∀ {t M : ℝ}, 0 ≤ M → t ^ 2 ≤ M ^ 2 * D → |t| ≤ M * d := fun {t M} hM h => by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hM hd)
    rw [mul_pow, hd2]
    exact h
  have a1 := bound hL hx
  have a2 := bound hL hy
  have a3 := bound he dx
  have a4 := bound he dy
  have e1 : x * y - x' * y' = (x - x') * y + x * (y - y') - (x - x') * (y - y') := by ring
  have m1 : |(x - x') * y| ≤ e * d * (L * d) := by rw [abs_mul]; exact mul_le_mul a3 a2 (abs_nonneg _) (by positivity)
  have m2 : |x * (y - y')| ≤ L * d * (e * d) := by rw [abs_mul]; exact mul_le_mul a1 a4 (abs_nonneg _) (by positivity)
  have m3 : |(x - x') * (y - y')| ≤ e * d * (e * d) := by rw [abs_mul]; exact mul_le_mul a3 a4 (abs_nonneg _) (by positivity)
  rw [e1]
  have t1 := abs_sub ((x - x') * y + x * (y - y')) ((x - x') * (y - y'))
  have t2 := abs_add_le ((x - x') * y) (x * (y - y'))
  have : e * (2 * L + e) * D = e * d * (L * d) + L * d * (e * d) + e * d * (e * d) := by rw [← hd2]; ring
  linarith

/-- The changes of the terms with the roll. -/
structure RollChange (P₁ P₂ : ℝ) (V Z V₁ Z₁ V' Z' V₁' Z₁' : ℝ → ℝ) (u : Point → Vec) (c s b : ℝ) : Prop where
  xy : |(c * projC P₁ P₂ V Z u + s * projS P₁ P₂ V Z u) * (c * gradC P₁ P₂ V Z V₁ Z₁ u + s * gradS P₁ P₂ V Z V₁ Z₁ u) -
    (c * projC P₁ P₂ V' Z' u + s * projS P₁ P₂ V' Z' u) * (c * gradC P₁ P₂ V' Z' V₁' Z₁' u + s * gradS P₁ P₂ V' Z' V₁' Z₁' u)| ≤ b * meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2
  zz : |(s * projC P₁ P₂ V Z u - c * projS P₁ P₂ V Z u) ^ 2 - (s * projC P₁ P₂ V' Z' u - c * projS P₁ P₂ V' Z' u) ^ 2| ≤ b * meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2

theorem rollChange (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) {V Z V₁ Z₁ V' Z' V₁' Z₁' : ℝ → ℝ} (hV : Continuous V) (hZ : Continuous Z) (hV₁ : Continuous V₁)
    (hZ₁ : Continuous Z₁) (hV' : Continuous V') (hZ' : Continuous Z') (hV₁' : Continuous V₁') (hZ₁' : Continuous Z₁') {c s L q e : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hL : 0 ≤ L) (he : 0 ≤ e)
    (hbound : 8 * (∫ y in (-1 : ℝ)..1, (V y ^ 2 + Z y ^ 2)) + 4 * (∫ y in (-1 : ℝ)..1, (V₁ y ^ 2 + Z₁ y ^ 2)) + 4 * (2 * Real.pi / P₂) ^ 2 * (∫ y in (-1 : ℝ)..1, (V y ^ 2 + Z y ^ 2)) ≤ L ^ 2)
    (hq : 0 ≤ q) (hq2 : 12 + 4 * (2 * Real.pi / P₂) ^ 2 ≤ q ^ 2) (d0 : ∫ y in (-1 : ℝ)..1, ((V' y - V y) ^ 2 + (Z' y - Z y) ^ 2) ≤ e ^ 2)
    (d1 : ∫ y in (-1 : ℝ)..1, ((V₁' y - V₁ y) ^ 2 + (Z₁' y - Z₁ y) ^ 2) ≤ e ^ 2) :
    RollChange P₁ P₂ V Z V₁ Z₁ V' Z' V₁' Z₁' u c s (q * e * (2 * L + q * e)) := by
  have k1 := continuous_cpt hu 1
  have k2 := continuous_cpt hu 2
  have D0 : 0 ≤ meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2 := meanBox_nonneg h₁ h₂ fun p => sq_nonneg _
  have B := rollBound h₁ h₂ hu hV hZ hV₁ hZ₁ hcs le_rfl le_rfl hbound
  have B' := rollBound h₁ h₂ hu (hV'.sub hV) (hZ'.sub hZ) (hV₁'.sub hV₁) (hZ₁'.sub hZ₁) hcs d0 d1 (b := (q * e) ^ 2) (by rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right hq2 (sq_nonneg e)])
  have p1 := projC_sub (P₁ := P₁) (P₂ := P₂) k1 k2 hV' hZ' hV hZ
  have p2 := projS_sub (P₁ := P₁) (P₂ := P₂) k1 k2 hV' hZ' hV hZ
  have g1 := projC_sub (P₁ := P₁) (P₂ := P₂) (continuous_dField hu 1 1) (continuous_dField hu 1 2) hV₁' hZ₁' hV₁ hZ₁
  have g2 := projS_sub (P₁ := P₁) (P₂ := P₂) (continuous_dField hu 1 1) (continuous_dField hu 1 2) hV₁' hZ₁' hV₁ hZ₁
  have g3 := projC_sub (P₁ := P₁) (P₂ := P₂) (continuous_dField hu 2 1) (continuous_dField hu 2 2) hV' hZ' hV hZ
  have g4 := projS_sub (P₁ := P₁) (P₂ := P₂) (continuous_dField hu 2 1) (continuous_dField hu 2 2) hV' hZ' hV hZ
  have bx : (c * projC P₁ P₂ (fun y => V' y - V y) (fun y => Z' y - Z y) u + s * projS P₁ P₂ (fun y => V' y - V y) (fun y => Z' y - Z y) u) ^ 2 ≤ _ := B'.x
  have bz : (s * projC P₁ P₂ (fun y => V' y - V y) (fun y => Z' y - Z y) u - c * projS P₁ P₂ (fun y => V' y - V y) (fun y => Z' y - Z y) u) ^ 2 ≤ _ := B'.z
  have bY : (c * (projC P₁ P₂ (fun y => V₁' y - V₁ y) (fun y => Z₁' y - Z₁ y) (dField 1 u) - 2 * Real.pi / P₂ * projS P₁ P₂ (fun y => V' y - V y) (fun y => Z' y - Z y) (dField 2 u)) +
      s * (projS P₁ P₂ (fun y => V₁' y - V₁ y) (fun y => Z₁' y - Z₁ y) (dField 1 u) + 2 * Real.pi / P₂ * projC P₁ P₂ (fun y => V' y - V y) (fun y => Z' y - Z y) (dField 2 u))) ^ 2 ≤ _ := B'.y
  rw [← p1, ← p2] at bx bz
  rw [← g1, ← g2, ← g3, ← g4] at bY
  refine ⟨product_change D0 hL (mul_nonneg hq he) B.x B.y ?_ ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) bx; ring
  · refine le_trans (le_of_eq ?_) bY; rw [gradC, gradS, gradC, gradS]; ring
  · rw [pow_two (s * projC P₁ P₂ V Z u - c * projS P₁ P₂ V Z u), pow_two (s * projC P₁ P₂ V' Z' u - c * projS P₁ P₂ V' Z' u)]
    have : (s * projC P₁ P₂ V Z u - c * projS P₁ P₂ V Z u - (s * projC P₁ P₂ V' Z' u - c * projS P₁ P₂ V' Z' u)) ^ 2 ≤ (q * e) ^ 2 * meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2 := by
      refine le_trans (le_of_eq ?_) bz; ring
    exact product_change D0 hL (mul_nonneg hq he) B.z B.z this this

/-! ## Small facts -/

theorem integral_sq_close {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {e : ℝ} (he : 0 < e) :
    ∫ y in (-1 : ℝ)..1, f y ^ 2 ≤ (1 + e) * (∫ y in (-1 : ℝ)..1, g y ^ 2) + (1 + 1 / e) * ∫ y in (-1 : ℝ)..1, (f y - g y) ^ 2 := by
  have c1 : Continuous fun y => (1 + e) * g y ^ 2 := by fun_prop
  have c2 : Continuous fun y => (1 + 1 / e) * (f y - g y) ^ 2 := by fun_prop
  have c3 : Continuous fun y => (1 + e) * g y ^ 2 + (1 + 1 / e) * (f y - g y) ^ 2 := c1.add c2
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on (by norm_num) ((hf.pow 2).intervalIntegrable _ _) (c3.intervalIntegrable _ _) fun y _ => ?_
  have h : (1 + e) * g y ^ 2 + (1 + 1 / e) * (f y - g y) ^ 2 - f y ^ 2 = (e * g y - (f y - g y)) ^ 2 / e := by field_simp; ring
  have h2 : 0 ≤ (e * g y - (f y - g y)) ^ 2 / e := by positivity
  linarith

/-- A mean value with a weight in the height. -/
theorem abs_weight_le (h₁ : 0 < P₁) (h₂ : 0 < P₂) {a : ℝ → ℝ} (ha : Continuous a) {g : Point → ℝ} (hg : Continuous g) {t : ℝ} (ht : 0 < t) :
    |meanBox P₁ P₂ fun p => a p.2.1 * g p| ≤ t * (meanBox P₁ P₂ fun p => g p ^ 2) + (∫ y in (-1 : ℝ)..1, a y ^ 2) / (4 * t) := by
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have c1 : Continuous fun p : Point => t * g p ^ 2 := continuous_const.mul (hg.pow 2)
  have c2 : Continuous fun p : Point => 1 / (4 * t) * a p.2.1 ^ 2 := continuous_const.mul ((ha.comp hy).pow 2)
  have c3 : Continuous fun p : Point => t * g p ^ 2 + 1 / (4 * t) * a p.2.1 ^ 2 := c1.add c2
  refine (abs_meanBox_le h₁ h₂ ((ha.comp hy).mul hg) c3 fun p _ => ?_).trans (le_of_eq ?_)
  · change |a p.2.1 * g p| ≤ _
    have e1 : t * g p ^ 2 + 1 / (4 * t) * a p.2.1 ^ 2 - a p.2.1 * g p = (2 * t * g p - a p.2.1) ^ 2 / (4 * t) := by field_simp; ring
    have e2 : t * g p ^ 2 + 1 / (4 * t) * a p.2.1 ^ 2 + a p.2.1 * g p = (2 * t * g p + a p.2.1) ^ 2 / (4 * t) := by field_simp; ring
    have p1 : 0 ≤ (2 * t * g p - a p.2.1) ^ 2 / (4 * t) := by positivity
    have p2 : 0 ≤ (2 * t * g p + a p.2.1) ^ 2 / (4 * t) := by positivity
    rw [abs_le]
    constructor <;> linarith
  · rw [meanBox_add c1 c2, meanBox_const_mul, meanBox_const_mul, meanBox_height h₁ h₂ (w := fun y => a y ^ 2) (ha.pow 2)]
    ring

theorem mean_component_sq_le (h₁ : 0 < P₁) (h₂ : 0 < P₂) (hu : IsTestField (.channel P₁ P₂) u) :
    (meanBox P₁ P₂ fun p => u p 0 ^ 2) ≤ 4 * (meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2) ∧ (meanBox P₁ P₂ fun p => gradient u p (1, 0) ^ 2) ≤ meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2 := by
  constructor
  · refine (meanBox_mono h₁ h₂ ((continuous_cpt hu 0).pow 2) ((continuous_field hu).norm.pow 2) fun p _ => ?_).trans (mean_sq_le h₁ h₂ hu)
    change u p 0 ^ 2 ≤ ‖u p‖ ^ 2
    rw [norm_sq_field]; nlinarith [sq_nonneg (u p 1), sq_nonneg (u p 2)]
  · refine meanBox_mono h₁ h₂ ((continuous_grad_cpt hu 1 0).pow 2) (continuous_norm_grad hu) fun p _ => ?_
    change gradient u p (1, 0) ^ 2 ≤ ‖gradient u p‖ ^ 2
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun ji => gradient u p ji ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ (1, 0))

theorem mean_split_plain (hu : IsTestField (.channel P₁ P₂) u) (ν r : ℝ) :
    (meanBox P₁ P₂ fun p => ν * ‖gradient u p‖ ^ 2 + u p 0 * u p 1 - r * ‖u p‖ ^ 2) =
      ν * (meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2) + (meanBox P₁ P₂ fun p => u p 0 * u p 1) - r * meanBox P₁ P₂ fun p => ‖u p‖ ^ 2 := by
  have q1 : Continuous fun p => ν * ‖gradient u p‖ ^ 2 := continuous_const.mul (continuous_norm_grad hu)
  have q2 : Continuous fun p => u p 0 * u p 1 := (continuous_cpt hu 0).mul (continuous_cpt hu 1)
  have q3 : Continuous fun p => r * ‖u p‖ ^ 2 := continuous_const.mul ((continuous_field hu).norm.pow 2)
  have q4 : Continuous fun p => ν * ‖gradient u p‖ ^ 2 + u p 0 * u p 1 := q1.add q2
  rw [meanBox_sub q4 q3, meanBox_add q1 q2, meanBox_const_mul, meanBox_const_mul]

/-! ## The shift with a cut-off -/

/-- The trap for the shift with a cut-off, at the viscosity `ν₁ > ν₀`. -/
theorem shift_with_cut (h₁' : 0 < P₁) (h₂' : 0 < P₂) {ν₀ ν₁ ν₂ ℓ C₁ C₂ : ℝ} {h h₁ Q : ℝ → ℝ} (C : ShiftCert (2 * Real.pi / P₁) (2 * Real.pi / P₂) ν₀ ℓ C₁ h h₁)
    (hQ : ContDiff ℝ ∞ Q) (hh : ∀ y, h y = (1 - y ^ 2) * Q y) (hν : ν₀ < ν₁) (hℓ : 0 < ℓ)
    (hC₂ : C₁ + (ν₁ - ν₀) / 2 * (∫ y in (-1 : ℝ)..1, h₁ y ^ 2) < C₂) (hH : ν₂ * (∫ y in (-1 : ℝ)..1, h₁ y ^ 2) < 8 * C₂) (hν₂ : 0 ≤ ν₂) :
    ∃ G G₁ G₂ : ℝ → ℝ, Profile G G₁ G₂ ∧ ν₂ * (∫ y in (-1 : ℝ)..1, G₁ y ^ 2) ≤ 8 * C₂ ∧
      ∀ u, IsTestField (.channel P₁ P₂) u → -C₂ ≤ (meanBox P₁ P₂ fun p => ν₁ * ‖gradient u p‖ ^ 2 + (1 - G₁ p.2.1) * (u p 0 * u p 1) - ℓ / 2 * ‖u p‖ ^ 2) +
        ν₁ * (meanBox P₁ P₂ fun p => G₁ p.2.1 * gradient u p (1, 0)) - ℓ / 2 * (2 * (meanBox P₁ P₂ fun p => G p.2.1 * u p 0) + ∫ y in (-1 : ℝ)..1, G y ^ 2) := by
  have ch : Continuous h := continuous_iff_continuousAt.2 fun y => (C.der y).continuousAt
  have ch₁ := C.cont
  have hν₁ : 0 < ν₁ := lt_of_le_of_lt C.nonneg_ν hν
  have hτ : 0 < ν₁ - ν₀ := by linarith
  set H₁ := ∫ y in (-1 : ℝ)..1, h₁ y ^ 2 with hH₁
  set H₀ := ∫ y in (-1 : ℝ)..1, h y ^ 2 with hH₀
  -- a small number
  obtain ⟨e, he, s1, s2, s3⟩ : ∃ e : ℝ, 0 < e ∧ e ^ 2 < (ν₁ - ν₀) / 4 ∧
      C₁ + (ν₁ - ν₀) / 2 * H₁ + 2 * ν₁ ^ 2 / (ν₁ - ν₀) * e ^ 2 + 8 * ℓ ^ 2 / (ν₁ - ν₀) * e ^ 2 + ℓ / 2 * (e * H₀ + e ^ 2 + e) < C₂ ∧ ν₂ * ((1 + e) * H₁ + (e ^ 2 + e)) < 8 * C₂ := by
    have t1 : ∀ᶠ e : ℝ in 𝓝 0, e ^ 2 < (ν₁ - ν₀) / 4 := by
      refine (Continuous.tendsto (by fun_prop : Continuous fun e : ℝ => e ^ 2) 0).eventually_lt_const ?_
      norm_num; linarith
    have t2 : ∀ᶠ e : ℝ in 𝓝 0, C₁ + (ν₁ - ν₀) / 2 * H₁ + 2 * ν₁ ^ 2 / (ν₁ - ν₀) * e ^ 2 + 8 * ℓ ^ 2 / (ν₁ - ν₀) * e ^ 2 + ℓ / 2 * (e * H₀ + e ^ 2 + e) < C₂ := by
      refine (Continuous.tendsto (by fun_prop : Continuous fun e : ℝ => C₁ + (ν₁ - ν₀) / 2 * H₁ + 2 * ν₁ ^ 2 / (ν₁ - ν₀) * e ^ 2 + 8 * ℓ ^ 2 / (ν₁ - ν₀) * e ^ 2 +
        ℓ / 2 * (e * H₀ + e ^ 2 + e)) 0).eventually_lt_const ?_
      norm_num; linarith
    have t3 : ∀ᶠ e : ℝ in 𝓝 0, ν₂ * ((1 + e) * H₁ + (e ^ 2 + e)) < 8 * C₂ := by
      refine (Continuous.tendsto (by fun_prop : Continuous fun e : ℝ => ν₂ * ((1 + e) * H₁ + (e ^ 2 + e))) 0).eventually_lt_const ?_
      norm_num; linarith
    have t := ((t1.and (t2.and t3)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)
    obtain ⟨e, ⟨a, b, c⟩, d⟩ := t.exists
    exact ⟨e, d, a, b, c⟩
  obtain ⟨G, G₁, G₂, HG, d0, d1, η, K, hη, hη4, hK, hsmall, z, bK⟩ := exists_cut_shift hQ hh C.der ch₁ (sq_pos_of_pos he)
  have cG := HG.smooth.continuous
  have cG₁ := HG.smooth₁.continuous
  have hee : (1 + 1 / e) * e ^ 2 = e ^ 2 + e := by field_simp
  have hinv : 0 ≤ 1 + 1 / e := by positivity
  have n1 := (integral_sq_close cG₁ ch₁ he).trans (add_le_add_right (mul_le_mul_of_nonneg_left d1 hinv) _)
  have n0 := (integral_sq_close cG ch he).trans (add_le_add_right (mul_le_mul_of_nonneg_left d0 hinv) _)
  rw [hee] at n1 n0
  refine ⟨G, G₁, G₂, HG, (mul_le_mul_of_nonneg_left n1 hν₂).trans s3.le, fun u hu => ?_⟩
  have exact_ := C.field_ge h₁' h₂' hu
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have k01 : Continuous fun p => u p 0 * u p 1 := (continuous_cpt hu 0).mul (continuous_cpt hu 1)
  have kg := continuous_grad_cpt hu 1 0
  have ku := continuous_cpt hu 0
  rw [mean_split hu ch₁] at exact_
  rw [mean_split hu cG₁]
  set D := meanBox P₁ P₂ fun p => ‖gradient u p‖ ^ 2 with hD
  have D0 : 0 ≤ D := meanBox_nonneg h₁' h₂' fun p => sq_nonneg _
  obtain ⟨mu, mg⟩ := mean_component_sq_le h₁' h₂' hu
  rw [← hD] at mu mg
  -- the quadratic term
  have cd : Continuous fun y => G₁ y - h₁ y := cG₁.sub ch₁
  have q1 : |(meanBox P₁ P₂ fun p => G₁ p.2.1 * (u p 0 * u p 1)) - meanBox P₁ P₂ fun p => h₁ p.2.1 * (u p 0 * u p 1)| ≤ e ^ 2 * D := by
    have k1 : Continuous fun p : Point => G₁ p.2.1 * (u p 0 * u p 1) := (cG₁.comp hy).mul k01
    have k2 : Continuous fun p : Point => h₁ p.2.1 * (u p 0 * u p 1) := (ch₁.comp hy).mul k01
    rw [← meanBox_sub k1 k2]
    have k3 : Continuous fun p : Point => |G₁ p.2.1 - h₁ p.2.1| * ‖u p‖ ^ 2 := (cd.comp hy).abs.mul ((continuous_field hu).norm.pow 2)
    refine (abs_meanBox_le h₁' h₂' (k1.sub k2) k3 fun p _ => ?_).trans ((layer_le h₁' h₂' hu hη hη4 hK z bK).trans (mul_le_mul_of_nonneg_right hsmall D0))
    change |G₁ p.2.1 * (u p 0 * u p 1) - h₁ p.2.1 * (u p 0 * u p 1)| ≤ _
    rw [← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [norm_sq_field, abs_le]
    constructor <;> nlinarith [sq_nonneg (u p 0 + u p 1), sq_nonneg (u p 0 - u p 1), sq_nonneg (u p 2), sq_nonneg (u p 0), sq_nonneg (u p 1)]
  -- the linear terms
  have q2 : |(meanBox P₁ P₂ fun p => G₁ p.2.1 * gradient u p (1, 0)) - meanBox P₁ P₂ fun p => h₁ p.2.1 * gradient u p (1, 0)| ≤
      (ν₁ - ν₀) / (8 * ν₁) * D + e ^ 2 / (4 * ((ν₁ - ν₀) / (8 * ν₁))) := by
    have k1 : Continuous fun p : Point => G₁ p.2.1 * gradient u p (1, 0) := (cG₁.comp hy).mul kg
    have k2 : Continuous fun p : Point => h₁ p.2.1 * gradient u p (1, 0) := (ch₁.comp hy).mul kg
    rw [← meanBox_sub k1 k2]
    have ht : 0 < (ν₁ - ν₀) / (8 * ν₁) := by positivity
    have e1 : (fun p : Point => G₁ p.2.1 * gradient u p (1, 0) - h₁ p.2.1 * gradient u p (1, 0)) = fun p => (fun y => G₁ y - h₁ y) p.2.1 * gradient u p (1, 0) := funext fun p => by ring
    rw [e1]
    exact (abs_weight_le h₁' h₂' cd kg ht).trans (add_le_add (mul_le_mul_of_nonneg_left mg ht.le) (div_le_div_of_nonneg_right d1 (by positivity)))
  have q3 : |(meanBox P₁ P₂ fun p => G p.2.1 * u p 0) - meanBox P₁ P₂ fun p => h p.2.1 * u p 0| ≤ (ν₁ - ν₀) / (32 * ℓ) * (4 * D) + e ^ 2 / (4 * ((ν₁ - ν₀) / (32 * ℓ))) := by
    have k1 : Continuous fun p : Point => G p.2.1 * u p 0 := (cG.comp hy).mul ku
    have k2 : Continuous fun p : Point => h p.2.1 * u p 0 := (ch.comp hy).mul ku
    rw [← meanBox_sub k1 k2]
    have ht : 0 < (ν₁ - ν₀) / (32 * ℓ) := by positivity
    have e1 : (fun p : Point => G p.2.1 * u p 0 - h p.2.1 * u p 0) = fun p => (fun y => G y - h y) p.2.1 * u p 0 := funext fun p => by ring
    rw [e1]
    exact (abs_weight_le h₁' h₂' (cG.sub ch) ku ht).trans (add_le_add (mul_le_mul_of_nonneg_left mu ht.le) (div_le_div_of_nonneg_right d0 (by positivity)))
  have q4 := (abs_weight_le h₁' h₂' ch₁ kg (t := 1 / 2) (by norm_num)).trans (add_le_add_left (mul_le_mul_of_nonneg_left mg (by norm_num)) _)
  rw [← hH₁] at q4
  have r1 := (abs_le.1 q1).2
  have r2 := mul_le_mul_of_nonneg_left (abs_le.1 q2).1 hν₁.le
  have r3 := mul_le_mul_of_nonneg_left (abs_le.1 q3).2 hℓ.le
  have r4 := mul_le_mul_of_nonneg_left (abs_le.1 q4).1 hτ.le
  have r5 := mul_le_mul_of_nonneg_left n0 (by positivity : 0 ≤ ℓ / 2)
  have r6 := mul_le_mul_of_nonneg_right s1.le D0
  have f1 : ν₁ * ((ν₁ - ν₀) / (8 * ν₁) * D + e ^ 2 / (4 * ((ν₁ - ν₀) / (8 * ν₁)))) = (ν₁ - ν₀) / 8 * D + 2 * ν₁ ^ 2 / (ν₁ - ν₀) * e ^ 2 := by field_simp; ring
  have f2 : ℓ * ((ν₁ - ν₀) / (32 * ℓ) * (4 * D) + e ^ 2 / (4 * ((ν₁ - ν₀) / (32 * ℓ)))) = (ν₁ - ν₀) / 8 * D + 8 * ℓ ^ 2 / (ν₁ - ν₀) * e ^ 2 := by field_simp; ring
  rw [f2] at r3
  have r2' : -((ν₁ - ν₀) / 8 * D + 2 * ν₁ ^ 2 / (ν₁ - ν₀) * e ^ 2) ≤
      ν₁ * ((meanBox P₁ P₂ fun p => G₁ p.2.1 * gradient u p (1, 0)) - meanBox P₁ P₂ fun p => h₁ p.2.1 * gradient u p (1, 0)) := by rw [← f1]; linarith
  linarith

end ShearStability.Cert
