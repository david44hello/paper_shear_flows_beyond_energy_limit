-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.FlowTerms

/-!
# The sum over all wavevectors

Finitely many wavevectors `(a, ±1)` carry fields. The energy of a test field is the sum of the energies of its modes; for the modes of the fields the product of two
functionals is added. The same sum gives Bessel's inequality.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Filter Topology Pipe Fourier Cert Complex
open scoped ContDiff ComplexConjugate Interval

/-- Finitely many wavevectors with the angular number `1` or `-1`, and their profiles. -/
structure Waves (L : ℝ) (K : ℕ) where
  n : Fin K → ℤ × ℤ
  gp : Fin K → ℝ → ℂ
  gm : Fin K → ℝ → ℂ
  gx : Fin K → ℝ → ℂ
  N : Fin K → ℝ
  unit : ∀ k, (n k).2 = 1 ∨ (n k).2 = -1
  prof : ∀ k, IsProfile (2 * Real.pi * (n k).1 / L) (gp k) (gm k) (gx k)
  wall : ∀ k, gp k 1 = 0 ∧ gm k 1 = 0 ∧ gx k 1 = 0
  pos : ∀ k, 0 < N k
  norm : ∀ k, 2 * ∫ r in (0 : ℝ)..1, r * ∑ i, ‖wq 1 (gp k) (gm k) (gx k) r i‖ ^ 2 ≤ N k
  inj : Function.Injective fun q : Fin K × Bool => bif q.2 then n q.1 else -n q.1

variable {L : ℝ} {K : ℕ}

namespace Waves

variable (W : Waves L K)

/-- The wave number along the axis and the sign. -/
noncomputable def a (k : Fin K) : ℝ := 2 * Real.pi * (W.n k).1 / L
def s (k : Fin K) : ℝ := (W.n k).2

theorem s_eq (k : Fin K) : W.s k = 1 ∨ W.s k = -1 := by
  rcases W.unit k with h | h
  · left; rw [s, h]; norm_num
  · right; rw [s, h]; norm_num

/-- The two real fields. -/
noncomputable def φ (k : Fin K) : Point → Vec := waveF (W.a k) (W.s k) (W.gp k) (W.gm k) (W.gx k)
noncomputable def ψ (k : Fin K) : Point → Vec := waveF (W.a k) (W.s k) (fun s => -I * W.gp k s) (fun s => -I * W.gm k s) fun s => -I * W.gx k s

/-- A functional of the mode number `k` of the field `u`. -/
noncomputable def fn (k : Fin K) (Zu Zv Zp : ℝ → ℂ) (u : Point → Vec) : ℂ :=
  ∫ r in (0 : ℝ)..1, pairing Zu Zv Zp (mU L u (W.n k)) (mV L u (W.n k)) (fun r => W.s k * mW L u (W.n k) r) r

/-- The product with the field number `k`. -/
noncomputable def Z (k : Fin K) (u : Point → Vec) : ℂ := W.fn k (zU (W.gx k)) (zV (W.gm k)) (zP (W.gp k) (W.gm k)) u

/-- The linearized equation tested with the field number `k`. -/
noncomputable def ell (ν κ : ℝ) (k : Fin K) (u : Point → Vec) : ℂ :=
  W.fn k (lU ν κ (W.a k) (W.gx k)) (lV ν κ (W.a k) (W.gm k) (W.gx k)) (lP ν κ (W.a k) (W.gp k) (W.gm k) (W.gx k)) u

end Waves

/-! ## Symmetry -/

variable {u : Point → Vec} {ν : ℝ} {T Sx Sp : ℝ → ℝ}

theorem co_reflect (f : Point → ℝ) (n : ℤ × ℤ) (r : ℝ) : co L f (-n) r = conj (co L f n r) := coeff_neg (fun p => conj_ofReal _) n r

theorem modeDens_reflect (n : ℤ × ℤ) (r : ℝ) : modeDens L ν T Sx Sp u (-n) r = modeDens L ν T Sx Sp u n r := by
  have e : (conj (co L (cu u 0) n r) * conj (conj (co L (cu u 1) n r))).re = (co L (cu u 0) n r * conj (co L (cu u 1) n r)).re := by
    rw [← map_mul, conj_re]
  simp only [modeDens, co_reflect, RCLike.norm_conj, e]

/-- For `m = ±1` the energy is that of a mode with `m = 1`. -/
theorem radForm_turn {a σ : ℝ} {m : ℤ} (hm : m = 1 ∨ m = -1) (hσ : (m : ℝ) = σ) (U V W : ℝ → ℂ) (r : ℝ) :
    radForm ν T Sx Sp a m U V W r = radForm ν T Sx Sp a 1 U V (fun r => σ * W r) r := by
  have nσ : ‖(σ : ℂ)‖ = 1 := by rw [← hσ]; rcases hm with rfl | rfl <;> simp
  have d : ‖(r : ℂ) * deriv (fun r => (σ : ℂ) * W r) r‖ = ‖(r : ℂ) * deriv W r‖ := by
    rw [deriv_const_mul_field, norm_mul, norm_mul, norm_mul, nσ, one_mul]
  simp only [radForm, d]
  rcases hm with rfl | rfl
  · have : σ = 1 := by rw [← hσ]; norm_num
    subst this; simp
  · have : σ = -1 := by rw [← hσ]; norm_num
    subst this
    have e1 : ‖((-1 : ℤ) : ℂ) * V r + W r‖ = ‖((1 : ℤ) : ℂ) * V r + ((-1 : ℝ) : ℂ) * W r‖ := by
      rw [← norm_neg]; congr 1; push_cast; ring
    have e2 : ‖((-1 : ℤ) : ℂ) * W r + V r‖ = ‖((1 : ℤ) : ℂ) * (((-1 : ℝ) : ℂ) * W r) + V r‖ := by congr 1; push_cast; ring
    rw [e1, e2, norm_mul ((-1 : ℝ) : ℂ) (W r), nσ, one_mul]
    norm_num

/-! ## The sum -/

namespace Waves

variable (W : Waves L K)

theorem pair_sum_le {e : ℤ × ℤ → ℝ} {S : ℝ} (hs : HasSum e S) (h0 : ∀ n, (∀ k, n ≠ W.n k ∧ n ≠ -W.n k) → 0 ≤ e n) (hr : ∀ n, e (-n) = e n) :
    2 * ∑ k, e (W.n k) ≤ S := by
  classical
  have h := sum_le_hasSum (Finset.univ.image fun q : Fin K × Bool => bif q.2 then W.n q.1 else -W.n q.1) (fun n hn => h0 n fun k => ?_) hs
  · rw [Finset.sum_image fun x _ y _ hxy => W.inj hxy, Fintype.sum_prod_type] at h
    refine (le_of_eq ?_).trans h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool]
    change 2 * e (W.n k) = e (W.n k) + e (-W.n k)
    rw [hr]; ring
  · constructor
    · rintro rfl; exact hn (Finset.mem_image.2 ⟨(k, true), Finset.mem_univ _, rfl⟩)
    · rintro rfl; exact hn (Finset.mem_image.2 ⟨(k, false), Finset.mem_univ _, rfl⟩)

theorem isPipeMode_turn (hL : 0 < L) (hu : IsTestField (.pipe L) u) (k : Fin K) : IsPipeMode (W.a k) 1 (mU L u (W.n k)) (mV L u (W.n k)) fun r => W.s k * mW L u (W.n k) r :=
  isPipeMode_one hL hu (W.n k) rfl (W.s_eq k)

/-- **The energy with the products of the functionals is nonnegative.** -/
theorem energy_sum (hL : 0 < L) (hu : IsTestField (.pipe L) u) (hT : Continuous T) (hx : Continuous Sx) (hp : Continuous Sp)
    (rest : ∀ n : ℤ × ℤ, (∀ k, n ≠ W.n k ∧ n ≠ -W.n k) → ModePos ν T Sx Sp (2 * Real.pi * n.1 / L) n.2) {Zu Zv Zp Lu Lv Lp : Fin K → ℝ → ℂ}
    (weight : ∀ k, ModePosW ν T Sx Sp (W.a k) (Zu k) (Zv k) (Zp k) (Lu k) (Lv k) (Lp k)) :
    0 ≤ (tm L fun p => ν * ∑ j, ∑ i, cg u j i p ^ 2 + (T p.2.1 * (cu u 0 p * cu u 1 p) - Sx p.2.1 * cu u 0 p ^ 2 - Sp p.2.1 * (cu u 1 p ^ 2 + cu u 2 p ^ 2))) +
      ∑ k, (conj (W.fn k (Zu k) (Zv k) (Zp k) u) * W.fn k (Lu k) (Lv k) (Lp k) u).re := by
  have h := W.pair_sum_le (hasSum_modes (ν := ν) hL hu hT hx hp) (fun n hn => rest n hn _ _ _ _ (isPipeMode hL hu n) (continuous_modeDens hu hT hx hp n).continuousOn
    fun r _ => radForm_modeDens hL hu n r) fun n => intervalIntegral.integral_congr fun r _ => modeDens_reflect n r
  have hk : ∀ k, 0 ≤ (∫ r in (0 : ℝ)..1, modeDens L ν T Sx Sp u (W.n k) r) + 1 / 2 * (conj (W.fn k (Zu k) (Zv k) (Zp k) u) * W.fn k (Lu k) (Lv k) (Lp k) u).re := fun k =>
    weight k _ _ _ _ (W.isPipeMode_turn hL hu k) (continuous_modeDens hu hT hx hp (W.n k)).continuousOn fun r _ => by
      rw [radForm_modeDens hL hu (W.n k) r, radForm_turn (W.unit k) (rfl : (((W.n k).2 : ℤ) : ℝ) = W.s k)]; rfl
  have hs := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hk k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  change 2 * _ ≤ tm L _ at h
  linarith

theorem continuous_fn (hL : 0 < L) (hu : IsTestField (.pipe L) u) (k : Fin K) {Zu Zv Zp : ℝ → ℂ} (hZ : Continuous Zu ∧ Continuous Zv ∧ Continuous Zp) :
    Continuous (pairing Zu Zv Zp (mU L u (W.n k)) (mV L u (W.n k)) fun r => W.s k * mW L u (W.n k) r) :=
  continuous_pairing hZ.1 hZ.2.1 hZ.2.2 (W.isPipeMode_turn hL hu k)

/-- The linearized equation depends linearly on the viscosity. -/
theorem ell_add (hL : 0 < L) (hu : IsTestField (.pipe L) u) (ν₁ ν : ℝ) (k : Fin K) : W.ell ν 1 k u = W.ell ν₁ 1 k u + (ν - ν₁ : ℝ) * W.ell 1 0 k u := by
  have c : ∀ ν κ, Continuous fun r => pairing (lU ν κ (W.a k) (W.gx k)) (lV ν κ (W.a k) (W.gm k) (W.gx k)) (lP ν κ (W.a k) (W.gp k) (W.gm k) (W.gx k)) (mU L u (W.n k)) (mV L u (W.n k))
      (fun r => W.s k * mW L u (W.n k) r) r := fun ν κ => W.continuous_fn hL hu k ((W.prof k).continuous_functionals ν κ).2
  have c' : Continuous fun r => ((ν - ν₁ : ℝ) : ℂ) * pairing (lU 1 0 (W.a k) (W.gx k)) (lV 1 0 (W.a k) (W.gm k) (W.gx k)) (lP 1 0 (W.a k) (W.gp k) (W.gm k) (W.gx k)) (mU L u (W.n k))
      (mV L u (W.n k)) (fun r => W.s k * mW L u (W.n k) r) r := continuous_const.mul (c 1 0)
  have e : ∀ r, pairing (lU ν 1 (W.a k) (W.gx k)) (lV ν 1 (W.a k) (W.gm k) (W.gx k)) (lP ν 1 (W.a k) (W.gp k) (W.gm k) (W.gx k)) (mU L u (W.n k)) (mV L u (W.n k))
      (fun r => W.s k * mW L u (W.n k) r) r =
      pairing (lU ν₁ 1 (W.a k) (W.gx k)) (lV ν₁ 1 (W.a k) (W.gm k) (W.gx k)) (lP ν₁ 1 (W.a k) (W.gp k) (W.gm k) (W.gx k)) (mU L u (W.n k)) (mV L u (W.n k))
        (fun r => W.s k * mW L u (W.n k) r) r + (ν - ν₁ : ℝ) *
      pairing (lU 1 0 (W.a k) (W.gx k)) (lV 1 0 (W.a k) (W.gm k) (W.gx k)) (lP 1 0 (W.a k) (W.gp k) (W.gm k) (W.gx k)) (mU L u (W.n k)) (mV L u (W.n k))
        (fun r => W.s k * mW L u (W.n k) r) r := fun r => by
    have e1 : lU ν 1 (W.a k) (W.gx k) r = lU ν₁ 1 (W.a k) (W.gx k) r + (ν - ν₁ : ℝ) * lU 1 0 (W.a k) (W.gx k) r := by simp only [lU]; push_cast; ring
    have e2 : lV ν 1 (W.a k) (W.gm k) (W.gx k) r = lV ν₁ 1 (W.a k) (W.gm k) (W.gx k) r + (ν - ν₁ : ℝ) * lV 1 0 (W.a k) (W.gm k) (W.gx k) r := by simp only [lV, lM]; push_cast; ring
    have e3 : lP ν 1 (W.a k) (W.gp k) (W.gm k) (W.gx k) r = lP ν₁ 1 (W.a k) (W.gp k) (W.gm k) (W.gx k) r + (ν - ν₁ : ℝ) * lP 1 0 (W.a k) (W.gp k) (W.gm k) (W.gx k) r := by
      simp only [lP, lM, lQ]; push_cast; ring
    simp only [pairing, e1, e2, e3, map_add, map_mul, conj_ofReal]; ring
  rw [ell, fn, intervalIntegral.integral_congr fun r _ => e r]
  rw [intervalIntegral.integral_add ((c ν₁ 1).intervalIntegrable 0 1) (c'.intervalIntegrable 0 1), intervalIntegral.integral_const_mul]
  rfl

/-- The functional is a product in the space of the coefficients. -/
theorem Z_eq (hu : IsTestField (.pipe L) u) (k : Fin K) : W.Z k u = 2 * ∫ r in (0 : ℝ)..1, r * ∑ i, conj (wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i) * co L (cu u i) (W.n k) r := by
  rw [Z, fn, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [integral_product_eq hu (W.n k) r (W.s_eq k)]; ring

theorem norm_wq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (gp gm gx : ℝ → ℂ) (r : ℝ) (i : Fin 3) : ‖wq σ gp gm gx r i‖ = ‖wq 1 gp gm gx r i‖ := by
  have nσ : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 =>
    change ‖-(I * σ / 2) * _‖ = ‖-(I * (1 : ℝ) / 2) * _‖
    rw [norm_mul, norm_mul, norm_neg, norm_neg, norm_div, norm_div, norm_mul, norm_mul, nσ, ofReal_one, norm_one]

/-- The size of the functional. -/
theorem Z_sq_le (hu : IsTestField (.pipe L) u) (k : Fin K) : ‖W.Z k u‖ ^ 2 ≤ 2 * W.N k * ∫ r in (0 : ℝ)..1, r * ∑ i, ‖co L (cu u i) (W.n k) r‖ ^ 2 := by
  have hq : ∀ i, Continuous fun r => wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i := fun i => continuous_iff_continuousAt.2 fun r => ((W.prof k).hasDerivAt_wq (W.s k) i r).continuousAt
  have hc : ∀ i, Continuous (co L (cu u i) (W.n k)) := fun i => continuous_co (isBoxField_cu hu i) (W.n k)
  have hr : Continuous fun r : ℝ => (r : ℂ) := continuous_ofReal
  set P : ℂ := ∫ r in (0 : ℝ)..1, r * ∑ i, conj (wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i) * co L (cu u i) (W.n k) r with hP
  set U : ℝ := ∫ r in (0 : ℝ)..1, r * ∑ i, ‖co L (cu u i) (W.n k) r‖ ^ 2 with hU
  set Q : ℝ := ∫ r in (0 : ℝ)..1, r * ∑ i, ‖wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i‖ ^ 2 with hQ
  have hQN : 2 * Q ≤ W.N k := by
    refine le_trans (le_of_eq ?_) (W.norm k)
    rw [hQ]; congr 1
    exact intervalIntegral.integral_congr fun r _ => by simp only [norm_wq (W.s_eq k)]
  have hN := W.pos k
  set l : ℂ := 2 / (W.N k : ℂ) * P with hl
  have c1 : Continuous fun r : ℝ => r * ∑ i, ‖co L (cu u i) (W.n k) r‖ ^ 2 := continuous_id.mul (continuous_finsetSum _ fun i _ => (hc i).norm.pow 2)
  have c2 : Continuous fun r : ℝ => r * ∑ i, ‖wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i‖ ^ 2 := continuous_id.mul (continuous_finsetSum _ fun i _ => (hq i).norm.pow 2)
  have c3 : Continuous fun r : ℝ => (r : ℂ) * ∑ i, conj (wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i) * co L (cu u i) (W.n k) r :=
    hr.mul (continuous_finsetSum _ fun i _ => (continuous_conj.comp (hq i)).mul (hc i))
  have c4 : Continuous fun r : ℝ => (conj l * ((r : ℂ) * ∑ i, conj (wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i) * co L (cu u i) (W.n k) r)).re := continuous_re.comp (continuous_const.mul c3)
  have key : 0 ≤ U - 2 * (conj l * P).re + ‖l‖ ^ 2 * Q := by
    have h0 : 0 ≤ ∫ r in (0 : ℝ)..1, r * ∑ i, ‖co L (cu u i) (W.n k) r - l * wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i‖ ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun r hr => mul_nonneg hr.1 (Finset.sum_nonneg fun i _ => sq_nonneg _)
    refine h0.trans (le_of_eq ?_)
    have e : ∀ r : ℝ, r * ∑ i, ‖co L (cu u i) (W.n k) r - l * wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i‖ ^ 2 = r * ∑ i, ‖co L (cu u i) (W.n k) r‖ ^ 2 -
        2 * (conj l * ((r : ℂ) * ∑ i, conj (wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i) * co L (cu u i) (W.n k) r)).re + ‖l‖ ^ 2 * (r * ∑ i, ‖wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i‖ ^ 2) := fun r => by
      have e1 : ∀ x y : ℂ, ‖x - l * y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (conj l * (conj y * x)).re + ‖l‖ ^ 2 * ‖y‖ ^ 2 := fun x y => by
        rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
        simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im]; ring
      have e2 : ∀ z : ℂ, (conj l * ((r : ℂ) * z)).re = r * (conj l * z).re := fun z => by rw [mul_left_comm, re_ofReal_mul]
      simp only [e1, e2, Fin.sum_univ_three, mul_add, add_re]; ring
    have c5 : Continuous fun r : ℝ => ‖l‖ ^ 2 * (r * ∑ i, ‖wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i‖ ^ 2) := continuous_const.mul c2
    have c6 : Continuous fun r : ℝ => 2 * (conj l * ((r : ℂ) * ∑ i, conj (wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i) * co L (cu u i) (W.n k) r)).re := continuous_const.mul c4
    have c7 : Continuous fun r : ℝ => r * ∑ i, ‖co L (cu u i) (W.n k) r‖ ^ 2 -
        2 * (conj l * ((r : ℂ) * ∑ i, conj (wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i) * co L (cu u i) (W.n k) r)).re := c1.sub c6
    rw [intervalIntegral.integral_congr fun r _ => e r, intervalIntegral.integral_add (c7.intervalIntegrable 0 1) (c5.intervalIntegrable 0 1),
      intervalIntegral.integral_sub (c1.intervalIntegrable 0 1) (c6.intervalIntegrable 0 1), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have e3 : ∫ r in (0 : ℝ)..1, (conj l * ((r : ℂ) * ∑ i, conj (wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i) * co L (cu u i) (W.n k) r)).re = (conj l * P).re := by
      have c8 : Continuous fun r : ℝ => conj l * ((r : ℂ) * ∑ i, conj (wq (W.s k) (W.gp k) (W.gm k) (W.gx k) r i) * co L (cu u i) (W.n k) r) := continuous_const.mul c3
      have h := reCLM.intervalIntegral_comp_comm (c8.intervalIntegrable (μ := volume) 0 1)
      rw [intervalIntegral.integral_const_mul] at h
      exact h
    rw [e3]
  have e4 : (conj l * P).re = 2 / W.N k * ‖P‖ ^ 2 := by
    have : conj l * P = ((2 / W.N k * ‖P‖ ^ 2 : ℝ) : ℂ) := by
      rw [hl, map_mul, map_div₀, conj_ofReal, map_ofNat, mul_assoc, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq]; push_cast; ring
    rw [this, ofReal_re]
  have e5 : ‖l‖ ^ 2 = 4 / W.N k ^ 2 * ‖P‖ ^ 2 := by
    rw [hl, norm_mul, norm_div, RCLike.norm_ofNat, norm_real, Real.norm_of_nonneg hN.le]; ring
  rw [e4, e5] at key
  have e6 : 4 / W.N k ^ 2 * ‖P‖ ^ 2 * Q ≤ 2 / W.N k * ‖P‖ ^ 2 := by
    have : 4 / W.N k ^ 2 * ‖P‖ ^ 2 * Q = 2 / W.N k ^ 2 * ‖P‖ ^ 2 * (2 * Q) := by ring
    rw [this]
    calc _ ≤ 2 / W.N k ^ 2 * ‖P‖ ^ 2 * W.N k := mul_le_mul_of_nonneg_left hQN (by positivity)
      _ = _ := by field_simp
  have e7 : 2 / W.N k * ‖P‖ ^ 2 ≤ U := by linarith
  rw [W.Z_eq hu, norm_mul, mul_pow, RCLike.norm_ofNat]
  calc (2 : ℝ) ^ 2 * ‖P‖ ^ 2 = 2 * W.N k * (2 / W.N k * ‖P‖ ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left e7 (by positivity)

/-- **Bessel's inequality for the functionals.** -/
theorem bessel (hL : 0 < L) (hu : IsTestField (.pipe L) u) : 2 * ∑ k, ‖W.Z k u‖ ^ 2 / W.N k ≤ 2 * tm L fun p => cu u 0 p ^ 2 + (cu u 1 p ^ 2 + cu u 2 p ^ 2) := by
  have hs := hasSum_modes (ν := 0) (T := fun _ => 0) (Sx := fun _ => -1) (Sp := fun _ => -1) hL hu continuous_const continuous_const continuous_const
  have e : ∀ n r, modeDens L 0 (fun _ => 0) (fun _ => -1) (fun _ => -1) u n r = r * ∑ i, ‖co L (cu u i) n r‖ ^ 2 := fun n r => by
    simp only [modeDens, Fin.sum_univ_three]; ring
  simp only [e] at hs
  have h := W.pair_sum_le hs (fun n _ => intervalIntegral.integral_nonneg zero_le_one fun r hr => mul_nonneg hr.1 (Finset.sum_nonneg fun i _ => sq_nonneg _)) fun n =>
    intervalIntegral.integral_congr fun r _ => by simp only [co_reflect, RCLike.norm_conj]
  have e2 : (meanBox L (2 * Real.pi) fun p => max p.2.1 0 * (0 * ∑ j, ∑ i, cg u j i p ^ 2 + (0 * (cu u 0 p * cu u 1 p) - -1 * cu u 0 p ^ 2 - -1 * (cu u 1 p ^ 2 + cu u 2 p ^ 2)))) =
      tm L fun p => cu u 0 p ^ 2 + (cu u 1 p ^ 2 + cu u 2 p ^ 2) := by
    rw [tm]; congr 1; funext p; ring
  rw [e2] at h
  have k : ∑ k, ‖W.Z k u‖ ^ 2 / W.N k ≤ ∑ k, 2 * ∫ r in (0 : ℝ)..1, r * ∑ i, ‖co L (cu u i) (W.n k) r‖ ^ 2 := Finset.sum_le_sum fun k _ => by
    rw [div_le_iff₀ (W.pos k)]
    have := W.Z_sq_le hu k
    linarith
  rw [← Finset.mul_sum] at k
  linarith

end Waves

end ShearStability.Tube
