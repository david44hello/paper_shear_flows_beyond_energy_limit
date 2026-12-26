-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-!
# A linear system with a singular point at the wall

The system `(β - y) X' = (N + o(1)) X` for two functions, where `N` has trace zero and `det N ≥ 0`. A solution with
`X = O(β - y)` vanishes near `β`.
-/

@[expose] public section

namespace ShearStability.Mode

open Set Filter Topology

/-- The quadratic form `|N X|² + (det N + 1) |X|²` for `X = (x, q)` and `N = [[n₁, -n₂], [n₃, -n₁]]`. -/
def wallForm (n₁ n₂ n₃ x q : ℝ) : ℝ :=
  (n₁ * x - n₂ * q) ^ 2 + (n₃ * x - n₁ * q) ^ 2 + (n₂ * n₃ - n₁ ^ 2 + 1) * (x ^ 2 + q ^ 2)

/-- Half the derivative of `wallForm` along `(dx, dq)`. -/
def wallFormDeriv (n₁ n₂ n₃ x q dx dq : ℝ) : ℝ :=
  (n₁ * x - n₂ * q) * (n₁ * dx - n₂ * dq) + (n₃ * x - n₁ * q) * (n₃ * dx - n₁ * dq)
    + (n₂ * n₃ - n₁ ^ 2 + 1) * (x * dx + q * dq)

/-- The three coefficients of the error in the derivative of the form, for an error matrix `[[a, -b], [g, -d]]`. -/
def errOne (n₁ n₂ n₃ a g : ℝ) : ℝ :=
  n₁ * (n₁ * a - n₂ * g) + n₃ * (n₃ * a - n₁ * g) + (n₂ * n₃ - n₁ ^ 2 + 1) * a

@[inherit_doc errOne]
def errTwo (n₁ n₂ n₃ a b g d : ℝ) : ℝ :=
  n₁ * (n₂ * d - n₁ * b) - n₂ * (n₁ * a - n₂ * g) + n₃ * (n₁ * d - n₃ * b) - n₁ * (n₃ * a - n₁ * g)
    + (n₂ * n₃ - n₁ ^ 2 + 1) * (g - b)

@[inherit_doc errOne]
def errThree (n₁ n₂ n₃ b d : ℝ) : ℝ :=
  -n₂ * (n₂ * d - n₁ * b) - n₁ * (n₁ * d - n₃ * b) - (n₂ * n₃ - n₁ ^ 2 + 1) * d

theorem sq_add_sq_le_wallForm {n₁ n₂ n₃ : ℝ} (hn : n₁ ^ 2 ≤ n₂ * n₃) (x q : ℝ) :
    x ^ 2 + q ^ 2 ≤ wallForm n₁ n₂ n₃ x q := by
  unfold wallForm
  nlinarith [sq_nonneg (n₁ * x - n₂ * q), sq_nonneg (n₃ * x - n₁ * q),
    mul_nonneg (sub_nonneg.2 hn) (add_nonneg (sq_nonneg x) (sq_nonneg q))]

theorem wallForm_le {n₁ n₂ n₃ : ℝ} (x q : ℝ) :
    wallForm n₁ n₂ n₃ x q ≤
      (2 * (2 * n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) + (n₂ * n₃ - n₁ ^ 2 + 1)) * (x ^ 2 + q ^ 2) := by
  unfold wallForm
  nlinarith [sq_nonneg (n₁ * x + n₂ * q), sq_nonneg (n₃ * x + n₁ * q), sq_nonneg (n₁ * q), sq_nonneg (n₂ * x),
    sq_nonneg (n₃ * q), sq_nonneg (n₁ * x)]

theorem wallFormDeriv_eq (n₁ n₂ n₃ a b g d x q : ℝ) :
    wallFormDeriv n₁ n₂ n₃ x q ((n₁ + a) * x - (n₂ + b) * q) ((n₃ + g) * x - (n₁ + d) * q) =
      x * (n₁ * x - n₂ * q) + q * (n₃ * x - n₁ * q) + errOne n₁ n₂ n₃ a g * x ^ 2
        + errTwo n₁ n₂ n₃ a b g d * (x * q) + errThree n₁ n₂ n₃ b d * q ^ 2 := by
  unfold wallFormDeriv errOne errTwo errThree
  ring

theorem error_bound {e₁ e₂ e₃ : ℝ} (h₁ : |e₁| < 1 / 8) (h₂ : |e₂| < 1 / 8) (h₃ : |e₃| < 1 / 8) (x q : ℝ) :
    -(1 / 4 * (x ^ 2 + q ^ 2)) ≤ e₁ * x ^ 2 + e₂ * (x * q) + e₃ * q ^ 2 := by
  have h1 := abs_lt.1 h₁
  have h3 := abs_lt.1 h₃
  have h2 : |e₂ * (x * q)| ≤ 1 / 8 * |x * q| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h₂.le (abs_nonneg _)
  have h2' := (abs_le.1 h2).1
  have h4 : |x * q| ≤ (x ^ 2 + q ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x + q), sq_nonneg (x - q)]
  nlinarith [sq_nonneg x, sq_nonneg q, mul_nonneg (by linarith [h1.1] : 0 ≤ e₁ + 1 / 8) (sq_nonneg x),
    mul_nonneg (by linarith [h3.1] : 0 ≤ e₃ + 1 / 8) (sq_nonneg q)]

/-- The form decreases towards the wall at most like `(β - y)^(3/2)`. -/
theorem wallFormDeriv_bound {n₁ n₂ n₃ a b g d : ℝ} (hn : n₁ ^ 2 ≤ n₂ * n₃) (h₁ : |errOne n₁ n₂ n₃ a g| < 1 / 8)
    (h₂ : |errTwo n₁ n₂ n₃ a b g d| < 1 / 8) (h₃ : |errThree n₁ n₂ n₃ b d| < 1 / 8) (x q : ℝ) :
    0 ≤ 4 * wallFormDeriv n₁ n₂ n₃ x q ((n₁ + a) * x - (n₂ + b) * q) ((n₃ + g) * x - (n₁ + d) * q)
      + 3 * wallForm n₁ n₂ n₃ x q := by
  rw [wallFormDeriv_eq]
  have h := error_bound h₁ h₂ h₃ x q
  have h' := mul_nonneg (sub_nonneg.2 hn) (add_nonneg (sq_nonneg x) (sq_nonneg q))
  unfold wallForm
  nlinarith [sq_nonneg (x + (n₁ * x - n₂ * q)), sq_nonneg (q + (n₃ * x - n₁ * q)), sq_nonneg (n₁ * x - n₂ * q),
    sq_nonneg (n₃ * x - n₁ * q), sq_nonneg x, sq_nonneg q]

theorem hasDerivAt_wallForm {n₁ n₂ n₃ y dx dq : ℝ} {x q : ℝ → ℝ} (hx : HasDerivAt x dx y) (hq : HasDerivAt q dq y) :
    HasDerivAt (fun t => wallForm n₁ n₂ n₃ (x t) (q t)) (2 * wallFormDeriv n₁ n₂ n₃ (x y) (q y) dx dq) y := by
  unfold wallForm wallFormDeriv
  have h := ((((hx.const_mul n₁).sub (hq.const_mul n₂)).pow 2).add
    (((hx.const_mul n₃).sub (hq.const_mul n₁)).pow 2)).add
      (((hx.pow 2).add (hq.pow 2)).const_mul (n₂ * n₃ - n₁ ^ 2 + 1))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · simp
    ring
  · simp

/-- The function `Y² / (β - y)³` for the form `Y`. -/
theorem hasDerivAt_quotient {β y dY : ℝ} {Y : ℝ → ℝ} (hy : y < β) (hY : HasDerivAt Y dY y) :
    HasDerivAt (fun t => Y t ^ 2 / (β - t) ^ 3) (Y y * (2 * ((β - y) * dY) + 3 * Y y) / (β - y) ^ 4) y := by
  have hne : β - y ≠ 0 := (sub_pos.2 hy).ne'
  have h := (hY.pow 2).div (((hasDerivAt_id y).const_sub β).pow 3) (pow_ne_zero 3 hne)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · simp
    field_simp
  · simp

/-- A solution of `(β - y) X' = (N + o(1)) X` with `X = O(β - y)` vanishes near `β`, if `N` has trace zero and
`det N ≥ 0`. Real functions. -/
theorem eventually_eq_zero_real {β C n₁ n₂ n₃ : ℝ} {x q x' q' A B G A₂ : ℝ → ℝ} (hn : n₁ ^ 2 ≤ n₂ * n₃)
    (hx : ∀ᶠ y in 𝓝[<] β, HasDerivAt x (x' y) y) (hq : ∀ᶠ y in 𝓝[<] β, HasDerivAt q (q' y) y)
    (hx' : ∀ᶠ y in 𝓝[<] β, (β - y) * x' y = A y * x y - B y * q y)
    (hq' : ∀ᶠ y in 𝓝[<] β, (β - y) * q' y = G y * x y - A₂ y * q y)
    (hA : Tendsto A (𝓝[<] β) (𝓝 n₁)) (hB : Tendsto B (𝓝[<] β) (𝓝 n₂)) (hG : Tendsto G (𝓝[<] β) (𝓝 n₃))
    (hA₂ : Tendsto A₂ (𝓝[<] β) (𝓝 n₁))
    (hxC : ∀ᶠ y in 𝓝[<] β, |x y| ≤ C * (β - y)) (hqC : ∀ᶠ y in 𝓝[<] β, |q y| ≤ C * (β - y)) :
    ∀ᶠ y in 𝓝[<] β, x y = 0 ∧ q y = 0 := by
  have ha : Tendsto (fun y => A y - n₁) (𝓝[<] β) (𝓝 0) := by simpa using hA.sub_const n₁
  have hb : Tendsto (fun y => B y - n₂) (𝓝[<] β) (𝓝 0) := by simpa using hB.sub_const n₂
  have hg : Tendsto (fun y => G y - n₃) (𝓝[<] β) (𝓝 0) := by simpa using hG.sub_const n₃
  have hd : Tendsto (fun y => A₂ y - n₁) (𝓝[<] β) (𝓝 0) := by simpa using hA₂.sub_const n₁
  have small : ∀ {E : ℝ → ℝ}, Tendsto E (𝓝[<] β) (𝓝 0) → ∀ᶠ y in 𝓝[<] β, |E y| < 1 / 8 := fun {E} hE => by
    have := hE.abs
    rw [abs_zero] at this
    exact this.eventually_lt_const (by norm_num)
  have h1 : ∀ᶠ y in 𝓝[<] β, |errOne n₁ n₂ n₃ (A y - n₁) (G y - n₃)| < 1 / 8 := by
    refine small ?_
    unfold errOne
    have := (((ha.const_mul n₁).sub (hg.const_mul n₂)).const_mul n₁).add
      (((ha.const_mul n₃).sub (hg.const_mul n₁)).const_mul n₃) |>.add (ha.const_mul (n₂ * n₃ - n₁ ^ 2 + 1))
    simpa using this
  have h2 : ∀ᶠ y in 𝓝[<] β, |errTwo n₁ n₂ n₃ (A y - n₁) (B y - n₂) (G y - n₃) (A₂ y - n₁)| < 1 / 8 := by
    refine small ?_
    unfold errTwo
    have := ((((((hd.const_mul n₂).sub (hb.const_mul n₁)).const_mul n₁).sub
      (((ha.const_mul n₁).sub (hg.const_mul n₂)).const_mul n₂)).add
      (((hd.const_mul n₁).sub (hb.const_mul n₃)).const_mul n₃)).sub
      (((ha.const_mul n₃).sub (hg.const_mul n₁)).const_mul n₁)).add
      ((hg.sub hb).const_mul (n₂ * n₃ - n₁ ^ 2 + 1))
    simpa using this
  have h3 : ∀ᶠ y in 𝓝[<] β, |errThree n₁ n₂ n₃ (B y - n₂) (A₂ y - n₁)| < 1 / 8 := by
    refine small ?_
    unfold errThree
    have := ((((hd.const_mul n₂).sub (hb.const_mul n₁)).const_mul (-n₂)).sub
      (((hd.const_mul n₁).sub (hb.const_mul n₃)).const_mul n₁)).sub (hd.const_mul (n₂ * n₃ - n₁ ^ 2 + 1))
    simpa using this
  have hall := hx.and (hq.and (hx'.and (hq'.and (h1.and (h2.and (h3.and (hxC.and hqC)))))))
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hall
  simp only [mem_Iio] at hl
  let Y : ℝ → ℝ := fun t => wallForm n₁ n₂ n₃ (x t) (q t)
  have hY0 : ∀ t, 0 ≤ Y t := fun t =>
    (add_nonneg (sq_nonneg (x t)) (sq_nonneg (q t))).trans (sq_add_sq_le_wallForm hn _ _)
  have hder : ∀ y ∈ Ioo l β, HasDerivAt (fun t => Y t ^ 2 / (β - t) ^ 3)
      (Y y * (2 * ((β - y) * (2 * wallFormDeriv n₁ n₂ n₃ (x y) (q y) (x' y) (q' y))) + 3 * Y y) / (β - y) ^ 4) y :=
    fun y hy => hasDerivAt_quotient hy.2 (hasDerivAt_wallForm (hsub hy).1 (hsub hy).2.1)
  have hnonneg : ∀ y ∈ Ioo l β, 0 ≤
      Y y * (2 * ((β - y) * (2 * wallFormDeriv n₁ n₂ n₃ (x y) (q y) (x' y) (q' y))) + 3 * Y y) / (β - y) ^ 4 := by
    intro y hy
    obtain ⟨-, -, e1, e2, b1, b2, b3, -⟩ := hsub hy
    refine div_nonneg (mul_nonneg (hY0 y) ?_) (pow_nonneg (sub_pos.2 hy.2).le 4)
    have key := wallFormDeriv_bound hn b1 b2 b3 (x y) (q y)
    have hscale : (β - y) * wallFormDeriv n₁ n₂ n₃ (x y) (q y) (x' y) (q' y) =
        wallFormDeriv n₁ n₂ n₃ (x y) (q y) ((β - y) * x' y) ((β - y) * q' y) := by
      unfold wallFormDeriv
      ring
    rw [show 2 * ((β - y) * (2 * wallFormDeriv n₁ n₂ n₃ (x y) (q y) (x' y) (q' y))) =
      4 * ((β - y) * wallFormDeriv n₁ n₂ n₃ (x y) (q y) (x' y) (q' y)) by ring, hscale, e1, e2]
    convert key using 4 <;> ring
  have hmono : MonotoneOn (fun t => Y t ^ 2 / (β - t) ^ 3) (Ioo l β) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo l β) (fun y hy => (hder y hy).continuousAt.continuousWithinAt)
      (fun y hy => ?_) fun y hy => ?_
    · rw [interior_Ioo] at hy
      exact (hder y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hy
      rw [(hder y hy).deriv]
      exact hnonneg y hy
  let M : ℝ := (2 * (2 * n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) + (n₂ * n₃ - n₁ ^ 2 + 1)) * (2 * C ^ 2)
  have hM : 0 ≤ 2 * (2 * n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) + (n₂ * n₃ - n₁ ^ 2 + 1) := by
    nlinarith [sq_nonneg n₁, sq_nonneg n₂, sq_nonneg n₃]
  have hupper : ∀ y ∈ Ioo l β, Y y ^ 2 / (β - y) ^ 3 ≤ M ^ 2 * (β - y) := by
    intro y hy
    obtain ⟨-, -, -, -, -, -, -, c1, c2⟩ := hsub hy
    have hpos := sub_pos.2 hy.2
    have s1 : x y ^ 2 ≤ (C * (β - y)) ^ 2 := by
      rw [← sq_abs (x y)]
      exact pow_le_pow_left₀ (abs_nonneg _) c1 2
    have s2 : q y ^ 2 ≤ (C * (β - y)) ^ 2 := by
      rw [← sq_abs (q y)]
      exact pow_le_pow_left₀ (abs_nonneg _) c2 2
    have hYle : Y y ≤ M * (β - y) ^ 2 := by
      refine (wallForm_le (x y) (q y)).trans ?_
      refine (mul_le_mul_of_nonneg_left (add_le_add s1 s2) hM).trans (le_of_eq ?_)
      simp only [M]
      ring
    rw [div_le_iff₀ (pow_pos hpos 3)]
    calc Y y ^ 2 ≤ (M * (β - y) ^ 2) ^ 2 := pow_le_pow_left₀ (hY0 y) hYle 2
      _ = M ^ 2 * (β - y) * (β - y) ^ 3 := by ring
  have hlim : Tendsto (fun y => M ^ 2 * (β - y)) (𝓝[<] β) (𝓝 0) := by
    have : Tendsto (fun y => M ^ 2 * (β - y)) (𝓝 β) (𝓝 (M ^ 2 * (β - β))) :=
      ((continuous_const.sub continuous_id).const_mul (M ^ 2)).tendsto β
    rw [sub_self, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT hl] with y hy
  have hle : Y y ^ 2 / (β - y) ^ 3 ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hy.2] with t ht
    have ht' : t ∈ Ioo l β := ⟨hy.1.trans ht.1, ht.2⟩
    exact (hmono hy ht' ht.1.le).trans (hupper t ht')
  have hpos := pow_pos (sub_pos.2 hy.2) 3
  have hYsq : Y y ^ 2 ≤ 0 := by
    rw [div_le_iff₀ hpos, zero_mul] at hle
    exact hle
  have hYz : Y y = 0 := by
    have := le_antisymm hYsq (sq_nonneg _)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hsum : x y ^ 2 + q y ^ 2 ≤ 0 := (sq_add_sq_le_wallForm hn _ _).trans hYz.le
  constructor
  · nlinarith [sq_nonneg (x y), sq_nonneg (q y)]
  · nlinarith [sq_nonneg (x y), sq_nonneg (q y)]

/-- The same for two complex functions: `(β - y) v' = A v + i B p`, `(β - y) p' = i G v - A₂ p`. -/
theorem eventually_eq_zero_complex {β C n₁ n₂ n₃ : ℝ} {v p v' p' : ℝ → ℂ} {A B G A₂ : ℝ → ℝ} (hn : n₁ ^ 2 ≤ n₂ * n₃)
    (hv : ∀ᶠ y in 𝓝[<] β, HasDerivAt v (v' y) y) (hp : ∀ᶠ y in 𝓝[<] β, HasDerivAt p (p' y) y)
    (hv' : ∀ᶠ y in 𝓝[<] β, ((β - y : ℝ) : ℂ) * v' y = A y * v y + Complex.I * B y * p y)
    (hp' : ∀ᶠ y in 𝓝[<] β, ((β - y : ℝ) : ℂ) * p' y = Complex.I * G y * v y - A₂ y * p y)
    (hA : Tendsto A (𝓝[<] β) (𝓝 n₁)) (hB : Tendsto B (𝓝[<] β) (𝓝 n₂)) (hG : Tendsto G (𝓝[<] β) (𝓝 n₃))
    (hA₂ : Tendsto A₂ (𝓝[<] β) (𝓝 n₁))
    (hvC : ∀ᶠ y in 𝓝[<] β, ‖v y‖ ≤ C * (β - y)) (hpC : ∀ᶠ y in 𝓝[<] β, ‖p y‖ ≤ C * (β - y)) :
    ∀ᶠ y in 𝓝[<] β, v y = 0 ∧ p y = 0 := by
  have hre : ∀ {h : ℝ → ℂ} {h' : ℂ} {y : ℝ}, HasDerivAt h h' y → HasDerivAt (fun t => (h t).re) h'.re y :=
    fun {h h' y} hh => Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hh
  have him : ∀ {h : ℝ → ℂ} {h' : ℂ} {y : ℝ}, HasDerivAt h h' y → HasDerivAt (fun t => (h t).im) h'.im y :=
    fun {h h' y} hh => Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hh
  have h1 := eventually_eq_zero_real (x := fun y => (v y).re) (q := fun y => (p y).im) (x' := fun y => (v' y).re)
    (q' := fun y => (p' y).im) (C := C) hn (hv.mono fun y hy => hre hy) (hp.mono fun y hy => him hy)
    (hv'.mono fun y hy => by
      have := congrArg Complex.re hy
      simp at this
      linarith)
    (hp'.mono fun y hy => by simpa using congrArg Complex.im hy) hA hB hG hA₂
    (hvC.mono fun y hy => (Complex.abs_re_le_norm _).trans hy)
    (hpC.mono fun y hy => (Complex.abs_im_le_norm _).trans hy)
  have h2 := eventually_eq_zero_real (x := fun y => (v y).im) (q := fun y => -(p y).re) (x' := fun y => (v' y).im)
    (q' := fun y => -(p' y).re) (C := C) hn (hv.mono fun y hy => him hy) (hp.mono fun y hy => (hre hy).neg)
    (hv'.mono fun y hy => by simpa using congrArg Complex.im hy)
    (hp'.mono fun y hy => by
      have := congrArg Complex.re hy
      simp at this
      simp only [mul_neg]
      linarith) hA hB hG hA₂
    (hvC.mono fun y hy => (Complex.abs_im_le_norm _).trans hy)
    (hpC.mono fun y hy => by
      rw [abs_neg]
      exact (Complex.abs_re_le_norm _).trans hy)
  filter_upwards [h1, h2] with y hy1 hy2
  exact ⟨Complex.ext hy1.1 hy2.1, Complex.ext (by simpa using hy2.2) hy1.2⟩

end ShearStability.Mode
