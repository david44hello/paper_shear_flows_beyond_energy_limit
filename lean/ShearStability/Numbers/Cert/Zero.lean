-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Cert.Modes

/-!
# The inequality for the modes that do not depend on the streamwise coordinate

The real and imaginary parts decouple if `a = 0`. The form contains the square of a mean value `∫ V v₁ + Z o₁`. With the function `z' = V v₁ + Z o₁`,
`z(±1) = ± (∫ V v₁ + Z o₁) / 2`, it becomes a boundary term.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert

open Row

/-- The real or imaginary part of a mode with `a = 0`. -/
structure IsRealMode (b : ℝ) (u v o : ℝ → ℝ) : Prop where
  smooth_u : ContDiff ℝ 1 u
  smooth_v : ContDiff ℝ 1 v
  smooth_o : ContDiff ℝ 1 o
  zero_u : ZeroNearWalls u
  zero_v : ZeroNearWalls v
  zero_o : ZeroNearWalls o
  div : ∀ y, deriv v y = b * o y

/-- The density of the energy, as in `dens`. -/
noncomputable def densR (ν r : ℝ) (W s : ℝ → ℝ) (b : ℝ) (u v o : ℝ → ℝ) (y : ℝ) : ℝ :=
  ν * (deriv u y ^ 2 + deriv v y ^ 2 + deriv o y ^ 2 + b ^ 2 * (u y ^ 2 + v y ^ 2 + o y ^ 2)) + W y * (u y * v y)
    - r * (u y ^ 2 + v y ^ 2 + o y ^ 2) - s y * (v y ^ 2 + o y ^ 2)

/-- The coupling, as in `link`. -/
noncomputable def linkR (T B : ℝ → ℝ) (v o v' o' : ℝ → ℝ) (y : ℝ) : ℝ := T y * (v y * v' y - o y * o' y) - B y * (v' y * o y - v y * o' y)

/-- The eight functions: `z`, the functions of the modes `1` and `2`, and `o₀`. -/
noncomputable def parts8 (d : ℝ) (z u₁ v₁ o₁ u₂ v₂ o₂ o₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => z
  | 1 => fun y => d * v₁ y
  | 2 => u₁
  | 3 => o₁
  | 4 => fun y => d * v₂ y
  | 5 => u₂
  | 6 => o₂
  | 7 => o₀
  | _ => fun _ => 0

noncomputable def frees8 (u₁ o₁ u₂ o₂ o₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 2 => deriv u₁
  | 3 => deriv o₁
  | 5 => deriv u₂
  | 6 => deriv o₂
  | 7 => deriv o₀
  | _ => fun _ => 0

def order8 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 4 => 2
  | _ => 1

/-- `1 - y²` -/
noncomputable def w1 : Row := cons 1 0 (cons 0 0 (cons 0 1 nil))

theorem ev_w1 (y : ℝ) : ev w1 y = 1 - y ^ 2 := by simp only [w1, ev_cons, ev_nil]; push_cast; ring

noncomputable def rowDiv (v o β : ℕ) : Lin := .cons v y4 <| .cons o (cons β 0 nil) .nil

/-- The equations of the eight functions. -/
noncomputable def rows8 (β₁ β₂ : ℕ) (qv qo : Row) : List Lin :=
  [.cons 1 (mul w1 qv) <| .cons 3 (mul w1 qo) .nil, rowDiv 1 3 β₁, rowFree 2, rowFree 3, rowDiv 4 6 β₂, rowFree 5, rowFree 6, rowFree 7]

noncomputable def realForm (v u o : ℕ) (pvv puu poo puv : Row) (F : Form) : Form := .cons v v pvv <| .cons u u puu <| .cons o o poo <| .cons u v puv F

noncomputable def form8 (vv₁ uu₁ oo₁ uv₁ vv₂ uu₂ oo₂ uv₂ oo₀ : Row) (p4 p2 p3 t2 t3 pe p0 qv qo : Row) : Form :=
  realForm 1 2 3 vv₁ uu₁ oo₁ uv₁ <| realForm 4 5 6 vv₂ uu₂ oo₂ uv₂ <| .cons 7 7 oo₀ <|
    .cons 1 4 (scale 0 1 p4) <| .cons 3 6 p2 <| .cons 4 3 p3 <| .cons 1 6 (scale 0 1 p3) <|
    .cons 7 3 t2 <| .cons 1 7 t3 <| .cons 1 1 (scale 0 1 pe) <|
    .cons 0 0 (deriv p0) <| .cons 0 1 (scale 2 0 (mul p0 qv)) <| .cons 0 3 (scale 2 0 (mul p0 qo)) .nil

/-- The check for the modes with `a = 0`. -/
noncomputable def check8 (G e mult m β₁ β₂ : ℕ) (hs : List ℕ) (vv₁ uu₁ oo₁ uv₁ vv₂ uu₂ oo₂ uv₂ oo₀ : Row) (p4 p2 p3 t2 t3 pe p0 qv qo : Row) (C : Form) : Bool :=
  check 8 G e mult hs [false, true, true, false, false, false, true, true] [0, 0, m, m, 0, m, m, Nat.mul 2 m] (rows8 β₁ β₂ qv qo)
    (form8 vv₁ uu₁ oo₁ uv₁ vv₂ uu₂ oo₂ uv₂ oo₀ p4 p2 p3 t2 t3 pe p0 qv qo) C

/-- **The modes with `a = 0`.** `K` is the weight of the square of the mean value, `q` a loss in `v₁`. -/
theorem zero_modes_nonneg {b₁ b₂ : ℝ} {u₁ v₁ o₁ u₂ v₂ o₂ o₀ : ℝ → ℝ} (h₁ : IsRealMode b₁ u₁ v₁ o₁) (h₂ : IsRealMode b₂ u₂ v₂ o₂)
    (hs₀ : ContDiff ℝ 1 o₀) (hz₀ : ZeroNearWalls o₀) {d : ℝ} (hd : d ≠ 0) {G e mult m β₁ β₂ : ℕ} {hs : List ℕ}
    {vv₁ uu₁ oo₁ uo₁ uv₁ vv₂ uu₂ oo₂ uo₂ uv₂ oo₀ p4 p2 p3 t2 t3 pe p0 qv qo : Row} {C : Form}
    (h : check8 G e mult m β₁ β₂ hs vv₁ uu₁ oo₁ uv₁ vv₂ uu₂ oo₂ uv₂ oo₀ p4 p2 p3 t2 t3 pe p0 qv qo C = true)
    {N ν r c K q : ℝ} {W s T B T₀ B₀ V Z : ℝ → ℝ} (hN : 0 < N) (hm : 0 < m)
    (hmult : (mult : ℝ) = 4 * (N * ν) * m) (hβ₁ : (β₁ : ℝ) = d * b₁) (hβ₂ : (β₂ : ℝ) = d * b₂)
    (hp₁ : ModeData N ν r W (fun _ => 0) 0 b₁ d vv₁ uu₁ oo₁ uo₁ uv₁) (hp₂ : ModeData N ν r W s 0 b₂ d vv₂ uu₂ oo₂ uo₂ uv₂)
    (hoo₀ : ∀ y, ev oo₀ y = -(N / 2 * r) * (1 - y ^ 2) ^ 2) (hp : LinkData N T B d p4 p2 p3)
    (ht2 : ∀ y, ev t2 y = N * T₀ y * (1 - y ^ 2) ^ 2) (ht3 : ∀ y, ev t3 y = N * B₀ y * (1 - y ^ 2) ^ 3 / d)
    (hpe : ∀ y, ev pe y = N * q * (1 - y ^ 2) ^ 4 / d ^ 2) (hV : Continuous V) (hZ : Continuous Z)
    (hqv : ∀ y, ev qv y = c * V y * (1 - y ^ 2) ^ 2 / d) (hqo : ∀ y, ev qo y = c * Z y * (1 - y ^ 2))
    (hK : (ev p0 1 - ev p0 (-1)) * c ^ 2 ≤ 4 * N * K) :
    0 ≤ (∫ y in (-1 : ℝ)..1, (ν * deriv o₀ y ^ 2 / 2 - r * o₀ y ^ 2 / 2 + densR ν r W (fun _ => 0) b₁ u₁ v₁ o₁ y + densR ν r W s b₂ u₂ v₂ o₂ y
      - linkR T₀ B₀ (fun _ => 0) o₀ v₁ o₁ y - linkR T B v₁ o₁ v₂ o₂ y - q * v₁ y ^ 2)) + K * (∫ y in (-1 : ℝ)..1, (V y * v₁ y + Z y * o₁ y)) ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set ψ : ℝ → ℝ := fun y => V y * v₁ y + Z y * o₁ y with hψdef
  have hψ : Continuous ψ := (hV.mul h₁.smooth_v.continuous).add (hZ.mul h₁.smooth_o.continuous)
  set I : ℝ := ∫ y in (-1 : ℝ)..1, ψ y with hI
  let z : ℝ → ℝ := fun y => c * ((∫ t in (-1 : ℝ)..y, ψ t) - I / 2)
  have hz' : ∀ y, HasDerivAt z (c * ψ y) y := fun y =>
    ((intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable _ _) (hψ.stronglyMeasurableAtFilter _ _) hψ.continuousAt).sub_const _).const_mul c
  have hz : ContDiff ℝ 1 z := by
    refine contDiff_one_iff_deriv.2 ⟨fun y => (hz' y).differentiableAt, ?_⟩
    rw [show deriv z = fun y => c * ψ y from funext fun y => (hz' y).deriv]
    exact continuous_const.mul hψ
  have z1 : z 1 = c * (I / 2) := by
    change c * ((∫ t in (-1 : ℝ)..1, ψ t) - I / 2) = _
    rw [← hI]; ring
  have z2 : z (-1) = -(c * (I / 2)) := by
    change c * ((∫ t in (-1 : ℝ)..(-1), ψ t) - I / 2) = _
    rw [intervalIntegral.integral_same]; ring
  let f := parts8 d z u₁ v₁ o₁ u₂ v₂ o₂ o₀
  let cc := frees8 u₁ o₁ u₂ o₂ o₀
  have hf : ∀ i, ContDiff ℝ 1 (f i) := fun i => match i with
    | 0 => hz
    | 1 => contDiff_const.mul h₁.smooth_v
    | 2 => h₁.smooth_u
    | 3 => h₁.smooth_o
    | 4 => contDiff_const.mul h₂.smooth_v
    | 5 => h₂.smooth_u
    | 6 => h₂.smooth_o
    | 7 => hs₀
    | _ + 8 => contDiff_const
  have h0 : ∀ i, order8 i = 0 ∨ ZeroNearWalls (f i) := fun i => match i with
    | 0 => Or.inl rfl
    | 1 => Or.inr (h₁.zero_v.const_mul d)
    | 2 => Or.inr h₁.zero_u
    | 3 => Or.inr h₁.zero_o
    | 4 => Or.inr (h₂.zero_v.const_mul d)
    | 5 => Or.inr h₂.zero_u
    | 6 => Or.inr h₂.zero_o
    | 7 => Or.inr hz₀
    | _ + 8 => Or.inr ⟨0, one_pos, fun _ _ => rfl⟩
  have hc : ∀ i, Continuous (cc i) := fun i => match i with
    | 0 => continuous_const
    | 1 => continuous_const
    | 2 => h₁.smooth_u.continuous_deriv le_rfl
    | 3 => h₁.smooth_o.continuous_deriv le_rfl
    | 4 => continuous_const
    | 5 => h₂.smooth_u.continuous_deriv le_rfl
    | 6 => h₂.smooth_o.continuous_deriv le_rfl
    | 7 => hs₀.continuous_deriv le_rfl
    | _ + 8 => continuous_const
  have free : ∀ (g : ℝ → ℝ) (y : ℝ), y ∈ Ioo (-1 : ℝ) 1 → 2 * y * (g y / (1 - y ^ 2) ^ 1) + deriv g y =
      (1 - y ^ 2) * deriv g y / (1 - y ^ 2) ^ 1 + 2 * ((1 : ℕ) : ℝ) * y * (g y / (1 - y ^ 2) ^ 1) := by
    intro g y hy
    have hw := (one_sub_sq_pos hy).ne'
    push_cast
    field_simp
    ring
  have hdiv : ∀ {b : ℝ} {β : ℕ} {u v o : ℝ → ℝ} (hX : IsRealMode b u v o), (β : ℝ) = d * b → ∀ y ∈ Ioo (-1 : ℝ) 1,
      4 * y * (d * v y / (1 - y ^ 2) ^ 2) + β * (o y / (1 - y ^ 2) ^ 1) + 0 =
        (1 - y ^ 2) * deriv (fun y => d * v y) y / (1 - y ^ 2) ^ 2 + 2 * ((2 : ℕ) : ℝ) * y * (d * v y / (1 - y ^ 2) ^ 2) := by
    intro b β u v o hX hβ y hy
    have hw := (one_sub_sq_pos hy).ne'
    rw [deriv_const_mul_field, hX.div, hβ]
    push_cast
    field_simp
    ring
  have valDiv : ∀ (y : ℝ) (x : ℕ → ℝ) (v o β : ℕ), Lin.val y x (rowDiv v o β) = 4 * y * x v + β * x o := by
    intro y x v o β
    simp only [rowDiv, Lin.val, y4, ev_cons, ev_nil]; push_cast; ring
  have key := integral_nonneg_of_states h order8 (f := f) (c := cc) hf h0 hc (fun y => by simp [Free, cc, frees8, tl, hm.ne']) (fun i y hy => by
    match i with
    | 0 =>
      have hw := (one_sub_sq_pos hy).ne'
      change ev (mul w1 qv) y * (d * v₁ y / (1 - y ^ 2) ^ 2) + (ev (mul w1 qo) y * (o₁ y / (1 - y ^ 2) ^ 1) + 0) + 0 =
        (1 - y ^ 2) * deriv z y / (1 - y ^ 2) ^ 0 + 2 * ((0 : ℕ) : ℝ) * y * _
      rw [ev_mul, ev_mul, ev_w1, hqv, hqo, (hz' y).deriv, hψdef]
      push_cast
      field_simp
      ring
    | 1 => exact (congrArg (· + _) (valDiv y _ 1 3 β₁)).trans (hdiv h₁ hβ₁ y hy)
    | 2 => exact (congrArg (· + _) (val_rowFree y _ 2)).trans (free u₁ y hy)
    | 3 => exact (congrArg (· + _) (val_rowFree y _ 3)).trans (free o₁ y hy)
    | 4 => exact (congrArg (· + _) (valDiv y _ 4 6 β₂)).trans (hdiv h₂ hβ₂ y hy)
    | 5 => exact (congrArg (· + _) (val_rowFree y _ 5)).trans (free u₂ y hy)
    | 6 => exact (congrArg (· + _) (val_rowFree y _ 6)).trans (free o₂ y hy)
    | 7 => exact (congrArg (· + _) (val_rowFree y _ 7)).trans (free o₀ y hy)
    | i + 8 =>
      change (0 : ℝ) + 0 = (1 - y ^ 2) * deriv (fun _ => (0 : ℝ)) y / _ + _ * ((0 : ℝ) / _)
      simp)
  -- the integrand is `N` times the density plus a derivative
  let D : ℝ → ℝ := fun y => ν * deriv o₀ y ^ 2 / 2 - r * o₀ y ^ 2 / 2 + densR ν r W (fun _ => 0) b₁ u₁ v₁ o₁ y + densR ν r W s b₂ u₂ v₂ o₂ y
      - linkR T₀ B₀ (fun _ => 0) o₀ v₁ o₁ y - linkR T B v₁ o₁ v₂ o₂ y - q * v₁ y ^ 2
  let D' : ℝ → ℝ := fun y => ev (deriv p0) y * z y ^ 2 + ev p0 y * (2 * z y * (c * ψ y))
  have e : ∀ y ∈ uIcc (-1 : ℝ) 1, Form.val y (fun i => f i y / (1 - y ^ 2) ^ order8 i) (form8 vv₁ uu₁ oo₁ uv₁ vv₂ uu₂ oo₂ uv₂ oo₀ p4 p2 p3 t2 t3 pe p0 qv qo) +
      ctl mult [0, 0, m, m, 0, m, m, Nat.mul 2 m] (fun i => cc i y) = N * D y + D' y := by
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    have k1 : (mult : ℝ) / (4 * m) = N * ν := by rw [hmult]; field_simp
    have k2 : (mult : ℝ) / (4 * (Nat.mul 2 m : ℕ)) = N / 2 * ν := by
      rw [hmult, show (Nat.mul 2 m : ℕ) = 2 * m from rfl]; push_cast; field_simp
    have hctl : ctl mult [0, 0, m, m, 0, m, m, Nat.mul 2 m] (fun i => cc i y) =
        N * ν * (deriv u₁ y ^ 2 + deriv o₁ y ^ 2 + deriv u₂ y ^ 2 + deriv o₂ y ^ 2) + N / 2 * ν * deriv o₀ y ^ 2 := by
      simp only [ctl, k1, k2, tl, Nat.cast_zero, mul_zero, div_zero, zero_mul, zero_add, add_zero]
      change N * ν * deriv u₁ y ^ 2 + (N * ν * deriv o₁ y ^ 2 + (N * ν * deriv u₂ y ^ 2 + (N * ν * deriv o₂ y ^ 2 + N / 2 * ν * deriv o₀ y ^ 2))) = _
      ring
    have g (i : ℕ) := eq_mul_div_wall (h0 i) hy
    set x : ℕ → ℝ := fun i => f i y / (1 - y ^ 2) ^ order8 i with hx
    have x0 : z y = x 0 := by have := g 0; change z y = (1 - y ^ 2) ^ 0 * x 0 at this; rwa [pow_zero, one_mul] at this
    have x1 : v₁ y = (1 - y ^ 2) ^ 2 * x 1 / d := by rw [eq_div_iff hd, mul_comm]; exact g 1
    have x2 : u₁ y = (1 - y ^ 2) * x 2 := by have := g 2; change u₁ y = (1 - y ^ 2) ^ 1 * x 2 at this; rwa [pow_one] at this
    have x3 : o₁ y = (1 - y ^ 2) * x 3 := by have := g 3; change o₁ y = (1 - y ^ 2) ^ 1 * x 3 at this; rwa [pow_one] at this
    have x4 : v₂ y = (1 - y ^ 2) ^ 2 * x 4 / d := by rw [eq_div_iff hd, mul_comm]; exact g 4
    have x5 : u₂ y = (1 - y ^ 2) * x 5 := by have := g 5; change u₂ y = (1 - y ^ 2) ^ 1 * x 5 at this; rwa [pow_one] at this
    have x6 : o₂ y = (1 - y ^ 2) * x 6 := by have := g 6; change o₂ y = (1 - y ^ 2) ^ 1 * x 6 at this; rwa [pow_one] at this
    have x7 : o₀ y = (1 - y ^ 2) * x 7 := by have := g 7; change o₀ y = (1 - y ^ 2) ^ 1 * x 7 at this; rwa [pow_one] at this
    rw [hctl]
    simp only [form8, realForm, Form.val, ev_scale, ev_mul, hp₁.vv, hp₁.uu, hp₁.oo, hp₁.uv, hp₂.vv, hp₂.uu, hp₂.oo, hp₂.uv, hoo₀, hp.vv, hp.oo, hp.vo, ht2, ht3,
      hpe, hqv, hqo, D, D', densR, linkR, hψdef, h₁.div, h₂.div, x0, x1, x2, x3, x4, x5, x6, x7]
    push_cast
    field_simp
    ring
  have hD' : Continuous D' := by
    have h1 := continuous_ev (deriv p0)
    have h2 := continuous_ev p0
    have h3 := hz.continuous
    exact (h1.mul (h3.pow 2)).add (h2.mul ((continuous_const.mul h3).mul (continuous_const.mul hψ)))
  have hint : ∫ y in (-1 : ℝ)..1, D' y = (ev p0 1 - ev p0 (-1)) * c ^ 2 * I ^ 2 / 4 := by
    have h1 : ∀ y ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun y => ev p0 y * z y ^ 2) (D' y) y := by
      intro y _
      refine ((hasDerivAt_ev y p0).mul ((hz' y).pow 2)).congr_deriv ?_
      simp only [D', Pi.pow_apply]
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hD'.intervalIntegrable _ _), z1, z2]
    ring
  have hF := continuousOn_form (s := Icc (-1 : ℝ) 1) (x := fun i y => f i y / (1 - y ^ 2) ^ order8 i)
    (fun i => (continuous_div_wall (hf i).continuous (h0 i)).continuousOn) (form8 vv₁ uu₁ oo₁ uv₁ vv₂ uu₂ oo₂ uv₂ oo₀ p4 p2 p3 t2 t3 pe p0 qv qo)
  have hC := continuousOn_ctl (s := Icc (-1 : ℝ) 1) mult [0, 0, m, m, 0, m, m, Nat.mul 2 m] (c := cc) fun i => (hc i).continuousOn
  have huIcc : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  have hND : IntervalIntegrable (fun y => N * D y) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    refine ((hF.add hC).sub hD'.continuousOn).congr fun y hy => ?_
    have := e y (huIcc ▸ hy)
    change N * D y = _ + _ - D' y
    rw [this]; ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_add hND (hD'.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hint] at key
  have h2 : (ev p0 1 - ev p0 (-1)) * c ^ 2 * I ^ 2 / 4 ≤ N * (K * I ^ 2) := by
    have := mul_le_mul_of_nonneg_right hK (sq_nonneg I)
    linarith
  have h3 : 0 ≤ N * ((∫ y in (-1 : ℝ)..1, D y) + K * I ^ 2) := by linarith
  exact (mul_nonneg_iff_of_pos_left hN).1 h3

end ShearStability.Cert
