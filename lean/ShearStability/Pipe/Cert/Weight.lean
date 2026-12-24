-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Modes

/-!
# The energy of a wavevector with a weight

For the wavevectors of the functional the form contains the product `Re (conj z ℓ) / 2` of two integrals `z = ∫ g`, `ℓ = ∫ k` over the radius. With
`z(r) = ∫_r^1 g` the product is the integral of `Re (conj g(r) ℓ(r) + conj z(r) k(r)) / 2`, a form in the variables of the mode and in `r z(r)`, `r ℓ(r)`, and these two
satisfy linear equations. So the check of a single mode applies, with ten real variables.
-/

@[expose] public section

open MeasureTheory Set Complex
open scoped ComplexConjugate

namespace ShearStability.Cert

open Row

/-- A linear functional of a mode, before the integration. -/
noncomputable def pairing (Zu Zv Zp : ℝ → ℂ) (U V W : ℝ → ℂ) (r : ℝ) : ℂ := conj (Zu r) * (-I * U r) + conj (Zv r) * (r * V r) + conj (Zp r) * (V r + W r)

/-- The energy with the product of two functionals is nonnegative. -/
def ModePosW (ν : ℝ) (T Sx Sp : ℝ → ℝ) (a : ℝ) (Zu Zv Zp Lu Lv Lp : ℝ → ℂ) : Prop :=
  ∀ (U V W : ℝ → ℂ) (D : ℝ → ℝ), IsPipeMode a 1 U V W → ContinuousOn D (Icc 0 1) → (∀ r ∈ Ioo (0 : ℝ) 1, r * D r = radForm ν T Sx Sp a 1 U V W r) →
    0 ≤ (∫ r in (0 : ℝ)..1, D r) + 1 / 2 * (conj (∫ r in (0 : ℝ)..1, pairing Zu Zv Zp U V W r) * ∫ r in (0 : ℝ)..1, pairing Lu Lv Lp U V W r).re

/-! ## Linear forms as data -/

/-- `p L`, followed by `M` -/
noncomputable def Lin.smul (p : Row) (L M : Lin) : Lin := Lin.rec (motive := fun _ => Lin) M (fun c q _ ih => .cons c (mul p q) ih) L

/-- `p L x_b`, followed by `F` -/
noncomputable def Lin.toForm (p : Row) (b : ℕ) (L : Lin) (F : Form) : Form := Lin.rec (motive := fun _ => Form) F (fun c q _ ih => .cons c b (mul p q) ih) L

theorem val_smul (r : ℝ) (x : ℕ → ℝ) (p : Row) (M : Lin) : ∀ L : Lin, Lin.val r x (Lin.smul p L M) = ev p r * Lin.val r x L + Lin.val r x M
  | .nil => by change Lin.val r x M = _ * 0 + _; ring
  | .cons c q L => by
    change ev (mul p q) r * x c + Lin.val r x (Lin.smul p L M) = _
    rw [val_smul r x p M L, ev_mul, Lin.val]; ring

theorem val_toForm (r : ℝ) (x : ℕ → ℝ) (p : Row) (b : ℕ) (F : Form) : ∀ L : Lin, Form.val r x (Lin.toForm p b L F) = ev p r * Lin.val r x L * x b + Form.val r x F
  | .nil => by change Form.val r x F = _ * 0 * _ + _; ring
  | .cons c q L => by
    change ev (mul p q) r * (x c * x b) + Form.val r x (Lin.toForm p b L F) = _
    rw [val_toForm r x p b F L, ev_mul, Lin.val]; ring

/-- Six rows: the real and imaginary parts of the coefficients of `U`, `V`, `V + W`. -/
structure Six : Type where
  ur : Row
  ui : Row
  vr : Row
  vi : Row
  pr : Row
  pi : Row

/-- The real and the imaginary part of the functional, divided by `1 - r²`. -/
noncomputable def linRe (z : Six) : Lin :=
  .cons 2 z.ur <| .cons 3 z.ui <| .cons 0 (mul om1 z.vr) <| .cons 1 (mul om1 z.vi) <| .cons 4 z.pr <| .cons 5 z.pi .nil
noncomputable def linIm (z : Six) : Lin :=
  .cons 3 z.ur <| .cons 2 (scale 0 1 z.ui) <| .cons 1 (mul om1 z.vr) <| .cons 0 (scale 0 1 (mul om1 z.vi)) <| .cons 5 z.pr <| .cons 4 (scale 0 1 z.pi) .nil

/-- `- r² (1 - r²)` -/
noncomputable def kz : Row := cons 0 0 (cons 0 0 (cons 0 1 (cons 0 0 (cons 1 0 nil))))

noncomputable def rowsTen (A : ℕ) (z l : Six) : List Lin :=
  rowsOne A ++ [.cons 6 k11 (Lin.smul kz (linRe z) .nil), .cons 7 k11 (Lin.smul kz (linIm z) .nil), .cons 8 k11 (Lin.smul kz (linRe l) .nil),
    .cons 9 k11 (Lin.smul kz (linIm l) .nil)]

noncomputable def formTen (κ d A n₀ : ℕ) (B wt sx sp : Row) (z l : Six) : Form :=
  Lin.toForm (scale n₀ 0 om2) 8 (linRe z) <| Lin.toForm (scale n₀ 0 om2) 9 (linIm z) <| Lin.toForm (scale n₀ 0 om2) 6 (linRe l) <|
    Lin.toForm (scale n₀ 0 om2) 7 (linIm l) <| formOne κ d A B wt sx sp

noncomputable def checkTen (κ d A n₀ : ℕ) (B : Row) (G e : ℕ) (ss hs : List ℕ) (wt sx sp : Row) (z l : Six) (C : Form) : Bool :=
  checkS 10 G e (4 * κ * d ^ 4) ss hs (ctlNums d ++ [0, 0, 0, 0]) [] (rowsTen A z l) (formTen κ d A n₀ B wt sx sp z l) C

/-- The rows are the coefficients, multiplied by `M`. -/
structure SixNums (d : ℕ) (M : ℝ) (Zu Zv Zp : ℝ → ℂ) (z : Six) : Prop where
  ur : ∀ r, ev z.ur r = M * d * (Zu r).re
  ui : ∀ r, ev z.ui r = M * d * (Zu r).im
  vr : ∀ r, ev z.vr r = M * (Zv r).re
  vi : ∀ r, ev z.vi r = M * (Zv r).im
  pr : ∀ r, ev z.pr r = M * (Zp r).re
  pi : ∀ r, ev z.pi r = M * (Zp r).im

/-! ## The integral from `r` to the wall -/

/-- `∫_r^1 g` -/
noncomputable def tail (g : ℝ → ℂ) (r : ℝ) : ℂ := ∫ t in r..1, g t

variable {g k : ℝ → ℂ}

theorem hasDerivAt_tail (hg : Continuous g) (r : ℝ) : HasDerivAt (tail g) (-g r) r :=
  intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

theorem contDiff_tail (hg : Continuous g) : ContDiff ℝ 1 (tail g) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r => (hasDerivAt_tail hg r).differentiableAt, ?_⟩
  rw [funext fun r => (hasDerivAt_tail hg r).deriv]
  exact hg.neg

theorem tail_eq_zero {ρ : ℝ} (h : ∀ t, ρ ≤ t → g t = 0) {r : ℝ} (hr : ρ ≤ r) (h1 : ρ < 1) : tail g r = 0 := by
  rw [tail, intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  intro t ht
  refine h t ?_
  rcases le_total r 1 with h2 | h2
  · rw [uIcc_of_le h2] at ht; exact hr.trans ht.1
  · rw [uIcc_of_ge h2] at ht; exact h1.le.trans ht.1

/-- The product of two integrals as one integral. -/
theorem integral_product (hg : Continuous g) (hk : Continuous k) :
    ∫ r in (0 : ℝ)..1, (conj (g r) * tail k r + conj (tail g r) * k r).re = (conj (∫ r in (0 : ℝ)..1, g r) * ∫ r in (0 : ℝ)..1, k r).re := by
  have cg := (contDiff_tail hg).continuous
  have ck := (contDiff_tail hk).continuous
  have hd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r => (conj (tail g r) * tail k r).re) (-(conj (g r) * tail k r + conj (tail g r) * k r).re) r := fun r _ => by
    have h1 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_tail hg r)).mul (hasDerivAt_tail hk r)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h1
    refine h2.congr_deriv ?_
    simp [Complex.conjCLE_apply]
    ring
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by
    refine (Complex.continuous_re.comp ?_).neg
    exact ((Complex.continuous_conj.comp hg).mul ck).add ((Complex.continuous_conj.comp cg).mul hk)) _ _)
  rw [intervalIntegral.integral_neg] at h3
  have h4 : ∀ f : ℝ → ℂ, tail f 1 = 0 := fun f => intervalIntegral.integral_same
  rw [h4, h4] at h3
  simp only [mul_zero, Complex.zero_re, zero_sub, neg_inj] at h3
  exact h3

/-! ## Soundness -/

variable {a : ℝ} {U V W : ℝ → ℂ}

/-- The ten real functions. -/
noncomputable def funTen (d M M' : ℝ) (U V W g k : ℝ → ℂ) : ℕ → ℝ → ℝ
  | 6 => fun r => M * d * (r * (tail g r).re)
  | 7 => fun r => M * d * (r * (tail g r).im)
  | 8 => fun r => M' * d * (r * (tail k r).re)
  | 9 => fun r => M' * d * (r * (tail k r).im)
  | i => funOne d U V W i

theorem hasDerivAt_tail_re (hg : Continuous g) (r : ℝ) : HasDerivAt (fun r => (tail g r).re) (-(g r).re) r :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_tail hg r)).congr_deriv (by simp)
theorem hasDerivAt_tail_im (hg : Continuous g) (r : ℝ) : HasDerivAt (fun r => (tail g r).im) (-(g r).im) r :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_tail hg r)).congr_deriv (by simp)

theorem one_const_mul {f : ℝ → ℝ} (c : ℝ) (h : ZeroNearOne f) : ZeroNearOne fun r => c * (r * f r) := by
  obtain ⟨ρ, h1, h2⟩ := h
  exact ⟨ρ, h1, fun y hy => by simp [h2 y hy]⟩

theorem one_tail (h : ∃ ρ < 1, ∀ t, ρ ≤ t → g t = 0) : ZeroNearOne (fun r => (tail g r).re) ∧ ZeroNearOne (fun r => (tail g r).im) := by
  obtain ⟨ρ, h1, h2⟩ := h
  exact ⟨⟨ρ, h1, fun y hy => by simp [tail_eq_zero h2 hy h1]⟩, ⟨ρ, h1, fun y hy => by simp [tail_eq_zero h2 hy h1]⟩⟩

theorem continuous_pairing {Zu Zv Zp : ℝ → ℂ} (hu : Continuous Zu) (hv : Continuous Zv) (hp : Continuous Zp) (h : IsPipeMode a 1 U V W) : Continuous (pairing Zu Zv Zp U V W) := by
  have c1 := h.smooth_U.continuous
  have c2 := h.smooth_V.continuous
  have c3 := h.smooth_W.continuous
  unfold pairing
  fun_prop

theorem pairing_zero (Zu Zv Zp : ℝ → ℂ) (h : IsPipeMode a 1 U V W) : ∃ ρ < 1, ∀ t, ρ ≤ t → pairing Zu Zv Zp U V W t = 0 := by
  obtain ⟨ρ₁, h1, h2⟩ := h.zero_U
  obtain ⟨ρ₂, h3, h4⟩ := h.zero_V
  obtain ⟨ρ₃, h5, h6⟩ := h.zero_W
  refine ⟨max ρ₁ (max ρ₂ ρ₃), max_lt h1 (max_lt h3 h5), fun t ht => ?_⟩
  have ht' := ht.trans (le_abs_self t)
  rw [pairing, h2 t ((le_max_left _ _).trans ht'), h4 t (((le_max_left _ _).trans (le_max_right _ _)).trans ht'),
    h6 t (((le_max_right _ _).trans (le_max_right _ _)).trans ht')]
  simp

/-- The values of the linear forms. -/
theorem val_lin {d : ℕ} (hd : 0 < (d : ℝ)) {M : ℝ} {Zu Zv Zp : ℝ → ℂ} {z : Six} (hz : SixNums d M Zu Zv Zp z) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    M * d * (pairing Zu Zv Zp U V W r).re = (1 - r ^ 2) * Lin.val r (quo (funOne d U V W) r) (linRe z) ∧
    M * d * (pairing Zu Zv Zp U V W r).im = (1 - r ^ 2) * Lin.val r (quo (funOne d U V W) r) (linIm z) := by
  have h2 := wall_ne hr
  constructor
  · simp only [linRe, Lin.val, ev_mul, ev_om1, hz.ur, hz.ui, hz.vr, hz.vi, hz.pr, hz.pi, quo, funOne, order, pairing, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    ring
  · simp only [linIm, Lin.val, ev_mul, ev_scale, ev_om1, hz.ur, hz.ui, hz.vr, hz.vi, hz.pr, hz.pi, quo, funOne, order, pairing, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    push_cast
    field_simp
    ring

theorem contDiff_funTen (h : IsPipeMode a 1 U V W) (hg : Continuous g) (hk : Continuous k) (d M M' : ℝ) : ∀ i, ContDiff ℝ 1 (funTen d M M' U V W g k i) := fun i => by
  have key : ∀ {f : ℝ → ℝ} (c : ℝ), ContDiff ℝ 1 f → ContDiff ℝ 1 fun r => c * (r * f r) := fun c hf => contDiff_const.mul (contDiff_id.mul hf)
  match i with
  | 0 => exact contDiff_funOne h d 0
  | 1 => exact contDiff_funOne h d 1
  | 2 => exact contDiff_funOne h d 2
  | 3 => exact contDiff_funOne h d 3
  | 4 => exact contDiff_funOne h d 4
  | 5 => exact contDiff_funOne h d 5
  | 6 => exact key _ (contDiff_re (contDiff_tail hg))
  | 7 => exact key _ (contDiff_im (contDiff_tail hg))
  | 8 => exact key _ (contDiff_re (contDiff_tail hk))
  | 9 => exact key _ (contDiff_im (contDiff_tail hk))
  | i + 10 => exact contDiff_const

theorem zero_funTen (h : IsPipeMode a 1 U V W) (hg : ∃ ρ < 1, ∀ t, ρ ≤ t → g t = 0) (hk : ∃ ρ < 1, ∀ t, ρ ≤ t → k t = 0) (d M M' : ℝ) :
    ∀ i, ZeroNearOne (funTen d M M' U V W g k i) := fun i => by
  match i with
  | 0 => exact (zero_funOne h d 0).one
  | 1 => exact (zero_funOne h d 1).one
  | 2 => exact (zero_funOne h d 2).one
  | 3 => exact (zero_funOne h d 3).one
  | 4 => exact (zero_funOne h d 4).one
  | 5 => exact (zero_funOne h d 5).one
  | 6 => exact one_const_mul _ (one_tail hg).1
  | 7 => exact one_const_mul _ (one_tail hg).2
  | 8 => exact one_const_mul _ (one_tail hk).1
  | 9 => exact one_const_mul _ (one_tail hk).2
  | i + 10 => exact ⟨0, one_pos, fun _ _ => rfl⟩

theorem axis_funTen (h : IsPipeMode a 1 U V W) (d M M' : ℝ) : ∀ i, funTen d M M' U V W g k i 0 = 0 := fun i => by
  have hU := h.axis_U one_ne_zero
  have hVW := h.axis_one rfl
  have hr1 : (V 0).re + (W 0).re = 0 := by simpa using congrArg Complex.re hVW
  have hr2 : (V 0).im + (W 0).im = 0 := by simpa using congrArg Complex.im hVW
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp [funTen, funOne, hU, hr1, hr2]
  | i + 10 => rfl

/-- The equation of an integral from `r` to the wall. -/
theorem row_tail {c r y y' G L : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hG : c * G = (1 - r ^ 2) * L) (hy' : y' = -G) :
    (r ^ 2 + 1) * (c * (r * y) / (1 - r ^ 2) ^ 1) + -(r ^ 2 * (1 - r ^ 2)) * L =
      r * ((1 - r ^ 2) * (c * (y + r * y')) / (1 - r ^ 2) ^ 1 + 2 * (1 : ℕ) * r * (c * (r * y) / (1 - r ^ 2) ^ 1)) := by
  have h2 := wall_ne hr
  subst hy'
  have e : c * (y + r * -G) = c * y - r * ((1 - r ^ 2) * L) := by rw [← hG]; ring
  rw [e]
  field_simp
  push_cast
  ring

theorem ev_kz (r : ℝ) : ev kz r = -(r ^ 2 * (1 - r ^ 2)) := by simp only [kz, ev_cons, ev_nil]; push_cast; ring
theorem ev_k11 (r : ℝ) : ev k11 r = r ^ 2 + 1 := by simp only [k11, ev_cons, ev_nil]; push_cast; ring

/-- **One wavevector with a weight.** -/
theorem modePosW_of_check {κ d A n₀ G e : ℕ} {ss hs : List ℕ} {B wt sx sp : Row} {z l : Six} {C : Form} {ν M M' : ℝ} {T Sx Sp : ℝ → ℝ} {Zu Zv Zp Lu Lv Lp : ℝ → ℂ}
    (hn : PipeNums κ d ν T Sx Sp wt sx sp) (hz : SixNums d M Zu Zv Zp z) (hl : SixNums d M' Lu Lv Lp l) (hM : 0 < M) (hM' : 0 < M')
    (cZ : Continuous Zu ∧ Continuous Zv ∧ Continuous Zp) (cL : Continuous Lu ∧ Continuous Lv ∧ Continuous Lp) (h : checkTen κ d A n₀ B G e ss hs wt sx sp z l C = true)
    (ha : d * a = A) (hB : ∀ r, ev B r ≤ (A : ℝ) ^ 2) (hn₀ : 2 * n₀ * M * M' * ν = κ * d ^ 2) : ModePosW ν T Sx Sp a Zu Zv Zp Lu Lv Lp := by
  intro U V W D hX hD hr
  have hd : (0 : ℝ) < d := by exact_mod_cast hn.hd
  have hκ : (0 : ℝ) < κ := by exact_mod_cast hn.hκ
  have hν := hn.hν
  have ha' : d * a = 1 * (A : ℝ) + 0 * A := by rw [ha]; ring
  set g := pairing Zu Zv Zp U V W with hg
  set k := pairing Lu Lv Lp U V W with hk
  have cg : Continuous g := continuous_pairing cZ.1 cZ.2.1 cZ.2.2 hX
  have ck : Continuous k := continuous_pairing cL.1 cL.2.1 cL.2.2 hX
  have c1 := (contDiff_tail cg).continuous
  have c2 := (contDiff_tail ck).continuous
  have cQ : Continuous fun r => (conj (g r) * tail k r + conj (tail g r) * k r).re :=
    Complex.continuous_re.comp (((Complex.continuous_conj.comp cg).mul c2).add ((Complex.continuous_conj.comp c1).mul ck))
  have e : (∫ r in (0 : ℝ)..1, D r) + 1 / 2 * (conj (∫ r in (0 : ℝ)..1, g r) * ∫ r in (0 : ℝ)..1, k r).re =
      ∫ r in (0 : ℝ)..1, (D r + 1 / 2 * (conj (g r) * tail k r + conj (tail g r) * k r).re) := by
    have i2 : IntervalIntegrable (fun r => 1 / 2 * (conj (g r) * tail k r + conj (tail g r) * k r).re) volume 0 1 := (continuous_const.mul cQ).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])) i2,
      intervalIntegral.integral_const_mul, integral_product cg ck]
  rw [e]
  refine nonneg_of_family (pointwise_of_checkS h) (pointwise_of_checkS h) zero_le_one le_rfl (add_zero 1) (f := funTen d M M' U V W g k) (c := ctlFun d U W) (N := κ * d ^ 4 / ν) (by positivity)
    (contDiff_funTen hX cg ck d M M') (zero_funTen hX (pairing_zero _ _ _ hX) (pairing_zero _ _ _ hX) d M M') (axis_funTen hX d M M') (fun r => ?_)
    (hD.add (continuous_const.mul cQ).continuousOn) (fun i r hr => ?_) fun r hr' => ?_
  · have : d ^ 2 ≠ 0 := by have := hn.hd; positivity
    exact ⟨fun _ => rfl, fun _ => rfl, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num), fun h => absurd h this, fun h => absurd h this, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, trivial⟩
  · have one : ∀ X Y : ℝ, 1 * X + 0 * X + 1 * 0 = Y ↔ X = Y := fun X Y => by rw [one_mul, zero_mul, one_mul, add_zero, add_zero]
    obtain ⟨g1, g2⟩ := val_lin (U := U) (V := V) (W := W) hd hz hr
    obtain ⟨k1, k2⟩ := val_lin (U := U) (V := V) (W := W) hd hl hr
    have dre : ∀ {q : ℝ → ℂ} (c : ℝ), Continuous q → deriv (fun r => c * (r * (tail q r).re)) r = c * ((tail q r).re + r * -(q r).re) := fun c hq =>
      ((((hasDerivAt_id r).mul (hasDerivAt_tail_re hq r)).const_mul c).congr_deriv (by simp)).deriv
    have dim : ∀ {q : ℝ → ℂ} (c : ℝ), Continuous q → deriv (fun r => c * (r * (tail q r).im)) r = c * ((tail q r).im + r * -(q r).im) := fun c hq =>
      ((((hasDerivAt_id r).mul (hasDerivAt_tail_im hq r)).const_mul c).congr_deriv (by simp)).deriv
    have row : ∀ (j : ℕ) (L : Lin), Lin.val r (quo (funTen d M M' U V W g k) r) (.cons j k11 (Lin.smul kz L .nil)) =
        (r ^ 2 + 1) * quo (funTen d M M' U V W g k) r j + -(r ^ 2 * (1 - r ^ 2)) * Lin.val r (quo (funTen d M M' U V W g k) r) L := fun j L => by
      rw [Lin.val, val_smul, ev_kz, ev_k11, Lin.val, add_zero]
    match i with
    | 0 => exact rowOne_eq hd hX (add_zero 1) ha' 0 hr
    | 1 => exact rowOne_eq hd hX (add_zero 1) ha' 1 hr
    | 2 => exact rowOne_eq hd hX (add_zero 1) ha' 2 hr
    | 3 => exact rowOne_eq hd hX (add_zero 1) ha' 3 hr
    | 4 => exact rowOne_eq hd hX (add_zero 1) ha' 4 hr
    | 5 => exact rowOne_eq hd hX (add_zero 1) ha' 5 hr
    | 6 =>
      refine (one _ _).2 ((row 6 _).trans ((row_tail hr g1 rfl).trans ?_))
      rw [show funTen d M M' U V W g k 6 = fun r => M * d * (r * (tail g r).re) from rfl, dre _ cg]; rfl
    | 7 =>
      refine (one _ _).2 ((row 7 _).trans ((row_tail hr g2 rfl).trans ?_))
      rw [show funTen d M M' U V W g k 7 = fun r => M * d * (r * (tail g r).im) from rfl, dim _ cg]; rfl
    | 8 =>
      refine (one _ _).2 ((row 8 _).trans ((row_tail hr k1 rfl).trans ?_))
      rw [show funTen d M M' U V W g k 8 = fun r => M' * d * (r * (tail k r).re) from rfl, dre _ ck]; rfl
    | 9 =>
      refine (one _ _).2 ((row 9 _).trans ((row_tail hr k2 rfl).trans ?_))
      rw [show funTen d M M' U V W g k 9 = fun r => M' * d * (r * (tail k r).im) from rfl, dim _ ck]; rfl
    | i + 10 =>
      have e2 : deriv (fun _ : ℝ => (0 : ℝ)) r = 0 := deriv_const _ _
      change 1 * (0 : ℝ) + 0 * 0 + 1 * 0 = r * ((1 - r ^ 2) * deriv (fun _ => (0 : ℝ)) r / _ + 2 * _ * r * (0 / _))
      rw [e2]; simp
  · have h2 := wall_ne hr'
    have key := formOne_le hn hX (add_zero 1) ha' (B₁ := B) (B₂ := B) (fun r => by rw [ha, one_mul, zero_mul, add_zero]; exact hB r) hr'
    obtain ⟨g1, g2⟩ := val_lin (U := U) (V := V) (W := W) hd hz hr'
    obtain ⟨k1, k2⟩ := val_lin (U := U) (V := V) (W := W) hd hl hr'
    rw [zero_mul, add_zero, one_mul] at key ⊢
    have e1 : ctl (4 * κ * d ^ 4) (ctlNums d ++ [0, 0, 0, 0]) (fun a => ctlFun d U W a r) = ctl (4 * κ * d ^ 4) (ctlNums d) (fun a => ctlFun d U W a r) := by
      simp [ctl, ctlNums]
    rw [e1, formTen, val_toForm, val_toForm, val_toForm, val_toForm]
    have e2 : Form.val r (quo (funTen d M M' U V W g k) r) (formOne κ d A B wt sx sp) = Form.val r (quo (funOne d U V W) r) (formOne κ d A B wt sx sp) := by
      rw [formOne, val_sixForm, val_sixForm]; rfl
    have e3 : ∀ y : Six, Lin.val r (quo (funTen d M M' U V W g k) r) (linRe y) = Lin.val r (quo (funOne d U V W) r) (linRe y) := fun y => rfl
    have e4 : ∀ y : Six, Lin.val r (quo (funTen d M M' U V W g k) r) (linIm y) = Lin.val r (quo (funOne d U V W) r) (linIm y) := fun y => rfl
    rw [e2, e3, e3, e4, e4]
    have x6 : (1 - r ^ 2) * quo (funTen d M M' U V W g k) r 6 = M * d * (r * (tail g r).re) := by simp only [quo, funTen, order]; field_simp
    have x7 : (1 - r ^ 2) * quo (funTen d M M' U V W g k) r 7 = M * d * (r * (tail g r).im) := by simp only [quo, funTen, order]; field_simp
    have x8 : (1 - r ^ 2) * quo (funTen d M M' U V W g k) r 8 = M' * d * (r * (tail k r).re) := by simp only [quo, funTen, order]; field_simp
    have x9 : (1 - r ^ 2) * quo (funTen d M M' U V W g k) r 9 = M' * d * (r * (tail k r).im) := by simp only [quo, funTen, order]; field_simp
    have big : κ * d ^ 4 / ν * (r * (D r + 1 / 2 * (conj (g r) * tail k r + conj (tail g r) * k r).re)) = κ * d ^ 4 / ν * radForm ν T Sx Sp a 1 U V W r +
        n₀ * ((M * d * (g r).re) * (M' * d * (r * (tail k r).re)) + (M * d * (g r).im) * (M' * d * (r * (tail k r).im)) +
          (M' * d * (k r).re) * (M * d * (r * (tail g r).re)) + (M' * d * (k r).im) * (M * d * (r * (tail g r).im))) := by
      rw [← hr r hr']
      simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      have : (κ : ℝ) = 2 * n₀ * M * M' * ν / d ^ 2 := by rw [hn₀]; field_simp
      rw [this]; field_simp; ring
    rw [big, g1, g2, k1, k2, ← x6, ← x7, ← x8, ← x9]
    simp only [ev_scale, ev_om2]
    push_cast
    linarith

end ShearStability.Cert
