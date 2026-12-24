-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Weight
public import ShearStability.Pipe.Cert.Links

/-!
# The energy form on the kernel of one functional

For `m = 1` the form is nonnegative on the modes with `∫ r V dr = 0` far beyond the energy limit. The integral from `r` to the wall, divided by `r`, is one more
function with zeros at both ends.
-/

@[expose] public section

namespace ShearStability.Cert

open MeasureTheory Set Filter Topology Complex Row
open scoped ComplexConjugate Interval

/-- The energy of every mode with `m = 1` and `∫ r V dr = 0` is nonnegative. -/
def ModePosKer (ν : ℝ) (T Sx Sp : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ (U V W : ℝ → ℂ) (D : ℝ → ℝ), IsPipeMode a 1 U V W → (∫ r in (0 : ℝ)..1, (r : ℂ) * V r) = 0 → ContinuousOn D (Icc 0 1) →
    (∀ r ∈ Ioo (0 : ℝ) 1, r * D r = radForm ν T Sx Sp a 1 U V W r) → 0 ≤ ∫ r in (0 : ℝ)..1, D r

/-- `- (1 - r²)²` -/
noncomputable def mom2 : Row := cons 0 1 (cons 0 0 (cons 2 0 (cons 0 0 (cons 0 1 nil))))

noncomputable def rowsKer (A : ℕ) : List Lin := rowsOne A ++ [lin2 6 k31 0 mom2, lin2 7 k31 1 mom2]

noncomputable def checkKer (κ d A : ℕ) (B : Row) (G e : ℕ) (hs : List ℕ) (wt sx sp : Row) (C : Form) : Bool :=
  checkR 8 G e (4 * κ * d ^ 4) hs (ctlNums d ++ [0, 0]) [] (rowsKer A) (formOne κ d A B wt sx sp) C

/-- As `nonneg_of_family`, for functions that are differentiable inside only. -/
theorem nonneg_of_family_inside {mult : ℕ} {ms : List ℕ} {fl : List Bool} {rows₁ rows₂ : List Lin} {F₁ F₂ C : Form}
    (h₁ : Pointwise mult ms fl rows₁ F₁ C) (h₂ : Pointwise mult ms fl rows₂ F₂ C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    {f c : ℕ → ℝ → ℝ} {D : ℝ → ℝ} {N : ℝ} (hN : 0 < N) (hf : ∀ a, ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (f a) r) (hq : ∀ a, ContinuousOn (fun r => quo f r a) (Icc 0 1))
    (h0 : ∀ a, f a 0 = 0) (hfree : ∀ r, Free ms fun a => c a r) (hD : ContinuousOn D (Icc 0 1))
    (hrow : ∀ a, ∀ r ∈ Ioo (0 : ℝ) 1, s * Lin.val r (quo f r) (rowAt rows₁ a) + t * Lin.val r (quo f r) (rowAt rows₂ a) + fac fl r a * c a r =
      r * ((1 - r ^ 2) * deriv (f a) r / (1 - r ^ 2) ^ order a + 2 * order a * r * quo f r a))
    (hF : ∀ r ∈ Ioo (0 : ℝ) 1, s * Form.val r (quo f r) F₁ + t * Form.val r (quo f r) F₂ + ctl mult ms (fun a => c a r) ≤ N * (r * D r)) :
    0 ≤ ∫ r in (0 : ℝ)..1, D r := by
  have key : 0 ≤ ∫ r in (0 : ℝ)..1, N * D r := by
    refine integral_nonneg_of_two h₁ h₂ hs ht hst (x := fun a r => quo f r a) (c := c) hq (fun a => ?_) hfree (continuousOn_const.mul hD) (fun a r hr => ?_) fun r hr => ?_
    · simp only [quo, h0 a, zero_div]
    · have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
      refine (hasDerivAt_div_wall (hf a r hr).hasDerivAt (order a) hr').congr_deriv ?_
      have e := hrow a r hr
      change _ = (s * Lin.val r (quo f r) (rowAt rows₁ a) + t * Lin.val r (quo f r) (rowAt rows₂ a) + fac fl r a * c a r) / _
      rw [e]
      have h1 := hr.1.ne'
      change _ = r * ((1 - r ^ 2) * deriv (f a) r / (1 - r ^ 2) ^ order a + 2 * order a * r * (f a r / (1 - r ^ 2) ^ order a)) / _
      rw [mul_div_mul_left _ _ h1]
    · have := hF r hr
      linarith [this]
  rw [intervalIntegral.integral_const_mul] at key
  exact (mul_nonneg_iff_of_pos_left hN).1 key

variable {a : ℝ} {U V W g : ℝ → ℂ}

/-- The eight real functions. -/
noncomputable def funKer (d : ℝ) (U V W g : ℝ → ℂ) : ℕ → ℝ → ℝ
  | 6 => fun r => d * ((tail g r).re / r)
  | 7 => fun r => d * ((tail g r).im / r)
  | i => funOne d U V W i

/-- A function with a double zero at the axis, divided by `r`. -/
theorem continuousOn_div_axis {f : ℝ → ℝ} {f' : ℝ → ℝ} (hf : ∀ r, HasDerivAt f (f' r) r) (h0 : f 0 = 0) (h0' : f' 0 = 0) (h1 : ZeroNearOne f) (d : ℝ) :
    ContinuousOn (fun r => d * (f r / r) / (1 - r ^ 2) ^ 1) (Icc 0 1) := by
  have hc : Continuous fun r => f r / r := by
    refine continuous_iff_continuousAt.2 fun r => ?_
    rcases eq_or_ne r 0 with rfl | hr
    · rw [continuousAt_iff_punctured_nhds]
      have h := (hasDerivAt_iff_tendsto_slope_zero.1 (hf 0))
      rw [h0'] at h
      simp only [zero_add, h0, sub_zero, smul_eq_mul, div_zero] at h ⊢
      exact h.congr fun r => by rw [inv_mul_eq_div]
    · exact (hf r).continuousAt.div continuousAt_id hr
  obtain ⟨ρ, hρ, hz⟩ := h1
  have hc' : Continuous fun r => d * (f r / r) := continuous_const.mul hc
  exact continuousOn_div_one hc' ⟨ρ, hρ, fun y hy => by change d * (f y / y) = 0; rw [hz y hy, zero_div, mul_zero]⟩ 1

theorem ev_mom2 (r : ℝ) : ev mom2 r = -(1 - r ^ 2) ^ 2 := by simp only [mom2, ev_cons, ev_nil]; push_cast; ring
theorem ev_k31 (r : ℝ) : ev k31 r = 3 * r ^ 2 - 1 := by simp only [k31, ev_cons, ev_nil]; push_cast; ring

/-- The equation of the new function. -/
theorem row_ker {d r τ v : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (3 * r ^ 2 - 1) * (d * (τ / r) / (1 - r ^ 2) ^ 1) + -(1 - r ^ 2) ^ 2 * (d * (r * v) / (1 - r ^ 2) ^ 2) =
      r * ((1 - r ^ 2) * (d * ((-(r * v) * r - τ * 1) / r ^ 2)) / (1 - r ^ 2) ^ 1 + 2 * ((1 : ℕ) : ℝ) * r * (d * (τ / r) / (1 - r ^ 2) ^ 1)) := by
  have h2 := wall_ne hr
  have h3 := hr.1.ne'
  field_simp
  push_cast
  ring

/-- **The form on the kernel, for an interval of wave numbers.** -/
theorem modePosKer {κ d A₁ A₂ : ℕ} {B₁ B₂ : Row} {G₁ e₁ G₂ e₂ : ℕ} {hs₁ hs₂ : List ℕ} {wt sx sp : Row} {C : Form} {ν : ℝ} {T Sx Sp : ℝ → ℝ}
    (hn : PipeNums κ d ν T Sx Sp wt sx sp) (h₁ : checkKer κ d A₁ B₁ G₁ e₁ hs₁ wt sx sp C = true) (h₂ : checkKer κ d A₂ B₂ G₂ e₂ hs₂ wt sx sp C = true)
    {s t a : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (ha : d * a = s * A₁ + t * A₂) (hB : ∀ r, s * ev B₁ r + t * ev B₂ r ≤ (d * a) ^ 2) :
    ModePosKer ν T Sx Sp a := by
  intro U V W D h hker hD hr
  have hd : (0 : ℝ) < d := by exact_mod_cast hn.hd
  have hκ : (0 : ℝ) < κ := by exact_mod_cast hn.hκ
  have hν := hn.hν
  set g : ℝ → ℂ := fun r => (r : ℂ) * V r with hg
  have cg : Continuous g := Complex.continuous_ofReal.mul h.smooth_V.continuous
  have zg : ∃ ρ < 1, ∀ t, ρ ≤ t → g t = 0 := by
    obtain ⟨ρ, h1, h2⟩ := h.zero_V
    exact ⟨ρ, h1, fun t ht => by rw [hg]; change (t : ℂ) * V t = 0; rw [h2 t (ht.trans (le_abs_self t)), mul_zero]⟩
  have t0 : tail g 0 = 0 := hker
  have z1 := one_tail zg
  have dre := hasDerivAt_tail_re cg
  have dim := hasDerivAt_tail_im cg
  have gre : ∀ r : ℝ, (g r).re = r * (V r).re := fun r => Complex.re_ofReal_mul r (V r)
  have gim : ∀ r : ℝ, (g r).im = r * (V r).im := fun r => Complex.im_ofReal_mul r (V r)
  have q6 := continuousOn_div_axis dre (by rw [t0]; rfl) (by rw [gre]; simp) z1.1 d
  have q7 := continuousOn_div_axis dim (by rw [t0]; rfl) (by rw [gim]; simp) z1.2 d
  have key : ∀ i r, r ∈ Ioo (0 : ℝ) 1 → i < 6 → quo (funKer d U V W g) r i = quo (funOne d U V W) r i := fun i r _ hi => by
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
  refine nonneg_of_family_inside (pointwise_of_checkR h₁) (pointwise_of_checkR h₂) hs ht hst (f := funKer d U V W g) (c := ctlFun d U W) (N := κ * d ^ 4 / ν) (by positivity)
    (fun i r hr => ?_) (fun i => ?_) (fun i => ?_) (fun r => ?_) hD (fun i r hr => ?_) fun r hr' => ?_
  · have hh := fun j => ((contDiff_funOne h (d : ℝ) j).differentiable (by norm_num)) r
    match i with
    | 0 => exact hh 0
    | 1 => exact hh 1
    | 2 => exact hh 2
    | 3 => exact hh 3
    | 4 => exact hh 4
    | 5 => exact hh 5
    | 6 => exact (((dre r).div (hasDerivAt_id r) hr.1.ne').const_mul (d : ℝ)).differentiableAt
    | 7 => exact (((dim r).div (hasDerivAt_id r) hr.1.ne').const_mul (d : ℝ)).differentiableAt
    | j + 8 => exact hh (j + 8)
  · have hh := fun j => continuousOn_div_one (contDiff_funOne h (d : ℝ) j).continuous (zero_funOne h (d : ℝ) j).one (order j)
    match i with
    | 0 => exact hh 0
    | 1 => exact hh 1
    | 2 => exact hh 2
    | 3 => exact hh 3
    | 4 => exact hh 4
    | 5 => exact hh 5
    | 6 => exact q6
    | 7 => exact q7
    | j + 8 => exact hh (j + 8)
  · have hU := h.axis_U one_ne_zero
    have hVW := h.axis_one rfl
    have hr1 : (V 0).re + (W 0).re = 0 := by simpa using congrArg Complex.re hVW
    have hr2 : (V 0).im + (W 0).im = 0 := by simpa using congrArg Complex.im hVW
    match i with
    | 0 => simp [funKer, funOne]
    | 1 => simp [funKer, funOne]
    | 2 => simp [funKer, funOne, hU]
    | 3 => simp [funKer, funOne, hU]
    | 4 => simp [funKer, funOne, hr1]
    | 5 => simp [funKer, funOne, hr2]
    | 6 => simp [funKer]
    | 7 => simp [funKer]
    | j + 8 => rfl
  · have : d ^ 2 ≠ 0 := by have := hn.hd; positivity
    exact ⟨fun _ => rfl, fun _ => rfl, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num), fun h => absurd h this, fun h => absurd h this, fun _ => rfl, fun _ => rfl, trivial⟩
  · have one : ∀ X Y : ℝ, s * X + t * X + 1 * 0 = Y ↔ X = Y := fun X Y => by rw [← add_mul, hst, one_mul, one_mul, add_zero]
    match i with
    | 0 => exact rowOne_eq hd h hst ha 0 hr
    | 1 => exact rowOne_eq hd h hst ha 1 hr
    | 2 => exact rowOne_eq hd h hst ha 2 hr
    | 3 => exact rowOne_eq hd h hst ha 3 hr
    | 4 => exact rowOne_eq hd h hst ha 4 hr
    | 5 => exact rowOne_eq hd h hst ha 5 hr
    | 6 =>
      refine (one _ _).2 ?_
      have e : deriv (funKer d U V W g 6) r = d * ((-(r * (V r).re) * r - (tail g r).re * 1) / r ^ 2) := by
        have := (((dre r).div (hasDerivAt_id r) hr.1.ne').const_mul (d : ℝ)).deriv
        rw [gre] at this; exact this
      rw [e]
      refine Eq.trans ?_ (row_ker (d := d) (τ := (tail g r).re) (v := (V r).re) hr)
      change ev k31 r * _ + (ev mom2 r * _ + 0) = _
      rw [ev_k31, ev_mom2, add_zero]; rfl
    | 7 =>
      refine (one _ _).2 ?_
      have e : deriv (funKer d U V W g 7) r = d * ((-(r * (V r).im) * r - (tail g r).im * 1) / r ^ 2) := by
        have := (((dim r).div (hasDerivAt_id r) hr.1.ne').const_mul (d : ℝ)).deriv
        rw [gim] at this; exact this
      rw [e]
      refine Eq.trans ?_ (row_ker (d := d) (τ := (tail g r).im) (v := (V r).im) hr)
      change ev k31 r * _ + (ev mom2 r * _ + 0) = _
      rw [ev_k31, ev_mom2, add_zero]; rfl
    | j + 8 =>
      have e2 : deriv (fun _ : ℝ => (0 : ℝ)) r = 0 := deriv_const _ _
      change s * (0 : ℝ) + t * 0 + 1 * 0 = r * ((1 - r ^ 2) * deriv (fun _ => (0 : ℝ)) r / _ + 2 * _ * r * (0 / _))
      rw [e2]; simp
  · have key := formOne_le hn h hst ha hB hr'
    have e1 : ctl (4 * κ * d ^ 4) (ctlNums d ++ [0, 0]) (fun a => ctlFun d U W a r) = ctl (4 * κ * d ^ 4) (ctlNums d) (fun a => ctlFun d U W a r) := by
      simp [ctl, ctlNums]
    have e2 : ∀ (A : ℕ) (B : Row), Form.val r (quo (funKer d U V W g) r) (formOne κ d A B wt sx sp) = Form.val r (quo (funOne d U V W) r) (formOne κ d A B wt sx sp) := fun A B => by
      rw [formOne, val_sixForm, val_sixForm]; rfl
    rw [e1, e2, e2, hr r hr']
    exact key

theorem modePosKer_on {κ d A H p₁ n₁ p₂ n₂ G₁ e₁ G₂ e₂ : ℕ} {hs₁ hs₂ : List ℕ} {wt sx sp : Row} {C : Form} {ν : ℝ} {T Sx Sp : ℝ → ℝ} {a : ℝ}
    (hn : PipeNums κ d ν T Sx Sp wt sx sp) (h₁ : checkKer κ d A (cst p₁ n₁) G₁ e₁ hs₁ wt sx sp C = true)
    (h₂ : checkKer κ d (A + 2 * H) (cst p₂ n₂) G₂ e₂ hs₂ wt sx sp C = true) (hH : 0 < H) (h1 : p₁ + H ^ 2 = n₁ + A ^ 2) (h2 : p₂ + H ^ 2 = n₂ + (A + 2 * H) ^ 2)
    (lo : (A : ℝ) ≤ d * a) (hi : d * a ≤ (A + 2 * H : ℕ)) : ModePosKer ν T Sx Sp a := by
  obtain ⟨s, t, a1, a2, a3, a4, a5⟩ := interval_exists hH h1 h2 lo hi
  exact modePosKer hn h₁ h₂ a1 a2 a3 a4 a5

end ShearStability.Cert
