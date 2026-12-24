-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Near
public import ShearStability.Pipe.Strain
public import ShearStability.Concrete.WallCutoff

/-!
# Fields of one wavevector that vanish at the wall

If the three functions of the profile are zero at the wall, the field agrees outside thin layers with test fields, and the differences stay bounded, also those of the
gradients. The same holds for a mean flow along the axis.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Filter Topology Pipe Fourier Cert Complex
open scoped ContDiff ComplexConjugate

/-! ## The cut-off -/

theorem exists_bound_smoothTransition_two : ∃ K, 0 ≤ K ∧ ∀ t, |deriv Real.smoothTransition t| ≤ K ∧ |deriv (deriv Real.smoothTransition) t| ≤ K := by
  obtain ⟨K₁, h1, h2⟩ := exists_bound_deriv_smoothTransition
  have c1 : ContDiff ℝ 1 (deriv Real.smoothTransition) := by
    have := (contDiff_infty_iff_deriv.1 (Real.smoothTransition.contDiff (n := ⊤))).2
    exact this.of_le (by simp)
  obtain ⟨K₂, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (c1.continuous_deriv le_rfl).continuousOn
  refine ⟨K₁ + max K₂ 0, by positivity, fun t => ⟨(h2 t).trans (le_add_of_nonneg_right (le_max_right _ _)), ?_⟩⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact ((hK t ht).trans (le_max_left _ _)).trans (le_add_of_nonneg_left h1)
  have hzero : deriv (deriv Real.smoothTransition) t = 0 := by
    rcases lt_or_ge t 0 with h | h
    · have hev : deriv Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with r hr
        have : Real.smoothTransition =ᶠ[𝓝 r] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds hr] with q hq using Real.smoothTransition.zero_of_nonpos (le_of_lt hq)
        rw [this.deriv_eq, deriv_const]
      rw [hev.deriv_eq, deriv_const]
    · have h1 : 1 < t := not_le.1 fun h' => ht ⟨h, h'⟩
      have hev : deriv Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds h1] with r hr
        have : Real.smoothTransition =ᶠ[𝓝 r] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds hr] with q hq using Real.smoothTransition.one_of_one_le (le_of_lt hq)
        rw [this.deriv_eq, deriv_const]
      rw [hev.deriv_eq, deriv_const]
  rw [hzero, abs_zero]; positivity

/-- A cut-off with its derivatives. -/
structure IsCut (K δ : ℝ) (c c₁ c₂ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ c
  smooth₁ : ContDiff ℝ ∞ c₁
  der : ∀ s, HasDerivAt c (c₁ s) s
  der₁ : ∀ s, HasDerivAt c₁ (c₂ s) s
  mem : ∀ s, c s ∈ Icc (0 : ℝ) 1
  inner : ∀ s < 1 - δ, c s = 1 ∧ c₁ s = 0 ∧ c₂ s = 0
  outer : ∀ s, 1 - δ / 2 ≤ s → c s = 0 ∧ c₁ s = 0
  bound : ∀ s ≤ 1, |c₁ s| * (1 - s) ≤ K ∧ |c₂ s| * (1 - s) ^ 2 ≤ K

theorem exists_isCut : ∃ K, 0 ≤ K ∧ ∀ δ > 0, ∃ c c₁ c₂, IsCut K δ c c₁ c₂ := by
  obtain ⟨K, hK, hb⟩ := exists_bound_smoothTransition_two
  have s0 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have s1 : ContDiff ℝ ∞ (deriv Real.smoothTransition) := (contDiff_infty_iff_deriv.1 s0).2
  refine ⟨4 * K, by positivity, fun δ hδ => ?_⟩
  set τ := Real.smoothTransition
  have hl : ∀ s, HasDerivAt (fun s : ℝ => 2 * ((1 - s) / δ) - 1) (-(2 / δ)) s := fun s =>
    ((((hasDerivAt_id s).const_sub 1).div_const δ).const_mul 2 |>.sub_const 1).congr_deriv (by ring)
  have sl : ContDiff ℝ ∞ fun s : ℝ => 2 * ((1 - s) / δ) - 1 := by fun_prop
  have d0 : ∀ s, HasDerivAt (fun s => τ (2 * ((1 - s) / δ) - 1)) (-(2 / δ) * deriv τ (2 * ((1 - s) / δ) - 1)) s := fun s =>
    (((s0.differentiable (by simp) _).hasDerivAt).comp s (hl s)).congr_deriv (by ring)
  have d1 : ∀ s, HasDerivAt (fun s => -(2 / δ) * deriv τ (2 * ((1 - s) / δ) - 1)) (-(2 / δ) * (-(2 / δ) * deriv (deriv τ) (2 * ((1 - s) / δ) - 1))) s := fun s =>
    ((((s1.differentiable (by simp) _).hasDerivAt).comp s (hl s)).const_mul _).congr_deriv (by ring)
  -- outside `[0, 1]` the derivatives of the transition vanish
  have low : ∀ t ≤ 0, τ t = 0 ∧ deriv τ t = 0 := fun t ht => by
    refine ⟨Real.smoothTransition.zero_of_nonpos ht, ?_⟩
    have hz : ∀ q ∈ Iio (0 : ℝ), deriv τ q = 0 := fun q hq => by
      have : τ =ᶠ[𝓝 q] fun _ => 0 := by filter_upwards [Iio_mem_nhds hq] with r hr using Real.smoothTransition.zero_of_nonpos (le_of_lt hr)
      rw [this.deriv_eq, deriv_const]
    have hc : IsClosed {q | deriv τ q = 0} := isClosed_eq s1.continuous continuous_const
    have : closure (Iio (0 : ℝ)) ⊆ {q | deriv τ q = 0} := hc.closure_subset_iff.2 hz
    rw [closure_Iio] at this
    exact this ht
  have high : ∀ t, 1 < t → τ t = 1 ∧ deriv τ t = 0 ∧ deriv (deriv τ) t = 0 := fun t ht => by
    have hz : ∀ q, 1 < q → deriv τ q = 0 := fun q hq => by
      have : τ =ᶠ[𝓝 q] fun _ => 1 := by filter_upwards [Ioi_mem_nhds hq] with r hr using Real.smoothTransition.one_of_one_le (le_of_lt hr)
      rw [this.deriv_eq, deriv_const]
    refine ⟨Real.smoothTransition.one_of_one_le ht.le, hz t ht, ?_⟩
    have : deriv τ =ᶠ[𝓝 t] fun _ => 0 := by filter_upwards [Ioi_mem_nhds ht] with r hr using hz r hr
    rw [this.deriv_eq, deriv_const]
  have big : ∀ s < 1 - δ, 1 < 2 * ((1 - s) / δ) - 1 := fun s hs => by
    have : 1 < (1 - s) / δ := by rw [lt_div_iff₀ hδ]; linarith
    linarith
  refine ⟨fun s => τ (2 * ((1 - s) / δ) - 1), fun s => -(2 / δ) * deriv τ (2 * ((1 - s) / δ) - 1),
    fun s => -(2 / δ) * (-(2 / δ) * deriv (deriv τ) (2 * ((1 - s) / δ) - 1)), s0.comp sl, contDiff_const.mul (s1.comp sl), d0, d1,
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := high _ (big s hs)
    simp only [h1, h2, h3, mul_zero, and_self]
  · have : 2 * ((1 - s) / δ) - 1 ≤ 0 := by
      have : (1 - s) / δ ≤ 1 / 2 := by rw [div_le_iff₀ hδ]; linarith
      linarith
    obtain ⟨h1, h2⟩ := low _ this
    simp only [h1, h2, mul_zero, and_self]
  · by_cases hin : s < 1 - δ
    · obtain ⟨-, h2, h3⟩ := high _ (big s hin)
      simp only [h2, h3, mul_zero, abs_zero, zero_mul]
      exact ⟨by positivity, by positivity⟩
    · have h1 : 1 - s ≤ δ := by linarith [not_lt.1 hin]
      have h0 : 0 ≤ 1 - s := by linarith
      have h2 : (1 - s) / δ ≤ 1 := by rw [div_le_one hδ]; exact h1
      have h3 : 0 ≤ (1 - s) / δ := by positivity
      obtain ⟨b1, b2⟩ := hb (2 * ((1 - s) / δ) - 1)
      constructor
      · rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
        calc _ = 2 * |deriv τ (2 * ((1 - s) / δ) - 1)| * ((1 - s) / δ) := by ring
          _ ≤ 2 * K * 1 := mul_le_mul (by linarith) h2 h3 (by positivity)
          _ ≤ 4 * K := by linarith
      · rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity)]
        calc _ = 4 * |deriv (deriv τ) (2 * ((1 - s) / δ) - 1)| * ((1 - s) / δ) ^ 2 := by ring
          _ ≤ 4 * K * 1 := mul_le_mul (by linarith) (pow_le_one₀ h3 h2) (by positivity) (by positivity)
          _ = 4 * K := by ring

/-! ## Functions that vanish at the wall -/

theorem exists_bound_zero {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (h1 : g 1 = 0) : ∃ M, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) 1, ‖g s‖ ≤ M * (1 - s) ∧ ‖deriv g s‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (hg.continuous_deriv (by simp)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M, hM0, fun s hs => ⟨?_, hM s hs⟩⟩
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (fun x _ => hg.differentiable (by simp) x) hM (right_mem_Icc.2 zero_le_one) hs
  rw [h1, sub_zero, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])] at h
  exact h

theorem exists_bound_double {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (h1 : g 1 = 0) (h2 : deriv g 1 = 0) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) 1, ‖g s‖ ≤ M * (1 - s) ^ 2 ∧ ‖deriv g s‖ ≤ M * (1 - s) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_zero ((contDiff_infty_iff_deriv.1 hg).2) h2
  refine ⟨M, hM0, fun s hs => ⟨?_, (hM s hs).1⟩⟩
  have h := (convex_Icc s 1).norm_image_sub_le_of_norm_deriv_le (C := M * (1 - s)) (fun x _ => hg.differentiable (by simp) x)
    (fun x hx => (hM x ⟨hs.1.trans hx.1, hx.2⟩).1.trans (mul_le_mul_of_nonneg_left (by linarith [hx.1]) hM0)) (right_mem_Icc.2 hs.2) (left_mem_Icc.2 hs.2)
  rw [h1, sub_zero, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-! ## The size of a field of one wavevector -/

variable {L a σ : ℝ} {gp gm gx : ℝ → ℂ}

theorem norm_ew (a σ x ϑ : ℝ) : ‖ew a σ x ϑ‖ = 1 := by
  rw [ew, show I * ((a : ℂ) * x + σ * ϑ) = ((a * x + σ * ϑ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

theorem exists_tube_dist (p : Point) (hp : ds p ≤ 1) : ∃ x r ϑ, tube (x, r, ϑ) = p ∧ 0 ≤ r ∧ r ≤ 1 := by
  obtain ⟨x, r, ϑ, h⟩ := exists_tube p
  have h1 : r ^ 2 ≤ 1 := by rw [← ds_tube x r ϑ, h]; exact hp
  rcases le_total 0 r with h0 | h0
  · exact ⟨x, r, ϑ, h, h0, by nlinarith⟩
  · refine ⟨x, -r, ϑ + Real.pi, ?_, by linarith, by nlinarith⟩
    rw [← h]; simp [tube]

/-- The field and its gradient are bounded by the six functions of the profile. -/
theorem IsProfile.norm_waveF_le (h : IsProfile a gp gm gx) (hσ : σ = 1 ∨ σ = -1) {M : ℝ} {p : Point} (hp : ds p ≤ 1)
    (hM : ‖gp (ds p)‖ ≤ M ∧ ‖gm (ds p)‖ ≤ M ∧ ‖gx (ds p)‖ ≤ M ∧ ‖deriv gp (ds p)‖ ≤ M ∧ ‖deriv gm (ds p)‖ ≤ M ∧ ‖deriv gx (ds p)‖ ≤ M) :
    ‖waveF a σ gp gm gx p‖ ≤ 3 * ((3 + |a|) * M) ∧ ‖gradient (waveF a σ gp gm gx) p‖ ≤ 3 * ((3 + |a|) * M) := by
  obtain ⟨x, r, ϑ, rfl, h0, h1⟩ := exists_tube_dist p hp
  rw [ds_tube] at hM
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans m1
  have nr : ‖(r : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg h0]; exact h1
  have nr2 : ‖(r : ℂ) ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) nr
  have nσ : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have mm : ∀ {z w : ℂ} {A : ℝ}, ‖z‖ ≤ 1 → ‖w‖ ≤ A → ‖z * w‖ ≤ A := fun {z w A} hz hw => by
    rw [norm_mul]; exact (mul_le_mul hz hw (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have na : 0 ≤ |a| * M := by positivity
  have q0 : ‖wq σ gp gm gx r 0‖ ≤ M := by
    change ‖I * r * gx (r ^ 2)‖ ≤ M
    exact mm (by rw [norm_mul, norm_I, one_mul]; exact nr) m3
  have q1 : ‖wq σ gp gm gx r 1‖ ≤ M := by
    change ‖1 / 2 * ((r : ℂ) ^ 2 * gp (r ^ 2) + gm (r ^ 2))‖ ≤ M
    rw [norm_mul]; norm_num
    linarith [norm_add_le ((r : ℂ) ^ 2 * gp (r ^ 2)) (gm (r ^ 2)), mm nr2 m1]
  have q2 : ‖wq σ gp gm gx r 2‖ ≤ M := by
    change ‖-(I * σ / 2) * ((r : ℂ) ^ 2 * gp (r ^ 2) - gm (r ^ 2))‖ ≤ M
    rw [norm_mul, norm_neg, norm_div, norm_mul, norm_I, nσ]; norm_num
    linarith [norm_sub_le ((r : ℂ) ^ 2 * gp (r ^ 2)) (gm (r ^ 2)), mm nr2 m1]
  have hq : ∀ i, ‖wq σ gp gm gx r i‖ ≤ M := fun i => by
    match i with
    | 0 => exact q0
    | 1 => exact q1
    | 2 => exact q2
  have hg : ∀ j i, ‖wg a σ gp gm gx r j i‖ ≤ (3 + |a|) * M := fun j i => by
    match j, i with
    | 0, i =>
      change ‖I * a * wq σ gp gm gx r i‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, norm_real, Real.norm_eq_abs, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hq i) (abs_nonneg a)]
    | 1, 0 =>
      change ‖I * (gx (r ^ 2) + 2 * r ^ 2 * deriv gx (r ^ 2))‖ ≤ _
      rw [norm_mul, norm_I, one_mul, mul_assoc]
      have k : ‖(2 : ℂ) * ((r : ℂ) ^ 2 * deriv gx (r ^ 2))‖ ≤ 2 * M := by
        rw [norm_mul, RCLike.norm_ofNat]; exact mul_le_mul_of_nonneg_left (mm nr2 m6) (by norm_num)
      nlinarith [norm_add_le (gx (r ^ 2)) (2 * ((r : ℂ) ^ 2 * deriv gx (r ^ 2)))]
    | 1, 1 =>
      change ‖(r : ℂ) * (gp (r ^ 2) + r ^ 2 * deriv gp (r ^ 2) + deriv gm (r ^ 2))‖ ≤ _
      refine mm nr ?_
      nlinarith [norm_add₃_le (a := gp (r ^ 2)) (b := (r : ℂ) ^ 2 * deriv gp (r ^ 2)) (c := deriv gm (r ^ 2)), mm nr2 m4]
    | 1, 2 =>
      change ‖-(I * σ) * ((r : ℂ) * (gp (r ^ 2) + r ^ 2 * deriv gp (r ^ 2) - deriv gm (r ^ 2)))‖ ≤ _
      refine mm (by rw [norm_neg, norm_mul, norm_I, nσ, one_mul]) (mm nr ?_)
      nlinarith [norm_sub_le (gp (r ^ 2) + (r : ℂ) ^ 2 * deriv gp (r ^ 2)) (deriv gm (r ^ 2)), norm_add_le (gp (r ^ 2)) ((r : ℂ) ^ 2 * deriv gp (r ^ 2)), mm nr2 m4]
    | 2, 0 =>
      change ‖-((σ : ℂ) * gx (r ^ 2))‖ ≤ _
      rw [norm_neg, norm_mul, nσ, one_mul]; nlinarith
    | 2, 1 =>
      change ‖I * σ * ((r : ℂ) * gp (r ^ 2))‖ ≤ _
      refine (mm (by rw [norm_mul, norm_I, nσ, one_mul]) (mm nr m1)).trans ?_
      nlinarith
    | 2, 2 =>
      change ‖(r : ℂ) * gp (r ^ 2)‖ ≤ _
      refine (mm nr m1).trans ?_
      nlinarith
  have hN : 0 ≤ (3 + |a|) * M := by positivity
  have re_le : ∀ z : ℂ, ‖z‖ ≤ (3 + |a|) * M → (z * ew a σ x ϑ).re ^ 2 ≤ ((3 + |a|) * M) ^ 2 := fun z hz => by
    have h2 := abs_re_le_norm (z * ew a σ x ϑ)
    rw [norm_mul, norm_ew, mul_one] at h2
    exact sq_le_sq' (by linarith [neg_abs_le (z * ew a σ x ϑ).re]) ((le_abs_self _).trans (h2.trans hz))
  constructor
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_cu, cu_waveF hσ, cu_waveF hσ, cu_waveF hσ]
    have k := fun i => re_le _ ((hq i).trans (by nlinarith))
    nlinarith [k 0, k 1, k 2, sq_nonneg ((3 + |a|) * M)]
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_cg]
    have k : ∑ j, ∑ i, cg (waveF a σ gp gm gx) j i (x, r, ϑ) ^ 2 ≤ ∑ _j : Fin 3, ∑ _i : Fin 3, ((3 + |a|) * M) ^ 2 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by rw [h.cg_waveF hσ]; exact re_le _ (hg j i)
    refine k.trans (le_of_eq ?_)
    simp; ring

theorem IsProfile.sub {fp fm fx : ℝ → ℂ} (h : IsProfile a gp gm gx) (h' : IsProfile a fp fm fx) : IsProfile a (fun s => gp s - fp s) (fun s => gm s - fm s) fun s => gx s - fx s where
  smooth_p := h.smooth_p.sub h'.smooth_p
  smooth_m := h.smooth_m.sub h'.smooth_m
  smooth_x := h.smooth_x.sub h'.smooth_x
  div s := by
    rw [deriv_fun_sub (h.smooth_p.differentiable (by simp) s) (h'.smooth_p.differentiable (by simp) s),
      deriv_fun_sub (h.smooth_m.differentiable (by simp) s) (h'.smooth_m.differentiable (by simp) s)]
    linear_combination h.div s - h'.div s

theorem waveF_sub (a σ : ℝ) (gp gm gx fp fm fx : ℝ → ℂ) :
    waveF a σ gp gm gx = waveF a σ fp fm fx + waveF a σ (fun s => gp s - fp s) (fun s => gm s - fm s) fun s => gx s - fx s := by
  funext p
  refine PiLp.ext fun i => ?_
  change (waveC a σ gp gm gx p i).re = (waveC a σ fp fm fx p i).re + (waveC a σ (fun s => gp s - fp s) (fun s => gm s - fm s) (fun s => gx s - fx s) p i).re
  rw [← add_re]; congr 1
  fin_cases i <;> simp [waveC] <;> ring

/-- Two fields are as close as their profiles. -/
theorem IsProfile.norm_waveF_sub_le {fp fm fx : ℝ → ℂ} (h : IsProfile a gp gm gx) (h' : IsProfile a fp fm fx) (hσ : σ = 1 ∨ σ = -1) {M : ℝ} {p : Point} (hp : ds p ≤ 1)
    (hM : ‖gp (ds p) - fp (ds p)‖ ≤ M ∧ ‖gm (ds p) - fm (ds p)‖ ≤ M ∧ ‖gx (ds p) - fx (ds p)‖ ≤ M ∧ ‖deriv gp (ds p) - deriv fp (ds p)‖ ≤ M ∧
      ‖deriv gm (ds p) - deriv fm (ds p)‖ ≤ M ∧ ‖deriv gx (ds p) - deriv fx (ds p)‖ ≤ M) :
    ‖waveF a σ gp gm gx p - waveF a σ fp fm fx p‖ ≤ 3 * ((3 + |a|) * M) ∧ ‖gradient (waveF a σ gp gm gx) p - gradient (waveF a σ fp fm fx) p‖ ≤ 3 * ((3 + |a|) * M) := by
  have hs := h.sub h'
  have k := hs.norm_waveF_le hσ (M := M) hp (by
    rw [deriv_fun_sub (h.smooth_p.differentiable (by simp) _) (h'.smooth_p.differentiable (by simp) _),
      deriv_fun_sub (h.smooth_m.differentiable (by simp) _) (h'.smooth_m.differentiable (by simp) _),
      deriv_fun_sub (h.smooth_x.differentiable (by simp) _) (h'.smooth_x.differentiable (by simp) _)]
    exact hM)
  have e := waveF_sub a σ gp gm gx fp fm fx
  have e2 : gradient (waveF a σ gp gm gx) = gradient (waveF a σ fp fm fx) + gradient (waveF a σ (fun s => gp s - fp s) (fun s => gm s - fm s) fun s => gx s - fx s) := by
    rw [e]; exact ShearStability.gradient_add (h'.contDiff_waveF σ) (hs.contDiff_waveF σ)
  rw [e2, e, Pi.add_apply, Pi.add_apply, add_sub_cancel_left, add_sub_cancel_left]
  exact k

/-- A field of one wavevector with a profile that is zero near the wall is a test field. -/
theorem IsProfile.isTestField (hL : 0 < L) (h : IsProfile a gp gm gx) (hσ : σ = 1 ∨ σ = -1) {n : ℤ} (ha : a = 2 * Real.pi * n / L) {ρ : ℝ} (hρ : ρ < 1) (hρ0 : 0 ≤ ρ)
    (hz : ∀ s, ρ ≤ s → gp s = 0 ∧ gm s = 0 ∧ gx s = 0) : IsTestField (.pipe L) (waveF a σ gp gm gx) where
  smooth := h.contDiff_waveF σ
  repeats p := by
    refine PiLp.ext fun i => ?_
    change (waveC a σ gp gm gx (p + (L, 0, 0)) i).re = (waveC a σ gp gm gx p i).re
    have e1 : ds (p + (L, 0, 0)) = ds p := by simp [ds]
    have e2 : exp (I * (a * ((p + (L, 0, 0)).1 : ℝ))) = exp (I * (a * p.1)) := by
      rw [Prod.fst_add, show I * ((a : ℂ) * ((p.1 + L : ℝ) : ℂ)) = I * (a * p.1) + n * (2 * Real.pi * I) by
        have : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
        rw [ha]; push_cast; field_simp, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    have e3 : (p + (L, 0, 0)).2 = p.2 := by simp
    simp only [waveC, e1, e2, e3]
  divergence_eq_zero := h.divergence_waveF hσ
  zero_near_walls := by
    refine ⟨√ρ, by rw [Real.sqrt_lt' one_pos]; simpa using hρ, fun p hp => ?_⟩
    have h1 : ρ ≤ ds p := by
      have h2 : √ρ ≤ √(p.2.1 ^ 2 + p.2.2 ^ 2) := hp
      exact (Real.sqrt_le_sqrt_iff (show 0 ≤ p.2.1 ^ 2 + p.2.2 ^ 2 by positivity)).1 h2
    obtain ⟨z1, z2, z3⟩ := hz _ h1
    refine PiLp.ext fun i => ?_
    change (waveC a σ gp gm gx p i).re = 0
    fin_cases i <;> simp [waveC, z1, z2, z3]

set_option maxHeartbeats 1000000 in
/-- **A field of one wavevector whose profile is zero at the wall is a near-wall field.** -/
theorem IsProfile.nearWallField (hL : 0 < L) (h : IsProfile a gp gm gx) (hσ : σ = 1 ∨ σ = -1) {n : ℤ} (ha : a = 2 * Real.pi * n / L)
    (hp : gp 1 = 0) (hm : gm 1 = 0) (hx : gx 1 = 0) : NearWallField (.pipe L) (waveF a σ gp gm gx) := by
  -- the function with the double zero
  set F : ℝ → ℂ := fun s => s * gp s + gm s with hF
  have so : ContDiff ℝ ∞ fun s : ℝ => (s : ℂ) := ofRealCLM.contDiff
  have dgp : ∀ s, HasDerivAt gp (deriv gp s) s := fun s => (h.smooth_p.differentiable (by simp) s).hasDerivAt
  have dgm : ∀ s, HasDerivAt gm (deriv gm s) s := fun s => (h.smooth_m.differentiable (by simp) s).hasDerivAt
  have dgx : ∀ s, HasDerivAt gx (deriv gx s) s := fun s => (h.smooth_x.differentiable (by simp) s).hasDerivAt
  have sF : ContDiff ℝ ∞ F := (so.mul h.smooth_p).add h.smooth_m
  have dF : ∀ s : ℝ, HasDerivAt F (a * gx s - gp s) s := fun s =>
    (((ofRealCLM.hasDerivAt (x := s)).mul (dgp s)).add (dgm s)).congr_deriv (by have := h.div s; simp; linear_combination -this)
  have F1 : F 1 = 0 := by simp [hF, hp, hm]
  have F2 : deriv F 1 = 0 := by rw [(dF 1).deriv, hx, hp]; simp
  obtain ⟨K, hK, hcut⟩ := exists_isCut
  obtain ⟨Mp, hMp, bp⟩ := exists_bound_zero h.smooth_p hp
  obtain ⟨Mm, hMm, bm⟩ := exists_bound_zero h.smooth_m hm
  obtain ⟨Mx, hMx, bx⟩ := exists_bound_zero h.smooth_x hx
  obtain ⟨MF, hMF, bF⟩ := exists_bound_double sF F1 F2
  -- the change of the stream function for `a = 0`, of the axial component otherwise
  obtain ⟨l, μ, hl, hμ⟩ : ∃ l μ : ℝ, a * μ = 1 - l ∧ |l| ≤ 1 := by
    by_cases h0 : a = 0
    · exact ⟨1, 0, by simp [h0], by simp⟩
    · exact ⟨0, 1 / a, by field_simp; ring, by simp⟩
  set M := (K + 1) * (Mp + Mm + Mx) + (1 + |μ|) * (4 * (K * MF)) with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨h.contDiff_waveF σ, 3 * ((3 + |a|) * M), mul_nonneg (by norm_num) (mul_nonneg (by positivity) hM0), fun δ hδ => ?_⟩
  obtain ⟨c, c₁, c₂, C⟩ := hcut δ hδ.1
  have oc : ∀ {f f' : ℝ → ℝ} (s : ℝ), HasDerivAt f (f' s) s → HasDerivAt (fun s => (f s : ℂ)) (f' s : ℂ) s := fun s hf => hf.ofReal_comp
  have dc := fun s => oc s (C.der s)
  have dc₁ := fun s => oc s (C.der₁ s)
  have sc : ContDiff ℝ ∞ fun s => (c s : ℂ) := ofRealCLM.contDiff.comp C.smooth
  have sc₁ : ContDiff ℝ ∞ fun s => (c₁ s : ℂ) := ofRealCLM.contDiff.comp C.smooth₁
  have sG : ContDiff ℝ ∞ fun s => (c₁ s : ℂ) * F s := sc₁.mul sF
  have dG : ∀ s, HasDerivAt (fun s => (c₁ s : ℂ) * F s) (c₂ s * F s + c₁ s * (a * gx s - gp s)) s := fun s => (dc₁ s).mul (dF s)
  set fp : ℝ → ℂ := fun s => c s * gp s - l * (c₁ s * F s) with hfp
  set fm : ℝ → ℂ := fun s => c s * gm s + l * (s * (c₁ s * F s)) with hfm
  set fx : ℝ → ℂ := fun s => c s * gx s + μ * (c₁ s * F s) with hfx
  have dfp : ∀ s, HasDerivAt fp (c₁ s * gp s + c s * deriv gp s - l * (c₂ s * F s + c₁ s * (a * gx s - gp s))) s := fun s =>
    ((dc s).mul (dgp s)).sub ((dG s).const_mul _)
  have dfm : ∀ s : ℝ, HasDerivAt fm (c₁ s * gm s + c s * deriv gm s + l * (c₁ s * F s + s * (c₂ s * F s + c₁ s * (a * gx s - gp s)))) s := fun s =>
    (((dc s).mul (dgm s)).add (((ofRealCLM.hasDerivAt (x := s)).mul (dG s)).const_mul _)).congr_deriv (by simp)
  have dfx : ∀ s, HasDerivAt fx (c₁ s * gx s + c s * deriv gx s + μ * (c₂ s * F s + c₁ s * (a * gx s - gp s))) s := fun s =>
    ((dc s).mul (dgx s)).add ((dG s).const_mul _)
  have h' : IsProfile a fp fm fx := {
    smooth_p := (sc.mul h.smooth_p).sub (contDiff_const.mul sG)
    smooth_m := (sc.mul h.smooth_m).add (contDiff_const.mul (so.mul sG))
    smooth_x := (sc.mul h.smooth_x).add (contDiff_const.mul sG)
    div := fun s => by
      rw [(dfp s).deriv, (dfm s).deriv]
      have hl' : (a : ℂ) * μ = 1 - l := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hl
      simp only [hfx, hfp, hF]
      linear_combination c s * h.div s + c₁ s * (s * gp s + gm s) * hl' }
  have test : IsTestField (.pipe L) (waveF a σ fp fm fx) := h'.isTestField hL hσ ha (ρ := 1 - δ / 2) (by linarith [hδ.1]) (by linarith [hδ.2]) fun s hs => by
    obtain ⟨z1, z2⟩ := C.outer s hs
    simp [hfp, hfm, hfx, z1, z2]
  refine ⟨_, test, fun p hp hin => ?_, fun p hp => ?_⟩
  · have hin' : ds p < 1 - δ := hin
    obtain ⟨z1, z2, z3⟩ := C.inner _ hin'
    have hd : ds p ≤ 1 := by linarith [hδ.1]
    have k := h'.norm_waveF_sub_le h hσ (M := 0) hd (by
      rw [(dfp _).deriv, (dfm _).deriv, (dfx _).deriv]
      simp [hfp, hfm, hfx, z1, z2, z3])
    rw [mul_zero, mul_zero] at k
    exact ⟨sub_eq_zero.1 (norm_le_zero_iff.1 k.1), sub_eq_zero.1 (norm_le_zero_iff.1 k.2)⟩
  · have hd1 : ds p < 1 := hp.2
    have hs : ds p ∈ Icc (0 : ℝ) 1 := ⟨by unfold ds; positivity, hd1.le⟩
    refine h'.norm_waveF_sub_le h hσ hs.2 ?_
    set s := ds p
    obtain ⟨b1, b1'⟩ := bp s hs
    obtain ⟨b2, b2'⟩ := bm s hs
    obtain ⟨b3, b3'⟩ := bx s hs
    obtain ⟨b4, b4'⟩ := bF s hs
    rw [(dF s).deriv] at b4'
    obtain ⟨k1, k2⟩ := C.bound s hs.2
    obtain ⟨m0, m1⟩ := C.mem s
    have t0 : 0 ≤ 1 - s := by linarith [hs.2]
    have t1 : 1 - s ≤ 1 := by linarith [hs.1]
    have nc : ‖(c s : ℂ) - 1‖ ≤ 1 := by
      rw [show (c s : ℂ) - 1 = ((c s - 1 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
    -- the basic products
    have p0 : ∀ {g : ℂ} {N : ℝ}, 0 ≤ N → ‖g‖ ≤ N → ‖((c s : ℂ) - 1) * g‖ ≤ N := fun {g N} hN hg => by
      rw [norm_mul]; exact (mul_le_mul nc hg (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have p1 : ∀ {g : ℂ} {N : ℝ}, 0 ≤ N → ‖g‖ ≤ N * (1 - s) → ‖(c₁ s : ℂ) * g‖ ≤ K * N := fun {g N} hN hg => by
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      calc _ ≤ |c₁ s| * (N * (1 - s)) := mul_le_mul_of_nonneg_left hg (abs_nonneg _)
        _ = |c₁ s| * (1 - s) * N := by ring
        _ ≤ K * N := mul_le_mul_of_nonneg_right k1 hN
    have g1 : ‖(c₁ s : ℂ) * F s‖ ≤ K * MF := p1 hMF (b4.trans (mul_le_mul_of_nonneg_left (by nlinarith) hMF))
    have g2 : ‖(c₂ s : ℂ) * F s + c₁ s * (a * gx s - gp s)‖ ≤ 2 * (K * MF) := by
      have q1 : ‖(c₂ s : ℂ) * F s‖ ≤ K * MF := by
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        calc _ ≤ |c₂ s| * (MF * (1 - s) ^ 2) := mul_le_mul_of_nonneg_left b4 (abs_nonneg _)
          _ = |c₂ s| * (1 - s) ^ 2 * MF := by ring
          _ ≤ K * MF := mul_le_mul_of_nonneg_right k2 hMF
      linarith [norm_add_le ((c₂ s : ℂ) * F s) (c₁ s * (a * gx s - gp s)), p1 hMF b4']
    have nl : ∀ {g : ℂ} {N : ℝ}, ‖g‖ ≤ N → ‖(l : ℂ) * g‖ ≤ N := fun {g N} hg => by
      rw [norm_mul, norm_real, Real.norm_eq_abs]; exact (mul_le_mul hμ hg (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have nμ : ∀ {g : ℂ} {N : ℝ}, ‖g‖ ≤ N → ‖(μ : ℂ) * g‖ ≤ |μ| * N := fun {g N} hg => by
      rw [norm_mul, norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)
    have ns : ∀ {g : ℂ} {N : ℝ}, ‖g‖ ≤ N → ‖(s : ℂ) * g‖ ≤ N := fun {g N} hg => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1]; exact (mul_le_mul hs.2 hg (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have KF : 0 ≤ K * MF := by positivity
    have μF : 0 ≤ |μ| * (K * MF) := by positivity
    have w1 : ∀ {N : ℝ}, 0 ≤ N → N ≤ Mp + Mm + Mx → N ≤ (K + 1) * (Mp + Mm + Mx) ∧ K * N + N ≤ (K + 1) * (Mp + Mm + Mx) := fun {N} h0 hN => by
      constructor <;> nlinarith
    have le1 : ∀ {g : ℂ} {N : ℝ}, 0 ≤ N → ‖g‖ ≤ N * (1 - s) → ‖g‖ ≤ N := fun hN hg => hg.trans (by nlinarith)
    have b1o := p0 hMp (le1 hMp b1)
    have b2o := p0 hMm (le1 hMm b2)
    have b3o := p0 hMx (le1 hMx b3)
    have wp := w1 hMp (by linarith)
    have wm := w1 hMm (by linarith)
    have wx := w1 hMx (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show fp s - gp s = ((c s : ℂ) - 1) * gp s - l * (c₁ s * F s) by simp only [hfp]; ring]
      have := norm_sub_le (((c s : ℂ) - 1) * gp s) (l * (c₁ s * F s))
      rw [hM]; linarith [nl g1]
    · rw [show fm s - gm s = ((c s : ℂ) - 1) * gm s + l * (s * (c₁ s * F s)) by simp only [hfm]; ring]
      have := norm_add_le (((c s : ℂ) - 1) * gm s) (l * (s * (c₁ s * F s)))
      rw [hM]; linarith [nl (ns g1)]
    · rw [show fx s - gx s = ((c s : ℂ) - 1) * gx s + μ * (c₁ s * F s) by simp only [hfx]; ring]
      have := norm_add_le (((c s : ℂ) - 1) * gx s) (μ * (c₁ s * F s))
      rw [hM]; linarith [nμ g1]
    · rw [(dfp s).deriv, show (c₁ s : ℂ) * gp s + c s * deriv gp s - l * (c₂ s * F s + c₁ s * (a * gx s - gp s)) - deriv gp s =
        c₁ s * gp s + ((c s : ℂ) - 1) * deriv gp s - l * (c₂ s * F s + c₁ s * (a * gx s - gp s)) by ring]
      have := norm_sub_le (c₁ s * gp s + ((c s : ℂ) - 1) * deriv gp s) (l * (c₂ s * F s + c₁ s * (a * gx s - gp s)))
      have := norm_add_le (c₁ s * gp s) (((c s : ℂ) - 1) * deriv gp s)
      rw [hM]; linarith [nl g2, p1 hMp b1, p0 hMp b1']
    · rw [(dfm s).deriv, show (c₁ s : ℂ) * gm s + c s * deriv gm s + l * (c₁ s * F s + s * (c₂ s * F s + c₁ s * (a * gx s - gp s))) - deriv gm s =
        c₁ s * gm s + ((c s : ℂ) - 1) * deriv gm s + l * (c₁ s * F s + s * (c₂ s * F s + c₁ s * (a * gx s - gp s))) by ring]
      have := norm_add_le (c₁ s * gm s + ((c s : ℂ) - 1) * deriv gm s) (l * (c₁ s * F s + s * (c₂ s * F s + c₁ s * (a * gx s - gp s))))
      have := norm_add_le (c₁ s * gm s) (((c s : ℂ) - 1) * deriv gm s)
      have := norm_add_le (c₁ s * F s) (s * (c₂ s * F s + c₁ s * (a * gx s - gp s)))
      have := nl (g := c₁ s * F s + s * (c₂ s * F s + c₁ s * (a * gx s - gp s))) (N := 3 * (K * MF)) (by linarith [ns g2])
      rw [hM]; linarith [p1 hMm b2, p0 hMm b2']
    · rw [(dfx s).deriv, show (c₁ s : ℂ) * gx s + c s * deriv gx s + μ * (c₂ s * F s + c₁ s * (a * gx s - gp s)) - deriv gx s =
        c₁ s * gx s + ((c s : ℂ) - 1) * deriv gx s + μ * (c₂ s * F s + c₁ s * (a * gx s - gp s)) by ring]
      have := norm_add_le (c₁ s * gx s + ((c s : ℂ) - 1) * deriv gx s) (μ * (c₂ s * F s + c₁ s * (a * gx s - gp s)))
      have := norm_add_le (c₁ s * gx s) (((c s : ℂ) - 1) * deriv gx s)
      rw [hM]; linarith [nμ g2, p1 hMx b3, p0 hMx b3']

/-! ## The mean flow along the axis -/

/-- The field `h (r²) e_x`. -/
noncomputable def axial (h : ℝ → ℝ) (p : Point) : Vec := WithLp.toLp 2 ![h (ds p), 0, 0]

theorem contDiff_axial {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (axial h) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  match i with
  | 0 => exact hh.comp contDiff_ds
  | 1 => exact contDiff_const
  | 2 => exact contDiff_const

theorem gradient_axial {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (p : Point) (j i : Fin 3) :
    gradient (axial h) p (j, i) = if i = 0 then (![0, 2 * p.2.1, 2 * p.2.2] : Fin 3 → ℝ) j * deriv h (ds p) else 0 := by
  have hd : HasFDerivAt (fun p : Point => h (ds p)) (deriv h (ds p) • fderiv ℝ ds p) p :=
    ((hh.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt p ((contDiff_ds.differentiable (by simp) p).hasFDerivAt)
  have h1 : HasFDerivAt (fun p : Point => p.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun p : Point => p.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have hs : HasFDerivAt ds _ p := (h1.pow 2).add (h2.pow 2)
  rw [hs.fderiv] at hd
  match i with
  | 0 =>
    change fderiv ℝ (fun p : Point => h (ds p)) p (axis j) = _
    rw [hd.fderiv, if_pos rfl]
    fin_cases j <;> simp [axis] <;> ring
  | 1 =>
    change fderiv ℝ (fun _ : Point => (0 : ℝ)) p (axis j) = _
    simp
  | 2 =>
    change fderiv ℝ (fun _ : Point => (0 : ℝ)) p (axis j) = _
    simp

theorem norm_axial {h : ℝ → ℝ} (p : Point) : ‖axial h p‖ = |h (ds p)| := by
  rw [EuclideanSpace.norm_eq]
  simp [axial, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]

theorem norm_gradient_axial_le {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {p : Point} (hp : ds p ≤ 1) : ‖gradient (axial h) p‖ ≤ 2 * |deriv h (ds p)| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [gradient_axial hh, Fin.sum_univ_three]
  have k : (2 * |deriv h (ds p)|) ^ 2 = 4 * deriv h (ds p) ^ 2 := by rw [mul_pow, sq_abs]; ring
  have k2 : p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 := hp
  rw [k]
  simp
  simp only [mul_pow, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_right k2 (sq_nonneg (deriv h (ds p)))]

theorem isTestField_axial (L : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {ρ : ℝ} (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hz : ∀ s, ρ ≤ s → h s = 0) :
    IsTestField (.pipe L) (axial h) where
  smooth := contDiff_axial hh
  repeats p := by simp [axial, ds]
  divergence_eq_zero p := by
    rw [divergence_eq, Fin.sum_univ_three, gradient_axial hh, gradient_axial hh, gradient_axial hh]; simp
  zero_near_walls := by
    refine ⟨√ρ, by rw [Real.sqrt_lt' one_pos]; simpa using hρ, fun p hp => ?_⟩
    have h1 : ρ ≤ ds p := by
      have h2 : √ρ ≤ √(p.2.1 ^ 2 + p.2.2 ^ 2) := hp
      exact (Real.sqrt_le_sqrt_iff (show 0 ≤ p.2.1 ^ 2 + p.2.2 ^ 2 by positivity)).1 h2
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [axial, hz _ h1]

/-- **A mean flow that is zero at the wall is a near-wall field.** -/
theorem nearWallField_axial (L : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h1 : h 1 = 0) : NearWallField (.pipe L) (axial h) := by
  obtain ⟨K, hK, hcut⟩ := exists_isCut
  obtain ⟨M, hM, b⟩ := exists_bound_zero (g := fun s => (h s : ℂ)) (ofRealCLM.contDiff.comp hh) (by simp [h1])
  have dh : ∀ s, HasDerivAt h (deriv h s) s := fun s => (hh.differentiable (by simp) s).hasDerivAt
  have b1 : ∀ s ∈ Icc (0 : ℝ) 1, |h s| ≤ M * (1 - s) ∧ |deriv h s| ≤ M := fun s hs => by
    obtain ⟨k1, k2⟩ := b s hs
    rw [norm_real, Real.norm_eq_abs] at k1
    rw [((dh s).ofReal_comp).deriv, norm_real, Real.norm_eq_abs] at k2
    exact ⟨k1, k2⟩
  refine ⟨contDiff_axial hh, 2 * ((K + 1) * M), by positivity, fun δ hδ => ?_⟩
  obtain ⟨c, c₁, c₂, C⟩ := hcut δ hδ.1
  have hs : ContDiff ℝ ∞ fun s => c s * h s := C.smooth.mul hh
  have hsub : ContDiff ℝ ∞ fun s => c s * h s - h s := hs.sub hh
  have dsub : ∀ s, HasDerivAt (fun s => c s * h s - h s) (c₁ s * h s + c s * deriv h s - deriv h s) s := fun s => ((C.der s).mul (dh s)).sub (dh s)
  have e : axial (fun s => c s * h s) = axial h + axial fun s => c s * h s - h s := by
    funext p
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [axial]
  have e2 : gradient (axial fun s => c s * h s) = gradient (axial h) + gradient (axial fun s => c s * h s - h s) := by
    rw [e]; exact ShearStability.gradient_add (contDiff_axial hh) (contDiff_axial hsub)
  have key : ∀ p : Point, ds p ≤ 1 → ‖axial (fun s => c s * h s) p - axial h p‖ = |c (ds p) * h (ds p) - h (ds p)| ∧
      ‖gradient (axial fun s => c s * h s) p - gradient (axial h) p‖ ≤ 2 * |c₁ (ds p) * h (ds p) + c (ds p) * deriv h (ds p) - deriv h (ds p)| := fun p hp => by
    rw [e2, e, Pi.add_apply, Pi.add_apply, add_sub_cancel_left, add_sub_cancel_left, norm_axial]
    have k := norm_gradient_axial_le hsub hp
    rw [(dsub _).deriv] at k
    exact ⟨rfl, k⟩
  refine ⟨_, isTestField_axial L hs (ρ := 1 - δ / 2) (by linarith [hδ.1]) (by linarith [hδ.2]) fun s hs => by rw [(C.outer s hs).1, zero_mul], fun p hp hin => ?_, fun p hp => ?_⟩
  · have hin' : ds p < 1 - δ := hin
    obtain ⟨z1, z2, -⟩ := C.inner _ hin'
    obtain ⟨k1, k2⟩ := key p (by linarith [hδ.1])
    rw [z1, one_mul, sub_self, abs_zero] at k1
    rw [z1, z2, zero_mul, one_mul, zero_add, sub_self, abs_zero, mul_zero] at k2
    exact ⟨sub_eq_zero.1 (norm_eq_zero.1 k1), sub_eq_zero.1 (norm_le_zero_iff.1 k2)⟩
  · have hs1 : ds p ∈ Icc (0 : ℝ) 1 := ⟨by unfold ds; positivity, le_of_lt hp.2⟩
    obtain ⟨k1, k2⟩ := key p hs1.2
    obtain ⟨b2, b3⟩ := b1 _ hs1
    obtain ⟨k3, -⟩ := C.bound _ hs1.2
    obtain ⟨m0, m1⟩ := C.mem (ds p)
    have t1 : |c (ds p) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have b4 : |h (ds p)| ≤ M := b2.trans (by nlinarith [hs1.1])
    have q1 : |(c (ds p) - 1) * h (ds p)| ≤ M := by rw [abs_mul]; exact (mul_le_mul t1 b4 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have q2 : |(c (ds p) - 1) * deriv h (ds p)| ≤ M := by rw [abs_mul]; exact (mul_le_mul t1 b3 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have q3 : |c₁ (ds p) * h (ds p)| ≤ K * M := by
      rw [abs_mul]
      calc _ ≤ |c₁ (ds p)| * (M * (1 - ds p)) := mul_le_mul_of_nonneg_left b2 (abs_nonneg _)
        _ = |c₁ (ds p)| * (1 - ds p) * M := by ring
        _ ≤ K * M := mul_le_mul_of_nonneg_right k3 hM
    have KM : 0 ≤ K * M := by positivity
    constructor
    · rw [k1, show c (ds p) * h (ds p) - h (ds p) = (c (ds p) - 1) * h (ds p) by ring]; linarith
    · refine k2.trans ?_
      rw [show c₁ (ds p) * h (ds p) + c (ds p) * deriv h (ds p) - deriv h (ds p) = c₁ (ds p) * h (ds p) + (c (ds p) - 1) * deriv h (ds p) by ring]
      linarith [abs_add_le (c₁ (ds p) * h (ds p)) ((c (ds p) - 1) * deriv h (ds p))]

end ShearStability.Tube
