-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Existence.Bounds
public import ShearStability.Existence.Subseq
public import ShearStability.Existence.WeakLimit

/-!
# The limit path
-/

@[expose] public section

namespace ShearStability.Existence

open MeasureTheory Set Filter Topology

open Abstract

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [TopologicalSpace.SeparableSpace V] {E : EnergySystem H V}

private theorem path_form_bound (B : V →L[ℝ] V →L[ℝ] ℝ) (x y : V) :
    |B x y| ≤ (‖B‖ * ‖y‖) * ‖x‖ := by
  calc
    |B x y| = ‖B x y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖B x‖ * ‖y‖ := (B x).le_opNorm y
    _ ≤ (‖B‖ * ‖x‖) * ‖y‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg _)
    _ = (‖B‖ * ‖y‖) * ‖x‖ := by ring

private theorem path_lin_bound (ν : ℝ) (φ : V) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ z : V, |E.lin ν z φ| ≤ a * ‖z‖ := by
  refine ⟨(|ν| * ‖E.dir‖ + ‖E.prod‖ + ‖E.skw‖) * ‖φ‖,
    by positivity, ?_⟩
  intro z
  have hd := path_form_bound E.dir z φ
  have hp := path_form_bound E.prod z φ
  have hs := path_form_bound E.skw z φ
  have hsum :
      |E.lin ν z φ| ≤
        |ν| * |E.dir z φ| + |E.prod z φ| + |E.skw z φ| := by
    unfold EnergySystem.lin
    rw [sub_eq_add_neg]
    calc
      |-ν * E.dir z φ + -E.prod z φ + E.skw z φ| ≤
          (|-ν * E.dir z φ| + |-E.prod z φ|) + |E.skw z φ| :=
        (abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)
      _ = |ν| * |E.dir z φ| + |E.prod z φ| + |E.skw z φ| := by
        simp only [abs_mul, abs_neg]
  calc
    |E.lin ν z φ| ≤
        |ν| * |E.dir z φ| + |E.prod z φ| + |E.skw z φ| := hsum
    _ ≤ |ν| * ((‖E.dir‖ * ‖φ‖) * ‖z‖) +
          (‖E.prod‖ * ‖φ‖) * ‖z‖ +
          (‖E.skw‖ * ‖φ‖) * ‖z‖ :=
      add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hd (abs_nonneg ν)) hp) hs
    _ = ((|ν| * ‖E.dir‖ + ‖E.prod‖ + ‖E.skw‖) * ‖φ‖) * ‖z‖ := by
      ring

private theorem path_young_bound (a x η : ℝ) (hη : 0 < η) :
    a * x ≤ η * x ^ 2 + a ^ 2 / (4 * η) := by
  have hden : 0 < 4 * η := by positivity
  have hcancel :
      (a ^ 2 / (4 * η)) * (4 * η) = a ^ 2 :=
    div_mul_cancel₀ _ (ne_of_gt hden)
  by_contra h
  have hstrict := mul_lt_mul_of_pos_right (lt_of_not_ge h) hden
  nlinarith [sq_nonneg (2 * η * x - a)]

/-- A comparison of interval integrals, independent of the energy system. -/
private theorem path_integral_estimate {q f : ℝ → ℝ} {T η C B : ℝ}
    (hT : 0 ≤ T) (hη : 0 ≤ η)
    (hq : ContinuousOn q (Icc 0 T))
    (hf : ContinuousOn f (Icc 0 T))
    (hq_nonneg : ∀ r ∈ Icc 0 T, 0 ≤ q r)
    (hq_integral : ∫ r in (0 : ℝ)..T, q r ≤ B)
    (hbound : ∀ r ∈ Icc 0 T, |f r| ≤ η * q r + C)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    |∫ r in s..t, f r| ≤ η * (|B| + 1) + C * |s - t| := by
  have hsub : Icc s t ⊆ Icc 0 T := by
    intro r hr
    exact ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have hqst : ContinuousOn q (Icc s t) := hq.mono hsub
  have hfst : ContinuousOn f (Icc s t) := hf.mono hsub
  have hηq : IntervalIntegrable (fun r => η * q r) volume s t :=
    (hqst.const_mul η).intervalIntegrable_of_Icc hst
  have hconst : IntervalIntegrable (fun _ : ℝ => C) volume s t :=
    continuousOn_const.intervalIntegrable_of_Icc hst
  have hupper : IntervalIntegrable (fun r => η * q r + C) volume s t :=
    hηq.add hconst
  have hqae : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) T)] q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hq_nonneg r ⟨le_of_lt hr.1, hr.2⟩
  have hqbound : (∫ r in s..t, q r) ≤ B :=
    (intervalIntegral.integral_mono_interval hs.1 hst ht.2 hqae
      (hq.intervalIntegrable_of_Icc hT)).trans hq_integral
  have hB : B ≤ |B| + 1 := by
    linarith [le_abs_self B]
  calc
    |∫ r in s..t, f r| ≤ ∫ r in s..t, |f r| :=
      intervalIntegral.abs_integral_le_integral_abs hst
    _ ≤ ∫ r in s..t, (η * q r + C) :=
      intervalIntegral.integral_mono_on hst
        (hfst.abs.intervalIntegrable_of_Icc hst) hupper
        (fun r hr => hbound r (hsub hr))
    _ = η * (∫ r in s..t, q r) + C * |s - t| := by
      rw [intervalIntegral.integral_add hηq hconst,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      rw [abs_of_nonpos (sub_nonpos.mpr hst)]
      simp only [smul_eq_mul]
      ring
    _ ≤ η * (|B| + 1) + C * |s - t| :=
      add_le_add
        (mul_le_mul_of_nonneg_left (hqbound.trans hB) hη) le_rfl

/-- The integral estimate needed for equicontinuity of the scalar coordinates. -/
private theorem path_scalar_modulus {G : Frame E} {ν : ℝ} {u₀ : H}
    {v : ℕ → ℝ → V} (h : Approx G ν u₀ v) {M : ℝ → ℝ}
    (hM : ∀ T, 0 ≤ T → ∀ k,
      (∀ t ∈ Icc 0 T, ‖E.emb (v k t)‖ ≤ M T) ∧
        ∫ r in (0 : ℝ)..T, ‖v k r‖ ^ 2 ≤ M T)
    (i : ℕ) (T : ℝ) (hT : 0 ≤ T) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |inner ℝ (E.emb (v n s)) (E.emb (G.d i)) -
            inner ℝ (E.emb (v n t)) (E.emb (G.d i))| ≤
          η * (|M T| + 1) + C * |s - t| := by
  obtain ⟨a, ha, halin⟩ := path_lin_bound (E := E) ν (G.d i)
  obtain ⟨b, hb⟩ := E.conv_bound (G.d i) (G.d_mem i)
  let C : ℝ := a ^ 2 / (4 * η) + |b| * (M T) ^ 2
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hMT : 0 ≤ M T :=
    (norm_nonneg (E.emb (v 0 0))).trans
      ((hM T hT 0).1 0 ⟨le_rfl, hT⟩)
  have hpoint : ∀ n, ∀ r ∈ Icc 0 T,
      |E.lin ν (v n r) (G.d i) +
          E.conv (G.d i) (E.emb (v n r))| ≤
        η * ‖v n r‖ ^ 2 + C := by
    intro n r hr
    have hx : ‖E.emb (v n r)‖ ≤ M T :=
      (hM T hT n).1 r hr
    have hsquare : ‖E.emb (v n r)‖ ^ 2 ≤ (M T) ^ 2 := by
      have hh := mul_nonneg (sub_nonneg.mpr hx)
        (add_nonneg hMT (norm_nonneg (E.emb (v n r))))
      nlinarith
    have hconv :
        |E.conv (G.d i) (E.emb (v n r))| ≤ |b| * (M T) ^ 2 := by
      calc
        |E.conv (G.d i) (E.emb (v n r))| ≤
            b * ‖E.emb (v n r)‖ ^ 2 := hb _
        _ ≤ |b| * ‖E.emb (v n r)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self b) (sq_nonneg _)
        _ ≤ |b| * (M T) ^ 2 :=
          mul_le_mul_of_nonneg_left hsquare (abs_nonneg b)
    have hyoung := path_young_bound a ‖v n r‖ η hη
    calc
      |E.lin ν (v n r) (G.d i) +
          E.conv (G.d i) (E.emb (v n r))| ≤
          |E.lin ν (v n r) (G.d i)| +
            |E.conv (G.d i) (E.emb (v n r))| :=
        abs_add_le _ _
      _ ≤ a * ‖v n r‖ + |b| * (M T) ^ 2 :=
        add_le_add (halin _) hconv
      _ ≤ η * ‖v n r‖ ^ 2 + C := by
        dsimp only [C]
        linarith
  have hlin : Continuous (fun z : V => E.lin ν z (G.d i)) := by
    unfold EnergySystem.lin
    fun_prop
  have hconv : Continuous (fun z : V => E.conv (G.d i) (E.emb z)) :=
    (E.conv_continuous (G.d i) (G.d_mem i)).comp E.emb.continuous
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.equation i)
  refine ⟨C, hC, N, ?_⟩
  intro n hn
  have hv : ContinuousOn (v n) (Icc 0 T) :=
    (h.continuous n).mono (fun _ hr => hr.1)
  have hq : ContinuousOn (fun r => ‖v n r‖ ^ 2) (Icc 0 T) :=
    hv.norm.pow 2
  have hf : ContinuousOn
      (fun r => E.lin ν (v n r) (G.d i) +
        E.conv (G.d i) (E.emb (v n r))) (Icc 0 T) := by
    simpa only [Function.comp_def, Pi.add_apply] using
      ((hlin.add hconv).comp_continuousOn hv)
  have hforward : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      |inner ℝ (E.emb (v n s)) (E.emb (G.d i)) -
          inner ℝ (E.emb (v n t)) (E.emb (G.d i))| ≤
        η * (|M T| + 1) + C * |s - t| := by
    intro s hs t ht hst
    rw [abs_sub_comm, hN n hn s t hs.1 hst]
    exact path_integral_estimate hT (le_of_lt hη) hq hf
      (fun r hr => sq_nonneg _) (hM T hT n).2
      (hpoint n) hs ht hst
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact hforward s hs t ht hst
  · simpa only [abs_sub_comm] using hforward t ht s hs hts

private theorem path_scalar_equicontinuous {G : Frame E} {ν : ℝ} {u₀ : H}
    {v : ℕ → ℝ → V} (h : Approx G ν u₀ v) {M : ℝ → ℝ}
    (hM : ∀ T, 0 ≤ T → ∀ k,
      (∀ t ∈ Icc 0 T, ‖E.emb (v k t)‖ ≤ M T) ∧
        ∫ r in (0 : ℝ)..T, ‖v k r‖ ^ 2 ≤ M T) :
    ∀ i, ∀ T : ℝ, ∀ ε > 0, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |s - t| ≤ δ →
        |inner ℝ (E.emb (v n s)) (E.emb (G.d i)) -
            inner ℝ (E.emb (v n t)) (E.emb (G.d i))| ≤ ε := by
  intro i T ε hε
  by_cases hT : 0 ≤ T
  · let Q : ℝ := |M T| + 1
    have hQ : 0 < Q := by
      dsimp only [Q]
      positivity
    let η : ℝ := ε / (2 * Q)
    have hη : 0 < η := by
      dsimp only [η]
      exact div_pos hε (mul_pos (by norm_num) hQ)
    have hηprod : η * (2 * Q) = ε := by
      dsimp only [η]
      exact div_mul_cancel₀ ε (ne_of_gt (mul_pos (by norm_num) hQ))
    obtain ⟨C, hC, N, hN⟩ := path_scalar_modulus h hM i T hT η hη
    let δ : ℝ := ε / (2 * (C + 1))
    have hCp : 0 < C + 1 := by linarith
    have hδ : 0 < δ := by
      dsimp only [δ]
      exact div_pos hε (mul_pos (by norm_num) hCp)
    have hδprod : δ * (2 * (C + 1)) = ε := by
      dsimp only [δ]
      exact div_mul_cancel₀ ε (ne_of_gt (mul_pos (by norm_num) hCp))
    refine ⟨δ, hδ, N, ?_⟩
    intro n hn s hs t ht hst
    have hest :
        |inner ℝ (E.emb (v n s)) (E.emb (G.d i)) -
            inner ℝ (E.emb (v n t)) (E.emb (G.d i))| ≤
          η * Q + C * |s - t| :=
      hN n hn s hs t ht
    have hCδ : C * |s - t| ≤ C * δ :=
      mul_le_mul_of_nonneg_left hst hC
    nlinarith
  · refine ⟨1, zero_lt_one, 0, ?_⟩
    intro n hn s hs t ht hst
    exact (hT (hs.1.trans hs.2)).elim

private theorem path_weak_norm_le {x : ℕ → H} {y : H} {C : ℝ}
    (hb : ∀ k, ‖x k‖ ≤ C)
    (hw : ∀ a : H,
      Tendsto (fun k => inner ℝ (x k) a) atTop (𝓝 (inner ℝ y a))) :
    ‖y‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg (x 0)).trans (hb 0)
  have hself : inner ℝ y y ≤ C * ‖y‖ := by
    apply le_of_tendsto (hw y)
    exact Filter.Eventually.of_forall fun k => by
      calc
        inner ℝ (x k) y ≤ |inner ℝ (x k) y| := le_abs_self _
        _ ≤ ‖x k‖ * ‖y‖ := abs_real_inner_le_norm _ _
        _ ≤ C * ‖y‖ := mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)
  rw [real_inner_self_eq_norm_sq] at hself
  by_contra hle
  have hgt : C < ‖y‖ := lt_of_not_ge hle
  have hpos : 0 < ‖y‖ := lt_of_le_of_lt hC hgt
  have hmul := mul_lt_mul_of_pos_right hgt hpos
  nlinarith

private theorem path_inner_limit_unique {x : ℕ → H} {y z : H}
    (hy : ∀ a : H,
      Tendsto (fun k => inner ℝ (x k) a) atTop (𝓝 (inner ℝ y a)))
    (hz : ∀ a : H,
      Tendsto (fun k => inner ℝ (x k) a) atTop (𝓝 (inner ℝ z a))) :
    y = z := by
  have he : inner ℝ y (y - z) = inner ℝ z (y - z) :=
    tendsto_nhds_unique (hy (y - z)) (hz (y - z))
  have hzero : inner ℝ (y - z) (y - z) = 0 := by
    rw [inner_sub_left, he, sub_self]
  rw [real_inner_self_eq_norm_sq] at hzero
  have hnorm : ‖y - z‖ = 0 := by
    nlinarith [norm_nonneg (y - z)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private theorem path_scalar_limit_continuous {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hl : ∀ t, 0 ≤ t → Tendsto (fun n => f n t) atTop (𝓝 (F t)))
    (he : ∀ T : ℝ, ∀ ε > 0, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |s - t| ≤ δ → |f n s - f n t| ≤ ε) :
    ContinuousOn F (Ici 0) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, N, hN⟩ := he (t + 1) (ε / 2) (by positivity)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro s hs hst
  have hstabs : |s - t| < min δ 1 := by
    simpa only [Real.dist_eq] using hst
  have hsδ : |s - t| ≤ δ :=
    (le_of_lt hstabs).trans (min_le_left δ 1)
  have hsone : |s - t| < 1 :=
    lt_of_lt_of_le hstabs (min_le_right δ 1)
  have hsT : s ≤ t + 1 := by
    have hh := (abs_lt.mp hsone).2
    linarith
  have hle : ∀ᶠ n in atTop, |f n s - f n t| ≤ ε / 2 := by
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    exact hN n hn s ⟨hs, hsT⟩ t ⟨ht, by linarith⟩ hsδ
  have hlim :
      Tendsto (fun n => |f n s - f n t|) atTop (𝓝 |F s - F t|) :=
    ((hl s hs).sub (hl t ht)).abs
  have hval : |F s - F t| ≤ ε / 2 := le_of_tendsto hlim hle
  have hstrict : |F s - F t| < ε := by linarith
  simpa only [Real.dist_eq] using hstrict

private theorem path_weakly_continuous_of_dense {u : ℝ → H} {d : ℕ → H}
    (hd : Dense (Submodule.span ℝ (range d) : Set H))
    (hb : ∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C)
    (hc : ∀ i, ContinuousOn (fun t => inner ℝ (u t) (d i)) (Ici 0)) :
    ∀ a : H, ContinuousOn (fun t => inner ℝ (u t) a) (Ici 0) := by
  have hspan : ∀ a ∈ Submodule.span ℝ (range d),
      ContinuousOn (fun t => inner ℝ (u t) a) (Ici 0) := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
        obtain ⟨i, rfl⟩ := ha
        exact hc i
    | zero =>
        simpa only [inner_zero_right] using
          (continuousOn_const :
            ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Ici 0))
    | add a b ha hb hca hcb =>
        have heq :
            (fun t => inner ℝ (u t) (a + b)) =
              (fun t => inner ℝ (u t) a) +
                (fun t => inner ℝ (u t) b) := by
          funext t
          simp only [Pi.add_apply, inner_add_right]
        rw [heq]
        exact hca.add hcb
    | smul c a ha hca =>
        simpa only [inner_smul_right, smul_eq_mul] using hca.const_mul c
  intro a t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨C, hC⟩ := hb (t + 1)
  let K : ℝ := |C| + 1
  have hK : 0 < K := by
    dsimp only [K]
    positivity
  have hbound : ∀ r ∈ Icc 0 (t + 1), ‖u r‖ ≤ K := by
    intro r hr
    change ‖u r‖ ≤ |C| + 1
    linarith [hC r hr, le_abs_self C]
  have happrox_pos : 0 < ε / (4 * K) :=
    div_pos hε (mul_pos (by norm_num) hK)
  obtain ⟨b, hbspan, hab⟩ :=
    (Metric.mem_closure_iff.1 (hd a)) (ε / (4 * K)) happrox_pos
  have habnorm : ‖a - b‖ < ε / (4 * K) := by
    first
    | simpa only [dist_eq_norm] using hab
    | simpa only [dist_eq_norm, norm_sub_rev] using hab
  have hsmall : K * ‖a - b‖ < ε / 4 := by
    have hh :=
      (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hK)).mp habnorm
    nlinarith
  have herror : ∀ r ∈ Icc 0 (t + 1),
      |inner ℝ (u r) a - inner ℝ (u r) b| ≤ K * ‖a - b‖ := by
    intro r hr
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hbound r hr) (norm_nonneg _))
  obtain ⟨δ, hδ, hcont⟩ :=
    (Metric.continuousWithinAt_iff.1 (hspan b hbspan t ht))
      (ε / 2) (by positivity)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro s hs hst
  have hstabs : |s - t| < min δ 1 := by
    simpa only [Real.dist_eq] using hst
  have hsone : |s - t| < 1 :=
    lt_of_lt_of_le hstabs (min_le_right δ 1)
  have hsT : s ≤ t + 1 := by
    have hh := (abs_lt.mp hsone).2
    linarith
  have hmiddle :
      |inner ℝ (u s) b - inner ℝ (u t) b| < ε / 2 := by
    have hh := @hcont s hs (lt_of_lt_of_le hst (min_le_left δ 1))
    simpa only [Real.dist_eq] using hh
  have hleft :
      |inner ℝ (u s) a - inner ℝ (u s) b| < ε / 4 :=
    (herror s ⟨hs, hsT⟩).trans_lt hsmall
  have hright :
      |inner ℝ (u t) b - inner ℝ (u t) a| < ε / 4 := by
    rw [abs_sub_comm]
    exact (herror t ⟨ht, by linarith⟩).trans_lt hsmall
  rw [Real.dist_eq]
  calc
    |inner ℝ (u s) a - inner ℝ (u t) a| =
        |(inner ℝ (u s) a - inner ℝ (u s) b) +
          (inner ℝ (u s) b - inner ℝ (u t) b) +
          (inner ℝ (u t) b - inner ℝ (u t) a)| := by
            congr 1 <;> ring
    _ ≤ |inner ℝ (u s) a - inner ℝ (u s) b| +
          |inner ℝ (u s) b - inner ℝ (u t) b| +
          |inner ℝ (u t) b - inner ℝ (u t) a| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

/-- A subsequence of the approximations converges weakly in `H` at every time. -/
theorem Approx.exists_path {G : Frame E} {ν : ℝ} (hν : 0 < ν) {u₀ : H} {v : ℕ → ℝ → V} (h : Approx G ν u₀ v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℝ → H, IsPath E u₀ (fun k => v (φ k)) u := by
  classical
  obtain ⟨M, hM⟩ := Approx.exists_bound hν h
  let g : ℕ → ℕ → ℝ → ℝ :=
    fun n i t => inner ℝ (E.emb (v n t)) (E.emb (G.d i))
  have hb : ∀ i, ∀ T : ℝ, ∃ C : ℝ, ∀ n, ∀ t ∈ Icc 0 T,
      |g n i t| ≤ C := by
    intro i T
    by_cases hT : 0 ≤ T
    · refine ⟨M T * ‖E.emb (G.d i)‖, ?_⟩
      intro n t ht
      change |inner ℝ (E.emb (v n t)) (E.emb (G.d i))| ≤
        M T * ‖E.emb (G.d i)‖
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hM T hT n).1 t ht) (norm_nonneg _))
    · refine ⟨0, ?_⟩
      intro n t ht
      exact (hT (ht.1.trans ht.2)).elim
  have he : ∀ i, ∀ T : ℝ, ∀ ε > 0, ∃ δ > 0, ∃ N : ℕ,
      ∀ n ≥ N, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |s - t| ≤ δ → |g n i s - g n i t| ≤ ε := by
    simpa only [g] using path_scalar_equicontinuous h hM
  obtain ⟨φ, hφ, hl⟩ := exists_subseq_pointwise hb he
  have hex : ∀ t : ℝ, ∃ y : H, ∀ ht : 0 ≤ t, ∀ a : H,
      Tendsto (fun k => inner ℝ (E.emb (v (φ k) t)) a)
        atTop (𝓝 (inner ℝ y a)) := by
    intro t
    by_cases ht : 0 ≤ t
    · obtain ⟨y, hy, hyweak⟩ :=
        exists_weak_limit
          (x := fun k => E.emb (v (φ k) t))
          (C := M t)
          (d := fun i => E.emb (G.d i))
          (fun k => (hM t ht (φ k)).1 t ⟨ht, le_rfl⟩)
          G.dense_span
          (fun i => hl i t ht)
      exact ⟨y, fun _ => hyweak⟩
    · exact ⟨0, fun ht' => (ht ht').elim⟩
  choose u hu using hex
  have hbounded : ∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C := by
    intro T
    by_cases hT : 0 ≤ T
    · refine ⟨M T, ?_⟩
      intro t ht
      exact path_weak_norm_le
        (fun k => (hM T hT (φ k)).1 t ht)
        (hu t ht.1)
    · refine ⟨0, ?_⟩
      intro t ht
      exact (hT (ht.1.trans ht.2)).elim
  refine ⟨φ, hφ, u, ?_⟩
  refine
    { weak := hu
      start := ?_
      weakly_continuous := ?_
      bounded := hbounded }
  · refine path_inner_limit_unique (hu 0 le_rfl) ?_
    intro a
    exact (h.initial.comp hφ.tendsto_atTop).inner tendsto_const_nhds
  · apply path_weakly_continuous_of_dense G.dense_span hbounded
    intro i
    apply path_scalar_limit_continuous
      (f := fun k t => g (φ k) i t)
      (fun t ht => hu t ht (E.emb (G.d i)))
    intro T ε hε
    obtain ⟨δ, hδ, N, hN⟩ := he i T ε hε
    obtain ⟨K, hK⟩ :=
      Filter.eventually_atTop.1
        (hφ.tendsto_atTop.eventually (eventually_ge_atTop N))
    exact ⟨δ, hδ, K, fun k hk => hN (φ k) (hK k hk)⟩

end ShearStability.Existence
