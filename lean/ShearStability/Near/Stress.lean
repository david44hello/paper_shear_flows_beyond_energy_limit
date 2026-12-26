-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Slice
public import ShearStability.Near.Smooth
public import ShearStability.Near.MeanIntegral

/-!
# Stress against an averaged test field
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {X Z : ℝ}

private theorem stress_integrable {a : Point → ℝ} (ha : Continuous a) :
    Integrable a (D X Z).boxMeasure :=
  (memLp_of_continuous (D := D X Z) trivial ha).integrable one_le_two

private theorem stress_component_sq {ι : Type} [Fintype ι] {μ : Measure Point}
    {f : Point → EuclideanSpace ℝ ι} (w : Lp (EuclideanSpace ℝ ι) 2 μ)
    (hw : w =ᵐ[μ] f) (i : ι) :
    (∫ p, (f p i) ^ 2 ∂μ) ≤ ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_mono_of_nonneg ?_ (L2.integrable_inner (𝕜 := ℝ) w w) ?_
  · exact ae_of_all _ fun p => sq_nonneg (f p i)
  filter_upwards [hw] with p hp
  change (f p i) ^ 2 ≤ inner ℝ (w p) (w p)
  rw [hp, real_inner_self_eq_norm_sq]
  simpa only [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_component_le (f p) i) 2

private theorem stress_energy {v : Grad X Z} {f : Point → Vec} (hv : Rep v f) (i : Fin 3) :
    (∫ p, (f p i) ^ 2 + (partialD 1 (fun q => f q i) p) ^ 2 +
      (partialD 2 (fun q => f q i) p) ^ 2 ∂(D X Z).boxMeasure) ≤ 2 * ‖v‖ ^ 2 := by
  have hc := contDiff_component hv.1.smooth i
  have h₀ : Integrable (fun p => (f p i) ^ 2) (D X Z).boxMeasure :=
    stress_integrable (hc.continuous.pow 2)
  have hd (j : Fin 3) :
      Integrable (fun p => (gradient f p (j, i)) ^ 2) (D X Z).boxMeasure := by
    simp only [gradient_apply]
    exact stress_integrable ((continuous_partialD hc j).pow 2)
  have h₀₁ : Integrable (fun p => (f p i) ^ 2 + (gradient f p (1, i)) ^ 2)
      (D X Z).boxMeasure := h₀.add (hd 1)
  change (∫ p, (f p i) ^ 2 + (gradient f p (1, i)) ^ 2 +
    (gradient f p (2, i)) ^ 2 ∂(D X Z).boxMeasure) ≤ _
  rw [integral_add h₀₁ (hd 2), integral_add h₀ (hd 1)]
  have hfst := stress_component_sq (v : Pair (D X Z)).fst hv.2.1 i
  have hsnd (j : Fin 3) :=
    stress_component_sq (v : Pair (D X Z)).snd hv.2.2 (j, i)
  refine (add_le_add (add_le_add hfst (hsnd 1)) (hsnd 2)).trans ?_
  have he : ‖v‖ ^ 2 =
      ‖(v : Pair (D X Z)).fst‖ ^ 2 + ‖(v : Pair (D X Z)).snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (v : Pair (D X Z))
  rw [he]
  linarith only [sq_nonneg ‖(v : Pair (D X Z)).fst‖]

private theorem stress_mean_sq (hX : 0 < X) (a : Point → ℝ) :
    (∫ p, (meanX X a p) ^ 2 ∂(D X Z).boxMeasure) =
      X * ∫ yz, (meanX X a (0, yz)) ^ 2 ∂cross Z := by
  have he := integral_fun_snd (μ := volume.restrict (Ioo (0 : ℝ) X))
    (ν := Channel.lineMeasure.prod (volume.restrict (Ioo (0 : ℝ) Z)))
    (fun yz => (meanX X a (0, yz)) ^ 2)
  rw [measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le hX.le,
    sub_zero, smul_eq_mul] at he
  rw [Channel.boxMeasure_eq]
  simpa only [meanX, cross, Channel.lineMeasure] using he

private theorem stress_slice (hX : 0 < X) (hZ : 0 < Z) :
    ∃ K > (0 : ℝ), ∀ (v : Grad X Z) (f : Point → Vec), Rep v f → ∀ i : Fin 3,
      (∫ p, (meanX X (fun q => (f q i) ^ 2) p) ^ 2 ∂(D X Z).boxMeasure) ≤
        (K * ‖embVH _ v‖ * ‖v‖) ^ 2 := by
  obtain ⟨C, hC, h⟩ := slice_bound hX hZ
  refine ⟨Real.sqrt (2 * X * C), by positivity, ?_⟩
  intro v f hv i
  have hi : ContDiff ℝ ∞ (fun p => f p i) := contDiff_euclidean.1 hv.1.smooth i
  have hz : ∀ p : Point, 1 ≤ |p.2.1| → f p i = 0 := by
    obtain ⟨ρ, hρ, hw⟩ := hv.1.zero_near_walls
    intro p hp
    have hp' : ρ ≤ (D X Z).height p := hρ.le.trans hp
    simp [hw p hp']
  have hsl := h (fun p => f p i) hi hz
  have hu : (∫ p, (f p i) ^ 2 ∂(D X Z).boxMeasure) ≤ ‖embVH _ v‖ ^ 2 := by
    rw [norm_embVH]
    exact stress_component_sq (v : Pair (D X Z)).fst hv.2.1 i
  rw [stress_mean_sq hX]
  calc
    _ ≤ X * (C * ‖embVH _ v‖ ^ 2 * (2 * ‖v‖ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (hsl.trans ?_) hX.le
      refine mul_le_mul (mul_le_mul_of_nonneg_left hu hC.le) (stress_energy hv i)
        ?_ (by positivity)
      exact integral_nonneg fun _ =>
        add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

private theorem stress_pair_bound (hX : 0 < X) {a : Point → ℝ}
    (ha : Continuous a) (ha₀ : ∀ p, 0 ≤ a p)
    {G : Point → Mat} (hG : Continuous G) (hx : ∀ p : Point, G p = G (0, p.2))
    (w : L2Mat (D X Z)) (hw : w =ᵐ[(D X Z).boxMeasure] G)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : (∫ p, (meanX X a p) ^ 2 ∂(D X Z).boxMeasure) ≤ B ^ 2) :
    (∫ p, a p * ‖G p‖ ∂(D X Z).boxMeasure) ≤ B * ‖w‖ := by
  have hm := memLp_of_continuous (D := D X Z) trivial (meanX_cont X ha)
  have hm₀ (p : Point) : 0 ≤ meanX X a p := by
    unfold meanX
    exact mul_nonneg (inv_nonneg.mpr hX.le) (integral_nonneg fun x => ha₀ (x, p.2))
  have he : ‖hm.toLp (meanX X a)‖ ^ 2 =
      ∫ p, (meanX X a p) ^ 2 ∂(D X Z).boxMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with p hp
    rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hn : ‖hm.toLp (meanX X a)‖ ≤ B := le_of_sq_le_sq (he.trans_le hb) hB
  rw [← meanX_pair hX Z ha hG.norm (fun p => congrArg norm (hx p))]
  calc
    _ = ∫ p, ‖hm.toLp (meanX X a) p‖ * ‖w p‖ ∂(D X Z).boxMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp, hw] with p hp hq
      rw [hp, hq, Real.norm_eq_abs, abs_of_nonneg (hm₀ p)]
    _ ≤ ‖hm.toLp (meanX X a)‖ * ‖w‖ :=
      IsBilinearDensity.integral_norm_mul_norm_le _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)

private theorem stress_gradient_first (hX : 0 < X) {g : Point → Vec}
    (hg : IsTestField (D X Z) g) (p : Point) :
    gradient (first (avg X g)) p = gradient (first (avg X g)) (0, p.2) := by
  ext ⟨j, i⟩
  simp only [grad_first (avg_smooth X hg.smooth),
    grad_avg hX hg.smooth hg.repeats.1, meanX]

private theorem stress_density_bound (u : Vec) (A : Mat) :
    ‖∑ l, ∑ i, u i * u l * A (l, i)‖ ≤ 9 * ∑ i, (u i) ^ 2 * ‖A‖ := by
  have hu : (∑ i, (u i) ^ 2) = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum_mul]
    simp only [pow_two]
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ∑ l, |∑ i, u i * u l * A (l, i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, ∑ i, |u i * u l * A (l, i)| :=
      Finset.sum_le_sum fun l _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin 3, ∑ _i : Fin 3, ‖u‖ ^ 2 * ‖A‖ := by
      refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_mul, pow_two]
      exact mul_le_mul
        (mul_le_mul (abs_component_le u i) (abs_component_le u l)
          (abs_nonneg _) (norm_nonneg _))
        (abs_component_le A (l, i)) (abs_nonneg _) (by positivity)
    _ = 9 * (‖u‖ ^ 2 * ‖A‖) := by simp <;> ring
    _ = _ := by rw [← Finset.sum_mul, hu]

private theorem stress_sum_bound {v w : Grad X Z} {f g : Point → Vec}
    (hv : Rep v f) (hw : Rep w g) {B : ℝ}
    (h : ∀ i : Fin 3,
      (∫ p, (f p i) ^ 2 * ‖gradient g p‖ ∂(D X Z).boxMeasure) ≤ B) :
    |convPair (D X Z) w (embVH _ v)| ≤ 27 * B := by
  let b (i : Fin 3) (p : Point) := (f p i) ^ 2 * ‖gradient g p‖
  have hi (i : Fin 3) : Integrable (b i) (D X Z).boxMeasure :=
    stress_integrable (((contDiff_component hv.1.smooth i).continuous.pow 2).mul
      (continuous_gradient hw.1.smooth).norm)
  have hsum : Integrable (fun p => ∑ i, b i p) (D X Z).boxMeasure :=
    integrable_finsetSum _ fun i _ => hi i
  rw [← Real.norm_eq_abs, coe_embVH, convPair]
  calc
    _ ≤ ∫ p, 9 * ∑ i, b i p ∂(D X Z).boxMeasure := by
      refine norm_integral_le_of_norm_le (hsum.const_mul 9) ?_
      filter_upwards [hv.2.1, hw.2.2] with p hp hq
      rw [hp, hq]
      exact stress_density_bound (f p) (gradient g p)
    _ = 9 * ∑ i, ∫ p, b i p ∂(D X Z).boxMeasure := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
    _ ≤ 9 * ∑ _i : Fin 3, B := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by norm_num)
    _ = _ := by simp <;> ring

theorem stress_bound (hX : 0 < X) (hZ : 0 < Z) (M : Average X Z) :
    ∃ C > (0 : ℝ), ∀ v ∈ testV (D X Z), ∀ φ ∈ testV (D X Z),
      |convPair (D X Z) (M.J φ) (embVH _ v)| ≤ C * ‖embVH _ v‖ * ‖v‖ * ‖φ‖ := by
  obtain ⟨K, hK, hs⟩ := stress_slice hX hZ
  refine ⟨27 * K * (‖M.J‖ + 1), by positivity, ?_⟩
  intro v hv φ hφ
  obtain ⟨f, hf⟩ : ∃ f, Rep v f := mem_testV.mp hv
  obtain ⟨g, hg⟩ : ∃ g, Rep φ g := mem_testV.mp hφ
  have hj := M.component hg
  have hjnorm : ‖(M.J φ : Pair (D X Z)).snd‖ ≤ (‖M.J‖ + 1) * ‖φ‖ := by
    calc
      _ ≤ ‖M.J φ‖ := WithLp.norm_snd_le _ (M.J φ : Pair (D X Z))
      _ ≤ ‖M.J‖ * ‖φ‖ := M.J.le_opNorm φ
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  have hbound (i : Fin 3) :
      (∫ p, (f p i) ^ 2 * ‖gradient (first (avg X g)) p‖ ∂(D X Z).boxMeasure) ≤
        (K * ‖embVH _ v‖ * ‖v‖) * ‖(M.J φ : Pair (D X Z)).snd‖ := by
    exact stress_pair_bound hX ((contDiff_component hf.1.smooth i).continuous.pow 2)
      (fun _ => sq_nonneg _) (continuous_gradient hj.1.smooth)
      (stress_gradient_first hX hg.1) (M.J φ : Pair (D X Z)).snd hj.2.2
      (B := K * ‖embVH _ v‖ * ‖v‖) (by positivity) (hs v f hf i)
  calc
    _ ≤ 27 * ((K * ‖embVH _ v‖ * ‖v‖) * ‖(M.J φ : Pair (D X Z)).snd‖) :=
      stress_sum_bound hf hj hbound
    _ ≤ 27 * ((K * ‖embVH _ v‖ * ‖v‖) * ((‖M.J‖ + 1) * ‖φ‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjnorm (by positivity))
        (by norm_num)
    _ = _ := by ring

end ShearStability.Near

end
