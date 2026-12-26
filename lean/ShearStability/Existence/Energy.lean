-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Existence.Bounds

/-!
# The energy inequality in the limit
-/

@[expose] public section

namespace ShearStability.Existence

open MeasureTheory Set Filter Topology

open Abstract

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [TopologicalSpace.SeparableSpace V] {E : EnergySystem H V}

private lemma dir_nonneg (x : V) : 0 ≤ E.dir x x := by
  obtain ⟨c, hc, hcoerc⟩ := E.dir_coercive
  exact (mul_nonneg hc.le (sq_nonneg ‖x‖)).trans (hcoerc x)

private lemma exists_prod_bound_nonneg :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : V, |E.prod x y| ≤ C * ‖E.emb x‖ * ‖E.emb y‖ := by
  obtain ⟨C₀, hC₀⟩ := E.prod_bound
  refine ⟨max C₀ 0, le_max_right _ _, fun x y => (hC₀ x y).trans ?_⟩
  calc C₀ * ‖E.emb x‖ * ‖E.emb y‖
      = C₀ * (‖E.emb x‖ * ‖E.emb y‖) := by ring
    _ ≤ max C₀ 0 * (‖E.emb x‖ * ‖E.emb y‖) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = max C₀ 0 * ‖E.emb x‖ * ‖E.emb y‖ := by ring

private lemma intervalIntegrable_bilin_of_memLp (Q : V →L[ℝ] V →L[ℝ] ℝ) {w : ℝ → V}
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (hw : MemLp w 2 (volume.restrict (Ioc 0 t))) :
    IntervalIntegrable (fun r => Q (w r) (w r)) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  have hw' : MemLp w 2 (volume.restrict (Ioc s t)) :=
    hw.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left hs0) le_rfl)
  have hmeas : AEStronglyMeasurable (fun r => Q (w r) (w r)) (volume.restrict (Ioc s t)) :=
    (Q.continuous.clm_apply continuous_id).comp_aestronglyMeasurable hw'.aestronglyMeasurable
  refine (hw'.norm.integrable_sq.const_mul ‖Q‖).mono' hmeas (Eventually.of_forall fun r => ?_)
  calc ‖Q (w r) (w r)‖
      ≤ ‖Q (w r)‖ * ‖w r‖ := (Q (w r)).le_opNorm (w r)
    _ ≤ (‖Q‖ * ‖w r‖) * ‖w r‖ := mul_le_mul_of_nonneg_right (Q.le_opNorm (w r)) (norm_nonneg _)
    _ = ‖Q‖ * ‖w r‖ ^ 2 := by ring

private lemma intervalIntegrable_bilin_of_continuousOn (Q : V →L[ℝ] V →L[ℝ] ℝ) {v : ℝ → V}
    (hv : ContinuousOn v (Ici 0)) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => Q (v r) (v r)) volume s t :=
  ((Q.continuous.clm_apply continuous_id).comp_continuousOn
    (hv.mono fun _ hr => hs0.trans hr.1)).intervalIntegrable_of_Icc hst

private lemma integrableOn_norm_diff_and_sq {v : ℝ → V} {u : ℝ → H} {w : ℝ → V} {T B₁ B₂ : ℝ}
    (hT : 0 ≤ T) (hv_cont : ContinuousOn v (Ici 0))
    (hv_bound : ∀ r ∈ Icc 0 T, ‖E.emb (v r)‖ ≤ B₁)
    (hu_bound : ∀ r ∈ Icc 0 T, ‖u r‖ ≤ B₂)
    (hlift : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), E.emb (w t) = u t)
    (hwT : MemLp w 2 (volume.restrict (Ioc 0 T))) :
    IntegrableOn (fun r => ‖E.emb (v r) - u r‖) (Ioc 0 T) volume ∧
      IntegrableOn (fun r => ‖E.emb (v r) - u r‖ ^ 2) (Ioc 0 T) volume := by
  have hv_meas : AEStronglyMeasurable (fun r => E.emb (v r)) (volume.restrict (Ioc 0 T)) :=
    (E.emb.continuous.comp_continuousOn (hv_cont.mono fun _ hr => hr.1.le)).aestronglyMeasurable
      measurableSet_Ioc
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Ioc 0 T)) :=
    (E.emb.continuous.comp_aestronglyMeasurable hwT.aestronglyMeasurable).congr
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hlift)
  have hmeas : AEStronglyMeasurable (fun r => E.emb (v r) - u r) (volume.restrict (Ioc 0 T)) :=
    hv_meas.sub hu_meas
  let B : ℝ := max B₁ 0 + max B₂ 0
  have hbound : ∀ r ∈ Ioc 0 T, ‖E.emb (v r) - u r‖ ≤ B := fun r hr => by
    have h1 : ‖E.emb (v r)‖ ≤ max B₁ 0 := (hv_bound r ⟨hr.1.le, hr.2⟩).trans (le_max_left _ _)
    have h2 : ‖u r‖ ≤ max B₂ 0 := (hu_bound r ⟨hr.1.le, hr.2⟩).trans (le_max_left _ _)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hconst : ∀ c : ℝ, IntegrableOn (fun _ => c) (Ioc 0 T) volume := fun c =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp intervalIntegrable_const
  refine ⟨?_, ?_⟩
  · refine (hconst B).mono' hmeas.norm (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbound r hr
  · refine (hconst (B ^ 2)).mono' ((continuous_pow 2).comp_aestronglyMeasurable hmeas.norm)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (E.emb (v r) - u r), hbound r hr]

private lemma tendsto_integral_norm_diff {G : Frame E} {ν : ℝ} (hν : 0 < ν) {u₀ : H}
    {v : ℕ → ℝ → V} (h : Approx G ν u₀ v) {u : ℝ → H} (hu : IsPath E u₀ v u) {w : ℝ → V}
    {T : ℝ} (hT : 0 ≤ T)
    (hL2 : Tendsto (fun k => ∫ r in (0 : ℝ)..T, ‖E.emb (v k r) - u r‖ ^ 2) atTop (𝓝 0))
    (hlift : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), E.emb (w t) = u t)
    (hwT : MemLp w 2 (volume.restrict (Ioc 0 T))) :
    Tendsto (fun k => ∫ r in (0 : ℝ)..T, ‖E.emb (v k r) - u r‖) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := h.exists_bound hν
  obtain ⟨Cu, hCu⟩ := hu.bounded T
  have hint : ∀ k, IntegrableOn (fun r => ‖E.emb (v k r) - u r‖) (Ioc 0 T) volume ∧
      IntegrableOn (fun r => ‖E.emb (v k r) - u r‖ ^ 2) (Ioc 0 T) volume := fun k =>
    integrableOn_norm_diff_and_sq hT (h.continuous k) (hM T hT k).1 hCu hlift hwT
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (2 * (T + 1))
  have hη_pos : 0 < η := by positivity
  have hηT : η * T < ε / 2 := by
    have h1 : T < T + 1 := by linarith
    have h2 : η * T < η * (T + 1) := mul_lt_mul_of_pos_left h1 hη_pos
    have h3 : η * (T + 1) = ε / 2 := by
      dsimp [η]
      field_simp
    linarith
  have hδ : 0 < (ε / 2) * (4 * η) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hL2.eventually (Iio_mem_nhds hδ))
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _)]
  have h1 := (hint k).1
  have h2 := (hint k).2
  have hconst_int : IntegrableOn (fun _ => η) (Ioc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp intervalIntegrable_const
  have hle : ∫ r in (0 : ℝ)..T, ‖E.emb (v k r) - u r‖ ≤
      ∫ r in (0 : ℝ)..T, (η + (4 * η)⁻¹ * ‖E.emb (v k r) - u r‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine integral_mono h1 (hconst_int.add (h2.const_mul (4 * η)⁻¹)) fun r => ?_
    have hsq : 0 ≤ (4 * η)⁻¹ * (‖E.emb (v k r) - u r‖ - 2 * η) ^ 2 := by positivity
    have heq : η + (4 * η)⁻¹ * ‖E.emb (v k r) - u r‖ ^ 2 - ‖E.emb (v k r) - u r‖ =
        (4 * η)⁻¹ * (‖E.emb (v k r) - u r‖ - 2 * η) ^ 2 := by
      field_simp
      ring
    linarith
  have hcalc : ∫ r in (0 : ℝ)..T, (η + (4 * η)⁻¹ * ‖E.emb (v k r) - u r‖ ^ 2) =
      η * T + (4 * η)⁻¹ * ∫ r in (0 : ℝ)..T, ‖E.emb (v k r) - u r‖ ^ 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr h2).const_mul (4 * η)⁻¹),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm T η,
        intervalIntegral.integral_const_mul]
  have hlt2 : (4 * η)⁻¹ * ∫ r in (0 : ℝ)..T, ‖E.emb (v k r) - u r‖ ^ 2 < ε / 2 := by
    have hmul := mul_lt_mul_of_pos_left (hN k hk) (by positivity : (0 : ℝ) < (4 * η)⁻¹)
    have heq : (4 * η)⁻¹ * ((ε / 2) * (4 * η)) = ε / 2 := by field_simp
    linarith
  linarith

private lemma tendsto_integral_prod {G : Frame E} {ν : ℝ} (hν : 0 < ν) {u₀ : H}
    {v : ℕ → ℝ → V} (h : Approx G ν u₀ v) {u : ℝ → H} (hu : IsPath E u₀ v u) {w : ℝ → V}
    (hs : ∀ T, 0 ≤ T → Tendsto (fun k => ∫ r in (0 : ℝ)..T, ‖E.emb (v k r) - u r‖ ^ 2) atTop (𝓝 0))
    (hlift : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), E.emb (w t) = u t)
    (hw : ∀ T, MemLp w 2 (volume.restrict (Ioc 0 T)))
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun k => ∫ r in s..t, E.prod (v k r) (v k r)) atTop
      (𝓝 (∫ r in s..t, E.prod (w r) (w r))) := by
  have ht : 0 ≤ t := hs0.trans hst
  obtain ⟨M, hM⟩ := h.exists_bound hν
  obtain ⟨Cu, hCu⟩ := hu.bounded t
  obtain ⟨C, hC_nn, hC⟩ := exists_prod_bound_nonneg (E := E)
  let K : ℝ := max (max (M t) Cu) 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  have hv_int : ∀ k, IntervalIntegrable (fun r => E.prod (v k r) (v k r)) volume s t := fun k =>
    intervalIntegrable_bilin_of_continuousOn E.prod (h.continuous k) hs0 hst
  have hw_int : IntervalIntegrable (fun r => E.prod (w r) (w r)) volume s t :=
    intervalIntegrable_bilin_of_memLp E.prod hs0 hst (hw t)
  have hdiff_int : ∀ k, IntegrableOn (fun r => ‖E.emb (v k r) - u r‖) (Ioc 0 t) volume := fun k =>
    (integrableOn_norm_diff_and_sq ht (h.continuous k) (hM t ht k).1 hCu hlift (hw t)).1
  have hle : ∀ k, |(∫ r in s..t, E.prod (v k r) (v k r)) - (∫ r in s..t, E.prod (w r) (w r))| ≤
      2 * C * K * ∫ r in (0 : ℝ)..t, ‖E.emb (v k r) - u r‖ := fun k => by
    rw [← intervalIntegral.integral_sub (hv_int k) hw_int,
        intervalIntegral.integral_of_le hst, ← Real.norm_eq_abs]
    have hsub_int : IntegrableOn (fun r => E.prod (v k r) (v k r) - E.prod (w r) (w r)) (Ioc s t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp ((hv_int k).sub hw_int)
    have hdiff_st : IntegrableOn (fun r => ‖E.emb (v k r) - u r‖) (Ioc s t) volume :=
      (hdiff_int k).mono_set (Ioc_subset_Ioc_left hs0)
    have hdiff_0s : IntegrableOn (fun r => ‖E.emb (v k r) - u r‖) (Ioc 0 s) volume :=
      (hdiff_int k).mono_set (Ioc_subset_Ioc_right hst)
    have hae : ∀ᵐ r ∂volume.restrict (Ioc s t),
        ‖E.prod (v k r) (v k r) - E.prod (w r) (w r)‖ ≤ 2 * C * K * ‖E.emb (v k r) - u r‖ := by
      have hlift_st : ∀ᵐ r ∂volume.restrict (Ioc s t), E.emb (w r) = u r :=
        ae_restrict_of_ae_restrict_of_subset ((Ioc_subset_Ioc_left hs0).trans Ioc_subset_Ioi_self) hlift
      filter_upwards [hlift_st, ae_restrict_mem measurableSet_Ioc] with r hr hmem
      rw [Real.norm_eq_abs]
      have hsub_eq : E.prod (v k r) (v k r) - E.prod (w r) (w r) =
          E.prod (v k r - w r) (v k r) + E.prod (w r) (v k r - w r) := by
        rw [map_sub, ContinuousLinearMap.sub_apply, map_sub]
        ring
      rw [hsub_eq]
      have hr0t : r ∈ Icc 0 t := ⟨hs0.trans hmem.1.le, hmem.2⟩
      have hvK : ‖E.emb (v k r)‖ ≤ K :=
        ((hM t ht k).1 r hr0t).trans ((le_max_left _ _).trans (le_max_left _ _))
      have hwK : ‖E.emb (w r)‖ ≤ K := by
        rw [hr]
        exact (hCu r hr0t).trans ((le_max_right _ _).trans (le_max_left _ _))
      have h1 : |E.prod (v k r - w r) (v k r)| ≤ C * ‖E.emb (v k r) - u r‖ * K := by
        calc |E.prod (v k r - w r) (v k r)|
            ≤ C * ‖E.emb (v k r - w r)‖ * ‖E.emb (v k r)‖ := hC _ _
          _ = C * ‖E.emb (v k r) - u r‖ * ‖E.emb (v k r)‖ := by rw [map_sub, hr]
          _ ≤ C * ‖E.emb (v k r) - u r‖ * K := mul_le_mul_of_nonneg_left hvK (by positivity)
      have h2 : |E.prod (w r) (v k r - w r)| ≤ C * K * ‖E.emb (v k r) - u r‖ := by
        calc |E.prod (w r) (v k r - w r)|
            ≤ C * ‖E.emb (w r)‖ * ‖E.emb (v k r - w r)‖ := hC _ _
          _ = C * ‖E.emb (w r)‖ * ‖E.emb (v k r) - u r‖ := by rw [map_sub, hr]
          _ ≤ C * K * ‖E.emb (v k r) - u r‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwK hC_nn) (norm_nonneg _)
      calc |E.prod (v k r - w r) (v k r) + E.prod (w r) (v k r - w r)|
          ≤ |E.prod (v k r - w r) (v k r)| + |E.prod (w r) (v k r - w r)| := abs_add_le _ _
        _ ≤ C * ‖E.emb (v k r) - u r‖ * K + C * K * ‖E.emb (v k r) - u r‖ := add_le_add h1 h2
        _ = 2 * C * K * ‖E.emb (v k r) - u r‖ := by ring
    have hst_le_0t : ∫ r in Ioc s t, ‖E.emb (v k r) - u r‖ ≤ ∫ r in (0 : ℝ)..t, ‖E.emb (v k r) - u r‖ := by
      rw [← intervalIntegral.integral_of_le hst]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs0).mpr hdiff_0s)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hdiff_st)
      have hnn : 0 ≤ ∫ r in (0 : ℝ)..s, ‖E.emb (v k r) - u r‖ :=
        intervalIntegral.integral_nonneg hs0 fun _ _ => norm_nonneg _
      linarith
    calc ‖∫ r in Ioc s t, (E.prod (v k r) (v k r) - E.prod (w r) (w r))‖
        ≤ ∫ r in Ioc s t, ‖E.prod (v k r) (v k r) - E.prod (w r) (w r)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ r in Ioc s t, (2 * C * K * ‖E.emb (v k r) - u r‖) :=
          integral_mono_ae hsub_int.norm (hdiff_st.const_mul (2 * C * K)) hae
      _ = 2 * C * K * ∫ r in Ioc s t, ‖E.emb (v k r) - u r‖ := integral_const_mul _ _
      _ ≤ 2 * C * K * ∫ r in (0 : ℝ)..t, ‖E.emb (v k r) - u r‖ :=
          mul_le_mul_of_nonneg_left hst_le_0t (by positivity)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [Real.norm_eq_abs]
  refine squeeze_zero (fun _ => abs_nonneg _) hle ?_
  have hlim : Tendsto (fun k => 2 * C * K * ∫ r in (0 : ℝ)..t, ‖E.emb (v k r) - u r‖) atTop
      (𝓝 (2 * C * K * 0)) :=
    (tendsto_integral_norm_diff hν h hu ht (hs t ht) hlift (hw t)).const_mul (2 * C * K)
  rwa [mul_zero] at hlim

private lemma energy_ineq_of_strong_subseq {G : Frame E} {ν : ℝ} (hν : 0 < ν) {u₀ : H}
    {v : ℕ → ℝ → V} (h : Approx G ν u₀ v) {u : ℝ → H} (hu : IsPath E u₀ v u) {w : ℝ → V}
    (hs : ∀ T, 0 ≤ T → Tendsto (fun k => ∫ r in (0 : ℝ)..T, ‖E.emb (v k r) - u r‖ ^ 2) atTop (𝓝 0))
    (hlift : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), E.emb (w t) = u t)
    (hw : ∀ T, MemLp w 2 (volume.restrict (Ioc 0 T)))
    (hlow : ∀ Q : V →L[ℝ] V →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) → (∀ x, 0 ≤ Q x x) → ∀ s t, 0 ≤ s → s ≤ t → ∀ l : ℝ,
      (∀ ε > 0, ∃ᶠ k in atTop, ∫ r in s..t, Q (v k r) (v k r) ≤ l + ε) → ∫ r in s..t, Q (w r) (w r) ≤ l)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) {θ : ℕ → ℕ} (hθ : StrictMono θ)
    (hstrong : Tendsto (fun j => E.emb (v (θ j) s)) atTop (𝓝 (u s))) :
    ‖u t‖ ^ 2 + 2 * ∫ r in s..t, E.energy ν (w r) ≤ ‖u s‖ ^ 2 := by
  have h2ν : 0 < 2 * ν := by linarith
  let rhs : ℕ → ℝ := fun k =>
    (‖E.emb (v k s)‖ ^ 2 - 2 * inner ℝ (E.emb (v k t)) (u t) + ‖u t‖ ^ 2 -
      2 * ∫ r in s..t, E.prod (v k r) (v k r)) / (2 * ν)
  let l : ℝ := (‖u s‖ ^ 2 - ‖u t‖ ^ 2 - 2 * ∫ r in s..t, E.prod (w r) (w r)) / (2 * ν)
  have hdir_le : ∀ k, ∫ r in s..t, E.dir (v k r) (v k r) ≤ rhs k := fun k => by
    have hen := h.energy k s t hs0 hst
    have he_split : ∫ r in s..t, E.energy ν (v k r) =
        ν * (∫ r in s..t, E.dir (v k r) (v k r)) + ∫ r in s..t, E.prod (v k r) (v k r) := by
      simp only [EnergySystem.energy]
      rw [intervalIntegral.integral_add
            ((intervalIntegrable_bilin_of_continuousOn E.dir (h.continuous k) hs0 hst).const_mul ν)
            (intervalIntegrable_bilin_of_continuousOn E.prod (h.continuous k) hs0 hst),
          intervalIntegral.integral_const_mul]
    have hnorm : 2 * inner ℝ (E.emb (v k t)) (u t) - ‖u t‖ ^ 2 ≤ ‖E.emb (v k t)‖ ^ 2 := by
      have hsq : 0 ≤ ‖E.emb (v k t) - u t‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at hsq
      linarith
    have hmul : (∫ r in s..t, E.dir (v k r) (v k r)) * (2 * ν) =
        2 * (ν * ∫ r in s..t, E.dir (v k r) (v k r)) := by ring
    dsimp [rhs]
    rw [le_div_iff₀ h2ν, hmul]
    linarith
  have hrhs : Tendsto (fun j => rhs (θ j)) atTop (𝓝 l) := by
    have h1 : Tendsto (fun j => ‖E.emb (v (θ j) s)‖ ^ 2) atTop (𝓝 (‖u s‖ ^ 2)) :=
      hstrong.norm.pow 2
    have h2 : Tendsto (fun j => inner ℝ (E.emb (v (θ j) t)) (u t)) atTop (𝓝 (‖u t‖ ^ 2)) := by
      have h2' : Tendsto (fun j => inner ℝ (E.emb (v (θ j) t)) (u t)) atTop
          (𝓝 (inner ℝ (u t) (u t))) :=
        (hu.weak t (hs0.trans hst) (u t)).comp hθ.tendsto_atTop
      rwa [real_inner_self_eq_norm_sq] at h2'
    have h3 : Tendsto (fun j => ∫ r in s..t, E.prod (v (θ j) r) (v (θ j) r)) atTop
        (𝓝 (∫ r in s..t, E.prod (w r) (w r))) :=
      (tendsto_integral_prod hν h hu hs hlift hw hs0 hst).comp hθ.tendsto_atTop
    have hnum : Tendsto (fun j =>
        ‖E.emb (v (θ j) s)‖ ^ 2 - 2 * inner ℝ (E.emb (v (θ j) t)) (u t) + ‖u t‖ ^ 2 -
          2 * ∫ r in s..t, E.prod (v (θ j) r) (v (θ j) r)) atTop
        (𝓝 (‖u s‖ ^ 2 - 2 * ‖u t‖ ^ 2 + ‖u t‖ ^ 2 - 2 * ∫ r in s..t, E.prod (w r) (w r))) :=
      ((h1.sub (h2.const_mul 2)).add tendsto_const_nhds).sub (h3.const_mul 2)
    have hdiv := hnum.div_const (2 * ν)
    have hl_eq :
        (‖u s‖ ^ 2 - 2 * ‖u t‖ ^ 2 + ‖u t‖ ^ 2 - 2 * ∫ r in s..t, E.prod (w r) (w r)) / (2 * ν) =
          l := by
      dsimp [l]
      ring
    rwa [hl_eq] at hdiv
  have hdir_w : ∫ r in s..t, E.dir (w r) (w r) ≤ l := by
    refine hlow E.dir E.dir_symm (fun x => dir_nonneg (E := E) x) s t hs0 hst l ?_
    intro ε hε
    obtain ⟨J, hJ⟩ :=
      Filter.eventually_atTop.mp (hrhs.eventually (Iio_mem_nhds (by linarith : l < l + ε)))
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨θ (max J N), (le_max_right J N).trans (hθ.id_le _), ?_⟩
    exact (hdir_le (θ (max J N))).trans (hJ (max J N) (le_max_left J N)).le
  dsimp [l] at hdir_w
  rw [le_div_iff₀ h2ν] at hdir_w
  have hmul : (∫ r in s..t, E.dir (w r) (w r)) * (2 * ν) =
      2 * (ν * ∫ r in s..t, E.dir (w r) (w r)) := by ring
  rw [hmul] at hdir_w
  have hw_split : ∫ r in s..t, E.energy ν (w r) =
      ν * (∫ r in s..t, E.dir (w r) (w r)) + ∫ r in s..t, E.prod (w r) (w r) := by
    simp only [EnergySystem.energy]
    rw [intervalIntegral.integral_add
          ((intervalIntegrable_bilin_of_memLp E.dir hs0 hst (hw t)).const_mul ν)
          (intervalIntegrable_bilin_of_memLp E.prod hs0 hst (hw t)),
        intervalIntegral.integral_const_mul]
  linarith

private lemma ae_exists_subseq_tendsto_on_Ioc {G : Frame E} {ν : ℝ} (hν : 0 < ν) {u₀ : H}
    {v : ℕ → ℝ → V} (h : Approx G ν u₀ v) {u : ℝ → H} (hu : IsPath E u₀ v u) {w : ℝ → V}
    {T : ℝ} (hT : 0 ≤ T)
    (hL2 : Tendsto (fun k => ∫ r in (0 : ℝ)..T, ‖E.emb (v k r) - u r‖ ^ 2) atTop (𝓝 0))
    (hlift : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), E.emb (w t) = u t)
    (hwT : MemLp w 2 (volume.restrict (Ioc 0 T))) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      Tendsto (fun j => E.emb (v (θ j) s)) atTop (𝓝 (u s)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let f : ℕ → ℝ → ℝ := fun k r => ‖E.emb (v k r) - u r‖ ^ 2
  obtain ⟨M, hM⟩ := h.exists_bound hν
  obtain ⟨Cu, hCu⟩ := hu.bounded T
  have hf_int : ∀ k, Integrable (f k) μ := fun k =>
    (integrableOn_norm_diff_and_sq hT (h.continuous k) (hM T hT k).1 hCu hlift hwT).2
  have hL2' : Tendsto (fun k => ∫ r, f k r ∂μ) atTop (𝓝 0) := by
    have heq : (fun k => ∫ r in (0 : ℝ)..T, ‖E.emb (v k r) - u r‖ ^ 2) = fun k => ∫ r, f k r ∂μ := by
      ext k
      exact intervalIntegral.integral_of_le hT
    rwa [heq] at hL2
  have hN : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∫ r, f k r ∂μ < (1 / 2 : ℝ) ^ j := fun j =>
    Filter.eventually_atTop.mp (hL2'.eventually (Iio_mem_nhds (by positivity)))
  choose N hN using hN
  let θ : ℕ → ℕ := Nat.rec (N 0) fun j prev => max (prev + 1) (N (j + 1))
  have hθ_mono : StrictMono θ := strictMono_nat_of_lt_succ fun j => by
    change θ j < max (θ j + 1) (N (j + 1))
    omega
  have hθ_bound : ∀ j, ∫ r, f (θ j) r ∂μ < (1 / 2 : ℝ) ^ j := by
    intro j
    cases j with
    | zero => exact hN 0 (N 0) le_rfl
    | succ j => exact hN (j + 1) _ (le_max_right _ _)
  let g : ℕ → ℝ → ENNReal := fun j r => ENNReal.ofReal (f (θ j) r)
  have hg_meas : ∀ j, AEMeasurable (g j) μ := fun j =>
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hf_int (θ j)).aemeasurable
  let g' : ℕ → ℝ → ENNReal := fun j => (hg_meas j).mk (g j)
  let G' : ℝ → ENNReal := fun r => ∑' j, g' j r
  have hG'_meas : Measurable G' :=
    Measurable.ennreal_tsum fun j => (hg_meas j).measurable_mk
  have hGG' : (fun r => ∑' j, g j r) =ᵐ[μ] G' :=
    (ae_all_iff.mpr fun j => (hg_meas j).ae_eq_mk).mono fun r hr => tsum_congr hr
  have hgeom_sum : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hlint_lt : ∫⁻ r, G' r ∂μ < ⊤ := by
    rw [← lintegral_congr_ae hGG', lintegral_tsum hg_meas]
    have hstep : ∀ j, ∫⁻ r, g j r ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := fun j => by
      change ∫⁻ r, ENNReal.ofReal (f (θ j) r) ∂μ ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_int (θ j)) (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hθ_bound j).le
    have hle2 : ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ≤ ENNReal.ofReal 2 := by
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun n => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hgeom_sum n]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
    calc ∑' j, ∫⁻ r, g j r ∂μ
        ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := ENNReal.tsum_le_tsum hstep
      _ ≤ ENNReal.ofReal 2 := hle2
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hG'_lt : ∀ᵐ r ∂μ, G' r < ⊤ := by
    rw [ae_iff]
    have hset : {r | ¬ G' r < ⊤} = {r | G' r = ⊤} := by ext r; simp
    rw [hset]
    by_contra hne
    have htop : (⊤ : ENNReal) ≤ ∫⁻ r, G' r ∂μ := by
      calc (⊤ : ENNReal)
          = ⊤ * μ {r | G' r = ⊤} := (ENNReal.top_mul hne).symm
        _ = ∫⁻ _ in {r | G' r = ⊤}, (⊤ : ENNReal) ∂μ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ r in {r | G' r = ⊤}, G' r ∂μ :=
            lintegral_mono_ae ((ae_restrict_mem (hG'_meas (measurableSet_singleton ⊤))).mono fun r hr => hr.ge)
        _ ≤ ∫⁻ r, G' r ∂μ := setLIntegral_le_lintegral _ _
    exact lt_irrefl _ (htop.trans_lt hlint_lt)
  refine ⟨θ, hθ_mono, ?_⟩
  filter_upwards [hG'_lt, hGG'] with s hs_lt hs_eq
  have hsum_lt : (∑' j, g j s) < ⊤ := by rwa [hs_eq]
  let S : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, f (θ j) s
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun n => by
    dsimp [S]
    rw [Finset.sum_range_succ]
    linarith [sq_nonneg ‖E.emb (v (θ n) s) - u s‖]
  have hS_bdd : BddAbove (range S) := by
    refine ⟨(∑' j, g j s).toReal, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal hsum_lt.ne]
    dsimp [S]
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
    exact ENNReal.sum_le_tsum (Finset.range n)
  have hS_tend : Tendsto S atTop (𝓝 (⨆ n, S n)) := tendsto_atTop_ciSup hS_mono hS_bdd
  have hS_succ : Tendsto (fun n => S (n + 1)) atTop (𝓝 (⨆ n, S n)) :=
    hS_tend.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  have hf_tend : Tendsto (fun j => f (θ j) s) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n => S (n + 1) - S n) atTop (𝓝 0) := by
      simpa only [sub_self] using hS_succ.sub hS_tend
    have heq : (fun j => f (θ j) s) = fun n => S (n + 1) - S n := by
      ext n
      dsimp [S]
      rw [Finset.sum_range_succ]
      ring
    rwa [heq]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun j => Real.sqrt (f (θ j) s)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hf_tend
  have hsqrt_eq : (fun j => Real.sqrt (f (θ j) s)) = fun j => ‖E.emb (v (θ j) s) - u s‖ := by
    ext j
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hsqrt_eq, Real.sqrt_zero] at hsqrt
  exact hsqrt

/-- The energy inequality from the time `0` and from almost every later time. -/
theorem limit_energy {G : Frame E} {ν : ℝ} (hν : 0 < ν) {u₀ : H} {v : ℕ → ℝ → V} (h : Approx G ν u₀ v) {u : ℝ → H} (hu : IsPath E u₀ v u) {w : ℝ → V}
    (hs : ∀ T, 0 ≤ T → Tendsto (fun k => ∫ r in (0 : ℝ)..T, ‖E.emb (v k r) - u r‖ ^ 2) atTop (𝓝 0))
    (hlift : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), E.emb (w t) = u t) (hw : ∀ T, MemLp w 2 (volume.restrict (Ioc 0 T)))
    (hlow : ∀ Q : V →L[ℝ] V →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) → (∀ x, 0 ≤ Q x x) → ∀ s t, 0 ≤ s → s ≤ t → ∀ l : ℝ,
      (∀ ε > 0, ∃ᶠ k in atTop, ∫ r in s..t, Q (v k r) (v k r) ≤ l + ε) → ∫ r in s..t, Q (w r) (w r) ≤ l) :
    (∀ t, 0 ≤ t → ‖u t‖ ^ 2 + 2 * ∫ r in (0 : ℝ)..t, E.energy ν (w r) ≤ ‖u 0‖ ^ 2) ∧
      ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∀ t, s ≤ t → ‖u t‖ ^ 2 + 2 * ∫ r in s..t, E.energy ν (w r) ≤ ‖u s‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · intro t ht
    have h0 : Tendsto (fun k => E.emb (v k 0)) atTop (𝓝 (u 0)) := by
      rw [hu.start]
      exact h.initial
    exact energy_ineq_of_strong_subseq hν h hu hs hlift hw hlow le_rfl ht strictMono_id h0
  · have hae_strong : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
        ∃ θ : ℕ → ℕ, StrictMono θ ∧ Tendsto (fun j => E.emb (v (θ j) s)) atTop (𝓝 (u s)) := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
      have hcover :
          {s : ℝ | ¬ ∃ θ : ℕ → ℕ, StrictMono θ ∧ Tendsto (fun j => E.emb (v (θ j) s)) atTop (𝓝 (u s))} ∩ Ioi 0 =
            ⋃ n : ℕ, ({s : ℝ | ¬ ∃ θ : ℕ → ℕ, StrictMono θ ∧ Tendsto (fun j => E.emb (v (θ j) s)) atTop (𝓝 (u s))} ∩
              Ioc 0 (n : ℝ)) := by
        ext s
        simp only [mem_inter_iff, mem_iUnion, mem_Ioi, mem_Ioc]
        constructor
        · rintro ⟨hs_bad, hs_pos⟩
          obtain ⟨n, hn⟩ := exists_nat_ge s
          exact ⟨n, hs_bad, hs_pos, hn⟩
        · rintro ⟨n, hs_bad, hs_pos, _⟩
          exact ⟨hs_bad, hs_pos⟩
      rw [hcover]
      refine measure_iUnion_null fun n => ?_
      obtain ⟨θ, hθ_mono, hθ_ae⟩ :=
        ae_exists_subseq_tendsto_on_Ioc hν h hu (Nat.cast_nonneg n) (hs n (Nat.cast_nonneg n)) hlift (hw n)
      have hsub : ∀ᵐ s ∂volume.restrict (Ioc 0 (n : ℝ)),
          ∃ θ : ℕ → ℕ, StrictMono θ ∧ Tendsto (fun j => E.emb (v (θ j) s)) atTop (𝓝 (u s)) :=
        hθ_ae.mono fun s hs_tend => ⟨θ, hθ_mono, hs_tend⟩
      rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hsub
    filter_upwards [hae_strong, ae_restrict_mem measurableSet_Ioi] with s ⟨θ, hθ_mono, hθ_tend⟩ hs_pos t hst
    exact energy_ineq_of_strong_subseq hν h hu hs hlift hw hlow (le_of_lt hs_pos) hst hθ_mono hθ_tend

/-- The limit takes its initial value strongly. -/
theorem limit_initial {ν : ℝ} (hν : 0 < ν) {u₀ : H} {v : ℕ → ℝ → V} {u : ℝ → H} (hu : IsPath E u₀ v u) {w : ℝ → V}
    (hlift : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), E.emb (w t) = u t) (hw : ∀ T, MemLp w 2 (volume.restrict (Ioc 0 T)))
    (henergy : ∀ t, 0 ≤ t → ‖u t‖ ^ 2 + 2 * ∫ r in (0 : ℝ)..t, E.energy ν (w r) ≤ ‖u 0‖ ^ 2) : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_prod_bound_nonneg (E := E)
  obtain ⟨K₀, hK₀⟩ := hu.bounded 1
  let K : ℝ := max K₀ 0
  have hK : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ K := fun t ht => (hK₀ t ht).trans (le_max_left _ _)
  let A : ℝ := C * K ^ 2
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖u t - u 0‖ ^ 2 ≤ 2 * ‖u 0‖ ^ 2 + 2 * (A * t) - 2 * inner ℝ (u t) (u 0) := by
    intro t ht
    have h0t : 0 ≤ t := ht.1.le
    have hent_int : IntervalIntegrable (fun r => E.energy ν (w r)) volume 0 t := by
      have hd := (intervalIntegrable_bilin_of_memLp E.dir le_rfl h0t (hw t)).const_mul ν
      have hp := intervalIntegrable_bilin_of_memLp E.prod le_rfl h0t (hw t)
      simpa only [EnergySystem.energy] using hd.add hp
    have hae : ∀ᵐ r ∂volume.restrict (Ioc 0 t), -A ≤ E.energy ν (w r) := by
      have hlift_t : ∀ᵐ r ∂volume.restrict (Ioc 0 t), E.emb (w r) = u r :=
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hlift
      filter_upwards [hlift_t, ae_restrict_mem measurableSet_Ioc] with r hr hmem
      have hdir : 0 ≤ ν * E.dir (w r) (w r) := mul_nonneg hν.le (dir_nonneg (E := E) (w r))
      have huK : ‖u r‖ ≤ K := hK r ⟨hmem.1.le, hmem.2.trans ht.2⟩
      have hprod : |E.prod (w r) (w r)| ≤ A := by
        calc |E.prod (w r) (w r)|
            ≤ C * ‖E.emb (w r)‖ * ‖E.emb (w r)‖ := hC _ _
          _ = C * ‖u r‖ ^ 2 := by rw [hr]; ring
          _ ≤ C * K ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ hC_nn
              nlinarith [norm_nonneg (u r), huK]
      have hprod_ge : -A ≤ E.prod (w r) (w r) := (neg_le_neg hprod).trans (neg_abs_le _)
      dsimp [EnergySystem.energy]
      linarith
    have hint_ge : -(A * t) ≤ ∫ r in (0 : ℝ)..t, E.energy ν (w r) := by
      have h1 : ∫ _ in (0 : ℝ)..t, (-A) ≤ ∫ r in (0 : ℝ)..t, E.energy ν (w r) := by
        rw [intervalIntegral.integral_of_le h0t, intervalIntegral.integral_of_le h0t]
        exact integral_mono_ae
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0t).mp intervalIntegrable_const)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0t).mp hent_int)
          hae
      have h2 : ∫ _ in (0 : ℝ)..t, (-A) = -(A * t) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      linarith
    have hen := henergy t h0t
    rw [norm_sub_sq_real]
    linarith
  have hIoc_mem : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    Filter.mem_of_superset
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)))
      fun t ht => ⟨ht.1, ht.2.le⟩
  have hweak : Tendsto (fun t => inner ℝ (u t) (u 0)) (𝓝[>] 0) (𝓝 (inner ℝ (u 0) (u 0))) :=
    (hu.weakly_continuous (u 0) 0 (mem_Ici.mpr le_rfl)).mono
      (show Ioi (0 : ℝ) ⊆ Ici 0 from fun _ hx => le_of_lt hx)
  have htop_tend :
      Tendsto (fun t => 2 * ‖u 0‖ ^ 2 + 2 * (A * t) - 2 * inner ℝ (u t) (u 0)) (𝓝[>] 0) (𝓝 0) := by
    have h_id : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h1 :
        Tendsto (fun t => 2 * ‖u 0‖ ^ 2 + 2 * (A * t) - 2 * inner ℝ (u t) (u 0)) (𝓝[>] 0)
          (𝓝 (2 * ‖u 0‖ ^ 2 + 2 * (A * 0) - 2 * inner ℝ (u 0) (u 0))) :=
      (tendsto_const_nhds.add ((h_id.const_mul A).const_mul 2)).sub (hweak.const_mul 2)
    have hzero : 2 * ‖u 0‖ ^ 2 + 2 * (A * 0) - 2 * inner ℝ (u 0) (u 0) = 0 := by
      rw [real_inner_self_eq_norm_sq]
      ring
    rwa [hzero] at h1
  have hsq_tend : Tendsto (fun t => ‖u t - u 0‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.eventually_of_mem hIoc_mem hbound) htop_tend
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun t => Real.sqrt (‖u t - u 0‖ ^ 2)) (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  have hsqrt_eq : (fun t => Real.sqrt (‖u t - u 0‖ ^ 2)) = fun t => ‖u t - u 0‖ := by
    ext t
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hsqrt_eq, Real.sqrt_zero] at hsqrt
  exact hsqrt

end ShearStability.Existence
