-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Existence.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The equation in the limit
-/

@[expose] public section

namespace ShearStability.Existence

open MeasureTheory Set Filter Topology

open Abstract

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [TopologicalSpace.SeparableSpace V] {E : EnergySystem H V}

private noncomputable def linearTestFunctional (ν : ℝ) (φ : V) :
    V →L[ℝ] ℝ :=
  (-ν) • (E.dir.flip φ) - E.prod.flip φ + E.skw.flip φ

private theorem linearTestFunctional_apply (ν : ℝ) (φ x : V) :
    linearTestFunctional (E := E) ν φ x = E.lin ν x φ := by
  simp [linearTestFunctional, EnergySystem.lin]

private noncomputable def linearTestForm (ν : ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (-ν) • E.dir - E.prod + E.skw

private theorem linearTestForm_apply (ν : ℝ) (x φ : V) :
    linearTestForm (E := E) ν x φ = E.lin ν x φ := by
  simp [linearTestForm, EnergySystem.lin]

private theorem bilinear_apply_bound
    (B : H →L[ℝ] H →L[ℝ] ℝ) (x y : H) :
    |B x y| ≤ ‖B‖ * ‖x‖ * ‖y‖ := by
  calc
    |B x y| = ‖B x y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖B x‖ * ‖y‖ := (B x).le_opNorm y
    _ ≤ (‖B‖ * ‖x‖) * ‖y‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y)

private theorem quadratic_sub_bound
    (B : H →L[ℝ] H →L[ℝ] ℝ) (z y : H) :
    |B z z - B y y| ≤ ‖B‖ * ‖z - y‖ * (‖z‖ + ‖y‖) := by
  have heq : B z z - B y y = B (z - y) z + B y (z - y) := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    ring
  calc
    |B z z - B y y| = |B (z - y) z + B y (z - y)| :=
      congrArg abs heq
    _ ≤ |B (z - y) z| + |B y (z - y)| := by
      simpa only [Real.norm_eq_abs] using
        norm_add_le (B (z - y) z) (B y (z - y))
    _ ≤ ‖B‖ * ‖z - y‖ * ‖z‖ + ‖B‖ * ‖y‖ * ‖z - y‖ :=
      add_le_add (bilinear_apply_bound B (z - y) z)
        (bilinear_apply_bound B y (z - y))
    _ = ‖B‖ * ‖z - y‖ * (‖z‖ + ‖y‖) := by ring

private theorem conv_sub_test {G : Frame E} {φ ψ : V}
    (hφ : φ ∈ E.test) (hψ : ψ ∈ E.test) (x : H) :
    E.conv (φ - ψ) x = E.conv φ x - E.conv ψ x := by
  have hneg : E.conv (-ψ) x = -E.conv ψ x := by
    simpa only [neg_one_smul, neg_one_mul] using
      G.conv_smul (-1) ψ hψ x
  calc
    E.conv (φ - ψ) x = E.conv φ x + E.conv (-ψ) x := by
      simpa only [sub_eq_add_neg] using
        G.conv_add φ hφ (-ψ) (E.test.neg_mem hψ) x
    _ = E.conv φ x - E.conv ψ x := by
      simp only [hneg, sub_eq_add_neg]

private theorem lin_sub_test (ν : ℝ) (x φ ψ : V) :
    E.lin ν x (φ - ψ) = E.lin ν x φ - E.lin ν x ψ := by
  simp only [EnergySystem.lin, map_sub]
  ring

private theorem integrable_of_memLp_two
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → V} (hf : MemLp f 2 μ) :
    Integrable f μ := by
  have hsq : Integrable (fun r => ‖f r‖ ^ 2) μ :=
    hf.integrable_norm_pow (p := 2) (by norm_num)
  have hmajor : Integrable (fun r => (1 : ℝ) + ‖f r‖ ^ 2) μ :=
    (integrable_const (1 : ℝ)).add hsq
  refine hmajor.mono' hf.aestronglyMeasurable ?_
  exact Eventually.of_forall fun r => by
    nlinarith [sq_nonneg (‖f r‖ - 1), norm_nonneg (f r)]

private theorem common_bound_at {G : Frame E} {ν : ℝ}
    (hν : 0 < ν) {u₀ : H} {v : ℕ → ℝ → V}
    (h : Approx G ν u₀ v) {u : ℝ → H}
    (hu : IsPath E u₀ v u) (T : ℝ) (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ k r, r ∈ Icc 0 T → ‖E.emb (v k r)‖ ≤ K) ∧
      (∀ r, r ∈ Icc 0 T → ‖u r‖ ≤ K) := by
  obtain ⟨M, hM⟩ := Approx.exists_bound hν h
  obtain ⟨C, hC⟩ := hu.bounded T
  refine ⟨max 0 (max (M T) C), le_max_left _ _, ?_, ?_⟩
  · intro k r hr
    exact ((hM T hT k).1 r hr).trans
      ((le_max_left (M T) C).trans (le_max_right 0 (max (M T) C)))
  · intro r hr
    exact (hC r hr).trans
      ((le_max_right (M T) C).trans (le_max_right 0 (max (M T) C)))

/-- The analytic passage to the limit for one linear and one quadratic term. -/
private theorem mixed_integral_tendsto
    (L : V →L[ℝ] ℝ) (B : H →L[ℝ] H →L[ℝ] ℝ)
    {v : ℕ → ℝ → V} {u : ℝ → H} {w : ℝ → V} {s t : ℝ}
    (hv : ∀ k, ContinuousOn (v k) (Ici 0))
    (hs0 : 0 ≤ s) (hst : s ≤ t)
    (hlift : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), E.emb (w r) = u r)
    (hw : MemLp w 2 (volume.restrict (Ioc 0 t)))
    (hbounded : ∃ K : ℝ, 0 ≤ K ∧
      (∀ k r, r ∈ Icc 0 t → ‖E.emb (v k r)‖ ≤ K) ∧
      (∀ r, r ∈ Icc 0 t → ‖u r‖ ≤ K))
    (hstrong : Tendsto
      (fun k => ∫ r in (0 : ℝ)..t, ‖E.emb (v k r) - u r‖ ^ 2)
      atTop (𝓝 0))
    (hlinear : Tendsto (fun k => ∫ r in s..t, L (v k r))
      atTop (𝓝 (∫ r in s..t, L (w r)))) :
    Tendsto
      (fun k => ∫ r in s..t,
        (L (v k r) + B (E.emb (v k r)) (E.emb (v k r))))
      atTop
      (𝓝 (∫ r in s..t, (L (w r) + B (u r) (u r)))) := by
  obtain ⟨K, hK0, hKv, hKu⟩ := hbounded
  have ht0 : 0 ≤ t := hs0.trans hst
  have hsub : Ioc s t ⊆ Ioc 0 t := fun r hr => ⟨hs0.trans_lt hr.1, hr.2⟩
  have hum : AEStronglyMeasurable u (volume.restrict (Ioc 0 t)) :=
    (E.emb.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable).congr
      (ae_restrict_of_ae_restrict_of_subset (fun r hr => hr.1) hlift)
  have ham : ∀ k, AEStronglyMeasurable (fun r => E.emb (v k r)) (volume.restrict (Ioc 0 t)) := fun k =>
    ((E.emb.continuous.comp_continuousOn (hv k)).mono fun r hr => hr.1.le).aestronglyMeasurable measurableSet_Ioc
  have hquad : ∀ a : ℝ → H, AEStronglyMeasurable a (volume.restrict (Ioc 0 t)) → (∀ r ∈ Icc 0 t, ‖a r‖ ≤ K) →
      IntegrableOn (fun r => B (a r) (a r)) (Ioc 0 t) := fun a ha hb => by
    refine Integrable.of_bound (B.continuous₂.comp_aestronglyMeasurable (ha.prodMk ha)) (‖B‖ * K * K) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h1 := hb r ⟨hr.1.le, hr.2⟩
    calc ‖B (a r) (a r)‖ ≤ ‖B‖ * ‖a r‖ * ‖a r‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * K * K := by gcongr
  have hd : ∀ k, IntegrableOn (fun r => ‖E.emb (v k r) - u r‖ ^ 2) (Ioc 0 t) := fun k => by
    refine Integrable.of_bound (((ham k).sub hum).norm.pow 2) ((K + K) ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr' : r ∈ Icc 0 t := ⟨hr.1.le, hr.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hKv k r hr') (hKu r hr'))) 2
  have hB : Tendsto (fun k => ∫ r in Ioc s t, B (E.emb (v k r)) (E.emb (v k r))) atTop (𝓝 (∫ r in Ioc s t, B (u r) (u r))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨c, hc, hcB⟩ : ∃ c > 0, ‖B‖ * (K + K) ≤ c := ⟨‖B‖ * (K + K) + 1, by positivity, by linarith⟩
    obtain ⟨η, hη, hηt⟩ : ∃ η > 0, c * (η * t) ≤ ε / 2 := by
      refine ⟨ε / (2 * c * (t + 1)), by positivity, ?_⟩
      rw [show c * (ε / (2 * c * (t + 1)) * t) = ε / 2 * (t / (t + 1)) by field_simp]
      have : t / (t + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    have h1 : (0 : ℝ) < η * ε / (2 * c) := by positivity
    filter_upwards [hstrong.eventually (gt_mem_nhds h1)] with k hk
    have h2 : IntegrableOn (fun r => c * (η + ‖E.emb (v k r) - u r‖ ^ 2 / η)) (Ioc 0 t) :=
      ((integrable_const η).add ((hd k).div_const η)).const_mul c
    rw [dist_eq_norm, ← integral_sub ((hquad _ (ham k) (hKv k)).mono_set hsub) ((hquad _ hum hKu).mono_set hsub)]
    calc ‖∫ r in Ioc s t, (B (E.emb (v k r)) (E.emb (v k r)) - B (u r) (u r))‖
        ≤ ∫ r in Ioc s t, c * (η + ‖E.emb (v k r) - u r‖ ^ 2 / η) := by
          refine norm_integral_le_of_norm_le (h2.mono_set hsub) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hr' : r ∈ Icc 0 t := ⟨(hsub hr).1.le, hr.2⟩
          have h3 := hKv k r hr'
          have h4 := hKu r hr'
          have h5 : ‖E.emb (v k r) - u r‖ ≤ η + ‖E.emb (v k r) - u r‖ ^ 2 / η := by
            rw [← sub_nonneg, show η + ‖E.emb (v k r) - u r‖ ^ 2 / η - ‖E.emb (v k r) - u r‖ =
              (η ^ 2 + ‖E.emb (v k r) - u r‖ ^ 2 - η * ‖E.emb (v k r) - u r‖) / η by field_simp]
            refine div_nonneg ?_ hη.le
            nlinarith [sq_nonneg (η - ‖E.emb (v k r) - u r‖), norm_nonneg (E.emb (v k r) - u r)]
          have h6 : B (E.emb (v k r)) (E.emb (v k r)) - B (u r) (u r) =
              B (E.emb (v k r) - u r) (E.emb (v k r)) + B (u r) (E.emb (v k r) - u r) := by
            simp only [map_sub, ContinuousLinearMap.sub_apply]; ring
          rw [h6]
          calc ‖B (E.emb (v k r) - u r) (E.emb (v k r)) + B (u r) (E.emb (v k r) - u r)‖
              ≤ ‖B‖ * ‖E.emb (v k r) - u r‖ * ‖E.emb (v k r)‖ + ‖B‖ * ‖u r‖ * ‖E.emb (v k r) - u r‖ :=
                (norm_add_le _ _).trans (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _))
            _ ≤ ‖B‖ * ‖E.emb (v k r) - u r‖ * K + ‖B‖ * K * ‖E.emb (v k r) - u r‖ := by gcongr
            _ = ‖B‖ * (K + K) * ‖E.emb (v k r) - u r‖ := by ring
            _ ≤ c * (η + ‖E.emb (v k r) - u r‖ ^ 2 / η) := by gcongr
      _ ≤ ∫ r in Ioc 0 t, c * (η + ‖E.emb (v k r) - u r‖ ^ 2 / η) :=
          setIntegral_mono_set h2 (Eventually.of_forall fun r => by positivity) hsub.eventuallyLE
      _ = c * (η * t) + c * ((∫ r in (0 : ℝ)..t, ‖E.emb (v k r) - u r‖ ^ 2) / η) := by
          rw [integral_const_mul, integral_add (integrable_const η) ((hd k).div_const η), setIntegral_const, integral_div,
            intervalIntegral.integral_of_le ht0, Real.volume_real_Ioc_of_le ht0, smul_eq_mul]
          ring
      _ < ε := by
          have h7 : (∫ r in (0 : ℝ)..t, ‖E.emb (v k r) - u r‖ ^ 2) / η < ε / (2 * c) := by
            rw [div_lt_iff₀ hη]
            calc _ < η * ε / (2 * c) := hk
              _ = ε / (2 * c) * η := by ring
          have h8 := mul_lt_mul_of_pos_left h7 hc
          have h9 : c * (ε / (2 * c)) = ε / 2 := by field_simp
          linarith
  have hLv : ∀ k, IntegrableOn (fun r => L (v k r)) (Ioc s t) := fun k =>
    ((L.continuous.comp_continuousOn (hv k)).mono fun r hr => hs0.trans hr.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hLw : IntegrableOn (fun r => L (w r)) (Ioc s t) :=
    IntegrableOn.mono_set (L.integrable_comp (hw.integrable one_le_two)) hsub
  simp only [intervalIntegral.integral_of_le hst] at hlinear ⊢
  have e₁ : ∀ k, ∫ r in Ioc s t, (L (v k r) + B (E.emb (v k r)) (E.emb (v k r))) =
      (∫ r in Ioc s t, L (v k r)) + ∫ r in Ioc s t, B (E.emb (v k r)) (E.emb (v k r)) := fun k =>
    integral_add (hLv k) ((hquad _ (ham k) (hKv k)).mono_set hsub)
  have e₂ : ∫ r in Ioc s t, (L (w r) + B (u r) (u r)) = (∫ r in Ioc s t, L (w r)) + ∫ r in Ioc s t, B (u r) (u r) :=
    integral_add hLw ((hquad _ hum hKu).mono_set hsub)
  simp only [e₁, e₂]
  exact hlinear.add hB

/-- Extend the equation from the distinguished sequence to every test field. -/
private theorem equation_of_dense_tests {G : Frame E} {ν : ℝ}
    {u : ℝ → H} {w : ℝ → V}
    (hbounded : ∀ T, ∃ C, ∀ r ∈ Icc 0 T, ‖u r‖ ≤ C)
    (hlift : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), E.emb (w r) = u r)
    (hw : ∀ T, MemLp w 2 (volume.restrict (Ioc 0 T)))
    (hd : ∀ i, ∀ s t, 0 ≤ s → s ≤ t →
      inner ℝ (u t) (E.emb (G.d i)) -
          inner ℝ (u s) (E.emb (G.d i)) =
        ∫ r in s..t, (E.lin ν (w r) (G.d i) + E.conv (G.d i) (u r))) :
    ∀ φ ∈ E.test, ∀ s t, 0 ≤ s → s ≤ t →
      inner ℝ (u t) (E.emb φ) - inner ℝ (u s) (E.emb φ) =
        ∫ r in s..t, (E.lin ν (w r) φ + E.conv φ (u r)) := by
  classical
  intro φ hφ s t hs0 hst
  have heps_pos : ∀ j : ℕ, 0 < (1 / 2 : ℝ) ^ j := by
    intro j
    exact pow_pos (by norm_num) j
  have heps_le : ∀ j : ℕ, (1 / 2 : ℝ) ^ j ≤ 1 := by
    intro j
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have heps :
      Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∀ j : ℕ, ∃ i : ℕ,
      ‖φ - G.d i‖ ≤ (1 / 2 : ℝ) ^ j ∧
        ∀ x : H, |E.conv (φ - G.d i) x| ≤
          (1 / 2 : ℝ) ^ j * ‖x‖ ^ 2 := by
    intro j
    exact G.d_dense φ hφ _ (heps_pos j)
  choose a ha_norm ha_conv using hex
  have hdiff :
      Tendsto (fun j => φ - G.d (a j)) atTop (𝓝 (0 : V)) :=
    squeeze_zero_norm ha_norm heps
  have htest : Tendsto (fun j => G.d (a j)) atTop (𝓝 φ) := by
    have hh :
        Tendsto (fun j => φ - (φ - G.d (a j)))
          atTop (𝓝 (φ - 0)) :=
      tendsto_const_nhds.sub hdiff
    simpa only [sub_sub_cancel, sub_zero] using hh
  have hnorm_test : ∀ j, ‖G.d (a j)‖ ≤ ‖φ‖ + 1 := by
    intro j
    calc
      ‖G.d (a j)‖ = ‖φ - (φ - G.d (a j))‖ := by
        rw [sub_sub_cancel]
      _ ≤ ‖φ‖ + ‖φ - G.d (a j)‖ := norm_sub_le _ _
      _ ≤ ‖φ‖ + 1 :=
        by linarith [(ha_norm j).trans (heps_le j)]
  have hconv_tendsto (x : H) :
      Tendsto (fun j => E.conv (G.d (a j)) x)
        atTop (𝓝 (E.conv φ x)) := by
    have hbound : ∀ j,
        ‖E.conv φ x - E.conv (G.d (a j)) x‖ ≤
          (1 / 2 : ℝ) ^ j * ‖x‖ ^ 2 := by
      intro j
      rw [Real.norm_eq_abs,
        ← conv_sub_test (G := G) hφ (G.d_mem (a j)) x]
      exact ha_conv j x
    have hzero :
        Tendsto (fun j => E.conv φ x - E.conv (G.d (a j)) x)
          atTop (𝓝 (0 : ℝ)) :=
      squeeze_zero_norm hbound
        (by simpa only [zero_mul] using heps.mul_const (‖x‖ ^ 2))
    have hh :
        Tendsto
          (fun j => E.conv φ x -
            (E.conv φ x - E.conv (G.d (a j)) x))
          atTop (𝓝 (E.conv φ x - 0)) :=
      tendsto_const_nhds.sub hzero
    simpa only [sub_sub_cancel, sub_zero] using hh
  obtain ⟨c, hc⟩ := E.conv_bound φ hφ
  have hconv_uniform (j : ℕ) (x : H) :
      |E.conv (G.d (a j)) x| ≤ (|c| + 1) * ‖x‖ ^ 2 := by
    have heq :
        E.conv (G.d (a j)) x =
          E.conv φ x - E.conv (φ - G.d (a j)) x := by
      rw [conv_sub_test (G := G) hφ (G.d_mem (a j)) x]
      ring
    rw [heq]
    calc
      |E.conv φ x - E.conv (φ - G.d (a j)) x| ≤
          |E.conv φ x| + |E.conv (φ - G.d (a j)) x| := by
        simpa only [Real.norm_eq_abs] using
          norm_sub_le (E.conv φ x) (E.conv (φ - G.d (a j)) x)
      _ ≤ c * ‖x‖ ^ 2 + (1 / 2 : ℝ) ^ j * ‖x‖ ^ 2 :=
        add_le_add (hc x) (ha_conv j x)
      _ ≤ |c| * ‖x‖ ^ 2 + 1 * ‖x‖ ^ 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg ‖x‖))
          (mul_le_mul_of_nonneg_right (heps_le j) (sq_nonneg ‖x‖))
      _ = (|c| + 1) * ‖x‖ ^ 2 := by ring
  have hw0 : IntegrableOn w (Ioc 0 t) :=
    integrable_of_memLp_two (hw t)
  have hwi : IntegrableOn w (Ioc s t) :=
    hw0.mono_set (by
      intro r hr
      exact ⟨lt_of_le_of_lt hs0 hr.1, hr.2⟩)
  have hlift' :
      ∀ᵐ r ∂volume.restrict (Ioc s t), E.emb (w r) = u r :=
    ae_restrict_of_ae_restrict_of_subset
      (by
        intro r hr
        exact lt_of_le_of_lt hs0 hr.1)
      hlift
  have hu_meas :
      AEStronglyMeasurable u (volume.restrict (Ioc s t)) :=
    (E.emb.continuous.comp_aestronglyMeasurable
      hwi.aestronglyMeasurable).congr hlift'
  obtain ⟨C, hC⟩ := hbounded t
  let D : ℝ := ‖linearTestForm (E := E) ν‖ * (‖φ‖ + 1)
  let Q : ℝ := (|c| + 1) * |C| ^ 2
  have hlin_uniform (j : ℕ) (x : V) :
      |E.lin ν x (G.d (a j))| ≤ D * ‖x‖ := by
    calc
      |E.lin ν x (G.d (a j))| ≤
          ‖linearTestForm (E := E) ν‖ * ‖x‖ * ‖G.d (a j)‖ := by
        simpa only [linearTestForm_apply] using
          bilinear_apply_bound (linearTestForm (E := E) ν) x (G.d (a j))
      _ ≤ ‖linearTestForm (E := E) ν‖ * ‖x‖ * (‖φ‖ + 1) :=
        mul_le_mul_of_nonneg_left (hnorm_test j) (by positivity)
      _ = D * ‖x‖ := by
        dsimp [D]
        ring
  have hint :
      Tendsto
        (fun j => ∫ r in Ioc s t,
          (E.lin ν (w r) (G.d (a j)) +
            E.conv (G.d (a j)) (u r)))
        atTop
        (𝓝 (∫ r in Ioc s t,
          (E.lin ν (w r) φ + E.conv φ (u r)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun r => D * ‖w r‖ + Q) ?_ ?_ ?_ ?_
    · intro j
      have hL :
          AEStronglyMeasurable
            (fun r => E.lin ν (w r) (G.d (a j)))
            (volume.restrict (Ioc s t)) := by
        simpa only [Function.comp_def, linearTestFunctional_apply] using
          (linearTestFunctional (E := E) ν (G.d (a j))).continuous.comp_aestronglyMeasurable hwi.aestronglyMeasurable
      have hN :
          AEStronglyMeasurable
            (fun r => E.conv (G.d (a j)) (u r))
            (volume.restrict (Ioc s t)) :=
        (E.conv_continuous (G.d (a j)) (G.d_mem (a j))).comp_aestronglyMeasurable hu_meas
      exact hL.add hN
    · exact (hwi.norm.const_mul D).add (integrable_const Q)
    · intro j
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have huC : ‖u r‖ ≤ |C| :=
        (hC r ⟨hs0.trans (le_of_lt hr.1), hr.2⟩).trans (le_abs_self C)
      have hsq : ‖u r‖ ^ 2 ≤ |C| ^ 2 := by
        have hprod :
            0 ≤ (|C| - ‖u r‖) * (|C| + ‖u r‖) :=
          mul_nonneg (sub_nonneg.mpr huC)
            (add_nonneg (abs_nonneg C) (norm_nonneg (u r)))
        nlinarith
      have hquad : |E.conv (G.d (a j)) (u r)| ≤ Q := by
        calc
          |E.conv (G.d (a j)) (u r)| ≤
              (|c| + 1) * ‖u r‖ ^ 2 :=
            hconv_uniform j (u r)
          _ ≤ Q := by
            dsimp [Q]
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
      rw [Real.norm_eq_abs]
      calc
        |E.lin ν (w r) (G.d (a j)) + E.conv (G.d (a j)) (u r)| ≤
            |E.lin ν (w r) (G.d (a j))| +
              |E.conv (G.d (a j)) (u r)| := by
          simpa only [Real.norm_eq_abs] using
            norm_add_le (E.lin ν (w r) (G.d (a j)))
              (E.conv (G.d (a j)) (u r))
        _ ≤ D * ‖w r‖ + Q :=
          add_le_add (hlin_uniform j (w r)) hquad
    · exact Eventually.of_forall fun r => by
        have hL :
            Tendsto (fun j => E.lin ν (w r) (G.d (a j)))
              atTop (𝓝 (E.lin ν (w r) φ)) := by
          simpa only [Function.comp_def, linearTestForm_apply] using
            ((linearTestForm (E := E) ν (w r)).continuous.tendsto φ).comp htest
        exact hL.add (hconv_tendsto (u r))
  have hright :
      Tendsto
        (fun j => ∫ r in s..t,
          (E.lin ν (w r) (G.d (a j)) +
            E.conv (G.d (a j)) (u r)))
        atTop
        (𝓝 (∫ r in s..t,
          (E.lin ν (w r) φ + E.conv φ (u r)))) := by
    simpa only [intervalIntegral.integral_of_le hst] using hint
  have hemb :
      Tendsto (fun j => E.emb (G.d (a j)))
        atTop (𝓝 (E.emb φ)) :=
    (E.emb.continuous.tendsto φ).comp htest
  have hleft :
      Tendsto
        (fun j =>
          inner ℝ (u t) (E.emb (G.d (a j))) -
            inner ℝ (u s) (E.emb (G.d (a j))))
        atTop
        (𝓝 (inner ℝ (u t) (E.emb φ) -
          inner ℝ (u s) (E.emb φ))) :=
    (tendsto_const_nhds.inner hemb).sub (tendsto_const_nhds.inner hemb)
  have heq :
      (fun j =>
        inner ℝ (u t) (E.emb (G.d (a j))) -
          inner ℝ (u s) (E.emb (G.d (a j)))) =ᶠ[atTop]
      (fun j => ∫ r in s..t,
        (E.lin ν (w r) (G.d (a j)) +
          E.conv (G.d (a j)) (u r))) :=
    Eventually.of_forall fun j => hd (a j) s t hs0 hst
  exact tendsto_nhds_unique ((tendsto_congr' heq).mp hleft) hright

/-- The limit satisfies the equation with every test field. -/
theorem limit_equation {G : Frame E} {ν : ℝ} (hν : 0 < ν) {u₀ : H} {v : ℕ → ℝ → V} (h : Approx G ν u₀ v) {u : ℝ → H} (hu : IsPath E u₀ v u) {w : ℝ → V}
    (hs : ∀ T, 0 ≤ T → Tendsto (fun k => ∫ r in (0 : ℝ)..T, ‖E.emb (v k r) - u r‖ ^ 2) atTop (𝓝 0))
    (hlift : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), E.emb (w t) = u t) (hw : ∀ T, MemLp w 2 (volume.restrict (Ioc 0 T)))
    (hlin : ∀ L : V →L[ℝ] ℝ, ∀ s t, 0 ≤ s → s ≤ t → Tendsto (fun k => ∫ r in s..t, L (v k r)) atTop (𝓝 (∫ r in s..t, L (w r)))) :
    ∀ φ ∈ E.test, ∀ s t, 0 ≤ s → s ≤ t →
      inner ℝ (u t) (E.emb φ) - inner ℝ (u s) (E.emb φ) = ∫ r in s..t, (E.lin ν (w r) φ + E.conv φ (u r)) := by
  refine equation_of_dense_tests (G := G) (ν := ν) (u := u) (w := w)
    hu.bounded hlift hw ?_
  intro i s t hs0 hst
  have ht0 : 0 ≤ t := hs0.trans hst
  have hright :
      Tendsto
        (fun k => ∫ r in s..t,
          (E.lin ν (v k r) (G.d i) +
            E.conv (G.d i) (E.emb (v k r))))
        atTop
        (𝓝 (∫ r in s..t,
          (E.lin ν (w r) (G.d i) + E.conv (G.d i) (u r)))) := by
    simpa only [linearTestFunctional_apply,
      G.conv_eq (G.d i) (G.d_mem i)] using
      (mixed_integral_tendsto (E := E)
        (linearTestFunctional (E := E) ν (G.d i))
        (G.form (G.d i))
        h.continuous hs0 hst hlift (hw t)
        (common_bound_at hν h hu t ht0)
        (hs t ht0)
        (hlin (linearTestFunctional (E := E) ν (G.d i)) s t hs0 hst))
  have hleft :
      Tendsto
        (fun k =>
          inner ℝ (E.emb (v k t)) (E.emb (G.d i)) -
            inner ℝ (E.emb (v k s)) (E.emb (G.d i)))
        atTop
        (𝓝 (inner ℝ (u t) (E.emb (G.d i)) -
          inner ℝ (u s) (E.emb (G.d i)))) :=
    (hu.weak t ht0 (E.emb (G.d i))).sub
      (hu.weak s hs0 (E.emb (G.d i)))
  have heq :
      (fun k =>
        inner ℝ (E.emb (v k t)) (E.emb (G.d i)) -
          inner ℝ (E.emb (v k s)) (E.emb (G.d i))) =ᶠ[atTop]
      (fun k => ∫ r in s..t,
        (E.lin ν (v k r) (G.d i) +
          E.conv (G.d i) (E.emb (v k r)))) :=
    (h.equation i).mono (fun k hk => hk s t hs0 hst)
  exact tendsto_nhds_unique ((tendsto_congr' heq).mp hleft) hright

end ShearStability.Existence
