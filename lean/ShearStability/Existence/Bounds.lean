-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Existence.Basic
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Bounds for the approximations
-/

@[expose] public section

namespace ShearStability.Existence

open MeasureTheory Set Filter Topology

open Abstract

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [TopologicalSpace.SeparableSpace V] {E : EnergySystem H V}

private theorem nonneg_prod_constant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : V, |E.prod u u| ≤ C * ‖E.emb u‖ ^ 2 := by
  obtain ⟨C, hC⟩ := E.prod_bound
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  intro u
  calc
    |E.prod u u| ≤ C * ‖E.emb u‖ * ‖E.emb u‖ := hC u u
    _ = C * ‖E.emb u‖ ^ 2 := by ring
    _ ≤ max C 0 * ‖E.emb u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _)

private theorem energy_dir_nonneg (u : V) : 0 ≤ E.dir u u := by
  obtain ⟨c, hc, hdir⟩ := E.dir_coercive
  exact (mul_nonneg hc.le (sq_nonneg ‖u‖)).trans (hdir u)

private theorem continuousOn_Ici_intervalIntegrable {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable f volume 0 T := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hT]
  exact hf.mono (fun _ ht => ht.1)

private theorem approx_emb_sq_continuous {G : Frame E} {ν : ℝ}
    {u₀ : H} {v : ℕ → ℝ → V} (h : Approx G ν u₀ v) (k : ℕ) :
    ContinuousOn (fun t => ‖E.emb (v k t)‖ ^ 2) (Ici 0) := by
  exact ((E.emb.continuous.comp_continuousOn (h.continuous k)).norm).pow 2

private theorem approx_energy_continuous {G : Frame E} {ν : ℝ}
    {u₀ : H} {v : ℕ → ℝ → V} (h : Approx G ν u₀ v) (k : ℕ) :
    ContinuousOn (fun t => E.energy ν (v k t)) (Ici 0) := by
  unfold EnergySystem.energy
  exact
    (((E.dir.continuous.comp_continuousOn (h.continuous k)).clm_apply
      (h.continuous k)).const_mul ν).add
      ((E.prod.continuous.comp_continuousOn (h.continuous k)).clm_apply
        (h.continuous k))

private theorem approx_initial_sq_le {G : Frame E} {ν : ℝ}
    {u₀ : H} {v : ℕ → ℝ → V} (h : Approx G ν u₀ v) (k : ℕ) :
    ‖E.emb (v k 0)‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
  nlinarith [h.initial_le k, norm_nonneg (E.emb (v k 0)), norm_nonneg u₀]

/-- The continuity and right-hand FTC statement needed for the scalar comparison. -/
private theorem integral_primitive_right {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun t => ∫ r in (0 : ℝ)..t, f r) (Ici 0) ∧
      ∀ x, 0 ≤ x →
        Tendsto
          (fun z => (z - x)⁻¹ *
            ((∫ r in (0 : ℝ)..z, f r) -
              (∫ r in (0 : ℝ)..x, f r)))
          (𝓝[>] x) (𝓝 (f x)) := by
  let g : ℝ → ℝ := fun x => f (max x 0)
  have hg : Continuous g := by
    exact hf.comp_continuous
      (continuous_id.max continuous_const) (fun x => le_max_right x 0)
  have hfg : ∀ t, 0 ≤ t →
      (∫ r in (0 : ℝ)..t, f r) =
        ∫ r in (0 : ℝ)..t, g r := by
    intro t ht
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht] at hr
    dsimp only [g]
    rw [max_eq_left hr.1]
  have hD : ∀ x : ℝ,
      HasDerivAt (fun t => ∫ r in (0 : ℝ)..t, g r) (g x) x := by
    intro x
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _)
      hg.continuousAt
  constructor
  · have hcont : Continuous (fun t => ∫ r in (0 : ℝ)..t, g r) :=
      continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
    apply hcont.continuousOn.congr
    intro t ht
    simpa only [hfg t ht]
  · intro x hx
    have hlim :
        Tendsto
          (fun z => (z - x)⁻¹ *
            ((∫ r in (0 : ℝ)..z, g r) -
              (∫ r in (0 : ℝ)..x, g r)))
          (𝓝[>] x) (𝓝 (f x)) := by
      have hd := (hD x).hasDerivWithinAt (s := Ioi x)
      have hs :=
        (hasDerivWithinAt_iff_tendsto_slope'
          (show x ∉ Ioi x by simp)).mp hd
      have hslope :
          slope (fun t => ∫ r in (0 : ℝ)..t, g r) x =
            (fun z => (z - x)⁻¹ *
              ((∫ r in (0 : ℝ)..z, g r) -
                (∫ r in (0 : ℝ)..x, g r))) := by
        funext z
        rw [slope_def_field, div_eq_mul_inv, mul_comm]
      rw [hslope] at hs
      simpa only [g, max_eq_left hx] using hs
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : 0 ≤ z := hx.trans (le_of_lt hz)
    rw [hfg z hz0, hfg x hx]

/-- The scalar integral form of Gronwall needed below. -/
private theorem integral_gronwall_zero {f : ℝ → ℝ} {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hbound : ∀ t, 0 ≤ t →
      f t ≤ A + C * ∫ r in (0 : ℝ)..t, f r)
    (t : ℝ) (ht : 0 ≤ t) :
    f t ≤ Real.exp (C * t) * A := by
  by_cases hC0 : C = 0
  · simpa only [hC0, zero_mul, add_zero, Real.exp_zero, one_mul]
      using hbound t ht
  obtain ⟨hF, hF'⟩ := integral_primitive_right hf
  have hcomp :
      (∫ r in (0 : ℝ)..t, f r) ≤
        gronwallBound 0 C A (t - 0) :=
    le_gronwallBound_of_liminf_deriv_right_le
      (f := fun s => ∫ r in (0 : ℝ)..s, f r)
      (f' := f) (δ := 0) (K := C) (ε := A)
      (a := 0) (b := t)
      (hF.mono (fun _ hx => hx.1))
      (by
        intro x hx r hr
        exact ((hF' x hx.1).eventually (Iio_mem_nhds hr)).frequently)
      (by simp)
      (by
        intro x hx
        simpa only [add_comm] using hbound x hx.1)
      t ⟨ht, le_refl t⟩
  calc
    f t ≤ A + C * ∫ r in (0 : ℝ)..t, f r := hbound t ht
    _ ≤ A + C * gronwallBound 0 C A (t - 0) :=
      add_le_add (le_refl A) (mul_le_mul_of_nonneg_left hcomp hC)
    _ = Real.exp (C * t) * A := by
      rw [gronwallBound_of_K_ne_0 hC0]
      simp only [zero_mul, zero_add, sub_zero]
      field_simp [hC0] <;> ring

private theorem approx_norm_sq_bound {G : Frame E} {ν : ℝ}
    (hν : 0 ≤ ν) {u₀ : H} {v : ℕ → ℝ → V}
    (h : Approx G ν u₀ v) (C : ℝ) (hC : 0 ≤ C)
    (hprod : ∀ u : V, |E.prod u u| ≤ C * ‖E.emb u‖ ^ 2)
    (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖E.emb (v k t)‖ ^ 2 ≤ Real.exp (2 * C * t) * ‖u₀‖ ^ 2 := by
  have hy := approx_emb_sq_continuous h k
  have he := approx_energy_continuous h k
  have hint : ∀ s, 0 ≤ s →
      ‖E.emb (v k s)‖ ^ 2 ≤
        ‖u₀‖ ^ 2 + (2 * C) *
          ∫ r in (0 : ℝ)..s, ‖E.emb (v k r)‖ ^ 2 := by
    intro s hs
    have hyint := continuousOn_Ici_intervalIntegrable hy hs
    have heint := continuousOn_Ici_intervalIntegrable he hs
    have hpoint : ∀ r ∈ Icc 0 s,
        -C * ‖E.emb (v k r)‖ ^ 2 ≤ E.energy ν (v k r) := by
      intro r hr
      have hp := (abs_le.mp (hprod (v k r))).1
      have hd : 0 ≤ ν * E.dir (v k r) (v k r) :=
        mul_nonneg hν (energy_dir_nonneg (E := E) (v k r))
      dsimp only [EnergySystem.energy]
      nlinarith
    have hi := intervalIntegral.integral_mono_on hs
      (hyint.const_mul (-C)) heint hpoint
    rw [intervalIntegral.integral_const_mul] at hi
    have henergy := h.energy k 0 s (le_refl 0) hs
    have hinitial := approx_initial_sq_le h k
    nlinarith
  exact integral_gronwall_zero
    (A := ‖u₀‖ ^ 2) (C := 2 * C)
    (sq_nonneg _) (mul_nonneg (by norm_num) hC)
    hy (fun _ _ => sq_nonneg _) hint t ht

/-- The approximations are bounded in `H` at every time and in `V` in the mean, uniformly in the index. -/
theorem Approx.exists_bound {G : Frame E} {ν : ℝ} (hν : 0 < ν) {u₀ : H} {v : ℕ → ℝ → V} (h : Approx G ν u₀ v) :
    ∃ M : ℝ → ℝ, ∀ T, 0 ≤ T → ∀ k, (∀ t ∈ Icc 0 T, ‖E.emb (v k t)‖ ≤ M T) ∧ ∫ r in (0 : ℝ)..T, ‖v k r‖ ^ 2 ≤ M T := by
  obtain ⟨C, hC, hprod⟩ := nonneg_prod_constant (E := E)
  obtain ⟨c, hc, hdir⟩ := E.dir_coercive
  let B : ℝ → ℝ := fun T => Real.exp (2 * C * T) * ‖u₀‖ ^ 2
  let D : ℝ → ℝ := fun T =>
    (‖u₀‖ ^ 2 / 2 + T * (C * B T)) / (ν * c)
  refine ⟨fun T => max (B T + 1) (D T), ?_⟩
  intro T hT k
  have hy : ∀ t ∈ Icc 0 T, ‖E.emb (v k t)‖ ^ 2 ≤ B T := by
    intro t ht
    calc
      ‖E.emb (v k t)‖ ^ 2 ≤
          Real.exp (2 * C * t) * ‖u₀‖ ^ 2 :=
        approx_norm_sq_bound hν.le h C hC hprod k t ht.1
      _ ≤ B T := by
        dsimp only [B]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg ‖u₀‖)
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left ht.2
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC)
  constructor
  · intro t ht
    refine le_trans ?_ (le_max_left (B T + 1) (D T))
    have hsq := hy t ht
    nlinarith [sq_nonneg (‖E.emb (v k t)‖ - (1 / 2 : ℝ))]
  · refine le_trans ?_ (le_max_right (B T + 1) (D T))
    have hvint : IntervalIntegrable
        (fun r => ‖v k r‖ ^ 2) volume 0 T :=
      continuousOn_Ici_intervalIntegrable ((h.continuous k).norm.pow 2) hT
    have heint : IntervalIntegrable
        (fun r => E.energy ν (v k r)) volume 0 T :=
      continuousOn_Ici_intervalIntegrable (approx_energy_continuous h k) hT
    have hconst : IntervalIntegrable
        (fun _ : ℝ => C * B T) volume 0 T :=
      intervalIntegrable_const
    have hpoint : ∀ r ∈ Icc 0 T,
        ν * c * ‖v k r‖ ^ 2 ≤ E.energy ν (v k r) + C * B T := by
      intro r hr
      have hd := mul_le_mul_of_nonneg_left (hdir (v k r)) hν.le
      have hp := (abs_le.mp (hprod (v k r))).1
      have hys := mul_le_mul_of_nonneg_left (hy r hr) hC
      dsimp only [EnergySystem.energy]
      nlinarith
    have hcmp := intervalIntegral.integral_mono_on hT
      (hvint.const_mul (ν * c)) (heint.add hconst) hpoint
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add heint hconst] at hcmp
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hcmp
    change (∫ r in (0 : ℝ)..T, ‖v k r‖ ^ 2) ≤
      (‖u₀‖ ^ 2 / 2 + T * (C * B T)) / (ν * c)
    apply (le_div_iff₀ (mul_pos hν hc)).2
    have henergy := h.energy k 0 T (le_refl 0) hT
    have hinitial := approx_initial_sq_le h k
    nlinarith [sq_nonneg ‖E.emb (v k T)‖]

end ShearStability.Existence
