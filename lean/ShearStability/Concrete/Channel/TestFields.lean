-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Channel.Closure

/-!
# The modes of a field of `V`, and the test fields that belong to test modes
-/

@[expose] public section

namespace ShearStability.Channel

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

variable {Lx Lz a b : ℝ}

/-- The wavenumbers fit to the periods. -/
structure Fits (Lx Lz a b : ℝ) : Prop where
  pos_x : 0 < Lx
  pos_z : 0 < Lz
  add_x : ∀ p, wave a b (p + (Lx, 0, 0)) = wave a b p
  add_z : ∀ p, wave a b (p + (0, 0, Lz)) = wave a b p

theorem fits (hLx : 0 < Lx) (hLz : 0 < Lz) (m n : ℤ) :
    Fits Lx Lz (2 * Real.pi * m / Lx) (2 * Real.pi * n / Lz) :=
  ⟨hLx, hLz, wave_add_x hLx.ne' m _, wave_add_z hLz.ne' n _⟩

/-! ## Representation of densities -/

theorem line_of_continuousOn {X : ℝ → ℂ} (hX : ContinuousOn X (Icc (-1) 1)) :
    AEStronglyMeasurable X lineMeasure ∧ ∃ C, ∀ᵐ y ∂lineMeasure, ‖X y‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hX
  exact ⟨(hX.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo, C,
    (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => hC y (Ioo_subset_Icc_self hy))⟩

theorem Rep.wave (a b : ℝ) {u : Point → ℝ} (hu : Integrable u (Domain.channel Lx Lz).boxMeasure) {X : ℝ → ℂ}
    (hX : ContinuousOn X (Icc (-1) 1)) : Rep Lx Lz (fun p => u p * (X p.2.1 * wave a b p).re)
      (fun y => mode Lx Lz a b (fun p => (u p : ℂ)) y * conj (X y)) := by
  obtain ⟨h1, C, hC⟩ := line_of_continuousOn hX
  exact Rep.single a b hu h1 hC

theorem integrable_fst (w : Pair (.channel Lx Lz)) (i : Fin 3) :
    Integrable (fun p => w.fst p i) (Domain.channel Lx Lz).boxMeasure :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp ((Lp.memLp w.fst).integrable (by norm_num))

theorem integrable_snd (w : Pair (.channel Lx Lz)) (ji : Fin 3 × Fin 3) :
    Integrable (fun p => w.snd p ji) (Domain.channel Lx Lz).boxMeasure :=
  (EuclideanSpace.proj (𝕜 := ℝ) ji).integrable_comp ((Lp.memLp w.snd).integrable (by norm_num))

/-- The modes of a field. -/
noncomputable def fieldMode (a b : ℝ) (w : Pair (.channel Lx Lz)) (y : ℝ) (i : Fin 3) : ℂ :=
  mode Lx Lz a b (fun p => (w.fst p i : ℂ)) y

/-- The modes of a gradient. -/
noncomputable def gradMode (a b : ℝ) (w : Pair (.channel Lx Lz)) (j : Fin 3) (y : ℝ) (i : Fin 3) : ℂ :=
  mode Lx Lz a b (fun p => (w.snd p (j, i) : ℂ)) y

theorem integrable_fieldMode (a b : ℝ) (w : Pair (.channel Lx Lz)) (i : Fin 3) :
    Integrable (fun y => fieldMode a b w y i) lineMeasure :=
  integrable_mode a b (integrable_fst w i).ofReal

theorem integrable_gradMode (a b : ℝ) (w : Pair (.channel Lx Lz)) (j i : Fin 3) :
    Integrable (fun y => gradMode a b w j y i) lineMeasure :=
  integrable_mode a b (integrable_snd w (j, i)).ofReal

/-! ## Relations between the modes of a field and of its gradient -/

theorem weak_parts_re (hfit : Fits Lx Lz a b) {w : Pair (.channel Lx Lz)} (hw : w ∈ spaceV (.channel Lx Lz)) (j i : Fin 3)
    {X : ℝ → ℂ} (hX : ContDiff ℝ ∞ X) :
    (∫ y, (gradMode a b w j y i * conj (X y) + fieldMode a b w y i * conj (symbol a b X j y)) ∂lineMeasure).re = 0 := by
  have h := (Rep.wave a b (integrable_snd w (j, i)) hX.continuous.continuousOn).add
    (Rep.wave a b (integrable_fst w i) (continuous_symbol hX a b j).continuousOn)
  have hrep : (Domain.channel Lx Lz).RepeatsScalar fun p => (X p.2.1 * wave a b p).re :=
    ⟨fun p => by simp only [hfit.add_x]; simp, fun p => by simp only [hfit.add_z]; simp⟩
  have h0 := integral_parts hfit.pos_x hfit.pos_z (contDiff_mul_wave hX a b) hrep j i hw
  simp only [partialD_mul_wave (hX.differentiable (by simp))] at h0
  rw [← h0]
  exact h.eq.symm

theorem weak_parts (hfit : Fits Lx Lz a b) {w : Pair (.channel Lx Lz)} (hw : w ∈ spaceV (.channel Lx Lz)) (j i : Fin 3)
    {X : ℝ → ℂ} (hX : ContDiff ℝ ∞ X) :
    ∫ y, (gradMode a b w j y i * conj (X y) + fieldMode a b w y i * conj (symbol a b X j y)) ∂lineMeasure = 0 := by
  refine eq_zero_of_re (weak_parts_re hfit hw j i hX) ?_
  rw [← weak_parts_re hfit hw j i (contDiff_const.mul hX : ContDiff ℝ ∞ fun y => -Complex.I * X y), ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [symbol_const_mul (hX.differentiable (by simp)), map_mul, map_neg, Complex.conj_I]
  ring

theorem contDiff_conj {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ fun y => conj (ψ y) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hψ

theorem deriv_conj_apply {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (y : ℝ) :
    deriv (fun y => conj (ψ y)) y = conj (deriv ψ y) :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt y
    ((hψ.differentiable (by simp)).differentiableAt (x := y)).hasDerivAt).deriv

theorem gradMode_zero (hfit : Fits Lx Lz a b) {w : Pair (.channel Lx Lz)} (hw : w ∈ spaceV (.channel Lx Lz)) (i : Fin 3) :
    ∀ᵐ y ∂lineMeasure, gradMode a b w 0 y i = Complex.I * a * fieldMode a b w y i := by
  have h := ae_eq_zero_of_weak ((integrable_gradMode a b w 0 i).sub ((integrable_fieldMode a b w i).const_mul (Complex.I * a)))
    fun ψ hψ => by
      rw [← weak_parts hfit hw 0 i (contDiff_conj hψ)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [symbol]
      ring
  filter_upwards [h] with y hy
  exact sub_eq_zero.1 hy

theorem gradMode_two (hfit : Fits Lx Lz a b) {w : Pair (.channel Lx Lz)} (hw : w ∈ spaceV (.channel Lx Lz)) (i : Fin 3) :
    ∀ᵐ y ∂lineMeasure, gradMode a b w 2 y i = Complex.I * b * fieldMode a b w y i := by
  have h := ae_eq_zero_of_weak ((integrable_gradMode a b w 2 i).sub ((integrable_fieldMode a b w i).const_mul (Complex.I * b)))
    fun ψ hψ => by
      rw [← weak_parts hfit hw 2 i (contDiff_conj hψ)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [symbol]
      ring
  filter_upwards [h] with y hy
  exact sub_eq_zero.1 hy

theorem gradMode_one (hfit : Fits Lx Lz a b) {w : Pair (.channel Lx Lz)} (hw : w ∈ spaceV (.channel Lx Lz)) (i : Fin 3) :
    (∫ y in (-1 : ℝ)..1, gradMode a b w 1 y i = 0) ∧
      ∀ᵐ y ∂lineMeasure, fieldMode a b w y i = -∫ t in y..1, gradMode a b w 1 t i := by
  refine ae_eq_neg_integral (integrable_fieldMode a b w i) (integrable_gradMode a b w 1 i) fun ψ hψ => ?_
  rw [← weak_parts hfit hw 1 i (contDiff_conj hψ)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [symbol, deriv_conj_apply hψ]

/-- The modes of the gradient have no trace. -/
theorem gradMode_trace_re {w : Pair (.channel Lx Lz)} (hw : w ∈ spaceV (.channel Lx Lz))
    {X : ℝ → ℂ} (hX : ContDiff ℝ ∞ X) : (∫ y, (∑ j, gradMode a b w j y j * conj (X y)) ∂lineMeasure).re = 0 := by
  have h := Rep.sum Finset.univ fun j => Rep.wave a b (integrable_snd w (j, j)) hX.continuous.continuousOn
  have hψ := contDiff_mul_wave hX a b
  have hA : Continuous fun p => (WithLp.toLp 2 fun ji : Fin 3 × Fin 3 => if ji.1 = ji.2 then (X p.2.1 * wave a b p).re else 0 : Mat) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ji => by
      by_cases hji : ji.1 = ji.2
      · simpa [hji] using hψ.continuous
      · simpa [hji] using continuous_const)
  have h0 := integral_eq_zero_of_mem_spaceV (memLp_box hA) (B := fun _ => 0) (memLp_box continuous_const) (fun φ hφ => ?_) hw
  · refine h.eq.symm.trans (Eq.trans ?_ h0)
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp [PiLp.inner_apply, Fintype.sum_prod_type, mul_comm]
  · refine (integral_congr_ae (g := fun _ => 0) (ae_of_all _ fun p => ?_)).trans (by simp)
    have hd := hφ.divergence_eq_zero p
    simp only [divergence] at hd
    simp [PiLp.inner_apply, Fintype.sum_prod_type, gradient, ← Finset.mul_sum, hd]

theorem gradMode_trace {w : Pair (.channel Lx Lz)} (hw : w ∈ spaceV (.channel Lx Lz)) :
    ∀ᵐ y ∂lineMeasure, ∑ j, gradMode a b w j y j = 0 := by
  refine ae_eq_zero_of_weak (integrable_finsetSum _ fun j _ => integrable_gradMode a b w j j) fun ψ hψ => ?_
  refine eq_zero_of_re ?_ ?_
  · rw [← gradMode_trace_re (a := a) (b := b) hw (contDiff_conj hψ)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [Finset.sum_mul]
  · rw [← gradMode_trace_re (a := a) (b := b) hw (contDiff_conj (contDiff_const.mul hψ : ContDiff ℝ ∞ fun y => Complex.I * ψ y)),
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Complex.conj_conj, ← Finset.sum_mul]
    ring

/-! ## Test fields -/

/-- The real part of `φ(y) exp(i(a x + b z))`. -/
noncomputable def waveField (a b : ℝ) (φ : ℝ → Fin 3 → ℂ) (p : Point) : Vec :=
  WithLp.toLp 2 fun i => (φ p.2.1 i * wave a b p).re

theorem gradient_waveField {φ : ℝ → Fin 3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (p : Point) (ji : Fin 3 × Fin 3) :
    gradient (waveField a b φ) p ji = (symbol a b (fun y => φ y ji.2) ji.1 p.2.1 * wave a b p).re :=
  partialD_mul_wave ((contDiff_pi.1 hφ ji.2).differentiable (by simp)) a b ji.1 p

theorem sum_symbol_eq_zero {φ : ℝ → Fin 3 → ℂ} (hφ : (coeff a b).IsTest φ) (y : ℝ) :
    ∑ j, symbol a b (fun y => φ y j) j y = 0 := by
  have hsum : ∑ j, symbol a b (fun y => φ y j) j y =
      deriv (fun t => φ t 1) y + Complex.I * (a * φ y 0 + b * φ y 2) := by
    simp [Fin.sum_univ_three, symbol]; ring
  rw [hsum]
  by_cases hy : -1 < y ∧ y < 1
  · simpa [coeff] using hφ.divergence_eq_zero y hy.1 hy.2
  · obtain ⟨y₁, y₂, h₁, h₂, h⟩ := hφ.support
    simp only [coeff] at h₁ h₂
    have hout : y ∈ (Icc y₁ y₂)ᶜ := fun hy' => hy ⟨h₁.trans_le hy'.1, hy'.2.trans_lt h₂⟩
    have hev : (fun t => φ t 1) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hout] with t ht
      rw [h t ht]; rfl
    rw [hev.deriv_eq, h y hout]
    simp

theorem isTestField_waveField (hfit : Fits Lx Lz a b) {φ : ℝ → Fin 3 → ℂ} (hφ : (coeff a b).IsTest φ) :
    IsTestField (.channel Lx Lz) (waveField a b φ) where
  smooth := (contDiff_piLp 2).2 fun i => contDiff_mul_wave (contDiff_pi.1 hφ.smooth i) a b
  repeats := ⟨fun p => by simp only [waveField, hfit.add_x]; simp, fun p => by simp only [waveField, hfit.add_z]; simp⟩
  divergence_eq_zero p := by
    have h : divergence (waveField a b φ) p = ∑ j, (symbol a b (fun y => φ y j) j p.2.1 * wave a b p).re :=
      Finset.sum_congr rfl fun j _ => gradient_waveField hφ.smooth p (j, j)
    rw [h, ← Complex.re_sum, ← Finset.sum_mul, sum_symbol_eq_zero hφ, zero_mul, Complex.zero_re]
  zero_near_walls := by
    obtain ⟨y₁, y₂, h₁, h₂, h⟩ := hφ.support
    simp only [coeff] at h₁ h₂
    refine ⟨(1 + max (-y₁) y₂) / 2, by linarith [max_lt (show -y₁ < 1 by linarith) h₂], fun p hp => ?_⟩
    have hout : p.2.1 ∉ Icc y₁ y₂ := fun hy => by
      have h3 : |p.2.1| ≤ max (-y₁) y₂ := abs_le.2 ⟨by linarith [hy.1, le_max_left (-y₁) y₂], hy.2.trans (le_max_right _ _)⟩
      have h4 : max (-y₁) y₂ < 1 := max_lt (by linarith) h₂
      simp only [Domain.height] at hp
      linarith
    ext i
    simp [waveField, h _ hout]

theorem isTest_const_mul (c : ℂ) {φ : ℝ → Fin 3 → ℂ} (hφ : (coeff a b).IsTest φ) :
    (coeff a b).IsTest fun y i => c * φ y i where
  smooth := contDiff_pi.2 fun i => contDiff_const.mul (contDiff_pi.1 hφ.smooth i)
  support := by
    obtain ⟨y₁, y₂, h₁, h₂, h⟩ := hφ.support
    exact ⟨y₁, y₂, h₁, h₂, fun y hy => by funext i; simp [h y hy]⟩
  divergence_eq_zero y hy hy' := by
    have h := hφ.divergence_eq_zero y hy hy'
    have hd : DifferentiableAt ℝ (fun t => φ t 1) y := ((contDiff_pi.1 hφ.smooth 1).differentiable (by simp)).differentiableAt
    simp only [coeff, Complex.ofReal_one, one_mul, mul_one] at h ⊢
    rw [deriv_const_mul c hd]
    linear_combination c * h

/-- The element of `V` that belongs to a test mode. -/
theorem exists_testPair (hfit : Fits Lx Lz a b) {φ : ℝ → Fin 3 → ℂ} (hφ : (coeff a b).IsTest φ) :
    ∃ P ∈ spaceV (.channel Lx Lz),
      (∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, ∀ i, P.fst p i = (φ p.2.1 i * wave a b p).re) ∧
      ∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, ∀ ji : Fin 3 × Fin 3,
        P.snd p ji = (symbol a b (fun y => φ y ji.2) ji.1 p.2.1 * wave a b p).re := by
  have ht := isTestField_waveField hfit hφ
  have h1 : MemLp (waveField a b φ) 2 (Domain.channel Lx Lz).boxMeasure := memLp_box ht.smooth.continuous
  have h2 : MemLp (gradient (waveField a b φ)) 2 (Domain.channel Lx Lz).boxMeasure := memLp_box (continuous_gradient ht.smooth)
  refine ⟨WithLp.toLp 2 (h1.toLp _, h2.toLp _),
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, ht, h1.coeFn_toLp, h2.coeFn_toLp⟩), ?_, ?_⟩
  · filter_upwards [h1.coeFn_toLp] with p hp i
    rw [show (WithLp.toLp 2 (h1.toLp _, h2.toLp _) : Pair (.channel Lx Lz)).fst p = waveField a b φ p from hp]
    rfl
  · filter_upwards [h2.coeFn_toLp] with p hp ji
    rw [show (WithLp.toLp 2 (h1.toLp _, h2.toLp _) : Pair (.channel Lx Lz)).snd p = gradient (waveField a b φ) p from hp]
    exact gradient_waveField hφ.smooth p ji

end ShearStability.Channel
