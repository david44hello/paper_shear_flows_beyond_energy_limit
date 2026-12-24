-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Defs.All
public import ShearStability.Concrete.Channel.Fourier
public import ShearStability.Concrete.Channel.WeakDeriv

/-!
# The Fourier modes of a function on the box of the channel
-/

@[expose] public section

namespace ShearStability.Channel

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

/-- Lebesgue measure on the periods of `(x, z)`. -/
noncomputable abbrev faceMeasure (Lx Lz : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo 0 Lx)).prod (volume.restrict (Ioo 0 Lz))

theorem cell_eq (Lx Lz : ℝ) : (Domain.channel Lx Lz).cell = Ioo 0 Lx ×ˢ (Ioo (-1) 1 ×ˢ Ioo 0 Lz) := by
  ext p
  simp only [Domain.cell, mem_setOf_eq, mem_prod, abs_lt, mem_Ioo]

theorem boxMeasure_eq (Lx Lz : ℝ) : (Domain.channel Lx Lz).boxMeasure =
    (volume.restrict (Ioo 0 Lx)).prod (lineMeasure.prod (volume.restrict (Ioo 0 Lz))) := by
  rw [Domain.boxMeasure, cell_eq, Measure.prod_restrict, Measure.prod_restrict]
  rfl

instance (Lx Lz : ℝ) : IsFiniteMeasure (Domain.channel Lx Lz).boxMeasure := by
  rw [boxMeasure_eq]; infer_instance

/-- The exchange of variables `(y, (x, z)) ↦ (x, y, z)`. -/
def sheet : ℝ × ℝ × ℝ ≃ᵐ Point :=
  (MeasurableEquiv.prodAssoc.symm.trans (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl ℝ))).trans
    MeasurableEquiv.prodAssoc

@[simp]
theorem sheet_apply (q : ℝ × ℝ × ℝ) : sheet q = (q.2.1, q.1, q.2.2) := rfl

theorem measurePreserving_sheet (Lx Lz : ℝ) :
    MeasurePreserving sheet (lineMeasure.prod (faceMeasure Lx Lz)) (Domain.channel Lx Lz).boxMeasure := by
  rw [boxMeasure_eq]
  exact (measurePreserving_prodAssoc _ _ _).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp (measurePreserving_prodAssoc _ _ _).symm)

/-- The wave `exp(i(a x + b z))`. -/
noncomputable def wave (a b : ℝ) (p : Point) : ℂ := Complex.exp (Complex.I * (a * p.1 + b * p.2.2))

/-- The Fourier mode of a function on the box, as a function of `y`. -/
noncomputable def mode (Lx Lz a b : ℝ) (u : Point → ℂ) (y : ℝ) : ℂ :=
  ∫ t, u (t.1, y, t.2) * Complex.exp (-(Complex.I * (a * t.1 + b * t.2))) ∂faceMeasure Lx Lz

theorem norm_conj_wave (a b x z : ℝ) : ‖Complex.exp (-(Complex.I * (a * x + b * z)))‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem conj_wave (a b : ℝ) (p : Point) : conj (wave a b p) = Complex.exp (-(Complex.I * (a * p.1 + b * p.2.2))) := by
  rw [wave, ← Complex.exp_conj]
  simp

variable {Lx Lz a b : ℝ}

theorem integrable_sheet {u : Point → ℂ} (hu : Integrable u (Domain.channel Lx Lz).boxMeasure) :
    Integrable (fun q : ℝ × ℝ × ℝ => u (q.2.1, q.1, q.2.2)) (lineMeasure.prod (faceMeasure Lx Lz)) :=
  (measurePreserving_sheet Lx Lz).integrable_comp_of_integrable hu

theorem integrable_sheet_wave (a b : ℝ) {u : Point → ℂ} (hu : Integrable u (Domain.channel Lx Lz).boxMeasure) :
    Integrable (fun q : ℝ × ℝ × ℝ => u (q.2.1, q.1, q.2.2) * Complex.exp (-(Complex.I * (a * q.2.1 + b * q.2.2))))
      (lineMeasure.prod (faceMeasure Lx Lz)) :=
  (integrable_sheet hu).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun _ => (norm_conj_wave _ _ _ _).le)

theorem integrable_mode (a b : ℝ) {u : Point → ℂ} (hu : Integrable u (Domain.channel Lx Lz).boxMeasure) :
    Integrable (mode Lx Lz a b u) lineMeasure :=
  (integrable_sheet_wave a b hu).integral_prod_left

theorem mode_add {u v : Point → ℂ} (hu : Integrable u (Domain.channel Lx Lz).boxMeasure)
    (hv : Integrable v (Domain.channel Lx Lz).boxMeasure) :
    ∀ᵐ y ∂lineMeasure, mode Lx Lz a b (fun p => u p + v p) y = mode Lx Lz a b u y + mode Lx Lz a b v y := by
  filter_upwards [(integrable_sheet_wave a b hu).prod_right_ae, (integrable_sheet_wave a b hv).prod_right_ae] with y h1 h2
  rw [mode, mode, mode, ← integral_add h1 h2]
  exact integral_congr_ae (ae_of_all _ fun t => add_mul _ _ _)

theorem mode_const_mul (c : ℂ) (u : Point → ℂ) (y : ℝ) :
    mode Lx Lz a b (fun p => c * u p) y = c * mode Lx Lz a b u y := by
  rw [mode, mode, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun t => mul_assoc _ _ _)

theorem mode_congr {u v : Point → ℂ} (h : u =ᵐ[(Domain.channel Lx Lz).boxMeasure] v) :
    mode Lx Lz a b u =ᵐ[lineMeasure] mode Lx Lz a b v := by
  have h' := Measure.ae_ae_of_ae_prod ((measurePreserving_sheet Lx Lz).quasiMeasurePreserving.ae h)
  filter_upwards [h'] with y hy
  refine integral_congr_ae ?_
  filter_upwards [hy] with t ht
  simp only [sheet_apply] at ht
  rw [ht]

/-- Fubini: the integral over the box in terms of the mode. -/
theorem integral_box_eq {u : Point → ℂ} (hu : Integrable u (Domain.channel Lx Lz).boxMeasure) {X : ℝ → ℂ}
    (hX : AEStronglyMeasurable X lineMeasure) {C : ℝ} (hC : ∀ᵐ y ∂lineMeasure, ‖X y‖ ≤ C) :
    ∫ p, u p * conj (X p.2.1 * wave a b p) ∂(Domain.channel Lx Lz).boxMeasure =
      ∫ y, mode Lx Lz a b u y * conj (X y) ∂lineMeasure := by
  rw [← (measurePreserving_sheet Lx Lz).integral_comp' (g := fun p => u p * conj (X p.2.1 * wave a b p)), integral_prod]
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [sheet_apply, mode]
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [map_mul, conj_wave]
    ring
  · have hX' : AEStronglyMeasurable (fun q : ℝ × ℝ × ℝ => conj (X q.1)) (lineMeasure.prod (faceMeasure Lx Lz)) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable hX).comp_fst
    refine ((integrable_sheet_wave a b hu).mul_bdd (c := C) hX' ?_).congr (ae_of_all _ fun q => ?_)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hC] with q hq
      simpa using hq
    · simp only [sheet_apply, map_mul, conj_wave]
      ring

/-- A function on the box is zero if all its modes are zero. -/
theorem ae_eq_zero_of_modes (hLx : 0 < Lx) (hLz : 0 < Lz) {u : Point → ℂ}
    (hu : Integrable u (Domain.channel Lx Lz).boxMeasure)
    (h : ∀ m n : ℤ, ∀ᵐ y ∂lineMeasure, mode Lx Lz (2 * Real.pi * m / Lx) (2 * Real.pi * n / Lz) u y = 0) :
    ∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, u p = 0 := by
  have h' : ∀ᵐ q ∂lineMeasure.prod (faceMeasure Lx Lz), u (sheet q) = 0 := by
    refine ae_prod_eq_zero (v := fun q => u (sheet q)) (integrable_sheet hu).aestronglyMeasurable ?_
    filter_upwards [ae_all_iff.2 fun m => ae_all_iff.2 (h m), (integrable_sheet hu).prod_right_ae] with y hy hint
    exact ae_eq_zero_of_fourier₂ hLx hLz hint hy
  rw [← (measurePreserving_sheet Lx Lz).map_eq]
  exact sheet.measurableEmbedding.ae_map_iff.2 h'

/-- A real density on the box whose integral is the real part of the integral of `h` over `(-1, 1)`. -/
structure Rep (Lx Lz : ℝ) (d : Point → ℝ) (h : ℝ → ℂ) : Prop where
  left : Integrable d (Domain.channel Lx Lz).boxMeasure
  right : Integrable h lineMeasure
  eq : ∫ p, d p ∂(Domain.channel Lx Lz).boxMeasure = (∫ y, h y ∂lineMeasure).re

theorem Rep.add {d₁ d₂ : Point → ℝ} {h₁ h₂ : ℝ → ℂ} (H₁ : Rep Lx Lz d₁ h₁) (H₂ : Rep Lx Lz d₂ h₂) :
    Rep Lx Lz (fun p => d₁ p + d₂ p) (fun y => h₁ y + h₂ y) :=
  ⟨H₁.left.add H₂.left, H₁.right.add H₂.right, by
    rw [integral_add H₁.left H₂.left, integral_add H₁.right H₂.right, H₁.eq, H₂.eq, Complex.add_re]⟩

theorem Rep.zero : Rep Lx Lz (fun _ => 0) (fun _ => 0) := ⟨by simp, by simp, by simp⟩

theorem Rep.sum {ι : Type*} (s : Finset ι) {d : ι → Point → ℝ} {h : ι → ℝ → ℂ} (H : ∀ i, Rep Lx Lz (d i) (h i)) :
    Rep Lx Lz (fun p => ∑ i ∈ s, d i p) (fun y => ∑ i ∈ s, h i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rep.zero
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (H i).add ih

theorem Rep.congr {d d' : Point → ℝ} {h h' : ℝ → ℂ} (H : Rep Lx Lz d h)
    (hd : d =ᵐ[(Domain.channel Lx Lz).boxMeasure] d') (hh : h =ᵐ[lineMeasure] h') : Rep Lx Lz d' h' :=
  ⟨H.left.congr hd, H.right.congr hh, by rw [← integral_congr_ae hd, ← integral_congr_ae hh, H.eq]⟩

/-- The building block: a real function times the real part of a wave. -/
theorem Rep.single (a b : ℝ) {u : Point → ℝ} (hu : Integrable u (Domain.channel Lx Lz).boxMeasure) {X : ℝ → ℂ}
    (hX : AEStronglyMeasurable X lineMeasure) {C : ℝ} (hC : ∀ᵐ y ∂lineMeasure, ‖X y‖ ≤ C) :
    Rep Lx Lz (fun p => u p * (X p.2.1 * wave a b p).re)
      (fun y => mode Lx Lz a b (fun p => (u p : ℂ)) y * conj (X y)) := by
  have hu' : Integrable (fun p => (u p : ℂ)) (Domain.channel Lx Lz).boxMeasure := hu.ofReal
  have hre : ∀ p, u p * (X p.2.1 * wave a b p).re = ((u p : ℂ) * conj (X p.2.1 * wave a b p)).re := fun p => by
    rw [Complex.re_ofReal_mul, Complex.conj_re]
  have hfst : AEStronglyMeasurable (fun p : Point => X p.2.1) (Domain.channel Lx Lz).boxMeasure := by
    rw [boxMeasure_eq]
    exact (hX.comp_fst (ν := volume.restrict (Ioo 0 Lz))).comp_snd
  have hwave : Continuous (wave a b) := by unfold wave; fun_prop
  have hint : Integrable (fun p => (u p : ℂ) * conj (X p.2.1 * wave a b p)) (Domain.channel Lx Lz).boxMeasure := by
    refine hu'.mul_bdd (c := C)
      (Complex.continuous_conj.comp_aestronglyMeasurable (hfst.mul hwave.aestronglyMeasurable)) ?_
    have hC' : ∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, ‖X p.2.1‖ ≤ C := by
      rw [boxMeasure_eq]
      exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hC)
    filter_upwards [hC'] with p hp
    have : ‖wave a b p‖ = 1 := by rw [← norm_conj_wave a b p.1 p.2.2, ← conj_wave, RCLike.norm_conj]
    rw [RCLike.norm_conj, norm_mul, this, mul_one]
    exact hp
  refine ⟨?_, ?_, ?_⟩
  · simp only [hre]
    exact hint.re
  · refine (integrable_mode a b hu').mul_bdd (c := C) (Complex.continuous_conj.comp_aestronglyMeasurable hX) ?_
    filter_upwards [hC] with y hy
    simpa using hy
  · simp only [hre]
    rw [← integral_box_eq hu' hX hC]
    exact integral_re hint

theorem eq_zero_of_re {z : ℂ} (h₁ : z.re = 0) (h₂ : (Complex.I * z).re = 0) : z = 0 := by
  refine Complex.ext h₁ ?_
  simpa using h₂

end ShearStability.Channel
