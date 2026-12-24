-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-!
# Completeness of the Fourier modes, and weak derivatives on an interval
-/

@[expose] public section

namespace ShearStability.Channel

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

/-- The pairing with an integrable function, as a bounded functional on the continuous functions on the circle. -/
theorem exists_pairing {L : ℝ} [Fact (0 < L)] {f : ℝ → ℂ} (hf : Integrable f (volume.restrict (Ioo 0 L))) :
    ∃ Λ : C(AddCircle L, ℂ) →L[ℂ] ℂ, ∀ g, Λ g = ∫ x in Ioo 0 L, f x * g (x : AddCircle L) := by
  have hmeas : ∀ g : C(AddCircle L, ℂ), AEStronglyMeasurable (fun x : ℝ => g (x : AddCircle L))
      (volume.restrict (Ioo 0 L)) := fun g =>
    (g.continuous.comp (AddCircle.continuous_mk' L)).aestronglyMeasurable
  have hbound : ∀ (g : C(AddCircle L, ℂ)) (x : ℝ), ‖g (x : AddCircle L)‖ ≤ ‖g‖ := fun g x => g.norm_coe_le_norm _
  have hint : ∀ g : C(AddCircle L, ℂ), Integrable (fun x : ℝ => f x * g (x : AddCircle L))
      (volume.restrict (Ioo 0 L)) := fun g => hf.mul_bdd (c := ‖g‖) (hmeas g) (ae_of_all _ (hbound g))
  let ℓ : C(AddCircle L, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ x in Ioo 0 L, f x * g (x : AddCircle L)
      map_add' := fun g h => by
        rw [← integral_add (hint g) (hint h)]
        exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_add])
      map_smul' := fun c g => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_left_comm]) }
  refine ⟨ℓ.mkContinuous (∫ x in Ioo 0 L, ‖f x‖) fun g => ?_, fun g => rfl⟩
  calc ‖ℓ g‖ ≤ ∫ x in Ioo 0 L, ‖f x‖ * ‖g‖ := by
        refine norm_integral_le_of_norm_le (hf.norm.mul_const _) (ae_of_all _ fun x => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound g x) (norm_nonneg _)
    _ = (∫ x in Ioo 0 L, ‖f x‖) * ‖g‖ := integral_mul_const _ _

/-- An integrable function whose Fourier coefficients vanish is zero. -/
theorem ae_eq_zero_of_fourier {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ} (hf : Integrable f (volume.restrict (Ioo 0 L)))
    (h : ∀ n : ℤ, ∫ x in Ioo 0 L, f x * Complex.exp (-(Complex.I * ((2 * Real.pi * n / L : ℝ) * x))) = 0) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 L), f x = 0 := by
  haveI : Fact (0 < L) := ⟨hL⟩
  obtain ⟨Λ, hΛ⟩ := exists_pairing hf
  have hfourier : ∀ n : ℤ, Λ (fourier n) = 0 := fun n => by
    rw [hΛ, ← h (-n)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [fourier_coe_apply]
    congr 2
    push_cast
    ring
  have hzero : ∀ g, Λ g = 0 := by
    have hle : (Submodule.span ℂ (range (@fourier L))).topologicalClosure ≤ LinearMap.ker (Λ : C(AddCircle L, ℂ) →ₗ[ℂ] ℂ) := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) Λ.isClosed_ker
      rintro _ ⟨n, rfl⟩
      exact hfourier n
    rw [span_fourier_closure_eq_top] at hle
    exact fun g => hle (Submodule.mem_top (x := g))
  have key : ∀ᵐ x ∂volume, x ∈ Ioo 0 L → f x = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (IntegrableOn.locallyIntegrableOn hf)
      fun χ hχ _ hsupp => ?_
    have hout : ∀ x, x ∉ Ioo 0 L → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hx' => hx (hsupp hx')
    have hcont : Continuous (AddCircle.liftIco L 0 fun x => (χ x : ℂ)) := by
      refine AddCircle.liftIco_zero_continuous ?_ (Complex.continuous_ofReal.comp hχ.continuous).continuousOn
      rw [hout 0 (by simp), hout L (by simp)]
    have hval := hzero ⟨_, hcont⟩
    rw [hΛ] at hval
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 L) fun x hx => by rw [hout x hx, zero_smul], ← hval]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp only [ContinuousMap.coe_mk]
    rw [AddCircle.liftIco_zero_coe_apply (Ioo_subset_Ico_self hx), Complex.real_smul, mul_comm]
  rwa [ae_restrict_iff' measurableSet_Ioo]

/-- A function on a product that vanishes on almost every slice vanishes almost everywhere. -/
theorem ae_prod_eq_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {τ : Measure β}
    [SFinite μ] [SFinite τ] {v : α × β → ℂ} (hv : AEStronglyMeasurable v (μ.prod τ))
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂τ, v (x, y) = 0) : ∀ᵐ q ∂μ.prod τ, v q = 0 := by
  have hzero : ∫⁻ q, ‖v q‖ₑ ∂μ.prod τ = 0 := by
    rw [lintegral_prod _ hv.enorm]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
    filter_upwards [h] with x hx
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
    filter_upwards [hx] with y hy
    simp [hy]
  have := (lintegral_eq_zero_iff' hv.enorm).1 hzero
  filter_upwards [this] with q hq
  simpa using hq

/-- The same in two variables. -/
theorem ae_eq_zero_of_fourier₂ {L M : ℝ} (hL : 0 < L) (hM : 0 < M) {f : ℝ × ℝ → ℂ}
    (hf : Integrable f ((volume.restrict (Ioo 0 L)).prod (volume.restrict (Ioo 0 M))))
    (h : ∀ m n : ℤ, ∫ t, f t * Complex.exp (-(Complex.I * ((2 * Real.pi * m / L : ℝ) * t.1 + (2 * Real.pi * n / M : ℝ) * t.2)))
      ∂((volume.restrict (Ioo 0 L)).prod (volume.restrict (Ioo 0 M))) = 0) :
    ∀ᵐ t ∂((volume.restrict (Ioo 0 L)).prod (volume.restrict (Ioo 0 M))), f t = 0 := by
  have hexp : ∀ (c : ℝ), Continuous fun z : ℝ => Complex.exp (-(Complex.I * (c * z))) := fun c => by fun_prop
  have hnorm : ∀ (c z : ℝ), ‖Complex.exp (-(Complex.I * (c * z)))‖ = 1 := fun c z => by
    rw [Complex.norm_exp]; simp
  have hint : ∀ n : ℤ, Integrable (fun t : ℝ × ℝ => f t * Complex.exp (-(Complex.I * ((2 * Real.pi * n / M : ℝ) * t.2))))
      ((volume.restrict (Ioo 0 L)).prod (volume.restrict (Ioo 0 M))) := fun n =>
    hf.mul_bdd (c := 1) ((hexp _).comp continuous_snd).aestronglyMeasurable (ae_of_all _ fun t => (hnorm _ _).le)
  have hslice : ∀ n : ℤ, ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      ∫ z in Ioo 0 M, f (x, z) * Complex.exp (-(Complex.I * ((2 * Real.pi * n / M : ℝ) * z))) = 0 := fun n => by
    refine ae_eq_zero_of_fourier hL (hint n).integral_prod_left fun m => ?_
    rw [← h m n, integral_prod]
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    · refine hf.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t => ?_)
      rw [Complex.norm_exp]
      simp
  refine ae_prod_eq_zero hf.aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.2 hslice, hf.prod_right_ae] with x hx hfx
  exact ae_eq_zero_of_fourier hM hfx hx

end ShearStability.Channel
