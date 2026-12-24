-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.PipeLift
public import ShearStability.Concrete.Neutral

/-!
# The bilinear forms of the pipe in cylindrical coordinates

For complex fields `w₁ + i w₂` and `v₁ + i v₂` the four real integrals of a form are the real and the imaginary part of
one complex integral, which is written in the rotating frame.
-/

@[expose] public section

namespace ShearStability.Pipe

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Real ComplexConjugate

/-! ## The base flow -/

/-- The slope `U'(r)` of the profile `U(r) = P(r²)`, one-sided at the wall. -/
noncomputable def slope (P : ℝ → ℝ) (r : ℝ) : ℝ := 2 * r * derivWithin P (Icc 0 1) (r ^ 2)

theorem partialD_base {Lx rr : ℝ} {P : ℝ → ℝ} (hP : ContDiffOn ℝ ∞ P (Icc 0 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (x ϑ : ℝ) : partialD 0 (ShearFlow.base ⟨.pipe Lx, P, rr⟩) (cyl (r, x, ϑ)) = 0 ∧
      partialD 1 (ShearFlow.base ⟨.pipe Lx, P, rr⟩) (cyl (r, x, ϑ)) = slope P r * Real.cos ϑ ∧
      partialD 2 (ShearFlow.base ⟨.pipe Lx, P, rr⟩) (cyl (r, x, ϑ)) = slope P r * Real.sin ϑ := by
  set p := cyl (r, x, ϑ) with hp
  have hs : p.2.1 ^ 2 + p.2.2 ^ 2 = r ^ 2 := by
    simp only [hp, cyl]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq ϑ
  have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨by have := hr.1; positivity, by nlinarith [hr.1, hr.2]⟩
  have hd : HasDerivAt P (derivWithin P (Icc 0 1) (r ^ 2)) (r ^ 2) :=
    ((hP.differentiableOn (by simp)) (r ^ 2) (Ioo_subset_Icc_self hr2)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hr2.1 hr2.2)
  have h1 : HasFDerivAt (fun p : Point => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun p : Point => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h3 := (h1.pow 2).fun_add (h2.pow 2)
  rw [← hs] at hd
  have h4 := hd.comp_hasFDerivAt p h3
  have h5 : fderiv ℝ (ShearFlow.base ⟨.pipe Lx, P, rr⟩) p = _ := h4.fderiv
  unfold partialD
  rw [h5, hs]
  refine ⟨?_, ?_, ?_⟩ <;> simp [axis, slope, hp, cyl] <;> ring

theorem base_cyl {Lx rr : ℝ} {P : ℝ → ℝ} (q : ℝ × ℝ × ℝ) :
    ShearFlow.base ⟨.pipe Lx, P, rr⟩ (cyl q) = P (q.1 ^ 2) := by
  have : (q.1 * Real.cos q.2.2) ^ 2 + (q.1 * Real.sin q.2.2) ^ 2 = q.1 ^ 2 := by
    linear_combination q.1 ^ 2 * Real.sin_sq_add_cos_sq q.2.2
  simp only [ShearFlow.base, cyl, this]

/-! ## Algebra in the rotating frame -/

theorem conj_rot (ϑ : ℝ) (v : Fin 3 → ℂ) (i : Fin 3) : conj (rot ϑ v i) = rot ϑ (fun j => conj (v j)) i := by
  fin_cases i <;> simp [rot, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal]

theorem rot_dot (ϑ : ℝ) (v v' : Fin 3 → ℂ) : ∑ i, rot ϑ v i * conj (rot ϑ v' i) = ∑ i, v i * conj (v' i) := by
  have h2 : (Real.sin ϑ : ℂ) ^ 2 + (Real.cos ϑ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq ϑ
  simp only [Fin.sum_univ_three, rot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul,
    map_neg, Complex.conj_ofReal]
  linear_combination (v 1 * conj (v' 1) + v 2 * conj (v' 2)) * h2

theorem frame_dot (G H : Point → Fin 3 → Fin 3 → ℂ) (q : ℝ × ℝ × ℝ) :
    ∑ i, cylX G i q * conj (cylX H i q) + ∑ i, cylR G i q * conj (cylR H i q) + ∑ i, cylT G i q * conj (cylT H i q) =
      ∑ j, ∑ i, G (cyl q) j i * conj (H (cyl q) j i) := by
  have h2 : (Real.sin q.2.2 : ℂ) ^ 2 + (Real.cos q.2.2 : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq q.2.2
  simp only [cylX, cylR, cylT, rot_dot]
  simp only [Fin.sum_univ_three, map_add, map_mul, map_neg, Complex.conj_ofReal]
  linear_combination (G (cyl q) 1 0 * conj (H (cyl q) 1 0) + G (cyl q) 1 1 * conj (H (cyl q) 1 1) +
    G (cyl q) 1 2 * conj (H (cyl q) 1 2) + G (cyl q) 2 0 * conj (H (cyl q) 2 0) +
    G (cyl q) 2 1 * conj (H (cyl q) 2 1) + G (cyl q) 2 2 * conj (H (cyl q) 2 2)) * h2

theorem cplx_sum {ι : Type*} [Fintype ι] (a b c d : ι → ℝ) :
    ((∑ x, a x * c x + ∑ x, b x * d x : ℝ) : ℂ) + Complex.I * ((∑ x, b x * c x - ∑ x, a x * d x : ℝ) : ℂ) =
      ∑ x, ((a x : ℂ) + Complex.I * b x) * conj ((c x : ℂ) + Complex.I * d x) := by
  push_cast
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination (b x * d x : ℂ) * Complex.I_sq

theorem inner_eq_sum {ι : Type*} [Fintype ι] (f g : EuclideanSpace ℝ ι) : inner ℝ f g = ∑ i, f i * g i := by
  simp [PiLp.inner_apply, mul_comm]

/-! ## Integrals -/

theorem cplx_combine {Lx : ℝ} {A B C D : Point → ℝ} (hA : Integrable A (Domain.pipe Lx).boxMeasure)
    (hB : Integrable B (Domain.pipe Lx).boxMeasure) (hC : Integrable C (Domain.pipe Lx).boxMeasure)
    (hD : Integrable D (Domain.pipe Lx).boxMeasure) :
    ((∫ p, A p ∂(Domain.pipe Lx).boxMeasure + ∫ p, B p ∂(Domain.pipe Lx).boxMeasure : ℝ) : ℂ) +
      Complex.I * ((∫ p, C p ∂(Domain.pipe Lx).boxMeasure - ∫ p, D p ∂(Domain.pipe Lx).boxMeasure : ℝ) : ℂ) =
      ∫ q, (((A (cyl q) + B (cyl q) : ℝ) : ℂ) + Complex.I * ((C (cyl q) - D (cyl q) : ℝ) : ℂ)) ∂cylMeasure Lx := by
  have h1 : Integrable (fun p => ((A p + B p : ℝ) : ℂ)) (Domain.pipe Lx).boxMeasure := (hA.add hB).ofReal
  have h2 : Integrable (fun p => Complex.I * ((C p - D p : ℝ) : ℂ)) (Domain.pipe Lx).boxMeasure :=
    (hC.sub hD).ofReal.const_mul _
  rw [integral_cyl (g := fun p => ((A p + B p : ℝ) : ℂ) + Complex.I * ((C p - D p : ℝ) : ℂ))
    (h1.add h2).aestronglyMeasurable, integral_add h1 h2, integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal, integral_add hA hB, integral_sub hC hD]

theorem ae_cyl {Lx : ℝ} {p : Point → Prop} (h : ∀ᵐ x ∂(Domain.pipe Lx).boxMeasure, p x) :
    ∀ᵐ q ∂cylMeasure Lx, p (cyl q) :=
  (measurePreserving_cyl Lx).quasiMeasurePreserving.ae h

theorem ae_cyl_mem (Lx : ℝ) : ∀ᵐ q ∂cylMeasure Lx, q.1 ∈ Ioo (0 : ℝ) 1 := by
  unfold cylMeasure
  exact Measure.quasiMeasurePreserving_fst.ae ae_radial_mem

theorem memLp_component {Lx : ℝ} (f : L2Vec (.pipe Lx)) (i : Fin 3) :
    MemLp (fun p => f p i) 2 (Domain.pipe Lx).boxMeasure :=
  (Lp.memLp f).continuousLinearMap_comp (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)

theorem memLp_component_mat {Lx : ℝ} (f : L2Mat (.pipe Lx)) (ji : Fin 3 × Fin 3) :
    MemLp (fun p => f p ji) 2 (Domain.pipe Lx).boxMeasure :=
  (Lp.memLp f).continuousLinearMap_comp (EuclideanSpace.proj ji : Mat →L[ℝ] ℝ)

/-- The first product: `⟨w, v⟩` in `L²`. -/
theorem pairing_fst {Lx : ℝ} (w₁ w₂ v₁ v₂ : Pair (.pipe Lx)) :
    ((inner ℝ w₁.fst v₁.fst + inner ℝ w₂.fst v₂.fst : ℝ) : ℂ) +
      Complex.I * ((inner ℝ w₂.fst v₁.fst - inner ℝ w₁.fst v₂.fst : ℝ) : ℂ) =
      ∫ q, ∑ i, cylU (cplxU w₁.fst w₂.fst) i q * conj (cylU (cplxU v₁.fst v₂.fst) i q) ∂cylMeasure Lx := by
  simp only [L2.inner_def]
  rw [cplx_combine (L2.integrable_inner _ _) (L2.integrable_inner _ _) (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [cylU, rot_dot, inner_eq_sum, cplxU]
  exact cplx_sum _ _ _ _

/-- The second product: `⟨∇w, ∇v⟩` in `L²`. -/
theorem pairing_snd {Lx : ℝ} (w₁ w₂ v₁ v₂ : Pair (.pipe Lx)) :
    ((inner ℝ w₁.snd v₁.snd + inner ℝ w₂.snd v₂.snd : ℝ) : ℂ) +
      Complex.I * ((inner ℝ w₂.snd v₁.snd - inner ℝ w₁.snd v₂.snd : ℝ) : ℂ) =
      ∫ q, (∑ i, cylX (cplxG w₁.snd w₂.snd) i q * conj (cylX (cplxG v₁.snd v₂.snd) i q) +
        ∑ i, cylR (cplxG w₁.snd w₂.snd) i q * conj (cylR (cplxG v₁.snd v₂.snd) i q) +
        ∑ i, cylT (cplxG w₁.snd w₂.snd) i q * conj (cylT (cplxG v₁.snd v₂.snd) i q)) ∂cylMeasure Lx := by
  simp only [L2.inner_def]
  rw [cplx_combine (L2.integrable_inner _ _) (L2.integrable_inner _ _) (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [frame_dot, inner_eq_sum, cplxG]
  rw [← Fintype.sum_prod_type' (f := fun j i => ((w₁.snd (cyl q) (j, i) : ℂ) + Complex.I * w₂.snd (cyl q) (j, i)) *
    conj ((v₁.snd (cyl q) (j, i) : ℂ) + Complex.I * v₂.snd (cyl q) (j, i)))]
  exact cplx_sum _ _ _ _

theorem measurableSet_cell_pipe (Lx : ℝ) : MeasurableSet (Domain.pipe Lx).cell := by
  have h1 : MeasurableSet {p : Point | p.1 ∈ Ioo 0 Lx} := measurableSet_Ioo.preimage measurable_fst
  have h2 : MeasurableSet {p : Point | p.2.1 ^ 2 + p.2.2 ^ 2 < 1} := measurableSet_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

section Forms

variable {Lx : ℝ} {P : ℝ → ℝ} (hF : ShearFlow.Admissible ⟨.pipe Lx, P, 0⟩)

include hF

theorem profile_smooth : ContDiffOn ℝ ∞ P (Icc 0 1) := hF.smooth_pipe trivial

theorem integrable_base_mul {f g : Point → ℝ} (hf : MemLp f 2 (Domain.pipe Lx).boxMeasure)
    (hg : MemLp g 2 (Domain.pipe Lx).boxMeasure) :
    Integrable (fun p => ShearFlow.base ⟨.pipe Lx, P, 0⟩ p * (f p * g p)) (Domain.pipe Lx).boxMeasure ∧
      ∀ j, Integrable (fun p => partialD j (ShearFlow.base ⟨.pipe Lx, P, 0⟩) p * (f p * g p))
        (Domain.pipe Lx).boxMeasure := by
  obtain ⟨C, hC⟩ := ShearFlow.exists_base_bound _ hF
  obtain ⟨m1, m2⟩ := ShearFlow.measurable_base _ hF
  have hfg : Integrable (fun p => f p * g p) (Domain.pipe Lx).boxMeasure := hf.integrable_mul hg
  have hmem : ∀ᵐ p ∂(Domain.pipe Lx).boxMeasure, p ∈ (Domain.pipe Lx).cell :=
    ae_restrict_mem (measurableSet_cell_pipe Lx)
  refine ⟨hfg.bdd_mul (c := C) m1 ?_, fun j => hfg.bdd_mul (c := C) (m2 j) ?_⟩
  · filter_upwards [hmem] with p hp
    exact (hC p hp).1
  · filter_upwards [hmem] with p hp
    exact (hC p hp).2 j

/-- The production form in the rotating frame. -/
theorem pairing_production (w₁ w₂ v₁ v₂ : Pair (.pipe Lx)) :
    ((ShearFlow.productionPolar ⟨.pipe Lx, P, 0⟩ w₁.fst v₁.fst +
        ShearFlow.productionPolar ⟨.pipe Lx, P, 0⟩ w₂.fst v₂.fst : ℝ) : ℂ) +
      Complex.I * ((ShearFlow.productionPolar ⟨.pipe Lx, P, 0⟩ w₂.fst v₁.fst -
        ShearFlow.productionPolar ⟨.pipe Lx, P, 0⟩ w₁.fst v₂.fst : ℝ) : ℂ) =
      ∫ q, (slope P q.1 / 2 : ℝ) * (cylU (cplxU w₁.fst w₂.fst) 0 q * conj (cylU (cplxU v₁.fst v₂.fst) 1 q) +
        cylU (cplxU w₁.fst w₂.fst) 1 q * conj (cylU (cplxU v₁.fst v₂.fst) 0 q)) ∂cylMeasure Lx := by
  have hi : ∀ f g : L2Vec (.pipe Lx), Integrable (fun p => (f p 0 * ∑ j, g p j *
      partialD j (ShearFlow.base ⟨.pipe Lx, P, 0⟩) p + g p 0 * ∑ j, f p j *
      partialD j (ShearFlow.base ⟨.pipe Lx, P, 0⟩) p) / 2) (Domain.pipe Lx).boxMeasure := by
    intro f g
    have h1 := fun j => (integrable_base_mul hF (memLp_component f 0) (memLp_component g j)).2 j
    have h2 := fun j => (integrable_base_mul hF (memLp_component g 0) (memLp_component f j)).2 j
    refine (((integrable_finsetSum Finset.univ fun j _ => h1 j).add
      (integrable_finsetSum Finset.univ fun j _ => h2 j)).div_const 2).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, Fin.sum_univ_three]
    ring
  unfold ShearFlow.productionPolar
  rw [cplx_combine (hi _ _) (hi _ _) (hi _ _) (hi _ _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_cyl_mem Lx] with q hq
  obtain ⟨e0, e1, e2⟩ := partialD_base (Lx := Lx) (rr := 0) (profile_smooth hF) hq q.2.1 q.2.2
  simp only [Fin.sum_univ_three, e0, e1, e2, cylU, conj_rot, rot, cplxU, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The skew form in the rotating frame. -/
theorem pairing_skew (w₁ w₂ v₁ v₂ : Pair (.pipe Lx)) :
    ((ShearFlow.skewForm ⟨.pipe Lx, P, 0⟩ w₁ v₁ + ShearFlow.skewForm ⟨.pipe Lx, P, 0⟩ w₂ v₂ : ℝ) : ℂ) +
      Complex.I * ((ShearFlow.skewForm ⟨.pipe Lx, P, 0⟩ w₂ v₁ - ShearFlow.skewForm ⟨.pipe Lx, P, 0⟩ w₁ v₂ : ℝ) : ℂ) =
      ∫ q, (-(P (q.1 ^ 2) : ℂ) * ∑ i, cylX (cplxG w₁.snd w₂.snd) i q * conj (cylU (cplxU v₁.fst v₂.fst) i q) -
        (slope P q.1 / 2 : ℝ) * (cylU (cplxU w₁.fst w₂.fst) 1 q * conj (cylU (cplxU v₁.fst v₂.fst) 0 q) -
          cylU (cplxU w₁.fst w₂.fst) 0 q * conj (cylU (cplxU v₁.fst v₂.fst) 1 q))) ∂cylMeasure Lx := by
  have hi : ∀ w v : Pair (.pipe Lx), Integrable (fun p => -ShearFlow.base ⟨.pipe Lx, P, 0⟩ p *
      ∑ i, w.snd p (0, i) * v.fst p i
      - ((∑ j, w.fst p j * partialD j (ShearFlow.base ⟨.pipe Lx, P, 0⟩) p) * v.fst p 0
        - w.fst p 0 * ∑ j, v.fst p j * partialD j (ShearFlow.base ⟨.pipe Lx, P, 0⟩) p) / 2
      + 0 * (w.fst p 1 * v.fst p 0 - w.fst p 0 * v.fst p 1)) (Domain.pipe Lx).boxMeasure := by
    intro w v
    have h0 := fun i => (integrable_base_mul hF (memLp_component_mat w.snd (0, i)) (memLp_component v.fst i)).1
    have h1 := fun j => (integrable_base_mul hF (memLp_component w.fst j) (memLp_component v.fst 0)).2 j
    have h2 := fun j => (integrable_base_mul hF (memLp_component w.fst 0) (memLp_component v.fst j)).2 j
    refine (((integrable_finsetSum Finset.univ fun j _ => h0 j).neg).sub (((integrable_finsetSum Finset.univ
      fun j _ => h1 j).sub (integrable_finsetSum Finset.univ fun j _ => h2 j)).div_const 2)).congr
      (ae_of_all _ fun p => ?_)
    simp only [Pi.sub_apply, Pi.neg_apply, Fin.sum_univ_three]
    ring
  unfold ShearFlow.skewForm
  rw [cplx_combine (hi _ _) (hi _ _) (hi _ _) (hi _ _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_cyl_mem Lx] with q hq
  obtain ⟨e0, e1, e2⟩ := partialD_base (Lx := Lx) (rr := 0) (profile_smooth hF) hq q.2.1 q.2.2
  have e3 : ∑ i, cylX (cplxG w₁.snd w₂.snd) i q * conj (cylU (cplxU v₁.fst v₂.fst) i q) =
      ∑ i, cplxG w₁.snd w₂.snd (cyl q) 0 i * conj (cplxU v₁.fst v₂.fst (cyl q) i) := rot_dot _ _ _
  rw [e3]
  simp only [Fin.sum_univ_three, base_cyl, e0, e1, e2, cylU, conj_rot, rot, cplxU, cplxG, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

end Forms

end ShearStability.Pipe
