-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.PipeSmooth
public import ShearStability.Concrete.Forms
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Test fields of the pipe, and the approximation of `V` by them
-/

@[expose] public section

namespace ShearStability.Pipe

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Real

/-! ## Test fields form a linear space -/

theorem contDiff_component {D : Domain} {φ : Point → Vec} (h : IsTestField D φ) (i : Fin 3) :
    ContDiff ℝ ∞ fun p => φ p i := (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := i)).comp h.smooth

theorem gradient_apply (φ : Point → Vec) (p : Point) (j i : Fin 3) :
    gradient φ p (j, i) = partialD j (fun x => φ x i) p := rfl

theorem divergence_eq (φ : Point → Vec) (p : Point) : divergence φ p = ∑ j, gradient φ p (j, j) := rfl

theorem gradient_add {φ ψ : Point → Vec} (hφ : ∀ i, ContDiff ℝ ∞ fun p => φ p i)
    (hψ : ∀ i, ContDiff ℝ ∞ fun p => ψ p i) : gradient (fun p => φ p + ψ p) = fun p => gradient φ p + gradient ψ p := by
  funext p
  ext ⟨j, i⟩
  rw [PiLp.add_apply, gradient_apply, gradient_apply, gradient_apply]
  unfold partialD
  have h1 := ((hφ i).differentiable (by simp)).differentiableAt (x := p)
  have h2 := ((hψ i).differentiable (by simp)).differentiableAt (x := p)
  have h3 : (fun x => (φ x + ψ x) i) = fun x => φ x i + ψ x i := rfl
  rw [h3, fderiv_fun_add h1 h2]
  rfl

theorem gradient_smul (c : ℝ) {φ : Point → Vec} (hφ : ∀ i, ContDiff ℝ ∞ fun p => φ p i) :
    gradient (fun p => c • φ p) = fun p => c • gradient φ p := by
  funext p
  ext ⟨j, i⟩
  rw [PiLp.smul_apply, gradient_apply, gradient_apply]
  unfold partialD
  have h1 := ((hφ i).differentiable (by simp)).differentiableAt (x := p)
  have h3 : (fun x => (c • φ x) i) = fun x => c • φ x i := rfl
  rw [h3, fderiv_fun_const_smul h1]
  rfl

theorem gradient_zero : gradient (fun _ => 0) = fun _ => 0 := by
  funext p
  ext ⟨j, i⟩
  rw [gradient_apply]
  unfold partialD
  have h3 : (fun x : Point => (0 : Vec) i) = fun _ => 0 := rfl
  rw [h3, fderiv_fun_const]
  rfl

theorem isTestField_zero (Lx : ℝ) : IsTestField (.pipe Lx) fun _ => 0 where
  smooth := contDiff_const
  repeats := fun _ => rfl
  divergence_eq_zero p := by rw [divergence_eq, gradient_zero]; simp
  zero_near_walls := ⟨0, by norm_num, fun _ _ => rfl⟩

theorem isTestField_add {Lx : ℝ} {φ ψ : Point → Vec} (hφ : IsTestField (.pipe Lx) φ) (hψ : IsTestField (.pipe Lx) ψ) :
    IsTestField (.pipe Lx) fun p => φ p + ψ p where
  smooth := hφ.smooth.add hψ.smooth
  repeats := fun p => by
    have h1 := hφ.repeats p
    have h2 := hψ.repeats p
    simp only [h1, h2]
  divergence_eq_zero p := by
    have h1 := hφ.divergence_eq_zero p
    have h2 := hψ.divergence_eq_zero p
    rw [divergence_eq] at h1 h2 ⊢
    rw [gradient_add (contDiff_component hφ) (contDiff_component hψ)]
    simp only [PiLp.add_apply, Finset.sum_add_distrib, h1, h2, add_zero]
  zero_near_walls := by
    obtain ⟨ρ₁, h₁, k₁⟩ := hφ.zero_near_walls
    obtain ⟨ρ₂, h₂, k₂⟩ := hψ.zero_near_walls
    exact ⟨max ρ₁ ρ₂, max_lt h₁ h₂, fun p hp => by
      rw [k₁ p ((le_max_left _ _).trans hp), k₂ p ((le_max_right _ _).trans hp), add_zero]⟩

theorem isTestField_smul {Lx : ℝ} (c : ℝ) {φ : Point → Vec} (hφ : IsTestField (.pipe Lx) φ) :
    IsTestField (.pipe Lx) fun p => c • φ p where
  smooth := hφ.smooth.const_smul c
  repeats := fun p => by
    have h1 := hφ.repeats p
    simp only [h1]
  divergence_eq_zero p := by
    have h1 := hφ.divergence_eq_zero p
    rw [divergence_eq] at h1 ⊢
    rw [gradient_smul c (contDiff_component hφ)]
    simp only [PiLp.smul_apply, ← Finset.smul_sum, h1, smul_zero]
  zero_near_walls := by
    obtain ⟨ρ₁, h₁, k₁⟩ := hφ.zero_near_walls
    exact ⟨ρ₁, h₁, fun p hp => by rw [k₁ p hp, smul_zero]⟩

/-- Every element of `V` is the limit of a sequence of test fields. -/
theorem exists_seq_test {Lx : ℝ} {w : Pair (.pipe Lx)} (hw : w ∈ spaceV (.pipe Lx)) :
    ∃ (φ : ℕ → Point → Vec) (v : ℕ → Pair (.pipe Lx)), (∀ k, IsTestField (.pipe Lx) (φ k)) ∧
      (∀ k, (v k).fst =ᵐ[(Domain.pipe Lx).boxMeasure] φ k) ∧
      (∀ k, (v k).snd =ᵐ[(Domain.pipe Lx).boxMeasure] gradient (φ k)) ∧ Tendsto v atTop (𝓝 w) := by
  have h1 : w ∈ closure (Submodule.span ℝ {w : Pair (.pipe Lx) | ∃ φ, IsTestField (.pipe Lx) φ ∧
      w.fst =ᵐ[(Domain.pipe Lx).boxMeasure] φ ∧ w.snd =ᵐ[(Domain.pipe Lx).boxMeasure] gradient φ} : Set _) := hw
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 h1
  have h2 : ∀ v' ∈ Submodule.span ℝ {w : Pair (.pipe Lx) | ∃ φ, IsTestField (.pipe Lx) φ ∧
      w.fst =ᵐ[(Domain.pipe Lx).boxMeasure] φ ∧ w.snd =ᵐ[(Domain.pipe Lx).boxMeasure] gradient φ},
      ∃ φ, IsTestField (.pipe Lx) φ ∧ v'.fst =ᵐ[(Domain.pipe Lx).boxMeasure] φ ∧
        v'.snd =ᵐ[(Domain.pipe Lx).boxMeasure] gradient φ := by
    intro v' hv'
    induction hv' using Submodule.span_induction with
    | mem x hx => exact hx
    | zero =>
      refine ⟨_, isTestField_zero Lx, ?_, ?_⟩
      · exact Lp.coeFn_zero _ _ _
      · rw [gradient_zero]; exact Lp.coeFn_zero _ _ _
    | add x y _ _ hx hy =>
      obtain ⟨φ, hφ, a1, a2⟩ := hx
      obtain ⟨ψ, hψ, b1, b2⟩ := hy
      refine ⟨_, isTestField_add hφ hψ, ?_, ?_⟩
      · exact (Lp.coeFn_add x.fst y.fst).trans (a1.add b1)
      · rw [gradient_add (contDiff_component hφ) (contDiff_component hψ)]
        exact (Lp.coeFn_add x.snd y.snd).trans (a2.add b2)
    | smul c x _ hx =>
      obtain ⟨φ, hφ, a1, a2⟩ := hx
      refine ⟨_, isTestField_smul c hφ, ?_, ?_⟩
      · exact (Lp.coeFn_smul c x.fst).trans (a1.const_smul c)
      · rw [gradient_smul c (contDiff_component hφ)]
        exact (Lp.coeFn_smul c x.snd).trans (a2.const_smul c)
  choose φ hφ a1 a2 using fun k => h2 (v k) (hv k)
  exact ⟨φ, v, hφ, a1, a2, hlim⟩

/-! ## Test fields in cylindrical coordinates -/

theorem hasDerivAt_curve {ψ : Point → ℝ} {c : ℝ → Point} {t x' y' z' : ℝ} (hψ : DifferentiableAt ℝ ψ (c t))
    (hc : HasDerivAt c (x', y', z') t) : HasDerivAt (fun s => ψ (c s))
      (x' * partialD 0 ψ (c t) + y' * partialD 1 ψ (c t) + z' * partialD 2 ψ (c t)) t := by
  have h1 := hψ.hasFDerivAt.comp_hasDerivAt t hc
  refine h1.congr_deriv ?_
  have h2 : ((x', y', z') : Point) = x' • axis 0 + y' • axis 1 + z' • axis 2 := by
    simp [axis]
  rw [h2]
  simp only [map_add, map_smul, smul_eq_mul, partialD]

theorem hasDerivAt_cyl_x (r x ϑ : ℝ) : HasDerivAt (fun t => cyl (r, t, ϑ)) (1, 0, 0) x :=
  (hasDerivAt_id x).prodMk ((hasDerivAt_const x (r * Real.cos ϑ)).prodMk (hasDerivAt_const x (r * Real.sin ϑ)))

theorem hasDerivAt_cyl_r (r x ϑ : ℝ) : HasDerivAt (fun t => cyl (t, x, ϑ)) (0, Real.cos ϑ, Real.sin ϑ) r := by
  refine (hasDerivAt_const r x).prodMk (HasDerivAt.prodMk ?_ ?_)
  · simpa using (hasDerivAt_id r).mul_const (Real.cos ϑ)
  · simpa using (hasDerivAt_id r).mul_const (Real.sin ϑ)

theorem hasDerivAt_cyl_ϑ (r x ϑ : ℝ) :
    HasDerivAt (fun t => cyl (r, x, t)) (0, r * -Real.sin ϑ, r * Real.cos ϑ) ϑ :=
  (hasDerivAt_const ϑ x).prodMk (((Real.hasDerivAt_cos ϑ).const_mul r).prodMk ((Real.hasDerivAt_sin ϑ).const_mul r))

theorem height_cyl (Lx : ℝ) (q : ℝ × ℝ × ℝ) : (Domain.pipe Lx).height (cyl q) = |q.1| := by
  have h2 : (q.1 * Real.cos q.2.2) ^ 2 + (q.1 * Real.sin q.2.2) ^ 2 = q.1 ^ 2 := by
    linear_combination q.1 ^ 2 * Real.sin_sq_add_cos_sq q.2.2
  simp only [Domain.height, cyl]
  rw [h2, Real.sqrt_sq_eq_abs]

/-- The complex field `f₁ + i f₂`. -/
noncomputable def cplxU (f₁ f₂ : Point → Vec) (p : Point) (i : Fin 3) : ℂ := (f₁ p i : ℂ) + Complex.I * (f₂ p i : ℂ)

/-- The complex gradient `G₁ + i G₂`. -/
noncomputable def cplxG (G₁ G₂ : Point → Mat) (p : Point) (j i : Fin 3) : ℂ :=
  (G₁ p (j, i) : ℂ) + Complex.I * (G₂ p (j, i) : ℂ)

theorem hasDerivAt_cplx {f₁ f₂ : ℝ → ℝ} {f₁' f₂' t : ℝ} {D : ℂ} (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t)
    (hD : (f₁' : ℂ) + Complex.I * f₂' = D) : HasDerivAt (fun s => (f₁ s : ℂ) + Complex.I * (f₂ s : ℂ)) D t := by
  have a1 := h₁.ofReal_comp
  have a2 := h₂.ofReal_comp.const_mul Complex.I
  exact (a1.fun_add a2).congr_deriv hD

section Derivatives

variable {φ₁ φ₂ : Point → Vec} (d₁ : ∀ i p, DifferentiableAt ℝ (fun x => φ₁ x i) p)
  (d₂ : ∀ i p, DifferentiableAt ℝ (fun x => φ₂ x i) p)

include d₁ d₂

theorem hasDerivAt_cplxU_x (r x ϑ : ℝ) (i : Fin 3) : HasDerivAt (fun t => cplxU φ₁ φ₂ (cyl (r, t, ϑ)) i)
    (cplxG (gradient φ₁) (gradient φ₂) (cyl (r, x, ϑ)) 0 i) x := by
  have a1 := hasDerivAt_curve (ψ := fun x => φ₁ x i) (d₁ i _) (hasDerivAt_cyl_x r x ϑ)
  have a2 := hasDerivAt_curve (ψ := fun x => φ₂ x i) (d₂ i _) (hasDerivAt_cyl_x r x ϑ)
  simp only [cplxU]
  refine hasDerivAt_cplx a1 a2 ?_
  simp only [cplxG, gradient_apply]
  push_cast
  ring

theorem hasDerivAt_cplxU_r (r x ϑ : ℝ) (i : Fin 3) : HasDerivAt (fun t => cplxU φ₁ φ₂ (cyl (t, x, ϑ)) i)
    (Real.cos ϑ * cplxG (gradient φ₁) (gradient φ₂) (cyl (r, x, ϑ)) 1 i +
      Real.sin ϑ * cplxG (gradient φ₁) (gradient φ₂) (cyl (r, x, ϑ)) 2 i) r := by
  have a1 := hasDerivAt_curve (ψ := fun x => φ₁ x i) (d₁ i _) (hasDerivAt_cyl_r r x ϑ)
  have a2 := hasDerivAt_curve (ψ := fun x => φ₂ x i) (d₂ i _) (hasDerivAt_cyl_r r x ϑ)
  simp only [cplxU]
  refine hasDerivAt_cplx a1 a2 ?_
  simp only [cplxG, gradient_apply]
  push_cast
  ring

theorem hasDerivAt_cplxU_ϑ (r x ϑ : ℝ) (i : Fin 3) : HasDerivAt (fun t => cplxU φ₁ φ₂ (cyl (r, x, t)) i)
    (r * (-Real.sin ϑ * cplxG (gradient φ₁) (gradient φ₂) (cyl (r, x, ϑ)) 1 i +
      Real.cos ϑ * cplxG (gradient φ₁) (gradient φ₂) (cyl (r, x, ϑ)) 2 i)) ϑ := by
  have a1 := hasDerivAt_curve (ψ := fun x => φ₁ x i) (d₁ i _) (hasDerivAt_cyl_ϑ r x ϑ)
  have a2 := hasDerivAt_curve (ψ := fun x => φ₂ x i) (d₂ i _) (hasDerivAt_cyl_ϑ r x ϑ)
  simp only [cplxU]
  refine hasDerivAt_cplx a1 a2 ?_
  simp only [cplxG, gradient_apply]
  push_cast
  ring

end Derivatives

theorem isSmoothPair_of_test {Lx : ℝ} {φ₁ φ₂ : Point → Vec} (h₁ : IsTestField (.pipe Lx) φ₁)
    (h₂ : IsTestField (.pipe Lx) φ₂) : IsSmoothPair Lx (cplxU φ₁ φ₂) (cplxG (gradient φ₁) (gradient φ₂)) := by
  have d₁ : ∀ i p, DifferentiableAt ℝ (fun x => φ₁ x i) p := fun i p =>
    ((contDiff_component h₁ i).differentiable (by simp)).differentiableAt
  have d₂ : ∀ i p, DifferentiableAt ℝ (fun x => φ₂ x i) p := fun i p =>
    ((contDiff_component h₂ i).differentiable (by simp)).differentiableAt
  have cg : ∀ φ : Point → Vec, IsTestField (.pipe Lx) φ → ∀ j i, Continuous fun p => gradient φ p (j, i) := by
    intro φ hφ j i
    have := (contDiff_component hφ i).continuous_fderiv (by simp)
    exact this.clm_apply continuous_const
  refine ⟨fun i => ?_, fun j i => ?_, fun r x ϑ i => ?_, fun r x ϑ i => ?_, fun r x ϑ i => ?_, fun p i => ?_,
    fun p => ?_, ?_⟩
  · have c1 := (contDiff_component h₁ i).continuous
    have c2 := (contDiff_component h₂ i).continuous
    exact (Complex.continuous_ofReal.comp c1).add (continuous_const.mul (Complex.continuous_ofReal.comp c2))
  · have c1 := cg φ₁ h₁ j i
    have c2 := cg φ₂ h₂ j i
    exact (Complex.continuous_ofReal.comp c1).add (continuous_const.mul (Complex.continuous_ofReal.comp c2))
  · exact hasDerivAt_cplxU_x d₁ d₂ r x ϑ i
  · exact hasDerivAt_cplxU_r d₁ d₂ r x ϑ i
  · exact hasDerivAt_cplxU_ϑ d₁ d₂ r x ϑ i
  · have b1 := h₁.repeats p
    have b2 := h₂.repeats p
    simp only [cplxU, b1, b2]
  · have b1 := h₁.divergence_eq_zero p
    have b2 := h₂.divergence_eq_zero p
    rw [divergence_eq] at b1 b2
    simp only [cplxG, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, b1, b2]
    simp
  · obtain ⟨ρ₁, k₁, z₁⟩ := h₁.zero_near_walls
    obtain ⟨ρ₂, k₂, z₂⟩ := h₂.zero_near_walls
    refine ⟨max ρ₁ ρ₂, max_lt k₁ k₂, fun r x ϑ i hr => ?_⟩
    have hh := height_cyl Lx (r, x, ϑ)
    have hr' := hr.trans (le_abs_self r)
    simp only [cplxU]
    rw [z₁ _ (by rw [hh]; exact (le_max_left _ _).trans hr'), z₂ _ (by rw [hh]; exact (le_max_right _ _).trans hr')]
    simp

end ShearStability.Pipe
