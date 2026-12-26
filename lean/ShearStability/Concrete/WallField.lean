-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Defs.All
public import ShearStability.Concrete.BoxInequality

/-!
# Fields that vanish near the walls

Continuously differentiable fields that vanish near the walls form a linear space. An inequality that is closed under limits
and holds for them holds on `V`.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- A continuously differentiable field that vanishes near the walls. -/
structure WallField (D : Domain) (φ : Point → Vec) : Prop where
  smooth : ContDiff ℝ 1 φ
  zero_near_walls : ∃ ρ < 1, ∀ p, ρ ≤ D.height p → φ p = 0

theorem IsTestField.wallField {D : Domain} {φ : Point → Vec} (h : IsTestField D φ) : WallField D φ :=
  ⟨h.smooth.of_le (by exact_mod_cast le_top), h.zero_near_walls⟩

theorem WallField.zero (D : Domain) : WallField D 0 := ⟨contDiff_const, 0, one_pos, fun _ _ => rfl⟩

theorem WallField.add {D : Domain} {φ ψ : Point → Vec} (hφ : WallField D φ) (hψ : WallField D ψ) :
    WallField D (φ + ψ) := by
  obtain ⟨ρ, hρ, h₁⟩ := hφ.zero_near_walls
  obtain ⟨σ, hσ, h₂⟩ := hψ.zero_near_walls
  refine ⟨hφ.smooth.add hψ.smooth, max ρ σ, max_lt hρ hσ, fun p hp => ?_⟩
  rw [Pi.add_apply, h₁ p ((le_max_left _ _).trans hp), h₂ p ((le_max_right _ _).trans hp), add_zero]

theorem WallField.smul {D : Domain} {φ : Point → Vec} (hφ : WallField D φ) (c : ℝ) : WallField D (c • φ) := by
  obtain ⟨ρ, hρ, h₁⟩ := hφ.zero_near_walls
  exact ⟨hφ.smooth.const_smul c, ρ, hρ, fun p hp => by rw [Pi.smul_apply, h₁ p hp, smul_zero]⟩

/-! ## The gradient -/

theorem gradient_apply_of_contDiff {φ : Point → Vec} (hφ : ContDiff ℝ 1 φ) (p : Point) (j i : Fin 3) :
    gradient φ p (j, i) = fderiv ℝ φ p (axis j) i := by
  have h := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp p
    (hφ.differentiable one_ne_zero p).hasFDerivAt
  change fderiv ℝ (fun x => φ x i) p (axis j) = _
  exact DFunLike.congr_fun h.fderiv (axis j)

theorem gradient_zero_of_contDiff : gradient 0 = 0 := by
  funext p
  ext ji
  rw [gradient_apply_of_contDiff (show ContDiff ℝ 1 (0 : Point → Vec) from contDiff_const)]
  simp

theorem gradient_add_of_contDiff {φ ψ : Point → Vec} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) :
    gradient (φ + ψ) = gradient φ + gradient ψ := by
  funext p
  ext ji
  rw [gradient_apply_of_contDiff (show ContDiff ℝ 1 (φ + ψ) from hφ.add hψ), fderiv_add (hφ.differentiable one_ne_zero p) (hψ.differentiable one_ne_zero p),
    Pi.add_apply, PiLp.add_apply, gradient_apply_of_contDiff hφ, gradient_apply_of_contDiff hψ]
  rfl

theorem gradient_smul_of_contDiff {φ : Point → Vec} (hφ : ContDiff ℝ 1 φ) (c : ℝ) : gradient (c • φ) = c • gradient φ := by
  funext p
  ext ji
  rw [gradient_apply_of_contDiff (show ContDiff ℝ 1 (c • φ) from hφ.const_smul c), fderiv_const_smul (hφ.differentiable one_ne_zero p), Pi.smul_apply,
    PiLp.smul_apply, gradient_apply_of_contDiff hφ]
  rfl

theorem enorm_fderiv_axis_le {φ : Point → Vec} (hφ : ContDiff ℝ 1 φ) (p : Point) (j : Fin 3) :
    ‖fderiv ℝ φ p (axis j)‖ₑ ≤ ‖gradient φ p‖ₑ := by
  rw [enorm_le_iff_norm_le, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [gradient_apply_of_contDiff hφ]
  exact Finset.single_le_sum (f := fun k => ∑ i, fderiv ℝ φ p (axis k) i ^ 2)
    (fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ j)

theorem continuous_gradient_of_contDiff {φ : Point → Vec} (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) := by
  have hcont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have heq : gradient φ = fun p => WithLp.toLp 2 fun ji : Fin 3 × Fin 3 => fderiv ℝ φ p (axis ji.1) ji.2 := by
    funext p
    ext ji
    exact gradient_apply_of_contDiff hφ p ji.1 ji.2
  rw [heq]
  fun_prop

/-- The squared length of the gradient bounds the squares of the partial derivatives. -/
theorem derivBound_gradient {φ : Point → Vec} (hφ : ContDiff ℝ 1 φ) :
    DerivBound φ fun p => ‖gradient φ p‖ₑ ^ 2 := by
  have hdiff : ∀ p, HasFDerivAt φ (fderiv ℝ φ p) p := fun p => (hφ.differentiable one_ne_zero p).hasFDerivAt
  refine ⟨hφ, ((continuous_gradient_of_contDiff hφ).enorm.measurable.pow_const 2), fun x y z => ?_, fun x y z => ?_,
    fun x y z => ?_⟩
  · have hline : HasDerivAt (fun s : ℝ => ((s, y, z) : Point)) (axis 0) x :=
      (hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x z))
    have h := ((hdiff (x, y, z)).comp_hasDerivAt x hline).deriv
    change deriv (fun s => φ (s, y, z)) x = _ at h
    rw [h]
    gcongr
    exact enorm_fderiv_axis_le hφ _ 0
  · have hline : HasDerivAt (fun s : ℝ => ((x, s, z) : Point)) (axis 1) y :=
      (hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y z))
    have h := ((hdiff (x, y, z)).comp_hasDerivAt y hline).deriv
    change deriv (fun s => φ (x, s, z)) y = _ at h
    rw [h]
    gcongr
    exact enorm_fderiv_axis_le hφ _ 1
  · have hline : HasDerivAt (fun s : ℝ => ((x, y, s) : Point)) (axis 2) z :=
      (hasDerivAt_const z x).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))
    have h := ((hdiff (x, y, z)).comp_hasDerivAt z hline).deriv
    change deriv (fun s => φ (x, y, s)) z = _ at h
    rw [h]
    gcongr
    exact enorm_fderiv_axis_le hφ _ 2

/-! ## Values outside the flow region -/

theorem Domain.continuous_height_of_domain (D : Domain) : Continuous D.height := by
  cases D <;> unfold Domain.height <;> fun_prop

theorem WallField.eq_zero {D : Domain} {φ : Point → Vec} (hφ : WallField D φ) {p : Point} (hp : 1 ≤ D.height p) :
    φ p = 0 := by
  obtain ⟨ρ, hρ, h⟩ := hφ.zero_near_walls
  exact h p (hρ.le.trans hp)

theorem WallField.gradient_eq_zero {D : Domain} {φ : Point → Vec} (hφ : WallField D φ) {p : Point}
    (hp : 1 ≤ D.height p) : gradient φ p = 0 := by
  obtain ⟨ρ, hρ, h⟩ := hφ.zero_near_walls
  have hev : φ =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [D.continuous_height_of_domain.continuousAt.eventually_const_lt (hρ.trans_le hp)] with q hq
    exact h q hq.le
  ext ji
  rw [gradient_apply_of_contDiff hφ.smooth, hev.fderiv_eq]
  simp

/-- Every periodic domain lies in a box, and the points of the box outside the domain are behind the wall. -/
theorem Domain.exists_outer_box (D : Domain) (hD : D.PosPeriods) (hper : D.IsPeriodic) :
    ∃ L a b : ℝ, 0 < L ∧ a < b ∧ D.cell ⊆ Ioc 0 L ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc a b ∧
      (∀ᵐ p : Point, p ∈ Ioc 0 L ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc a b → p ∉ D.cell → 1 ≤ D.height p) ∧
      ∀ x z, 1 ≤ D.height (x, -1, z) := by
  have hne : ∀ c : ℝ, ∀ᵐ x : ℝ, x ≠ c := fun c => by simp [ae_iff]
  have hfst : ∀ c : ℝ, ∀ᵐ p : Point, p.1 ≠ c := fun c => Measure.quasiMeasurePreserving_fst.ae (hne c)
  have hsnd : ∀ c : ℝ, ∀ᵐ p : Point, p.2.2 ≠ c := fun c =>
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (hne c))
  cases D with
  | channel Lx Lz =>
    refine ⟨Lx, 0, Lz, hD.1, hD.2, ?_, ?_, fun x z => by simp [Domain.height]⟩
    · rintro p ⟨h₁, h₂, h₃⟩
      exact ⟨Ioo_subset_Ioc_self h₁, Ioo_subset_Ioc_self (abs_lt.1 h₂), Ioo_subset_Ioc_self h₃⟩
    · filter_upwards [hfst Lx, hsnd Lz] with p hp₁ hp₃ hp hcell
      by_contra hlt
      exact hcell ⟨⟨hp.1.1, lt_of_le_of_ne hp.1.2 hp₁⟩, not_le.1 hlt,
        ⟨hp.2.2.1, lt_of_le_of_ne hp.2.2.2 hp₃⟩⟩
  | pipe Lx =>
    refine ⟨Lx, -1, 1, hD, by norm_num, ?_, ?_, fun x z => ?_⟩
    · rintro p ⟨h₁, h₂⟩
      refine ⟨Ioo_subset_Ioc_self h₁, Ioo_subset_Ioc_self (abs_lt.1 ?_), Ioo_subset_Ioc_self (abs_lt.1 ?_)⟩
      · exact (sq_lt_one_iff_abs_lt_one _).1 (by nlinarith [sq_nonneg p.2.2])
      · exact (sq_lt_one_iff_abs_lt_one _).1 (by nlinarith [sq_nonneg p.2.1])
    · filter_upwards [hfst Lx] with p hp₁ hp hcell
      by_contra hlt
      refine hcell ⟨⟨hp.1.1, lt_of_le_of_ne hp.1.2 hp₁⟩, ?_⟩
      have h := (Real.sqrt_lt' one_pos).1 (not_le.1 hlt)
      simpa using h
    · change 1 ≤ √((-1) ^ 2 + z ^ 2)
      rw [Real.one_le_sqrt]
      nlinarith [sq_nonneg z]
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

/-! ## From fields to `V` -/

theorem exists_wallField_of_mem_span {D : Domain} {w : Pair D}
    (hw : w ∈ Submodule.span ℝ {w : Pair D | ∃ φ, IsTestField D φ ∧ w.fst =ᵐ[D.boxMeasure] φ ∧
      w.snd =ᵐ[D.boxMeasure] gradient φ}) :
    ∃ φ, WallField D φ ∧ w.fst =ᵐ[D.boxMeasure] φ ∧ w.snd =ᵐ[D.boxMeasure] gradient φ := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨φ, h, h₁, h₂⟩ := hw
    exact ⟨φ, h.wallField, h₁, h₂⟩
  | zero =>
    refine ⟨0, WallField.zero D, Lp.coeFn_zero _ _ _, ?_⟩
    rw [gradient_zero_of_contDiff]
    exact Lp.coeFn_zero _ _ _
  | add v w _ _ hv hw =>
    obtain ⟨φ, h, h₁, h₂⟩ := hv
    obtain ⟨ψ, k, k₁, k₂⟩ := hw
    refine ⟨φ + ψ, h.add k, (Lp.coeFn_add _ _).trans (h₁.add k₁), ?_⟩
    rw [gradient_add_of_contDiff h.smooth k.smooth]
    exact (Lp.coeFn_add _ _).trans (h₂.add k₂)
  | smul c w _ hw =>
    obtain ⟨φ, h, h₁, h₂⟩ := hw
    refine ⟨c • φ, h.smul c, (Lp.coeFn_smul _ _).trans (h₁.const_smul c), ?_⟩
    rw [gradient_smul_of_contDiff h.smooth]
    exact (Lp.coeFn_smul _ _).trans (h₂.const_smul c)

/-- A closed property of all continuously differentiable fields that vanish near the walls holds on `V`. -/
theorem spaceV_induction {D : Domain} {P : Pair D → Prop} (hclosed : IsClosed {w | P w})
    (h : ∀ w φ, WallField D φ → w.fst =ᵐ[D.boxMeasure] φ → w.snd =ᵐ[D.boxMeasure] gradient φ → P w) {w : Pair D}
    (hw : w ∈ spaceV D) : P w := by
  refine closure_minimal (fun v hv => ?_) hclosed hw
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_wallField_of_mem_span hv
  exact h v φ hφ h₁ h₂

end ShearStability
