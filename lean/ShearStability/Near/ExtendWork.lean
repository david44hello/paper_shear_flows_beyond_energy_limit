-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Frame
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Extending estimates for averaged tests by density
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem extend_work {B : EnergySystem H V} (M : Split B)
    (add : ∀ φ ∈ B.test, ∀ ψ ∈ B.test, ∀ h, B.conv (φ + ψ) h = B.conv φ h + B.conv ψ h)
    (smul : ∀ φ ∈ B.test, ∀ c : ℝ, ∀ h, B.conv (c • φ) h = c * B.conv φ h)
    (hbound : ∃ C > (0 : ℝ), ∀ v ∈ B.test, ∀ φ ∈ B.test,
      |B.conv (M.J φ) (B.emb v)| ≤ C * ‖B.emb v‖ * ‖v‖ * ‖φ‖)
    (hcancel : ∀ v ∈ B.test, B.conv (M.J v) (B.emb v) = B.conv (M.J v) (B.emb (v - M.P v))) :
    ∃ F : V → V →L[ℝ] ℝ, (∀ φ, Continuous (fun v => F v φ)) ∧
      (∃ C > (0 : ℝ), ∀ v, ‖F v‖ ≤ C * ‖B.emb v‖ * ‖v‖) ∧
      (∀ v, ∀ φ ∈ B.test, F v φ = B.conv (M.J φ) (B.emb v)) ∧
      Controlled M (fun v => F v v) := by
  obtain ⟨C, hC, htest⟩ := hbound
  let K : V → ℝ := fun v => C * ‖B.emb v‖ * ‖v‖
  have hK : Continuous K :=
    ((continuous_const (y := C)).mul B.emb.continuous.norm).mul continuous_id.norm
  have hfull (v φ : V) (hφ : φ ∈ B.test) :
      |B.conv (M.J φ) (B.emb v)| ≤ K v * ‖φ‖ := by
    refine B.test_dense.induction
      (P := fun u => |B.conv (M.J φ) (B.emb u)| ≤ K u * ‖φ‖)
      (fun u hu => htest u hu φ hφ) ?_ v
    exact isClosed_le ((B.conv_continuous _ (M.jTest φ hφ)).comp B.emb.continuous).abs
      (hK.mul (continuous_const (y := ‖φ‖)))
  let L (v : V) : B.test →ₗ[ℝ] ℝ :=
    { toFun := fun φ => B.conv (M.J φ) (B.emb v)
      map_add' := by
        intro φ ψ
        change B.conv (M.J ((φ : V) + (ψ : V))) (B.emb v) =
          B.conv (M.J φ) (B.emb v) + B.conv (M.J ψ) (B.emb v)
        rw [map_add]
        exact add _ (M.jTest φ φ.property) _ (M.jTest ψ ψ.property) (B.emb v)
      map_smul' := by
        intro c φ
        change B.conv (M.J (c • (φ : V))) (B.emb v) =
          c * B.conv (M.J φ) (B.emb v)
        rw [map_smul]
        exact smul _ (M.jTest φ φ.property) c (B.emb v) }
  have hd : DenseRange B.test.subtype := B.test_dense.denseRange_val
  have hL (v : V) (φ : B.test) : ‖L v φ‖ ≤ K v * ‖B.test.subtype φ‖ := by
    rw [Real.norm_eq_abs]
    exact hfull v φ φ.property
  let F (v : V) : V →L[ℝ] ℝ := (L v).extendOfNorm B.test.subtype
  have hF (v : V) : ‖F v‖ ≤ K v := by
    have hnonneg : 0 ≤ K v := by
      unfold K
      positivity
    exact LinearMap.opNorm_extendOfNorm_le (f := L v) (e := B.test.subtype)
      hd hnonneg (hL v)
  have hEq (v φ : V) (hφ : φ ∈ B.test) :
      F v φ = B.conv (M.J φ) (B.emb v) :=
    LinearMap.extendOfNorm_eq (f := L v) (e := B.test.subtype)
      hd ⟨K v, hL v⟩ ⟨φ, hφ⟩
  have hcont (g : V → V) (hg : Continuous g) :
      Continuous (fun v => F v (g v)) := by
    refine Metric.continuous_iff'.2 ?_
    intro v ε hε
    let D (ψ u : V) := K u * dist (g u) ψ + dist (F u ψ) (F v (g v))
    have hnear : ∃ ψ ∈ B.test, D ψ v < ε := by
      have hDv : Continuous (fun ψ => D ψ v) :=
        ((continuous_const (y := K v)).mul
          ((continuous_const (y := g v)).dist continuous_id)).add
            ((F v).continuous.dist (continuous_const (y := F v (g v))))
      have hopen : IsOpen {ψ : V | D ψ v < ε} := isOpen_lt hDv continuous_const
      refine B.test_dense.exists_mem_open hopen ⟨g v, ?_⟩
      change D (g v) v < ε
      simpa [D] using hε
    obtain ⟨ψ, hψ, hs⟩ := hnear
    have hψc : Continuous (fun u => F u ψ) := by
      have heq : (fun u => F u ψ) = (fun u => B.conv (M.J ψ) (B.emb u)) :=
        funext fun u => hEq u ψ hψ
      rw [heq]
      exact (B.conv_continuous _ (M.jTest ψ hψ)).comp B.emb.continuous
    have hD : Continuous (D ψ) :=
      (hK.mul (hg.dist (continuous_const (y := ψ)))).add
        (hψc.dist (continuous_const (y := F v (g v))))
    have he : ∀ᶠ u in 𝓝 v, D ψ u < ε :=
      (hD.tendsto v).eventually (gt_mem_nhds hs)
    refine he.mono fun u hu => ?_
    have hdist : dist (F u (g u)) (F u ψ) ≤ K u * dist (g u) ψ :=
      ((F u).dist_le_opNorm (g u) ψ).trans
        (mul_le_mul_of_nonneg_right (hF u) dist_nonneg)
    calc
      dist (F u (g u)) (F v (g v)) ≤
          dist (F u (g u)) (F u ψ) + dist (F u ψ) (F v (g v)) :=
        dist_triangle _ _ _
      _ ≤ D ψ u := by
        unfold D
        exact add_le_add hdist le_rfl
      _ < ε := hu
  refine ⟨F, fun φ => hcont (fun _ => φ) continuous_const, ⟨C, hC, hF⟩, hEq, ?_⟩
  refine ⟨C, hC, ?_⟩
  intro v
  refine B.test_dense.induction
    (P := fun u => |F u u| ≤ K (u - M.P u) * ‖u‖) ?_ ?_ v
  · intro u hu
    rw [hEq u u hu, hcancel u hu]
    exact hfull (u - M.P u) u hu
  · exact isClosed_le (hcont id continuous_id).abs
      ((hK.comp (continuous_id.sub M.P.continuous)).mul continuous_id.norm)

end ShearStability.Near

end
