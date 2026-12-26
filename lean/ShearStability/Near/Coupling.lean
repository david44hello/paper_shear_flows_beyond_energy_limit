-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Identify
public import ShearStability.Near.GradientGap

/-!
# Couette production and rotation on mean fields
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {X Z : ℝ}

private def velocityCoord (X Z : ℝ) (i : Fin 3) :
    Grad X Z →L[ℝ] Lp ℝ 2 (D X Z).boxMeasure :=
  ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).compLpL 2 (D X Z).boxMeasure).comp
    (couette X Z 0).fstV

private theorem velocityCoord_ae (i : Fin 3) (v : Grad X Z) :
    velocityCoord X Z i v =ᵐ[(D X Z).boxMeasure] fun p => v.val.fst p i :=
  (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).coeFn_compLpL v.val.fst

/-- The pairing of the wall-normal velocity with the streamwise velocity. -/
private def couplingForm (X Z : ℝ) : Grad X Z →L[ℝ] Grad X Z →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (velocityCoord X Z 1) (velocityCoord X Z 0)

private theorem couplingForm_apply (v w : Grad X Z) :
    couplingForm X Z v w = ∫ p, v.val.fst p 1 * w.val.fst p 0 ∂(D X Z).boxMeasure := by
  change inner ℝ (velocityCoord X Z 1 v) (velocityCoord X Z 0 w) = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [velocityCoord_ae 1 v, velocityCoord_ae 0 w] with p hp hq
  rw [hp, hq, Real.inner_apply]

private theorem couplingForm_rep {v w : Grad X Z} {f g : Point → Vec}
    (hv : Rep v f) (hw : Rep w g) :
    couplingForm X Z v w = ∫ p, f p 1 * g p 0 ∂(D X Z).boxMeasure := by
  rw [couplingForm_apply]
  refine integral_congr_ae ?_
  filter_upwards [hv.2.1, hw.2.1] with p hp hq
  rw [hp, hq]

private theorem bilinear_from_tests
    (B C : Grad X Z →L[ℝ] Grad X Z →L[ℝ] ℝ)
    (h : ∀ (v w : Grad X Z) (f g : Point → Vec), Rep v f → Rep w g → B v w = C v w)
    (v w : Grad X Z) : B v w = C v w := by
  have hd : Dense (testV (D X Z) : Set (Grad X Z)) := dense_testV (D X Z)
  refine eqOn_closure₂' (f := fun x y => B x y) (g := fun x y => C x y) ?_
    (fun x => (B x).continuous) (fun y => (B.flip y).continuous)
    (fun x => (C x).continuous) (fun y => (C.flip y).continuous)
    v (hd v) w (hd w)
  intro x hx y hy
  change ∃ f, Rep x f at hx
  change ∃ g, Rep y g at hy
  obtain ⟨f, hf⟩ := hx
  obtain ⟨g, hg⟩ := hy
  exact h x y f g hf hg

private theorem couplingForm_mean (hX : 0 < X) (A : Average X Z) (v w : Grad X Z) :
    couplingForm X Z (A.P v) w = couplingForm X Z v (A.P w) := by
  let I := ContinuousLinearMap.id ℝ (Grad X Z)
  refine bilinear_from_tests ((couplingForm X Z).bilinearComp A.P I)
    ((couplingForm X Z).bilinearComp I A.P) ?_ v w
  intro x y f g hx hy
  change couplingForm X Z (A.P x) y = couplingForm X Z x (A.P y)
  rw [couplingForm_rep (A.mean hx) hy, couplingForm_rep hx (A.mean hy)]
  exact meanX_symm hX Z (contDiff_component hx.1.smooth 1).continuous
    (contDiff_component hy.1.smooth 0).continuous

private theorem couplingForm_component (A : Average X Z) (v w : Grad X Z) :
    couplingForm X Z (A.J v) w = 0 ∧
    couplingForm X Z v (A.J w) = couplingForm X Z v (A.P w) := by
  let I := ContinuousLinearMap.id ℝ (Grad X Z)
  constructor
  · refine bilinear_from_tests ((couplingForm X Z).bilinearComp A.J I) 0 ?_ v w
    intro x y f g hx hy
    change couplingForm X Z (A.J x) y = 0
    rw [couplingForm_rep (A.component hx) hy]
    simp [first, PiLp.toLp_apply]
  · refine bilinear_from_tests ((couplingForm X Z).bilinearComp I A.J)
      ((couplingForm X Z).bilinearComp I A.P) ?_ v w
    intro x y f g hx hy
    change couplingForm X Z x (A.J y) = couplingForm X Z x (A.P y)
    rw [couplingForm_rep hx (A.component hy), couplingForm_rep hx (A.mean hy)] <;>
      simp [first, PiLp.toLp_apply]

private theorem dir_projections (hX : 0 < X) (hZ : 0 < Z) (A : Average X Z) :
    (∀ v w, (system hX hZ (1 / 2)).dir (A.P v) w =
      (system hX hZ (1 / 2)).dir v (A.P w)) ∧
    (∀ v w, (system hX hZ (1 / 2)).dir (A.J v) w =
      (system hX hZ (1 / 2)).dir v (A.J w)) := by
  obtain ⟨-, -, -, -, hpV, hjV, hpH, hjH⟩ := A.properties hX hZ
  have hd (v w : Grad X Z) :
      (system hX hZ (1 / 2)).dir v w =
        inner ℝ v w - inner ℝ (embVH (D X Z) v) (embVH (D X Z) w) := by
    change inner ℝ v.val.snd w.val.snd =
      (inner ℝ v.val.fst w.val.fst + inner ℝ v.val.snd w.val.snd) -
        inner ℝ v.val.fst w.val.fst
    ring
  constructor
  · intro v w
    rw [hd, hd, hpV, hpH]
  · intro v w
    rw [hd, hd, hjV, hjH]

private theorem couette_shear (X Z q : ℝ) (f : Vec) (p : Point) :
    (∑ j, f j * partialD j (couette X Z q).base p) = f 1 := by
  have hbase : (couette X Z q).base = fun p : Point => p.2.1 := rfl
  rw [hbase]
  simp only [partialD_snd_fst, Fin.sum_univ_three, axis]
  simp

private theorem couette_density (X Z q ν : ℝ) (f : Vec) (G : Mat) (g : Vec) (K : Mat)
    (p : Point) :
    (couette X Z q).linearDensity ν f G g K p =
      -ν * inner ℝ G K - (1 - q) * (f 1 * g 0) - q * (g 1 * f 0) +
        (couette X Z (1 / 2)).advectionDensity p G g := by
  have hq : (couette X Z q).rotation = q := rfl
  have hbase : (couette X Z q).base = (couette X Z (1 / 2)).base := rfl
  rw [ShearFlow.linearDensity, couette_shear, hq, hbase, inner_eq_sum_mul,
    ShearFlow.advectionDensity]
  ring

private theorem half_transport (hX : 0 < X) (hZ : 0 < Z) (v w : Grad X Z) :
    (system hX hZ (1 / 2)).skw v w =
      ∫ p, (couette X Z (1 / 2)).advectionDensity p (v.val.snd p) (w.val.fst p)
        ∂(D X Z).boxMeasure := by
  refine ((couette X Z (1 / 2)).system_skw
    (couette_admissible hX hZ (1 / 2)) trivial v w).trans ?_
  unfold ShearFlow.skewForm
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hq : (couette X Z (1 / 2)).rotation = 1 / 2 := rfl
  have hs (f g : Vec) (G : Mat) :
      -(couette X Z (1 / 2)).base p * (∑ i, G (0, i) * g i)
        - ((∑ j, f j * partialD j (couette X Z (1 / 2)).base p) * g 0 -
          f 0 * ∑ j, g j * partialD j (couette X Z (1 / 2)).base p) / 2
        + (couette X Z (1 / 2)).rotation * (f 1 * g 0 - f 0 * g 1) =
      (couette X Z (1 / 2)).advectionDensity p G g := by
    rw [couette_shear, couette_shear, hq, ShearFlow.advectionDensity]
    ring
  exact hs (v.val.fst p) (w.val.fst p) (v.val.snd p)

/-- The two velocity couplings and the transport at half rotation. -/
private theorem coupling_lin (hX : 0 < X) (hZ : 0 < Z) (q ν : ℝ) (v w : Grad X Z) :
    (system hX hZ q).lin ν v w =
      -ν * (system hX hZ (1 / 2)).dir v w - (1 - q) * couplingForm X Z v w -
        q * couplingForm X Z w v + (system hX hZ (1 / 2)).skw v w := by
  obtain ⟨_, _, ha⟩ := (couette X Z (1 / 2)).isBilinearDensity_advection
    (couette_admissible hX hZ (1 / 2))
  have hi : Integrable (fun p => inner ℝ (v.val.snd p) (w.val.snd p))
      (D X Z).boxMeasure := L2.integrable_inner v.val.snd w.val.snd
  have hc (u z : Grad X Z) : Integrable (fun p => u.val.fst p 1 * z.val.fst p 0)
      (D X Z).boxMeasure :=
    (memLp_component u.val.fst 1).integrable_mul (memLp_component z.val.fst 0)
  have hi₀ := hi.const_mul (-ν)
  have hi₁ := (hc v w).const_mul (1 - q)
  have hi₂ := (hc w v).const_mul q
  have hi₃ : Integrable (fun p =>
      (couette X Z (1 / 2)).advectionDensity p (v.val.snd p) (w.val.fst p))
      (D X Z).boxMeasure := ha.integrable v.val.snd w.val.fst
  have hd : (system hX hZ (1 / 2)).dir v w = inner ℝ v.val.snd w.val.snd := rfl
  refine ((couette X Z q).system_lin (couette_admissible hX hZ q) trivial ν v w).trans ?_
  rw [hd, L2.inner_def, couplingForm_apply, couplingForm_apply, half_transport]
  rw [← integral_const_mul (-ν), ← integral_const_mul (1 - q), ← integral_const_mul q,
    ← integral_sub hi₀ hi₁, ← integral_sub (hi₀.sub' hi₁) hi₂,
    ← integral_add ((hi₀.sub' hi₁).sub' hi₂) hi₃]
  unfold ShearFlow.linearForm
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  exact couette_density X Z q ν _ _ _ _ p

private theorem skew_mean (hX : 0 < X) (hZ : 0 < Z) (A : Average X Z) (v w : Grad X Z) :
    (system hX hZ (1 / 2)).skw (A.P v) w = 0 := by
  exact ((couette X Z (1 / 2)).system_skw
    (couette_admissible hX hZ (1 / 2)) trivial (A.P v) w).trans
    (couette_skewForm_eq_zero (A.independent hX hZ v) w.val)

set_option maxHeartbeats 1000000 in
private theorem lin_mean (hX : 0 < X) (hZ : 0 < Z) (A : Average X Z)
    (q ν : ℝ) (v w : Grad X Z) :
    (system hX hZ q).lin ν (A.P v) w = (system hX hZ q).lin ν v (A.P w) := by
  rw [coupling_lin, coupling_lin, (dir_projections hX hZ A).1,
    couplingForm_mean hX A v w, couplingForm_mean hX A w v,
    (system hX hZ (1 / 2)).skw_skew v (A.P w),
    skew_mean hX hZ A v w, skew_mean hX hZ A w v, neg_zero]

/-- If the first argument of the linearized form has no x variation, the second can be replaced by its mean. -/
theorem uncoupled (hX : 0 < X) (hZ : 0 < Z) (A : Average X Z) (q ν : ℝ) (v w : Grad X Z) :
    (system hX hZ q).lin ν (A.P v) (w - A.P w) = 0 := by
  rw [lin_mean hX hZ A, map_sub, (A.properties hX hZ).1, sub_self,
    ← EnergySystem.linCLM_apply, map_zero]

private theorem coupling_scale {q s b : ℝ} (hb : 0 < b)
    (h₁ : (1 - q) * s = b / 2) (h₂ : q = b / 2 * s) (ν d x y : ℝ) :
    -ν * d - (1 - q) * (s * x) - q * y =
      b * (-(ν / b) * d - (1 - 1 / 2) * x - (1 / 2) * (s * y)) := by
  rw [← mul_assoc (1 - q) s x, h₁, h₂]
  field_simp [hb.ne'] <;> ring

set_option maxHeartbeats 1000000 in
/-- Rescaling the streamwise component of the average symmetrizes the two coupling coefficients. -/
theorem conjugate (hX : 0 < X) (hZ : 0 < Z) (A : Average X Z) {q s b : ℝ}
    (hb : 0 < b) (h₁ : (1 - q) * s = b / 2) (h₂ : q = b / 2 * s)
    (ν : ℝ) (v w : Grad X Z) :
    (system hX hZ q).lin ν v (A.P w + (s - 1) • A.J w) =
      b * (system hX hZ (1 / 2)).lin (ν / b) (A.P v + (s - 1) • A.J v) w := by
  let W : Grad X Z → Grad X Z := fun u => A.P u + (s - 1) • A.J u
  obtain ⟨hpp, -, hpj, -⟩ := A.properties hX hZ
  obtain ⟨hp, hj⟩ := dir_projections hX hZ A
  have hW (u : Grad X Z) : A.P (W u) = W u := by
    simp only [W, map_add, map_smul, hpp, hpj]
  have hK (u z : Grad X Z) : (system hX hZ (1 / 2)).skw (W u) z = 0 := by
    rw [← hW u, skew_mean hX hZ A]
  have hD : (system hX hZ (1 / 2)).dir (W v) w =
      (system hX hZ (1 / 2)).dir v (W w) := by
    simp only [W, map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, hp, hj]
  have hL (u z : Grad X Z) :
      couplingForm X Z (W u) z = couplingForm X Z u (A.P z) := by
    simp only [W, map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [(couplingForm_component A u z).1, mul_zero, add_zero, couplingForm_mean hX A]
  have hR (u z : Grad X Z) :
      couplingForm X Z u (W z) = s * couplingForm X Z u (A.P z) := by
    simp only [W, map_add, map_smul, smul_eq_mul, (couplingForm_component A u z).2]
    ring
  change (system hX hZ q).lin ν v (W w) =
    b * (system hX hZ (1 / 2)).lin (ν / b) (W v) w
  rw [coupling_lin, coupling_lin, hD, hR v w, hL w v, hL v w, hR w v,
    (system hX hZ (1 / 2)).skw_skew v (W w), hK w v, hK v w, neg_zero]
  simp only [add_zero]
  exact coupling_scale hb h₁ h₂ ν _ _ _

end ShearStability.Near

end
