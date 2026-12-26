-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.MeanPair

/-!
# The streamwise projections on the Sobolev space
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {X Z : ℝ}

private theorem exists_rep_projection
    (T : (Point → Vec) → Point → Vec)
    (hT : ∀ {f : Point → Vec}, IsTestField (D X Z) f → IsTestField (D X Z) (T f))
    (hid : ∀ f, T (T f) = T f)
    (hsym : ∀ {v w a b : Grad X Z} {f g : Point → Vec},
      Rep v f → Rep w g → Rep a (T f) → Rep b (T g) →
        inner ℝ a w = inner ℝ v b) :
    ∃ A : Grad X Z →L[ℝ] Grad X Z, ∀ {v : Grad X Z} {f : Point → Vec},
      Rep v f → Rep (A v) (T f) := by
  let S : Set (Grad X Z) := {w | ∃ g, Rep w g ∧ T g = g}
  let K : Submodule ℝ (Grad X Z) := (Submodule.span ℝ S).topologicalClosure
  haveI : CompleteSpace K :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ S)).completeSpace_coe
  refine ⟨K.starProjection, ?_⟩
  intro v f hv
  have ht := hT hv.1
  obtain ⟨u, hu, h₁, h₂⟩ := IsTestField.exists_pair (D := D X Z) trivial ht
  let a : Grad X Z := ⟨u, testPairs_le_spaceV _ hu⟩
  have ha : Rep a (T f) := ⟨ht, h₁, h₂⟩
  have haS : a ∈ S := ⟨T f, ha, hid f⟩
  have haK : a ∈ K :=
    Submodule.le_topologicalClosure (Submodule.span ℝ S) (Submodule.subset_span haS)
  have horth : K ≤ LinearMap.ker (innerSL ℝ (v - a)).toLinearMap := by
    refine Submodule.topologicalClosure_minimal (Submodule.span ℝ S)
      (Submodule.span_le.2 ?_) (innerSL ℝ (v - a)).isClosed_ker
    rintro w ⟨g, hw, hg⟩
    have hw' : Rep w (T g) := by
      rw [hg]
      exact hw
    change inner ℝ (v - a) w = 0
    rw [inner_sub_left, hsym hv hw ha hw', sub_self]
  have hproj : K.starProjection v = a :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero haK fun w hw => horth hw
  rw [hproj]
  exact ha

private theorem avg_of_const_x (hX : 0 < X) {f : Point → Vec}
    (hf : ∀ p : Point, f p = f (0, p.2)) : avg X f = f := by
  funext p
  apply PiLp.ext
  intro i
  exact congrFun (meanX_fixed hX (f := fun q => f q i)
    (fun q => congrArg (fun v : Vec => v i) (hf q))) p

private theorem avg_avg (hX : 0 < X) (f : Point → Vec) :
    avg X (avg X f) = avg X f :=
  avg_of_const_x hX (f := avg X f) (fun _ => rfl)

private theorem avg_first_avg (hX : 0 < X) (f : Point → Vec) :
    avg X (first (avg X f)) = first (avg X f) :=
  avg_of_const_x hX (f := first (avg X f)) (fun _ => rfl)

private theorem first_avg_first_avg (hX : 0 < X) (f : Point → Vec) :
    first (avg X (first (avg X f))) = first (avg X f) := by
  refine (congrArg first (avg_first_avg hX f)).trans ?_
  funext p
  apply PiLp.ext
  intro i
  simp [first]

theorem exists_average (hX : 0 < X) (hZ : 0 < Z) : Nonempty (Average X Z) := by
  obtain ⟨P, hP⟩ := exists_rep_projection (X := X) (Z := Z) (avg X)
    (fun {f} hf => avg_test hX hf) (avg_avg hX)
    (fun {v w a b f g} hv hw ha hb => (avg_pairing hX hv hw ha hb).1)
  obtain ⟨J, hJ⟩ := exists_rep_projection (X := X) (Z := Z) (fun f => first (avg X f))
    (fun {f} hf => first_avg_test hX hf) (first_avg_first_avg hX)
    (fun {v w a b f g} hv hw ha hb => (component_pairing hX hv hw ha hb).1)
  exact ⟨⟨P, J, hP, hJ⟩⟩

private theorem eq_of_rep {v w : Grad X Z} {f g : Point → Vec}
    (hv : Rep v f) (hw : Rep w g) (hfg : f = g) : v = w := by
  subst g
  apply Subtype.ext
  exact (WithLp.ofLp_injective 2) (Prod.ext
    (Lp.ext (hv.2.1.trans hw.2.1.symm)) (Lp.ext (hv.2.2.trans hw.2.2.symm)))

private theorem comp_eq_of_rep (A B C : Grad X Z →L[ℝ] Grad X Z)
    (h : ∀ (v : Grad X Z) (f : Point → Vec), Rep v f → A (B v) = C v)
    (v : Grad X Z) : A (B v) = C v := by
  refine congrFun (Continuous.ext_on (dense_testV (D X Z))
    (A.continuous.comp B.continuous) C.continuous ?_) v
  intro u hu
  obtain ⟨f, hf⟩ : ∃ f, Rep u f := hu
  exact h u f hf

private theorem inner_eq_of_rep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B : Grad X Z →L[ℝ] E)
    (h : ∀ (v w : Grad X Z) (f g : Point → Vec), Rep v f → Rep w g →
      inner ℝ (A v) (B w) = inner ℝ (B v) (A w))
    (v w : Grad X Z) : inner ℝ (A v) (B w) = inner ℝ (B v) (A w) := by
  refine eqOn_closure₂ (f := fun x y => inner ℝ (A x) (B y))
    (g := fun x y => inner ℝ (B x) (A y)) ?_ ?_ ?_
    v (dense_testV (D X Z) v) w (dense_testV (D X Z) w)
  · intro x hx y hy
    obtain ⟨f, hf⟩ : ∃ f, Rep x f := hx
    obtain ⟨g, hg⟩ : ∃ g, Rep y g := hy
    exact h x y f g hf hg
  · exact Continuous.inner (𝕜 := ℝ) (A.continuous.comp continuous_fst)
      (B.continuous.comp continuous_snd)
  · exact Continuous.inner (𝕜 := ℝ) (B.continuous.comp continuous_fst)
      (A.continuous.comp continuous_snd)

theorem Average.properties (hX : 0 < X) (hZ : 0 < Z) (M : Average X Z) :
    (∀ v, M.P (M.P v) = M.P v) ∧ (∀ v, M.J (M.J v) = M.J v) ∧
    (∀ v, M.P (M.J v) = M.J v) ∧ (∀ v, M.J (M.P v) = M.J v) ∧
    (∀ v w, inner ℝ (M.P v) w = inner ℝ v (M.P w)) ∧
    (∀ v w, inner ℝ (M.J v) w = inner ℝ v (M.J w)) ∧
    (∀ v w, inner ℝ (embVH _ (M.P v)) (embVH _ w) = inner ℝ (embVH _ v) (embVH _ (M.P w))) ∧
    (∀ v w, inner ℝ (embVH _ (M.J v)) (embVH _ w) = inner ℝ (embVH _ v) (embVH _ (M.J w))) := by
  let i := ContinuousLinearMap.id ℝ (Grad X Z)
  let e := embVH (D X Z)
  refine ⟨comp_eq_of_rep M.P M.P M.P ?_, comp_eq_of_rep M.J M.J M.J ?_,
    comp_eq_of_rep M.P M.J M.J ?_, comp_eq_of_rep M.J M.P M.J ?_,
    inner_eq_of_rep M.P i ?_, inner_eq_of_rep M.J i ?_,
    inner_eq_of_rep (e.comp M.P) e ?_, inner_eq_of_rep (e.comp M.J) e ?_⟩
  · intro v f hv
    exact eq_of_rep (M.mean (M.mean hv)) (M.mean hv) (avg_avg hX f)
  · intro v f hv
    exact eq_of_rep (M.component (M.component hv)) (M.component hv) (first_avg_first_avg hX f)
  · intro v f hv
    exact eq_of_rep (M.mean (M.component hv)) (M.component hv) (avg_first_avg hX f)
  · intro v f hv
    exact eq_of_rep (M.component (M.mean hv)) (M.component hv) (congrArg first (avg_avg hX f))
  · intro v w f g hv hw
    exact (avg_pairing hX hv hw (M.mean hv) (M.mean hw)).1
  · intro v w f g hv hw
    exact (component_pairing hX hv hw (M.component hv) (M.component hw)).1
  · intro v w f g hv hw
    exact (avg_pairing hX hv hw (M.mean hv) (M.mean hw)).2
  · intro v w f g hv hw
    exact (component_pairing hX hv hw (M.component hv) (M.component hw)).2

end ShearStability.Near

end
