-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Neutral
public import ShearStability.Mode.Wall
public import ShearStability.Mode.Continuation
public import ShearStability.Concrete.PipeZeroMode

/-!
# No critical field of the pipe is a neutral wave (Theorem 2, pipe)
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Pipe

/-! ## From the rotating frame back to the box -/

theorem eq_zero_of_rot {ϑ : ℝ} {v : Fin 3 → ℂ} (h : ∀ i, rot ϑ v i = 0) : ∀ i, v i = 0 := by
  have h1 := rot_dot ϑ v v
  simp only [h, zero_mul, Finset.sum_const_zero] at h1
  have h2 : ∑ i, ‖v i‖ ^ 2 = 0 := by
    have h3 : ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast
      rw [h1]
      exact Finset.sum_congr rfl fun i _ => (Complex.mul_conj' (v i)).symm
    exact_mod_cast h3
  intro i
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖v i‖).1 h2 i (Finset.mem_univ i)
  simpa using h4

theorem eq_zero_of_cplx {x y : ℝ} (h : (x : ℂ) + Complex.I * y = 0) : x = 0 ∧ y = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  exact ⟨by simpa using hre, by simpa using him⟩

theorem ae_box_of_cyl {Lx : ℝ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {f : Point → E} (hf : StronglyMeasurable f) (h : ∀ᵐ q ∂cylMeasure Lx, f (cyl q) = 0) :
    ∀ᵐ p ∂(Domain.pipe Lx).boxMeasure, f p = 0 := by
  rw [← (measurePreserving_cyl Lx).map_eq]
  exact (ae_map_iff (measurePreserving_cyl Lx).aemeasurable
    (hf.measurableSet_eq_fun stronglyMeasurable_const)).2 h

section Conclusion

variable {Lx : ℝ} {P : ℝ → ℝ} (hF : ShearFlow.Admissible ⟨.pipe Lx, P, 0⟩) {ν θ : ℝ} {w₁ w₂ : Pair (.pipe Lx)}
  (h : ShearFlow.IsNeutral ⟨.pipe Lx, P, 0⟩ ν θ w₁ w₂) (hν : 0 < ν) (hwall : slope P 1 ≠ 0)

include hF h hν hwall

theorem gradient_x_eq_zero : ∀ᵐ p ∂(Domain.pipe Lx).boxMeasure, ∀ i, w₁.snd p (0, i) = 0 ∧ w₂.snd p (0, i) = 0 := by
  have hLx : 0 < Lx := hF.periods
  have h1 : ∀ i, ∀ᵐ q ∂cylMeasure Lx, cylX (cplxG w₁.snd w₂.snd) i q = 0 := by
    intro i
    refine ae_eq_zero_of_hat hLx (memLp_cylX w₁ w₂ i) fun m n => ?_
    by_cases hm : m = 0
    · filter_upwards [modeRel_modeF hF h m n] with r hr
      rw [hr.2.1 i, hm]
      simp
    · have h0 := modeF_eq_zero hF h m n hν hwall (Or.inl hm)
      filter_upwards [hat_eq_zero_of_modeF hF h m n fun y hy => h0 y ⟨hy.1, hy.2.le⟩] with r hr
      exact (hr i).2.1
  have h2 : ∀ᵐ q ∂cylMeasure Lx, ∀ i, w₁.snd (cyl q) (0, i) = 0 ∧ w₂.snd (cyl q) (0, i) = 0 := by
    filter_upwards [ae_all_iff.2 h1] with q hq i
    exact eq_zero_of_cplx (eq_zero_of_rot hq i)
  have m1 : ∀ (f : L2Mat (.pipe Lx)) i, StronglyMeasurable fun p => f p (0, i) := fun f i =>
    (EuclideanSpace.proj (0, i) : Mat →L[ℝ] ℝ).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable f)
  refine ae_all_iff.2 fun i => ?_
  filter_upwards [ae_box_of_cyl (m1 w₁.snd i) (h2.mono fun q hq => (hq i).1),
    ae_box_of_cyl (m1 w₂.snd i) (h2.mono fun q hq => (hq i).2)] with p a1 a2
  exact ⟨a1, a2⟩

theorem all_eq_zero (htilt : ∃ r ∈ Ioo (0 : ℝ) 1, slope P r ≠ 0) :
    ∀ᵐ q ∂cylMeasure Lx, (∀ i, w₁.fst (cyl q) i = 0 ∧ w₂.fst (cyl q) i = 0) ∧
      ∀ j i, w₁.snd (cyl q) (j, i) = 0 ∧ w₂.snd (cyl q) (j, i) = 0 := by
  have hLx : 0 < Lx := hF.periods
  have h0 : ∀ m n : ℤ, ∀ y ∈ Ioo (0 : ℝ) 1, modeF w₁ w₂ m n y = 0 := by
    intro m n
    by_cases hmn : m = 0 ∧ n = 0
    · rw [hmn.1, hmn.2]
      exact modeF_zero hF h hν
    · have hmn' : m ≠ 0 ∨ (n ≠ 0 ∧ ∃ r ∈ Ioo (0 : ℝ) 1, slope P r ≠ 0) := by
        by_cases hm : m = 0
        · exact Or.inr ⟨fun hn => hmn ⟨hm, hn⟩, htilt⟩
        · exact Or.inl hm
      intro y hy
      exact modeF_eq_zero hF h m n hν hwall hmn' y ⟨hy.1, hy.2.le⟩
  have hz := fun m n => hat_eq_zero_of_modeF hF h m n (h0 m n)
  have hU := fun i => ae_eq_zero_of_hat hLx (memLp_cylU w₁ w₂ i) fun m n => (hz m n).mono fun r hr => (hr i).1
  have hX := fun i => ae_eq_zero_of_hat hLx (memLp_cylX w₁ w₂ i) fun m n => (hz m n).mono fun r hr => (hr i).2.1
  have hR := fun i => ae_eq_zero_of_hat hLx (memLp_cylR w₁ w₂ i) fun m n => (hz m n).mono fun r hr => (hr i).2.2.1
  have hT := fun i => ae_eq_zero_of_hat hLx (memLp_cylT w₁ w₂ i) fun m n => (hz m n).mono fun r hr => (hr i).2.2.2
  filter_upwards [ae_all_iff.2 hU, ae_all_iff.2 hX, ae_all_iff.2 hR, ae_all_iff.2 hT] with q qU qX qR qT
  have eU := eq_zero_of_rot qU
  have eX := eq_zero_of_rot qX
  have eR := eq_zero_of_rot qR
  have eT := eq_zero_of_rot qT
  have h2 : (Real.sin q.2.2 : ℂ) ^ 2 + (Real.cos q.2.2 : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq q.2.2
  refine ⟨fun i => eq_zero_of_cplx (eU i), fun j i => ?_⟩
  have hG : cplxG w₁.snd w₂.snd (cyl q) j i = 0 := by
    have r1 := eR i
    have r2 := eT i
    fin_cases j
    · exact eX i
    · simp only [Fin.mk_one]
      linear_combination (Real.cos q.2.2 : ℂ) * r1 - (Real.sin q.2.2 : ℂ) * r2 -
        cplxG w₁.snd w₂.snd (cyl q) 1 i * h2
    · simp only [Fin.reduceFinMk]
      linear_combination (Real.sin q.2.2 : ℂ) * r1 + (Real.cos q.2.2 : ℂ) * r2 -
        cplxG w₁.snd w₂.snd (cyl q) 2 i * h2
  exact eq_zero_of_cplx hG

theorem pair_eq_zero (htilt : ∃ r ∈ Ioo (0 : ℝ) 1, slope P r ≠ 0) : w₁ = 0 ∧ w₂ = 0 := by
  have h1 := all_eq_zero hF h hν hwall htilt
  have key : ∀ w : Pair (.pipe Lx), (∀ᵐ q ∂cylMeasure Lx, w.fst (cyl q) = 0) →
      (∀ᵐ q ∂cylMeasure Lx, w.snd (cyl q) = 0) → w = 0 := by
    intro w a1 a2
    have b1 : w.fst = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 (ae_box_of_cyl (Lp.stronglyMeasurable _) a1)
    have b2 : w.snd = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 (ae_box_of_cyl (Lp.stronglyMeasurable _) a2)
    exact (WithLp.ofLp_injective 2) (Prod.ext b1 b2)
  constructor
  · refine key w₁ (h1.mono fun q hq => ?_) (h1.mono fun q hq => ?_)
    · ext i; exact (hq.1 i).1
    · ext ⟨j, i⟩; exact (hq.2 j i).1
  · refine key w₂ (h1.mono fun q hq => ?_) (h1.mono fun q hq => ?_)
    · ext i; exact (hq.1 i).2
    · ext ⟨j, i⟩; exact (hq.2 j i).2

end Conclusion

end Pipe

/-- A neutral critical field does not depend on `x`, if the slope of the profile is not zero at a wall. -/
theorem pipe_neutral_streamwise (F : ShearFlow) (hF : F.Admissible) (Lx : ℝ) (hdom : F.domain = .pipe Lx)
    (hwall : F.ShearAtWall) {ν θ : ℝ} (hν : 0 < ν) {w₁ w₂ : Pair F.domain} (h : F.IsNeutral ν θ w₁ w₂) :
    F.StreamwiseIndependent w₁ ∧ F.StreamwiseIndependent w₂ := by
  obtain ⟨D, P, q⟩ := F
  simp only at hdom
  subst hdom
  have hq : q = 0 := hF.no_rotation_pipe trivial
  subst hq
  have hw : Pipe.slope P 1 ≠ 0 := by
    rcases hwall with hw | hw
    · exact absurd trivial hw.1
    · simpa [Pipe.slope] using hw.2
  have h1 := Pipe.gradient_x_eq_zero hF h hν hw
  exact ⟨h1.mono fun p hp i => (hp i).1, h1.mono fun p hp i => (hp i).2⟩

/-- If moreover `U'/2 - q` is not identically zero, the field is zero. -/
theorem pipe_neutral_eq_zero (F : ShearFlow) (hF : F.Admissible) (Lx : ℝ) (hdom : F.domain = .pipe Lx)
    (hwall : F.ShearAtWall) (htilt : F.TiltNonzero) {ν θ : ℝ} (hν : 0 < ν) {w₁ w₂ : Pair F.domain}
    (h : F.IsNeutral ν θ w₁ w₂) : w₁ = 0 ∧ w₂ = 0 := by
  obtain ⟨D, P, q⟩ := F
  simp only at hdom
  subst hdom
  have hq : q = 0 := hF.no_rotation_pipe trivial
  subst hq
  have hw : Pipe.slope P 1 ≠ 0 := by
    rcases hwall with hw | hw
    · exact absurd trivial hw.1
    · simpa [Pipe.slope] using hw.2
  refine Pipe.pair_eq_zero hF h hν hw ?_
  rcases htilt with ht | ht
  · exact absurd trivial ht.1
  · obtain ⟨s, hs, hd⟩ := ht.2
    have h1 : √s ^ 2 = s := Real.sq_sqrt hs.1.le
    refine ⟨√s, ⟨Real.sqrt_pos.2 hs.1, (Real.sqrt_lt' zero_lt_one).2 (by simpa using hs.2)⟩, ?_⟩
    rw [Pipe.slope, h1, derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 hs.1).ne') hd

end ShearStability
