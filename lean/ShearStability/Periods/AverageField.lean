-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.AverageIntegral

/-!
# The components of a local test field
-/

@[expose] public section

namespace ShearStability.Avg

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C : Domain} {k : ℝ × ℝ} {L : ℝ} {φ ψ : Point → CVec}

/-! ## Two motions, one after the other -/

theorem move_move (C : Domain) (h h' : ℝ × ℝ) (p : Point) : C.move h (C.move h' p) = C.move (h + h') p := by
  cases C <;> ext <;> simp [Domain.move, rotatePoint, Real.cos_add, Real.sin_add] <;> ring

theorem turn_turn (C : Domain) (h h' : ℝ × ℝ) (f : CVec) : C.turn h (C.turn h' f) = C.turn (h + h') f := by
  cases C
  · rfl
  · ext i
    fin_cases i <;> simp [Domain.turn, rotateVec, Complex.cos_add, Complex.sin_add] <;> ring
  · rfl
  · ext i
    fin_cases i <;> simp [Domain.turn, rotateVec, Complex.cos_add, Complex.sin_add] <;> ring

theorem seen_seen (C : Domain) (h h' : ℝ × ℝ) (φ : Point → CVec) (p : Point) : C.seen h (C.seen h' φ) p = C.seen (h + h') φ p := by
  rw [Domain.seen, Domain.seen, Domain.seen, move_move, turn_turn, neg_add, add_comm h' h]

/-- In the pipe a full turn changes nothing. -/
theorem seen_add_period (hC : C.IsPipe) (φ : Point → CVec) (p : Point) (a b : ℝ) :
    C.seen (a, b + 2 * Real.pi) φ p = C.seen (a, b) φ p := by
  have h₁ : rotEntry (b + 2 * Real.pi) = rotEntry b := by simp [rotEntry]
  have h₂ : ∀ q, rotatePoint (b + 2 * Real.pi) q = rotatePoint b q := fun q => by simp [rotatePoint]
  ext i
  rw [seen_apply, seen_apply]
  cases C <;> first | exact hC.elim | simp only [Domain.entry, Domain.move, h₁, h₂]

theorem phaseOf_add_period (hC : C.IsPipe) (hk : C.IsWavevector k) (a b : ℝ) : phaseOf k (a, b + 2 * Real.pi) = phaseOf k (a, b) := by
  obtain ⟨m, hm⟩ := hk hC
  rw [phaseOf, phaseOf, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨m, ?_⟩
  simp only [hm]
  push_cast
  ring

theorem conj_phaseOf (k h : ℝ × ℝ) : conj (phaseOf k h) = phaseOf (-k) h := by
  rw [phaseOf, phaseOf, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

theorem conj_phaseOf_mul (k h : ℝ × ℝ) : conj (phaseOf k h) * phaseOf k h = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phaseOf]
  simp

/-- The rotation of velocities as a linear map. -/
noncomputable def turnL (C : Domain) (h : ℝ × ℝ) : CVec →L[ℂ] CVec :=
  LinearMap.toContinuousLinearMap
    { toFun := C.turn h
      map_add' := C.turn_add h
      map_smul' := C.turn_smul h }

theorem turnL_apply (C : Domain) (h : ℝ × ℝ) (f : CVec) : turnL C h f = C.turn h f := rfl

/-! ## The integrand -/

theorem contDiff_entry (C : Domain) (i j : Fin 3) : ContDiff ℝ ∞ fun h : ℝ × ℝ => C.entry h i j := by
  have hr : ContDiff ℝ ∞ fun h : ℝ × ℝ => rotEntry h.2 i j := by
    fin_cases i <;> fin_cases j <;> simp [rotEntry] <;> fun_prop
  cases C <;> first | exact hr | exact contDiff_const

theorem contDiff_move_uncurry (C : Domain) : ContDiff ℝ ∞ fun q : Point × (ℝ × ℝ) => C.move q.2 q.1 := by
  cases C <;> simp only [Domain.move, rotatePoint] <;> fun_prop

theorem contDiff_phaseOf (k : ℝ × ℝ) : ContDiff ℝ ∞ fun h : ℝ × ℝ => conj (phaseOf k h) := by
  rw [funext (conj_phaseOf k)]
  unfold phaseOf
  have h₁ : ContDiff ℝ ∞ fun h : ℝ × ℝ => (-k).1 * h.1 + (-k).2 * h.2 := by fun_prop
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₁)).cexp

/-- The integrand of the average. -/
noncomputable def integrand (C : Domain) (k : ℝ × ℝ) (φ : Point → CVec) (q : Point × (ℝ × ℝ)) : CVec :=
  conj (phaseOf k q.2) • C.seen q.2 φ q.1

theorem contDiff_integrand (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (integrand C k φ) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  simp only [integrand, PiLp.smul_apply, smul_eq_mul, seen_apply]
  refine ((contDiff_phaseOf k).comp contDiff_snd).mul (ContDiff.sum fun j _ => ?_)
  exact (Complex.ofRealCLM.contDiff.comp ((contDiff_entry C j i).comp contDiff_snd)).mul
    (((contDiff_piLp 2).1 hφ j).comp (contDiff_move_uncurry C))

/-- The places from which a local test field is not seen at a point. -/
theorem move_far {R : ℝ} {p : Point} (hp : |p.1| ≤ R ∧ |p.2.2| ≤ R) {h : ℝ × ℝ} (hh : Far C (L + R) h) :
    L ≤ |(C.move h p).1| ∨ ¬ C.IsPipe ∧ L ≤ |(C.move h p).2.2| := by
  have key : ∀ a b : ℝ, |a| ≤ R → L + R ≤ |b| → L ≤ |a + b| := fun a b ha hb => by
    have := abs_sub_abs_le_abs_sub b (-a)
    rw [abs_neg, sub_neg_eq_add, add_comm b a] at this
    linarith
  rcases hh with hh | ⟨hC, hh⟩
  · exact Or.inl (by rw [move_fst]; exact key _ _ hp.1 hh)
  · exact Or.inr ⟨hC, by rw [move_snd_snd hC]; exact key _ _ hp.2 hh⟩

theorem turn_zero (C : Domain) (h : ℝ × ℝ) : C.turn h 0 = 0 := by
  ext i
  simp [Domain.turn_apply]

theorem turnMat_zero (C : Domain) (h : ℝ × ℝ) : C.turnMat h 0 = 0 := by
  ext ⟨j, i⟩
  simp [Domain.turnMat_apply]

theorem eq_zero_of_far (hφ : IsLocalTest C L φ) {p : Point} (hp : L ≤ |p.1| ∨ ¬ C.IsPipe ∧ L ≤ |p.2.2|) :
    φ p = 0 := by
  obtain ⟨l, hl, hz⟩ := hφ.zero_near_ends
  exact hz p (hp.imp hl.le.trans fun h => ⟨h.1, hl.le.trans h.2⟩)

theorem gradientC_eq_zero_of_far (hφ : IsLocalTest C L φ) {p : Point}
    (hp : L ≤ |p.1| ∨ ¬ C.IsPipe ∧ L ≤ |p.2.2|) : gradientC φ p = 0 := by
  obtain ⟨l, hl, hz⟩ := hφ.zero_near_ends
  have h₁ : ∀ᶠ q in 𝓝 p, φ q = 0 := by
    rcases hp with hp | ⟨hC, hp⟩
    · have ho : IsOpen {q : Point | l < |q.1|} := isOpen_lt (by fun_prop) (by fun_prop)
      filter_upwards [ho.mem_nhds (hl.trans_le hp)] with q hq using hz q (Or.inl (le_of_lt hq))
    · have ho : IsOpen {q : Point | l < |q.2.2|} := isOpen_lt (by fun_prop) (by fun_prop)
      filter_upwards [ho.mem_nhds (hl.trans_le hp)] with q hq using hz q (Or.inr ⟨hC, le_of_lt hq⟩)
  ext ⟨j, i⟩
  have hi : (fun x => φ x i) =ᶠ[𝓝 p] fun _ => 0 := h₁.mono fun x hx => by simp [hx]
  change fderiv ℝ (fun x => φ x i) p (axis j) = 0
  rw [hi.fderiv_eq]
  simp

theorem seen_far (hφ : IsLocalTest C L φ) {R : ℝ} {p : Point} (hp : |p.1| ≤ R ∧ |p.2.2| ≤ R) {h : ℝ × ℝ} (hh : Far C (L + R) h) :
    C.seen h φ p = 0 := by
  rw [Domain.seen, eq_zero_of_far hφ (move_far hp hh), turn_zero]

theorem seenMat_far (hφ : IsLocalTest C L φ) {R : ℝ} {p : Point} (hp : |p.1| ≤ R ∧ |p.2.2| ≤ R) {h : ℝ × ℝ}
    (hh : Far C (L + R) h) : C.seenMat h (gradientC φ) p = 0 := by
  rw [Domain.seenMat, gradientC_eq_zero_of_far hφ (move_far hp hh), turnMat_zero]

/-- The size of a point in the long directions. -/
noncomputable def size (p : Point) : ℝ := max |p.1| |p.2.2|

theorem size_le (p : Point) : |p.1| ≤ size p ∧ |p.2.2| ≤ size p := ⟨le_max_left _ _, le_max_right _ _⟩

theorem integrand_far (hφ : IsLocalTest C L φ) (p : Point) {h : ℝ × ℝ} (hh : Far C (L + size p) h) : integrand C k φ (p, h) = 0 := by
  rw [integrand, seen_far hφ (size_le p) hh, smul_zero]

theorem integrableOn_integrand (hφ : IsLocalTest C L φ) (p : Point) :
    IntegrableOn (fun h => conj (phaseOf k h) • C.seen h φ p) C.allPlaces :=
  integrableOn_places (R := L + size p) ((contDiff_integrand hφ.smooth).continuous.comp (by fun_prop : Continuous fun h : ℝ × ℝ => (p, h)))
    fun _ hh => integrand_far hφ p hh

/-! ## The average is smooth -/

/-- For the points of a bounded region the average is an integral over a fixed bounded set of places. -/
theorem average_eq_near (hφ : IsLocalTest C L φ) {R : ℝ} {p : Point} (hp : |p.1| ≤ R ∧ |p.2.2| ≤ R) :
    average C k φ p = (C.turnVol)⁻¹ • ∫ h in near C (L + R), integrand C k φ (p, h) := by
  rw [average]
  congr 1
  exact setIntegral_eq_near fun h hh => by rw [seen_far hφ hp hh, smul_zero]

theorem eventually_size_le (p : Point) : ∀ᶠ q in 𝓝 p, |q.1| ≤ size p + 1 ∧ |q.2.2| ≤ size p + 1 := by
  have h₁ : IsOpen {q : Point | |q.1| < size p + 1} := isOpen_lt (by fun_prop) (by fun_prop)
  have h₂ : IsOpen {q : Point | |q.2.2| < size p + 1} := isOpen_lt (by fun_prop) (by fun_prop)
  have h := size_le p
  filter_upwards [h₁.mem_nhds (show |p.1| < size p + 1 by linarith [h.1]), h₂.mem_nhds (show |p.2.2| < size p + 1 by linarith [h.2])]
    with q hq hq' using ⟨le_of_lt hq, le_of_lt hq'⟩

theorem contDiff_average (hφ : IsLocalTest C L φ) : ContDiff ℝ ∞ (average C k φ) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have h₁ : ContDiff ℝ ∞ fun q => (C.turnVol)⁻¹ • ∫ h in near C (L + (size p + 1)), integrand C k φ (q, h) :=
    ContDiff.const_smul _ (contDiff_integral (contDiff_integrand hφ.smooth) (isCompact_frame _) (ae_mem_frame C _))
  exact h₁.contDiffAt.congr_of_eventuallyEq ((eventually_size_le p).mono fun q hq => average_eq_near hφ hq)

theorem average_apply (hφ : IsLocalTest C L φ) (p : Point) (i : Fin 3) :
    average C k φ p i = (C.turnVol : ℂ)⁻¹ * ∫ h in C.allPlaces, conj (phaseOf k h) * C.seen h φ p i := by
  have h := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℂ) i : CVec →L[ℂ] ℂ) (integrableOn_integrand (k := k) hφ p)
  rw [average, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv]
  exact congrArg _ h.symm

theorem gradientC_average_apply (hφ : IsLocalTest C L φ) (p : Point) (ji : Fin 3 × Fin 3) :
    gradientC (average C k φ) p ji = (C.turnVol : ℂ)⁻¹ * ∫ h in C.allPlaces, conj (phaseOf k h) * C.seenMat h (gradientC φ) p ji := by
  obtain ⟨j, i⟩ := ji
  let g : Point × (ℝ × ℝ) → ℂ := fun q => integrand C k φ q i
  have hg : ContDiff ℝ ∞ g := (contDiff_piLp 2).1 (contDiff_integrand hφ.smooth) i
  let R := size p + 1
  have h₁ : (fun q => average C k φ q i) =ᶠ[𝓝 p] fun q => (C.turnVol : ℂ)⁻¹ * ∫ h in near C (L + R), g (q, h) := by
    filter_upwards [eventually_size_le p] with q hq
    rw [average_apply hφ]
    congr 1
    exact setIntegral_eq_near fun h hh => by rw [seen_far hφ hq hh, PiLp.zero_apply, mul_zero]
  have h₂ := hasFDerivAt_integral (ν := volume.restrict (near C (L + R))) (hg.of_le (by exact_mod_cast le_top)) (isCompact_frame _)
    (ae_mem_frame C _) p
  have hcont : Continuous fun h : ℝ × ℝ => (fderiv ℝ g (p, h)).comp (ContinuousLinearMap.inl ℝ Point (ℝ × ℝ)) :=
    ((hg.continuous_fderiv (by simp)).comp (by fun_prop : Continuous fun h : ℝ × ℝ => (p, h))).clm_comp continuous_const
  have hslice : ∀ h, (fderiv ℝ g (p, h)).comp (ContinuousLinearMap.inl ℝ Point (ℝ × ℝ)) (axis j)
      = conj (phaseOf k h) * C.seenMat h (gradientC φ) p (j, i) := fun h => by
    have h₃ : HasFDerivAt (fun q => g (q, h)) ((fderiv ℝ g (p, h)).comp (ContinuousLinearMap.inl ℝ Point (ℝ × ℝ))) p :=
      HasFDerivAt.comp (g := g) (f := fun q => (q, h)) p (hg.differentiable (by simp) (p, h)).hasFDerivAt (hasFDerivAt_prodMk_left p h)
    have h₄ : DifferentiableAt ℝ (fun q => C.seen h φ q i) p :=
      (((contDiff_piLp 2).1 (contDiff_seen (C := C) (h := h) hφ.smooth) i).differentiable (by simp)) p
    rw [← gradientC_seen hφ.smooth, ← h₃.fderiv]
    change fderiv ℝ (fun q => conj (phaseOf k h) * C.seen h φ q i) p (axis j) = _
    rw [fderiv_const_mul h₄]
    rfl
  change fderiv ℝ (fun q => average C k φ q i) p (axis j) = _
  rw [h₁.fderiv_eq, (h₂.const_mul _).fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.integral_apply (integrable_of_compact hcont (isCompact_frame _) (ae_mem_frame C _))]
  simp only [hslice]
  congr 1
  have hp : |p.1| ≤ R ∧ |p.2.2| ≤ R := ⟨by linarith [(size_le p).1], by linarith [(size_le p).2]⟩
  exact (setIntegral_eq_near fun h hh => by rw [seenMat_far hφ hp hh, PiLp.zero_apply, mul_zero]).symm

/-! ## The wavevector -/

/-- Seen from the place `c` the component with the wavevector `k` gets a phase factor. -/
theorem average_shift (hφ : IsLocalTest C L φ) (hk : C.IsWavevector k) (c : ℝ × ℝ) (p : Point) :
    (C.turnVol)⁻¹ • ∫ h in C.allPlaces, conj (phaseOf k h) • C.seen (h + c) φ p = phaseOf k c • average C k φ p := by
  have h₁ : ∀ h, conj (phaseOf k h) • C.seen (h + c) φ p = phaseOf k c • integrand C k φ (p, h + c) := fun h => by
    rw [integrand, smul_smul, phaseOf_add, map_mul, mul_left_comm, mul_comm (phaseOf k c), conj_phaseOf_mul, mul_one]
  simp only [h₁]
  rw [integral_smul, average, smul_comm]
  congr 2
  refine setIntegral_places_add (f := fun h => integrand C k φ (p, h)) (R := L + size p)
    ((contDiff_integrand hφ.smooth).continuous.comp (by fun_prop)) (fun h hh => integrand_far hφ p hh) (fun hC a b => ?_) c
  simp only [integrand, phaseOf_add_period hC hk, seen_add_period hC]

theorem average_seen (hφ : IsLocalTest C L φ) (hk : C.IsWavevector k) (c : ℝ × ℝ) :
    average C k (C.seen c φ) = phaseOf k c • average C k φ := by
  funext p
  rw [Pi.smul_apply, ← average_shift hφ hk c p, average]
  simp only [seen_seen]

theorem seen_average (hφ : IsLocalTest C L φ) (hk : C.IsWavevector k) (c : ℝ × ℝ) (p : Point) :
    C.seen c (average C k φ) p = phaseOf k c • average C k φ p := by
  rw [← average_shift hφ hk c p, Domain.seen, average, ← turnL_apply, ContinuousLinearMap.map_smul_of_tower,
    ← ContinuousLinearMap.integral_comp_comm _ (integrableOn_integrand (k := k) hφ (C.move c p))]
  congr 2
  funext h
  rw [map_smul, turnL_apply, add_comm h c, ← seen_seen]
  rfl

/-! ## Linear combinations -/

theorem average_add {L' : ℝ} (hφ : IsLocalTest C L φ) (hψ : IsLocalTest C L' ψ) : average C k (φ + ψ) = average C k φ + average C k ψ := by
  funext p
  rw [Pi.add_apply, average, average, average, ← smul_add, ← integral_add (integrableOn_integrand hφ p) (integrableOn_integrand hψ p)]
  congr 2
  funext h
  rw [← smul_add, Domain.seen, Pi.add_apply, C.turn_add]
  rfl

theorem average_smul (c : ℂ) (φ : Point → CVec) : average C k (c • φ) = c • average C k φ := by
  funext p
  rw [Pi.smul_apply, average, average, smul_comm c, ← integral_smul c]
  congr 2
  funext h
  rw [Domain.seen, Pi.smul_apply, C.turn_smul, smul_comm]
  rfl

end ShearStability.Avg
