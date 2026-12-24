-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.AverageFubini

/-!
# The coefficients of the three functionals, and local test fields seen from another place
-/

@[expose] public section

namespace ShearStability.Avg

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C : Domain} {k k' : ℝ × ℝ} {L : ℝ} {φ ψ : Point → CVec}

/-! ## Phases -/

theorem phaseOf_add_left (k k' h : ℝ × ℝ) : phaseOf (k + k') h = phaseOf k h * phaseOf k' h := by
  rw [phaseOf, phaseOf, phaseOf, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem phaseOf_neg_neg (k h : ℝ × ℝ) : phaseOf (-k) (-h) = phaseOf k h := by simp [phaseOf]

theorem phaseOf_neg_right (k h : ℝ × ℝ) : phaseOf k (-h) = phaseOf (-k) h := by simp [phaseOf]

/-! ## Rotations of the coefficients -/

/-- The derivative along the stream, from the gradient. -/
noncomputable def row (G : CMat) : CVec := WithLp.toLp 2 fun i => G (0, i)

/-- The direction of the stream. -/
noncomputable def stream : CVec := WithLp.toLp 2 ![1, 0, 0]

/-- The Coriolis term. -/
noncomputable def coriolis (f : CVec) : CVec := WithLp.toLp 2 ![f 1, -f 0, 0]

/-- The products of the components of two fields. -/
noncomputable def tensor (f g : CVec) : CMat := WithLp.toLp 2 fun ji => f ji.2 * conj (g ji.1)

theorem row_turnMat (C : Domain) (h : ℝ × ℝ) (G : CMat) : row (C.turnMat h G) = C.turn h (row G) := by
  have he : ∀ j, C.entry h 0 j = if j = 0 then 1 else 0 := fun j => by
    cases C <;> fin_cases j <;> simp [Domain.entry, rotEntry]
  ext i
  rw [Domain.turn_apply]
  change C.turnMat h G (0, i) = _
  rw [Domain.turnMat_apply]
  simp [he, row, Fin.sum_univ_three]

theorem turn_stream (C : Domain) (h : ℝ × ℝ) : C.turn h stream = stream := by
  ext i
  cases C <;> fin_cases i <;> simp [Domain.turn, rotateVec, stream]

theorem turnMat_tensor (C : Domain) (h : ℝ × ℝ) (f g : CVec) : C.turnMat h (tensor f g) = tensor (C.turn h f) (C.turn h g) := by
  ext ⟨j, i⟩
  rw [Domain.turnMat_apply]
  change _ = C.turn h f i * conj (C.turn h g j)
  rw [Domain.turn_apply, Domain.turn_apply, map_sum, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  simp only [tensor, map_mul, Complex.conj_ofReal]
  push_cast
  ring

theorem turnMat_smul (C : Domain) (h : ℝ × ℝ) (c : ℂ) (G : CMat) : C.turnMat h (c • G) = c • C.turnMat h G := by
  ext ⟨j, i⟩
  simp only [Domain.turnMat_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i' _ => by ring

/-- The rotation number is zero in the pipe. -/
theorem turn_coriolis (F : ShearFlow) (hF : F.Admissible) (h : ℝ × ℝ) (f : CVec) :
    (F.rotation : ℂ) • F.domain.turn h (coriolis f) = (F.rotation : ℂ) • coriolis (F.domain.turn h f) := by
  have hrot := hF.no_rotation_pipe
  obtain ⟨C, P, q⟩ := F
  cases C with
  | channel Lx Lz => rfl
  | infiniteChannel => rfl
  | pipe Lx => simp [show q = 0 from hrot trivial]
  | infinitePipe => simp [show q = 0 from hrot trivial]

/-! ## The coefficients of the linearized operator -/

/-- The coefficient of the test field in the linearized operator. -/
noncomputable def linCoeff (F : ShearFlow) (f : CVec) (G : CMat) (p : Point) : CVec :=
  -(F.base p : ℂ) • row G - (∑ j, f j * (partialD j F.base p : ℂ)) • stream + (F.rotation : ℂ) • coriolis f

theorem linCoeff_smul (F : ShearFlow) (c : ℂ) (f : CVec) (G : CMat) (p : Point) :
    linCoeff F (c • f) (c • G) p = c • linCoeff F f G p := by
  ext i
  fin_cases i <;> simp [linCoeff, row, stream, coriolis, Fin.sum_univ_three] <;> ring

theorem linDensity_eq_pairing (F : ShearFlow) (ν : ℝ) (f : CVec) (G : CMat) (g : CVec) (H : CMat) (p : Point) :
    -ν * ∑ ji, G ji * H ji - F.base p * ∑ i, G (0, i) * g i - (∑ j, f j * (partialD j F.base p : ℂ)) * g 0
      + F.rotation * (f 1 * g 0 - f 0 * g 1) = pairing (linCoeff F f G p) (-(ν : ℂ) • G) g H := by
  simp [pairing, linCoeff, row, stream, coriolis, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

theorem turn_linCoeff (F : ShearFlow) (hF : F.Admissible) (h : ℝ × ℝ) (f : CVec) (G : CMat) {p : Point} (hp : p ∈ F.domain.region) :
    F.domain.turn (-h) (linCoeff F f G (F.domain.move h p)) = linCoeff F (F.domain.turn (-h) f) (F.domain.turnMat (-h) G) p := by
  have hb := LocalEq.sum_turn_base F hF h (F.domain.turn (-h) f) hp
  rw [F.domain.turn_turn_neg] at hb
  have hlin : ∀ (a b c : ℂ) (u v w : CVec), F.domain.turn (-h) (a • u - b • v + c • w)
      = a • F.domain.turn (-h) u - b • F.domain.turn (-h) v + c • F.domain.turn (-h) w := fun a b c u v w => by
    simp only [← turnL_apply, map_add, map_sub, map_smul]
  rw [linCoeff, hlin, LocalEq.base_move, hb, ← row_turnMat, turn_stream, turn_coriolis F hF, linCoeff]

/-! ## Integrable coefficients -/

section Integrable

variable {ι : Type*} [Fintype ι] {μ : Measure Point} [IsFiniteMeasure μ]

theorem memLp_component {w : Point → EuclideanSpace ℂ ι} (hw : MemLp w 2 μ) (i : ι) : MemLp (fun p => w p i) 2 μ :=
  (EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).comp_memLp' hw

theorem integrable_component {w : Point → EuclideanSpace ℂ ι} (hw : MemLp w 2 μ) (i : ι) : Integrable (fun p => w p i) μ :=
  (memLp_component hw i).integrable one_le_two

end Integrable

theorem integrable_base_mul (F : ShearFlow) (hF : F.Admissible) (R : ℝ) {a : Point → ℂ} (ha : IntegrableOn a (F.domain.window R)) :
    IntegrableOn (fun p => (F.base p : ℂ) * a p) (F.domain.window R) ∧
      ∀ j, IntegrableOn (fun p => a p * (partialD j F.base p : ℂ)) (F.domain.window R) := by
  have hms := (F.domain.isOpen_window R).measurableSet
  obtain ⟨S, -, hS⟩ := F.exists_base_region_bound hF
  obtain ⟨S', -, hS'⟩ := F.exists_gradient_bound hF
  refine ⟨Integrable.bdd_mul (c := S) ha ?_ ?_, fun j => Integrable.mul_bdd (c := S') ha ?_ ?_⟩
  · exact (Complex.continuous_ofReal.comp_continuousOn ((F.contDiffOn_base hF).continuousOn.mono
      (F.domain.window_subset_region R))).aestronglyMeasurable hms
  · refine ae_restrict_of_forall_mem hms fun p hp => ?_
    rw [Complex.norm_real]
    exact hS p (F.domain.window_subset_region R hp)
  · exact (Complex.continuous_ofReal.comp_continuousOn ((F.continuousOn_partialD_base hF j).mono
      (F.domain.window_subset_region R))).aestronglyMeasurable hms
  · refine ae_restrict_of_forall_mem hms fun p hp => ?_
    rw [Complex.norm_real]
    exact hS' p (F.domain.window_subset_region R hp) j

theorem integrableOn_linCoeff (F : ShearFlow) (hF : F.Admissible) {R : ℝ} {w : Point → CVec} {G : Point → CMat}
    (hw : MemLp w 2 (F.domain.windowMeasure R)) (hG : MemLp G 2 (F.domain.windowMeasure R)) (i : Fin 3) :
    IntegrableOn (fun p => linCoeff F (w p) (G p) p i) (F.domain.window R) := by
  have hwi : ∀ i, Integrable (fun p => w p i) (F.domain.windowMeasure R) := integrable_component hw
  have hGi : ∀ ji, Integrable (fun p => G p ji) (F.domain.windowMeasure R) := integrable_component hG
  have h₁ : IntegrableOn (fun p => -(F.base p : ℂ) * G p (0, i)) (F.domain.window R) :=
    (integrable_base_mul F hF R (hGi (0, i))).1.neg.congr (Eventually.of_forall fun p => (neg_mul _ _).symm)
  have h₂ : IntegrableOn (fun p => (∑ j, w p j * (partialD j F.base p : ℂ)) * stream i) (F.domain.window R) :=
    (integrable_finsetSum _ fun j _ => (integrable_base_mul F hF R (hwi j)).2 j).mul_const _
  have h₃ : IntegrableOn (fun p => (F.rotation : ℂ) * coriolis (w p) i) (F.domain.window R) := by
    refine Integrable.const_mul ?_ _
    fin_cases i
    · exact hwi 1
    · exact (hwi 0).neg
    · exact integrable_zero _ _ _
  exact (h₁.sub h₂).add h₃

/-! ## Local test fields -/

theorem trace_turnMat (C : Domain) (h : ℝ × ℝ) (G : CMat) : ∑ j, C.turnMat h G (j, j) = ∑ j, G (j, j) := by
  rw [LocalEq.turnMat_eq]
  exact LocalEq.trace_rotateMat _ _

theorem isLocalTest_mono {L' : ℝ} (hφ : IsLocalTest C L φ) (hL : L ≤ L') : IsLocalTest C L' φ where
  smooth := hφ.smooth
  divergence_eq_zero := hφ.divergence_eq_zero
  zero_near_walls := hφ.zero_near_walls
  zero_near_ends := by
    obtain ⟨l, hl, hz⟩ := hφ.zero_near_ends
    exact ⟨l, hl.trans_le hL, hz⟩

theorem isLocalTest_add (hφ : IsLocalTest C L φ) (hψ : IsLocalTest C L ψ) : IsLocalTest C L (φ + ψ) where
  smooth := hφ.smooth.add hψ.smooth
  divergence_eq_zero p := by
    simp only [gradientC_add hφ.smooth hψ.smooth, PiLp.add_apply, Finset.sum_add_distrib, hφ.divergence_eq_zero, hψ.divergence_eq_zero,
      add_zero]
  zero_near_walls := by
    obtain ⟨ρ, hρ, h₁⟩ := hφ.zero_near_walls
    obtain ⟨ρ', hρ', h₂⟩ := hψ.zero_near_walls
    refine ⟨max ρ ρ', max_lt hρ hρ', fun p hp => ?_⟩
    rw [Pi.add_apply, h₁ p ((le_max_left _ _).trans hp), h₂ p ((le_max_right _ _).trans hp), add_zero]
  zero_near_ends := by
    obtain ⟨l, hl, h₁⟩ := hφ.zero_near_ends
    obtain ⟨l', hl', h₂⟩ := hψ.zero_near_ends
    refine ⟨max l l', max_lt hl hl', fun p hp => ?_⟩
    rw [Pi.add_apply, h₁ p (hp.imp (le_max_left _ _).trans fun h => ⟨h.1, (le_max_left _ _).trans h.2⟩),
      h₂ p (hp.imp (le_max_right _ _).trans fun h => ⟨h.1, (le_max_right _ _).trans h.2⟩), add_zero]

theorem isLocalTest_smul (c : ℂ) (hφ : IsLocalTest C L φ) : IsLocalTest C L (c • φ) where
  smooth := hφ.smooth.const_smul c
  divergence_eq_zero p := by
    simp only [gradientC_smul hφ.smooth, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hφ.divergence_eq_zero, mul_zero]
  zero_near_walls := by
    obtain ⟨ρ, hρ, h₁⟩ := hφ.zero_near_walls
    exact ⟨ρ, hρ, fun p hp => by rw [Pi.smul_apply, h₁ p hp, smul_zero]⟩
  zero_near_ends := by
    obtain ⟨l, hl, h₁⟩ := hφ.zero_near_ends
    exact ⟨l, hl, fun p hp => by rw [Pi.smul_apply, h₁ p hp, smul_zero]⟩

theorem isLocalTest_seen (hφ : IsLocalTest C L φ) (c : ℝ × ℝ) : IsLocalTest C (L + (|c.1| + |c.2|)) (C.seen c φ) where
  smooth := contDiff_seen hφ.smooth
  divergence_eq_zero p := by
    rw [gradientC_seen hφ.smooth, Domain.seenMat, trace_turnMat, hφ.divergence_eq_zero]
  zero_near_walls := by
    obtain ⟨ρ, hρ, h₁⟩ := hφ.zero_near_walls
    exact ⟨ρ, hρ, fun p hp => by rw [Domain.seen, h₁ _ (by rwa [C.height_move]), turn_zero]⟩
  zero_near_ends := by
    obtain ⟨l, hl, h₁⟩ := hφ.zero_near_ends
    refine ⟨l + (|c.1| + |c.2|), by linarith, fun p hp => ?_⟩
    have key : ∀ a b : ℝ, |a| - |b| ≤ |a + b| := fun a b => by
      have := abs_sub_abs_le_abs_sub a (-b)
      rwa [abs_neg, sub_neg_eq_add] at this
    rw [Domain.seen, h₁ _ ?_, turn_zero]
    have h₂ := abs_nonneg c.1
    have h₃ := abs_nonneg c.2
    refine hp.imp (fun hp => ?_) fun hp => ⟨hp.1, ?_⟩
    · rw [move_fst]
      linarith [key p.1 c.1]
    · rw [move_snd_snd hp.1]
      linarith [key p.2.2 c.2, hp.2]

/-- One component is removed, one is kept, and the others are multiplied by numbers. -/
theorem exists_kill_one (hφ : IsLocalTest C L φ) {κ q : ℝ × ℝ} (hne : q ≠ κ) :
    ∃ L', L ≤ L' ∧ ∃ φ', IsLocalTest C L' φ' ∧ ∃ t : ℝ × ℝ → ℂ, t κ = 1 ∧ t q = 0 ∧
      ∀ q', C.IsWavevector q' → average C q' φ' = t q' • average C q' φ := by
  let d := q - κ
  have hd : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    have h₁ : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (sub_eq_zero.1 (Prod.ext h.1 h.2))
    rcases h₁ with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg d.2]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg d.1]
  let r := Real.pi / 2 / (d.1 ^ 2 + d.2 ^ 2)
  let c : ℝ × ℝ := (r * d.1, r * d.2)
  have hc : d.1 * c.1 + d.2 * c.2 = Real.pi / 2 := by
    simp only [c, r]
    field_simp
  have hI : phaseOf d c = Complex.I := by
    rw [phaseOf, hc, mul_comm]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hI' : phaseOf (-d) c = -Complex.I := by rw [← conj_phaseOf, hI, Complex.conj_I]
  have hlen : |(-c).1| + |(-c).2| = |c.1| + |c.2| := by simp
  have h₁ := isLocalTest_seen hφ c
  have h₂ := isLocalTest_seen hφ (-c)
  rw [hlen] at h₂
  refine ⟨L + (|c.1| + |c.2|), by linarith [abs_nonneg c.1, abs_nonneg c.2],
    (1 / 2 * phaseOf (-κ) c) • C.seen c φ + (1 / 2 * phaseOf κ c) • C.seen (-c) φ,
    isLocalTest_add (isLocalTest_smul _ h₁) (isLocalTest_smul _ h₂),
    fun q' => 1 / 2 * phaseOf (q' - κ) c + 1 / 2 * phaseOf (-(q' - κ)) c, ?_, ?_, fun q' hq' => ?_⟩
  · simp [phaseOf]
    norm_num
  · change 1 / 2 * phaseOf d c + 1 / 2 * phaseOf (-d) c = 0
    rw [hI, hI']
    ring
  · rw [average_add (isLocalTest_smul _ h₁) (isLocalTest_smul _ h₂), average_smul, average_smul, average_seen hφ hq', average_seen hφ hq',
      smul_smul, smul_smul, ← add_smul]
    congr 1
    change _ = 1 / 2 * phaseOf (q' - κ) c + 1 / 2 * phaseOf (-(q' - κ)) c
    rw [sub_eq_add_neg, neg_add, neg_neg, phaseOf_add_left, phaseOf_add_left, phaseOf_neg_right]
    ring

end ShearStability.Avg
