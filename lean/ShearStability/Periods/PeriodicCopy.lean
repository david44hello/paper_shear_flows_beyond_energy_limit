-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Components
public import ShearStability.Periods.DomainForms
public import ShearStability.Periods.FreeTest
public import ShearStability.Periods.Motion
public import ShearStability.Periods.TestForms

/-!
# A test field without periods and its copy with large periods

A test field of the channel or pipe without periods has compact support. Repeated with periods that are larger than its support and the window, it is
a test field of a domain with periods, and the two fields look the same from all places.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C : Domain} {L : ℝ}

theorem gradientC_sub_right (f : Point → CVec) (σ q : Point) : gradientC (fun p => f (p - σ)) q = gradientC f (q - σ) := by
  ext ⟨j, i⟩
  simp only [gradientC, partialDC, sub_eq_add_neg]
  rw [fderiv_comp_add_right (f := fun x => f x i) (-σ)]

theorem winOf_zero (C : Domain) (L : ℝ) : winOf C L 0 0 = 0 :=
  (winOf_congr (Lp.coeFn_zero _ _ _).symm (Lp.coeFn_zero _ _ _).symm).trans (winOf_self (0 : WinPair C L))

theorem ae_mem_window (C : Domain) (L : ℝ) : ∀ᵐ p ∂C.windowMeasure L, p ∈ C.window L :=
  ae_restrict_mem (C.isOpen_window L).measurableSet

/-- Two test fields that agree up to a shift near the window look the same. -/
theorem testWin_congr {φ φ' : Point → Vec} {h h' : ℝ × ℝ} {σ : Point} (hturn : C.turn (-h') = C.turn (-h))
    (hturnMat : C.turnMat (-h') = C.turnMat (-h)) (hmove : ∀ p, C.move h' p = C.move h p - σ)
    (hev : ∀ p ∈ C.window L, ∀ᶠ q in 𝓝 (C.move h p), φ' q = φ (q - σ)) : testWin C L φ' h = testWin C L φ h' := by
  refine winOf_congr ?_ ?_
  · filter_upwards [ae_mem_window C L] with p hp
    simp only [Domain.seen, hturn, hmove, (hev p hp).self_of_nhds]
  · filter_upwards [ae_mem_window C L] with p hp
    simp only [Domain.seenMat, hturnMat, hmove]
    rw [LocalEq.gradientC_congr (χ := fun q => toC (φ (q - σ))) ((hev p hp).mono fun q hq => by rw [hq]),
      gradientC_sub_right (fun q => toC (φ q)) σ _]

theorem toC_zero : toC 0 = 0 := by
  ext i
  simp [toC]

/-- A test field that vanishes near the window is not seen. -/
theorem testWin_eq_zero {φ : Point → Vec} {h : ℝ × ℝ} (hev : ∀ p ∈ C.window L, ∀ᶠ q in 𝓝 (C.move h p), φ q = 0) :
    testWin C L φ h = 0 := by
  refine (winOf_congr ?_ ?_).trans (winOf_zero C L)
  · filter_upwards [ae_mem_window C L] with p hp
    rw [Domain.seen, (hev p hp).self_of_nhds, toC_zero, Pi.zero_apply]
    exact norm_eq_zero.1 ((C.norm_turn _ _).trans norm_zero)
  · filter_upwards [ae_mem_window C L] with p hp
    rw [Domain.seenMat, LocalEq.gradientC_eq_zero ((hev p hp).mono fun q hq => by rw [hq, toC_zero]), Pi.zero_apply]
    exact norm_eq_zero.1 ((C.norm_turnMat _ _).trans norm_zero)

/-- Integrals over the places of two domains agree if the fields look the same up to a shift of the places. -/
theorem integral_places_copy {D D' : Domain} {φ φ' : Point → Vec} {s : ℝ × ℝ} (hsub : D'.places ⊆ D.places)
    (hpre : (fun h => h - s) ⁻¹' D.places = D.places) (heq : ∀ h ∈ D'.places, testWin C L φ' h = testWin C L φ (h - s))
    (hzero : ∀ h, h ∈ D.places → h ∉ D'.places → testWin C L φ (h - s) = 0) (Φ : WinPair C L → ℝ) (hΦ : Φ 0 = 0) :
    ∫ h in D.places, Φ (testWin C L φ h) = ∫ h in D'.places, Φ (testWin C L φ' h) := by
  have hmp : MeasurePreserving (fun h : ℝ × ℝ => h - s) volume volume := measurePreserving_sub_right volume s
  have hemb : MeasurableEmbedding (fun h : ℝ × ℝ => h - s) := (MeasurableEquiv.subRight s).measurableEmbedding
  rw [← hmp.setIntegral_preimage_emb hemb, hpre, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero D.measurableSet_places hsub
    fun h hh => by rw [hzero h hh.1 hh.2, hΦ]]
  exact setIntegral_congr_fun D'.measurableSet_places fun h hh => by simp only [heq h hh]

theorem Domain.move_fst (C : Domain) (h : ℝ × ℝ) (p : Point) : (C.move h p).1 = p.1 + h.1 := by
  cases C <;> simp [Domain.move, rotatePoint]

theorem Domain.move_snd_snd (hC : ¬ C.IsPipe) (h : ℝ × ℝ) (p : Point) : (C.move h p).2.2 = p.2.2 + h.2 := by
  cases C <;> first | exact absurd trivial hC | simp [Domain.move]

/-- The translates of the interval of periods, seen from the middle, are far away. -/
theorem far_of_int_ne_zero {A R l x : ℝ} (hA : R + l < A / 2) (hl : 0 ≤ l) (hR : 0 ≤ R) (h₁ : -l < x) (h₂ : x < A + l) {n : ℤ} (hn : n ≠ 0) :
    R < |x + n * A - A / 2| := by
  have hA0 : 0 < A := by linarith
  rcases lt_or_gt_of_ne hn with h | h
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    have := mul_le_mul_of_nonneg_right hn' hA0.le
    rw [lt_abs]
    right
    linarith
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hn' hA0.le
    rw [lt_abs]
    left
    linarith

/-- A place outside the interval of periods, seen from the middle, is far away. -/
theorem far_of_notMem {A R l x h : ℝ} (hA : R + l < A / 2) (hx : |x| < l) (hh : h ∉ Ioc 0 A) : R < |x + (h - A / 2)| := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
  rw [mem_Ioc, not_and_or, not_lt, not_le] at hh
  rw [lt_abs]
  rcases hh with hh | hh
  · right; linarith
  · left; linarith

/-- **A test field without periods has a copy with large periods that looks the same from all places.** -/
theorem exists_periodic_copy {D : Domain} (hper : ¬ D.IsPeriodic) (hk : D.IsPipe ↔ C.IsPipe) (L : ℝ) {φ : Point → Vec}
    (hφ : IsTestField D φ) : ∃ D' : Domain, D'.PosPeriods ∧ D'.IsPeriodic ∧ (D'.IsPipe ↔ C.IsPipe) ∧ ∃ φ', IsTestField D' φ' ∧
      ∀ Φ : WinPair C L → ℝ, Φ 0 = 0 → ∫ h in D.places, Φ (testWin C L φ h) = ∫ h in D'.places, Φ (testWin C L φ' h) := by
  have hc : HasCompactSupport φ := by
    cases D <;> first | exact absurd trivial hper | exact hφ.repeats
  obtain ⟨R₀, hR₀⟩ := hc.isBounded.exists_norm_le
  set R := max R₀ 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  have hfar : ∀ q : Point, R < |q.1| ∨ R < |q.2.2| → ∀ᶠ q' in 𝓝 q, φ q' = 0 := fun q hq => by
    have h1 : IsOpen {q : Point | R < |q.1|} := isOpen_lt continuous_const continuous_fst.abs
    have h2 : IsOpen {q : Point | R < |q.2.2|} := isOpen_lt continuous_const continuous_snd.snd.abs
    have hopen : IsOpen {q : Point | R < |q.1| ∨ R < |q.2.2|} := h1.union h2
    filter_upwards [hopen.mem_nhds hq] with q' hq'
    by_contra hne
    have hb := (hR₀ q' (subset_tsupport _ hne)).trans (le_max_left R₀ 0)
    exact hq'.elim (fun h => absurd (h.trans_le (LocalEq.abs_fst_le q')) (not_lt.2 hb))
      fun h => absurd (h.trans_le (LocalEq.abs_snd_snd_le q')) (not_lt.2 hb)
  set A := 2 * (R + |L|) + 1 with hA
  have hl : 0 ≤ |L| := abs_nonneg L
  have hA0 : 0 < A := by positivity
  have hA2 : R + |L| < A / 2 := by linarith
  have hL : ∀ x, |x| < L → |x| < |L| := fun x hx => hx.trans_le (le_abs_self L)
  have hrange : ∀ {x a : ℝ}, |x| < |L| → a ∈ Ioc 0 A → -|L| < x + a ∧ x + a < A + |L| := fun {x a} hx ha => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hsmooth : ∀ σ : Point, ContDiff ℝ ∞ fun q => φ (q - σ) := fun σ => hφ.smooth.comp (contDiff_id.sub contDiff_const)
  have hsupp : ∀ σ : Point, HasCompactSupport fun q => φ (q - σ) := fun σ => hc.comp_homeomorph (Homeomorph.subRight σ)
  have hdiv : ∀ σ p : Point, divergence (fun q => φ (q - σ)) p = 0 := fun σ p => by
    have h := LocalEq.gradient_translate φ (-σ) p
    simp only [← sub_eq_add_neg] at h
    rw [divergence_eq_sum_gradient, h]
    exact hφ.divergence_eq_zero _
  obtain ⟨ρ, hρ, hwall⟩ := hφ.zero_near_walls
  by_cases hp : D.IsPipe
  · -- the pipe
    have hD : D = .infinitePipe := by cases D <;> first | rfl | exact absurd trivial hper | exact hp.elim
    subst hD
    have hCp := hk.1 hp
    set σ : Point := (A / 2, 0, 0) with hσ
    refine ⟨.pipe A, hA0, trivial, by simpa [Domain.IsPipe] using hCp, LocalEq.repeated (fun n : ℤ => ((n * A, 0, 0) : Point)) fun q => φ (q - σ),
      LocalEq.isTestField_repeated (LocalEq.tiling_pipe hA0) (hsmooth σ) (hsupp σ) (hdiv σ) ⟨ρ, hρ, fun p hp => hwall _ ?_⟩,
      integral_places_copy (s := (A / 2, 0)) ?_ ?_ ?_ ?_⟩
    · simpa [Domain.height, hσ] using hp
    · exact prod_mono (subset_univ _) Subset.rfl
    · ext h; simp [Domain.places]
    · intro h hh
      refine testWin_congr (σ := σ) ?_ ?_ ?_ fun p hpw => ?_
      · cases C <;> first | exact hCp.elim | (funext f; simp [Domain.turn])
      · cases C <;> first | exact hCp.elim | (funext f; simp [Domain.turnMat])
      · intro p
        cases C <;> first | exact hCp.elim | (ext <;> simp [Domain.move, rotatePoint, hσ]; ring)
      · obtain ⟨h₁, h₂⟩ := hrange (hL _ hpw.1) hh.1
        have hopen : IsOpen {q : Point | -|L| < q.1 ∧ q.1 < A + |L|} :=
          (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
        filter_upwards [hopen.mem_nhds (x := C.move h p) (by rw [mem_setOf_eq, C.move_fst]; exact ⟨h₁, h₂⟩)] with q hq
        rw [LocalEq.repeated, tsum_eq_single (0 : ℤ)]
        · congr 1
          ext <;> simp
        · intro n hn
          refine (hfar _ (Or.inl ?_)).self_of_nhds
          simpa [hσ] using far_of_int_ne_zero hA2 hl hR0 hq.1 hq.2 hn
    · intro h hh hh'
      refine testWin_eq_zero fun p hpw => hfar _ (Or.inl ?_)
      rw [C.move_fst]
      exact far_of_notMem hA2 (hL _ hpw.1) fun h1 => hh' ⟨h1, hh.2⟩
  · -- the channel
    have hD : D = .infiniteChannel := by cases D <;> first | rfl | exact absurd trivial hper | exact absurd trivial hp
    subst hD
    have hCp : ¬ C.IsPipe := fun h => hp (hk.2 h)
    set σ : Point := (A / 2, 0, A / 2) with hσ
    refine ⟨.channel A A, ⟨hA0, hA0⟩, trivial, by simpa [Domain.IsPipe] using hCp,
      LocalEq.repeated (fun n : ℤ × ℤ => ((n.1 * A, 0, n.2 * A) : Point)) fun q => φ (q - σ),
      LocalEq.isTestField_repeated (LocalEq.tiling_channel hA0 hA0) (hsmooth σ) (hsupp σ) (hdiv σ) ⟨ρ, hρ, fun p hp => hwall _ ?_⟩,
      integral_places_copy (s := (A / 2, A / 2)) ?_ ?_ ?_ ?_⟩
    · simpa [Domain.height, hσ] using hp
    · exact subset_univ _
    · rfl
    · intro h hh
      refine testWin_congr (σ := σ) ?_ ?_ ?_ fun p hpw => ?_
      · cases C <;> first | exact absurd trivial hCp | rfl
      · cases C <;> first | exact absurd trivial hCp | rfl
      · intro p
        cases C <;> first | exact absurd trivial hCp | (ext <;> simp [Domain.move, hσ] <;> ring)
      · obtain ⟨h₁, h₂⟩ := hrange (hL _ hpw.1) hh.1
        obtain ⟨h₃, h₄⟩ := hrange (hL _ (hpw.2.2 hCp)) hh.2
        have ho₁ : IsOpen {q : Point | -|L| < q.1 ∧ q.1 < A + |L|} :=
          (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
        have ho₂ : IsOpen {q : Point | -|L| < q.2.2 ∧ q.2.2 < A + |L|} :=
          (isOpen_lt continuous_const continuous_snd.snd).inter (isOpen_lt continuous_snd.snd continuous_const)
        have hopen : IsOpen {q : Point | (-|L| < q.1 ∧ q.1 < A + |L|) ∧ -|L| < q.2.2 ∧ q.2.2 < A + |L|} := ho₁.inter ho₂
        filter_upwards [hopen.mem_nhds (x := C.move h p) (by
          rw [mem_setOf_eq, C.move_fst, Domain.move_snd_snd hCp]; exact ⟨⟨h₁, h₂⟩, h₃, h₄⟩)] with q hq
        rw [LocalEq.repeated, tsum_eq_single (0 : ℤ × ℤ)]
        · congr 1
          ext <;> simp
        · intro n hn
          refine (hfar _ ?_).self_of_nhds
          by_cases hn1 : n.1 = 0
          · have hn2 : n.2 ≠ 0 := fun h2 => hn (Prod.ext hn1 h2)
            right
            simpa [hσ] using far_of_int_ne_zero hA2 hl hR0 hq.2.1 hq.2.2 hn2
          · left
            simpa [hσ] using far_of_int_ne_zero hA2 hl hR0 hq.1.1 hq.1.2 hn1
    · intro h _ hh'
      refine testWin_eq_zero fun p hpw => hfar _ ?_
      rw [C.move_fst, Domain.move_snd_snd hCp]
      by_cases h1 : h.1 ∈ Ioc 0 A
      · right
        exact far_of_notMem hA2 (hL _ (hpw.2.2 hCp)) fun h2 => hh' ⟨h1, h2⟩
      · left
        exact far_of_notMem hA2 (hL _ hpw.1) h1

end ShearStability
