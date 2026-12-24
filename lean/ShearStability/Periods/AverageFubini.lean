-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.AverageField
public import ShearStability.Periods.FreeTest

/-!
# Coefficients with one wavevector see a local test field only through one component

The integral over the flow region of a local test field and its gradient against such coefficients is the integral over the piece of length one of
the component with the opposite wavevector against the same coefficients.
-/

@[expose] public section

namespace ShearStability.Avg

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C : Domain} {k : ℝ × ℝ} {L : ℝ} {φ : Point → CVec}

/-! ## The rotations preserve products -/

theorem sum_turn (C : Domain) (h : ℝ × ℝ) (a b : CVec) : ∑ i, C.turn h a i * C.turn h b i = ∑ i, a i * b i := by
  have h₁ := LocalEq.sum_rotateVec (-LocalEq.angle C h) a (C.turn h b)
  rw [neg_neg, ← LocalEq.turn_eq, LocalEq.turn_eq C h b, rotateVec_neg_rotateVec] at h₁
  rw [LocalEq.turn_eq C h b]
  exact h₁

theorem sum_turnMat (C : Domain) (h : ℝ × ℝ) (A B : CMat) : ∑ ji, C.turnMat h A ji * C.turnMat h B ji = ∑ ji, A ji * B ji := by
  let row : CMat → Fin 3 → CVec := fun M j => WithLp.toLp 2 fun i => M (j, i)
  let col : CMat → Fin 3 → CVec := fun M i => WithLp.toLp 2 fun j => C.turn h (row M j) i
  have h₁ : ∀ M j i, C.turnMat h M (j, i) = C.turn h (col M i) j := fun M j i => by
    rw [Domain.turnMat_apply, Domain.turn_apply]
    refine Finset.sum_congr rfl fun j' _ => ?_
    change _ = (C.entry h j j' : ℂ) * C.turn h (row M j') i
    rw [Domain.turn_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ => by push_cast; ring
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  simp only [h₁, sum_turn]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => sum_turn C h (row A j) (row B j)

/-! ## Bounds in a window -/

theorem exists_bound_window (C : Domain) (R : ℝ) {E : Type*} [NormedAddCommGroup E] {b : Point → E} (hb : Continuous b) :
    ∃ c, ∀ p ∈ C.window R, ‖b p‖ ≤ c := by
  have hK : IsCompact (Icc (-|R|) |R| ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-(|R| + 1)) (|R| + 1) : Set Point) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
  refine ⟨c, fun p hp => hc p ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hp
  have hR := le_abs_self R
  refine ⟨abs_le.1 (h₁.le.trans hR), ?_⟩
  by_cases hC : C.IsPipe
  · obtain ⟨hy, hz⟩ := LocalEq.abs_le_height_pipe hC p
    exact ⟨abs_le.1 (hy.trans h₂.le), abs_le.1 (by linarith [abs_nonneg R])⟩
  · rw [LocalEq.abs_le_height_channel hC] at h₂
    exact ⟨abs_le.1 h₂.le, abs_le.1 (by linarith [h₃ hC])⟩

theorem integrableOn_mul_continuous {R : ℝ} {a b : Point → ℂ} (ha : IntegrableOn a (C.window R)) (hb : Continuous b) :
    IntegrableOn (fun p => a p * b p) (C.window R) := by
  obtain ⟨c, hc⟩ := exists_bound_window C R hb
  exact Integrable.mul_bdd (c := c) ha hb.aestronglyMeasurable (ae_restrict_of_forall_mem (C.isOpen_window R).measurableSet hc)

/-- A coefficient on the piece of length one times a continuous function that is zero for the places far away. -/
theorem integrable_coeff {a : Point → ℂ} (ha : IntegrableOn a C.unitCell) {b : Point × (ℝ × ℝ) → ℂ} (hb : Continuous b) {R : ℝ}
    (h0 : ∀ p ∈ C.unitCell, ∀ h, Far C R h → b (p, h) = 0) :
    Integrable (fun q => a q.1 * b q) ((volume.restrict C.unitCell).prod (volume.restrict C.allPlaces)) := by
  have hK : IsCompact ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ frame R : Set (Point × (ℝ × ℝ))) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod (isCompact_frame R)
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
  have hcell : ∀ p ∈ C.unitCell, p ∈ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 : Set Point) := fun p hp => by
    obtain ⟨h₁, h₂, h₃⟩ := hp
    refine ⟨⟨by linarith [h₁.1], h₁.2.le⟩, ?_⟩
    by_cases hC : C.IsPipe
    · obtain ⟨hy, hz⟩ := LocalEq.abs_le_height_pipe hC p
      exact ⟨abs_le.1 (hy.trans h₂.le), abs_le.1 (hz.trans h₂.le)⟩
    · rw [LocalEq.abs_le_height_channel hC] at h₂
      exact ⟨abs_le.1 h₂.le, by linarith [(h₃ hC).1], (h₃ hC).2.le⟩
  have hg : Integrable ((near C R).indicator fun _ => c) (volume.restrict C.allPlaces) := by
    refine (integrable_indicator_iff (measurableSet_near C R)).2 (integrableOn_const ?_)
    exact ((Measure.restrict_apply_le _ _).trans_lt
      ((measure_mono (near_subset C R)).trans_lt (isCompact_frame R).measure_lt_top)).ne
  refine (ha.norm.mul_prod hg).mono' (ha.aestronglyMeasurable.comp_fst.mul hb.aestronglyMeasurable) ?_
  have hmem : ∀ᵐ q ∂(volume.restrict C.unitCell).prod (volume.restrict C.allPlaces), q ∈ C.unitCell ×ˢ C.allPlaces := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (C.measurableSet_unitCell.prod (measurableSet_allPlaces C))
  filter_upwards [hmem] with q hq
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases hf : Far C R q.2
  · rw [show b q = 0 from h0 q.1 hq.1 q.2 hf, norm_zero]
    exact le_of_eq (indicator_of_notMem (fun hn => hn.2 hf) _).symm
  · have hn : q.2 ∈ near C R := ⟨hq.2, hf⟩
    rw [indicator_of_mem hn]
    exact hc q ⟨hcell _ hq.1, near_subset C R hn⟩

/-! ## The coefficients of the average -/

/-- A component of the test field seen from `h`, with the phase factor. -/
noncomputable def vecPart (C : Domain) (k : ℝ × ℝ) (φ : Point → CVec) (i : Fin 3) (q : Point × (ℝ × ℝ)) : ℂ :=
  conj (phaseOf k q.2) * C.seen q.2 φ q.1 i

/-- A component of the gradient of the test field seen from `h`, with the phase factor. -/
noncomputable def matPart (C : Domain) (k : ℝ × ℝ) (φ : Point → CVec) (ji : Fin 3 × Fin 3) (q : Point × (ℝ × ℝ)) : ℂ :=
  conj (phaseOf k q.2) * C.seenMat q.2 (gradientC φ) q.1 ji

theorem continuous_vecPart (hφ : IsLocalTest C L φ) (i : Fin 3) : Continuous (vecPart C k φ i) :=
  ((contDiff_piLp 2).1 (contDiff_integrand hφ.smooth) i).continuous

theorem continuous_matPart (hφ : IsLocalTest C L φ) (ji : Fin 3 × Fin 3) : Continuous (matPart C k φ ji) := by
  obtain ⟨j, i⟩ := ji
  have he : ∀ i j, Continuous fun q : Point × (ℝ × ℝ) => (C.entry (-q.2) i j : ℂ) := fun i j =>
    Complex.continuous_ofReal.comp ((contDiff_entry C i j).continuous.comp (by fun_prop : Continuous fun q : Point × (ℝ × ℝ) => -q.2))
  have hg : ∀ ji, Continuous fun q : Point × (ℝ × ℝ) => gradientC φ (C.move q.2 q.1) ji := fun ji =>
    (EuclideanSpace.proj ji : CMat →L[ℂ] ℂ).continuous.comp ((continuous_gradientC hφ.smooth).comp (continuous_move_uncurry C))
  have hdef : matPart C k φ (j, i) = fun q => conj (phaseOf k q.2) *
      ∑ j', ∑ i', ((C.entry (-q.2) j j' : ℂ) * (C.entry (-q.2) i i' : ℂ)) * gradientC φ (C.move q.2 q.1) (j', i') := by
    funext q
    rw [matPart, Domain.seenMat, Domain.turnMat_apply]
    simp only [Complex.ofReal_mul]
  rw [hdef]
  refine ((contDiff_phaseOf k).continuous.comp continuous_snd).mul ?_
  exact continuous_finsetSum _ fun j' _ => continuous_finsetSum _ fun i' _ => ((he j j').mul (he i i')).mul (hg (j', i'))

theorem size_le_one {p : Point} (hp : p ∈ C.unitCell) : |p.1| ≤ 1 ∧ |p.2.2| ≤ 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := hp
  refine ⟨abs_le.2 ⟨by linarith [h₁.1], h₁.2.le⟩, ?_⟩
  by_cases hC : C.IsPipe
  · exact (LocalEq.abs_le_height_pipe hC p).2.trans h₂.le
  · exact abs_le.2 ⟨by linarith [(h₃ hC).1], (h₃ hC).2.le⟩

theorem vecPart_far (hφ : IsLocalTest C L φ) (i : Fin 3) (p : Point) (hp : p ∈ C.unitCell) (h : ℝ × ℝ) (hh : Far C (L + 1) h) :
    vecPart C k φ i (p, h) = 0 := by
  rw [vecPart, seen_far hφ (size_le_one hp) hh, PiLp.zero_apply, mul_zero]

theorem matPart_far (hφ : IsLocalTest C L φ) (ji : Fin 3 × Fin 3) (p : Point) (hp : p ∈ C.unitCell) (h : ℝ × ℝ) (hh : Far C (L + 1) h) :
    matPart C k φ ji (p, h) = 0 := by
  rw [matPart, seenMat_far hφ (size_le_one hp) hh, PiLp.zero_apply, mul_zero]

theorem integrableOn_vecPart (hφ : IsLocalTest C L φ) (i : Fin 3) {p : Point} (hp : p ∈ C.unitCell) :
    IntegrableOn (fun h => vecPart C k φ i (p, h)) C.allPlaces :=
  integrableOn_places ((continuous_vecPart hφ i).comp (by fun_prop)) (vecPart_far hφ i p hp)

theorem integrableOn_matPart (hφ : IsLocalTest C L φ) (ji : Fin 3 × Fin 3) {p : Point} (hp : p ∈ C.unitCell) :
    IntegrableOn (fun h => matPart C k φ ji (p, h)) C.allPlaces :=
  integrableOn_places ((continuous_matPart hφ ji).comp (by fun_prop)) (matPart_far hφ ji p hp)

/-! ## The main formula -/

/-- The product of the coefficients `a` and `b` with a field and its gradient. -/
noncomputable def pairing (a : CVec) (b : CMat) (f : CVec) (G : CMat) : ℂ := ∑ i, a i * f i + ∑ ji, b ji * G ji

variable {α : Point → CVec} {β : Point → CMat}

theorem integrableOn_pairing (hφ : IsLocalTest C L φ) (hα : ∀ R i, IntegrableOn (fun p => α p i) (C.window R))
    (hβ : ∀ R ji, IntegrableOn (fun p => β p ji) (C.window R)) :
    IntegrableOn (fun p => pairing (α p) (β p) (φ p) (gradientC φ p)) C.region := by
  have h₁ : IntegrableOn (fun p => pairing (α p) (β p) (φ p) (gradientC φ p)) (C.window L) := by
    refine Integrable.add (integrable_finsetSum _ fun i _ => ?_) (integrable_finsetSum _ fun ji _ => ?_)
    · exact integrableOn_mul_continuous (hα L i) ((EuclideanSpace.proj i : CVec →L[ℂ] ℂ).continuous.comp hφ.smooth.continuous)
    · exact integrableOn_mul_continuous (hβ L ji) ((EuclideanSpace.proj ji : CMat →L[ℂ] ℂ).continuous.comp (continuous_gradientC hφ.smooth))
  refine h₁.of_forall_diff_eq_zero C.isOpen_region.measurableSet fun p hp => ?_
  obtain ⟨e₁, e₂⟩ := hφ.eq_zero hp
  simp [pairing, e₁, e₂]

theorem integral_pairing (hφ : IsLocalTest C L φ) (hα : ∀ R i, IntegrableOn (fun p => α p i) (C.window R))
    (hβ : ∀ R ji, IntegrableOn (fun p => β p ji) (C.window R))
    (hαk : ∀ h, ∀ᵐ p ∂volume.restrict C.region, C.seen h α p = conj (phaseOf k h) • α p)
    (hβk : ∀ h, ∀ᵐ p ∂volume.restrict C.region, C.seenMat h β p = conj (phaseOf k h) • β p) :
    ∫ p in C.region, pairing (α p) (β p) (φ p) (gradientC φ p) =
      ∫ p in C.unitCell, pairing (α p) (β p) (average C k φ p) (gradientC (average C k φ) p) := by
  let T : Point × (ℝ × ℝ) → ℂ := fun q => ∑ i, α q.1 i * vecPart C k φ i q + ∑ ji, β q.1 ji * matPart C k φ ji q
  have hsub : C.unitCell ⊆ C.region := fun p hp => hp.2.1
  have hT : Integrable T ((volume.restrict C.unitCell).prod (volume.restrict C.allPlaces)) := by
    refine Integrable.add (integrable_finsetSum _ fun i _ => ?_) (integrable_finsetSum _ fun ji _ => ?_)
    · exact integrable_coeff (a := fun p => α p i) ((hα 1 i).mono_set C.unitCell_subset_window) (continuous_vecPart hφ i) (vecPart_far hφ i)
    · exact integrable_coeff (a := fun p => β p ji) ((hβ 1 ji).mono_set C.unitCell_subset_window) (continuous_matPart hφ ji) (matPart_far hφ ji)
  have h₁ : ∀ h, ∫ p in C.unitCell, pairing (α (C.move h p)) (β (C.move h p)) (φ (C.move h p)) (gradientC φ (C.move h p))
      = ∫ p in C.unitCell, T (p, h) := fun h => by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hαk h), ae_restrict_of_ae_restrict_of_subset hsub (hβk h)] with p h₂ h₃
    rw [pairing, ← sum_turn C (-h), ← sum_turnMat C (-h)]
    change ∑ i, C.seen h α p i * C.seen h φ p i + ∑ ji, C.seenMat h β p ji * C.seenMat h (gradientC φ) p ji = _
    rw [h₂, h₃]
    simp only [T, vecPart, matPart, PiLp.smul_apply, smul_eq_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  have hV : (C.turnVol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (turnVol_pos C).ne'
  have h₄ : ∀ p ∈ C.unitCell, ∫ h in C.allPlaces, T (p, h)
      = C.turnVol * pairing (α p) (β p) (average C k φ p) (gradientC (average C k φ) p) := fun p hp => by
    have i₁ : ∀ i ∈ Finset.univ, IntegrableOn (fun h => α p i * vecPart C k φ i (p, h)) C.allPlaces := fun i _ =>
      (integrableOn_vecPart hφ i hp).const_mul _
    have i₂ : ∀ ji ∈ Finset.univ, IntegrableOn (fun h => β p ji * matPart C k φ ji (p, h)) C.allPlaces := fun ji _ =>
      (integrableOn_matPart hφ ji hp).const_mul _
    simp only [T]
    rw [integral_add (integrable_finsetSum _ i₁) (integrable_finsetSum _ i₂), integral_finsetSum _ i₁, integral_finsetSum _ i₂, pairing,
      mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · rw [integral_const_mul, average_apply hφ, mul_left_comm (C.turnVol : ℂ), mul_inv_cancel_left₀ hV]
      rfl
    · rw [integral_const_mul, gradientC_average_apply hφ, mul_left_comm (C.turnVol : ℂ), mul_inv_cancel_left₀ hV]
      rfl
  have h₅ := integral_places_unitCell C (integrableOn_pairing hφ hα hβ)
  simp only [h₁] at h₅
  rw [← integral_integral_swap (f := fun p h => T (p, h)) hT, setIntegral_congr_fun C.measurableSet_unitCell h₄, integral_const_mul] at h₅
  exact (mul_left_cancel₀ hV h₅).symm

end ShearStability.Avg
