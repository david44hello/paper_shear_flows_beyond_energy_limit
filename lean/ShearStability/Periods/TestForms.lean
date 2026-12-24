-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.WinForm
public import ShearStability.Periods.WaveBasics
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Local test fields as bounded forms on the window
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-! ## Pairs in the window -/

section WinOf

variable {C : Domain} {L : ℝ} {w w' : Point → CVec} {G G' : Point → CMat}

theorem winOf_ae (hw : MemLp w 2 (C.windowMeasure L)) (hG : MemLp G 2 (C.windowMeasure L)) :
    (winOf C L w G).fst =ᵐ[C.windowMeasure L] w ∧ (winOf C L w G).snd =ᵐ[C.windowMeasure L] G := by
  rw [winOf, dif_pos ⟨hw, hG⟩]
  exact ⟨hw.coeFn_toLp, hG.coeFn_toLp⟩

theorem winPair_ext {V W : WinPair C L} (h1 : V.fst =ᵐ[C.windowMeasure L] W.fst) (h2 : V.snd =ᵐ[C.windowMeasure L] W.snd) : V = W :=
  (WithLp.ofLp_injective 2) (Prod.ext (Lp.ext h1) (Lp.ext h2))

theorem winOf_self (W : WinPair C L) : winOf C L W.fst W.snd = W :=
  winPair_ext (winOf_ae (Lp.memLp _) (Lp.memLp _)).1 (winOf_ae (Lp.memLp _) (Lp.memLp _)).2

theorem winOf_congr (hw : w =ᵐ[C.windowMeasure L] w') (hG : G =ᵐ[C.windowMeasure L] G') : winOf C L w G = winOf C L w' G' := by
  by_cases h : MemLp w 2 (C.windowMeasure L) ∧ MemLp G 2 (C.windowMeasure L)
  · have h' : MemLp w' 2 (C.windowMeasure L) ∧ MemLp G' 2 (C.windowMeasure L) :=
      ⟨(memLp_congr_ae hw).1 h.1, (memLp_congr_ae hG).1 h.2⟩
    exact winPair_ext ((winOf_ae h.1 h.2).1.trans (hw.trans (winOf_ae h'.1 h'.2).1.symm))
      ((winOf_ae h.1 h.2).2.trans (hG.trans (winOf_ae h'.1 h'.2).2.symm))
  · have h' : ¬ (MemLp w' 2 (C.windowMeasure L) ∧ MemLp G' 2 (C.windowMeasure L)) := fun h'' =>
      h ⟨(memLp_congr_ae hw).2 h''.1, (memLp_congr_ae hG).2 h''.2⟩
    rw [winOf, winOf, dif_neg h, dif_neg h']

theorem winOf_add (hw : MemLp w 2 (C.windowMeasure L)) (hG : MemLp G 2 (C.windowMeasure L)) (hw' : MemLp w' 2 (C.windowMeasure L))
    (hG' : MemLp G' 2 (C.windowMeasure L)) : winOf C L (w + w') (G + G') = winOf C L w G + winOf C L w' G' := by
  obtain ⟨a1, a2⟩ := winOf_ae (hw.add hw') (hG.add hG')
  obtain ⟨b1, b2⟩ := winOf_ae hw hG
  obtain ⟨c1, c2⟩ := winOf_ae hw' hG'
  refine winPair_ext ?_ ?_
  · filter_upwards [a1, b1, c1, Lp.coeFn_add (winOf C L w G).fst (winOf C L w' G').fst] with p h1 h2 h3 h4
    rw [h1, WithLp.add_fst, h4, Pi.add_apply, Pi.add_apply, h2, h3]
  · filter_upwards [a2, b2, c2, Lp.coeFn_add (winOf C L w G).snd (winOf C L w' G').snd] with p h1 h2 h3 h4
    rw [h1, WithLp.add_snd, h4, Pi.add_apply, Pi.add_apply, h2, h3]

theorem winOf_smul (c : ℂ) (hw : MemLp w 2 (C.windowMeasure L)) (hG : MemLp G 2 (C.windowMeasure L)) :
    winOf C L (c • w) (c • G) = c • winOf C L w G := by
  obtain ⟨a1, a2⟩ := winOf_ae (hw.const_smul c) (hG.const_smul c)
  obtain ⟨b1, b2⟩ := winOf_ae hw hG
  refine winPair_ext ?_ ?_
  · filter_upwards [a1, b1, Lp.coeFn_smul c (winOf C L w G).fst] with p h1 h2 h4
    rw [h1, WithLp.smul_fst, h4, Pi.smul_apply, Pi.smul_apply, h2]
  · filter_upwards [a2, b2, Lp.coeFn_smul c (winOf C L w G).snd] with p h1 h2 h4
    rw [h1, WithLp.smul_snd, h4, Pi.smul_apply, Pi.smul_apply, h2]

theorem winOf_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (w : ι → Point → CVec) (G : ι → Point → CMat)
    (hw : ∀ i ∈ s, MemLp (w i) 2 (C.windowMeasure L)) (hG : ∀ i ∈ s, MemLp (G i) 2 (C.windowMeasure L)) :
    winOf C L (fun p => ∑ i ∈ s, a i • w i p) (fun p => ∑ i ∈ s, a i • G i p) = ∑ i ∈ s, a i • winOf C L (w i) (G i) := by
  have h1 : (fun p => ∑ i ∈ s, a i • w i p) = ∑ i ∈ s, a i • w i := by ext p : 1; simp
  have h2 : (fun p => ∑ i ∈ s, a i • G i p) = ∑ i ∈ s, a i • G i := by ext p : 1; simp
  rw [h1, h2]
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := winOf_smul (C := C) (L := L) (w := 0) (G := 0) (0 : ℂ) MemLp.zero MemLp.zero
    simpa using h
  | insert i s hi ih =>
    have hw' := fun j hj => hw j (Finset.mem_insert_of_mem hj)
    have hG' := fun j hj => hG j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      winOf_add ((hw i (Finset.mem_insert_self _ _)).const_smul _) ((hG i (Finset.mem_insert_self _ _)).const_smul _)
        (memLp_finset_sum' s fun j hj => (hw' j hj).const_smul _) (memLp_finset_sum' s fun j hj => (hG' j hj).const_smul _),
      winOf_smul _ (hw i (Finset.mem_insert_self _ _)) (hG i (Finset.mem_insert_self _ _)),
      ih hw' hG' (by ext p : 1; simp) (by ext p : 1; simp)]

end WinOf

/-! ## Products with continuous functions -/

theorem conj_mul_dot {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℂ ι) :
    inner ℂ (WithLp.toLp 2 fun i => conj (x i) : EuclideanSpace ℂ ι) y = ∑ i, y i * x i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [RCLike.inner_apply]

theorem memLp_conjVec {ι : Type*} [Fintype ι] {μ : Measure Point} {a : Point → EuclideanSpace ℂ ι} (ha : MemLp a 2 μ) :
    MemLp (fun p => (WithLp.toLp 2 fun i => conj (a p i) : EuclideanSpace ℂ ι)) 2 μ := by
  have hc : Continuous fun x : EuclideanSpace ℂ ι => (WithLp.toLp 2 fun i => conj (x i) : EuclideanSpace ℂ ι) := by fun_prop
  refine ha.of_le (hc.comp_aestronglyMeasurable ha.aestronglyMeasurable) (Eventually.of_forall fun p => le_of_eq ?_)
  simp [EuclideanSpace.norm_eq]

theorem integrable_dot {ι : Type*} [Fintype ι] {μ : Measure Point} {w a : Point → EuclideanSpace ℂ ι} (hw : MemLp w 2 μ)
    (ha : MemLp a 2 μ) : Integrable (fun p => ∑ i, w p i * a p i) μ := by
  have h := L2.integrable_inner (𝕜 := ℂ) ((memLp_conjVec ha).toLp _) (hw.toLp _)
  refine h.congr ?_
  filter_upwards [(memLp_conjVec ha).coeFn_toLp, hw.coeFn_toLp] with p h1 h2
  rw [h1, h2, conj_mul_dot]

/-- Integration against a square integrable function is a bounded linear functional. -/
theorem exists_dotForm {ι : Type*} [Fintype ι] {μ : Measure Point} {a : Point → EuclideanSpace ℂ ι} (ha : MemLp a 2 μ) :
    ∃ ℓ : Lp (EuclideanSpace ℂ ι) 2 μ →L[ℂ] ℂ, ∀ f, ℓ f = ∫ p, ∑ i, f p i * a p i ∂μ := by
  refine ⟨innerSL ℂ ((memLp_conjVec ha).toLp _), fun f => ?_⟩
  rw [innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_conjVec ha).coeFn_toLp] with p h1
  rw [h1, conj_mul_dot]

/-- Multiplication by a bounded matrix is a bounded operator. -/
theorem exists_matrixOperator {μ : Measure Point} {m : Point → Fin 3 → Fin 3 → ℂ} (hm : ∀ l i, AEStronglyMeasurable (fun p => m p l i) μ)
    {S : ℝ} (hS0 : 0 ≤ S) (hS : ∀ᵐ p ∂μ, ∀ l i, ‖m p l i‖ ≤ S) :
    ∃ T : Lp CVec 2 μ →L[ℂ] Lp CVec 2 μ, ∀ f, T f =ᵐ[μ] fun p => WithLp.toLp 2 fun l => ∑ i, f p i * m p l i := by
  have hbound : ∀ (f : Point → CVec), ∀ᵐ p ∂μ, ‖(WithLp.toLp 2 fun l => ∑ i, f p i * m p l i : CVec)‖ ≤ 9 * S * ‖f p‖ := by
    intro f
    filter_upwards [hS] with p hp
    have hl : ∀ l, ‖∑ i, f p i * m p l i‖ ≤ 3 * S * ‖f p‖ := fun l => by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖f p i * m p l i‖ ≤ ∑ _i : Fin 3, ‖f p‖ * S := Finset.sum_le_sum fun i _ => by
            rw [norm_mul]
            exact mul_le_mul (PiLp.norm_apply_le _ _) (hp l i) (norm_nonneg _) (norm_nonneg _)
        _ = 3 * S * ‖f p‖ := by simp; ring
    have hnn : 0 ≤ S * ‖f p‖ := by positivity
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ∑ l, ‖∑ i, f p i * m p l i‖ ^ 2 ≤ ∑ _l : Fin 3, (3 * S * ‖f p‖) ^ 2 :=
          Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (hl l) 2
      _ ≤ (9 * S * ‖f p‖) ^ 2 := by simp; nlinarith [sq_nonneg (S * ‖f p‖)]
  have hfm : ∀ f : Lp CVec 2 μ, AEStronglyMeasurable (fun p => (WithLp.toLp 2 fun l => ∑ i, f p i * m p l i : CVec)) μ := by
    intro f
    refine (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable (AEMeasurable.aestronglyMeasurable (aemeasurable_pi_iff.2 fun l => ?_))
    refine AEStronglyMeasurable.aemeasurable (Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_)
    exact ((EuclideanSpace.proj i : CVec →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).mul (hm l i)
  have hmem : ∀ f : Lp CVec 2 μ, MemLp (fun p => (WithLp.toLp 2 fun l => ∑ i, f p i * m p l i : CVec)) 2 μ := fun f =>
    (Lp.memLp f).of_le_mul (hfm f) (hbound f)
  let T₀ : Lp CVec 2 μ →ₗ[ℂ] Lp CVec 2 μ :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)] with p h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4]
        ext l
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((hmem f).toLp _)] with p h1 h2 h4 h5
        rw [h1, RingHom.id_apply, h5, Pi.smul_apply, h2, h4]
        ext l
        simp [mul_assoc, Finset.mul_sum] }
  refine ⟨T₀.mkContinuous (9 * S) fun f => ?_, fun f => (hmem f).coeFn_toLp⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(hmem f).coeFn_toLp, hbound f] with p h1 h2
  exact (congrArg norm h1).trans_le h2

/-! ## The densities -/

/-- The factor of the field in the linearized operator tested with `φ`. -/
noncomputable def linVec (F : ShearFlow) (φ : Point → CVec) (p : Point) : CVec :=
  WithLp.toLp 2 fun j => -(partialD j F.base p : ℂ) * φ p 0
    + F.rotation * (if j = 1 then φ p 0 else if j = 0 then -φ p 1 else 0)

/-- The factor of the gradient in the linearized operator tested with `φ`. -/
noncomputable def linMat (F : ShearFlow) (φ : Point → CVec) (p : Point) : CMat :=
  WithLp.toLp 2 fun ji => -(if ji.1 = 0 then (F.base p : ℂ) * φ p ji.2 else 0)

theorem linDensity_eq (F : ShearFlow) (ν : ℝ) (φ : Point → CVec) (f : CVec) (G : CMat) (p : Point) :
    -ν * ∑ ji, G ji * gradientC φ p ji - F.base p * ∑ i, G (0, i) * φ p i
      - (∑ j, f j * (partialD j F.base p : ℂ)) * φ p 0 + F.rotation * (f 1 * φ p 0 - f 0 * φ p 1) =
    (∑ j, f j * linVec F φ p j + ∑ ji, G ji * linMat F φ p ji) - ν * ∑ ji, G ji * gradientC φ p ji := by
  simp only [linVec, linMat, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
    Fin.reduceEq]
  ring

theorem convDensity_eq (φ : Point → CVec) (f g : CVec) (p : Point) :
    ∑ l, ∑ i, f i * conj (g l) * gradientC φ p (l, i) =
      inner ℂ g (WithLp.toLp 2 fun l => ∑ i, f i * gradientC φ p (l, i) : CVec) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RCLike.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem continuous_gradientC {φ : Point → CVec} (hφ : ContDiff ℝ ∞ φ) : Continuous (gradientC φ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ji => ?_)
  have h : ContDiff ℝ 1 fun p => φ p ji.2 := ((contDiff_piLp 2).1 hφ ji.2).of_le (by exact_mod_cast le_top)
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

theorem ShearFlow.exists_base_region_bound (F : ShearFlow) (hF : F.Admissible) : ∃ S, 0 ≤ S ∧ ∀ p ∈ F.domain.region, |F.base p| ≤ S := by
  obtain ⟨S, hS⟩ := F.domain.isCompact_profileInterval.exists_bound_of_continuousOn (F.contDiffOn_profile hF).continuousOn
  refine ⟨max S 0, le_max_right _ _, fun p hp => ?_⟩
  rw [F.base_eq]
  exact (hS _ (F.domain.mapsTo_wallCoord hp)).trans (le_max_left _ _)

instance (C : Domain) (L : ℝ) : IsFiniteMeasure (C.windowMeasure L) := by
  have h : MemLp (fun _ : Point => (1 : ℝ)) 2 (C.windowMeasure L) := memLp_window_of_continuous C L continuous_const
  exact (memLp_const_iff (by norm_num) (by norm_num)).1 h |>.resolve_left (by norm_num) |> fun h => ⟨h⟩

variable {F : ShearFlow} {L : ℝ} {φ : Point → CVec}

theorem memLp_linVec (hF : F.Admissible) (hφ : Continuous φ) : MemLp (linVec F φ) 2 (F.domain.windowMeasure L) := by
  obtain ⟨S, hS0, hS⟩ := F.exists_gradient_bound hF
  refine MemLp.of_eval_piLp fun j => ?_
  have hc : ∀ i, MemLp (fun p => φ p i) 2 (F.domain.windowMeasure L) := fun i =>
    memLp_window_of_continuous _ _ ((EuclideanSpace.proj i : CVec →L[ℂ] ℂ).continuous.comp hφ)
  have hm : AEStronglyMeasurable (fun p => (partialD j F.base p : ℂ)) (F.domain.windowMeasure L) :=
    (Complex.continuous_ofReal.comp_continuousOn ((F.continuousOn_partialD_base hF j).mono
      (F.domain.window_subset_region L))).aestronglyMeasurable (F.domain.isOpen_window L).measurableSet
  have h1 : MemLp (fun p => -(partialD j F.base p : ℂ) * φ p 0) 2 (F.domain.windowMeasure L) := by
    refine (hc 0).of_le_mul (c := S) (hm.neg.mul (hc 0).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (F.domain.isOpen_window L).measurableSet] with p hp
    rw [norm_mul, norm_neg, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hS p (F.domain.window_subset_region L hp) j) (norm_nonneg _)
  have h2 : MemLp (fun p => (F.rotation : ℂ) * (if j = 1 then φ p 0 else if j = 0 then -φ p 1 else 0)) 2 (F.domain.windowMeasure L) := by
    refine MemLp.const_mul ?_ _
    split_ifs
    · exact hc 0
    · exact (hc 1).neg
    · exact MemLp.zero
  exact h1.add h2

theorem memLp_linMat (hF : F.Admissible) (hφ : Continuous φ) : MemLp (linMat F φ) 2 (F.domain.windowMeasure L) := by
  obtain ⟨S, hS0, hS⟩ := F.exists_base_region_bound hF
  refine MemLp.of_eval_piLp fun ji => ?_
  have hc : MemLp (fun p => φ p ji.2) 2 (F.domain.windowMeasure L) :=
    memLp_window_of_continuous _ _ ((EuclideanSpace.proj ji.2 : CVec →L[ℂ] ℂ).continuous.comp hφ)
  have hm : AEStronglyMeasurable (fun p => (F.base p : ℂ)) (F.domain.windowMeasure L) :=
    (Complex.continuous_ofReal.comp_continuousOn ((F.contDiffOn_base hF).continuousOn.mono
      (F.domain.window_subset_region L))).aestronglyMeasurable (F.domain.isOpen_window L).measurableSet
  refine MemLp.neg ?_
  split_ifs
  · refine hc.of_le_mul (c := S) (hm.mul hc.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (F.domain.isOpen_window L).measurableSet] with p hp
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hS p (F.domain.window_subset_region L hp)) (norm_nonneg _)
  · exact MemLp.zero

theorem memLp_gradientC {C : Domain} (hφ : ContDiff ℝ ∞ φ) : MemLp (gradientC φ) 2 (C.windowMeasure L) :=
  memLp_window_of_continuous _ _ (continuous_gradientC hφ)

/-! ## Local test fields vanish outside the window -/

theorem IsLocalTest.eq_zero {C : Domain} (hφ : IsLocalTest C L φ) {p : Point} (hp : p ∈ {p | C.height p < 1} \ C.window L) :
    φ p = 0 ∧ gradientC φ p = 0 := by
  obtain ⟨l, hl, hz⟩ := hφ.zero_near_ends
  have hout : l < |p.1| ∨ (¬ C.IsPipe ∧ l < |p.2.2|) := by
    by_contra hcon
    push Not at hcon
    exact hp.2 ⟨hcon.1.trans_lt hl, hp.1, fun h => (hcon.2 h).trans_lt hl⟩
  have hev : φ =ᶠ[𝓝 p] fun _ => 0 := by
    rcases hout with h | ⟨h1, h2⟩
    · have : ∀ᶠ q : Point in 𝓝 p, l < |q.1| := (isOpen_lt continuous_const (by fun_prop)).mem_nhds h
      exact this.mono fun q hq => hz q (Or.inl hq.le)
    · have : ∀ᶠ q : Point in 𝓝 p, l < |q.2.2| := (isOpen_lt continuous_const (by fun_prop)).mem_nhds h2
      exact this.mono fun q hq => hz q (Or.inr ⟨h1, hq.le⟩)
  refine ⟨hev.self_of_nhds, ?_⟩
  ext ji
  have h2 : (fun q => φ q ji.2) =ᶠ[𝓝 p] fun _ => 0 := hev.mono fun q hq => by simp only [hq]; rfl
  change fderiv ℝ (fun q => φ q ji.2) p (axis ji.1) = 0
  rw [h2.fderiv_eq]
  simp

theorem IsLocalTest.setIntegral_eq {C : Domain} (hφ : IsLocalTest C L φ) {g : Point → ℂ}
    (hg : ∀ p, φ p = 0 → gradientC φ p = 0 → g p = 0) : ∫ p in {p | C.height p < 1}, g p = ∫ p, g p ∂C.windowMeasure L := by
  refine setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_lt C.continuous_height.measurable measurable_const)
    (C.window_subset_region L) fun p hp => ?_
  exact hg p (hφ.eq_zero hp).1 (hφ.eq_zero hp).2

/-! ## The three functionals as bounded forms -/

theorem IsLocalTest.exists_pairForm {C : Domain} (hφ : IsLocalTest C L φ) :
    ∃ ℓ : WinPair C L →L[ℂ] ℂ, ∀ w G, MemLp w 2 (C.windowMeasure L) → MemLp G 2 (C.windowMeasure L) →
      pairTest C φ w = ℓ (winOf C L w G) := by
  obtain ⟨ℓ, hℓ⟩ := exists_dotForm (memLp_window_of_continuous C L hφ.smooth.continuous)
  refine ⟨ℓ.comp (WithLp.fstL 2 ℂ _ _), fun w G hw hG => ?_⟩
  rw [pairTest, hφ.setIntegral_eq fun p h _ => by simp [h]]
  refine Eq.trans ?_ (hℓ (winOf C L w G).fst).symm
  refine integral_congr_ae ?_
  filter_upwards [(winOf_ae hw hG).1] with p hp
  rw [hp]

theorem IsLocalTest.exists_linForm (hF : F.Admissible) (hφ : IsLocalTest F.domain L φ) :
    ∃ ℓ₀ ℓ₁ : WinPair F.domain L →L[ℂ] ℂ, ∀ (ν : ℝ) w G, MemLp w 2 (F.domain.windowMeasure L) →
      MemLp G 2 (F.domain.windowMeasure L) →
        linTest F ν φ w G = ℓ₀ (winOf F.domain L w G) - ν * ℓ₁ (winOf F.domain L w G) := by
  have m1 := memLp_linVec (L := L) hF hφ.smooth.continuous
  have m2 := memLp_linMat (L := L) hF hφ.smooth.continuous
  have m3 := memLp_gradientC (C := F.domain) (L := L) hφ.smooth
  obtain ⟨a, ha⟩ := exists_dotForm m1
  obtain ⟨b, hb⟩ := exists_dotForm m2
  obtain ⟨d, hd⟩ := exists_dotForm m3
  refine ⟨a.comp (WithLp.fstL 2 ℂ _ _) + b.comp (WithLp.sndL 2 ℂ _ _), d.comp (WithLp.sndL 2 ℂ _ _), fun ν w G hw hG => ?_⟩
  obtain ⟨e1, e2⟩ := winOf_ae hw hG
  rw [linTest, hφ.setIntegral_eq fun p h h' => by simp [h, h']]
  simp only [linDensity_eq]
  have s1 := integral_sub ((integrable_dot hw m1).add (integrable_dot hG m2)) ((integrable_dot hG m3).const_mul (ν : ℂ))
  have s2 := integral_add (integrable_dot hw m1) (integrable_dot hG m2)
  simp only [Pi.add_apply] at s1 s2
  rw [s1, s2, integral_const_mul]
  have r1 : a (winOf F.domain L w G).fst = ∫ p, ∑ j, w p j * linVec F φ p j ∂F.domain.windowMeasure L := by
    rw [ha]; exact integral_congr_ae (e1.mono fun p hp => by simp only [hp])
  have r2 : b (winOf F.domain L w G).snd = ∫ p, ∑ j, G p j * linMat F φ p j ∂F.domain.windowMeasure L := by
    rw [hb]; exact integral_congr_ae (e2.mono fun p hp => by simp only [hp])
  have r3 : d (winOf F.domain L w G).snd = ∫ p, ∑ j, G p j * gradientC φ p j ∂F.domain.windowMeasure L := by
    rw [hd]; exact integral_congr_ae (e2.mono fun p hp => by simp only [hp])
  rw [← r1, ← r2, ← r3]
  rfl

theorem IsLocalTest.exists_convForm {C : Domain} (hφ : IsLocalTest C L φ) :
    ∃ T : WinPair C L →L[ℂ] WinPair C L, ∀ w G w' G', MemLp w 2 (C.windowMeasure L) → MemLp G 2 (C.windowMeasure L) →
      MemLp w' 2 (C.windowMeasure L) → MemLp G' 2 (C.windowMeasure L) →
        convTest C φ w w' = inner ℂ (winOf C L w' G') (T (winOf C L w G)) := by
  have hcont := continuous_gradientC hφ.smooth
  obtain ⟨S, hS0, hS⟩ : ∃ S, 0 ≤ S ∧ ∀ᵐ p ∂C.windowMeasure L, ∀ l i, ‖gradientC φ p (l, i)‖ ≤ S := by
    have hsub : C.window L ⊆ Icc (-(max L 1)) (max L 1) ×ˢ Icc (-(max L 1)) (max L 1) ×ˢ Icc (-(max L 1)) (max L 1) := by
      intro p hp
      have h1 : |p.1| ≤ max L 1 := hp.1.le.trans (le_max_left _ _)
      have hcoord : |p.2.1| ≤ 1 ∧ (C.IsPipe → |p.2.2| ≤ 1) := by
        have hh := hp.2.1
        cases C with
        | channel _ _ => exact ⟨le_of_lt hh, fun h => h.elim⟩
        | infiniteChannel => exact ⟨le_of_lt hh, fun h => h.elim⟩
        | pipe _ =>
          have h2 : p.2.1 ^ 2 + p.2.2 ^ 2 < 1 := sqrt_lt_one_iff.1 hh
          exact ⟨abs_le_one_iff_mul_self_le_one.2 (by nlinarith), fun _ => abs_le_one_iff_mul_self_le_one.2 (by nlinarith)⟩
        | infinitePipe =>
          have h2 : p.2.1 ^ 2 + p.2.2 ^ 2 < 1 := sqrt_lt_one_iff.1 hh
          exact ⟨abs_le_one_iff_mul_self_le_one.2 (by nlinarith), fun _ => abs_le_one_iff_mul_self_le_one.2 (by nlinarith)⟩
      have h2 : |p.2.1| ≤ max L 1 := hcoord.1.trans (le_max_right _ _)
      have h3 : |p.2.2| ≤ max L 1 := by
        by_cases hpipe : C.IsPipe
        · exact (hcoord.2 hpipe).trans (le_max_right _ _)
        · exact (hp.2.2 hpipe).le.trans (le_max_left _ _)
      exact ⟨abs_le.1 h1, abs_le.1 h2, abs_le.1 h3⟩
    obtain ⟨S, hS⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
      (f := gradientC φ) hcont.continuousOn
    refine ⟨max S 0, le_max_right _ _, ?_⟩
    filter_upwards [ae_restrict_mem (C.isOpen_window L).measurableSet] with p hp l i
    exact (PiLp.norm_apply_le _ _).trans ((hS p (hsub hp)).trans (le_max_left _ _))
  obtain ⟨T, hT⟩ := exists_matrixOperator (μ := C.windowMeasure L) (m := fun p l i => gradientC φ p (l, i))
    (fun l i => ((EuclideanSpace.proj (l, i) : CMat →L[ℂ] ℂ).continuous.comp hcont).aestronglyMeasurable) hS0 hS
  let E := WithLp.prodContinuousLinearEquiv 2 ℂ (Lp CVec 2 (C.windowMeasure L)) (Lp CMat 2 (C.windowMeasure L))
  let R : WinPair C L →L[ℂ] WinPair C L := E.symm.toContinuousLinearMap.comp ((T.comp (WithLp.fstL 2 ℂ _ _)).prod 0)
  refine ⟨R, fun w G w' G' hw hG hw' hG' => ?_⟩
  have h1 : inner ℂ (winOf C L w' G') (R (winOf C L w G)) = inner ℂ (winOf C L w' G').fst (T (winOf C L w G).fst) := by
    rw [WithLp.prod_inner_apply]
    refine (congrArg _ (?_ : _ = (0 : ℂ))).trans (add_zero _)
    exact inner_zero_right _
  rw [h1, L2.inner_def, convTest, hφ.setIntegral_eq fun p _ h => by simp [h]]
  refine integral_congr_ae ?_
  filter_upwards [(winOf_ae hw hG).1, (winOf_ae hw' hG').1, hT (winOf C L w G).fst] with p e1 e2 e3
  rw [convDensity_eq, e2, e3, e1]

end ShearStability
