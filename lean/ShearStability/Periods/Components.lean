-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.WaveBasics
public import ShearStability.Periods.BoxAverage
public import ShearStability.Periods.NearWave
public import ShearStability.Periods.ToC
public import ShearStability.Periods.TorusParseval
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# The components of a periodic test field
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-- The periods in the two long directions. The angle in the pipe has the period `2π`. -/
noncomputable def Domain.period₁ : Domain → ℝ
  | .channel Lx _ => Lx
  | .pipe Lx => Lx
  | .infiniteChannel => 0
  | .infinitePipe => 0

noncomputable def Domain.period₂ : Domain → ℝ
  | .channel _ Lz => Lz
  | .pipe _ => 2 * Real.pi
  | .infiniteChannel => 0
  | .infinitePipe => 0

/-- The wavevectors of a domain with periods. -/
noncomputable def Domain.latticeVector (D : Domain) (n : ℤ × ℤ) : ℝ × ℝ :=
  (2 * Real.pi * n.1 / D.period₁, 2 * Real.pi * n.2 / D.period₂)

variable {C D : Domain}

theorem isWavevector_latticeVector (hper : D.IsPeriodic) (hk : D.IsPipe ↔ C.IsPipe) (n : ℤ × ℤ) :
    C.IsWavevector (D.latticeVector n) := by
  change C.IsPipe → ∃ m : ℤ, (D.latticeVector n).2 = (m : ℝ)
  intro hC
  have hpipe : D.IsPipe := hk.mpr hC
  cases D with
  | channel Lx Lz =>
      exact False.elim hpipe
  | pipe Lx =>
      refine ⟨n.2, ?_⟩
      change 2 * Real.pi * (n.2 : ℝ) / (2 * Real.pi) = (n.2 : ℝ)
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hpi] <;> ring
  | infiniteChannel =>
      exact False.elim hpipe
  | infinitePipe =>
      exact False.elim hper

/-- A test field seen from the place `h`, in the window. -/
noncomputable def testWin (C : Domain) (L : ℝ) (φ : Point → Vec) (h : ℝ × ℝ) : WinPair C L :=
  winOf C L (C.seen h fun p => toC (φ p)) (C.seenMat h (gradientC fun p => toC (φ p)))

private noncomputable def windowLp {E : Type*} [NormedAddCommGroup E]
    (C : Domain) (L : ℝ) (g : (ℝ × ℝ) × Point → E) (hg : Continuous g)
    (h : ℝ × ℝ) : Lp E 2 (C.windowMeasure L) :=
  (memLp_window_of_continuous C L
    (show Continuous (fun p : Point => g (h, p)) from
      hg.comp (continuous_const.prodMk continuous_id))).toLp (fun p => g (h, p))

private theorem componentWindow_isOpen (C : Domain) (L : ℝ) :
    IsOpen (C.window L) := by
  have hh : Continuous (fun p : Point => C.height p) := by
    cases C <;> dsimp only [Domain.height] <;> fun_prop
  have hx : IsOpen {p : Point | |p.1| < L} :=
    isOpen_lt continuous_fst.abs continuous_const
  have hy : IsOpen {p : Point | C.height p < 1} :=
    isOpen_lt hh continuous_const
  have hz : IsOpen {p : Point | |p.2.2| < L} :=
    isOpen_lt continuous_snd.snd.abs continuous_const
  by_cases hp : C.IsPipe
  · have heq : C.window L =
        {p : Point | |p.1| < L} ∩ {p : Point | C.height p < 1} := by
      ext p
      simp [Domain.window, hp]
    rw [heq]
    exact hx.inter hy
  · have heq : C.window L =
        {p : Point | |p.1| < L} ∩
          ({p : Point | C.height p < 1} ∩ {p : Point | |p.2.2| < L}) := by
      ext p
      simp [Domain.window, hp]
    rw [heq]
    exact hx.inter (hy.inter hz)

private theorem component_abs_pair_le_one {y z : ℝ}
    (h : Real.sqrt (y ^ 2 + z ^ 2) < 1) :
    |y| ≤ 1 ∧ |z| ≤ 1 := by
  have ht :
      0 < (1 - Real.sqrt (y ^ 2 + z ^ 2)) *
        (1 + Real.sqrt (y ^ 2 + z ^ 2)) :=
    mul_pos (sub_pos.mpr h) (by positivity)
  have hs : y ^ 2 + z ^ 2 < 1 := by
    nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg y) (sq_nonneg z))]
  constructor
  · rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg z, sq_nonneg (y - 1), sq_nonneg (y + 1)]
  · rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg y, sq_nonneg (z - 1), sq_nonneg (z + 1)]

private theorem componentWindow_compact_superset (C : Domain) (L : ℝ) :
    ∃ K : Set Point, IsCompact K ∧ C.window L ⊆ K := by
  let R : ℝ := |L| + 1
  have hLR : L ≤ R := by
    dsimp [R]
    linarith [le_abs_self L]
  have h1R : 1 ≤ R := by
    dsimp [R]
    linarith [abs_nonneg L]
  let K : Set Point := Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)
  refine ⟨K, isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), ?_⟩
  intro p hp
  change |p.1| < L ∧ C.height p < 1 ∧
    (¬ C.IsPipe → |p.2.2| < L) at hp
  rcases hp with ⟨hx, hy, hz⟩
  have hxR : |p.1| ≤ R := (le_of_lt hx).trans hLR
  have hcross : |p.2.1| ≤ R ∧ |p.2.2| ≤ R := by
    cases C with
    | channel Lx Lz =>
        have hy' : |p.2.1| < 1 := hy
        have hz' : |p.2.2| < L := hz (by simp [Domain.IsPipe])
        exact ⟨(le_of_lt hy').trans h1R, (le_of_lt hz').trans hLR⟩
    | pipe Lx =>
        have hy' : Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2) < 1 := hy
        obtain ⟨hy1, hz1⟩ := component_abs_pair_le_one hy'
        exact ⟨hy1.trans h1R, hz1.trans h1R⟩
    | infiniteChannel =>
        have hy' : |p.2.1| < 1 := hy
        have hz' : |p.2.2| < L := hz (by simp [Domain.IsPipe])
        exact ⟨(le_of_lt hy').trans h1R, (le_of_lt hz').trans hLR⟩
    | infinitePipe =>
        have hy' : Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2) < 1 := hy
        obtain ⟨hy1, hz1⟩ := component_abs_pair_le_one hy'
        exact ⟨hy1.trans h1R, hz1.trans h1R⟩
  change p.1 ∈ Icc (-R) R ∧
    (p.2.1 ∈ Icc (-R) R ∧ p.2.2 ∈ Icc (-R) R)
  exact ⟨abs_le.mp hxR, abs_le.mp hcross.1, abs_le.mp hcross.2⟩

/-- The zero-limit seminorm form of dominated convergence. -/
private theorem tendsto_eLpNorm_zero_of_memLp_bound {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Point} (f : ℕ → Point → E)
    (hf : ∀ n, MemLp (f n) 2 μ)
    (b : Point → ℝ) (hb : MemLp b 2 μ)
    (hbound : ∀ n, ∀ᵐ p ∂μ, ‖f n p‖ ≤ b p)
    (hlim : ∀ᵐ p ∂μ, Tendsto (fun n => f n p) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hpow : Continuous (fun x : ℝ≥0∞ => x ^ (2 : ℝ)) :=
    ENNReal.continuous_rpow_const
  have hbfin : (∫⁻ p, ‖b p‖ₑ ^ (2 : ℝ) ∂μ) < (⊤ : ℝ≥0∞) := by
    have h := hb.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (by norm_num) (by norm_num) hb.aestronglyMeasurable] at h
    simpa using h
  have hmeas :
      ∀ n, AEMeasurable (fun p => ‖f n p‖ₑ ^ (2 : ℝ)) μ := by
    intro n
    first
    | exact hpow.measurable.comp_aemeasurable
        (hf n).aestronglyMeasurable.enorm
    | have hn : AEMeasurable (fun p => ‖f n p‖) μ :=
        (hf n).aestronglyMeasurable.norm.aemeasurable
      have he := ENNReal.continuous_ofReal.measurable.comp_aemeasurable hn
      simpa only [ofReal_norm_eq_enorm] using
        hpow.measurable.comp_aemeasurable he
  have hdom :
      ∀ n, ∀ᵐ p ∂μ, ‖f n p‖ₑ ^ (2 : ℝ) ≤ ‖b p‖ₑ ^ (2 : ℝ) := by
    intro n
    filter_upwards [hbound n] with p hp
    have hn : ‖f n p‖ ≤ ‖b p‖ := by
      simpa only [Real.norm_eq_abs] using hp.trans (le_abs_self (b p))
    have he : ‖f n p‖ₑ ≤ ‖b p‖ₑ := by
      simpa only [ofReal_norm_eq_enorm] using ENNReal.ofReal_le_ofReal hn
    exact ENNReal.rpow_le_rpow he (by norm_num)
  have hpoint :
      ∀ᵐ p ∂μ,
        Tendsto (fun n => ‖f n p‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
    filter_upwards [hlim] with p hp
    have he : Tendsto (fun n => ‖f n p‖ₑ) atTop (𝓝 0) := by
      have hn :
          Tendsto (fun n => ENNReal.ofReal ‖f n p‖) atTop
            (𝓝 (ENNReal.ofReal ‖(0 : E)‖)) :=
        (ENNReal.continuous_ofReal.tendsto ‖(0 : E)‖).comp hp.norm
      have hn₀ :
          Tendsto (fun n => ENNReal.ofReal ‖f n p‖) atTop (𝓝 0) := by
        simpa only [norm_zero, ENNReal.ofReal_zero] using hn
      have hfun :
          (fun n => ENNReal.ofReal ‖f n p‖) =
            (fun n => ‖f n p‖ₑ) := by
        funext n
        exact ofReal_norm_eq_enorm _
      rw [← hfun]
      exact hn₀
    have hz : (0 : ℝ≥0∞) ^ (2 : ℝ) = 0 := by norm_num
    have ht :
        Tendsto (fun n => ‖f n p‖ₑ ^ (2 : ℝ)) atTop
          (𝓝 ((0 : ℝ≥0∞) ^ (2 : ℝ))) :=
      (hpow.tendsto 0).comp he
    rw [hz] at ht
    exact ht
  have hint :
      Tendsto (fun n => ∫⁻ p, ‖f n p‖ₑ ^ (2 : ℝ) ∂μ) atTop
        (𝓝 (∫⁻ _p : Point, (0 : ℝ≥0∞) ∂μ)) :=
    tendsto_lintegral_of_dominated_convergence'
      (fun p => ‖b p‖ₑ ^ (2 : ℝ)) hmeas hdom hbfin.ne hpoint
  have hint₀ :
      Tendsto (fun n => ∫⁻ p, ‖f n p‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using hint
  have hhalf : Continuous (fun x : ℝ≥0∞ => x ^ (1 / (2 : ℝ))) :=
    ENNReal.continuous_rpow_const
  have heq (n : ℕ) :
      eLpNorm (f n) 2 μ =
        (∫⁻ p, ‖f n p‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (by norm_num) (by norm_num) (hf n).aestronglyMeasurable]
    norm_num
  have hz : (0 : ℝ≥0∞) ^ (1 / (2 : ℝ)) = 0 := by norm_num
  have hroot :
      Tendsto
        (fun n => (∫⁻ p, ‖f n p‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)))
        atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / (2 : ℝ)))) :=
    (hhalf.tendsto 0).comp hint₀
  rw [hz] at hroot
  have hfun :
      (fun n => eLpNorm (f n) 2 μ) =
        (fun n => (∫⁻ p, ‖f n p‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) :=
    funext heq
  rw [hfun]
  exact hroot

/-- The measure-theoretic dominated-convergence step, independent of window geometry. -/
private theorem tendsto_toLp_of_memLp_bound {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Point} (f : ℕ → Point → E) (f₀ : Point → E)
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (b : Point → ℝ) (hb : MemLp b 2 μ)
    (hbound : ∀ n, ∀ᵐ p ∂μ, ‖f n p‖ ≤ b p)
    (hlim : ∀ᵐ p ∂μ, Tendsto (fun n => f n p) atTop (𝓝 (f₀ p))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hf₀.toLp f₀)) := by
  have hbound₀ : ∀ᵐ p ∂μ, ‖f₀ p‖ ≤ b p := by
    filter_upwards [ae_all_iff.mpr hbound, hlim] with p hp hplim
    exact le_of_tendsto hplim.norm (Filter.Eventually.of_forall hp)
  have hdiffLp : ∀ n, MemLp (fun p => f n p - f₀ p) 2 μ := by
    intro n
    exact (hf n).sub hf₀
  have hdom : MemLp (fun p => 2 * b p) 2 μ := by
    have hadd : MemLp (fun p => b p + b p) 2 μ := hb.add hb
    simpa only [two_mul] using hadd
  have hdiffbound :
      ∀ n, ∀ᵐ p ∂μ, ‖f n p - f₀ p‖ ≤ 2 * b p := by
    intro n
    filter_upwards [hbound n, hbound₀] with p hn hzero
    calc
      ‖f n p - f₀ p‖ ≤ ‖f n p‖ + ‖f₀ p‖ := norm_sub_le _ _
      _ ≤ b p + b p := add_le_add hn hzero
      _ = 2 * b p := (two_mul (b p)).symm
  have hdiffLim :
      ∀ᵐ p ∂μ, Tendsto (fun n => f n p - f₀ p) atTop (𝓝 0) := by
    filter_upwards [hlim] with p hp
    simpa only [sub_self] using hp.sub
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => f₀ p) atTop (𝓝 (f₀ p)))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  exact tendsto_eLpNorm_zero_of_memLp_bound
    (fun n p => f n p - f₀ p) hdiffLp
    (fun p => 2 * b p) hdom hdiffbound hdiffLim

/-- A jointly continuous family is continuous in `L²` on a fixed bounded window. -/
private theorem continuous_windowLp {E : Type*} [NormedAddCommGroup E]
    (C : Domain) (L : ℝ) (g : (ℝ × ℝ) × Point → E) (hg : Continuous g) :
    Continuous (windowLp C L g hg) := by
  have hseq (u : ℕ → ℝ × ℝ) (h₀ : ℝ × ℝ)
      (hu : Tendsto u atTop (𝓝 h₀)) :
      Tendsto (fun n => windowLp C L g hg (u n)) atTop
        (𝓝 (windowLp C L g hg h₀)) := by
    obtain ⟨K, hK, hwindow⟩ := componentWindow_compact_superset C L
    have hcompact : IsCompact (insert h₀ (Set.range u) ×ˢ K) :=
      hu.isCompact_insert_range.prod hK
    obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hg.continuousOn
    have hf (h : ℝ × ℝ) :
        MemLp (fun p : Point => g (h, p)) 2 (C.windowMeasure L) :=
      memLp_window_of_continuous C L
        (hg.comp (continuous_const.prodMk continuous_id))
    have hb : MemLp (fun _ : Point => M) 2 (C.windowMeasure L) :=
      memLp_window_of_continuous C L continuous_const
    have hbound :
        ∀ n, ∀ᵐ p ∂(C.windowMeasure L), ‖g (u n, p)‖ ≤ M := by
      intro n
      filter_upwards [ae_restrict_mem (componentWindow_isOpen C L).measurableSet]
        with p hp
      exact hM (u n, p) ⟨Or.inr ⟨n, rfl⟩, hwindow hp⟩
    have hpoint (p : Point) :
        Continuous (fun h : ℝ × ℝ => g (h, p)) :=
      hg.comp (continuous_id.prodMk continuous_const)
    have hlim :
        ∀ᵐ p ∂(C.windowMeasure L),
          Tendsto (fun n => g (u n, p)) atTop (𝓝 (g (h₀, p))) :=
      Filter.Eventually.of_forall fun p => ((hpoint p).tendsto h₀).comp hu
    simpa only [windowLp] using
      tendsto_toLp_of_memLp_bound
        (fun n p => g (u n, p)) (fun p => g (h₀, p))
        (fun n => hf (u n)) (hf h₀) (fun _ => M) hb hbound hlim
  apply continuous_iff_seqContinuous.mpr
  intro a b hab
  first
  | exact hseq a b hab
  | exact hseq b a hab

private theorem continuous_winOf_of_jointly_continuous
    (C : Domain) (L : ℝ)
    (w : (ℝ × ℝ) × Point → CVec) (G : (ℝ × ℝ) × Point → CMat)
    (hw : Continuous w) (hG : Continuous G) :
    Continuous (fun h => winOf C L (fun p => w (h, p)) (fun p => G (h, p))) := by
  have hpair :
      Continuous (fun h =>
        WithLp.toLp 2 (windowLp C L w hw h, windowLp C L G hG h)) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp
      ((continuous_windowLp C L w hw).prodMk (continuous_windowLp C L G hG))
  convert hpair using 1
  funext h
  have hw' : MemLp (fun p => w (h, p)) 2 (C.windowMeasure L) :=
    memLp_window_of_continuous C L
      (hw.comp (continuous_const.prodMk continuous_id))
  have hG' : MemLp (fun p => G (h, p)) 2 (C.windowMeasure L) :=
    memLp_window_of_continuous C L
      (hG.comp (continuous_const.prodMk continuous_id))
  dsimp only [winOf]
  rw [dif_pos ⟨hw', hG'⟩]
  rfl

private theorem contDiff_toC_of_smooth {φ : Point → Vec}
    (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun p => toC (φ p)) := by
  let e : Fin 3 → CVec := fun i => WithLp.toLp 2 (Pi.single i (1 : ℂ))
  have hcoord (i : Fin 3) : ContDiff ℝ ∞ (fun p => φ p i) :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff.comp hφ
  have hs : ContDiff ℝ ∞ (fun p =>
      (φ p 0) • e 0 + (φ p 1) • e 1 + (φ p 2) • e 2) :=
    (((hcoord 0).smul contDiff_const).add
      ((hcoord 1).smul contDiff_const)).add
      ((hcoord 2).smul contDiff_const)
  convert hs using 1
  funext p
  ext i : 1
  fin_cases i <;> simp [toC, e]

private theorem continuous_gradientC_of_smooth {φ : Point → CVec}
    (hφ : ContDiff ℝ ∞ φ) : Continuous (gradientC φ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ji => ?_)
  have hcoord : ContDiff ℝ ∞ (fun p => φ p ji.2) :=
    ((EuclideanSpace.proj ji.2 : CVec →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hφ
  have h : ContDiff ℝ 1 (fun p => φ p ji.2) :=
    hcoord.of_le (by exact_mod_cast le_top)
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem continuous_move_joint (C : Domain) :
    Continuous (fun q : (ℝ × ℝ) × Point => C.move q.1 q.2) := by
  cases C <;> dsimp only [Domain.move, rotatePoint] <;> fun_prop

private theorem continuous_rotEntry (i j : Fin 3) :
    Continuous (fun a : ℝ => rotEntry a i j) := by
  fin_cases i <;> fin_cases j <;> simp [rotEntry] <;> fun_prop

private theorem continuous_rotateVec_comp {X : Type*} [TopologicalSpace X]
    {a : X → ℝ} {f : X → CVec} (ha : Continuous a) (hf : Continuous f) :
    Continuous (fun x => rotateVec (a x) (f x)) := by
  have hi (i : Fin 3) : Continuous (fun x => f x i) :=
    (EuclideanSpace.proj i : CVec →L[ℂ] ℂ).continuous.comp hf
  have hc : Continuous (fun x => (Real.cos (a x) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp ha)
  have hs : Continuous (fun x => (Real.sin (a x) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp ha)
  unfold rotateVec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous (fun x => f x 0)
    exact hi 0
  · change Continuous (fun x =>
      (Real.cos (a x) : ℂ) * f x 1 - (Real.sin (a x) : ℂ) * f x 2)
    exact (hc.mul (hi 1)).sub (hs.mul (hi 2))
  · change Continuous (fun x =>
      (Real.sin (a x) : ℂ) * f x 1 + (Real.cos (a x) : ℂ) * f x 2)
    exact (hs.mul (hi 1)).add (hc.mul (hi 2))

private theorem continuous_turn_comp {X : Type*} [TopologicalSpace X]
    (C : Domain) {h : X → ℝ × ℝ} {w : X → CVec}
    (hh : Continuous h) (hw : Continuous w) :
    Continuous (fun x => C.turn (h x) (w x)) := by
  cases C <;> dsimp only [Domain.turn]
  all_goals
    first
    | exact hw
    | exact continuous_rotateVec_comp (continuous_snd.comp hh) hw

private theorem continuous_turnMat_comp {X : Type*} [TopologicalSpace X]
    (C : Domain) {h : X → ℝ × ℝ} {G : X → CMat}
    (hh : Continuous h) (hG : Continuous G) :
    Continuous (fun x => C.turnMat (h x) (G x)) := by
  have hc (ji : Fin 3 × Fin 3) : Continuous (fun x => G x ji) :=
    (EuclideanSpace.proj ji : CMat →L[ℂ] ℂ).continuous.comp hG
  have hr (i j : Fin 3) :
      Continuous (fun x => rotEntry (h x).2 i j) :=
    (continuous_rotEntry i j).comp (continuous_snd.comp hh)
  cases C <;> dsimp only [Domain.turnMat]
  all_goals
    first
    | exact hG
    | exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun ji =>
          continuous_finset_sum _ fun j _ =>
            continuous_finset_sum _ fun i _ =>
              (Complex.continuous_ofReal.comp
                ((hr ji.1 j).mul (hr ji.2 i))).mul (hc (j, i)))

private theorem continuous_seen_of_continuous (C : Domain)
    {f : Point → CVec} (hf : Continuous f) :
    Continuous (fun q : (ℝ × ℝ) × Point => C.seen q.1 f q.2) := by
  unfold Domain.seen
  exact continuous_turn_comp C continuous_fst.neg
    (hf.comp (continuous_move_joint C))

private theorem continuous_seenMat_of_continuous (C : Domain)
    {G : Point → CMat} (hG : Continuous G) :
    Continuous (fun q : (ℝ × ℝ) × Point => C.seenMat q.1 G q.2) := by
  unfold Domain.seenMat
  exact continuous_turnMat_comp C continuous_fst.neg
    (hG.comp (continuous_move_joint C))

theorem continuous_testWin (hD : D.PosPeriods) (hper : D.IsPeriodic) (hk : D.IsPipe ↔ C.IsPipe) (L : ℝ) {φ : Point → Vec}
    (hφ : IsTestField D φ) : Continuous (testWin C L φ) := by
  have hf : ContDiff ℝ ∞ (fun p => toC (φ p)) :=
    contDiff_toC_of_smooth hφ.smooth
  exact continuous_winOf_of_jointly_continuous C L
    (fun q => C.seen q.1 (fun p => toC (φ p)) q.2)
    (fun q => C.seenMat q.1 (gradientC fun p => toC (φ p)) q.2)
    (continuous_seen_of_continuous C hf.continuous)
    (continuous_seenMat_of_continuous C (continuous_gradientC_of_smooth hf))

private theorem gradientC_periodic_of_translation {f : Point → CVec} {v : Point}
    (hf : ∀ p, f (p + v) = f p) (p : Point) :
    gradientC f (p + v) = gradientC f p := by
  ext ji : 1
  change fderiv ℝ (fun x => f x ji.2) (p + v) (axis ji.1) =
    fderiv ℝ (fun x => f x ji.2) p (axis ji.1)
  rw [← fderiv_comp_add_right v]
  simp only [hf]

private theorem testWin_eq_of_translation (C : Domain) (L : ℝ) (φ : Point → Vec)
    (h h' : ℝ × ℝ) (v : Point)
    (hφ : ∀ p, φ (p + v) = φ p)
    (hm : ∀ p, C.move h' p = C.move h p + v)
    (hturn : ∀ w : CVec, C.turn (-h') w = C.turn (-h) w)
    (hturnMat : ∀ G : CMat, C.turnMat (-h') G = C.turnMat (-h) G) :
    testWin C L φ h' = testWin C L φ h := by
  let f : Point → CVec := fun p => toC (φ p)
  have hf : ∀ p, f (p + v) = f p := by
    intro p
    exact congrArg toC (hφ p)
  have hw : C.seen h' f = C.seen h f := by
    funext p
    simp only [Domain.seen, hm p, hf, hturn]
  have hG : C.seenMat h' (gradientC f) = C.seenMat h (gradientC f) := by
    funext p
    simp only [Domain.seenMat, hm p, gradientC_periodic_of_translation hf, hturnMat]
  change winOf C L (C.seen h' f) (C.seenMat h' (gradientC f)) =
    winOf C L (C.seen h f) (C.seenMat h (gradientC f))
  rw [hw, hG]

private theorem testWin_shift_channel (C : Domain) (hC : ¬ C.IsPipe)
    (L : ℝ) (φ : Point → Vec) (h : ℝ × ℝ) (a b : ℝ)
    (hφ : ∀ p, φ (p + (a, 0, b)) = φ p) :
    testWin C L φ (h + (a, b)) = testWin C L φ h := by
  cases C <;> simp [Domain.IsPipe] at hC
  all_goals
    apply testWin_eq_of_translation _ L φ h (h + (a, b)) (a, 0, b) hφ
    · intro p
      ext <;> simp [Domain.move] <;> ring
    · intro w
      rfl
    · intro G
      rfl

private theorem testWin_shift_pipe (C : Domain) (hC : C.IsPipe)
    (L : ℝ) (φ : Point → Vec) (h : ℝ × ℝ) (a : ℝ)
    (hφ : ∀ p, φ (p + (a, 0, 0)) = φ p) :
    testWin C L φ (h + (a, 0)) = testWin C L φ h := by
  cases C <;> simp [Domain.IsPipe] at hC
  all_goals
    apply testWin_eq_of_translation _ L φ h (h + (a, 0)) (a, 0, 0) hφ
    · intro p
      ext <;> simp [Domain.move, rotatePoint] <;> ring
    · intro w
      simp [Domain.turn]
    · intro G
      simp [Domain.turnMat]

private theorem testWin_angle_periodic_pipe (C : Domain) (hC : C.IsPipe)
    (L : ℝ) (φ : Point → Vec) (h : ℝ × ℝ) :
    testWin C L φ (h + (0, 2 * Real.pi)) = testWin C L φ h := by
  cases C <;> simp [Domain.IsPipe] at hC
  all_goals
    apply testWin_eq_of_translation _ L φ h (h + (0, 2 * Real.pi)) 0
    · intro p
      simp
    · intro p
      ext <;> simp [Domain.move, rotatePoint, Real.cos_add, Real.sin_add]
    · intro w
      simp [Domain.turn, rotateVec, Real.cos_neg, Real.sin_neg,
        Real.cos_add, Real.sin_add]
    · intro G
      simp [Domain.turnMat, rotEntry, Real.cos_neg, Real.sin_neg,
        Real.cos_add, Real.sin_add]

theorem testWin_periodic (hper : D.IsPeriodic) (hk : D.IsPipe ↔ C.IsPipe) (L : ℝ) {φ : Point → Vec} (hφ : IsTestField D φ)
    (h : ℝ × ℝ) : testWin C L φ (h + (D.period₁, 0)) = testWin C L φ h ∧ testWin C L φ (h + (0, D.period₂)) = testWin C L φ h := by
  cases D with
  | channel Lx Lz =>
      have hC : ¬ C.IsPipe := by
        intro hp
        exact hk.mpr hp
      have hr :
          (∀ p, φ (p + (Lx, 0, 0)) = φ p) ∧
          (∀ p, φ (p + (0, 0, Lz)) = φ p) := hφ.repeats
      constructor
      · simpa only [Domain.period₁] using
          testWin_shift_channel C hC L φ h Lx 0 hr.1
      · simpa only [Domain.period₂] using
          testWin_shift_channel C hC L φ h 0 Lz hr.2
  | pipe Lx =>
      have hC : C.IsPipe := hk.mp (by trivial)
      have hr : ∀ p, φ (p + (Lx, 0, 0)) = φ p := hφ.repeats
      constructor
      · simpa only [Domain.period₁] using
          testWin_shift_pipe C hC L φ h Lx hr
      · simpa only [Domain.period₂] using
          testWin_angle_periodic_pipe C hC L φ h
  | infiniteChannel =>
      exact False.elim hper
  | infinitePipe =>
      exact False.elim hper

/-- The phases of the wavevectors of a domain have its periods. -/
theorem phaseOf_period (hD : D.PosPeriods) (hper : D.IsPeriodic) (n : ℤ × ℤ) :
    phaseOf (D.latticeVector n) (D.period₁, 0) = 1 ∧ phaseOf (D.latticeVector n) (0, D.period₂) = 1 := by
  have key : ∀ (m : ℤ) {P : ℝ}, 0 < P → Complex.exp (Complex.I * ((2 * Real.pi * m / P * P : ℝ) : ℂ)) = 1 := fun m P hP => by
    rw [div_mul_cancel₀ _ hP.ne', Complex.exp_eq_one_iff]
    exact ⟨m, by push_cast; ring⟩
  have hpos : 0 < D.period₁ ∧ 0 < D.period₂ := by
    cases D with
    | channel Lx Lz => exact hD
    | pipe Lx => exact ⟨hD, by simp only [Domain.period₂]; positivity⟩
    | infiniteChannel => exact hper.elim
    | infinitePipe => exact hper.elim
  constructor
  · simpa [phaseOf, Domain.latticeVector] using key n.1 hpos.1
  · simpa [phaseOf, Domain.latticeVector] using key n.2 hpos.2

/-- A test field has the periods of its domain, as a function of the place. -/
theorem seenPeriodic_of_test (hper : D.IsPeriodic) (hk : D.IsPipe ↔ C.IsPipe) {φ : Point → Vec} (hφ : IsTestField D φ) :
    BoxAvg.SeenPeriodic C D.period₁ D.period₂ fun p => toC (φ p) := by
  intro h p
  cases D with
  | channel Lx Lz =>
    have hC : ¬ C.IsPipe := fun hp => hk.mpr hp
    obtain ⟨r₁, r₂⟩ : (∀ p, φ (p + (Lx, 0, 0)) = φ p) ∧ ∀ p, φ (p + (0, 0, Lz)) = φ p := hφ.repeats
    have e₁ : C.move (h + (Lx, 0)) p = C.move h p + (Lx, 0, 0) := by
      cases C <;> first | exact absurd trivial hC | (ext <;> simp [Domain.move] <;> ring)
    have e₂ : C.move (h + (0, Lz)) p = C.move h p + (0, 0, Lz) := by
      cases C <;> first | exact absurd trivial hC | (ext <;> simp [Domain.move] <;> ring)
    have t : ∀ c f, C.turn c f = f := fun c f => by cases C <;> first | exact absurd trivial hC | rfl
    simp only [Domain.seen, Domain.period₁, Domain.period₂, e₁, e₂, r₁, r₂, t, and_self]
  | pipe Lx =>
    have hC : C.IsPipe := hk.mp trivial
    have r : ∀ p, φ (p + (Lx, 0, 0)) = φ p := hφ.repeats
    have e₂ : h + (0, 2 * Real.pi) = (h.1, h.2 + 2 * Real.pi) := by ext <;> simp
    refine ⟨?_, by rw [Domain.period₂, e₂]; exact Avg.seen_add_period hC (fun p => toC (φ p)) p h.1 h.2⟩
    have e₁ : C.move (h + (Lx, 0)) p = C.move h p + (Lx, 0, 0) := by
      cases C <;> first | exact hC.elim | (ext <;> simp [Domain.move, rotatePoint] <;> ring)
    have t : ∀ f, C.turn (-(h + (Lx, 0))) f = C.turn (-h) f := fun f => by cases C <;> first | exact hC.elim | simp [Domain.turn]
    simp only [Domain.seen, Domain.period₁, e₁, r, t]
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

/-- The Fourier coefficients of a test field, as a function of the place, are fields with one wavevector. -/
theorem exists_component (hD : D.PosPeriods) (hper : D.IsPeriodic) (hk : D.IsPipe ↔ C.IsPipe) {φ : Point → Vec}
    (hφ : IsTestField D φ) (n : ℤ × ℤ) :
    ∃ ψ, IsWaveField C (D.latticeVector n) ψ ∧
      ∀ L, Periods.boxCoeff D.period₁ D.period₂ (testWin C L φ) n = winOf C L ψ (gradientC ψ) := by
  set k := D.latticeVector n with hkdef
  set P₁ := D.period₁
  set P₂ := D.period₂
  have hpos : 0 < P₁ ∧ 0 < P₂ := by
    cases D with
    | channel Lx Lz => exact hD
    | pipe Lx => exact ⟨hD, by simp only [P₂, Domain.period₂]; positivity⟩
    | infiniteChannel => exact hper.elim
    | infinitePipe => exact hper.elim
  let f : Point → CVec := fun p => toC (φ p)
  have hf : ContDiff ℝ ∞ f := contDiff_toC hφ.smooth
  have hdiv : ∀ p, ∑ j, gradientC f p (j, j) = 0 := fun p => by
    have h := hφ.divergence_eq_zero p
    rw [divergence_eq_sum_gradient] at h
    simp only [f, gradientC_toC hφ.smooth, toCMat]
    exact_mod_cast h
  have hwall : ∃ ρ < 1, ∀ p, ρ ≤ C.height p → f p = 0 := by
    obtain ⟨ρ, hρ, h⟩ := hφ.zero_near_walls
    have hh : C.height = D.height := by
      funext p
      cases D <;> cases C <;> first | rfl | exact absurd hk (by simp [Domain.IsPipe])
    refine ⟨ρ, hρ, fun p hp => ?_⟩
    simp only [f, h p (by rwa [← hh])]
    ext i
    simp [toC]
  obtain ⟨q₁, q₂⟩ := phaseOf_period hD hper n
  have hwave : IsWaveField C k (BoxAvg.boxField C k P₁ P₂ f) :=
    BoxAvg.isWaveField_boxField hf hdiv hwall hpos.1 hpos.2 (seenPeriodic_of_test hper hk hφ) q₁ q₂
  refine ⟨_, hwave, fun L => ?_⟩
  set ν := volume.restrict (BoxAvg.box P₁ P₂) with hν
  have hφc : Continuous fun h : ℝ × ℝ => conj (phaseOf k h) := (Avg.contDiff_phaseOf k).continuous
  let T : ℝ × ℝ → WinPair C L := fun h => conj (phaseOf k h) • testWin C L φ h
  have hT : Continuous T := hφc.smul (continuous_testWin hD hper hk L hφ)
  have hTi : Integrable T ν := Avg.integrable_of_compact hT (BoxAvg.isCompact_frame P₁ P₂) (BoxAvg.ae_mem_box P₁ P₂)
  have hcoef : Periods.boxCoeff P₁ P₂ (testWin C L φ) n = ((P₁ * P₂)⁻¹ : ℝ) • ∫ h, T h ∂ν := by
    rw [Periods.boxCoeff]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp only [T]
    congr 1
    rw [Avg.conj_phaseOf, phaseOf]
    congr 1
    simp only [hkdef, Domain.latticeVector, Prod.fst_neg, Prod.snd_neg]
    push_cast; ring
  -- the window is a bounded set
  have hK₁ : IsCompact (Icc (-L) L ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-(max L 1)) (max L 1)) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hμ : ∀ᵐ p ∂C.windowMeasure L, p ∈ Icc (-L) L ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-(max L 1)) (max L 1) :=
    (ae_restrict_mem (C.isOpen_window L).measurableSet).mono fun p hp => by
      obtain ⟨h1, h2, h3⟩ := C.window_subset_box L hp
      exact ⟨Ioc_subset_Icc_self h1, Ioc_subset_Icc_self h2, Ioc_subset_Icc_self h3⟩
  have hsq : ∀ h, IsSquare (C.windowMeasure L) (C.seen h f) (C.seenMat h (gradientC f)) := fun h =>
    ⟨memLp_window_of_continuous C L ((continuous_seen_of_continuous C hf.continuous).comp (by fun_prop : Continuous fun p : Point => (h, p))),
      memLp_window_of_continuous C L ((continuous_seenMat_of_continuous C (continuous_gradientC_of_smooth hf)).comp
        (by fun_prop : Continuous fun p : Point => (h, p)))⟩
  have hfst : ∀ h, (T h).fst =ᵐ[C.windowMeasure L] fun p => Avg.integrand C k f (p, h) := fun h => by
    have h1 : (testWin C L φ h).fst =ᵐ[C.windowMeasure L] C.seen h f := pairOf_fst_ae (hsq h)
    have h2 : (T h).fst =ᵐ[C.windowMeasure L] conj (phaseOf k h) • ⇑(testWin C L φ h).fst := Lp.coeFn_smul _ _
    filter_upwards [h1, h2] with p e1 e2
    rw [e2, Pi.smul_apply, e1]
    rfl
  let g₂ : Point × (ℝ × ℝ) → CMat := fun q => conj (phaseOf k q.2) • C.seenMat q.2 (gradientC f) q.1
  have hg₂ : Continuous g₂ := (hφc.comp continuous_snd).smul
    ((continuous_seenMat_of_continuous C (continuous_gradientC_of_smooth hf)).comp continuous_swap)
  have hsnd : ∀ h, (T h).snd =ᵐ[C.windowMeasure L] fun p => g₂ (p, h) := fun h => by
    have h1 : (testWin C L φ h).snd =ᵐ[C.windowMeasure L] C.seenMat h (gradientC f) := pairOf_snd_ae (hsq h)
    have h2 : (T h).snd =ᵐ[C.windowMeasure L] conj (phaseOf k h) • ⇑(testWin C L φ h).snd := Lp.coeFn_smul _ _
    filter_upwards [h1, h2] with p e1 e2
    rw [e2, Pi.smul_apply, e1]
  have hTi₁ : Integrable (fun h => (T h).fst) ν := (WithLp.fstL 2 ℂ (Lp CVec 2 (C.windowMeasure L)) (Lp CMat 2 (C.windowMeasure L))).integrable_comp hTi
  have hTi₂ : Integrable (fun h => (T h).snd) ν := (WithLp.sndL 2 ℂ (Lp CVec 2 (C.windowMeasure L)) (Lp CMat 2 (C.windowMeasure L))).integrable_comp hTi
  have hI₁ : (∫ h, T h ∂ν).fst = ∫ h, (T h).fst ∂ν :=
    ((WithLp.fstL 2 ℂ (Lp CVec 2 (C.windowMeasure L)) (Lp CMat 2 (C.windowMeasure L))).integral_comp_comm hTi).symm
  have hI₂ : (∫ h, T h ∂ν).snd = ∫ h, (T h).snd ∂ν :=
    ((WithLp.sndL 2 ℂ (Lp CVec 2 (C.windowMeasure L)) (Lp CMat 2 (C.windowMeasure L))).integral_comp_comm hTi).symm
  have hA₁ := BoxAvg.integral_ae_eq hK₁ hμ (BoxAvg.isCompact_frame P₁ P₂) (BoxAvg.ae_mem_box P₁ P₂) (Avg.contDiff_integrand hf).continuous hTi₁ hfst
  have hA₂ := BoxAvg.integral_ae_eq hK₁ hμ (BoxAvg.isCompact_frame P₁ P₂) (BoxAvg.ae_mem_box P₁ P₂) hg₂ hTi₂ hsnd
  have hW := hwave.isSquare_win L
  have hW₁ := pairOf_fst_ae hW
  have hW₂ := pairOf_snd_ae hW
  rw [← winOf_eq_pairOf] at hW₁ hW₂
  rw [hcoef]
  refine winPair_ext ?_ ?_
  · have h1 : (((P₁ * P₂)⁻¹ : ℝ) • ∫ h, T h ∂ν).fst =ᵐ[C.windowMeasure L] ((P₁ * P₂)⁻¹ : ℝ) • ⇑(∫ h, T h ∂ν).fst := Lp.coeFn_smul _ _
    rw [hI₁] at h1
    filter_upwards [h1, hA₁, hW₁] with p e1 e2 e3
    rw [e1, Pi.smul_apply, e2, e3]
    rfl
  · have h1 : (((P₁ * P₂)⁻¹ : ℝ) • ∫ h, T h ∂ν).snd =ᵐ[C.windowMeasure L] ((P₁ * P₂)⁻¹ : ℝ) • ⇑(∫ h, T h ∂ν).snd := Lp.coeFn_smul _ _
    rw [hI₂] at h1
    filter_upwards [h1, hA₂, hW₂] with p e1 e2 e3
    rw [e1, Pi.smul_apply, e2, e3]
    ext ji
    rw [BoxAvg.gradientC_boxField_apply hf, PiLp.smul_apply, Complex.real_smul]
    congr 1
    have hi : Integrable (fun h => g₂ (p, h)) ν :=
      Avg.integrable_of_compact (hg₂.comp (by fun_prop : Continuous fun h : ℝ × ℝ => (p, h))) (BoxAvg.isCompact_frame P₁ P₂) (BoxAvg.ae_mem_box P₁ P₂)
    exact (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℂ) ji : CMat →L[ℂ] ℂ) hi).symm

/-- At the wavevector zero there is no production. -/
theorem winEnergy_of_zero (F : ShearFlow) (hF : F.Admissible) {L : ℝ} (hL : 0 < L) (ν : ℝ) {ψ : Point → CVec}
    (hψ : IsWaveField F.domain 0 ψ) :
    winEnergy F L ν (winOf F.domain L ψ (gradientC ψ)) = ν * ‖(winOf F.domain L ψ (gradientC ψ)).snd‖ ^ 2 := by
  obtain ⟨S, hS, hprod⟩ := NearWave.exists_production_le F hF
  have h1 := NearWave.integral_normal_le hψ (fun _ => rfl) L
  have hi : Integrable (fun p => ‖NearWave.normal F.domain ψ p‖ ^ 2) (F.domain.windowMeasure L) :=
    (memLp_window_of_continuous F.domain L (NearWave.contDiff_normal hψ.smooth).continuous).integrable_norm_pow (by norm_num)
  have h2 : ∫ p in F.domain.window L, ‖NearWave.normal F.domain ψ p‖ ^ 2 = 0 := by
    refine le_antisymm (h1.trans_eq (by simp)) (integral_nonneg fun p => by positivity)
  have h3 := (integral_eq_zero_iff_of_nonneg (fun p => by positivity) hi).1 h2
  rw [NearWave.winEnergy_eq F hψ]
  have h4 : ∫ p in F.domain.window L, (ψ p 0 * ∑ j, conj (ψ p j) * (partialD j F.base p : ℂ)).re = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h3, ae_restrict_mem (F.domain.isOpen_window L).measurableSet] with p hp hmem
    have h5 := (hprod ψ p hmem.2.1).1
    have h6 : ‖NearWave.normal F.domain ψ p‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 hp
    rw [h6, mul_zero] at h5
    exact abs_nonpos_iff.1 h5
  rw [h4, add_zero]

end ShearStability
