-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Components
public import ShearStability.Periods.Motion

/-!
# A domain with periods that fit a given wavevector
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-- The real part of a complex field. -/
noncomputable def rePart (ψ : Point → CVec) (p : Point) : Vec := WithLp.toLp 2 fun i => (ψ p i).re

/-- The imaginary part of a complex field. -/
noncomputable def imPart (ψ : Point → CVec) (p : Point) : Vec := WithLp.toLp 2 fun i => (ψ p i).im

theorem gradient_rePart {ψ : Point → CVec} (hψ : ContDiff ℝ ∞ ψ) (p : Point) (ji : Fin 3 × Fin 3) :
    gradient (rePart ψ) p ji = (gradientC ψ p ji).re ∧ gradient (imPart ψ) p ji = (gradientC ψ p ji).im := by
  have hdψ : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hd : DifferentiableAt ℝ (fun x : Point => ψ x ji.2) p := by
    fun_prop
  have hre : HasFDerivAt (fun x : Point => (ψ x ji.2).re)
      (Complex.reCLM.comp (fderiv ℝ (fun x : Point => ψ x ji.2) p)) p :=
    Complex.reCLM.hasFDerivAt.comp p hd.hasFDerivAt
  have him : HasFDerivAt (fun x : Point => (ψ x ji.2).im)
      (Complex.imCLM.comp (fderiv ℝ (fun x : Point => ψ x ji.2) p)) p :=
    Complex.imCLM.hasFDerivAt.comp p hd.hasFDerivAt
  constructor
  · change fderiv ℝ (fun x : Point => (ψ x ji.2).re) p (axis ji.1) =
      (fderiv ℝ (fun x : Point => ψ x ji.2) p (axis ji.1)).re
    exact congrArg (fun A : Point →L[ℝ] ℝ => A (axis ji.1)) hre.fderiv
  · change fderiv ℝ (fun x : Point => (ψ x ji.2).im) p (axis ji.1) =
      (fderiv ℝ (fun x : Point => ψ x ji.2) p (axis ji.1)).im
    exact congrArg (fun A : Point →L[ℝ] ℝ => A (axis ji.1)) him.fderiv

private theorem waveBox_exp_eq_one {a P : ℝ} (n : ℤ)
    (h : a * P = 2 * Real.pi * (n : ℝ)) :
    Complex.exp (Complex.I * (a * P : ℝ)) = 1 := by
  calc
    Complex.exp (Complex.I * (a * P : ℝ)) =
        Complex.exp ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      congr 1
      rw [h]
      push_cast <;> ring
    _ = 1 := Complex.exp_int_mul_two_pi_mul_I n

private theorem waveBox_exists_scalar_period (a : ℝ) :
    ∃ P : ℝ, 1 ≤ P ∧ ∃ n : ℤ,
      2 * Real.pi * (n : ℝ) / P = a ∧
        Complex.exp (Complex.I * (a * P : ℝ)) = 1 := by
  by_cases ha : a = 0
  · subst a
    exact ⟨1, le_rfl, 0, by simp, by simp⟩
  have habs : 0 < |a| := abs_pos.mpr ha
  have hπ : 0 < 2 * Real.pi := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (|a| / (2 * Real.pi))
  have hbound : |a| ≤ 2 * Real.pi * (N : ℝ) := by
    have h := (div_lt_iff₀ hπ).mp hN
    nlinarith
  let P : ℝ := 2 * Real.pi * (N : ℝ) / |a|
  have hP : 1 ≤ P := by
    dsimp [P]
    apply (le_div_iff₀ habs).2
    simpa only [one_mul] using hbound
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hPne : P ≠ 0 := ne_of_gt hPpos
  by_cases hnonneg : 0 ≤ a
  · have hmul : a * P = 2 * Real.pi * ((N : ℤ) : ℝ) := by
      dsimp [P]
      rw [abs_of_nonneg hnonneg]
      push_cast
      field_simp [ha] <;> ring
    exact ⟨P, hP, (N : ℤ), (div_eq_iff hPne).2 hmul.symm,
      waveBox_exp_eq_one (N : ℤ) hmul⟩
  · have hneg : a < 0 := lt_of_not_ge hnonneg
    have hmul : a * P = 2 * Real.pi * ((-(N : ℤ)) : ℝ) := by
      dsimp [P]
      rw [abs_of_neg hneg]
      push_cast
      field_simp [ha] <;> ring
    refine ⟨P, hP, -(N : ℤ), ?_, ?_⟩
    · apply (div_eq_iff hPne).2
      simpa only [Int.cast_neg] using hmul.symm
    · apply waveBox_exp_eq_one (-(N : ℤ))
      simpa only [Int.cast_neg] using hmul

private theorem waveBox_height_eq {C D : Domain}
    (hkind : D.IsPipe ↔ C.IsPipe) : D.height = C.height := by
  funext p
  cases D <;> cases C <;> simp_all [Domain.IsPipe, Domain.height]

private theorem waveBox_repeats_of_periods (D : Domain) (hper : D.IsPeriodic)
    (ψ : Point → CVec)
    (hx : ∀ p, ψ (p + (D.period₁, 0, 0)) = ψ p)
    (hz : ¬ D.IsPipe → ∀ p, ψ (p + (0, 0, D.period₂)) = ψ p)
    (T : CVec → Vec) :
    D.Repeats (fun p => T (ψ p)) := by
  cases D with
  | channel Lx Lz =>
      constructor
      · intro p
        exact congrArg T (hx p)
      · intro p
        exact congrArg T (hz (by simp [Domain.IsPipe]) p)
  | pipe Lx =>
      intro p
      exact congrArg T (hx p)
  | infiniteChannel =>
      cases hper
  | infinitePipe =>
      cases hper

private theorem waveBox_parts_are_test
    {C D : Domain} {k : ℝ × ℝ} {ψ : Point → CVec}
    (hψ : IsWaveField C k ψ) (hper : D.IsPeriodic)
    (hkind : D.IsPipe ↔ C.IsPipe)
    (hx : Complex.exp (Complex.I * (k.1 * D.period₁ : ℝ)) = 1)
    (hz : ¬ D.IsPipe →
      Complex.exp (Complex.I * (k.2 * D.period₂ : ℝ)) = 1) :
    IsTestField D (rePart ψ) ∧ IsTestField D (imPart ψ) := by
  have hheight : D.height = C.height := waveBox_height_eq hkind
  have hxψ : ∀ p, ψ (p + (D.period₁, 0, 0)) = ψ p := by
    intro p
    simpa only [hx, one_smul] using hψ.wavevector.1 D.period₁ p
  have hzψ : ¬ D.IsPipe → ∀ p, ψ (p + (0, 0, D.period₂)) = ψ p := by
    intro hn p
    have hnC : ¬ C.IsPipe := fun hp => hn (hkind.mpr hp)
    simpa only [hz hn, one_smul] using
      hψ.wavevector.2.1 hnC D.period₂ p
  obtain ⟨ρ, hρ, hwall⟩ := hψ.zero_near_walls
  have hwall' : ∀ p, ρ ≤ D.height p → ψ p = 0 := by
    intro p hp
    apply hwall p
    rw [← hheight]
    exact hp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · apply (contDiff_piLp 2).2
    intro i
    change ContDiff ℝ ∞ (fun p : Point => (ψ p i).re)
    exact Complex.reCLM.contDiff.comp ((contDiff_piLp 2).1 hψ.smooth i)
  · exact waveBox_repeats_of_periods D hper ψ hxψ hzψ
      (fun v => WithLp.toLp 2 fun i => (v i).re)
  · intro p
    change (∑ j : Fin 3, gradient (rePart ψ) p (j, j)) = 0
    calc
      (∑ j : Fin 3, gradient (rePart ψ) p (j, j)) =
          ∑ j : Fin 3, (gradientC ψ p (j, j)).re :=
        Finset.sum_congr rfl
          (fun j _ => (gradient_rePart hψ.smooth p (j, j)).1)
      _ = Complex.reCLM (∑ j : Fin 3, gradientC ψ p (j, j)) :=
        (map_sum Complex.reCLM
          (fun j : Fin 3 => gradientC ψ p (j, j)) Finset.univ).symm
      _ = 0 := by
        rw [hψ.divergence_eq_zero p]
        rfl
  · refine ⟨ρ, hρ, ?_⟩
    intro p hp
    ext i
    change (ψ p i).re = 0
    rw [hwall' p hp] <;> rfl
  · apply (contDiff_piLp 2).2
    intro i
    change ContDiff ℝ ∞ (fun p : Point => (ψ p i).im)
    exact Complex.imCLM.contDiff.comp ((contDiff_piLp 2).1 hψ.smooth i)
  · exact waveBox_repeats_of_periods D hper ψ hxψ hzψ
      (fun v => WithLp.toLp 2 fun i => (v i).im)
  · intro p
    change (∑ j : Fin 3, gradient (imPart ψ) p (j, j)) = 0
    calc
      (∑ j : Fin 3, gradient (imPart ψ) p (j, j)) =
          ∑ j : Fin 3, (gradientC ψ p (j, j)).im :=
        Finset.sum_congr rfl
          (fun j _ => (gradient_rePart hψ.smooth p (j, j)).2)
      _ = Complex.imCLM (∑ j : Fin 3, gradientC ψ p (j, j)) :=
        (map_sum Complex.imCLM
          (fun j : Fin 3 => gradientC ψ p (j, j)) Finset.univ).symm
      _ = 0 := by
        rw [hψ.divergence_eq_zero p]
        rfl
  · refine ⟨ρ, hρ, ?_⟩
    intro p hp
    ext i
    change (ψ p i).im = 0
    rw [hwall' p hp] <;> rfl

/-- For every wavevector there is a domain with periods, larger than the unit piece, in which the real and the imaginary part of every smooth field
with this wavevector are test fields. -/
theorem exists_waveBox (C : Domain) {k : ℝ × ℝ} (hk : C.IsWavevector k) :
    ∃ D : Domain, D.PosPeriods ∧ D.IsPeriodic ∧ (D.IsPipe ↔ C.IsPipe) ∧ C.unitCell ⊆ D.cell ∧ (∃ n, D.latticeVector n = k) ∧
      (∃ L > 0, D.cell ⊆ C.window L) ∧ ∀ ψ, IsWaveField C k ψ → IsTestField D (rePart ψ) ∧ IsTestField D (imPart ψ) := by
  obtain ⟨Px, hPx, nx, hkx, hex⟩ := waveBox_exists_scalar_period k.1
  by_cases hpipe : C.IsPipe
  · obtain ⟨m, hm⟩ := hk hpipe
    have hkind : (Domain.pipe Px).IsPipe ↔ C.IsPipe :=
      ⟨fun _ => hpipe, fun _ => True.intro⟩
    have hheight : (Domain.pipe Px).height = C.height :=
      waveBox_height_eq hkind
    refine ⟨.pipe Px, ?_, ?_, hkind, ?_, ?_, ?_, ?_⟩
    · change 0 < Px
      linarith
    · trivial
    · intro p hp
      change p.1 ∈ Ioo (0 : ℝ) Px ∧ p.2.1 ^ 2 + p.2.2 ^ 2 < 1
      refine ⟨⟨hp.1.1, lt_of_lt_of_le hp.1.2 hPx⟩, ?_⟩
      have hy : (Domain.pipe Px).height p < 1 := by
        rw [hheight]
        exact hp.2.1
      exact sqrt_lt_one_iff.mp hy
    · refine ⟨(nx, m), ?_⟩
      apply Prod.ext
      · exact hkx
      · change 2 * Real.pi * (m : ℝ) / (2 * Real.pi) = k.2
        have hπ : 0 < 2 * Real.pi := by positivity
        apply (div_eq_iff (ne_of_gt hπ)).2
        rw [hm]
        ring
    · refine ⟨Px + 1, by linarith, ?_⟩
      intro p hp
      change p.1 ∈ Ioo (0 : ℝ) Px ∧
        p.2.1 ^ 2 + p.2.2 ^ 2 < 1 at hp
      change |p.1| < Px + 1 ∧ C.height p < 1 ∧
        (¬ C.IsPipe → |p.2.2| < Px + 1)
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_of_pos hp.1.1]
        linarith [hp.1.2]
      · rw [← hheight]
        exact sqrt_lt_one_iff.mpr hp.2
      · intro hn
        exact (hn hpipe).elim
    · intro ψ hψ
      apply waveBox_parts_are_test hψ (by trivial) hkind
      · exact hex
      · intro hn
        exact (hn (by trivial)).elim
  · obtain ⟨Pz, hPz, nz, hkz, hez⟩ := waveBox_exists_scalar_period k.2
    have hkind : (Domain.channel Px Pz).IsPipe ↔ C.IsPipe := by
      constructor
      · intro h
        cases h
      · intro h
        exact hpipe h
    have hheight : (Domain.channel Px Pz).height = C.height :=
      waveBox_height_eq hkind
    refine ⟨.channel Px Pz, ?_, ?_, hkind, ?_, ?_, ?_, ?_⟩
    · change 0 < Px ∧ 0 < Pz
      constructor <;> linarith
    · trivial
    · intro p hp
      change p.1 ∈ Ioo (0 : ℝ) Px ∧ |p.2.1| < 1 ∧
        p.2.2 ∈ Ioo (0 : ℝ) Pz
      refine ⟨⟨hp.1.1, lt_of_lt_of_le hp.1.2 hPx⟩, ?_, ?_⟩
      · change (Domain.channel Px Pz).height p < 1
        rw [hheight]
        exact hp.2.1
      · exact ⟨(hp.2.2 hpipe).1,
          lt_of_lt_of_le (hp.2.2 hpipe).2 hPz⟩
    · exact ⟨(nx, nz), Prod.ext hkx hkz⟩
    · refine ⟨Px + Pz + 1, by linarith, ?_⟩
      intro p hp
      change p.1 ∈ Ioo (0 : ℝ) Px ∧ |p.2.1| < 1 ∧
        p.2.2 ∈ Ioo (0 : ℝ) Pz at hp
      change |p.1| < Px + Pz + 1 ∧ C.height p < 1 ∧
        (¬ C.IsPipe → |p.2.2| < Px + Pz + 1)
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_of_pos hp.1.1]
        linarith [hp.1.2]
      · rw [← hheight]
        exact hp.2.1
      · intro _
        rw [abs_of_pos hp.2.2.1]
        linarith [hp.2.2.2]
    · intro ψ hψ
      exact waveBox_parts_are_test hψ (by trivial) hkind hex (fun _ => hez)

end ShearStability
