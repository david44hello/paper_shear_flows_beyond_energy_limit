-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.AverageField
public import ShearStability.Periods.NearWave
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Cutting off a field with one wavevector

A field with one wavevector is multiplied by a cut-off function in the long directions. Further terms with derivatives of the cut-off function restore
the divergence condition. They do not contribute to the average over all places.
-/

@[expose] public section

namespace ShearStability.CutWave

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C : Domain} {k : ℝ × ℝ} {ψ : Point → CVec} {α β : ℝ → ℝ} {M : CVec →L[ℂ] CVec}

/-- A cut-off function times a linear map of the field. -/
noncomputable def term (α β : ℝ → ℝ) (M : CVec →L[ℂ] CVec) (ψ : Point → CVec) (p : Point) : CVec := (α p.1 * β p.2.2 : ℝ) • M (ψ p)

theorem contDiff_term (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (term α β M ψ) :=
  ((hα.comp contDiff_fst).mul (hβ.comp contDiff_snd.snd)).smul ((M.restrictScalars ℝ).contDiff.comp hψ)

/-- The derivatives of a term. -/
theorem fderiv_term (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (hψ : ContDiff ℝ ∞ ψ) (p v : Point) :
    fderiv ℝ (term α β M ψ) p v =
      (α p.1 * β p.2.2 : ℝ) • M (fderiv ℝ ψ p v) + (deriv α p.1 * v.1 * β p.2.2 + α p.1 * (deriv β p.2.2 * v.2.2) : ℝ) • M (ψ p) := by
  have h0 := Retune.hasDerivAt_line ((contDiff_term (M := M) hα hβ hψ).differentiable (by simp)) p v
  have h1 := Retune.hasDerivAt_line (hψ.differentiable (by simp)) p v
  have h2 : HasDerivAt (fun t : ℝ => M (ψ (p + t • v))) (M (fderiv ℝ ψ p v)) 0 :=
    (M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hx : HasDerivAt (fun t : ℝ => p.1 + t * v.1) v.1 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
  have hz : HasDerivAt (fun t : ℝ => p.2.2 + t * v.2.2) v.2.2 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add p.2.2
  have h3 : HasDerivAt (fun t : ℝ => α (p.1 + t * v.1)) (deriv α p.1 * v.1) 0 := by
    have hd : HasDerivAt α (deriv α p.1) (p.1 + 0 * v.1) := by
      rw [zero_mul, add_zero]
      exact ((hα.differentiable (by simp)) p.1).hasDerivAt
    exact hd.comp (0 : ℝ) hx
  have h4 : HasDerivAt (fun t : ℝ => β (p.2.2 + t * v.2.2)) (deriv β p.2.2 * v.2.2) 0 := by
    have hd : HasDerivAt β (deriv β p.2.2) (p.2.2 + 0 * v.2.2) := by
      rw [zero_mul, add_zero]
      exact ((hβ.differentiable (by simp)) p.2.2).hasDerivAt
    exact hd.comp (0 : ℝ) hz
  have h5 := (h3.mul h4).smul h2
  have h6 := h0.unique h5
  simpa using h6

/-- The divergence of a term. -/
noncomputable def trace (T : Point → CVec) : ℂ := ∑ j, T (axis j) j

theorem divergence_eq (hψ : ContDiff ℝ ∞ ψ) (p : Point) : ∑ j, gradientC ψ p (j, j) = ∑ j, fderiv ℝ ψ p (axis j) j := by
  simp only [gradientC_row (hψ.differentiable (by simp))]

/-! ## Averages -/

/-- A cut-off function integrates to a number, over the places of the channel. -/
theorem integral_channel (hC : ¬ C.IsPipe) (α β : ℝ → ℝ) (p : Point) :
    ∫ h in C.allPlaces, α (C.move h p).1 * β (C.move h p).2.2 = (∫ x, α x) * ∫ x, β x := by
  have hS : C.allPlaces = univ := by cases C <;> first | exact absurd trivial hC | rfl
  simp only [Avg.move_fst, Avg.move_snd_snd hC, hS, setIntegral_univ]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x => α (p.1 + x)) fun x => β (p.2.2 + x), integral_add_left_eq_self, integral_add_left_eq_self]

theorem integral_pipe (hC : C.IsPipe) (α : ℝ → ℝ) (p : Point) : ∫ h in C.allPlaces, α (C.move h p).1 = C.turnVol * ∫ x, α x := by
  have hS : C.allPlaces = univ ×ˢ Ioc 0 (2 * Real.pi) := by cases C <;> first | exact hC.elim | rfl
  have hv : C.turnVol = 2 * Real.pi := by cases C <;> first | exact hC.elim | rfl
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (fun x : ℝ => α (p.1 + x)) (fun _ : ℝ => (1 : ℝ))
    univ (Ioc (0 : ℝ) (2 * Real.pi))
  simp only [mul_one, setIntegral_univ, integral_add_left_eq_self] at h
  simp only [Avg.move_fst, hS, hv, Measure.volume_eq_prod, h]
  simp [Real.pi_pos.le, mul_comm]

/-- The average of a cut-off function times a field that gets a phase factor from the motions. -/
theorem average_cut {f : Point → ℝ} {g : Point → CVec} (hg : ∀ h p, C.seen h g p = phaseOf k h • g p) (p : Point) :
    (fun h => conj (phaseOf k h) • C.seen h (fun q => f q • g q) p) = fun h => f (C.move h p) • g p := by
  funext h
  have e : C.seen h (fun q => f q • g q) p = f (C.move h p) • C.seen h g p := by
    have h1 : f (C.move h p) • g (C.move h p) = (f (C.move h p) : ℂ) • g (C.move h p) := (Complex.coe_smul _ _).symm
    rw [Domain.seen, h1, C.turn_smul, Complex.coe_smul]
    rfl
  rw [e, hg, smul_comm, smul_smul, Avg.conj_phaseOf_mul, one_smul]

/-- The average of a sum of three such terms. -/
theorem average_sum {f₁ f₂ f₃ : Point → ℝ} {g₁ g₂ g₃ : Point → CVec} (h₁ : ∀ h p, C.seen h g₁ p = phaseOf k h • g₁ p)
    (h₂ : ∀ h p, C.seen h g₂ p = phaseOf k h • g₂ p) (h₃ : ∀ h p, C.seen h g₃ p = phaseOf k h • g₃ p)
    (i₁ : ∀ p, IntegrableOn (fun h => f₁ (C.move h p)) C.allPlaces) (i₂ : ∀ p, IntegrableOn (fun h => f₂ (C.move h p)) C.allPlaces)
    (i₃ : ∀ p, IntegrableOn (fun h => f₃ (C.move h p)) C.allPlaces) (m₁ : ∀ p, ∫ h in C.allPlaces, f₁ (C.move h p) = C.turnVol)
    (m₂ : ∀ p, ∫ h in C.allPlaces, f₂ (C.move h p) = 0) (m₃ : ∀ p, ∫ h in C.allPlaces, f₃ (C.move h p) = 0) :
    average C k (fun p => f₁ p • g₁ p + f₂ p • g₂ p + f₃ p • g₃ p) = g₁ := by
  funext p
  have e : ∀ h, conj (phaseOf k h) • C.seen h (fun p => f₁ p • g₁ p + f₂ p • g₂ p + f₃ p • g₃ p) p =
      f₁ (C.move h p) • g₁ p + f₂ (C.move h p) • g₂ p + f₃ (C.move h p) • g₃ p := fun h => by
    have a₁ := congrFun (average_cut (f := f₁) h₁ p) h
    have a₂ := congrFun (average_cut (f := f₂) h₂ p) h
    have a₃ := congrFun (average_cut (f := f₃) h₃ p) h
    simp only [Domain.seen] at a₁ a₂ a₃ ⊢
    rw [C.turn_add, C.turn_add, smul_add, smul_add, a₁, a₂, a₃]
  have s₁ : IntegrableOn (fun h => f₁ (C.move h p) • g₁ p) C.allPlaces := (i₁ p).smul_const _
  have s₂ : IntegrableOn (fun h => f₂ (C.move h p) • g₂ p) C.allPlaces := (i₂ p).smul_const _
  have s₃ : IntegrableOn (fun h => f₃ (C.move h p) • g₃ p) C.allPlaces := (i₃ p).smul_const _
  have a₁ : ∫ h in C.allPlaces, (f₁ (C.move h p) • g₁ p + f₂ (C.move h p) • g₂ p + f₃ (C.move h p) • g₃ p) =
      (∫ h in C.allPlaces, (f₁ (C.move h p) • g₁ p + f₂ (C.move h p) • g₂ p)) + ∫ h in C.allPlaces, f₃ (C.move h p) • g₃ p :=
    integral_add (s₁.add s₂) s₃
  have a₂ : ∫ h in C.allPlaces, (f₁ (C.move h p) • g₁ p + f₂ (C.move h p) • g₂ p) =
      (∫ h in C.allPlaces, f₁ (C.move h p) • g₁ p) + ∫ h in C.allPlaces, f₂ (C.move h p) • g₂ p := integral_add s₁ s₂
  rw [average]
  simp only [e]
  rw [a₁, a₂, integral_smul_const, integral_smul_const, integral_smul_const, m₁, m₂, m₃, zero_smul, zero_smul, add_zero, add_zero, smul_smul,
    inv_mul_cancel₀ (Avg.turnVol_pos C).ne', one_smul]

/-! ## The cut-off function -/

/-- A cut-off function with integral one. -/
structure IsCut (ζ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ζ
  compact : HasCompactSupport ζ
  mass : ∫ x, ζ x = 1
  zero : ∀ x, 1 / 2 ≤ |x| → ζ x = 0

theorem exists_cut : ∃ ζ, IsCut ζ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, b.integral_normed, fun x hx => ?_⟩
  by_contra hne
  have hs : x ∈ Function.support (b.normed volume) := hne
  rw [b.support_normed_eq] at hs
  have hlt : |x| < 1 / 2 := by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hs
  exact (not_lt_of_ge hx) hlt

namespace IsCut

variable {ζ : ℝ → ℝ} (h : IsCut ζ)
include h

theorem smooth_deriv : ContDiff ℝ ∞ (deriv ζ) := (contDiff_infty_iff_deriv.1 h.smooth).2

theorem integrable : Integrable ζ := h.smooth.continuous.integrable_of_hasCompactSupport h.compact

theorem integrable_deriv : Integrable (deriv ζ) := h.smooth_deriv.continuous.integrable_of_hasCompactSupport h.compact.deriv

theorem mass_deriv : ∫ x, deriv ζ x = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable (fun x => ((h.smooth.differentiable (by simp)) x).hasDerivAt) h.integrable_deriv h.integrable

theorem zero_deriv {x : ℝ} (hx : 3 / 4 ≤ |x|) : deriv ζ x = 0 := by
  have hopen : IsOpen {y : ℝ | 1 / 2 < |y|} := isOpen_lt continuous_const continuous_abs
  have hev : ζ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds (show 1 / 2 < |x| by linarith)] with y hy using h.zero y (le_of_lt hy)
  rw [hev.deriv_eq, deriv_const]

theorem zero' {x : ℝ} (hx : 3 / 4 ≤ |x|) : ζ x = 0 := h.zero x (by linarith)

end IsCut

theorem integrable_channel (hC : ¬ C.IsPipe) (hα : Integrable α) (hβ : Integrable β) (p : Point) :
    IntegrableOn (fun h => α (C.move h p).1 * β (C.move h p).2.2) C.allPlaces := by
  have hS : C.allPlaces = univ := by cases C <;> first | exact absurd trivial hC | rfl
  simp only [Avg.move_fst, Avg.move_snd_snd hC, hS, integrableOn_univ]
  exact (hα.comp_add_left p.1).mul_prod (hβ.comp_add_left p.2.2)

theorem integrable_pipe (hC : C.IsPipe) (hα : Integrable α) (p : Point) : IntegrableOn (fun h => α (C.move h p).1) C.allPlaces := by
  have hS : C.allPlaces = univ ×ˢ Ioc 0 (2 * Real.pi) := by cases C <;> first | exact hC.elim | rfl
  simp only [Avg.move_fst, hS]
  have h1 : Integrable (fun x : ℝ => α (p.1 + x)) (volume.restrict univ) := by
    rw [Measure.restrict_univ]
    exact hα.comp_add_left p.1
  have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc 0 (2 * Real.pi))) := integrable_const 1
  have h3 := h1.mul_prod h2
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa using h3

/-! ## The channel -/

/-- Diagonal matrices and the exchange of two components, as linear maps of velocities. -/
noncomputable def diag (c₀ c₁ c₂ : ℂ) : CVec →L[ℂ] CVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 ![c₀ * f 0, c₁ * f 1, c₂ * f 2]
      map_add' := fun f g => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun a f => by
        ext i
        fin_cases i <;> simp <;> ring }

noncomputable def swap (c₀ c₂ : ℂ) : CVec →L[ℂ] CVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 ![c₀ * f 2, 0, c₂ * f 0]
      map_add' := fun f g => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun a f => by
        ext i
        fin_cases i <;> simp <;> ring }

theorem diag_apply (c₀ c₁ c₂ : ℂ) (f : CVec) : diag c₀ c₁ c₂ f = WithLp.toLp 2 ![c₀ * f 0, c₁ * f 1, c₂ * f 2] := rfl

theorem swap_apply (c₀ c₂ : ℂ) (f : CVec) : swap c₀ c₂ f = WithLp.toLp 2 ![c₀ * f 2, 0, c₂ * f 0] := rfl

theorem seen_map_channel (hC : ¬ C.IsPipe) (hψ : IsWaveField C k ψ) (M : CVec →L[ℂ] CVec) (h : ℝ × ℝ) (p : Point) :
    C.seen h (fun q => M (ψ q)) p = phaseOf k h • M (ψ p) := by
  have h1 := (hasWavevector_iff.1 hψ.wavevector) h p
  have t : ∀ c f, C.turn c f = f := fun c f => by cases C <;> first | exact absurd trivial hC | rfl
  rw [Domain.seen, t] at h1 ⊢
  rw [h1, map_smul]

/-- Every term vanishes near the walls and near the ends. -/
theorem isLocalTest_of_terms {φ : Point → CVec} (hψ : IsWaveField C k ψ) (hs : ContDiff ℝ ∞ φ) (hd : ∀ p, ∑ j, fderiv ℝ φ p (axis j) j = 0)
    (hz : ∀ p, ψ p = 0 → φ p = 0) (he : ∀ p, 3 / 4 ≤ |p.1| ∨ (¬ C.IsPipe ∧ 3 / 4 ≤ |p.2.2|) → φ p = 0) : IsLocalTest C 1 φ where
  smooth := hs
  divergence_eq_zero p := by rw [divergence_eq hs, hd]
  zero_near_walls := by
    obtain ⟨ρ, hρ, h⟩ := hψ.zero_near_walls
    exact ⟨ρ, hρ, fun p hp => hz p (h p hp)⟩
  zero_near_ends := ⟨3 / 4, by norm_num, he⟩

theorem fderiv_sum3 {φ₁ φ₂ φ₃ : Point → CVec} (h₁ : ContDiff ℝ ∞ φ₁) (h₂ : ContDiff ℝ ∞ φ₂) (h₃ : ContDiff ℝ ∞ φ₃) (p v : Point) :
    fderiv ℝ (fun p => φ₁ p + φ₂ p + φ₃ p) p v = fderiv ℝ φ₁ p v + fderiv ℝ φ₂ p v + fderiv ℝ φ₃ p v := by
  have d := fun {φ : Point → CVec} (h : ContDiff ℝ ∞ φ) => Retune.hasDerivAt_line (h.differentiable (by simp)) p v
  exact (d ((h₁.add h₂).add h₃)).unique (((d h₁).add (d h₂)).add (d h₃))

/-- In the channel every smooth field with a wavevector `k ≠ 0` is the component of a local test field. -/
theorem exists_local_channel (hC : ¬ C.IsPipe) (h0 : k ≠ 0) (hψ : IsWaveField C k ψ) : ∃ φ, IsLocalTest C 1 φ ∧ average C k φ = ψ := by
  obtain ⟨ζ, hζ⟩ := exists_cut
  have hvol : C.turnVol = 1 := by cases C <;> first | exact absurd trivial hC | rfl
  have s := hζ.smooth
  have s' := hζ.smooth_deriv
  have hdiv := hψ.divergence_row
  have hx := hψ.fderiv_stream
  have hz := hψ.fderiv_span hC
  -- both cases have three terms
  have main : ∀ M₂ M₃ : CVec →L[ℂ] CVec, ∀ α₂ β₂ α₃ β₃ : ℝ → ℝ,
      (α₂ = deriv ζ ∧ β₂ = ζ ∧ α₃ = ζ ∧ β₃ = deriv ζ) ∨ (α₂ = ζ ∧ β₂ = deriv ζ ∧ α₃ = deriv ζ ∧ β₃ = ζ) →
      (∀ p, ∑ j, (fderiv ℝ (term ζ ζ (ContinuousLinearMap.id ℂ _) ψ) p (axis j) j + fderiv ℝ (term α₂ β₂ M₂ ψ) p (axis j) j +
        fderiv ℝ (term α₃ β₃ M₃ ψ) p (axis j) j) = 0) →
      ∃ φ, IsLocalTest C 1 φ ∧ average C k φ = ψ := by
    intro M₂ M₃ α₂ β₂ α₃ β₃ hcase hd
    have p₂ : ContDiff ℝ ∞ α₂ ∧ ContDiff ℝ ∞ β₂ ∧ Integrable α₂ ∧ Integrable β₂ ∧ (∫ x, α₂ x) * ∫ x, β₂ x = 0 := by
      rcases hcase with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
      · exact ⟨s', s, hζ.integrable_deriv, hζ.integrable, by rw [hζ.mass_deriv, zero_mul]⟩
      · exact ⟨s, s', hζ.integrable, hζ.integrable_deriv, by rw [hζ.mass_deriv, mul_zero]⟩
    have p₃ : ContDiff ℝ ∞ α₃ ∧ ContDiff ℝ ∞ β₃ ∧ Integrable α₃ ∧ Integrable β₃ ∧ (∫ x, α₃ x) * ∫ x, β₃ x = 0 := by
      rcases hcase with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
      · exact ⟨s, s', hζ.integrable, hζ.integrable_deriv, by rw [hζ.mass_deriv, mul_zero]⟩
      · exact ⟨s', s, hζ.integrable_deriv, hζ.integrable, by rw [hζ.mass_deriv, zero_mul]⟩
    have z₂ : ∀ x, 3 / 4 ≤ |x| → α₂ x = 0 ∧ β₂ x = 0 := fun x hx => by
      rcases hcase with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
      · exact ⟨hζ.zero_deriv hx, hζ.zero' hx⟩
      · exact ⟨hζ.zero' hx, hζ.zero_deriv hx⟩
    have z₃ : ∀ x, 3 / 4 ≤ |x| → α₃ x = 0 ∧ β₃ x = 0 := fun x hx => by
      rcases hcase with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
      · exact ⟨hζ.zero' hx, hζ.zero_deriv hx⟩
      · exact ⟨hζ.zero_deriv hx, hζ.zero' hx⟩
    have c₁ := contDiff_term (M := ContinuousLinearMap.id ℂ CVec) s s hψ.smooth
    have c₂ := contDiff_term (M := M₂) p₂.1 p₂.2.1 hψ.smooth
    have c₃ := contDiff_term (M := M₃) p₃.1 p₃.2.1 hψ.smooth
    refine ⟨fun p => term ζ ζ (ContinuousLinearMap.id ℂ _) ψ p + term α₂ β₂ M₂ ψ p + term α₃ β₃ M₃ ψ p,
      isLocalTest_of_terms hψ ((c₁.add c₂).add c₃) (fun p => ?_) (fun p hp => ?_) (fun p hp => ?_), ?_⟩
    · simp only [fderiv_sum3 c₁ c₂ c₃, PiLp.add_apply]
      exact hd p
    · simp [term, hp]
    · rcases hp with hp | ⟨-, hp⟩
      · simp [term, hζ.zero' hp, z₂ _ hp, z₃ _ hp]
      · simp [term, hζ.zero' hp, z₂ _ hp, z₃ _ hp]
    · refine average_sum (f₁ := fun p => ζ p.1 * ζ p.2.2) (f₂ := fun p => α₂ p.1 * β₂ p.2.2) (f₃ := fun p => α₃ p.1 * β₃ p.2.2)
        (seen_map_channel hC hψ (ContinuousLinearMap.id ℂ _)) (seen_map_channel hC hψ M₂) (seen_map_channel hC hψ M₃)
        (integrable_channel hC hζ.integrable hζ.integrable) (integrable_channel hC p₂.2.2.1 p₂.2.2.2.1)
        (integrable_channel hC p₃.2.2.1 p₃.2.2.2.1) (fun p => ?_) (fun p => ?_) (fun p => ?_)
      · rw [integral_channel hC, hζ.mass, hvol, one_mul]
      · rw [integral_channel hC, p₂.2.2.2.2]
      · rw [integral_channel hC, p₃.2.2.2.2]
  have a0 : (axis 0).1 = 1 ∧ (axis 0).2.2 = 0 := by simp [axis]
  have a1 : (axis 1).1 = 0 ∧ (axis 1).2.2 = 0 := by simp [axis]
  have a2 : (axis 2).1 = 0 ∧ (axis 2).2.2 = 1 := by simp [axis]
  by_cases ha : k.1 = 0
  · have hb : (k.2 : ℂ) ≠ 0 := by
      have : k.2 ≠ 0 := fun hb => h0 (Prod.ext ha hb)
      exact_mod_cast this
    set c := (Complex.I * k.2)⁻¹ with hc
    have hc1 : c * (Complex.I * k.2) = 1 := inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero hb)
    refine main (diag c c 0) (swap 0 (-c)) ζ (deriv ζ) (deriv ζ) ζ (Or.inr ⟨rfl, rfl, rfl, rfl⟩) fun p => ?_
    have e := hdiv p
    rw [Fin.sum_univ_three] at e ⊢
    have e2 : fderiv ℝ ψ p (axis 2) 2 = Complex.I * k.2 * ψ p 2 := by rw [hz]; rfl
    have e3 : fderiv ℝ ψ p (axis 2) 0 = Complex.I * k.2 * ψ p 0 := by rw [hz]; rfl
    rw [e2] at e
    simp only [fderiv_term s s hψ.smooth, fderiv_term s s' hψ.smooth, fderiv_term s' s hψ.smooth, a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, diag_apply,
      swap_apply, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, ContinuousLinearMap.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, e2, e3]
    push_cast
    linear_combination ((ζ p.1 : ℂ) * (ζ p.2.2 : ℂ) + c * (ζ p.1 : ℂ) * ((deriv ζ p.2.2 : ℝ) : ℂ)) * e -
      ((ζ p.1 : ℂ) * ((deriv ζ p.2.2 : ℝ) : ℂ) * ψ p 2 + ((deriv ζ p.1 : ℝ) : ℂ) * (ζ p.2.2 : ℂ) * ψ p 0) * hc1
  · have hb : (k.1 : ℂ) ≠ 0 := by exact_mod_cast ha
    set c := (Complex.I * k.1)⁻¹ with hc
    have hc1 : c * (Complex.I * k.1) = 1 := inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero hb)
    refine main (diag 0 c c) (swap (-c) 0) (deriv ζ) ζ ζ (deriv ζ) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) fun p => ?_
    have e := hdiv p
    rw [Fin.sum_univ_three] at e ⊢
    have e2 : fderiv ℝ ψ p (axis 0) 0 = Complex.I * k.1 * ψ p 0 := by rw [hx]; rfl
    have e3 : fderiv ℝ ψ p (axis 0) 2 = Complex.I * k.1 * ψ p 2 := by rw [hx]; rfl
    rw [e2] at e
    simp only [fderiv_term s s hψ.smooth, fderiv_term s s' hψ.smooth, fderiv_term s' s hψ.smooth, a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, diag_apply,
      swap_apply, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, ContinuousLinearMap.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, e2, e3]
    push_cast
    linear_combination ((ζ p.1 : ℂ) * (ζ p.2.2 : ℂ) + c * ((deriv ζ p.1 : ℝ) : ℂ) * (ζ p.2.2 : ℂ)) * e -
      (((deriv ζ p.1 : ℝ) : ℂ) * (ζ p.2.2 : ℂ) * ψ p 0 + (ζ p.1 : ℂ) * ((deriv ζ p.2.2 : ℝ) : ℂ) * ψ p 2) * hc1

/-! ## The pipe -/

/-- In the pipe a local test field with two terms. The second one is a field with the same phase factors as `ψ`. -/
theorem exists_local_of_two (hC : C.IsPipe) {ζ : ℝ → ℝ} (hζ : IsCut ζ) (hψ : IsWaveField C k ψ) {χ : Point → CVec} (hχ : ContDiff ℝ ∞ χ)
    (hz : ∃ ρ < 1, ∀ p, ρ ≤ C.height p → χ p = 0) (hs : ∀ h p, C.seen h χ p = phaseOf k h • χ p)
    (hd : ∀ p, ψ p 0 + (χ p 0 * 0 + ∑ j, fderiv ℝ χ p (axis j) j) = 0) (h0 : ∀ p, χ p 0 = 0) : ∃ φ, IsLocalTest C 1 φ ∧ average C k φ = ψ := by
  have s := hζ.smooth
  have s' := hζ.smooth_deriv
  have one : ContDiff ℝ ∞ fun _ : ℝ => (1 : ℝ) := contDiff_const
  have c₁ := contDiff_term (M := ContinuousLinearMap.id ℂ CVec) s one hψ.smooth
  have c₂ := contDiff_term (M := ContinuousLinearMap.id ℂ CVec) s' one hχ
  have c₃ := contDiff_term (M := (0 : CVec →L[ℂ] CVec)) s one hψ.smooth
  have hψs := hasWavevector_iff.1 hψ.wavevector
  have a0 : (axis 0).1 = 1 ∧ (axis 0).2.2 = 0 := by simp [axis]
  have a1 : (axis 1).1 = 0 ∧ (axis 1).2.2 = 0 := by simp [axis]
  have a2 : (axis 2).1 = 0 ∧ (axis 2).2.2 = 1 := by simp [axis]
  refine ⟨fun p => term ζ (fun _ => 1) (ContinuousLinearMap.id ℂ _) ψ p + term (deriv ζ) (fun _ => 1) (ContinuousLinearMap.id ℂ _) χ p +
    term ζ (fun _ => 1) 0 ψ p, ⟨(c₁.add c₂).add c₃, fun p => ?_, ?_, 3 / 4, by norm_num, fun p hp => ?_⟩, ?_⟩
  · rw [divergence_eq ((c₁.add c₂).add c₃)]
    simp only [fderiv_sum3 c₁ c₂ c₃, PiLp.add_apply]
    have e := hψ.divergence_row p
    have e' := hd p
    rw [Fin.sum_univ_three] at e e' ⊢
    simp only [fderiv_term s one hψ.smooth, fderiv_term s' one hχ, a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, PiLp.add_apply, PiLp.smul_apply,
      Complex.real_smul, ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply, PiLp.zero_apply, h0, deriv_const]
    push_cast
    linear_combination (ζ p.1 : ℂ) * e + ((deriv ζ p.1 : ℝ) : ℂ) * e'
  · obtain ⟨ρ₁, hρ₁, h₁⟩ := hψ.zero_near_walls
    obtain ⟨ρ₂, hρ₂, h₂⟩ := hz
    refine ⟨max ρ₁ ρ₂, max_lt hρ₁ hρ₂, fun p hp => ?_⟩
    simp [term, h₁ p ((le_max_left _ _).trans hp), h₂ p ((le_max_right _ _).trans hp)]
  · rcases hp with hp | ⟨hn, -⟩
    · simp [term, hζ.zero' hp, hζ.zero_deriv hp]
    · exact absurd hC hn
  · have h3 : ∀ h p, C.seen h (fun _ : Point => (0 : CVec)) p = phaseOf k h • (0 : CVec) := fun h p => by
      rw [Domain.seen, Avg.turn_zero, smul_zero]
    have key := average_sum (C := C) (k := k) (f₁ := fun p => ζ p.1) (f₂ := fun p => deriv ζ p.1) (f₃ := fun p => deriv ζ p.1) hψs hs h3
      (integrable_pipe hC hζ.integrable) (integrable_pipe hC hζ.integrable_deriv) (integrable_pipe hC hζ.integrable_deriv)
      (fun p => by rw [integral_pipe hC, hζ.mass, mul_one]) (fun p => by rw [integral_pipe hC, hζ.mass_deriv, mul_zero])
      (fun p => by rw [integral_pipe hC, hζ.mass_deriv, mul_zero])
    refine Eq.trans ?_ key
    congr 1
    funext p
    simp [term]

theorem seen_pipe (hC : C.IsPipe) (h : ℝ × ℝ) (χ : Point → CVec) (p : Point) : C.seen h χ p = rotateVec (-h.2) (χ (C.move h p)) := by
  cases C <;> first | exact hC.elim | rfl

/-- In the pipe every smooth field with a wavevector `(a, 0)`, `a ≠ 0`, is the component of a local test field. -/
theorem exists_local_axial (hC : C.IsPipe) (ha : k.1 ≠ 0) (hψ : IsWaveField C k ψ) : ∃ φ, IsLocalTest C 1 φ ∧ average C k φ = ψ := by
  obtain ⟨ζ, hζ⟩ := exists_cut
  have hb : (k.1 : ℂ) ≠ 0 := by exact_mod_cast ha
  set c := (Complex.I * k.1)⁻¹ with hc
  have hc1 : c * (Complex.I * k.1) = 1 := inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero hb)
  have hψs := hasWavevector_iff.1 hψ.wavevector
  have hsm : ContDiff ℝ ∞ fun p => diag 0 c c (ψ p) := ((diag 0 c c).restrictScalars ℝ).contDiff.comp hψ.smooth
  have hder : ∀ p v, fderiv ℝ (fun p => diag 0 c c (ψ p)) p v = diag 0 c c (fderiv ℝ ψ p v) := fun p v =>
    (Retune.hasDerivAt_line (hsm.differentiable (by simp)) p v).unique
      (((diag 0 c c).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Retune.hasDerivAt_line hψ.differentiable p v))
  refine exists_local_of_two hC hζ hψ hsm ?_ (fun h p => ?_) (fun p => ?_) fun p => by simp [diag_apply]
  · obtain ⟨ρ, hρ, h⟩ := hψ.zero_near_walls
    exact ⟨ρ, hρ, fun p hp => by rw [h p hp, map_zero]⟩
  · rw [← map_smul, ← hψs h p, seen_pipe hC, seen_pipe hC]
    ext i
    fin_cases i <;> simp [diag_apply, rotateVec] <;> ring
  · have e := hψ.divergence_row p
    have e2 : fderiv ℝ ψ p (axis 0) 0 = Complex.I * k.1 * ψ p 0 := by rw [hψ.fderiv_stream]; rfl
    rw [Fin.sum_univ_three] at e ⊢
    rw [e2] at e
    simp only [hder]
    simp only [diag_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination c * e - ψ p 0 * hc1

/-- In the pipe every smooth field with a wavevector `(a, m)`, `m ≠ 0`, is the component of a local test field. -/
theorem exists_local_turning (hC : C.IsPipe) (hm : k.2 ≠ 0) (hψ : IsWaveField C k ψ) : ∃ φ, IsLocalTest C 1 φ ∧ average C k φ = ψ := by
  obtain ⟨ζ, hζ⟩ := exists_cut
  have hb : (k.2 : ℂ) ≠ 0 := by exact_mod_cast hm
  set c := -(Complex.I * k.2)⁻¹ with hc
  have hc1 : c * (Complex.I * k.2) = -1 := by rw [hc, neg_mul, inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero hb)]
  have hψs := hasWavevector_iff.1 hψ.wavevector
  have h0 : ContDiff ℝ ∞ fun p => ψ p 0 := (contDiff_piLp 2).1 hψ.smooth 0
  have hsm : ContDiff ℝ ∞ fun p => (c * ψ p 0) • NearWave.turning 1 p := (contDiff_const.mul h0).smul (NearWave.turning 1).contDiff
  have hder : ∀ p v, fderiv ℝ (fun p => (c * ψ p 0) • NearWave.turning 1 p) p v =
      (c * ψ p 0) • NearWave.turning 1 v + (c * fderiv ℝ ψ p v 0) • NearWave.turning 1 p := fun p v => by
    have h1 := NearWave.hasDerivAt_component hψ.differentiable p v 0
    have h2 := Retune.hasDerivAt_line (NearWave.turning 1).differentiable p v
    rw [ContinuousLinearMap.fderiv] at h2
    have h3 := (h1.const_mul c).smul h2
    have h4 := (Retune.hasDerivAt_line (hsm.differentiable (by simp)) p v).unique h3
    simpa using h4
  have a1 : (axis 1).2.2 = 0 := by simp [axis]
  have a2 : (axis 2).2.1 = 0 := by simp [axis]
  refine exists_local_of_two hC hζ hψ hsm ?_ (fun h p => ?_) (fun p => ?_) fun p => by simp [NearWave.turning_apply]
  · obtain ⟨ρ, hρ, h⟩ := hψ.zero_near_walls
    exact ⟨ρ, hρ, fun p hp => by rw [h p hp]; simp⟩
  · have e0 : ψ (C.move h p) 0 = phaseOf k h * ψ p 0 := by
      have := congrArg (fun f : CVec => f 0) (hψs h p)
      rw [seen_pipe hC] at this
      simpa [rotateVec] using this
    have hcs' : Complex.sin (h.2 : ℂ) ^ 2 + Complex.cos (h.2 : ℂ) ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
    have emove : (C.move h p).2 = (Real.cos h.2 * p.2.1 - Real.sin h.2 * p.2.2, Real.sin h.2 * p.2.1 + Real.cos h.2 * p.2.2) := by
      cases C <;> first | exact hC.elim | simp [Domain.move, rotatePoint]
    rw [seen_pipe hC, e0]
    ext i
    fin_cases i
    · simp [NearWave.turning_apply, rotateVec]
    · simp [NearWave.turning_apply, rotateVec, emove]
      linear_combination (-(c * (phaseOf k h * ψ p 0) * p.2.2)) * hcs'
    · simp [NearWave.turning_apply, rotateVec, emove]
      linear_combination (c * (phaseOf k h * ψ p 0) * p.2.1) * hcs'
  · have e := congrArg (fun f : CVec => f 0) (hψ.fderiv_angle hC p)
    simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul, spin, Matrix.cons_val_zero, add_zero] at e
    rw [Fin.sum_univ_three]
    simp only [hder]
    simp only [NearWave.turning_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a1, a2]
    push_cast at e ⊢
    linear_combination c * e + ψ p 0 * hc1

/-- Every smooth field with a wavevector `k ≠ 0` is the component of a local test field. -/
theorem exists_local (hψ : IsWaveField C k ψ) (h0 : k ≠ 0) : ∃ φ, IsLocalTest C 1 φ ∧ average C k φ = ψ := by
  by_cases hC : C.IsPipe
  · by_cases hm : k.2 = 0
    · exact exists_local_axial hC (fun ha => h0 (Prod.ext ha hm)) hψ
    · exact exists_local_turning hC hm hψ
  · exact exists_local_channel hC h0 hψ

end ShearStability.CutWave
