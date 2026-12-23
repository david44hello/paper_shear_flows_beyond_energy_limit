-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Gaps
public import ShearStability.Abstract.JetSquares

/-!
# The pipe has finitely many critical wavevectors

The fields of the wavevector `(a, m)`, `m = ±1`, are images of the fields of `(0, m)`: with the same components along the axis and the radius. The energy form is then a sum of
squares of eleven functions on the ray, with coefficients that are polynomials in `a`.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Filter Topology Cert
open scoped ContDiff ENNReal ComplexConjugate Interval

variable {a : ℝ} {m : ℤ} {φ ψ : Point → CVec}

/-- The relation between a field of `(0, m)` and its image. -/
def Turned (a : ℝ) (m : ℤ) (φ ψ : Point → CVec) : Prop :=
  ∀ r : ℝ, ψ (0, r, 0) 0 = φ (0, r, 0) 0 ∧ ψ (0, r, 0) 1 = φ (0, r, 0) 1 ∧ ψ (0, r, 0) 2 = φ (0, r, 0) 2 - a * m * r * φ (0, r, 0) 0

/-- A field with another wave number along the axis. -/
theorem isWaveField_turn {k k₀ : ℝ × ℝ} (hψ : IsWaveField (.pipe 1) k ψ) (hk : k.2 = k₀.2) (h0 : k₀.2 ≠ 0) :
    IsWaveField (.pipe 1) k₀ (Retune.retune k₀ k (NearWave.turning k₀.2) ψ) := by
  refine Retune.isWaveField_retune hψ (fun _ => hk) (NearWave.turning k₀.2).contDiff (fun h p => ?_) (fun h => absurd trivial h) (fun _ ϑ p => ?_) fun p => ?_
  · simp [NearWave.turning_apply]
  · rw [NearWave.turning_apply, NearWave.turning_apply]
    ext i
    fin_cases i <;> simp [rotateVec, rotatePoint] <;> ring
  · have h0' : (k₀.2 : ℂ) ≠ 0 := by exact_mod_cast h0
    have hang := congrArg (Retune.divPart k₀ k) (hψ.fderiv_angle trivial p)
    have hspin : Retune.divPart k₀ k (spin (ψ p)) = 0 := by simp [Retune.divPart, spin, hk]
    have hadd : ∀ f g : CVec, Retune.divPart k₀ k (f + g) = Retune.divPart k₀ k f + Retune.divPart k₀ k g := fun f g => by
      simp only [Retune.divPart, PiLp.add_apply]; ring
    have hreal : ∀ (a : ℝ) (f : CVec), Retune.divPart k₀ k (a • f) = a * Retune.divPart k₀ k f := fun a f => by
      simp only [Retune.divPart, PiLp.smul_apply, Complex.real_smul]; ring
    rw [hadd, hadd, hreal, hreal, Retune.divPart_smul, hspin, add_zero] at hang
    have e : ∀ j, fderiv ℝ (NearWave.turning k₀.2) p (axis j) = NearWave.turning k₀.2 (axis j) := fun j => by rw [ContinuousLinearMap.fderiv]
    have a1 : (axis 1).2.2 = 0 := by simp [axis]
    have a2 : (axis 2).2.1 = 0 := by simp [axis]
    rw [hk] at hang
    simp only [Fin.sum_univ_three, e, NearWave.turning_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a1, a2, hk, sub_self]
    push_cast at hang ⊢
    field_simp
    linear_combination hang

theorem sq_eq_one (hm : |m| = 1) : (m : ℂ) ^ 2 = 1 := by
  rcases (abs_eq zero_le_one).1 hm with rfl | rfl <;> norm_num

theorem comp_le {v : EuclideanSpace ℂ (Fin 11)} (i : Fin 11) : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i

theorem norm_int (hm : |m| = 1) : ‖(m : ℂ)‖ = 1 := by
  rcases (abs_eq zero_le_one).1 hm with rfl | rfl <;> simp

theorem retune_ray (hm : |m| = 1) (a b r : ℝ) :
    let χ := Retune.retune (b, (m : ℝ)) (a, (m : ℝ)) (NearWave.turning (m : ℝ)) ψ
    χ (0, r, 0) 0 = ψ (0, r, 0) 0 ∧ χ (0, r, 0) 1 = ψ (0, r, 0) 1 ∧ χ (0, r, 0) 2 = ψ (0, r, 0) 2 + (a - b) * m * r * ψ (0, r, 0) 0 := by
  have hinv : (m : ℂ)⁻¹ = m := by
    rcases (abs_eq zero_le_one).1 hm with rfl | rfl <;> norm_num
  have h1 : Retune.phase (b, (m : ℝ)) (a, (m : ℝ)) (0, r, 0) = 1 := by simp [Retune.phase]
  simp only [Retune.retune, h1, one_smul, NearWave.turning_apply, Retune.divPart, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by simp, by simp, ?_⟩
  simp only [Matrix.cons_val, div_eq_mul_inv]
  push_cast
  rw [hinv]
  ring

/-- Every field of `(0, m)` has an image, and every field of `(a, m)` is one. -/
theorem exists_turned (hm : |m| = 1) (a : ℝ) (hφ : IsWaveField (.pipe 1) (0, m) φ) : ∃ ψ, IsWaveField (.pipe 1) (a, m) ψ ∧ Turned a m φ ψ := by
  have h0 : (m : ℝ) ≠ 0 := by rcases (abs_eq zero_le_one).1 hm with rfl | rfl <;> norm_num
  refine ⟨_, isWaveField_turn (k₀ := (a, (m : ℝ))) hφ rfl h0, fun r => ?_⟩
  obtain ⟨h1, h2, h3⟩ := retune_ray (ψ := φ) hm 0 a r
  exact ⟨h1, h2, h3.trans (by push_cast; ring)⟩

theorem exists_source (hm : |m| = 1) (hψ : IsWaveField (.pipe 1) (a, m) ψ) : ∃ φ, IsWaveField (.pipe 1) (0, m) φ ∧ Turned a m φ ψ := by
  have h0 : (m : ℝ) ≠ 0 := by rcases (abs_eq zero_le_one).1 hm with rfl | rfl <;> norm_num
  refine ⟨_, isWaveField_turn (k₀ := (0, (m : ℝ))) hψ rfl h0, fun r => ?_⟩
  obtain ⟨h1, h2, h3⟩ := retune_ray (ψ := ψ) hm a 0 r
  exact ⟨h1.symm, h2.symm, by rw [h3, h1]; push_cast; ring⟩

/-! ## The functions on the ray -/

/-- The eleven functions. -/
noncomputable def jet₀ (φ : Point → CVec) (r : ℝ) : EuclideanSpace ℂ (Fin 11) :=
  WithLp.toLp 2 ![gradientC φ (0, r, 0) (1, 0), gradientC φ (0, r, 0) (1, 1), gradientC φ (0, r, 0) (1, 2), gradientC φ (0, r, 0) (2, 0), gradientC φ (0, r, 0) (2, 1),
    gradientC φ (0, r, 0) (2, 2), φ (0, r, 0) 0, φ (0, r, 0) 1, φ (0, r, 0) 2, r * gradientC φ (0, r, 0) (1, 0), r * φ (0, r, 0) 0]

noncomputable def jet (φ : Point → CVec) (r : ℝ) : EuclideanSpace ℂ (Fin 11) := ((√r : ℝ) : ℂ) • jet₀ φ r

theorem continuous_jet (hs : ContDiff ℝ ∞ φ) : Continuous (jet φ) := by
  have g : ∀ ji, Continuous fun r : ℝ => gradientC φ (0, r, 0) ji := fun ji =>
    (EuclideanSpace.proj (𝕜 := ℂ) ji).continuous.comp ((wave_continuous_gradientC hs).comp contDiff_ray.continuous)
  have f : ∀ i, Continuous fun r : ℝ => φ (0, r, 0) i := fun i => (contDiff_component hs i).continuous.comp contDiff_ray.continuous
  have hr : Continuous fun r : ℝ => (r : ℂ) := Complex.continuous_ofReal
  refine (Complex.continuous_ofReal.comp Real.continuous_sqrt).smul ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  · exact g _
  · exact g _
  · exact g _
  · exact g _
  · exact g _
  · exact g _
  · exact f _
  · exact f _
  · exact f _
  · exact hr.mul (g _)
  · exact hr.mul (f _)

theorem memLp_unit_of_continuous {E : Type*} [NormedAddCommGroup E] [SecondCountableTopologyEither ℝ E] {f : ℝ → E} (hf : Continuous f) : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => hC r (Ioo_subset_Icc_self hr))

/-- The functions depend linearly on the field. -/
noncomputable def jetL (m : ℤ) : waveSubmodule (.pipe 1) (0, m) →ₗ[ℂ] ℝ → EuclideanSpace ℂ (Fin 11) where
  toFun φ := jet φ.1
  map_add' φ χ := by
    have h : gradientC (φ.1 + χ.1) = gradientC φ.1 + gradientC χ.1 := wave_gradientC_add (IsWaveField.differentiable φ.2) (IsWaveField.differentiable χ.2)
    funext r
    change _ • jet₀ (φ.1 + χ.1) r = ((√r : ℝ) : ℂ) • jet₀ φ.1 r + ((√r : ℝ) : ℂ) • jet₀ χ.1 r
    rw [← smul_add]
    congr 1
    ext i
    fin_cases i <;> simp [jet₀, h, mul_add]
  map_smul' c φ := by
    have h : gradientC (c • φ.1) = c • gradientC φ.1 := wave_gradientC_smul (IsWaveField.differentiable φ.2) c
    funext r
    change _ • jet₀ (c • φ.1) r = c • ((√r : ℝ) : ℂ) • jet₀ φ.1 r
    rw [smul_comm]
    congr 1
    ext i
    fin_cases i <;> simp [jet₀, h] <;> ring

/-! ## The form as a sum of squares -/

/-- The coefficients: `matA + a matB`. -/
def matA : Fin 12 → Fin 11 → ℂ :=
  ![![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] ]
noncomputable def matB (m : ℂ) : Fin 12 → Fin 11 → ℂ :=
  ![fun _ => 0, fun _ => 0, ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -m], fun _ => 0, fun _ => 0, ![0, 0, 0, 0, 0, 0, -m, 0, 0, -m, 0], fun _ => 0, ![0, 0, 0, 0, 0, 0, m, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -Complex.I, 0, 0, 0, 0], fun _ => 0, fun _ => 0, fun _ => 0]
/-- The weights: `wtA + a² wtB`. -/
def wtA (ν : ℝ) : Fin 12 → ℝ := ![0, 0, 0, ν, ν, ν, ν, ν, ν, 1, -1, -1]
def wtB (ν : ℝ) : Fin 12 → ℝ := ![ν, ν, ν, 0, 0, 0, 0, 0, 0, 0, 0, 0]

noncomputable def cf (m : ℤ) (a : ℝ) : Fin 12 → Fin 11 → ℂ := fun l i => matA l i + (a : ℂ) * matB m l i
noncomputable def wt (ν a : ℝ) : Fin 12 → ℝ := fun l => wtA ν l + a ^ 2 * wtB ν l

theorem sqForm_smul {p n : ℕ} (w : Fin p → ℝ) (c : Fin p → Fin n → ℂ) (s : ℂ) (v : EuclideanSpace ℂ (Fin n)) : sqForm w c (s • v) = ‖s‖ ^ 2 * sqForm w c v := by
  rw [sqForm, sqForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : ∑ i, c l i * (s • v) i = s * ∑ i, c l i * v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [PiLp.smul_apply, smul_eq_mul]; ring
  rw [this, norm_mul, mul_pow]; ring

theorem sq_value (ν a : ℝ) (m : ℤ) (v : Fin 11 → ℂ) : sqForm (wt ν a) (cf m a) (WithLp.toLp 2 v) =
    ν * a ^ 2 * (‖v 6‖ ^ 2 + ‖v 7‖ ^ 2 + ‖v 8 - a * m * v 10‖ ^ 2) + ν * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2 - a * m * (v 6 + v 9)‖ ^ 2 + ‖v 3‖ ^ 2 + ‖v 4 + a * m * v 6‖ ^ 2 +
      ‖v 5 - Complex.I * a * v 6‖ ^ 2) + (‖v 10 - v 7‖ ^ 2 - ‖v 10‖ ^ 2 - ‖v 7‖ ^ 2) := by
  have h : ∀ l, ∑ i, cf m a l i * (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 11)) i = (![v 6, v 7, v 8 - a * m * v 10, v 0, v 1, v 2 - a * m * (v 6 + v 9), v 3, v 4 + a * m * v 6,
      v 5 - Complex.I * a * v 6, v 10 - v 7, v 10, v 7] : Fin 12 → ℂ) l := fun l => by
    fin_cases l <;> simp [cf, matA, matB, Fin.sum_univ_succ] <;> ring
  simp only [sqForm, h, wt]
  simp [wtA, wtB, Fin.sum_univ_succ]
  ring

variable (hm : |m| = 1) (hφ : IsWaveField (.pipe 1) (0, m) φ) (hψ : IsWaveField (.pipe 1) (a, m) ψ) (ht : Turned a m φ ψ)
include hm hφ hψ ht

/-- The gradient of the image. -/
theorem grad_turned {r : ℝ} (hr : r ≠ 0) :
    gradientC ψ (0, r, 0) (1, 0) = gradientC φ (0, r, 0) (1, 0) ∧ gradientC ψ (0, r, 0) (1, 1) = gradientC φ (0, r, 0) (1, 1) ∧
    gradientC ψ (0, r, 0) (1, 2) = gradientC φ (0, r, 0) (1, 2) - a * m * (φ (0, r, 0) 0 + r * gradientC φ (0, r, 0) (1, 0)) ∧
    gradientC ψ (0, r, 0) (2, 0) = gradientC φ (0, r, 0) (2, 0) ∧ gradientC ψ (0, r, 0) (2, 1) = gradientC φ (0, r, 0) (2, 1) + a * m * φ (0, r, 0) 0 ∧
    gradientC ψ (0, r, 0) (2, 2) = gradientC φ (0, r, 0) (2, 2) - Complex.I * a * φ (0, r, 0) 0 := by
  have hφ' : IsWaveField (.pipe 1) ((0 : ℝ), (m : ℝ)) φ := hφ
  have d := fun i => hasDerivAt_ray hψ.smooth i r
  have d' := fun i => hasDerivAt_ray hφ.smooth i r
  have e0 : (fun r : ℝ => ψ (0, r, 0) 0) = fun r => φ (0, r, 0) 0 := funext fun r => (ht r).1
  have e1 : (fun r : ℝ => ψ (0, r, 0) 1) = fun r => φ (0, r, 0) 1 := funext fun r => (ht r).2.1
  have e2 : (fun r : ℝ => ψ (0, r, 0) 2) = fun r => φ (0, r, 0) 2 - a * m * r * φ (0, r, 0) 0 := funext fun r => (ht r).2.2
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have s := angle_row hψ r
  have s' := angle_row hφ' r
  have s0 := s 0; have s1 := s 1; have s2 := s 2
  have s0' := s' 0; have s1' := s' 1; have s2' := s' 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero] at s0 s1 s2 s0' s1' s2'
  obtain ⟨t0, t1, t2⟩ := ht r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := d 0; rw [e0] at this; exact this.unique (d' 0)
  · have := d 1; rw [e1] at this; exact this.unique (d' 1)
  · have := d 2; rw [e2] at this
    refine this.unique (((d' 2).sub (((hasDerivAt_id r).ofReal_comp.const_mul ((a : ℂ) * m)).mul (d' 0))).congr_deriv ?_)
    simp only [id, Complex.ofReal_one]; ring
  · refine mul_left_cancel₀ hr' ?_; rw [s0, s0', t0]
  · refine mul_left_cancel₀ hr' ?_; rw [s1, mul_add, s1', t1, t2]; ring
  · refine mul_left_cancel₀ hr' ?_; rw [s2, mul_sub, s2', t1, t2]
    linear_combination (-(Complex.I * a * r * φ (0, r, 0) 0)) * sq_eq_one hm

/-- **The density of the energy of the image is the sum of squares.** -/
theorem dens_eq_sqForm (ν : ℝ) {r : ℝ} (hr : 0 < r) : waveDens ν ψ r = sqForm (wt ν a) (cf m a) (jet φ r) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := grad_turned hm hφ hψ ht hr.ne'
  obtain ⟨t0, t1, t2⟩ := ht r
  have hs : ‖((√r : ℝ) : ℂ)‖ ^ 2 = r := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr.le]
  have nx : ∀ i, ‖gradientC ψ (0, r, 0) (0, i)‖ ^ 2 = a ^ 2 * ‖ψ (0, r, 0) i‖ ^ 2 := fun i => by
    rw [stream_row hψ, mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e : ‖gradientC ψ (0, r, 0)‖ ^ 2 = ∑ j : Fin 3, ∑ i : Fin 3, ‖gradientC ψ (0, r, 0) (j, i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hp : ∀ z w : ℂ, ‖z - w‖ ^ 2 - ‖z‖ ^ 2 - ‖w‖ ^ 2 = -2 * (z * conj w).re := fun z w => by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hsh : shearProd ψ (0, r, 0) = -2 * (r * φ (0, r, 0) 0 * conj (φ (0, r, 0) 1)).re := by
    simp only [shearProd, t0, t1, Complex.ofReal_zero, zero_mul, add_zero, map_mul, Complex.conj_ofReal]
    congr 2; ring
  rw [waveDens, jet, sqForm_smul, hs, jet₀, sq_value, e, hsh, ← hp]
  simp only [Fin.sum_univ_three, nx, g0, g1, g2, g3, g4, g5, t0, t1, t2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have k1 : φ (0, r, 0) 2 - a * m * r * φ (0, r, 0) 0 = φ (0, r, 0) 2 - a * m * (r * φ (0, r, 0) 0) := by ring
  rw [k1]
  ring

/-! ## The two norms -/

/-- The functions are bounded by the gradient of the image and its radial velocity. -/
theorem jet_le {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ‖jet₀ φ r‖ ^ 2 ≤ 22 * ((1 + 2 * |a|) ^ 2 * ‖gradientC ψ (0, r, 0)‖ ^ 2 + ‖ψ (0, r, 0) 1‖ ^ 2) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := grad_turned hm hφ hψ ht hr.1.ne'
  obtain ⟨t0, t1, t2⟩ := ht r
  set g := ‖gradientC ψ (0, r, 0)‖ with hg
  set y := ‖ψ (0, r, 0) 1‖ with hy
  have hA : 0 ≤ |a| := abs_nonneg a
  have hg0 : 0 ≤ g := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have hAg : 0 ≤ |a| * g := mul_nonneg hA hg0
  have en : ∀ ji, ‖gradientC ψ (0, r, 0) ji‖ ≤ g := fun ji => PiLp.norm_apply_le _ ji
  have nm : ∀ z : ℂ, ‖(a : ℂ) * m * z‖ = |a| * ‖z‖ := fun z => by rw [norm_mul, norm_mul, norm_int hm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have nI : ∀ z : ℂ, ‖Complex.I * a * z‖ = |a| * ‖z‖ := fun z => by rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have nr : ∀ z : ℂ, ‖(r : ℂ) * z‖ ≤ ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2.le
  have hφ' : IsWaveField (.pipe 1) ((0 : ℝ), (m : ℝ)) φ := hφ
  have s0 := angle_row hφ' r 0
  have s1 := angle_row hφ' r 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at s0 s1
  have b3 : ‖gradientC φ (0, r, 0) (2, 0)‖ ≤ g := by rw [← g3]; exact en _
  have b6 : ‖φ (0, r, 0) 0‖ ≤ g := by
    have h1 : ‖(r : ℂ) * gradientC φ (0, r, 0) (2, 0)‖ = ‖φ (0, r, 0) 0‖ := by rw [s0, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_int hm, one_mul]
    rw [← h1]; exact (nr _).trans b3
  have b0 : ‖gradientC φ (0, r, 0) (1, 0)‖ ≤ g := by rw [← g0]; exact en _
  have b1 : ‖gradientC φ (0, r, 0) (1, 1)‖ ≤ g := by rw [← g1]; exact en _
  have b2 : ‖gradientC φ (0, r, 0) (1, 2)‖ ≤ g + |a| * (g + g) := by
    have e : gradientC φ (0, r, 0) (1, 2) = gradientC ψ (0, r, 0) (1, 2) + a * m * (φ (0, r, 0) 0 + r * gradientC φ (0, r, 0) (1, 0)) := by rw [g2]; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (en _) ?_)
    rw [nm]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add b6 ((nr _).trans b0))) hA
  have b4 : ‖gradientC φ (0, r, 0) (2, 1)‖ ≤ g + |a| * g := by
    have e : gradientC φ (0, r, 0) (2, 1) = gradientC ψ (0, r, 0) (2, 1) - a * m * φ (0, r, 0) 0 := by rw [g4]; ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add (en _) ?_)
    rw [nm]; exact mul_le_mul_of_nonneg_left b6 hA
  have b5 : ‖gradientC φ (0, r, 0) (2, 2)‖ ≤ g + |a| * g := by
    have e : gradientC φ (0, r, 0) (2, 2) = gradientC ψ (0, r, 0) (2, 2) + Complex.I * a * φ (0, r, 0) 0 := by rw [g5]; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (en _) ?_)
    rw [nI]; exact mul_le_mul_of_nonneg_left b6 hA
  have b7 : ‖φ (0, r, 0) 1‖ ≤ y := by rw [← t1]
  have b8 : ‖φ (0, r, 0) 2‖ ≤ y + (g + |a| * g) := by
    have e : φ (0, r, 0) 2 = Complex.I * m * φ (0, r, 0) 1 - r * gradientC φ (0, r, 0) (2, 1) := by rw [s1]; ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((nr _).trans b4))
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_int hm, one_mul]; exact b7
  have key : ∀ i, ‖jet₀ φ r i‖ ≤ (1 + 2 * |a|) * g + y := fun i => by
    fin_cases i
    · exact b0.trans (by linarith)
    · exact b1.trans (by linarith)
    · exact b2.trans (by linarith)
    · exact b3.trans (by linarith)
    · exact b4.trans (by linarith)
    · exact b5.trans (by linarith)
    · exact b6.trans (by linarith)
    · exact b7.trans (by linarith)
    · exact b8.trans (by linarith)
    · exact ((nr _).trans b0).trans (by linarith)
    · exact ((nr _).trans b6).trans (by linarith)
  have h1 : ‖jet₀ φ r‖ ^ 2 ≤ ∑ _i : Fin 11, ((1 + 2 * |a|) * g + y) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (key i) 2
  refine h1.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg ((1 + 2 * |a|) * g - y)]

/-- The gradient of the image is bounded by the functions. -/
theorem grad_le {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : ‖gradientC ψ (0, r, 0)‖ ^ 2 ≤ 9 * (1 + 2 * |a|) ^ 4 * ‖jet₀ φ r‖ ^ 2 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := grad_turned hm hφ hψ ht hr.1.ne'
  obtain ⟨t0, t1, t2⟩ := ht r
  set V := ‖jet₀ φ r‖ with hV
  have hV0 : 0 ≤ V := norm_nonneg _
  have hA : 0 ≤ |a| := abs_nonneg a
  have hAV : 0 ≤ |a| * V := mul_nonneg hA hV0
  have hAAV : 0 ≤ |a| * (|a| * V) := mul_nonneg hA hAV
  have nm : ∀ z : ℂ, ‖(a : ℂ) * m * z‖ = |a| * ‖z‖ := fun z => by rw [norm_mul, norm_mul, norm_int hm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have nI : ∀ z : ℂ, ‖Complex.I * a * z‖ = |a| * ‖z‖ := fun z => by rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have v := fun i => comp_le (v := jet₀ φ r) i
  have v0 : ‖gradientC φ (0, r, 0) (1, 0)‖ ≤ V := v 0
  have v1 : ‖gradientC φ (0, r, 0) (1, 1)‖ ≤ V := v 1
  have v2 : ‖gradientC φ (0, r, 0) (1, 2)‖ ≤ V := v 2
  have v3 : ‖gradientC φ (0, r, 0) (2, 0)‖ ≤ V := v 3
  have v4 : ‖gradientC φ (0, r, 0) (2, 1)‖ ≤ V := v 4
  have v5 : ‖gradientC φ (0, r, 0) (2, 2)‖ ≤ V := v 5
  have v6 : ‖φ (0, r, 0) 0‖ ≤ V := v 6
  have v7 : ‖φ (0, r, 0) 1‖ ≤ V := v 7
  have v8 : ‖φ (0, r, 0) 2‖ ≤ V := v 8
  have v9 : ‖(r : ℂ) * gradientC φ (0, r, 0) (1, 0)‖ ≤ V := v 9
  have v10 : ‖(r : ℂ) * φ (0, r, 0) 0‖ ≤ V := v 10
  have c0 : ∀ i, ‖ψ (0, r, 0) i‖ ≤ (1 + |a|) * V := fun i => by
    fin_cases i
    · change ‖ψ (0, r, 0) 0‖ ≤ _; rw [t0]; linarith
    · change ‖ψ (0, r, 0) 1‖ ≤ _; rw [t1]; linarith
    · change ‖ψ (0, r, 0) 2‖ ≤ _
      rw [t2, show φ (0, r, 0) 2 - a * m * r * φ (0, r, 0) 0 = φ (0, r, 0) 2 - a * m * (r * φ (0, r, 0) 0) by ring]
      refine (norm_sub_le _ _).trans ?_
      rw [nm]
      have := mul_le_mul_of_nonneg_left v10 hA
      linarith
  have hC : (1 + 2 * |a|) ^ 2 * V = V + 4 * (|a| * V) + 4 * (|a| * (|a| * V)) := by ring
  have key : ∀ ji, ‖gradientC ψ (0, r, 0) ji‖ ≤ (1 + 2 * |a|) ^ 2 * V := by
    rintro ⟨j, i⟩
    rw [hC]
    fin_cases j
    · change ‖gradientC ψ (0, r, 0) (0, i)‖ ≤ _
      rw [stream_row hψ, nI]
      have := mul_le_mul_of_nonneg_left (c0 i) hA
      nlinarith
    · fin_cases i
      · change ‖gradientC ψ (0, r, 0) (1, 0)‖ ≤ _; rw [g0]; linarith
      · change ‖gradientC ψ (0, r, 0) (1, 1)‖ ≤ _; rw [g1]; linarith
      · change ‖gradientC ψ (0, r, 0) (1, 2)‖ ≤ _; rw [g2]
        refine (norm_sub_le _ _).trans ?_
        rw [nm]
        have := mul_le_mul_of_nonneg_left ((norm_add_le (φ (0, r, 0) 0) ((r : ℂ) * gradientC φ (0, r, 0) (1, 0))).trans (add_le_add v6 v9)) hA
        linarith
    · fin_cases i
      · change ‖gradientC ψ (0, r, 0) (2, 0)‖ ≤ _; rw [g3]; linarith
      · change ‖gradientC ψ (0, r, 0) (2, 1)‖ ≤ _; rw [g4]
        refine (norm_add_le _ _).trans ?_
        rw [nm]
        have := mul_le_mul_of_nonneg_left v6 hA
        linarith
      · change ‖gradientC ψ (0, r, 0) (2, 2)‖ ≤ _; rw [g5]
        refine (norm_sub_le _ _).trans ?_
        rw [nI]
        have := mul_le_mul_of_nonneg_left v6 hA
        linarith
  have h1 : ‖gradientC ψ (0, r, 0)‖ ^ 2 ≤ ∑ _i : Fin 3 × Fin 3, ((1 + 2 * |a|) ^ 2 * V) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (key i) 2
  refine h1.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

omit hm hφ ht in
/-- The inequality of Poincaré for the radial velocity. -/
theorem poincare_ray : ∫ r in (0 : ℝ)..1, r * ‖ψ (0, r, 0) 1‖ ^ 2 ≤ ∫ r in (0 : ℝ)..1, r * ‖gradientC ψ (0, r, 0)‖ ^ 2 := by
  have h := isPipeMode_wave hψ
  have hs : ContDiff ℝ 1 fun r : ℝ => ψ (0, r, 0) 1 := h.smooth_V
  have h1 : ψ (0, 1, 0) 1 = 0 := by
    obtain ⟨ρ, h2, h3⟩ := h.zero_V
    exact h3 1 (by rw [abs_one]; exact h2.le)
  have d : ∀ r, deriv (fun r : ℝ => ψ (0, r, 0) 1) r = gradientC ψ (0, r, 0) (1, 1) := fun r => (hasDerivAt_ray hψ.smooth 1 r).deriv
  have p1 := poincare_disc (contDiff_re hs) (by simp [h1])
  have p2 := poincare_disc (contDiff_im hs) (by simp [h1])
  have c0 := hs.continuous
  have c1 := hs.continuous_deriv le_rfl
  have cg : Continuous fun r : ℝ => r * ‖gradientC ψ (0, r, 0)‖ ^ 2 := continuous_id.mul (((wave_continuous_gradientC hψ.smooth).comp contDiff_ray.continuous).norm.pow 2)
  have i1 : IntervalIntegrable (fun r : ℝ => r * (ψ (0, r, 0) 1).re ^ 2) volume 0 1 := (continuous_id.mul ((Complex.continuous_re.comp c0).pow 2)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun r : ℝ => r * (ψ (0, r, 0) 1).im ^ 2) volume 0 1 := (continuous_id.mul ((Complex.continuous_im.comp c0).pow 2)).intervalIntegrable _ _
  have j1 : IntervalIntegrable (fun r : ℝ => r * (deriv (fun r : ℝ => ψ (0, r, 0) 1) r).re ^ 2) volume 0 1 := (continuous_id.mul ((Complex.continuous_re.comp c1).pow 2)).intervalIntegrable _ _
  have j2 : IntervalIntegrable (fun r : ℝ => r * (deriv (fun r : ℝ => ψ (0, r, 0) 1) r).im ^ 2) volume 0 1 := (continuous_id.mul ((Complex.continuous_im.comp c1).pow 2)).intervalIntegrable _ _
  simp only [deriv_re hs, deriv_im hs] at p1 p2
  have e1 : ∫ r in (0 : ℝ)..1, r * ‖ψ (0, r, 0) 1‖ ^ 2 = (∫ r in (0 : ℝ)..1, r * (ψ (0, r, 0) 1).re ^ 2) + ∫ r in (0 : ℝ)..1, r * (ψ (0, r, 0) 1).im ^ 2 := by
    rw [← intervalIntegral.integral_add i1 i2]
    exact intervalIntegral.integral_congr fun r _ => by simp only [Complex.sq_norm, Complex.normSq_apply]; ring
  have e2 : (∫ r in (0 : ℝ)..1, r * (deriv (fun r : ℝ => ψ (0, r, 0) 1) r).re ^ 2) + ∫ r in (0 : ℝ)..1, r * (deriv (fun r : ℝ => ψ (0, r, 0) 1) r).im ^ 2 ≤
      ∫ r in (0 : ℝ)..1, r * ‖gradientC ψ (0, r, 0)‖ ^ 2 := by
    rw [← intervalIntegral.integral_add j1 j2]
    refine intervalIntegral.integral_mono_on zero_le_one (j1.add j2) (cg.intervalIntegrable _ _) fun r hr => ?_
    have h2 : (gradientC ψ (0, r, 0) (1, 1)).re ^ 2 + (gradientC ψ (0, r, 0) (1, 1)).im ^ 2 ≤ ‖gradientC ψ (0, r, 0)‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (gradientC ψ (0, r, 0)) (1, 1)) 2
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      linarith
    rw [d, ← mul_add]
    exact mul_le_mul_of_nonneg_left h2 hr.1
  have n1 : 0 ≤ ∫ r in (0 : ℝ)..1, r * (ψ (0, r, 0) 1).re ^ 2 := intervalIntegral.integral_nonneg zero_le_one fun r hr => mul_nonneg hr.1 (sq_nonneg _)
  have n2 : 0 ≤ ∫ r in (0 : ℝ)..1, r * (ψ (0, r, 0) 1).im ^ 2 := intervalIntegral.integral_nonneg zero_le_one fun r hr => mul_nonneg hr.1 (sq_nonneg _)
  rw [e1]
  linarith

omit hm hφ hψ ht in
theorem norm_jet {r : ℝ} (hr : 0 < r) : ‖jet φ r‖ ^ 2 = r * ‖jet₀ φ r‖ ^ 2 := by
  rw [jet, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr.le]

omit hm hφ hψ ht in
theorem integral_Ioo_eq (f : ℝ → ℝ) : ∫ r in Ioo (0 : ℝ) 1, f r = ∫ r in (0 : ℝ)..1, f r := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

theorem jet_norm_le : ∫ r in Ioo (0 : ℝ) 1, ‖jet φ r‖ ^ 2 ≤ 22 * ((1 + 2 * |a|) ^ 2 + 1) * ∫ r in (0 : ℝ)..1, r * ‖gradientC ψ (0, r, 0)‖ ^ 2 := by
  have cj := (continuous_jet hφ.smooth).norm.pow 2
  have cg : Continuous fun r : ℝ => r * ‖gradientC ψ (0, r, 0)‖ ^ 2 := continuous_id.mul (((wave_continuous_gradientC hψ.smooth).comp contDiff_ray.continuous).norm.pow 2)
  have cv : Continuous fun r : ℝ => r * ‖ψ (0, r, 0) 1‖ ^ 2 := continuous_id.mul (((contDiff_component hψ.smooth 1).continuous.comp contDiff_ray.continuous).norm.pow 2)
  have hp := poincare_ray hψ
  have h1 : ∫ r in Ioo (0 : ℝ) 1, ‖jet φ r‖ ^ 2 ≤ ∫ r in Ioo (0 : ℝ) 1, (22 * (1 + 2 * |a|) ^ 2 * (r * ‖gradientC ψ (0, r, 0)‖ ^ 2) + 22 * (r * ‖ψ (0, r, 0) 1‖ ^ 2)) := by
    refine setIntegral_mono_on ((cj.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self)
      ((((continuous_const.mul cg).add (continuous_const.mul cv)).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun r hr => ?_
    rw [norm_jet hr.1]
    have := mul_le_mul_of_nonneg_left (jet_le hm hφ hψ ht hr) hr.1.le
    linarith
  refine h1.trans ?_
  have cg' : Continuous fun r : ℝ => 22 * (1 + 2 * |a|) ^ 2 * (r * ‖gradientC ψ (0, r, 0)‖ ^ 2) := continuous_const.mul cg
  have cv' : Continuous fun r : ℝ => 22 * (r * ‖ψ (0, r, 0) 1‖ ^ 2) := continuous_const.mul cv
  rw [integral_Ioo_eq, intervalIntegral.integral_add (cg'.intervalIntegrable _ _) (cv'.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

theorem grad_norm_le : ∫ r in (0 : ℝ)..1, r * ‖gradientC ψ (0, r, 0)‖ ^ 2 ≤ 9 * (1 + 2 * |a|) ^ 4 * ∫ r in Ioo (0 : ℝ) 1, ‖jet φ r‖ ^ 2 := by
  have cj := (continuous_jet hφ.smooth).norm.pow 2
  have cg : Continuous fun r : ℝ => r * ‖gradientC ψ (0, r, 0)‖ ^ 2 := continuous_id.mul (((wave_continuous_gradientC hψ.smooth).comp contDiff_ray.continuous).norm.pow 2)
  rw [← integral_Ioo_eq, ← integral_const_mul]
  refine setIntegral_mono_on ((cg.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self)
    (((continuous_const.mul cj).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun r hr => ?_
  rw [norm_jet hr.1]
  have := mul_le_mul_of_nonneg_left (grad_le hm hφ hψ ht hr) hr.1.le
  linarith

theorem integral_sqForm (ν : ℝ) : ∫ r in Ioo (0 : ℝ) 1, sqForm (wt ν a) (cf m a) (jet φ r) = ∫ r in (0 : ℝ)..1, waveDens ν ψ r := by
  rw [← integral_Ioo_eq]
  exact (setIntegral_congr_fun measurableSet_Ioo fun r hr => dens_eq_sqForm hm hφ hψ ht ν hr.1).symm

/-- A gap at `ν^*` in terms of the functions. -/
theorem coercive_jet (h : 0 ≤ ∫ r in (0 : ℝ)..1, waveDens (1 / 84) ψ r) :
    ((pipeFlow 1).supViscosity - 1 / 84) / (22 * ((1 + 2 * |a|) ^ 2 + 1)) * ∫ r in Ioo (0 : ℝ) 1, ‖jet φ r‖ ^ 2 ≤
      ∫ r in Ioo (0 : ℝ) 1, sqForm (wt (pipeFlow 1).supViscosity a) (cf m a) (jet φ r) := by
  have h1 := energy_ge hψ h (pipeFlow 1).supViscosity
  rw [waveEnergy_pipe one_pos hψ, dissipation_pipe hψ] at h1
  have hpi : 0 < 2 * Real.pi := by have := Real.pi_pos; positivity
  have h2 : ((pipeFlow 1).supViscosity - 1 / 84) * ∫ r in (0 : ℝ)..1, r * ‖gradientC ψ (0, r, 0)‖ ^ 2 ≤ ∫ r in (0 : ℝ)..1, waveDens (pipeFlow 1).supViscosity ψ r :=
    le_of_mul_le_mul_left (by linarith) hpi
  rw [integral_sqForm hm hφ hψ ht]
  refine le_trans ?_ h2
  have h3 := mul_le_mul_of_nonneg_left (jet_norm_le hm hφ hψ ht) (sub_pos.2 supViscosity_pipe_gt).le
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

omit hφ hψ ht

/-- The function that gives the functional. -/
noncomputable def zf (r : ℝ) : EuclideanSpace ℂ (Fin 11) := ((√r : ℝ) : ℂ) • EuclideanSpace.single 7 1

omit hm in
theorem inner_zf {φ : Point → CVec} : ∫ r in Ioo (0 : ℝ) 1, inner ℂ (zf r) (jet φ r) = moment φ := by
  rw [moment, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have h : (((√r : ℝ) : ℂ)) * ((√r : ℝ) : ℂ) = r := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.1.le]
  simp only [zf, jet, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, Complex.conj_ofReal, map_one, one_mul]
  change ((√r : ℝ) : ℂ) * (((√r : ℝ) : ℂ) * φ (0, r, 0) 1) = r * φ (0, r, 0) 1
  rw [← mul_assoc, h]

/-- **Finitely many critical wavevectors with a given `m = ±1`.** -/
theorem finite_line : {a : ℝ | (a, (m : ℝ)) ∈ (pipeFlow 1).criticalWavevectors}.Finite := by
  set ν := (pipeFlow 1).supViscosity with hν
  have hadm : (pipeFlow 1).Admissible := pipeFlow_admissible one_pos
  have hm0 : (m : ℝ) ≠ 0 := by rcases (abs_eq zero_le_one).1 hm with rfl | rfl <;> norm_num
  have hδ : 0 < ν - 1 / 84 := sub_pos.2 supViscosity_pipe_gt
  have czf : Continuous zf := (Complex.continuous_ofReal.comp Real.continuous_sqrt).smul continuous_const
  have hfin := finite_of_squares (μ := volume.restrict (Ioo (0 : ℝ) 1)) (jetL m) (fun φ => memLp_unit_of_continuous (continuous_jet φ.2.smooth)) (z := zf)
    (memLp_unit_of_continuous czf) (fun b => wt ν (b - 3)) (fun b => cf m (b - 3))
    (fun l b _ => by
      have : AnalyticAt ℝ (fun b : ℝ => wtA ν l + (b - 3) ^ 2 * wtB ν l) b := by fun_prop
      exact this)
    (fun l i b _ => by
      have h1 : AnalyticAt ℝ (fun b : ℝ => ((b - 3 : ℝ) : ℂ)) b := (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
      exact analyticAt_const.add (h1.mul analyticAt_const))
    (fun b _ φ => ?_) (fun b _ => ⟨_, div_pos hδ (by positivity : 0 < 22 * ((1 + 2 * |b - 3|) ^ 2 + 1)), fun φ hφ => ?_⟩) (b₁ := 1 / 2) (b₂ := 11 / 2) (by norm_num)
    fun b _ hb => ⟨_, div_pos hδ (by positivity : 0 < 22 * ((1 + 2 * |b - 3|) ^ 2 + 1)), fun φ => ?_⟩
  · refine (hfin.image fun b => b - 3).subset fun a ha => ?_
    have h5 : |a| < 5 / 2 := by
      obtain ⟨-, -, -, h⟩ := critical_pipe ha; exact h
    have h6 := abs_lt.1 h5
    refine ⟨a + 3, ⟨by linarith, fun ⟨ε, hε, h⟩ => ?_⟩, by ring⟩
    refine (mem_criticalWavevectors_iff (pipeFlow 1) hadm ha.1 ha.2.1).1 ha ⟨ε / (9 * (1 + 2 * |a|) ^ 4), by positivity, fun ψ hψ _ => ?_⟩
    obtain ⟨φ, hφ, ht⟩ := exists_source hm hψ
    have h1 := h ⟨φ, hφ⟩
    change ε * ∫ r in Ioo (0 : ℝ) 1, ‖jet φ r‖ ^ 2 ≤ ∫ r in Ioo (0 : ℝ) 1, sqForm (wt ν (a + 3 - 3)) (cf m (a + 3 - 3)) (jet φ r) at h1
    rw [add_sub_cancel_right, integral_sqForm hm hφ hψ ht] at h1
    have h2 := grad_norm_le hm hφ hψ ht
    have e1 := waveEnergy_pipe one_pos hψ ν
    have e2 := dissipation_pipe hψ
    have hpi := Real.pi_pos
    change ε / (9 * (1 + 2 * |a|) ^ 4) * ∫ p in (Domain.pipe 1).unitCell, ‖gradientC ψ p‖ ^ 2 ≤ (waveEnergy (pipeFlow 1) ν ψ (gradientC ψ) ψ (gradientC ψ)).re
    rw [e1, e2, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h3 : ε * ∫ r in (0 : ℝ)..1, r * ‖gradientC ψ (0, r, 0)‖ ^ 2 ≤ 9 * (1 + 2 * |a|) ^ 4 * ∫ r in (0 : ℝ)..1, waveDens ν ψ r := by
      refine (mul_le_mul_of_nonneg_left h2 hε.le).trans ?_
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 9 * (1 + 2 * |a|) ^ 4)
      linarith
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * Real.pi)
    linarith
  · obtain ⟨ψ, hψ, ht⟩ := exists_turned hm (b - 3) φ.2
    change 0 ≤ ∫ r in Ioo (0 : ℝ) 1, sqForm (wt ν (b - 3)) (cf m (b - 3)) (jet φ.1 r)
    rw [integral_sqForm hm φ.2 hψ ht]
    have h := waveEnergy_nonneg (pipeFlow 1) hadm (k := (b - 3, (m : ℝ))) (fun _ => ⟨m, rfl⟩) (fun h => hm0 (congrArg Prod.snd h)) hψ.isWeakWave
    rw [waveEnergy_pipe one_pos hψ] at h
    exact nonneg_of_mul_nonneg_right h (by have := Real.pi_pos; positivity)
  · obtain ⟨ψ, hψ, ht⟩ := exists_turned hm (b - 3) φ.2
    refine coercive_jet hm φ.2 hψ ht (dens_nonneg_ker hψ ?_)
    have h1 : moment φ.1 = 0 := by rw [← inner_zf]; exact hφ
    have h2 : moment ψ = moment φ.1 := intervalIntegral.integral_congr fun r _ => by
      change (r : ℂ) * ψ (0, r, 0) 1 = r * φ.1 (0, r, 0) 1
      rw [(ht r).2.1]
    rw [h2, h1]
  · obtain ⟨ψ, hψ, ht⟩ := exists_turned hm (b - 3) φ.2
    refine coercive_jet hm φ.2 hψ ht (dens_nonneg_far (Or.inr ?_) hψ)
    rcases hb with hb | hb
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

omit hm in
/-- **The hypothesis (H1) for the pipe of length one.** -/
theorem hypothesisH1_pipe : (pipeFlow 1).HypothesisH1 := by
  refine ⟨criticalWavevectors_nonempty (pipeFlow 1) (pipeFlow_admissible one_pos), ?_, fun k hk => simple_pipe hk⟩
  have h1 := finite_line (m := 1) (by norm_num)
  have h2 := finite_line (m := -1) (by norm_num)
  refine ((h1.image fun a => (a, (((1 : ℤ)) : ℝ))).union (h2.image fun a => (a, (((-1 : ℤ)) : ℝ)))).subset fun k hk => ?_
  obtain ⟨m, hm, e, -⟩ := critical_pipe hk
  rw [e] at hk ⊢
  rcases (abs_eq zero_le_one).1 hm with rfl | rfl
  · exact Or.inl ⟨k.1, hk, rfl⟩
  · exact Or.inr ⟨k.1, hk, rfl⟩

end ShearStability.Tube
