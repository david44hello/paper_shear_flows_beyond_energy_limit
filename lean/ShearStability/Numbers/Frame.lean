-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Trap

/-!
# From two inequalities to global stability

The two inequalities, for all fields of `V`: a lower bound for the energy form around a mean flow `g` at one viscosity `ν₁`, and the decrease of the modified energy
for two rolls `φ`, `ψ`, with a free phase `(c, s)` and a free amplitude `A'`. They give global stability for all `ν` between `ν₁` and a viscosity `ν₂` with nonnegative energy form.
-/

@[expose] public section

namespace ShearStability.Abstract.EnergySystem

open MeasureTheory Set Filter Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (E : EnergySystem H V)

/-- The shift `g` at `ν₁` gives the shift `θ g` at `ν = θ ν₁ + (1 - θ) ν₂`, with the same radius of the trap. -/
theorem trap_of_shift_between {ν₁ ν₂ ν ℓ C : ℝ} (hℓ : 0 < ℓ) (h₁ : ν₁ ≤ ν) (h₂ : ν < ν₂) {g : V} (hg : g ∈ E.test) (hprod : ∀ u, E.prod g u = 0)
    (hskw : ∀ u, E.skw u g = 0) (hconv : ∀ (θ : ℝ) h, E.conv (θ • g) h = θ * E.conv g h) (hconv' : ∀ (θ : ℝ) h, E.conv g (θ • h) = θ ^ 2 * E.conv g h)
    (h : ∀ v, ℓ / 2 * ‖E.emb v + E.emb g‖ ^ 2 - C ≤ E.energy ν₁ v - E.lin ν₁ v g - E.conv g (E.emb v)) (hpos : ∀ v, 0 ≤ E.energy ν₂ v)
    (hC : ν₂ * E.dir g g ≤ 8 * C) (hC₀ : 0 ≤ C) {u : ℝ → H} {w : ℝ → V} (hu : E.IsSolution ν u w) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ T : ℝ, ∀ t, T ≤ t → ‖u t + θ • E.emb g‖ ^ 2 ≤ 2 * C / ℓ + ε := by
  have h12 : 0 < ν₂ - ν₁ := by linarith
  let θ : ℝ := (ν₂ - ν) / (ν₂ - ν₁)
  have hθ : 0 < θ := div_pos (by linarith) h12
  have hθ1 : θ ≤ 1 := (div_le_one h12).2 (by linarith)
  have hν : ν = θ * ν₁ + (1 - θ) * ν₂ := by
    have : θ * (ν₂ - ν₁) = ν₂ - ν := div_mul_cancel₀ _ h12.ne'
    linarith
  have hprod' : ∀ u, E.prod u g = 0 := fun u => by rw [E.prod_symm]; exact hprod u
  have hlin : ∀ (ν : ℝ) v, E.lin ν v g = -ν * E.dir v g := fun ν v => by rw [lin, hprod', hskw]; ring
  have key : ∀ v, θ * ℓ / 2 * ‖E.emb v + E.emb (θ • g)‖ ^ 2 - (θ ^ 3 * C + (1 - θ) * θ ^ 2 * (ν₂ * E.dir g g) / 4) ≤
      E.energy ν v - E.lin ν v (θ • g) - E.conv (θ • g) (E.emb v) := by
    intro v
    have a1 := h (θ⁻¹ • v)
    have a2 := hpos (v + (θ / 2) • g)
    rw [hlin, map_smul E.emb, hconv'] at a1
    have e1 : ‖θ⁻¹ • E.emb v + E.emb g‖ ^ 2 = (θ⁻¹) ^ 2 * ‖E.emb v + E.emb (θ • g)‖ ^ 2 := by
      have : θ⁻¹ • E.emb v + E.emb g = θ⁻¹ • (E.emb v + E.emb (θ • g)) := by
        rw [smul_add, map_smul, smul_smul, inv_mul_cancel₀ hθ.ne', one_smul]
      rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have e2 : E.energy ν₁ (θ⁻¹ • v) = (θ⁻¹) ^ 2 * E.energy ν₁ v := by
      simp only [energy, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
    have e3 : E.energy ν₂ (v + (θ / 2) • g) = E.energy ν₂ v + ν₂ * θ * E.dir v g + θ ^ 2 * (ν₂ * E.dir g g) / 4 := by
      simp only [energy, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hprod, hprod', E.dir_symm g v]; ring
    have e0 : E.dir (θ⁻¹ • v) g = θ⁻¹ * E.dir v g := by simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [e1, e2, e0] at a1
    rw [e3] at a2
    have a3 : ℓ / 2 * ‖E.emb v + E.emb (θ • g)‖ ^ 2 - θ ^ 2 * C ≤ E.energy ν₁ v + θ * ν₁ * E.dir v g - E.conv g (E.emb v) := by
      have := mul_le_mul_of_nonneg_left a1 (sq_nonneg θ)
      have i1 : θ ^ 2 * (θ⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hθ.ne', one_pow]
      have i2 : θ ^ 2 * θ⁻¹ = θ := by field_simp
      have l1 : θ ^ 2 * (ℓ / 2 * ((θ⁻¹) ^ 2 * ‖E.emb v + E.emb (θ • g)‖ ^ 2) - C) = ℓ / 2 * ‖E.emb v + E.emb (θ • g)‖ ^ 2 - θ ^ 2 * C := by
        linear_combination (ℓ / 2 * ‖E.emb v + E.emb (θ • g)‖ ^ 2) * i1
      have l2 : θ ^ 2 * ((θ⁻¹) ^ 2 * E.energy ν₁ v - -ν₁ * (θ⁻¹ * E.dir v g) - (θ⁻¹) ^ 2 * E.conv g (E.emb v)) =
          E.energy ν₁ v + θ * ν₁ * E.dir v g - E.conv g (E.emb v) := by
        linear_combination (E.energy ν₁ v - E.conv g (E.emb v)) * i1 + (ν₁ * E.dir v g) * i2
      rwa [l1, l2] at this
    have b1 := mul_le_mul_of_nonneg_left a3 hθ.le
    have b2 := mul_nonneg (by linarith : 0 ≤ 1 - θ) a2
    have e4 : E.energy ν v = θ * E.energy ν₁ v + (1 - θ) * E.energy ν₂ v := by simp only [energy]; rw [hν]; ring
    have e5 : E.lin ν v (θ • g) = -ν * (θ * E.dir v g) := by
      have : E.lin ν v (θ • g) = θ * E.lin ν v g := by
        simp only [lin, map_smul, smul_eq_mul]; ring
      rw [this, hlin]; ring
    rw [e4, e5, hconv, hν]
    linarith
  obtain ⟨T, hT⟩ := E.trap_of_shift (mul_pos hθ hℓ) (E.test.smul_mem θ hg) key hu hε
  refine ⟨θ, T, fun t ht => ?_⟩
  have h3 := hT t ht
  rw [map_smul] at h3
  refine h3.trans (add_le_add_left ?_ ε)
  rw [div_le_div_iff₀ (mul_pos hθ hℓ) hℓ]
  have c1 : θ ^ 3 * C + (1 - θ) * θ ^ 2 * (ν₂ * E.dir g g) / 4 ≤ θ * C := by
    have := mul_le_mul_of_nonneg_left hC (by have := sub_nonneg.2 hθ1; positivity : 0 ≤ (1 - θ) * θ ^ 2 / 4)
    have h5 : 0 ≤ C * (θ * (1 - θ) ^ 2) := by positivity
    linarith
  nlinarith [mul_le_mul_of_nonneg_right c1 hℓ.le]

omit [CompleteSpace H] [CompleteSpace V] in
/-- Bessel's inequality for two orthogonal vectors with a bound of their norms. -/
theorem bessel_two {e f : H} (hef : inner ℝ e f = 0) {N : ℝ} (hN : 0 ≤ N) (he : ‖e‖ ^ 2 ≤ N) (hf : ‖f‖ ^ 2 ≤ N) (h : H) :
    inner ℝ h e ^ 2 + inner ℝ h f ^ 2 ≤ N * ‖h‖ ^ 2 := by
  set x := inner ℝ h e
  set y := inner ℝ h f
  have h1 : inner ℝ h (x • e + y • f) = x ^ 2 + y ^ 2 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
  have h2 : ‖x • e + y • f‖ ^ 2 ≤ N * (x ^ 2 + y ^ 2) := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hef, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have h3 := mul_le_mul_of_nonneg_left he (sq_nonneg x)
    have h4 := mul_le_mul_of_nonneg_left hf (sq_nonneg y)
    simp only [mul_zero, add_zero]
    linarith
  have h3 : (x ^ 2 + y ^ 2) ^ 2 ≤ ‖h‖ ^ 2 * (N * (x ^ 2 + y ^ 2)) := by
    calc (x ^ 2 + y ^ 2) ^ 2 = (inner ℝ h (x • e + y • f)) ^ 2 := by rw [h1]
      _ ≤ (‖h‖ * ‖x • e + y • f‖) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖h‖ ^ 2 * ‖x • e + y • f‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  rcases (by positivity : 0 ≤ x ^ 2 + y ^ 2).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    linarith

/-- The phase of a vector in the plane. -/
theorem exists_phase (x y : ℝ) : ∃ c s ρ : ℝ, c ^ 2 + s ^ 2 = 1 ∧ 0 ≤ ρ ∧ x = ρ * c ∧ y = ρ * s := by
  rcases (by positivity : 0 ≤ x ^ 2 + y ^ 2).eq_or_lt with h0 | h0
  · exact ⟨1, 0, 0, by norm_num, le_rfl, by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  · have hp := Real.sqrt_pos.2 h0
    refine ⟨x / √(x ^ 2 + y ^ 2), y / √(x ^ 2 + y ^ 2), √(x ^ 2 + y ^ 2), ?_, hp.le, by field_simp, by field_simp⟩
    rw [div_pow, div_pow, Real.sq_sqrt h0.le, ← add_div, div_self h0.ne']

/-- The modified energy of two rolls. -/
def twoRolls (κ₁ : ℝ) {φ ψ : V} (hφ : φ ∈ E.test) (hψ : ψ ∈ E.test) : E.TestForm :=
  ⟨2, fun _ => κ₁, ![φ, ψ], fun i => by fin_cases i <;> assumption⟩

variable {E}

omit [CompleteSpace H] [CompleteSpace V] in
theorem twoRolls_val (κ₁ : ℝ) {φ ψ : V} (hφ : φ ∈ E.test) (hψ : ψ ∈ E.test) (h : H) :
    (E.twoRolls κ₁ hφ hψ).val h = κ₁ * (inner ℝ h (E.emb φ) ^ 2 + inner ℝ h (E.emb ψ) ^ 2) := by
  change ∑ i : Fin 2, κ₁ * inner ℝ h (E.emb (![φ, ψ] i)) ^ 2 = _
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [Matrix.cons_val_zero]
  ring

omit [CompleteSpace H] [CompleteSpace V] in
theorem twoRolls_rate (κ₁ : ℝ) {φ ψ : V} (hφ : φ ∈ E.test) (hψ : ψ ∈ E.test) (hφL : ∀ v, E.skw v φ = E.prod v φ) (hψL : ∀ v, E.skw v ψ = E.prod v ψ)
    (ν : ℝ) (v : V) : (E.twoRolls κ₁ hφ hψ).rate ν v =
      -2 * κ₁ * ν * (inner ℝ (E.emb v) (E.emb φ) * E.dir v φ + inner ℝ (E.emb v) (E.emb ψ) * E.dir v ψ) := by
  change 2 * ∑ i : Fin 2, κ₁ * inner ℝ (E.emb v) (E.emb (![φ, ψ] i)) * E.lin ν v (![φ, ψ] i) = _
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [Matrix.cons_val_zero, lin, hφL, hψL]
  ring

omit [CompleteSpace H] [CompleteSpace V] in
theorem twoRolls_cubic (κ₁ : ℝ) {φ ψ : V} (hφ : φ ∈ E.test) (hψ : ψ ∈ E.test) (h : H) :
    (E.twoRolls κ₁ hφ hψ).cubic h = 2 * κ₁ * (inner ℝ h (E.emb φ) * E.conv φ h + inner ℝ h (E.emb ψ) * E.conv ψ h) := by
  change 2 * ∑ i : Fin 2, κ₁ * inner ℝ h (E.emb (![φ, ψ] i)) * E.conv (![φ, ψ] i) h = _
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [Matrix.cons_val_zero]
  ring

/-- The arithmetic of the decrease: `D` is the dissipation, `G`, `S`, `T` belong to the combination of the rolls in the direction of the projection. -/
private theorem decrease_arith {e D n κ₁ ν ν₀ r δ ρ G T : ℝ} (hD : 0 ≤ D) (hδ : δ ≤ (ν - ν₀) / 2)
    (b1 : r * n ≤ e + κ₁ * ν₀ * (ρ * G) - κ₁ * ρ * T + δ * D) (b2 : (ν - ν₀) * (-(1 / 2) * D) ≤ (ν - ν₀) * (κ₁ * (ρ * G))) :
    -2 * (e + (ν - ν₀) * D) + -2 * κ₁ * ν * (ρ * G) + 2 * κ₁ * (ρ * T) ≤ -(2 * r) * n := by
  have b3 := mul_le_mul_of_nonneg_right hδ hD
  linarith

omit [CompleteSpace H] [CompleteSpace V] in
/-- The decrease of the modified energy inside the trap. -/
theorem twoRolls_decrease {ν₀ ν κ₁ κ A r δ : ℝ} (hν : ν₀ + 2 * δ ≤ ν) (hν' : ν₀ ≤ ν) {φ ψ : V} (hφ : φ ∈ E.test) (hψ : ψ ∈ E.test)
    (hφL : ∀ v, E.skw v φ = E.prod v φ) (hψL : ∀ v, E.skw v ψ = E.prod v ψ) (hκ₁ : 0 < κ₁) (hA : 0 < A) {v : V} (hD : 0 ≤ E.dir v v)
    (hB : ∀ c s A', c ^ 2 + s ^ 2 = 1 → 0 ≤ A' → A' ≤ A → r * ‖E.emb v‖ ^ 2 ≤ E.energy ν₀ v +
      κ₁ * ν₀ * ((c * inner ℝ (E.emb v) (E.emb φ) + s * inner ℝ (E.emb v) (E.emb ψ)) * (c * E.dir v φ + s * E.dir v ψ)) +
      κ * (s * inner ℝ (E.emb v) (E.emb φ) - c * inner ℝ (E.emb v) (E.emb ψ)) ^ 2 - A' * (c * E.conv φ (E.emb v) + s * E.conv ψ (E.emb v)) + δ * E.dir v v)
    (hB' : ∀ c s, c ^ 2 + s ^ 2 = 1 → -(1 / 2) * E.dir v v ≤
      κ₁ * ((c * inner ℝ (E.emb v) (E.emb φ) + s * inner ℝ (E.emb v) (E.emb ψ)) * (c * E.dir v φ + s * E.dir v ψ)))
    (hv : (E.twoRolls κ₁ hφ hψ).val (E.emb v) ≤ A ^ 2 / κ₁) :
    -2 * E.energy ν v + (E.twoRolls κ₁ hφ hψ).rate ν v + (E.twoRolls κ₁ hφ hψ).cubic (E.emb v) ≤ -(2 * r) * ‖E.emb v‖ ^ 2 := by
  rw [twoRolls_val, le_div_iff₀ hκ₁] at hv
  rw [twoRolls_rate κ₁ hφ hψ hφL hψL, twoRolls_cubic]
  obtain ⟨c, s, ρ, hcs, hρ, hx, hy⟩ := exists_phase (inner ℝ (E.emb v) (E.emb φ)) (inner ℝ (E.emb v) (E.emb ψ))
  rw [hx, hy] at hv
  have hρA : κ₁ * ρ ≤ A := by
    have h1 : (κ₁ * ρ) ^ 2 ≤ A ^ 2 := by
      have h2 : (ρ * c) ^ 2 + (ρ * s) ^ 2 = ρ ^ 2 := by linear_combination ρ ^ 2 * hcs
      rw [h2] at hv
      linarith
    exact (abs_le_of_sq_le_sq' h1 hA.le).2
  have b1 := hB c s (κ₁ * ρ) hcs (by positivity) hρA
  have b2 := mul_le_mul_of_nonneg_left (hB' c s hcs) (by linarith : 0 ≤ ν - ν₀)
  have e : E.energy ν v = E.energy ν₀ v + (ν - ν₀) * E.dir v v := by simp only [energy]; ring
  rw [hx, hy] at b1 b2
  have e1 : c * (ρ * c) + s * (ρ * s) = ρ := by linear_combination ρ * hcs
  have e2 : s * (ρ * c) - c * (ρ * s) = 0 := by ring
  rw [e1] at b1 b2
  rw [e2] at b1
  have key := decrease_arith (e := E.energy ν₀ v) (n := ‖E.emb v‖ ^ 2) (r := r) (T := c * E.conv φ (E.emb v) + s * E.conv ψ (E.emb v)) hD
    (by linarith : δ ≤ (ν - ν₀) / 2) (by linarith) b2
  rw [e, hx, hy]
  linarith

/-- The arithmetic of the trap. -/
private theorem trap_arith {M A x n ε R : ℝ} (hM : 0 ≤ M) (hε : ε = (A ^ 2 - M * R) / (M + 1)) (hpos : M * R < A ^ 2) (h1 : x ≤ M * n) (h2 : n ≤ R + ε) : x ≤ A ^ 2 := by
  have h3 := mul_le_mul_of_nonneg_left h2 hM
  have h4 : M * ε ≤ A ^ 2 - M * R := by
    rw [hε, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

variable (E)

/-- **Two inequalities give global stability.** -/
theorem stable_of_numbers {ν₀ ν₁ ν₂ ν ℓ C κ₁ κ A r δ N : ℝ} (hν₀ : 0 ≤ ν₀) (hδ : 0 ≤ δ) (hν₁ : ν₀ + 2 * δ < ν₁) (h₁ : ν₁ ≤ ν) (h₂ : ν < ν₂)
    -- the trap
    (hℓ : 0 < ℓ) {g : V} (hg : g ∈ E.test) (hprod : ∀ u, E.prod g u = 0) (hskw : ∀ u, E.skw u g = 0) (hconv : ∀ (θ : ℝ) h, E.conv (θ • g) h = θ * E.conv g h)
    (hconv' : ∀ (θ : ℝ) h, E.conv g (θ • h) = θ ^ 2 * E.conv g h)
    (h : ∀ v, ℓ / 2 * ‖E.emb v + E.emb g‖ ^ 2 - C ≤ E.energy ν₁ v - E.lin ν₁ v g - E.conv g (E.emb v)) (hpos : ∀ v, 0 ≤ E.energy ν₂ v)
    (hC : ν₂ * E.dir g g ≤ 8 * C) (hC₀ : 0 ≤ C)
    -- the rolls
    {φ ψ : V} (hφ : φ ∈ E.test) (hψ : ψ ∈ E.test) (hφL : ∀ v, E.skw v φ = E.prod v φ) (hψL : ∀ v, E.skw v ψ = E.prod v ψ)
    (hgφ : inner ℝ (E.emb g) (E.emb φ) = 0) (hgψ : inner ℝ (E.emb g) (E.emb ψ) = 0) (hφψ : inner ℝ (E.emb φ) (E.emb ψ) = 0)
    (hφN : ‖E.emb φ‖ ^ 2 ≤ N) (hψN : ‖E.emb ψ‖ ^ 2 ≤ N)
    -- the decrease
    (hκ₁ : 0 < κ₁) (hA : 0 < A) (hr : 0 < r)
    (hB : ∀ v c s A', c ^ 2 + s ^ 2 = 1 → 0 ≤ A' → A' ≤ A → r * ‖E.emb v‖ ^ 2 ≤ E.energy ν₀ v +
      κ₁ * ν₀ * ((c * inner ℝ (E.emb v) (E.emb φ) + s * inner ℝ (E.emb v) (E.emb ψ)) * (c * E.dir v φ + s * E.dir v ψ)) +
      κ * (s * inner ℝ (E.emb v) (E.emb φ) - c * inner ℝ (E.emb v) (E.emb ψ)) ^ 2 - A' * (c * E.conv φ (E.emb v) + s * E.conv ψ (E.emb v)) + δ * E.dir v v)
    (hB' : ∀ v c s, c ^ 2 + s ^ 2 = 1 → -(1 / 2) * E.dir v v ≤
      κ₁ * ((c * inner ℝ (E.emb v) (E.emb φ) + s * inner ℝ (E.emb v) (E.emb ψ)) * (c * E.dir v φ + s * E.dir v ψ)))
    -- the numbers
    (hnum : κ₁ ^ 2 * N * (2 * C / ℓ) < A ^ 2) : E.Stable ν := by
  have hN : 0 ≤ N := (sq_nonneg _).trans hφN
  have hD : ∀ v, 0 ≤ E.dir v v := fun v => by
    obtain ⟨c, hc, h⟩ := E.dir_coercive
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (h v)
  have hν : 0 < ν := by linarith
  refine E.stable_of_trap (c := 2 * r) (q₀ := A ^ 2 / κ₁) (by linarith) (by positivity) (E.twoRolls κ₁ hφ hψ)
    (fun h => by rw [twoRolls_val]; positivity)
    (fun v hv => twoRolls_decrease (by linarith) (by linarith) hφ hψ hφL hψL hκ₁ hA (hD v) (hB v) (hB' v) hv) ?_
  intro u w hu
  have hM : 0 ≤ κ₁ ^ 2 * N := by positivity
  have hε : 0 < (A ^ 2 - κ₁ ^ 2 * N * (2 * C / ℓ)) / (κ₁ ^ 2 * N + 1) := div_pos (by linarith) (by positivity)
  obtain ⟨θ, T, hT⟩ := E.trap_of_shift_between hℓ h₁ h₂ hg hprod hskw hconv hconv' h hpos hC hC₀ hu hε
  refine ⟨T, fun t ht => ?_⟩
  have h4 := bessel_two hφψ hN hφN hψN (u t + θ • E.emb g)
  rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, hgφ, hgψ, mul_zero, add_zero, add_zero] at h4
  rw [twoRolls_val, le_div_iff₀ hκ₁]
  refine trap_arith hM rfl hnum ?_ (hT t ht)
  have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg κ₁)
  linarith

end ShearStability.Abstract.EnergySystem
