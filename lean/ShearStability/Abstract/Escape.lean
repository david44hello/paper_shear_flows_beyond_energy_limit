-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.ChainRule

/-!
# A growing functional makes zero unstable for every solution that starts where it is positive
-/

@[expose] public section

namespace ShearStability.Abstract

open MeasureTheory Set Filter Topology

namespace EnergySystem

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V] (E : EnergySystem H V)

private theorem growth_val_smul (Q : E.TestForm) (a : ℝ) (h : H) :
    Q.val (a • h) = a ^ 2 * Q.val h := by
  classical
  unfold TestForm.val
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [inner_smul_left, mul_pow, mul_assoc, mul_left_comm, mul_comm]

private theorem growth_upper_bound (Q : E.TestForm) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : H, Q.val h - ‖h‖ ^ 2 ≤ C * ‖h‖ ^ 2 := by
  classical
  let A : ℝ := ∑ i, |Q.coef i| * ‖E.emb (Q.field i)‖ ^ 2
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (abs_nonneg _) (sq_nonneg _)
  refine ⟨A + 1, by linarith, ?_⟩
  intro h
  have hterm : ∀ i : Fin Q.n,
      Q.coef i * inner ℝ h (E.emb (Q.field i)) ^ 2 ≤
        (|Q.coef i| * ‖E.emb (Q.field i)‖ ^ 2) * ‖h‖ ^ 2 := by
    intro i
    have hi :
        |inner ℝ h (E.emb (Q.field i))| ≤ ‖h‖ * ‖E.emb (Q.field i)‖ := by
      simpa only [Real.norm_eq_abs] using
        (norm_inner_le_norm (𝕜 := ℝ) h (E.emb (Q.field i)))
    have hsq :
        inner ℝ h (E.emb (Q.field i)) ^ 2 ≤
          ‖E.emb (Q.field i)‖ ^ 2 * ‖h‖ ^ 2 := by
      calc
        inner ℝ h (E.emb (Q.field i)) ^ 2 =
            |inner ℝ h (E.emb (Q.field i))| ^ 2 := (sq_abs _).symm
        _ ≤ (‖h‖ * ‖E.emb (Q.field i)‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = ‖E.emb (Q.field i)‖ ^ 2 * ‖h‖ ^ 2 := by ring
    calc
      Q.coef i * inner ℝ h (E.emb (Q.field i)) ^ 2 ≤
          |Q.coef i| * inner ℝ h (E.emb (Q.field i)) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |Q.coef i| * (‖E.emb (Q.field i)‖ ^ 2 * ‖h‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      _ = (|Q.coef i| * ‖E.emb (Q.field i)‖ ^ 2) * ‖h‖ ^ 2 := by ring
  have hv : Q.val h ≤ A * ‖h‖ ^ 2 := by
    calc
      Q.val h ≤ ∑ i, (|Q.coef i| * ‖E.emb (Q.field i)‖ ^ 2) * ‖h‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = A * ‖h‖ ^ 2 := by
        dsimp [A]
        rw [Finset.sum_mul]
  nlinarith [sq_nonneg ‖h‖]

private theorem growth_exists_small_positive (Q : E.TestForm)
    (hpos : ∃ h : H, ‖h‖ ^ 2 < Q.val h) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u₀ : H, ‖u₀‖ < δ ∧ 0 < Q.val u₀ - ‖u₀‖ ^ 2 := by
  obtain ⟨h, hh⟩ := hpos
  let a : ℝ := δ / (2 * (‖h‖ + 1))
  have hd : 0 < 2 * (‖h‖ + 1) := by positivity
  have ha : 0 < a := div_pos hδ hd
  have hae : a * (2 * (‖h‖ + 1)) = δ := by
    dsimp [a]
    exact div_mul_cancel₀ _ (ne_of_gt hd)
  refine ⟨a • h, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    nlinarith [norm_nonneg h]
  · rw [growth_val_smul E Q a h, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha, mul_pow]
    have hp : 0 < a ^ 2 * (Q.val h - ‖h‖ ^ 2) :=
      mul_pos (pow_pos ha 2) (sub_pos.mpr hh)
    nlinarith

private theorem growth_differential_lower {ν : ℝ} (Q : E.TestForm)
    {c C₁ r : ℝ} (hc : 0 < c)
    (hrate : ∀ v, c * ‖v‖ ^ 2 ≤ Q.rate ν v + 2 * E.energy ν v)
    (hC₁ : 0 ≤ C₁)
    (hcubic : ∀ h, |Q.cubic h| ≤ C₁ * ‖h‖ ^ 3)
    (hr : 0 < r)
    (habsorb : C₁ * r * (‖E.emb‖ + 1) ^ 2 ≤ c / 2)
    {h : H} {v : V} (hlift : E.emb v = h) (hsmall : ‖h‖ ≤ r) :
    (c / (2 * (‖E.emb‖ + 1) ^ 2)) * ‖h‖ ^ 2 ≤
      Q.rate ν v + Q.cubic h + 2 * E.energy ν v := by
  let e : ℝ := ‖E.emb‖ + 1
  have he : 0 < e := by
    dsimp [e]
    positivity
  have hen : ‖E.emb‖ ≤ e := by
    dsimp [e]
    linarith
  have hnorm : ‖h‖ ≤ e * ‖v‖ := by
    calc
      ‖h‖ = ‖E.emb v‖ := congrArg norm hlift.symm
      _ ≤ ‖E.emb‖ * ‖v‖ := E.emb.le_opNorm v
      _ ≤ e * ‖v‖ :=
        mul_le_mul_of_nonneg_right hen (norm_nonneg _)
  have hnorm_sq : ‖h‖ ^ 2 ≤ e ^ 2 * ‖v‖ ^ 2 := by
    simpa only [mul_pow] using
      (pow_le_pow_left₀ (norm_nonneg h) hnorm 2)
  have hcub_small : C₁ * ‖h‖ ^ 3 ≤ (c / 2) * ‖v‖ ^ 2 := by
    calc
      C₁ * ‖h‖ ^ 3 = (C₁ * ‖h‖) * ‖h‖ ^ 2 := by ring
      _ ≤ (C₁ * r) * ‖h‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsmall hC₁) (sq_nonneg _)
      _ ≤ (C₁ * r) * (e ^ 2 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sq (mul_nonneg hC₁ hr.le)
      _ = (C₁ * r * e ^ 2) * ‖v‖ ^ 2 := by ring
      _ ≤ (c / 2) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right habsorb (sq_nonneg _)
  have hcub_lower : -(C₁ * ‖h‖ ^ 3) ≤ Q.cubic h :=
    (abs_le.mp (hcubic h)).1
  have hlin :
      (c / 2) * ‖v‖ ^ 2 ≤ Q.rate ν v + Q.cubic h + 2 * E.energy ν v := by
    linarith [hrate v]
  have hden : 0 < 2 * e ^ 2 := by positivity
  have hk : 0 < c / (2 * e ^ 2) := div_pos hc hden
  have hcancel : (c / (2 * e ^ 2)) * (2 * e ^ 2) = c :=
    div_mul_cancel₀ _ (ne_of_gt hden)
  have hke : (c / (2 * e ^ 2)) * e ^ 2 = c / 2 := by
    nlinarith
  change (c / (2 * e ^ 2)) * ‖h‖ ^ 2 ≤ _
  calc
    (c / (2 * e ^ 2)) * ‖h‖ ^ 2 ≤
        (c / (2 * e ^ 2)) * (e ^ 2 * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm_sq hk.le
    _ = (c / 2) * ‖v‖ ^ 2 := by
      rw [← mul_assoc, hke]
    _ ≤ Q.rate ν v + Q.cubic h + 2 * E.energy ν v := hlin

private theorem growth_norm_sq_intervalIntegrable {ν : ℝ}
    {u : ℝ → H} {w : ℝ → V} (hu : E.IsSolution ν u w)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => ‖u s‖ ^ 2) volume 0 t := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
  obtain ⟨M, hM⟩ := hu.bounded t
  have hmeas :
      AEStronglyMeasurable (fun s => ‖u s‖ ^ 2)
        (volume.restrict (Ioc 0 t)) :=
    (hu.aestronglyMeasurable t).norm.pow 2
  have hconst : IntegrableOn (fun _ : ℝ => M ^ 2) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 intervalIntegrable_const
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (hM s ⟨le_of_lt hs.1, hs.2⟩) 2

/-- The remaining analytic step: integrate an almost-everywhere differential lower bound,
using the chain rule and the energy inequality from the initial time. -/
private theorem growth_from_ae_bound {ν : ℝ} (Q : E.TestForm)
    {u : ℝ → H} {w : ℝ → V} (hu : E.IsSolution ν u w) {k : ℝ}
    (hbound : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      k * ‖u s‖ ^ 2 ≤
        Q.rate ν (w s) + Q.cubic (u s) + 2 * E.energy ν (w s))
    {t : ℝ} (ht : 0 ≤ t) :
    Q.val (u 0) - ‖u 0‖ ^ 2 + k * (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) ≤
      Q.val (u t) - ‖u t‖ ^ 2 := by
  have hrateint :
      IntervalIntegrable (fun s => Q.rate ν (w s)) volume 0 t :=
    hu.integrable_rate Q (le_refl 0) ht
  have hcubicint :
      IntervalIntegrable (fun s => Q.cubic (u s)) volume 0 t :=
    hu.integrable_cubic Q (le_refl 0) ht
  have henergyint :
      IntervalIntegrable (fun s => 2 * E.energy ν (w s)) volume 0 t :=
    (hu.integrable_energy (le_refl 0) ht).const_mul 2
  have hlhs :
      IntervalIntegrable (fun s => k * ‖u s‖ ^ 2) volume 0 t :=
    (growth_norm_sq_intervalIntegrable E hu ht).const_mul k
  have hrhs :
      IntervalIntegrable
        (fun s => Q.rate ν (w s) + Q.cubic (u s) + 2 * E.energy ν (w s))
        volume 0 t :=
    (hrateint.add hcubicint).add henergyint
  have hbound' : ∀ᵐ s ∂volume, s ∈ Ioi (0 : ℝ) →
      k * ‖u s‖ ^ 2 ≤
        Q.rate ν (w s) + Q.cubic (u s) + 2 * E.energy ν (w s) :=
    (ae_restrict_iff' measurableSet_Ioi).1 hbound
  have hboundIoc : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t),
      k * ‖u s‖ ^ 2 ≤
        Q.rate ν (w s) + Q.cubic (u s) + 2 * E.energy ν (w s) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hbound'] with s hs
    intro hsIoc
    exact hs hsIoc.1
  have hmono :
      (∫ s in (0 : ℝ)..t, k * ‖u s‖ ^ 2) ≤
        ∫ s in (0 : ℝ)..t,
          (Q.rate ν (w s) + Q.cubic (u s) + 2 * E.energy ν (w s)) := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    exact MeasureTheory.integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hlhs)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hrhs)
      hboundIoc
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hrateint.add hcubicint) henergyint,
    intervalIntegral.integral_const_mul] at hmono
  have hchain := hu.val_sub_val Q (le_refl 0) ht
  have henergy := hu.energy_initial t ht
  linarith

/-- If `Q(u) - ‖u‖²` grows along the linearized flow and is positive somewhere, zero is not Lyapunov stable. -/
theorem not_lyapunovStable {ν : ℝ} (Q : E.TestForm) {c : ℝ} (hc : 0 < c)
    (hrate : ∀ u, c * ‖u‖ ^ 2 ≤ Q.rate ν u + 2 * E.energy ν u) (hpos : ∃ h : H, ‖h‖ ^ 2 < Q.val h)
    (existence : ∀ u₀ : H, ∃ u w, E.IsSolution ν u w ∧ u 0 = u₀) : ¬ E.LyapunovStable ν := by
  intro hstable
  obtain ⟨C₁, hC₁, hcubic⟩ := Q.exists_cubic_bound
  let r : ℝ := c / (2 * (‖E.emb‖ + 1) ^ 2 * (C₁ + 1))
  have hden : 0 < 2 * (‖E.emb‖ + 1) ^ 2 * (C₁ + 1) := by positivity
  have hr : 0 < r := div_pos hc hden
  have hr_mul : r * (2 * (‖E.emb‖ + 1) ^ 2 * (C₁ + 1)) = c := by
    dsimp [r]
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  have habsorb : C₁ * r * (‖E.emb‖ + 1) ^ 2 ≤ c / 2 := by
    nlinarith [mul_nonneg hr.le (sq_nonneg (‖E.emb‖ + 1))]
  obtain ⟨δ, hδ, hδsol⟩ := hstable r hr
  obtain ⟨u₀, hu₀norm, hu₀pos⟩ :=
    growth_exists_small_positive E Q hpos hδ
  obtain ⟨u, w, hu, hu0⟩ := existence u₀
  have hsmall : ∀ t, 0 ≤ t → ‖u t‖ < r :=
    hδsol u w hu (by simpa only [hu0] using hu₀norm)
  obtain ⟨C, hC, hQ⟩ := growth_upper_bound E Q
  let A : ℝ := Q.val (u 0) - ‖u 0‖ ^ 2
  have hA : 0 < A := by
    dsimp [A]
    rw [hu0]
    exact hu₀pos
  let k : ℝ := c / (2 * (‖E.emb‖ + 1) ^ 2)
  have hk : 0 < k := by
    dsimp [k]
    exact div_pos hc (by positivity)
  have hpoint : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      k * ‖u s‖ ^ 2 ≤
        Q.rate ν (w s) + Q.cubic (u s) + 2 * E.energy ν (w s) := by
    filter_upwards [hu.lift, ae_restrict_mem measurableSet_Ioi] with s hs hspos
    have hs0 : 0 ≤ s := le_of_lt hspos
    exact growth_differential_lower E Q hc hrate hC₁ hcubic hr habsorb
      hs (le_of_lt (hsmall s hs0))
  have hgrowth : ∀ t, 0 ≤ t →
      A + k * (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) ≤
        Q.val (u t) - ‖u t‖ ^ 2 := by
    intro t ht
    exact growth_from_ae_bound E Q hu hpoint ht
  have hint_nonneg : ∀ t, 0 ≤ t →
      0 ≤ ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 := by
    intro t ht
    have hcomp :
        (∫ _ in (0 : ℝ)..t, (0 : ℝ)) ≤
          ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 :=
      intervalIntegral.integral_mono_on ht intervalIntegrable_const
        (growth_norm_sq_intervalIntegrable E hu ht)
        (by
          intro s hs
          exact sq_nonneg _)
    simpa using hcomp
  have hPhi : ∀ t, 0 ≤ t → A ≤ Q.val (u t) - ‖u t‖ ^ 2 := by
    intro t ht
    have hki :
        0 ≤ k * (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) :=
      mul_nonneg hk.le (hint_nonneg t ht)
    linarith [hgrowth t ht]
  have hnorm_lower : ∀ t, 0 ≤ t → A / C ≤ ‖u t‖ ^ 2 := by
    intro t ht
    apply (div_le_iff₀ hC).2
    calc
      A ≤ Q.val (u t) - ‖u t‖ ^ 2 := hPhi t ht
      _ ≤ C * ‖u t‖ ^ 2 := hQ (u t)
      _ = ‖u t‖ ^ 2 * C := mul_comm _ _
  let B : ℝ := C * r ^ 2
  have hB : 0 ≤ B := mul_nonneg hC.le (sq_nonneg r)
  have hupper : ∀ t, 0 ≤ t → Q.val (u t) - ‖u t‖ ^ 2 ≤ B := by
    intro t ht
    calc
      Q.val (u t) - ‖u t‖ ^ 2 ≤ C * ‖u t‖ ^ 2 := hQ (u t)
      _ ≤ C * r ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt (hsmall t ht)) 2) hC.le
      _ = B := rfl
  let a : ℝ := k * (A / C)
  have ha : 0 < a := mul_pos hk (div_pos hA hC)
  have hlinear : ∀ t, 0 ≤ t → a * t ≤ B := by
    intro t ht
    have hcomp :
        (∫ _ in (0 : ℝ)..t, A / C) ≤
          ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 :=
      intervalIntegral.integral_mono_on ht intervalIntegrable_const
        (growth_norm_sq_intervalIntegrable E hu ht)
        (by
          intro s hs
          exact hnorm_lower s hs.1)
    have hcomp' :
        (A / C) * t ≤ ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 := by
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
        using hcomp
    calc
      a * t = k * ((A / C) * t) := by
        dsimp only [a]
        ring
      _ ≤ k * (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcomp' hk.le
      _ ≤ A + k * (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) := by
        linarith [hA]
      _ ≤ Q.val (u t) - ‖u t‖ ^ 2 := hgrowth t ht
      _ ≤ B := hupper t ht
  have ht : 0 ≤ (B + 1) / a :=
    le_of_lt (div_pos (by linarith) ha)
  have hbad := hlinear ((B + 1) / a) ht
  have heq : a * ((B + 1) / a) = B + 1 := by
    calc
      a * ((B + 1) / a) = ((B + 1) / a) * a := mul_comm _ _
      _ = B + 1 := div_mul_cancel₀ _ (ne_of_gt ha)
  linarith

end EnergySystem

end ShearStability.Abstract
