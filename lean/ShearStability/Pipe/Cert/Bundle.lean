-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Links
public import ShearStability.Pipe.Trap

/-!
# The data of one length

The profiles of the wavevectors `(j, ±1)`, `j ≤ J`, the five scalar bounds, and the mean flow of one length are rows of integers. Kernel checks of these rows give the
hypotheses of `pipe_stable_of_certs`.
-/

@[expose] public section

namespace ShearStability.Cert

open MeasureTheory Set Complex Tube Row
open scoped ContDiff Interval ComplexConjugate

/-! ## The waves -/

/-- The wavevectors `(0, 1), (1, -1), (1, 1), (2, -1), (2, 1), ...` -/
def wj (k : ℕ) : ℕ := (k + 1) / 2
def ws (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1

theorem wj_le {J k : ℕ} (h : k < 2 * J + 1) : wj k ≤ J := by unfold wj; omega

theorem sum_wj (f : ℕ → ℝ) : ∀ J : ℕ, ∑ k : Fin (2 * J + 1), f (wj k) = f 0 + 2 * ∑ j ∈ Finset.range J, f (j + 1)
  | 0 => by simp [wj]
  | J + 1 => by
    have h := sum_wj f J
    rw [Fin.sum_univ_eq_sum_range (fun k => f (wj k))] at h ⊢
    rw [show 2 * (J + 1) + 1 = 2 * J + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, h, Finset.sum_range_succ,
      show wj (2 * J + 1) = J + 1 by unfold wj; omega, show wj (2 * J + 1 + 1) = J + 1 by unfold wj; omega]
    ring

theorem wave_inj {k k' : ℕ} (h1 : (wj k : ℤ) = wj k') (h2 : ws k = ws k') : k = k' := by
  unfold wj at h1; unfold ws at h2; split_ifs at h2 <;> omega

theorem wave_ne {k k' : ℕ} (h1 : (wj k : ℤ) = -(wj k' : ℤ)) (h2 : ws k = -ws k') : False := by
  unfold wj at h1; unfold ws at h2; split_ifs at h2 <;> omega

variable {L : ℝ} {J : ℕ}

/-- The waves of a list of profiles. -/
noncomputable def waves (L : ℝ) (J : ℕ) (P : ℕ → PD) (ok : ∀ j ≤ J, (P j).ok = true) (ha : ∀ j ≤ J, (P j).a = 2 * Real.pi * (j : ℕ) / L) : Waves L (2 * J + 1) where
  n k := ((wj k : ℤ), ws k)
  gp k := (P (wj k)).gp
  gm k := (P (wj k)).gm
  gx k := (P (wj k)).gx
  N k := (P (wj k)).Nn / 2 ^ 40
  unit k := by unfold ws; split_ifs <;> simp
  prof k := by
    have h := (PD.ok_spec (ok _ (wj_le k.2))).2.1
    rw [ha _ (wj_le k.2)] at h
    exact_mod_cast h
  wall k := (PD.ok_spec (ok _ (wj_le k.2))).2.2.1
  pos k := by
    have h := (PD.ok_spec (ok _ (wj_le k.2))).1.2.2
    have : (0 : ℝ) < (P (wj k)).Nn := by exact_mod_cast h
    positivity
  norm k := (PD.ok_spec (ok _ (wj_le k.2))).2.2.2
  inj := by
    rintro ⟨k, b⟩ ⟨k', b'⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    cases b <;> cases b'
    · have e := wave_inj (neg_injective h1) (neg_injective h2)
      exact Prod.ext (Fin.ext e) rfl
    · exact (wave_ne h1.symm h2.symm).elim
    · exact (wave_ne h1 h2).elim
    · have e := wave_inj h1 h2
      exact Prod.ext (Fin.ext e) rfl

/-- All modes from the modes with nonnegative wave numbers. -/
theorem modePos_of_nat (hL : 0 < L) {ν : ℝ} {T Sx Sp : ℝ → ℝ} (n : ℤ × ℤ) (h : ModePos ν T Sx Sp (2 * Real.pi * n.1.natAbs / L) n.2.natAbs) :
    ModePos ν T Sx Sp (2 * Real.pi * n.1 / L) n.2 := by
  refine modePos_abs ?_
  have e1 : |2 * Real.pi * (n.1 : ℝ) / L| = 2 * Real.pi * n.1.natAbs / L := by
    rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos two_pi_pos, Nat.cast_natAbs, Int.cast_abs]
  have e2 : |n.2| = (n.2.natAbs : ℤ) := Int.abs_eq_natAbs _
  rw [e1, e2]; exact h

theorem exists_wave (P : ℕ → PD) (ok : ∀ j ≤ J, (P j).ok = true) (ha : ∀ j ≤ J, (P j).a = 2 * Real.pi * (j : ℕ) / L) (n : ℤ × ℤ) (h1 : n.2.natAbs = 1) (h2 : n.1.natAbs ≤ J) :
    ∃ k, n = (waves L J P ok ha).n k ∨ n = -(waves L J P ok ha).n k := by
  obtain ⟨n1, n2⟩ := n
  change n2.natAbs = 1 at h1
  change n1.natAbs ≤ J at h2
  have h3 : n2 = 1 ∨ n2 = -1 := by omega
  have key : ∀ k : ℕ, k < 2 * J + 1 → ((n1 = (wj k : ℤ) ∧ n2 = ws k) ∨ (n1 = -(wj k : ℤ) ∧ n2 = -ws k)) → ∃ k, (n1, n2) = (waves L J P ok ha).n k ∨ (n1, n2) = -(waves L J P ok ha).n k :=
    fun k hk h => ⟨⟨k, hk⟩, h.imp (fun h => Prod.ext h.1 h.2) fun h => Prod.ext h.1 h.2⟩
  rcases le_or_gt 0 n1 with h | h
  · rcases h3 with rfl | rfl
    · exact key (2 * n1.natAbs) (by omega) (Or.inl ⟨by unfold wj; omega, by unfold ws; rw [if_pos (by omega)]⟩)
    · by_cases h0 : n1 = 0
      · exact key 0 (by omega) (Or.inr ⟨by unfold wj; omega, by unfold ws; rw [if_pos (by omega)]⟩)
      · exact key (2 * n1.natAbs - 1) (by omega) (Or.inl ⟨by unfold wj; omega, by unfold ws; rw [if_neg (by omega)]⟩)
  · rcases h3 with rfl | rfl
    · exact key (2 * n1.natAbs - 1) (by omega) (Or.inr ⟨by unfold wj; omega, by unfold ws; rw [if_neg (by omega)]; ring⟩)
    · exact key (2 * n1.natAbs) (by omega) (Or.inr ⟨by unfold wj; omega, by unfold ws; rw [if_pos (by omega)]⟩)

/-! ## The five scalar bounds -/

namespace PD

variable (P : PD)

noncomputable def sqs (p q : Row) : Row := Row.add (Row.mul p p) (Row.mul q q)

/-- The rows of `4 d² D²` times the squares of the five moduli. -/
noncomputable def sRow : ℕ → Row
  | 0 => up (Row.scale (4 * P.A ^ 2) 0 (sqs P.xr P.xi))
  | 1 => up (up (sqs (Row.add (Row.scale (2 * P.d) 0 (Row.deriv P.xr)) (Row.scale P.A 0 P.pr)) (Row.add (Row.scale (2 * P.d) 0 (Row.deriv P.xi)) (Row.scale P.A 0 P.pi))))
  | 2 => sqs (Row.add (Row.scale (2 * P.d) 0 (Row.add P.xr (up (Row.deriv P.xr)))) (Row.scale P.A 0 P.mr))
      (Row.add (Row.scale (2 * P.d) 0 (Row.add P.xi (up (Row.deriv P.xi)))) (Row.scale P.A 0 P.mi))
  | 3 => up (up (up (Row.scale (4 * P.d ^ 2) 0 (sqs (Row.deriv P.pr) (Row.deriv P.pi)))))
  | _ => up (Row.scale (4 * P.d ^ 2) 0 (sqs (Row.deriv P.mr) (Row.deriv P.mi)))

variable {P}

theorem mod5_sq (hD : 0 < P.D) (hd : 0 < P.d) (r : ℝ) (i : Fin 5) : mod5 P.a P.gp P.gm P.gx r i ^ 2 = ev (P.sRow i) (r ^ 2) / (4 * P.d ^ 2 * P.D ^ 2) := by
  have hD' : (P.D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hd' : (P.d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have n : ∀ x y : ℝ, ‖(x : ℂ) + I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y => by rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
  match i with
  | 0 =>
    change (|P.a| * r * ‖P.gx (r ^ 2)‖) ^ 2 = ev (P.sRow 0) (r ^ 2) / _
    rw [mul_pow, mul_pow, _root_.sq_abs, gx, normSq_cx, a]
    simp only [sRow, sqs, ev_up, ev_scale, ev_add, ev_mul]; push_cast; field_simp; ring
  | 1 =>
    change (r ^ 2 / 2 * ‖2 * _root_.deriv P.gx (r ^ 2) + P.a * P.gp (r ^ 2)‖) ^ 2 = ev (P.sRow 1) (r ^ 2) / _
    have e : 2 * _root_.deriv P.gx (r ^ 2) + (P.a : ℂ) * P.gp (r ^ 2) = ((2 * (ev (Row.deriv P.xr) (r ^ 2) / P.D) + P.A / P.d * (ev P.pr (r ^ 2) / P.D) : ℝ) : ℂ) +
        I * ((2 * (ev (Row.deriv P.xi) (r ^ 2) / P.D) + P.A / P.d * (ev P.pi (r ^ 2) / P.D) : ℝ) : ℂ) := by
      rw [gx, gp, deriv_cx, a]; simp only [cx]; push_cast; ring
    rw [mul_pow, e, n]
    simp only [sRow, sqs, ev_up, ev_scale, ev_add, ev_mul]; push_cast; field_simp; ring
  | 2 =>
    change (1 / 2 * ‖2 * P.gx (r ^ 2) + 2 * (r : ℂ) ^ 2 * _root_.deriv P.gx (r ^ 2) + P.a * P.gm (r ^ 2)‖) ^ 2 = ev (P.sRow 2) (r ^ 2) / _
    have e : 2 * P.gx (r ^ 2) + 2 * (r : ℂ) ^ 2 * _root_.deriv P.gx (r ^ 2) + (P.a : ℂ) * P.gm (r ^ 2) =
        ((2 * (ev P.xr (r ^ 2) / P.D) + 2 * r ^ 2 * (ev (Row.deriv P.xr) (r ^ 2) / P.D) + P.A / P.d * (ev P.mr (r ^ 2) / P.D) : ℝ) : ℂ) +
        I * ((2 * (ev P.xi (r ^ 2) / P.D) + 2 * r ^ 2 * (ev (Row.deriv P.xi) (r ^ 2) / P.D) + P.A / P.d * (ev P.mi (r ^ 2) / P.D) : ℝ) : ℂ) := by
      rw [gx, gm, deriv_cx, a]; simp only [cx]; push_cast; ring
    rw [mul_pow, e, n]
    simp only [sRow, sqs, ev_up, ev_scale, ev_add, ev_mul]; push_cast; field_simp; ring
  | 3 =>
    change (r ^ 3 * ‖_root_.deriv P.gp (r ^ 2)‖) ^ 2 = ev (P.sRow 3) (r ^ 2) / _
    rw [mul_pow, gp, deriv_cx, normSq_cx]
    simp only [sRow, sqs, ev_up, ev_scale, ev_add, ev_mul]; push_cast; field_simp; ring
  | 4 =>
    change (r * ‖_root_.deriv P.gm (r ^ 2)‖) ^ 2 = ev (P.sRow 4) (r ^ 2) / _
    rw [mul_pow, gm, deriv_cx, normSq_cx]
    simp only [sRow, sqs, ev_up, ev_scale, ev_add, ev_mul]; push_cast; field_simp; ring

/-- The weights `g` are large enough; `μ` counts the signs. -/
noncomputable def weightOk (ρn μ : ℕ) (P : PD) : Bool := Nat.ble (ρn * (2 * μ) * P.Nn) (P.g * (4 * P.d ^ 2 * P.D ^ 2) * 2 ^ 6)

theorem weight_le {ρn μ : ℕ} (h : weightOk ρn μ P = true) (hP : P.ok = true) (r : ℝ) (i : Fin 5) :
    (ρn / 2 ^ 26 : ℝ) * (2 * (μ * (P.Nn / 2 ^ 40 * mod5 P.a P.gp P.gm P.gx r i ^ 2))) ≤ P.g * ev (P.sRow i) (r ^ 2) / 2 ^ 60 := by
  obtain ⟨⟨hD, hd, -⟩, -⟩ := ok_spec hP
  have hD' : (0 : ℝ) < P.D := by exact_mod_cast hD
  have hd' : (0 : ℝ) < P.d := by exact_mod_cast hd
  have h0 : 0 ≤ ev (P.sRow i) (r ^ 2) / (4 * P.d ^ 2 * P.D ^ 2) := by rw [← mod5_sq hD hd]; positivity
  have h1 : (ρn * (2 * μ) * P.Nn : ℝ) ≤ P.g * (4 * P.d ^ 2 * P.D ^ 2) * 2 ^ 6 := by exact_mod_cast Nat.le_of_ble_eq_true h
  rw [mod5_sq hD hd]
  have h2 := mul_le_mul_of_nonneg_right h1 h0
  have e1 : (P.g * (4 * P.d ^ 2 * P.D ^ 2) * 2 ^ 6 : ℝ) * (ev (P.sRow i) (r ^ 2) / (4 * P.d ^ 2 * P.D ^ 2)) = P.g * ev (P.sRow i) (r ^ 2) * 2 ^ 6 := by field_simp
  rw [e1] at h2
  have e2 : (ρn / 2 ^ 26 : ℝ) * (2 * (μ * (P.Nn / 2 ^ 40 * (ev (P.sRow i) (r ^ 2) / (4 * P.d ^ 2 * P.D ^ 2))))) =
      (ρn * (2 * μ) * P.Nn : ℝ) * (ev (P.sRow i) (r ^ 2) / (4 * P.d ^ 2 * P.D ^ 2)) / 2 ^ 66 := by ring
  rw [e2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end PD

/-- The weighted sum of the rows. -/
noncomputable def strainRow (i : ℕ) (p₀ : PD) (ps : List PD) : Row :=
  Row.add (Row.scale p₀.g 0 (p₀.sRow i)) (List.rec (motive := fun _ => Row) nil (fun P _ ih => Row.add (Row.scale P.g 0 (P.sRow i)) ih) ps)

theorem ev_strainRow (i : ℕ) (p₀ : PD) (ps : List PD) (y : ℝ) : ev (strainRow i p₀ ps) y = p₀.g * ev (p₀.sRow i) y + ∑ j ∈ Finset.range ps.length, (ps.getD j p₀).g * ev ((ps.getD j p₀).sRow i) y := by
  have key : ∀ ps : List PD, ev (List.rec (motive := fun _ => Row) nil (fun P _ ih => Row.add (Row.scale P.g 0 (P.sRow i)) ih) ps) y =
      ∑ j ∈ Finset.range ps.length, (ps.getD j p₀).g * ev ((ps.getD j p₀).sRow i) y := fun ps => by
    induction ps with
    | nil => simp
    | cons P ps ih =>
      change ev (Row.add (Row.scale P.g 0 (P.sRow i)) (List.rec (motive := fun _ => Row) nil (fun P _ ih => Row.add (Row.scale P.g 0 (P.sRow i)) ih) ps)) y = _
      rw [ev_add, ev_scale, ih, List.length_cons, Finset.sum_range_succ']
      simp; ring
  rw [strainRow, ev_add, ev_scale, key]; simp

/-- The profile number `j`. -/
def pick (p₀ : PD) (ps : List PD) (j : ℕ) : PD := Nat.casesOn (motive := fun _ => PD) j p₀ fun j => ps.getD j p₀

/-- All conditions on the profiles of a length with the smallest wave number `α / β`. -/
noncomputable def listOk (α β ρn : ℕ) (p₀ : PD) (ps : List PD) : Bool :=
  PD.both p₀.ok <| PD.both (Nat.beq p₀.A 0) <| PD.both (PD.weightOk ρn 1 p₀) <|
    List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun P _ ih j => PD.both P.ok <| PD.both (Nat.beq (P.A * β) (α * j * P.d)) <| PD.both (PD.weightOk ρn 2 P) <| ih (Nat.succ j)) ps 1

theorem list_spec {α β ρn : ℕ} {p₀ : PD} {ps : List PD} (h : listOk α β ρn p₀ ps = true) : (p₀.ok = true ∧ p₀.A = 0 ∧ PD.weightOk ρn 1 p₀ = true) ∧
    ∀ j < ps.length, (ps.getD j p₀).ok = true ∧ (ps.getD j p₀).A * β = α * (j + 1) * (ps.getD j p₀).d ∧ PD.weightOk ρn 2 (ps.getD j p₀) = true := by
  obtain ⟨h1, h⟩ := PD.and_of_both h
  obtain ⟨h2, h⟩ := PD.and_of_both h
  obtain ⟨h3, h⟩ := PD.and_of_both h
  refine ⟨⟨h1, Nat.eq_of_beq_eq_true h2, h3⟩, ?_⟩
  have key : ∀ (ps : List PD) (i : ℕ), (List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun P _ ih j => PD.both P.ok <| PD.both (Nat.beq (P.A * β) (α * j * P.d)) <| PD.both (PD.weightOk ρn 2 P) <| ih (Nat.succ j)) ps i : Bool) = true →
      ∀ j < ps.length, (ps.getD j p₀).ok = true ∧ (ps.getD j p₀).A * β = α * (j + i) * (ps.getD j p₀).d ∧ PD.weightOk ρn 2 (ps.getD j p₀) = true := fun ps => by
    induction ps with
    | nil => intro i _ j hj; simp at hj
    | cons P ps ih =>
      intro i h j hj
      obtain ⟨k1, h⟩ := PD.and_of_both h
      obtain ⟨k2, h⟩ := PD.and_of_both h
      obtain ⟨k3, h⟩ := PD.and_of_both h
      cases j with
      | zero => simpa using ⟨k1, Nat.eq_of_beq_eq_true k2, k3⟩
      | succ j =>
        have := ih (i + 1) h j (by simpa using hj)
        rw [List.getD_cons_succ]
        refine ⟨this.1, this.2.1.trans (by ring), this.2.2⟩
  exact key ps 1 h

end ShearStability.Cert
