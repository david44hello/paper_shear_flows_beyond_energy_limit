-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Cert.Check

/-!
# Positivity of a form with polynomial coefficients on `[-1, 1]`
-/

@[expose] public section

namespace ShearStability.Cert

open Row

/-! ## Forms with polynomial coefficients -/

/-- The value of a row of polynomials, if `φ` is the value of a polynomial. -/
noncomputable def linV (φ : Row → ℝ) : List Row → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | t :: r, x => φ t * x 0 + linV φ r (tl x)

/-- The value of a form. -/
noncomputable def quadV (φ : Row → ℝ) : List (List Row) → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | r :: M, x => x 0 * linV φ r x + quadV φ M (tl x)

/-- The rows have the lengths `n, n - 1, ..., 1`. -/
def TriV : ℕ → List (List Row) → Prop
  | 0, [] => True
  | n + 1, r :: M => r.length = n + 1 ∧ TriV n M
  | _, _ => False

theorem linV_combination (φ₀ φ₁ φ₂ ψ χ : Row → ℝ) (a b c : ℝ) (h : ∀ t, ψ t = a * φ₀ t + b * φ₁ t + c * φ₂ t + χ t) :
    ∀ (r : List Row) (x : ℕ → ℝ), linV ψ r x = a * linV φ₀ r x + b * linV φ₁ r x + c * linV φ₂ r x + linV χ r x
  | [], _ => by simp [linV]
  | t :: r, x => by rw [linV, linV, linV, linV, linV, linV_combination φ₀ φ₁ φ₂ ψ χ a b c h r, h]; ring

theorem quadV_combination (φ₀ φ₁ φ₂ ψ χ : Row → ℝ) (a b c : ℝ) (h : ∀ t, ψ t = a * φ₀ t + b * φ₁ t + c * φ₂ t + χ t) :
    ∀ (M : List (List Row)) (x : ℕ → ℝ), quadV ψ M x = a * quadV φ₀ M x + b * quadV φ₁ M x + c * quadV φ₂ M x + quadV χ M x
  | [], _ => by simp [quadV]
  | r :: M, x => by
    rw [quadV, quadV, quadV, quadV, quadV, quadV_combination φ₀ φ₁ φ₂ ψ χ a b c h M, linV_combination φ₀ φ₁ φ₂ ψ χ a b c h]
    ring

/-! ## Taylor's formula -/

/-- The coefficients of `(c + h s) q(s) + (kp - kn)`. -/
noncomputable def shiftMul (c h : ℕ) (q : Row) : ℕ → ℕ → Row :=
  Row.rec (motive := fun _ => ℕ → ℕ → Row) (fun kp kn => cons kp kn nil)
    (fun p n _ ih kp kn => cons (Nat.add (Nat.mul c p) kp) (Nat.add (Nat.mul c n) kn) (ih (Nat.mul h p) (Nat.mul h n))) q

/-- The coefficients of `r(c + h s)`. -/
noncomputable def taylor (c h : ℕ) (r : Row) : Row := Row.rec (motive := fun _ => Row) nil (fun p n _ ih => shiftMul c h ih p n) r

theorem ev_shiftMul (c h : ℕ) (s : ℝ) : ∀ (q : Row) (kp kn : ℕ), ev (shiftMul c h q kp kn) s = (kp : ℝ) - kn + (c + h * s) * ev q s
  | nil, kp, kn => by
    change ev (cons kp kn nil) s = _
    simp
  | cons p n q, kp, kn => by
    change ev (cons (c * p + kp) (c * n + kn) (shiftMul c h q (h * p) (h * n))) s = _
    rw [ev_cons, ev_shiftMul c h s q, ev_cons]
    push_cast
    ring

theorem ev_taylor (c h : ℕ) (s : ℝ) : ∀ r : Row, ev (taylor c h r) s = ev r (c + h * s)
  | nil => rfl
  | cons p n r => by
    change ev (shiftMul c h (taylor c h r) p n) s = _
    rw [ev_shiftMul, ev_taylor c h s r, ev_cons]

/-- The polynomial `G ^ e r(y / G)`. -/
noncomputable def scaleTo (G : ℕ) (r : Row) : ℕ → Row :=
  Row.rec (motive := fun _ => ℕ → Row) (fun _ => nil)
    (fun p n _ ih e => cons (Nat.mul p (Nat.pow G e)) (Nat.mul n (Nat.pow G e)) (ih (Nat.sub e 1))) r

theorem ev_scaleTo (G : ℕ) (y : ℝ) : ∀ (r : Row) (e : ℕ), len r ≤ e + 1 → ev (scaleTo G r e) (G * y) = G ^ e * ev r y
  | nil, _, _ => by change (0 : ℝ) = _ * 0; ring
  | cons p n r, e, h => by
    change ev (cons (p * G ^ e) (n * G ^ e) (scaleTo G r (e - 1))) (G * y) = _
    rw [ev_cons, ev_cons]
    rw [len_cons] at h
    cases e with
    | zero =>
      have : r = nil := by cases r with
        | nil => rfl
        | cons _ _ _ => simp at h
      subst this
      change _ + _ * (0 : ℝ) = _
      push_cast
      simp
    | succ e =>
      rw [Nat.add_sub_cancel, ev_scaleTo G y r e (by omega)]
      push_cast
      ring

/-! ## The Bernstein form -/

/-- The first coefficient, its positive and its negative part. -/
noncomputable def hp (r : Row) : ℕ := Row.casesOn (motive := fun _ => ℕ) r 0 fun p _ _ => p
noncomputable def hn (r : Row) : ℕ := Row.casesOn (motive := fun _ => ℕ) r 0 fun _ n _ => n
/-- The other coefficients. -/
noncomputable def rest (r : Row) : Row := Row.casesOn (motive := fun _ => Row) r nil fun _ _ q => q

theorem ev_eq_head (r : Row) (s : ℝ) : ev r s = (hp r : ℝ) - hn r + s * ev (rest r) s := by
  cases r with
  | nil => change (0 : ℝ) = ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) + s * 0; simp
  | cons p n q => rfl

noncomputable def b0p (t : Row) : ℕ := Nat.mul 2 (hp t)
noncomputable def b0n (t : Row) : ℕ := Nat.mul 2 (hn t)
noncomputable def b1p (t : Row) : ℕ := Nat.add (Nat.mul 2 (hp t)) (hp (rest t))
noncomputable def b1n (t : Row) : ℕ := Nat.add (Nat.mul 2 (hn t)) (hn (rest t))
noncomputable def b2p (t : Row) : ℕ := Nat.mul 2 (Nat.add (hp t) (Nat.add (hp (rest t)) (hp (rest (rest t)))))
noncomputable def b2n (t : Row) : ℕ := Nat.mul 2 (Nat.add (hn t) (Nat.add (hn (rest t)) (hn (rest (rest t)))))
/-- The size of the coefficients of degree three and more. -/
noncomputable def far (t : Row) : ℕ := size (rest (rest (rest t)))

theorem abs_ev_le_size {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∀ r : Row, |ev r s| ≤ size r
  | nil => by simp
  | cons p n r => by
    have ih := abs_ev_le_size h0 h1 r
    rw [ev_cons, size_cons]
    push_cast
    have e : |(p : ℝ) - n| = ((p - n : ℕ) : ℝ) + ((n - p : ℕ) : ℝ) := by
      rcases le_total p n with h | h
      · have h' : (p : ℝ) ≤ n := by exact_mod_cast h
        rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonpos (by linarith)]; push_cast; ring
      · have h' : (n : ℝ) ≤ p := by exact_mod_cast h
        rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonneg (by linarith)]; push_cast; ring
    rw [← e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans ih

theorem two_mul_ev (t : Row) (s : ℝ) : 2 * ev t s = (1 - s) ^ 2 * ((b0p t : ℝ) - b0n t) + 2 * s * (1 - s) * ((b1p t : ℝ) - b1n t) +
    s ^ 2 * ((b2p t : ℝ) - b2n t) + 2 * s ^ 3 * ev (rest (rest (rest t))) s := by
  have e₀ : ((b0p t : ℝ) - b0n t) = 2 * ((hp t : ℝ) - hn t) := by
    change (((2 * hp t : ℕ) : ℝ) - ((2 * hn t : ℕ) : ℝ)) = _; push_cast; ring
  have e₁ : ((b1p t : ℝ) - b1n t) = 2 * ((hp t : ℝ) - hn t) + ((hp (rest t) : ℝ) - hn (rest t)) := by
    change (((2 * hp t + hp (rest t) : ℕ) : ℝ) - ((2 * hn t + hn (rest t) : ℕ) : ℝ)) = _; push_cast; ring
  have e₂ : ((b2p t : ℝ) - b2n t) = 2 * (((hp t : ℝ) - hn t) + ((hp (rest t) : ℝ) - hn (rest t)) + ((hp (rest (rest t)) : ℝ) - hn (rest (rest t)))) := by
    change (((2 * (hp t + (hp (rest t) + hp (rest (rest t)))) : ℕ) : ℝ) - ((2 * (hn t + (hn (rest t) + hn (rest (rest t)))) : ℕ) : ℝ)) = _
    push_cast; ring
  rw [e₀, e₁, e₂, ev_eq_head t, ev_eq_head (rest t), ev_eq_head (rest (rest t))]
  ring

/-! ## The forms of one piece -/

/-- A row of integers from a row of polynomials. -/
noncomputable def rowOf (f g : Row → ℕ) (r : List Row) : Row :=
  List.rec (motive := fun _ => Row) nil (fun t _ ih => cons (f t) (g t) ih) r

/-- A form with integer coefficients, with the numbers `es` subtracted on the diagonal. -/
noncomputable def matOf (f g : Row → ℕ) (T : List (List Row)) : List ℕ → List Row :=
  List.rec (motive := fun _ => List ℕ → List Row) (fun _ => [])
    (fun r _ ih es => List.casesOn (motive := fun _ => List Row) r [] fun t r => List.casesOn (motive := fun _ => List Row) es [] fun e es =>
      cons (f t) (Nat.add (g t) e) (rowOf f g r) :: ih es) T

/-- The sum of the errors in a row. -/
noncomputable def farSum (r : List Row) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun t _ ih => Nat.add (far t) ih) r

/-- Adds the errors of a row to a list. -/
noncomputable def addFar (r : List Row) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun t _ ih es => List.casesOn (motive := fun _ => List ℕ) es [] fun e es => Nat.add (far t) e :: ih es) r

/-- What the higher terms cost on the diagonal. -/
noncomputable def errors (T : List (List Row)) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun r _ ih => List.casesOn (motive := fun _ => List ℕ) r [] fun t r =>
    Nat.add (Nat.mul 2 (far t)) (farSum r) :: addFar r ih) T

/-- `e₀ x₀² + e₁ x₁² + ...` -/
noncomputable def diag : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | e :: es, x => e * x 0 ^ 2 + diag es (tl x)

theorem len_rowOf (f g : Row → ℕ) : ∀ r : List Row, len (rowOf f g r) = r.length
  | [] => rfl
  | t :: r => by change len (rowOf f g r) + 1 = _; rw [len_rowOf f g r]; rfl

theorem lin_rowOf (f g : Row → ℕ) : ∀ (r : List Row) (x : ℕ → ℝ), lin (rowOf f g r) x = linV (fun t => (f t : ℝ) - g t) r x
  | [], _ => rfl
  | t :: r, x => by
    change lin (cons (f t) (g t) (rowOf f g r)) x = _
    rw [lin_cons, lin_rowOf f g r, linV]

theorem length_addFar : ∀ (r : List Row) (es : List ℕ), r.length = es.length → (addFar r es).length = es.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | t :: r, e :: es, h => by
    change (_ :: addFar r es).length = _
    rw [List.length_cons, length_addFar r es (by simpa using h), List.length_cons]

theorem length_errors : ∀ (n : ℕ) (T : List (List Row)), TriV n T → (errors T).length = n
  | 0, [], _ => rfl
  | 0, _ :: _, h => h.elim
  | _ + 1, [], h => h.elim
  | _ + 1, [] :: _, h => by simp [TriV] at h
  | n + 1, (t :: r) :: T, h => by
    obtain ⟨h1, h2⟩ := h
    change (_ :: addFar r (errors T)).length = _
    have h3 := length_errors n T h2
    rw [List.length_cons, length_addFar r _ (by rw [h3]; simpa using h1), h3]

theorem tri_matOf (f g : Row → ℕ) : ∀ (n : ℕ) (T : List (List Row)) (es : List ℕ), TriV n T → es.length = n → Tri n (matOf f g T es)
  | 0, [], _, _, _ => trivial
  | 0, _ :: _, _, h, _ => h.elim
  | _ + 1, [], _, h, _ => h.elim
  | _ + 1, [] :: _, _, h, _ => by simp [TriV] at h
  | _ + 1, (_ :: _) :: _, [], _, he => by simp at he
  | n + 1, (t :: r) :: T, e :: es, h, he => by
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, tri_matOf f g n T es h2 (by simpa using he)⟩
    rw [len_cons, len_rowOf]
    simpa using h1

theorem quad_matOf (f g : Row → ℕ) : ∀ (n : ℕ) (T : List (List Row)) (es : List ℕ), TriV n T → es.length = n → ∀ x : ℕ → ℝ,
    quad (matOf f g T es) x = quadV (fun t => (f t : ℝ) - g t) T x - diag es x
  | 0, [], [], _, _, _ => by change (0 : ℝ) = 0 - 0; ring
  | 0, [], _ :: _, _, h, _ => by simp at h
  | 0, _ :: _, _, h, _, _ => h.elim
  | _ + 1, [], _, h, _, _ => h.elim
  | _ + 1, [] :: _, _, h, _, _ => by simp [TriV] at h
  | _ + 1, (_ :: _) :: _, [], _, he, _ => by simp at he
  | n + 1, (t :: r) :: T, e :: es, h, he, x => by
    have ih := quad_matOf f g n T es h.2 (by simpa using he) (tl x)
    change x 0 * lin (cons (f t) (g t + e) (rowOf f g r)) x + quad (matOf f g T es) (tl x) = _
    rw [ih, lin_cons, lin_rowOf, quadV, linV, diag]
    push_cast
    ring

theorem abs_linV_le {χ : Row → ℝ} (hχ : ∀ t, |χ t| ≤ 2 * far t) : ∀ (r : List Row) (es : List ℕ), r.length = es.length → ∀ (c : ℝ) (x : ℕ → ℝ),
    |c * linV χ r x| ≤ farSum r * c ^ 2 + (diag (addFar r es) x - diag es x)
  | [], [], _, c, x => by
    change |c * 0| ≤ ((0 : ℕ) : ℝ) * c ^ 2 + (0 - 0)
    simp
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | t :: r, e :: es, h, c, x => by
    have ih := abs_linV_le hχ r es (by simpa using h) c (tl x)
    change |c * (χ t * x 0 + linV χ r (tl x))| ≤ ((far t + farSum r : ℕ) : ℝ) * c ^ 2 +
      (((far t + e : ℕ) : ℝ) * x 0 ^ 2 + diag (addFar r es) (tl x) - (e * x 0 ^ 2 + diag es (tl x)))
    have h1 : |c * (χ t * x 0)| ≤ far t * c ^ 2 + far t * x 0 ^ 2 := by
      rw [abs_mul, abs_mul]
      have h2 := mul_le_mul_of_nonneg_right (hχ t) (mul_nonneg (abs_nonneg c) (abs_nonneg (x 0)))
      have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (far t)) (sq_nonneg (|c| - |x 0|))
      have h4 := sq_abs c
      have h5 := sq_abs (x 0)
      nlinarith
    rw [mul_add]
    refine (abs_add_le _ _).trans ((add_le_add h1 ih).trans (le_of_eq ?_))
    push_cast
    ring

theorem abs_quadV_le {χ : Row → ℝ} (hχ : ∀ t, |χ t| ≤ 2 * far t) : ∀ (n : ℕ) (T : List (List Row)), TriV n T → ∀ x : ℕ → ℝ,
    |quadV χ T x| ≤ diag (errors T) x
  | 0, [], _, _ => by change |(0 : ℝ)| ≤ 0; simp
  | 0, _ :: _, h, _ => h.elim
  | _ + 1, [], h, _ => h.elim
  | _ + 1, [] :: _, h, _ => by simp [TriV] at h
  | n + 1, (t :: r) :: T, h, x => by
    obtain ⟨h1, h2⟩ := h
    have ih := abs_quadV_le hχ n T h2 (tl x)
    have h3 := abs_linV_le hχ r (errors T) (by rw [length_errors n T h2]; simpa using h1) (x 0) (tl x)
    change |x 0 * (χ t * x 0 + linV χ r (tl x)) + quadV χ T (tl x)| ≤ ((2 * far t + farSum r : ℕ) : ℝ) * x 0 ^ 2 + diag (addFar r (errors T)) (tl x)
    have h4 : |χ t * x 0 ^ 2| ≤ 2 * far t * x 0 ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (x 0))]
      exact mul_le_mul_of_nonneg_right (hχ t) (sq_nonneg _)
    have e : x 0 * (χ t * x 0 + linV χ r (tl x)) + quadV χ T (tl x) = χ t * x 0 ^ 2 + x 0 * linV χ r (tl x) + quadV χ T (tl x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    push_cast
    linarith

/-- The test on one piece `[c, c + h]`. -/
noncomputable def pieceT (n : ℕ) (T : List (List Row)) (es : List ℕ) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) (pos n (matOf b0p b0n T es)) false
    (Bool.casesOn (motive := fun _ => Bool) (pos n (matOf b1p b1n T es)) false (pos n (matOf b2p b2n T es)))

theorem quadV_nonneg_of_pieceT {n : ℕ} {T : List (List Row)} (hT : TriV n T) (h : pieceT n T (errors T) = true) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (x : ℕ → ℝ) : 0 ≤ quadV (fun t => ev t s) T x := by
  have hl := length_errors n T hT
  have key : pos n (matOf b0p b0n T (errors T)) = true ∧ pos n (matOf b1p b1n T (errors T)) = true ∧ pos n (matOf b2p b2n T (errors T)) = true := by
    unfold pieceT at h
    cases h₀ : pos n (matOf b0p b0n T (errors T)) with
    | false => rw [h₀] at h; exact absurd h (by simp)
    | true =>
      rw [h₀] at h
      cases h₁ : pos n (matOf b1p b1n T (errors T)) with
      | false => rw [h₁] at h; exact absurd h (by simp)
      | true => rw [h₁] at h; exact ⟨rfl, rfl, h⟩
  have p₀ := quad_nonneg_of_pos n _ (tri_matOf b0p b0n n T _ hT hl) key.1 x
  have p₁ := quad_nonneg_of_pos n _ (tri_matOf b1p b1n n T _ hT hl) key.2.1 x
  have p₂ := quad_nonneg_of_pos n _ (tri_matOf b2p b2n n T _ hT hl) key.2.2 x
  rw [quad_matOf _ _ n T _ hT hl] at p₀ p₁ p₂
  have e := quadV_combination (fun t => (b0p t : ℝ) - b0n t) (fun t => (b1p t : ℝ) - b1n t) (fun t => (b2p t : ℝ) - b2n t) (fun t => 2 * ev t s)
    (fun t => 2 * s ^ 3 * ev (rest (rest (rest t))) s) _ _ _ (fun t => two_mul_ev t s) T x
  have hs3 : s ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  have hr := abs_quadV_le (χ := fun t => 2 * s ^ 3 * ev (rest (rest (rest t))) s) (fun t => by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h2 := abs_ev_le_size h0 h1 (rest (rest (rest t)))
    have h3 := mul_le_mul_of_nonneg_right hs3 (abs_nonneg (ev (rest (rest (rest t))) s))
    change _ ≤ 2 * (size (rest (rest (rest t))) : ℝ)
    linarith) n T hT x
  have e2 := quadV_combination (fun t => ev t s) (fun _ => 0) (fun _ => 0) (fun t => 2 * ev t s) (fun _ => 0) 2 0 0 (fun t => by ring) T x
  have e3 : ∀ (M : List (List Row)) (x : ℕ → ℝ), quadV (fun _ => 0) M x = 0 := by
    have e4 : ∀ (r : List Row) (x : ℕ → ℝ), linV (fun _ => 0) r x = 0 := fun r => by
      induction r with
      | nil => intro x; rfl
      | cons t r ih => intro x; rw [linV, ih]; ring
    intro M
    induction M with
    | nil => intro x; rfl
    | cons r M ih => intro x; rw [quadV, ih, e4]; ring
  rw [e3] at e2
  have h5 := (abs_le.1 hr).1
  have w₀ : 0 ≤ (1 - s) ^ 2 := sq_nonneg _
  have w₁ : 0 ≤ 2 * s * (1 - s) := mul_nonneg (by linarith) (by linarith)
  have w₂ : 0 ≤ s ^ 2 := sq_nonneg _
  have q₀ := mul_nonneg w₀ p₀
  have q₁ := mul_nonneg w₁ p₁
  have q₂ := mul_nonneg w₂ p₂
  have hsum : (1 - s) ^ 2 + 2 * s * (1 - s) + s ^ 2 = 1 := by ring
  set d := diag (errors T) x
  have h6 : (1 - s) ^ 2 * d + 2 * s * (1 - s) * d + s ^ 2 * d = d := by rw [← add_mul, ← add_mul, hsum, one_mul]
  linarith

/-! ## All pieces -/

/-- Taylor's formula for all entries. -/
noncomputable def taylorRow (c h : ℕ) (r : List Row) : List Row := List.rec (motive := fun _ => List Row) [] (fun t _ ih => taylor c h t :: ih) r
noncomputable def taylorMat (c h : ℕ) (M : List (List Row)) : List (List Row) :=
  List.rec (motive := fun _ => List (List Row)) [] (fun r _ ih => taylorRow c h r :: ih) M

/-- The pieces of the lengths `hs`, the first one starting at `c`, end at `G`, and the test succeeds on all of them. -/
noncomputable def pieces (n G : ℕ) (M : List (List Row)) (hs : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun c => Nat.beq c G)
    (fun h _ ih c => Bool.casesOn (motive := fun _ => Bool) (pieceT n (taylorMat c h M) (errors (taylorMat c h M))) false (ih (Nat.add c h))) hs

theorem linV_taylorRow (c h : ℕ) (s : ℝ) : ∀ (r : List Row) (x : ℕ → ℝ), linV (fun t => ev t s) (taylorRow c h r) x = linV (fun t => ev t (c + h * s)) r x
  | [], _ => rfl
  | t :: r, x => by
    change ev (taylor c h t) s * x 0 + linV _ (taylorRow c h r) (tl x) = _
    rw [linV_taylorRow c h s r, ev_taylor, linV]

theorem quadV_taylorMat (c h : ℕ) (s : ℝ) : ∀ (M : List (List Row)) (x : ℕ → ℝ),
    quadV (fun t => ev t s) (taylorMat c h M) x = quadV (fun t => ev t (c + h * s)) M x
  | [], _ => rfl
  | r :: M, x => by
    change x 0 * linV _ (taylorRow c h r) x + quadV _ (taylorMat c h M) (tl x) = _
    rw [linV_taylorRow, quadV_taylorMat c h s M, quadV]

theorem length_taylorRow (c h : ℕ) : ∀ r : List Row, (taylorRow c h r).length = r.length
  | [] => rfl
  | t :: r => by change (taylorRow c h r).length + 1 = _; rw [length_taylorRow c h r]; rfl

theorem triV_taylorMat (c h : ℕ) : ∀ (n : ℕ) (M : List (List Row)), TriV n M → TriV n (taylorMat c h M)
  | 0, [], _ => trivial
  | 0, _ :: _, h => h.elim
  | _ + 1, [], h => h.elim
  | n + 1, r :: M, h => ⟨(length_taylorRow c _ r).trans h.1, triV_taylorMat c _ n M h.2⟩

theorem quadV_nonneg_of_pieces {n G : ℕ} {M : List (List Row)} (hM : TriV n M) : ∀ (hs : List ℕ) (c : ℕ), pieces n G M hs c = true →
    ∀ y : ℝ, c < y → y ≤ G → ∀ x, 0 ≤ quadV (fun t => ev t y) M x
  | [], c, h, y, h0, h1, _ => by
    have h2 : c = G := Nat.eq_of_beq_eq_true h
    subst h2
    exact absurd h0 (not_lt.2 h1)
  | h :: hs, c, hp, y, h0, h1, x => by
    have e : pieces n G M (h :: hs) c = Bool.casesOn (motive := fun _ => Bool) (pieceT n (taylorMat c h M) (errors (taylorMat c h M))) false
      (pieces n G M hs (c + h)) := rfl
    rw [e] at hp
    cases ht : pieceT n (taylorMat c h M) (errors (taylorMat c h M)) with
    | false => rw [ht] at hp; exact absurd hp (by simp)
    | true =>
      rw [ht] at hp
      by_cases hy : y ≤ c + h
      · have hh : (0 : ℝ) < h := by linarith
        have h3 := quadV_nonneg_of_pieceT (triV_taylorMat c h n M hM) ht (s := (y - c) / h) (div_nonneg (by linarith) hh.le)
          (by rw [div_le_one hh]; linarith) x
        rw [quadV_taylorMat] at h3
        have e2 : (c : ℝ) + h * ((y - c) / h) = y := by field_simp; ring
        rwa [e2] at h3
      · exact quadV_nonneg_of_pieces hM hs (c + h) hp y (by push_cast; linarith) h1 x

/-! ## Scaling and parity -/

noncomputable def scaleRow (G e : ℕ) (r : List Row) : List Row := List.rec (motive := fun _ => List Row) [] (fun t _ ih => scaleTo G t e :: ih) r
noncomputable def scaleMat (G e : ℕ) (M : List (List Row)) : List (List Row) :=
  List.rec (motive := fun _ => List (List Row)) [] (fun r _ ih => scaleRow G e r :: ih) M

/-- Only coefficients of even degree (`b = true`), or only coefficients of odd degree. -/
noncomputable def parity (r : Row) : Bool → Bool :=
  Row.rec (motive := fun _ => Bool → Bool) (fun _ => true)
    (fun p n _ ih b => Bool.casesOn (motive := fun _ => Bool) (Bool.casesOn (motive := fun _ => Bool) b (Nat.beq p n) true) false
      (ih (Bool.casesOn (motive := fun _ => Bool) b true false))) r

/-- The conditions on a row: the degrees are at most `e`, and the entry `(i, j)` is even or odd as the signs of `x_i` and `x_j` say. -/
noncomputable def goodRow (e : ℕ) (b : Bool) (r : List Row) : List Bool → Bool :=
  List.rec (motive := fun _ => List Bool → Bool) (fun sg => List.casesOn (motive := fun _ => Bool) sg true fun _ _ => false)
    (fun t _ ih sg => List.casesOn (motive := fun _ => Bool) sg false fun b' sg =>
      Bool.casesOn (motive := fun _ => Bool) (Nat.ble (len t) (Nat.succ e)) false
        (Bool.casesOn (motive := fun _ => Bool) (parity t (Bool.casesOn (motive := fun _ => Bool) b (Bool.casesOn (motive := fun _ => Bool) b' true false) b'))
          false (ih sg))) r

/-- The conditions on all rows. -/
noncomputable def goodMat (e : ℕ) (M : List (List Row)) : List Bool → Bool :=
  List.rec (motive := fun _ => List Bool → Bool) (fun sg => List.casesOn (motive := fun _ => Bool) sg true fun _ _ => false)
    (fun r _ ih sg => List.casesOn (motive := fun _ => Bool) sg false fun b sg' =>
      Bool.casesOn (motive := fun _ => Bool) (goodRow e b r (b :: sg')) false (ih sg')) M

/-- The whole test: `n` variables, the grid `1/G`, degree `e`, the lengths of the pieces and the parity of the variables. -/
noncomputable def test (n G e : ℕ) (hs : List ℕ) (sg : List Bool) (M : List (List Row)) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) (Nat.beq (List.length sg) n) false
    (Bool.casesOn (motive := fun _ => Bool) (goodMat e M sg) false (pieces n G (scaleMat G e M) hs 0))

/-- The sign that belongs to a parity. -/
def sgn (b : Bool) : ℝ := bif b then 1 else -1

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

theorem ev_neg (y : ℝ) : ∀ (r : Row) (b : Bool), parity r b = true → ev r (-y) = sgn b * ev r y
  | nil, _, _ => by simp
  | cons p n r, b, h => by
    cases b with
    | true =>
      have h1 : parity r false = true := h
      rw [ev_cons, ev_cons, ev_neg y r false h1]
      simp only [sgn, cond_true, cond_false]
      ring
    | false =>
      have e : parity (cons p n r) false = Bool.casesOn (motive := fun _ => Bool) (Nat.beq p n) false (parity r true) := rfl
      rw [e] at h
      cases hb : Nat.beq p n with
      | false => rw [hb] at h; exact absurd h (by simp)
      | true =>
        rw [hb] at h
        have h1 : p = n := Nat.eq_of_beq_eq_true hb
        have h2 : parity r true = true := h
        rw [ev_cons, ev_cons, ev_neg y r true h2, h1]
        simp only [sgn, cond_true, cond_false]
        ring

/-- The variables with the signs of their parity. -/
def flip : List Bool → (ℕ → ℝ) → ℕ → ℝ
  | [], x => x
  | b :: sg, x => fun i => Nat.casesOn i (sgn b * x 0) (flip sg (tl x))

theorem flip_zero (b : Bool) (sg : List Bool) (x : ℕ → ℝ) : flip (b :: sg) x 0 = sgn b * x 0 := rfl
theorem tl_flip (b : Bool) (sg : List Bool) (x : ℕ → ℝ) : tl (flip (b :: sg) x) = flip sg (tl x) := rfl

theorem goodRow_cons {e : ℕ} {b b' : Bool} {t : Row} {r : List Row} {sg : List Bool} (h : goodRow e b (t :: r) (b' :: sg) = true) :
    len t ≤ e + 1 ∧ (∀ y, ev t (-y) = sgn b * sgn b' * ev t y) ∧ goodRow e b r sg = true := by
  have e₀ : goodRow e b (t :: r) (b' :: sg) = Bool.casesOn (motive := fun _ => Bool) (Nat.ble (len t) (Nat.succ e)) false
        (Bool.casesOn (motive := fun _ => Bool) (parity t (Bool.casesOn (motive := fun _ => Bool) b (Bool.casesOn (motive := fun _ => Bool) b' true false) b'))
          false (goodRow e b r sg)) := rfl
  rw [e₀] at h
  cases h1 : Nat.ble (len t) (Nat.succ e) with
  | false => rw [h1] at h; exact absurd h (by simp)
  | true =>
    rw [h1] at h
    cases h2 : parity t (Bool.casesOn (motive := fun _ => Bool) b (Bool.casesOn (motive := fun _ => Bool) b' true false) b') with
    | false => rw [h2] at h; exact absurd h (by simp)
    | true =>
      rw [h2] at h
      refine ⟨Nat.le_of_ble_eq_true h1, fun y => ?_, h⟩
      rw [ev_neg y t _ h2]
      cases b <;> cases b' <;> simp [sgn]

theorem linV_neg {e : ℕ} (b : Bool) (y : ℝ) : ∀ (r : List Row) (sg : List Bool), goodRow e b r sg = true → ∀ x : ℕ → ℝ,
    linV (fun t => ev t (-y)) r x = sgn b * linV (fun t => ev t y) r (flip sg x)
  | [], _, _, _ => by simp [linV]
  | _ :: _, [], h, _ => absurd h (by change ¬ false = true; simp)
  | t :: r, b' :: sg, h, x => by
    obtain ⟨-, h2, h3⟩ := goodRow_cons h
    rw [linV, linV, h2, linV_neg b y r sg h3, flip_zero, tl_flip]
    ring

theorem goodMat_cons {e : ℕ} {b : Bool} {r : List Row} {M : List (List Row)} {sg : List Bool} (h : goodMat e (r :: M) (b :: sg) = true) :
    goodRow e b r (b :: sg) = true ∧ goodMat e M sg = true := by
  have e₀ : goodMat e (r :: M) (b :: sg) = Bool.casesOn (motive := fun _ => Bool) (goodRow e b r (b :: sg)) false (goodMat e M sg) := rfl
  rw [e₀] at h
  cases h1 : goodRow e b r (b :: sg) with
  | false => rw [h1] at h; exact absurd h (by simp)
  | true => rw [h1] at h; exact ⟨rfl, h⟩

theorem quadV_neg {e : ℕ} (y : ℝ) : ∀ (M : List (List Row)) (sg : List Bool), goodMat e M sg = true → ∀ x : ℕ → ℝ,
    quadV (fun t => ev t (-y)) M x = quadV (fun t => ev t y) M (flip sg x)
  | [], _, _, _ => rfl
  | _ :: _, [], h, _ => absurd h (by change ¬ false = true; simp)
  | r :: M, b :: sg, h, x => by
    obtain ⟨h1, h2⟩ := goodMat_cons h
    rw [quadV, quadV, linV_neg b y r _ h1, quadV_neg y M sg h2, flip_zero, tl_flip]
    ring

theorem length_of_goodRow {e : ℕ} (b : Bool) : ∀ (r : List Row) (sg : List Bool), goodRow e b r sg = true → r.length = sg.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (by change ¬ false = true; simp)
  | _ :: _, [], h => absurd h (by change ¬ false = true; simp)
  | _ :: r, _ :: sg, h => by rw [List.length_cons, List.length_cons, length_of_goodRow b r sg (goodRow_cons h).2.2]

theorem triV_of_goodMat {e : ℕ} : ∀ (M : List (List Row)) (sg : List Bool), goodMat e M sg = true → TriV sg.length M
  | [], [], _ => trivial
  | [], _ :: _, h => absurd h (by change ¬ false = true; simp)
  | _ :: _, [], h => absurd h (by change ¬ false = true; simp)
  | _ :: M, _ :: sg, h => ⟨length_of_goodRow _ _ _ (goodMat_cons h).1, triV_of_goodMat M sg (goodMat_cons h).2⟩

theorem length_scaleRow (G e : ℕ) : ∀ r : List Row, (scaleRow G e r).length = r.length
  | [] => rfl
  | t :: r => by change (scaleRow G e r).length + 1 = _; rw [length_scaleRow G e r]; rfl

theorem triV_scaleMat (G e : ℕ) : ∀ (n : ℕ) (M : List (List Row)), TriV n M → TriV n (scaleMat G e M)
  | 0, [], _ => trivial
  | 0, _ :: _, h => h.elim
  | _ + 1, [], h => h.elim
  | n + 1, r :: M, h => ⟨(length_scaleRow G e r).trans h.1, triV_scaleMat G e n M h.2⟩

theorem linV_scaleRow {G e : ℕ} (b : Bool) (y : ℝ) : ∀ (r : List Row) (sg : List Bool), goodRow e b r sg = true → ∀ x : ℕ → ℝ,
    linV (fun t => ev t (G * y)) (scaleRow G e r) x = G ^ e * linV (fun t => ev t y) r x
  | [], _, _, _ => by change (0 : ℝ) = _ * 0; ring
  | _ :: _, [], h, _ => absurd h (by change ¬ false = true; simp)
  | t :: r, b' :: sg, h, x => by
    obtain ⟨h1, -, h3⟩ := goodRow_cons h
    change ev (scaleTo G t e) (G * y) * x 0 + linV _ (scaleRow G e r) (tl x) = _
    rw [ev_scaleTo G y t e h1, linV_scaleRow b y r sg h3, linV]
    ring

theorem quadV_scaleMat {G e : ℕ} (y : ℝ) : ∀ (M : List (List Row)) (sg : List Bool), goodMat e M sg = true → ∀ x : ℕ → ℝ,
    quadV (fun t => ev t (G * y)) (scaleMat G e M) x = G ^ e * quadV (fun t => ev t y) M x
  | [], _, _, _ => by change (0 : ℝ) = _ * 0; ring
  | _ :: _, [], h, _ => absurd h (by change ¬ false = true; simp)
  | r :: M, b :: sg, h, x => by
    obtain ⟨h1, h2⟩ := goodMat_cons h
    change x 0 * linV _ (scaleRow G e r) x + quadV _ (scaleMat G e M) (tl x) = _
    rw [linV_scaleRow b y r _ h1, quadV_scaleMat y M sg h2, quadV]
    ring

/-- **The test is sound:** the form is nonnegative for all `y ≠ 0` in `[-1, 1]`. -/
theorem quadV_nonneg_of_test {n G e : ℕ} (hG : 0 < G) {hs : List ℕ} {sg : List Bool} {M : List (List Row)} (h : test n G e hs sg M = true)
    {y : ℝ} (hy0 : y ≠ 0) (hy : |y| ≤ 1) (x : ℕ → ℝ) : 0 ≤ quadV (fun t => ev t y) M x := by
  have key : sg.length = n ∧ goodMat e M sg = true ∧ pieces n G (scaleMat G e M) hs 0 = true := by
    unfold test at h
    cases h1 : Nat.beq (List.length sg) n with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      rw [h1] at h
      cases h2 : goodMat e M sg with
      | false => rw [h2] at h; exact absurd h (by simp)
      | true => rw [h2] at h; exact ⟨Nat.eq_of_beq_eq_true h1, rfl, h⟩
  obtain ⟨h1, h2, h3⟩ := key
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  have hpos : ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ x, 0 ≤ quadV (fun t => ev t y) M x := fun y h0 h1' x => by
    have h4 := quadV_nonneg_of_pieces (triV_scaleMat G e n M (h1 ▸ triV_of_goodMat M sg h2)) hs 0 h3 (G * y)
      (by push_cast; positivity) (by nlinarith) x
    rw [quadV_scaleMat y M sg h2] at h4
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h4
  rcases lt_or_gt_of_ne hy0 with h0 | h0
  · have h5 := hpos (-y) (by linarith) (by rw [abs_of_neg h0] at hy; exact hy) (flip sg x)
    rw [← quadV_neg (-y) M sg h2, neg_neg] at h5
    exact h5
  · exact hpos y h0 (by rw [abs_of_pos h0] at hy; exact hy) x

end ShearStability.Cert
