-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic

/-!
# A test for the positivity of a quadratic form whose coefficients are polynomials

A symmetric form in `x₀, x₁, ...` is a list of rows. Row `k` holds the coefficients of `x_k x_k, x_k x_{k+1}, ...`. The interval `[0, 1]` is divided into
pieces. On each piece the Taylor polynomial of degree two is written in the Bernstein basis, the higher terms go to the diagonal, and three forms with
integer coefficients are tested by elimination with rounding.

The kernel of Lean evaluates the test. For natural numbers it has fast arithmetic, so an integer is a pair of natural numbers, a positive and a negative part,
and the functions are written with recursors.
-/

@[expose] public section

namespace ShearStability.Cert

/-- A list of integers `p - n`, written as pairs of natural numbers. It stands for a polynomial (low degree first) or for a linear form. -/
inductive Row : Type
  | nil
  | cons (p n : ℕ) (r : Row)

open Row

/-- The variables without the first one. -/
def tl (x : ℕ → ℝ) (i : ℕ) : ℝ := x (i + 1)

namespace Row

noncomputable def len (r : Row) : ℕ := Row.rec (motive := fun _ => ℕ) 0 (fun _ _ _ ih => Nat.succ ih) r

@[simp] theorem len_nil : len nil = 0 := rfl
@[simp] theorem len_cons (p n : ℕ) (r : Row) : len (cons p n r) = len r + 1 := rfl

/-- The value of the polynomial. -/
noncomputable def ev (r : Row) (y : ℝ) : ℝ := Row.rec (motive := fun _ => ℝ) 0 (fun p n _ ih => (p : ℝ) - n + y * ih) r

@[simp] theorem ev_nil (y : ℝ) : ev nil y = 0 := rfl
@[simp] theorem ev_cons (p n : ℕ) (r : Row) (y : ℝ) : ev (cons p n r) y = (p : ℝ) - n + y * ev r y := rfl

/-- The value of the linear form. -/
noncomputable def lin (r : Row) : (ℕ → ℝ) → ℝ :=
  Row.rec (motive := fun _ => (ℕ → ℝ) → ℝ) (fun _ => 0) (fun p n _ ih x => ((p : ℝ) - n) * x 0 + ih (tl x)) r

@[simp] theorem lin_nil (x : ℕ → ℝ) : lin nil x = 0 := rfl
@[simp] theorem lin_cons (p n : ℕ) (r : Row) (x : ℕ → ℝ) : lin (cons p n r) x = ((p : ℝ) - n) * x 0 + lin r (tl x) := rfl

/-- The sum of the absolute values of the coefficients. -/
noncomputable def size (r : Row) : ℕ := Row.rec (motive := fun _ => ℕ) 0 (fun p n _ ih => Nat.add (Nat.add (Nat.sub p n) (Nat.sub n p)) ih) r

@[simp] theorem size_nil : size nil = 0 := rfl
theorem size_cons (p n : ℕ) (r : Row) : size (cons p n r) = p - n + (n - p) + size r := rfl

end Row

/-! ## Elimination -/

/-- `|x₀| + ... + |x_{m-1}|` -/
noncomputable def absSum : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, x => |x 0| + absSum m (tl x)

/-- `x₀² + ... + x_{m-1}²` -/
noncomputable def sqSum : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, x => x 0 ^ 2 + sqSum m (tl x)

theorem sqSum_nonneg : ∀ (m : ℕ) (x : ℕ → ℝ), 0 ≤ sqSum m x
  | 0, _ => le_rfl
  | m + 1, x => add_nonneg (sq_nonneg _) (sqSum_nonneg m (tl x))

theorem absSum_nonneg : ∀ (m : ℕ) (x : ℕ → ℝ), 0 ≤ absSum m x
  | 0, _ => le_rfl
  | m + 1, x => add_nonneg (abs_nonneg _) (absSum_nonneg m (tl x))

theorem mul_absSum_le : ∀ (m : ℕ) (t : ℝ) (x : ℕ → ℝ), 2 * |t| * absSum m x ≤ m * t ^ 2 + sqSum m x
  | 0, t, x => by simp [absSum, sqSum]
  | m + 1, t, x => by
    have h := mul_absSum_le m t (tl x)
    have h1 : 0 ≤ (|t| - |x 0|) ^ 2 := sq_nonneg _
    have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
    have h3 : |x 0| ^ 2 = x 0 ^ 2 := sq_abs _
    simp only [absSum, sqSum]
    push_cast
    nlinarith

/-- `∑_{i < j < m} |x_i| |x_j|` -/
noncomputable def pairSum : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, x => |x 0| * absSum m (tl x) + pairSum m (tl x)

theorem two_mul_pairSum_le : ∀ (m : ℕ) (x : ℕ → ℝ), 2 * pairSum (m + 1) x ≤ m * sqSum (m + 1) x
  | 0, x => by simp [pairSum, absSum]
  | m + 1, x => by
    have h := two_mul_pairSum_le m (tl x)
    have h1 := mul_absSum_le (m + 1) (x 0) (tl x)
    rw [pairSum, sqSum]
    push_cast at h1 ⊢
    linarith

/-- A form with integer coefficients. -/
noncomputable def quad : List Row → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | r :: M, x => x 0 * lin r x + quad M (tl x)

/-- The rows have the lengths `n, n - 1, ..., 1`. -/
def Tri : ℕ → List Row → Prop
  | 0, [] => True
  | n + 1, r :: M => len r = n + 1 ∧ Tri n M
  | _, _ => False

/-- Row `c` minus the multiple `(bp - bn) / d` of row `b`, rounded. -/
noncomputable def rowSub (bp bn d : ℕ) (c : Row) : Row → Row :=
  Row.rec (motive := fun _ => Row → Row) (fun _ => nil)
    (fun cp cn _ ih b => Row.casesOn (motive := fun _ => Row) b nil fun p n bs =>
      cons (Nat.sub (Nat.add cp (Nat.div (Nat.add (Nat.mul bp n) (Nat.mul bn p)) d)) (Nat.add cn (Nat.div (Nat.add (Nat.mul bp p) (Nat.mul bn n)) d)))
        (Nat.sub (Nat.add cn (Nat.div (Nat.add (Nat.mul bp p) (Nat.mul bn n)) d)) (Nat.add cp (Nat.div (Nat.add (Nat.mul bp n) (Nat.mul bn p)) d)))
        (ih bs)) c

/-- Eliminates one variable: `a` is the pivot, `b` the rest of its row, `M` the other rows. -/
noncomputable def elim (n a : ℕ) (M : List Row) : Row → List Row :=
  List.rec (motive := fun _ => Row → List Row) (fun _ => [])
    (fun c _ ih b => Row.casesOn (motive := fun _ => List Row) b [] fun bp bn bs =>
      Row.casesOn (motive := fun _ => List Row) c [] fun cp cn cs =>
        (cons
          (Nat.sub (Nat.add cp (Nat.div (Nat.mul 2 (Nat.mul bp bn)) (Nat.mul 4 a)))
            (Nat.add (Nat.add cn n) (Nat.div (Nat.add (Nat.mul bp bp) (Nat.mul bn bn)) (Nat.mul 4 a))))
          (Nat.sub (Nat.add (Nat.add cn n) (Nat.div (Nat.add (Nat.mul bp bp) (Nat.mul bn bn)) (Nat.mul 4 a)))
            (Nat.add cp (Nat.div (Nat.mul 2 (Nat.mul bp bn)) (Nat.mul 4 a))))
          (rowSub bp bn (Nat.mul 2 a) cs bs)) :: ih bs) M

/-- The elimination succeeds with positive pivots. -/
noncomputable def pos (n : ℕ) : List Row → Bool :=
  Nat.rec (motive := fun _ => List Row → Bool) (fun M => List.casesOn (motive := fun _ => Bool) M true fun _ _ => false)
    (fun n ih M => List.casesOn (motive := fun _ => Bool) M false fun r M => Row.casesOn (motive := fun _ => Bool) r false fun ap an b =>
      Bool.casesOn (motive := fun _ => Bool) (Nat.ble (Nat.succ an) ap) false (ih (elim n (Nat.sub ap an) M b))) n

theorem cast_sub_sub (p n : ℕ) : ((p - n : ℕ) : ℝ) - ((n - p : ℕ) : ℝ) = p - n := by
  rcases le_total p n with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring

theorem div_error (P N d : ℕ) (hd : 0 < d) : |((P / d : ℕ) : ℝ) - ((N / d : ℕ) : ℝ) - ((P : ℝ) - N) / d| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((P / d : ℕ) : ℝ) ≤ P / d := Nat.cast_div_le
  have h2 : ((N / d : ℕ) : ℝ) ≤ N / d := Nat.cast_div_le
  have h3 : (P : ℝ) / d < ((P / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd']
    exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self (P / d)) hd
  have h4 : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd']
    exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self (N / d)) hd
  rw [sub_div, abs_le]
  constructor <;> linarith

theorem rowSub_cons (bp bn d cp cn p n : ℕ) (cs bs : Row) : rowSub bp bn d (cons cp cn cs) (cons p n bs) =
    cons ((cp + (bp * n + bn * p) / d) - (cn + (bp * p + bn * n) / d)) ((cn + (bp * p + bn * n) / d) - (cp + (bp * n + bn * p) / d))
      (rowSub bp bn d cs bs) := rfl

theorem len_rowSub (bp bn d : ℕ) : ∀ c b : Row, len c = len b → len (rowSub bp bn d c b) = len c
  | nil, _, _ => rfl
  | cons _ _ _, nil, h => by simp at h
  | cons _ _ cs, cons _ _ bs, h => by
    rw [rowSub_cons, len_cons, len_cons, len_rowSub bp bn d cs bs (by simpa using h)]

theorem lin_rowSub (bp bn : ℕ) {d : ℕ} (hd : 0 < d) : ∀ (c b : Row), len c = len b → ∀ x : ℕ → ℝ,
    |lin (rowSub bp bn d c b) x - (lin c x - ((bp : ℝ) - bn) / d * lin b x)| ≤ absSum (len c) x
  | nil, nil, _, x => by
    change |(0 : ℝ) - (0 - _ * 0)| ≤ 0
    simp
  | nil, cons _ _ _, h, _ => by simp at h
  | cons _ _ _, nil, h, _ => by simp at h
  | cons cp cn cs, cons p n bs, h, x => by
    have ih := lin_rowSub bp bn hd cs bs (by simpa using h) (tl x)
    have h1 := div_error (bp * p + bn * n) (bp * n + bn * p) d hd
    rw [rowSub_cons, lin_cons, lin_cons, lin_cons, cast_sub_sub, len_cons, absSum]
    push_cast at h1 ⊢
    set P := (((bp * p + bn * n) / d : ℕ) : ℝ)
    set N := (((bp * n + bn * p) / d : ℕ) : ℝ)
    have e : ((cp : ℝ) + N - (cn + P)) * x 0 + lin (rowSub bp bn d cs bs) (tl x) -
        (((cp : ℝ) - cn) * x 0 + lin cs (tl x) - ((bp : ℝ) - bn) / d * (((p : ℝ) - n) * x 0 + lin bs (tl x))) =
        -(P - N - ((bp * p + bn * n : ℝ) - (bp * n + bn * p)) / d) * x 0 +
          (lin (rowSub bp bn d cs bs) (tl x) - (lin cs (tl x) - ((bp : ℝ) - bn) / d * lin bs (tl x))) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) h1

theorem elim_cons (n a bp bn cp cn : ℕ) (bs cs : Row) (M : List Row) : elim n a (cons cp cn cs :: M) (cons bp bn bs) =
    cons ((cp + 2 * (bp * bn) / (4 * a)) - (cn + n + (bp * bp + bn * bn) / (4 * a)))
      ((cn + n + (bp * bp + bn * bn) / (4 * a)) - (cp + 2 * (bp * bn) / (4 * a))) (rowSub bp bn (2 * a) cs bs) :: elim n a M bs := rfl

theorem tri_elim (n a : ℕ) : ∀ (m : ℕ) (M : List Row) (b : Row), Tri m M → len b = m → Tri m (elim n a M b)
  | 0, [], _, _, _ => trivial
  | 0, _ :: _, _, h, _ => h.elim
  | _ + 1, [], _, h, _ => h.elim
  | _ + 1, nil :: _, _, h, _ => by simp [Tri] at h
  | _ + 1, cons _ _ _ :: _, nil, _, hb => by simp at hb
  | m + 1, cons cp cn cs :: M, cons bp bn bs, h, hb => by
    obtain ⟨h1, h2⟩ := h
    rw [elim_cons]
    refine ⟨?_, tri_elim n a m M bs h2 (by simpa using hb)⟩
    rw [len_cons, len_rowSub _ _ _ _ _ (by simp at h1 hb; omega)]
    simpa using h1

theorem quad_elim (n : ℕ) {a : ℕ} (ha : 0 < a) : ∀ (m : ℕ) (M : List Row) (b : Row), Tri m M → len b = m → ∀ x : ℕ → ℝ,
    quad (elim n a M b) x + lin b x ^ 2 / (4 * a) ≤ quad M x - ((n : ℝ) - 1) * sqSum m x + pairSum m x
  | 0, [], nil, _, _, x => by
    change (0 : ℝ) + 0 ^ 2 / (4 * a) ≤ 0 - _ * 0 + 0
    simp
  | 0, [], cons _ _ _, _, hb, _ => by simp at hb
  | 0, _ :: _, _, h, _, _ => h.elim
  | _ + 1, [], _, h, _, _ => h.elim
  | _ + 1, nil :: _, _, h, _, _ => by simp [Tri] at h
  | _ + 1, cons _ _ _ :: _, nil, _, hb, _ => by simp at hb
  | m + 1, cons cp cn cs :: M, cons bp bn bs, h, hb, x => by
    obtain ⟨h1, h2⟩ := h
    have hb' : len bs = m := by simpa using hb
    have hc' : len cs = m := by simpa using h1
    have ih := quad_elim n ha m M bs h2 hb' (tl x)
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have e1 := lin_rowSub bp bn (d := 2 * a) (by omega) cs bs (hc'.trans hb'.symm) (tl x)
    have e2 := (abs_le.1 (div_error (bp * bp + bn * bn) (2 * (bp * bn)) (4 * a) (by omega))).1
    rw [hc'] at e1
    rw [elim_cons, quad, quad, lin_cons, lin_cons, lin_cons, cast_sub_sub, sqSum, pairSum]
    push_cast at e1 e2 ⊢
    set P := (((bp * bp + bn * bn) / (4 * a) : ℕ) : ℝ)
    set N := ((2 * (bp * bn) / (4 * a) : ℕ) : ℝ)
    set S := lin (rowSub bp bn (2 * a) cs bs) (tl x)
    set c := lin cs (tl x)
    set l := lin bs (tl x)
    set β := (bp : ℝ) - bn
    have e3 : x 0 * S ≤ x 0 * (c - β / (2 * a) * l) + |x 0| * absSum m (tl x) := by
      have h3 := (le_abs_self _).trans ((abs_mul (x 0) (S - (c - β / (2 * a) * l))).le.trans (mul_le_mul_of_nonneg_left e1 (abs_nonneg _)))
      linarith
    have e4 : ((bp : ℝ) * bp + bn * bn - 2 * (bp * bn)) / (4 * a) = β ^ 2 / (4 * a) := by
      congr 1; ring
    rw [e4] at e2
    have e5 : (-(P - N)) * x 0 ^ 2 ≤ (1 - β ^ 2 / (4 * a)) * x 0 ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have e6 : (β * x 0 + l) ^ 2 / (4 * a) = β ^ 2 / (4 * a) * x 0 ^ 2 + x 0 * (β / (2 * a) * l) + l ^ 2 / (4 * a) := by
      field_simp; ring
    rw [e6]
    have e7 : x 0 * (((cp : ℝ) + N - (cn + n + P)) * x 0 + S) = (cp - cn - n) * x 0 ^ 2 + -(P - N) * x 0 ^ 2 + x 0 * S := by ring
    rw [e7]
    have e8 : x 0 * (((cp : ℝ) - cn) * x 0 + c) = (cp - cn) * x 0 ^ 2 + x 0 * c := by ring
    rw [e8]
    have e9 : x 0 * (c - β / (2 * a) * l) = x 0 * c - x 0 * (β / (2 * a) * l) := by ring
    rw [e9] at e3
    linarith

theorem pos_succ (n ap an : ℕ) (b : Row) (M : List Row) (h : pos (n + 1) (cons ap an b :: M) = true) :
    an < ap ∧ pos n (elim n (ap - an) M b) = true := by
  have e : pos (n + 1) (cons ap an b :: M) =
      Bool.casesOn (motive := fun _ => Bool) (Nat.ble (Nat.succ an) ap) false (pos n (elim n (ap - an) M b)) := rfl
  rw [e] at h
  cases hb : Nat.ble (Nat.succ an) ap with
  | false => rw [hb] at h; exact absurd h (by simp)
  | true => rw [hb] at h; exact ⟨Nat.le_of_ble_eq_true hb, h⟩

/-- The test for one form is sound. -/
theorem quad_nonneg_of_pos : ∀ (n : ℕ) (M : List Row), Tri n M → pos n M = true → ∀ x, 0 ≤ quad M x
  | 0, [], _, _, _ => le_rfl
  | 0, _ :: _, h, _, _ => h.elim
  | _ + 1, [], h, _, _ => h.elim
  | _ + 1, nil :: _, h, _, _ => by simp [Tri] at h
  | n + 1, cons ap an b :: M, h, hp, x => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := pos_succ n ap an b M hp
    have hb : len b = n := by simpa using h1
    have ha : 0 < ap - an := Nat.sub_pos_of_lt h3
    have ih := quad_nonneg_of_pos n _ (tri_elim n (ap - an) n M b h2 hb) h4 (tl x)
    have h5 := quad_elim n ha n M b h2 hb (tl x)
    have ha' : (0 : ℝ) < ((ap - an : ℕ) : ℝ) := by exact_mod_cast ha
    have e : ((ap - an : ℕ) : ℝ) = (ap : ℝ) - an := Nat.cast_sub h3.le
    rw [quad, lin_cons, ← e]
    set a : ℝ := ((ap - an : ℕ) : ℝ)
    have h6 : pairSum n (tl x) ≤ ((n : ℝ) - 1) * sqSum n (tl x) := by
      cases n with
      | zero => simp [pairSum, sqSum]
      | succ m =>
        have h7 := two_mul_pairSum_le m (tl x)
        have h8 := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sqSum_nonneg (m + 1) (tl x))
        push_cast
        linarith
    have h9 : x 0 * (a * x 0 + lin b (tl x)) = a * (x 0 + lin b (tl x) / (2 * a)) ^ 2 - lin b (tl x) ^ 2 / (4 * a) := by
      field_simp; ring
    rw [h9]
    have h10 : 0 ≤ a * (x 0 + lin b (tl x) / (2 * a)) ^ 2 := by positivity
    linarith

end ShearStability.Cert
