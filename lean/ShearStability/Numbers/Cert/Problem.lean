-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Cert.Pieces
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Certificates for integral inequalities

Functions `x₀, x₁, ...` on `[-1, 1]` satisfy `(1 - y²) x_a' = ∑ q_ac(y) x_c + c_a`. The functions `c_a` are free for some `a` and zero for the others. The claim is
`0 ≤ ∫ F(y, x) + ∑ K_a c_a²` for a form `F` with polynomial coefficients. A certificate is a second form `C`: the derivative of `(1 - y²) C(y, x)` has the
integral zero, and with it the integrand is nonnegative at every point. `check` computes the matrix of the sum and tests it.

The functions with a last argument `k` compute a value completely before they hand it to `k`. The kernel of Lean then never keeps long unfinished terms.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert

open Row

/-! ## Polynomials -/

namespace Row

noncomputable def add (r : Row) : Row → Row :=
  Row.rec (motive := fun _ => Row → Row) (fun s => s)
    (fun p n r ih s => Row.casesOn (motive := fun _ => Row) s (cons p n r) fun p' n' s => cons (Nat.add p p') (Nat.add n n') (ih s)) r

/-- The product with the number `p - n`. -/
noncomputable def scale (p n : ℕ) (r : Row) : Row :=
  Row.rec (motive := fun _ => Row) nil
    (fun p' n' _ ih => cons (Nat.add (Nat.mul p p') (Nat.mul n n')) (Nat.add (Nat.mul p n') (Nat.mul n p')) ih) r

noncomputable def mul (r s : Row) : Row := Row.rec (motive := fun _ => Row) nil (fun p n _ ih => add (scale p n s) (cons 0 0 ih)) r

noncomputable def deriv (r : Row) : Row := Row.rec (motive := fun _ => Row) nil (fun _ _ q ih => add q (cons 0 0 ih)) r

/-- `(1 - y²) p' - 2 y p` -/
noncomputable def dw (p : Row) : Row := add (add (deriv p) (cons 0 0 (cons 0 0 (scale 0 1 (deriv p))))) (cons 0 0 (scale 0 2 p))

/-- The coefficients without common parts. -/
noncomputable def norm : Row → Row
  | nil => nil
  | cons p n r => cons (p - n) (n - p) (norm r)

theorem ev_norm (y : ℝ) : ∀ r : Row, ev (norm r) y = ev r y
  | nil => rfl
  | cons p n r => by rw [norm, ev_cons, ev_cons, ev_norm y r, cast_sub_sub]

theorem ev_add (y : ℝ) : ∀ r s : Row, ev (add r s) y = ev r y + ev s y
  | nil, s => by change ev s y = 0 + _; ring
  | cons p n r, nil => by change ev (cons p n r) y = _ + 0; ring
  | cons p n r, cons p' n' s => by
    change ev (cons (p + p') (n + n') (add r s)) y = _
    rw [ev_cons, ev_add y r s, ev_cons, ev_cons]; push_cast; ring

theorem ev_scale (y : ℝ) (p n : ℕ) : ∀ r : Row, ev (scale p n r) y = ((p : ℝ) - n) * ev r y
  | nil => by change (0 : ℝ) = _ * 0; ring
  | cons p' n' r => by
    change ev (cons (p * p' + n * n') (p * n' + n * p') (scale p n r)) y = _
    rw [ev_cons, ev_scale y p n r, ev_cons]; push_cast; ring

theorem ev_mul (y : ℝ) : ∀ r s : Row, ev (mul r s) y = ev r y * ev s y
  | nil, s => by change (0 : ℝ) = 0 * _; ring
  | cons p n r, s => by
    change ev (add (scale p n s) (cons 0 0 (mul r s))) y = _
    rw [ev_add, ev_scale, ev_cons, ev_mul y r s, ev_cons]; push_cast; ring

theorem hasDerivAt_ev (y : ℝ) : ∀ r : Row, HasDerivAt (fun t => ev r t) (ev (deriv r) y) y
  | nil => hasDerivAt_const y (0 : ℝ)
  | cons p n r => by
    have h := ((hasDerivAt_id y).mul (hasDerivAt_ev y r)).const_add ((p : ℝ) - n)
    refine h.congr_deriv ?_
    change _ = ev (add r (cons 0 0 (deriv r))) y
    rw [ev_add, ev_cons]
    simp

theorem ev_dw (y : ℝ) (p : Row) : ev (dw p) y = (1 - y ^ 2) * ev (deriv p) y - 2 * y * ev p y := by
  rw [dw, ev_add, ev_add, ev_cons, ev_cons, ev_cons, ev_scale, ev_scale]; push_cast; ring

theorem continuous_ev (r : Row) : Continuous fun y => ev r y :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_ev y r).continuousAt

end Row

/-! ## Forms -/

/-- A linear form with polynomial coefficients. -/
inductive Lin : Type
  | nil
  | cons (c : ℕ) (q : Row) (r : Lin)

/-- A quadratic form with polynomial coefficients: the sum of terms `p(y) x_a x_b`. -/
inductive Form : Type
  | nil
  | cons (a b : ℕ) (p : Row) (F : Form)

noncomputable def Lin.val (y : ℝ) (x : ℕ → ℝ) : Lin → ℝ
  | .nil => 0
  | .cons c q r => ev q y * x c + Lin.val y x r

noncomputable def Form.val (y : ℝ) (x : ℕ → ℝ) : Form → ℝ
  | .nil => 0
  | .cons a b p F => ev p y * (x a * x b) + Form.val y x F

/-- All variables have a number below `n`. -/
noncomputable def Lin.ok (n : ℕ) (r : Lin) : Bool :=
  Lin.rec (motive := fun _ => Bool) true (fun c _ _ ih => Bool.casesOn (motive := fun _ => Bool) (Nat.ble (Nat.succ c) n) false ih) r

noncomputable def Form.ok (n : ℕ) (F : Form) : Bool :=
  Form.rec (motive := fun _ => Bool) true (fun a b _ _ ih => Bool.casesOn (motive := fun _ => Bool) (Nat.ble (Nat.succ a) n) false
    (Bool.casesOn (motive := fun _ => Bool) (Nat.ble (Nat.succ b) n) false ih)) F

noncomputable def rowsOk (n : ℕ) (rows : List Lin) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun r _ ih => Bool.casesOn (motive := fun _ => Bool) (Lin.ok n r) false ih) rows

theorem and_of_cases {b c : Bool} (h : (Bool.casesOn (motive := fun _ => Bool) b false c : Bool) = true) : b = true ∧ c = true := by
  cases b with
  | false => exact absurd h (by simp)
  | true => exact ⟨rfl, h⟩

theorem Lin.ok_cons {n c : ℕ} {q : Row} {r : Lin} (h : Lin.ok n (.cons c q r) = true) : c < n ∧ Lin.ok n r = true :=
  let h' := and_of_cases h; ⟨Nat.le_of_ble_eq_true h'.1, h'.2⟩

theorem Form.ok_cons {n a b : ℕ} {p : Row} {F : Form} (h : Form.ok n (.cons a b p F) = true) : a < n ∧ b < n ∧ Form.ok n F = true :=
  let h' := and_of_cases h; let h'' := and_of_cases h'.2; ⟨Nat.le_of_ble_eq_true h'.1, Nat.le_of_ble_eq_true h''.1, h''.2⟩

/-- The linear form number `a`, zero if there is none. -/
noncomputable def rowAt (rows : List Lin) : ℕ → Lin :=
  List.rec (motive := fun _ => ℕ → Lin) (fun _ => .nil) (fun r _ ih a => Nat.casesOn (motive := fun _ => Lin) a r fun a => ih a) rows

theorem ok_rowAt {n : ℕ} : ∀ (rows : List Lin) (a : ℕ), rowsOk n rows = true → Lin.ok n (rowAt rows a) = true
  | [], _, _ => rfl
  | r :: rows, 0, h => (and_of_cases (b := Lin.ok n r) h).1
  | r :: rows, a + 1, h => ok_rowAt rows a (and_of_cases (b := Lin.ok n r) h).2

/-! ## Adding one term to a matrix -/

noncomputable def insRow (p : Row) (i : ℕ) : List Row → List Row :=
  Nat.rec (motive := fun _ => List Row → List Row) (fun r => List.casesOn (motive := fun _ => List Row) r [] fun t r => norm (add t p) :: r)
    (fun _ ih r => List.casesOn (motive := fun _ => List Row) r [] fun t r => t :: ih r) i

/-- Adds `p` in row `a` at the position `d`. -/
noncomputable def insMat (p : Row) (d a : ℕ) : List (List Row) → List (List Row) :=
  Nat.rec (motive := fun _ => List (List Row) → List (List Row))
    (fun M => List.casesOn (motive := fun _ => List (List Row)) M [] fun r M => insRow p d r :: M)
    (fun _ ih M => List.casesOn (motive := fun _ => List (List Row)) M [] fun r M => r :: ih M) a

/-- Adds the term `p x_a x_b` to a triangular matrix. -/
noncomputable def put (a b : ℕ) (p : Row) (M : List (List Row)) : List (List Row) :=
  Bool.casesOn (motive := fun _ => List (List Row)) (Nat.ble a b) (insMat p (Nat.sub a b) b M) (insMat p (Nat.sub b a) a M)

theorem length_insRow (p : Row) : ∀ (i : ℕ) (r : List Row), (insRow p i r).length = r.length
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | i + 1, _ :: r => congrArg Nat.succ (length_insRow p i r)

theorem linV_insRow (y : ℝ) (p : Row) : ∀ (i : ℕ) (r : List Row), i < r.length → ∀ x : ℕ → ℝ,
    linV (fun t => ev t y) (insRow p i r) x = linV (fun t => ev t y) r x + ev p y * x i
  | _, [], h, _ => by simp at h
  | 0, t :: r, _, x => by
    change ev (norm (add t p)) y * x 0 + _ = ev t y * x 0 + _ + _
    rw [ev_norm, ev_add]; ring
  | i + 1, t :: r, h, x => by
    change ev t y * x 0 + linV _ (insRow p i r) (tl x) = ev t y * x 0 + linV _ r (tl x) + _
    rw [linV_insRow y p i r (by simpa using h)]
    change _ = _ + ev p y * tl x i
    ring

theorem triV_insMat (p : Row) (d : ℕ) : ∀ (n a : ℕ) (M : List (List Row)), TriV n M → TriV n (insMat p d a M)
  | 0, 0, [], _ => trivial
  | 0, _ + 1, [], _ => trivial
  | 0, _, _ :: _, h => h.elim
  | _ + 1, _, [], h => h.elim
  | _ + 1, 0, r :: _, h => ⟨(length_insRow p d r).trans h.1, h.2⟩
  | n + 1, a + 1, _ :: M, h => ⟨h.1, triV_insMat p d n a M h.2⟩

theorem quadV_insMat (y : ℝ) (p : Row) (d : ℕ) : ∀ (n a : ℕ) (M : List (List Row)), TriV n M → a + d < n → ∀ x : ℕ → ℝ,
    quadV (fun t => ev t y) (insMat p d a M) x = quadV (fun t => ev t y) M x + ev p y * (x a * x (a + d))
  | 0, _, _, _, h, _ => by simp at h
  | _ + 1, _, [], h, _, _ => h.elim
  | n + 1, 0, r :: M, h, hd, x => by
    change x 0 * linV _ (insRow p d r) x + _ = x 0 * linV _ r x + _ + _
    rw [linV_insRow y p d r (by rw [h.1]; omega), Nat.zero_add]
    ring
  | n + 1, a + 1, r :: M, h, hd, x => by
    change _ + quadV _ (insMat p d a M) (tl x) = _ + quadV _ M (tl x) + _
    rw [quadV_insMat y p d n a M h.2 (by omega)]
    change _ = _ + ev p y * (tl x a * x (a + 1 + d))
    rw [show x (a + 1 + d) = tl x (a + d) from congrArg x (by omega)]
    ring

theorem triV_put (p : Row) (n a b : ℕ) (M : List (List Row)) (h : TriV n M) : TriV n (put a b p M) := by
  unfold put
  cases Nat.ble a b with
  | false => exact triV_insMat _ _ _ _ _ h
  | true => exact triV_insMat _ _ _ _ _ h

theorem quadV_put (y : ℝ) (p : Row) {n a b : ℕ} (ha : a < n) (hb : b < n) {M : List (List Row)} (h : TriV n M) (x : ℕ → ℝ) :
    quadV (fun t => ev t y) (put a b p M) x = quadV (fun t => ev t y) M x + ev p y * (x a * x b) := by
  unfold put
  cases hab : Nat.ble a b with
  | false =>
    have h1 : b ≤ a := by
      by_contra h2
      rw [Nat.ble_eq_true_of_le (by omega)] at hab
      exact absurd hab (by simp)
    change quadV _ (insMat p (a - b) b M) x = _
    rw [quadV_insMat y p (a - b) n b M h (by omega), Nat.add_sub_cancel' h1]
    ring
  | true =>
    have h1 : a ≤ b := Nat.le_of_ble_eq_true hab
    change quadV _ (insMat p (b - a) a M) x = _
    rw [quadV_insMat y p (b - a) n a M h (by omega), Nat.add_sub_cancel' h1]

/-! ## The matrix of the certificate -/

/-- Adds the terms `p q_c x_c x_b` for a linear form `∑ q_c x_c`. -/
noncomputable def addLin (b : ℕ) (p : Row) (r : Lin) : List (List Row) → List (List Row) :=
  Lin.rec (motive := fun _ => List (List Row) → List (List Row)) (fun M => M) (fun c q _ ih M => ih (put c b (mul p q) M)) r

noncomputable def addForm (F : Form) : List (List Row) → List (List Row) :=
  Form.rec (motive := fun _ => List (List Row) → List (List Row)) (fun M => M) (fun a b p _ ih M => ih (put a b p M)) F

/-- Adds the derivative of `(1 - y²) C(y, x)`, without the terms with `c_a`. -/
noncomputable def addCert (rows : List Lin) (C : Form) : List (List Row) → List (List Row) :=
  Form.rec (motive := fun _ => List (List Row) → List (List Row)) (fun M => M)
    (fun a b p _ ih M => ih (addLin a p (rowAt rows b) (addLin b p (rowAt rows a) (put a b (dw p) M)))) C

/-- The linear forms that are multiplied by `c_a`. -/
noncomputable def addCtrl (C : Form) : List (List Row) → List (List Row) :=
  Form.rec (motive := fun _ => List (List Row) → List (List Row)) (fun M => M) (fun a b p _ ih M => ih (insMat p a b (insMat p b a M))) C

theorem addLin_spec (y : ℝ) (p : Row) {n b : ℕ} (hb : b < n) : ∀ (r : Lin), Lin.ok n r = true → ∀ M, TriV n M →
    TriV n (addLin b p r M) ∧ ∀ x : ℕ → ℝ, quadV (fun t => ev t y) (addLin b p r M) x = quadV (fun t => ev t y) M x + ev p y * (Lin.val y x r * x b)
  | .nil, _, M, h => ⟨h, fun x => by change _ = _ + _ * (0 * _); simp [addLin]⟩
  | .cons c q r, hr, M, h => by
    obtain ⟨h1, h2⟩ := Lin.ok_cons hr
    obtain ⟨h3, h4⟩ := addLin_spec y p hb r h2 (put c b (mul p q) M) (triV_put _ _ _ _ _ h)
    refine ⟨h3, fun x => (h4 x).trans ?_⟩
    rw [quadV_put y _ h1 hb h, ev_mul, Lin.val]
    ring

theorem addForm_spec (y : ℝ) {n : ℕ} : ∀ (F : Form), Form.ok n F = true → ∀ M, TriV n M →
    TriV n (addForm F M) ∧ ∀ x : ℕ → ℝ, quadV (fun t => ev t y) (addForm F M) x = quadV (fun t => ev t y) M x + Form.val y x F
  | .nil, _, M, h => ⟨h, fun x => by change _ = _ + 0; simp [addForm]⟩
  | .cons a b p F, hF, M, h => by
    obtain ⟨h1, h2, h3⟩ := Form.ok_cons hF
    obtain ⟨h4, h5⟩ := addForm_spec y F h3 (put a b p M) (triV_put _ _ _ _ _ h)
    refine ⟨h4, fun x => (h5 x).trans ?_⟩
    rw [quadV_put y _ h1 h2 h, Form.val]
    ring

/-- The derivative of `(1 - y²) C(y, x)` if `(1 - y²) x_a'` is the linear form number `a`. -/
noncomputable def dval (rows : List Lin) (y : ℝ) (x : ℕ → ℝ) : Form → ℝ
  | .nil => 0
  | .cons a b p C => ev (dw p) y * (x a * x b) + ev p y * (Lin.val y x (rowAt rows a) * x b + Lin.val y x (rowAt rows b) * x a) + dval rows y x C

/-- The part with the free functions. -/
noncomputable def cval (y : ℝ) (x c : ℕ → ℝ) : Form → ℝ
  | .nil => 0
  | .cons a b p C => ev p y * (c a * x b + c b * x a) + cval y x c C

theorem addCert_spec (y : ℝ) {n : ℕ} {rows : List Lin} (hr : rowsOk n rows = true) : ∀ (C : Form), Form.ok n C = true → ∀ M, TriV n M →
    TriV n (addCert rows C M) ∧ ∀ x : ℕ → ℝ, quadV (fun t => ev t y) (addCert rows C M) x = quadV (fun t => ev t y) M x + dval rows y x C
  | .nil, _, M, h => ⟨h, fun x => by change _ = _ + 0; simp [addCert]⟩
  | .cons a b p C, hC, M, h => by
    obtain ⟨h1, h2, h3⟩ := Form.ok_cons hC
    have g1 := triV_put (dw p) n a b M h
    obtain ⟨g2, g3⟩ := addLin_spec y p h2 (rowAt rows a) (ok_rowAt rows a hr) _ g1
    obtain ⟨g4, g5⟩ := addLin_spec y p h1 (rowAt rows b) (ok_rowAt rows b hr) _ g2
    obtain ⟨g6, g7⟩ := addCert_spec y hr C h3 _ g4
    refine ⟨g6, fun x => (g7 x).trans ?_⟩
    rw [g5, g3, quadV_put y _ h1 h2 h, dval]
    ring

/-! ### The full matrix of the linear forms -/

/-- `m` rows of length `n` -/
def Full (n : ℕ) : ℕ → List (List Row) → Prop
  | 0, [] => True
  | m + 1, r :: L => r.length = n ∧ Full n m L
  | _, _ => False

/-- `∑ c_a L_a(x)` -/
noncomputable def bil (y : ℝ) (x : ℕ → ℝ) : List (List Row) → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | r :: L, c => c 0 * linV (fun t => ev t y) r x + bil y x L (tl c)

theorem full_insMat (p : Row) (d n : ℕ) : ∀ (m a : ℕ) (L : List (List Row)), Full n m L → Full n m (insMat p d a L)
  | 0, 0, [], _ => trivial
  | 0, _ + 1, [], _ => trivial
  | 0, _, _ :: _, h => h.elim
  | _ + 1, _, [], h => h.elim
  | _ + 1, 0, r :: _, h => ⟨(length_insRow p d r).trans h.1, h.2⟩
  | m + 1, a + 1, _ :: L, h => ⟨h.1, full_insMat p d n m a L h.2⟩

theorem bil_insMat (y : ℝ) (x : ℕ → ℝ) (p : Row) {d n : ℕ} (hd : d < n) : ∀ (m a : ℕ) (L : List (List Row)), Full n m L → a < m → ∀ c : ℕ → ℝ,
    bil y x (insMat p d a L) c = bil y x L c + ev p y * (c a * x d)
  | 0, _, _, _, h, _ => by simp at h
  | _ + 1, _, [], h, _, _ => h.elim
  | m + 1, 0, r :: L, h, _, c => by
    change c 0 * linV _ (insRow p d r) x + _ = c 0 * linV _ r x + _ + _
    rw [linV_insRow y p d r (by rw [h.1]; exact hd)]
    ring
  | m + 1, a + 1, r :: L, h, ha, c => by
    change _ + bil y x (insMat p d a L) (tl c) = _ + bil y x L (tl c) + _
    rw [bil_insMat y x p hd m a L h.2 (by omega)]
    change _ + (_ + ev p y * (tl c a * _)) = _ + _ + ev p y * (tl c a * _)
    ring

theorem addCtrl_spec (y : ℝ) (x c : ℕ → ℝ) {n : ℕ} : ∀ (C : Form), Form.ok n C = true → ∀ L, Full n n L →
    Full n n (addCtrl C L) ∧ bil y x (addCtrl C L) c = bil y x L c + cval y x c C
  | .nil, _, L, h => ⟨h, by change _ = _ + 0; simp [addCtrl]⟩
  | .cons a b p C, hC, L, h => by
    obtain ⟨h1, h2, h3⟩ := Form.ok_cons hC
    have g1 := full_insMat p b n n a L h
    have g2 := full_insMat p a n n b _ g1
    obtain ⟨g3, g4⟩ := addCtrl_spec y x c C h3 _ g2
    refine ⟨g3, g4.trans ?_⟩
    rw [bil_insMat y x p h1 n b _ g1 h2, bil_insMat y x p h2 n a _ h h1, cval]
    ring

/-! ### Completing the squares -/

noncomputable def mulRowAdd (s : Row) (L : List Row) : List Row → List Row :=
  List.rec (motive := fun _ => List Row → List Row) (fun _ => [])
    (fun u _ ih r => List.casesOn (motive := fun _ => List Row) r [] fun v r => add v (mul s u) :: ih r) L

/-- Subtracts `m L(x)²`. -/
noncomputable def subSq (m : ℕ) (L : List Row) : List (List Row) → List (List Row) :=
  List.rec (motive := fun _ => List (List Row) → List (List Row)) (fun _ => [])
    (fun t L ih M => List.casesOn (motive := fun _ => List (List Row)) M [] fun r M =>
      List.casesOn (motive := fun _ => List Row) r [] (fun v r => add v (mul (scale 0 m t) t) :: mulRowAdd (scale 0 (Nat.mul 2 m) t) L r) :: ih M) L

noncomputable def subAll (ms : List ℕ) : List (List Row) → List (List Row) → List (List Row) :=
  List.rec (motive := fun _ => List (List Row) → List (List Row) → List (List Row)) (fun _ M => M)
    (fun m _ ih L M => List.casesOn (motive := fun _ => List (List Row)) L [] fun r L =>
      ih L (Bool.casesOn (motive := fun _ => List (List Row)) (Nat.beq m 0) (subSq m r M) M)) ms

theorem mulRowAdd_spec (y : ℝ) (s : Row) : ∀ (L r : List Row), L.length = r.length →
    (mulRowAdd s L r).length = r.length ∧ ∀ x : ℕ → ℝ, linV (fun t => ev t y) (mulRowAdd s L r) x =
      linV (fun t => ev t y) r x + ev s y * linV (fun t => ev t y) L x
  | [], [], _ => ⟨rfl, fun x => by change (0 : ℝ) = 0 + _ * 0; ring⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | u :: L, v :: r, h => by
    obtain ⟨h1, h2⟩ := mulRowAdd_spec y s L r (by simpa using h)
    refine ⟨congrArg Nat.succ h1, fun x => ?_⟩
    change ev (add v (mul s u)) y * x 0 + linV _ (mulRowAdd s L r) (tl x) = ev v y * x 0 + linV _ r (tl x) + _ * (ev u y * x 0 + linV _ L (tl x))
    rw [h2, ev_add, ev_mul]
    ring

theorem subSq_spec (y : ℝ) (m : ℕ) : ∀ (n : ℕ) (L : List Row) (M : List (List Row)), L.length = n → TriV n M →
    TriV n (subSq m L M) ∧ ∀ x : ℕ → ℝ, quadV (fun t => ev t y) (subSq m L M) x = quadV (fun t => ev t y) M x - m * linV (fun t => ev t y) L x ^ 2
  | 0, [], [], _, _ => ⟨trivial, fun x => by change (0 : ℝ) = 0 - _ * 0 ^ 2; ring⟩
  | 0, _ :: _, _, h, _ => by simp at h
  | 0, [], _ :: _, _, h => h.elim
  | _ + 1, [], _, h, _ => by simp at h
  | _ + 1, _ :: _, [], _, h => h.elim
  | _ + 1, _ :: _, [] :: _, _, h => by simp [TriV] at h
  | n + 1, t :: L, (v :: r) :: M, h, hM => by
    obtain ⟨h1, h2⟩ := subSq_spec y m n L M (by simpa using h) hM.2
    obtain ⟨h3, h4⟩ := mulRowAdd_spec y (scale 0 (2 * m) t) L r (by have := hM.1; simp at this h; omega)
    refine ⟨⟨(congrArg Nat.succ h3).trans hM.1, h1⟩, fun x => ?_⟩
    change x 0 * (ev (add v (mul (scale 0 m t) t)) y * x 0 + linV _ (mulRowAdd (scale 0 (2 * m) t) L r) (tl x)) + quadV _ (subSq m L M) (tl x) =
      x 0 * (ev v y * x 0 + linV _ r (tl x)) + quadV _ M (tl x) - m * (ev t y * x 0 + linV _ L (tl x)) ^ 2
    rw [h2, h4, ev_add, ev_mul, ev_scale, ev_scale]
    push_cast
    ring

/-- `∑ m_a L_a(x)²` -/
noncomputable def sqs (y : ℝ) (x : ℕ → ℝ) : List ℕ → List (List Row) → ℝ
  | m :: ms, r :: L => m * linV (fun t => ev t y) r x ^ 2 + sqs y x ms L
  | _, _ => 0

theorem subAll_spec (y : ℝ) {n : ℕ} : ∀ (m : ℕ) (ms : List ℕ) (L : List (List Row)), ms.length = m → Full n m L → ∀ M, TriV n M →
    TriV n (subAll ms L M) ∧ ∀ x : ℕ → ℝ, quadV (fun t => ev t y) (subAll ms L M) x = quadV (fun t => ev t y) M x - sqs y x ms L
  | 0, [], [], _, _, M, hM => ⟨hM, fun x => by change _ = _ - (0 : ℝ); simp [subAll]⟩
  | 0, _ :: _, _, h, _, _, _ => by simp at h
  | 0, _, _ :: _, _, h, _, _ => h.elim
  | _ + 1, [], _, h, _, _, _ => by simp at h
  | _ + 1, _ :: _, [], _, h, _, _ => h.elim
  | m + 1, k :: ms, r :: L, h, hL, M, hM => by
    obtain ⟨g1, g2⟩ := subSq_spec y k n r M hL.1 hM
    have key : TriV n (Bool.casesOn (motive := fun _ => List (List Row)) (Nat.beq k 0) (subSq k r M) M) ∧ ∀ x : ℕ → ℝ,
        quadV (fun t => ev t y) (Bool.casesOn (motive := fun _ => List (List Row)) (Nat.beq k 0) (subSq k r M) M) x =
          quadV (fun t => ev t y) M x - k * linV (fun t => ev t y) r x ^ 2 := by
      cases hk : Nat.beq k 0 with
      | false => exact ⟨g1, g2⟩
      | true =>
        have hk' : k = 0 := Nat.eq_of_beq_eq_true hk
        exact ⟨hM, fun x => by subst hk'; simp⟩
    obtain ⟨g3, g4⟩ := subAll_spec y m ms L (by simpa using h) hL.2 _ key.1
    refine ⟨g3, fun x => (g4 x).trans ?_⟩
    rw [key.2, sqs]
    ring

/-- `∑ (M / (4 m_a)) c_a²` -/
noncomputable def ctl (mult : ℕ) : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | m :: ms, c => mult / (4 * m) * c 0 ^ 2 + ctl mult ms (tl c)

/-- The function number `a` is zero if `m_a = 0`. -/
def Free : List ℕ → (ℕ → ℝ) → Prop
  | [], _ => True
  | m :: ms, c => (m = 0 → c 0 = 0) ∧ Free ms (tl c)

theorem squares_nonneg (y : ℝ) (x : ℕ → ℝ) {mult : ℕ} (hmult : 0 < mult) {n : ℕ} : ∀ (m : ℕ) (ms : List ℕ) (L : List (List Row)), ms.length = m → Full n m L →
    ∀ c : ℕ → ℝ, Free ms c → 0 ≤ ctl mult ms c + bil y x L c + sqs y x ms L / mult
  | 0, [], [], _, _, _, _ => by simp [ctl, bil, sqs]
  | 0, _ :: _, _, h, _, _, _ => by simp at h
  | 0, _, _ :: _, _, h, _, _ => h.elim
  | _ + 1, [], _, h, _, _, _ => by simp at h
  | _ + 1, _ :: _, [], _, h, _, _ => h.elim
  | m + 1, k :: ms, r :: L, h, hL, c, hc => by
    have ih := squares_nonneg y x hmult m ms L (by simpa using h) hL.2 (tl c) hc.2
    rw [ctl, bil, sqs]
    set l := linV (fun t => ev t y) r x
    have hm : (0 : ℝ) < mult := by exact_mod_cast hmult
    have h1 : 0 ≤ (mult : ℝ) / (4 * k) * c 0 ^ 2 + c 0 * l + k * l ^ 2 / mult := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · rw [hc.1 hk, hk]; simp
      · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
        have e : (mult : ℝ) / (4 * k) * c 0 ^ 2 + c 0 * l + k * l ^ 2 / mult = (mult * c 0 + 2 * k * l) ^ 2 / (4 * k * mult) := by
          field_simp; ring
        rw [e]; positivity
    have e2 : (k * l ^ 2 + sqs y x ms L) / (mult : ℝ) = k * l ^ 2 / mult + sqs y x ms L / mult := add_div _ _ _
    rw [e2]
    linarith

/-! ## Start, scaling, and complete evaluation -/

noncomputable def zeroRow (n : ℕ) : List Row := Nat.rec (motive := fun _ => List Row) [] (fun _ ih => nil :: ih) n
noncomputable def zeroTri (n : ℕ) : List (List Row) := Nat.rec (motive := fun _ => List (List Row)) [] (fun n ih => zeroRow (Nat.succ n) :: ih) n
noncomputable def zeroFull (n m : ℕ) : List (List Row) := Nat.rec (motive := fun _ => List (List Row)) [] (fun _ ih => zeroRow n :: ih) m

theorem length_zeroRow : ∀ n, (zeroRow n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (length_zeroRow n)

theorem linV_zeroRow (y : ℝ) : ∀ (n : ℕ) (x : ℕ → ℝ), linV (fun t => ev t y) (zeroRow n) x = 0
  | 0, _ => rfl
  | n + 1, x => by
    change (0 : ℝ) * x 0 + linV _ (zeroRow n) (tl x) = 0
    rw [linV_zeroRow y n]; ring

theorem triV_zeroTri : ∀ n, TriV n (zeroTri n)
  | 0 => trivial
  | n + 1 => ⟨length_zeroRow (n + 1), triV_zeroTri n⟩

theorem quadV_zeroTri (y : ℝ) : ∀ (n : ℕ) (x : ℕ → ℝ), quadV (fun t => ev t y) (zeroTri n) x = 0
  | 0, _ => rfl
  | n + 1, x => by
    change x 0 * linV _ (zeroRow (n + 1)) x + quadV _ (zeroTri n) (tl x) = 0
    rw [linV_zeroRow, quadV_zeroTri y n]; ring

theorem full_zeroFull (n : ℕ) : ∀ m, Full n m (zeroFull n m)
  | 0 => trivial
  | m + 1 => ⟨length_zeroRow n, full_zeroFull n m⟩

theorem bil_zeroFull (y : ℝ) (x : ℕ → ℝ) (n : ℕ) : ∀ (m : ℕ) (c : ℕ → ℝ), bil y x (zeroFull n m) c = 0
  | 0, _ => rfl
  | m + 1, c => by
    change c 0 * linV _ (zeroRow n) x + bil y x (zeroFull n m) (tl c) = 0
    rw [linV_zeroRow, bil_zeroFull y x n m]; ring

noncomputable def mapRow (k : ℕ) (r : List Row) : List Row := List.rec (motive := fun _ => List Row) [] (fun t _ ih => scale k 0 t :: ih) r
noncomputable def mapMat (k : ℕ) (M : List (List Row)) : List (List Row) :=
  List.rec (motive := fun _ => List (List Row)) [] (fun r _ ih => mapRow k r :: ih) M

theorem mapRow_spec (y : ℝ) (k : ℕ) : ∀ r : List Row, (mapRow k r).length = r.length ∧ ∀ x : ℕ → ℝ,
    linV (fun t => ev t y) (mapRow k r) x = k * linV (fun t => ev t y) r x
  | [] => ⟨rfl, fun x => by change (0 : ℝ) = _ * 0; ring⟩
  | t :: r => by
    obtain ⟨h1, h2⟩ := mapRow_spec y k r
    refine ⟨congrArg Nat.succ h1, fun x => ?_⟩
    change ev (scale k 0 t) y * x 0 + linV _ (mapRow k r) (tl x) = _ * (ev t y * x 0 + linV _ r (tl x))
    rw [h2, ev_scale]; push_cast; ring

theorem mapMat_spec (y : ℝ) (k : ℕ) : ∀ (n : ℕ) (M : List (List Row)), TriV n M → TriV n (mapMat k M) ∧ ∀ x : ℕ → ℝ,
    quadV (fun t => ev t y) (mapMat k M) x = k * quadV (fun t => ev t y) M x
  | 0, [], _ => ⟨trivial, fun x => by change (0 : ℝ) = _ * 0; ring⟩
  | 0, _ :: _, h => h.elim
  | _ + 1, [], h => h.elim
  | n + 1, r :: M, h => by
    obtain ⟨h1, h2⟩ := mapMat_spec y k n M h.2
    obtain ⟨h3, h4⟩ := mapRow_spec y k r
    refine ⟨⟨h3.trans h.1, h1⟩, fun x => ?_⟩
    change x 0 * linV _ (mapRow k r) x + quadV _ (mapMat k M) (tl x) = _ * (x 0 * linV _ r x + quadV _ M (tl x))
    rw [h2, h4]; ring

/-- Computes a number and hands it on. -/
noncomputable def natK (t : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (k 0) (fun n _ => k (Nat.succ n)) t

theorem natK_eq (t : ℕ) (k : ℕ → Bool) : natK t k = k t := by cases t <;> rfl

/-- The coefficients without common parts, all computed. -/
noncomputable def rowK (r : Row) : (Row → Bool) → Bool :=
  Row.rec (motive := fun _ => (Row → Bool) → Bool) (fun k => k nil)
    (fun p n _ ih k => natK p fun p => natK n fun n => natK (Nat.sub p n) fun p' => natK (Nat.sub n p) fun n' => ih fun r => k (cons p' n' r)) r

theorem rowK_eq : ∀ (r : Row) (k : Row → Bool), rowK r k = k (norm r)
  | nil, _ => rfl
  | cons p n r, k => by
    change natK p (fun p => natK n fun n => natK (Nat.sub p n) fun p' => natK (Nat.sub n p) fun n' => rowK r fun r => k (cons p' n' r)) = _
    rw [natK_eq, natK_eq, natK_eq, natK_eq, rowK_eq r]
    rfl

noncomputable def insRowK (p : Row) (i : ℕ) : List Row → (List Row → Bool) → Bool :=
  Nat.rec (motive := fun _ => List Row → (List Row → Bool) → Bool)
    (fun r k => List.casesOn (motive := fun _ => Bool) r (k []) fun t r => rowK (add t p) fun t => k (t :: r))
    (fun _ ih r k => List.casesOn (motive := fun _ => Bool) r (k []) fun t r => ih r fun r => k (t :: r)) i

noncomputable def insMatK (p : Row) (d a : ℕ) : List (List Row) → (List (List Row) → Bool) → Bool :=
  Nat.rec (motive := fun _ => List (List Row) → (List (List Row) → Bool) → Bool)
    (fun M k => List.casesOn (motive := fun _ => Bool) M (k []) fun r M => insRowK p d r fun r => k (r :: M))
    (fun _ ih M k => List.casesOn (motive := fun _ => Bool) M (k []) fun r M => ih M fun M => k (r :: M)) a

noncomputable def putK (a b : ℕ) (p : Row) (M : List (List Row)) (k : List (List Row) → Bool) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) (Nat.ble a b) (insMatK p (Nat.sub a b) b M k) (insMatK p (Nat.sub b a) a M k)

noncomputable def addLinK (b : ℕ) (p : Row) (r : Lin) : List (List Row) → (List (List Row) → Bool) → Bool :=
  Lin.rec (motive := fun _ => List (List Row) → (List (List Row) → Bool) → Bool) (fun M k => k M) (fun c q _ ih M k => putK c b (mul p q) M fun M => ih M k) r

noncomputable def addFormK (F : Form) : List (List Row) → (List (List Row) → Bool) → Bool :=
  Form.rec (motive := fun _ => List (List Row) → (List (List Row) → Bool) → Bool) (fun M k => k M) (fun a b p _ ih M k => putK a b p M fun M => ih M k) F

noncomputable def addCertK (rows : List Lin) (C : Form) : List (List Row) → (List (List Row) → Bool) → Bool :=
  Form.rec (motive := fun _ => List (List Row) → (List (List Row) → Bool) → Bool) (fun M k => k M)
    (fun a b p _ ih M k => putK a b (dw p) M fun M => addLinK b p (rowAt rows a) M fun M => addLinK a p (rowAt rows b) M fun M => ih M k) C

noncomputable def addCtrlK (C : Form) : List (List Row) → (List (List Row) → Bool) → Bool :=
  Form.rec (motive := fun _ => List (List Row) → (List (List Row) → Bool) → Bool) (fun M k => k M)
    (fun a b p _ ih M k => insMatK p b a M fun M => insMatK p a b M fun M => ih M k) C

noncomputable def rowsK (r : List Row) : (List Row → Bool) → Bool :=
  List.rec (motive := fun _ => (List Row → Bool) → Bool) (fun k => k []) (fun t _ ih k => rowK t fun t => ih fun r => k (t :: r)) r

noncomputable def matK (M : List (List Row)) : (List (List Row) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (List Row) → Bool) → Bool) (fun k => k []) (fun r _ ih k => rowsK r fun r => ih fun M => k (r :: M)) M

/-! The functions with a last argument hand on the matrices from above. -/

theorem insRowK_eq (p : Row) : ∀ (i : ℕ) (r : List Row) (k : List Row → Bool), insRowK p i r k = k (insRow p i r)
  | 0, [], _ => rfl
  | 0, t :: r, k => rowK_eq (add t p) _
  | _ + 1, [], _ => rfl
  | i + 1, t :: r, k => insRowK_eq p i r _

theorem insMatK_eq (p : Row) (d : ℕ) : ∀ (a : ℕ) (M : List (List Row)) (k : List (List Row) → Bool), insMatK p d a M k = k (insMat p d a M)
  | 0, [], _ => rfl
  | 0, r :: M, k => insRowK_eq p d r _
  | _ + 1, [], _ => rfl
  | a + 1, r :: M, k => insMatK_eq p d a M _

theorem putK_eq (a b : ℕ) (p : Row) (M : List (List Row)) (k : List (List Row) → Bool) : putK a b p M k = k (put a b p M) := by
  unfold putK put
  cases Nat.ble a b with
  | false => exact insMatK_eq _ _ _ _ _
  | true => exact insMatK_eq _ _ _ _ _

theorem addLinK_eq (b : ℕ) (p : Row) : ∀ (r : Lin) (M : List (List Row)) (k : List (List Row) → Bool), addLinK b p r M k = k (addLin b p r M)
  | .nil, _, _ => rfl
  | .cons c q r, M, k => by
    change putK c b (mul p q) M (fun M => addLinK b p r M k) = _
    rw [putK_eq, addLinK_eq b p r]
    rfl

theorem addFormK_eq : ∀ (F : Form) (M : List (List Row)) (k : List (List Row) → Bool), addFormK F M k = k (addForm F M)
  | .nil, _, _ => rfl
  | .cons a b p F, M, k => by
    change putK a b p M (fun M => addFormK F M k) = _
    rw [putK_eq, addFormK_eq F]
    rfl

theorem addCertK_eq (rows : List Lin) : ∀ (C : Form) (M : List (List Row)) (k : List (List Row) → Bool), addCertK rows C M k = k (addCert rows C M)
  | .nil, _, _ => rfl
  | .cons a b p C, M, k => by
    change putK a b (dw p) M (fun M => addLinK b p (rowAt rows a) M fun M => addLinK a p (rowAt rows b) M fun M => addCertK rows C M k) = _
    rw [putK_eq, addLinK_eq, addLinK_eq, addCertK_eq rows C]
    rfl

theorem addCtrlK_eq : ∀ (C : Form) (M : List (List Row)) (k : List (List Row) → Bool), addCtrlK C M k = k (addCtrl C M)
  | .nil, _, _ => rfl
  | .cons a b p C, M, k => by
    change insMatK p b a M (fun M => insMatK p a b M fun M => addCtrlK C M k) = _
    rw [insMatK_eq, insMatK_eq, addCtrlK_eq C]
    rfl

theorem rowsK_eq : ∀ (r : List Row) (k : List Row → Bool), rowsK r k = k (r.map norm)
  | [], _ => rfl
  | t :: r, k => by
    change rowK t (fun t => rowsK r fun r => k (t :: r)) = _
    rw [rowK_eq, rowsK_eq r]
    rfl

theorem matK_eq : ∀ (M : List (List Row)) (k : List (List Row) → Bool), matK M k = k (M.map (List.map norm))
  | [], _ => rfl
  | r :: M, k => by
    change rowsK r (fun r => matK M fun M => k (r :: M)) = _
    rw [rowsK_eq, matK_eq M]
    rfl

theorem linV_map_norm (y : ℝ) : ∀ (r : List Row) (x : ℕ → ℝ), linV (fun t => ev t y) (r.map norm) x = linV (fun t => ev t y) r x
  | [], _ => rfl
  | t :: r, x => by rw [List.map_cons, linV, linV, linV_map_norm y r, ev_norm]

theorem quadV_map_norm (y : ℝ) : ∀ (M : List (List Row)) (x : ℕ → ℝ), quadV (fun t => ev t y) (M.map (List.map norm)) x = quadV (fun t => ev t y) M x
  | [], _ => rfl
  | r :: M, x => by rw [List.map_cons, quadV, quadV, quadV_map_norm y M, linV_map_norm]

/-! ## The check -/

/-- The whole computation. `n` variables; `rows`: the equations; `F`: the form; `C`: the certificate; `K_a = mult / (4 m_a)` for `ms = [m₀, m₁, ...]`, where
`m_a = 0` says that `c_a = 0`; `G`, `e`, `hs`, `sg` as in `test`. -/
noncomputable def check (n G e mult : ℕ) (hs : List ℕ) (sg : List Bool) (ms : List ℕ) (rows : List Lin) (F C : Form) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) (Nat.ble 1 G) false <|
  Bool.casesOn (motive := fun _ => Bool) (Nat.ble 1 mult) false <|
  Bool.casesOn (motive := fun _ => Bool) (Nat.beq (List.length ms) n) false <|
  Bool.casesOn (motive := fun _ => Bool) (rowsOk n rows) false <|
  Bool.casesOn (motive := fun _ => Bool) (Form.ok n F) false <|
  Bool.casesOn (motive := fun _ => Bool) (Form.ok n C) false <|
  addFormK F (zeroTri n) fun M => addCertK rows C M fun M => addCtrlK C (zeroFull n n) fun L => matK (subAll ms L (mapMat mult M)) fun M => test n G e hs sg M

/-- At every point the integrand and the derivative of the certificate together are nonnegative. -/
theorem nonneg_of_check {n G e mult : ℕ} {hs : List ℕ} {sg : List Bool} {ms : List ℕ} {rows : List Lin} {F C : Form}
    (h : check n G e mult hs sg ms rows F C = true) {y : ℝ} (hy0 : y ≠ 0) (hy : |y| ≤ 1) (x c : ℕ → ℝ) (hc : Free ms c) :
    0 ≤ Form.val y x F + ctl mult ms c + (dval rows y x C + cval y x c C) := by
  obtain ⟨h1, h⟩ := and_of_cases h
  obtain ⟨h2, h⟩ := and_of_cases h
  obtain ⟨h3, h⟩ := and_of_cases h
  obtain ⟨h4, h⟩ := and_of_cases h
  obtain ⟨h5, h⟩ := and_of_cases h
  obtain ⟨h6, h⟩ := and_of_cases h
  have hG : 0 < G := Nat.le_of_ble_eq_true h1
  have hm : 0 < mult := Nat.le_of_ble_eq_true h2
  have hl : ms.length = n := Nat.eq_of_beq_eq_true h3
  rw [addFormK_eq, addCertK_eq, addCtrlK_eq, matK_eq] at h
  have key := quadV_nonneg_of_test hG h hy0 hy x
  obtain ⟨a1, a2⟩ := addForm_spec y F h5 _ (triV_zeroTri n)
  obtain ⟨b1, b2⟩ := addCert_spec y h4 C h6 _ a1
  obtain ⟨c1, c2⟩ := addCtrl_spec y x c C h6 _ (full_zeroFull n n)
  obtain ⟨d1, d2⟩ := mapMat_spec y mult n _ b1
  obtain ⟨-, e2⟩ := subAll_spec y n ms _ hl c1 _ d1
  rw [quadV_map_norm, e2, d2, b2, a2, quadV_zeroTri] at key
  have sq := squares_nonneg y x hm n ms _ hl c1 c hc
  rw [c2, bil_zeroFull] at sq
  have hm' : (0 : ℝ) < mult := by exact_mod_cast hm
  set S := sqs y x ms (addCtrl C (zeroFull n n))
  have key2 : S / mult ≤ Form.val y x F + dval rows y x C := by
    rw [div_le_iff₀ hm']
    linarith
  linarith

/-! ## The integral inequality -/

theorem continuousOn_lin {s : Set ℝ} {x : ℕ → ℝ → ℝ} (hx : ∀ a, ContinuousOn (x a) s) : ∀ r : Lin, ContinuousOn (fun y => Lin.val y (fun a => x a y) r) s
  | .nil => continuousOn_const
  | .cons c q r => ((continuous_ev q).continuousOn.mul (hx c)).add (continuousOn_lin hx r)

theorem continuousOn_form {s : Set ℝ} {x : ℕ → ℝ → ℝ} (hx : ∀ a, ContinuousOn (x a) s) : ∀ F : Form, ContinuousOn (fun y => Form.val y (fun a => x a y) F) s
  | .nil => continuousOn_const
  | .cons a b p F => ((continuous_ev p).continuousOn.mul ((hx a).mul (hx b))).add (continuousOn_form hx F)

theorem continuousOn_dval {s : Set ℝ} {x : ℕ → ℝ → ℝ} (hx : ∀ a, ContinuousOn (x a) s) (rows : List Lin) :
    ∀ C : Form, ContinuousOn (fun y => dval rows y (fun a => x a y) C) s
  | .nil => continuousOn_const
  | .cons a b p C => (((continuous_ev (dw p)).continuousOn.mul ((hx a).mul (hx b))).add ((continuous_ev p).continuousOn.mul
      (((continuousOn_lin hx _).mul (hx b)).add ((continuousOn_lin hx _).mul (hx a))))).add (continuousOn_dval hx rows C)

theorem continuousOn_cval {s : Set ℝ} {x c : ℕ → ℝ → ℝ} (hx : ∀ a, ContinuousOn (x a) s) (hc : ∀ a, ContinuousOn (c a) s) :
    ∀ C : Form, ContinuousOn (fun y => cval y (fun a => x a y) (fun a => c a y) C) s
  | .nil => continuousOn_const
  | .cons a b p C => ((continuous_ev p).continuousOn.mul (((hc a).mul (hx b)).add ((hc b).mul (hx a)))).add (continuousOn_cval hx hc C)

theorem continuousOn_ctl {s : Set ℝ} (mult : ℕ) : ∀ (ms : List ℕ) {c : ℕ → ℝ → ℝ}, (∀ a, ContinuousOn (c a) s) →
    ContinuousOn (fun y => ctl mult ms (fun a => c a y)) s
  | [], _, _ => continuousOn_const
  | _ :: ms, _, hc => (continuousOn_const.mul ((hc 0).pow 2)).add (continuousOn_ctl mult ms fun a => hc (a + 1))

theorem hasDerivAt_cert {rows : List Lin} {x c : ℕ → ℝ → ℝ} {y : ℝ} (hy : 1 - y ^ 2 ≠ 0)
    (hd : ∀ a, HasDerivAt (x a) ((Lin.val y (fun b => x b y) (rowAt rows a) + c a y) / (1 - y ^ 2)) y) : ∀ C : Form,
    HasDerivAt (fun t => (1 - t ^ 2) * Form.val t (fun a => x a t) C) (dval rows y (fun a => x a y) C + cval y (fun a => x a y) (fun a => c a y) C) y
  | .nil => by
    have h := hasDerivAt_const y (0 : ℝ)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · change _ * (0 : ℝ) = 0; ring
    · change (0 : ℝ) = 0 + 0; ring
  | .cons a b p C => by
    have h1 := hasDerivAt_cert hy hd C
    have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * y)) y := by
      have := (hasDerivAt_pow 2 y).const_sub 1
      simpa using this
    have h3 := (h2.mul ((hasDerivAt_ev y p).mul ((hd a).mul (hd b)))).add h1
    refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · change (1 - t ^ 2) * (ev p t * (x a t * x b t) + Form.val t (fun a => x a t) C) = (1 - t ^ 2) * (ev p t * (x a t * x b t)) + _
      ring
    · rw [dval, cval, ev_dw]
      simp only [Pi.mul_apply]
      field_simp
      ring

/-- **A successful check proves the integral inequality.** -/
theorem integral_nonneg_of_check {n G e mult : ℕ} {hs : List ℕ} {sg : List Bool} {ms : List ℕ} {rows : List Lin} {F C : Form}
    (h : check n G e mult hs sg ms rows F C = true) {x c : ℕ → ℝ → ℝ} (hx : ∀ a, ContinuousOn (x a) (Icc (-1) 1)) (hc : ∀ a, ContinuousOn (c a) (Icc (-1) 1))
    (hfree : ∀ y, Free ms fun a => c a y)
    (hd : ∀ a, ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt (x a) ((Lin.val y (fun b => x b y) (rowAt rows a) + c a y) / (1 - y ^ 2)) y) :
    0 ≤ ∫ y in (-1 : ℝ)..1, (Form.val y (fun a => x a y) F + ctl mult ms fun a => c a y) := by
  have huIcc : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  have i1 : IntervalIntegrable (fun y => Form.val y (fun a => x a y) F + ctl mult ms fun a => c a y) volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by rw [huIcc]; exact (continuousOn_form hx F).add (continuousOn_ctl mult ms hc))
  have i2 : IntervalIntegrable (fun y => dval rows y (fun a => x a y) C + cval y (fun a => x a y) (fun a => c a y) C) volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by rw [huIcc]; exact (continuousOn_dval hx rows C).add (continuousOn_cval hx hc C))
  have h0 : ∫ y in (-1 : ℝ)..1, (dval rows y (fun a => x a y) C + cval y (fun a => x a y) (fun a => c a y) C) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => (1 - t ^ 2) * Form.val t (fun a => x a t) C) (by norm_num)
      ((by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2).continuousOn.mul (continuousOn_form hx C)) (fun y hy => ?_) i2]
    · norm_num
    · refine hasDerivAt_cert ?_ (fun a => hd a y hy) C
      have h1 : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
      linarith
  have e : ∫ y in (-1 : ℝ)..1, (Form.val y (fun a => x a y) F + ctl mult ms fun a => c a y) =
      ∫ y in (-1 : ℝ)..1, ((Form.val y (fun a => x a y) F + ctl mult ms fun a => c a y) +
        (dval rows y (fun a => x a y) C + cval y (fun a => x a y) (fun a => c a y) C)) := by
    rw [intervalIntegral.integral_add i1 i2, h0, add_zero]
  rw [e]
  refine intervalIntegral.integral_nonneg_of_ae_restrict (by norm_num) ?_
  have hne : ∀ᵐ y : ℝ ∂volume.restrict (Icc (-1) 1), y ≠ 0 :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with y hy0 hy
  exact nonneg_of_check h hy0 (abs_le.2 hy) _ _ (hfree y)

end ShearStability.Cert
