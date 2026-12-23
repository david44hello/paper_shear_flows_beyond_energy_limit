-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Cert.Problem
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Certificates for integral inequalities on a radius

Functions `x₀, x₁, ...` on `[0, 1]` that vanish at `0` satisfy `(1 - r²) r x_a' = ∑ q_ac(r) x_c + b_a c_a` with `b_a = 1` or `b_a = r`. The claim is
`0 ≤ ∫ D` for a function `D` with `r D = F(r, x) + ∑ K_a c_a²`. A certificate is a form `C`: the derivative of `(1 - r²) C(r, x)` has the integral zero.
The test is the one of `Problem.lean`, without parity.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert

open Row

/-! ## The test without parity -/

/-- All coefficient lists have at most `e + 1` entries. -/
noncomputable def shortRow (e : ℕ) (r : List Row) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun t _ ih => Bool.casesOn (motive := fun _ => Bool) (Nat.ble (len t) (Nat.succ e)) false ih) r
noncomputable def shortMat (e : ℕ) (M : List (List Row)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun r _ ih => Bool.casesOn (motive := fun _ => Bool) (shortRow e r) false ih) M

theorem linV_scaleRow_short {G e : ℕ} (y : ℝ) : ∀ (r : List Row), shortRow e r = true → ∀ x : ℕ → ℝ,
    linV (fun t => ev t (G * y)) (scaleRow G e r) x = G ^ e * linV (fun t => ev t y) r x
  | [], _, _ => by change (0 : ℝ) = _ * 0; ring
  | t :: r, h, x => by
    obtain ⟨h1, h2⟩ := and_of_cases h
    change ev (scaleTo G t e) (G * y) * x 0 + linV _ (scaleRow G e r) (tl x) = _
    rw [ev_scaleTo G y t e (Nat.le_of_ble_eq_true h1), linV_scaleRow_short y r h2, linV]
    ring

theorem quadV_scaleMat_short {G e : ℕ} (y : ℝ) : ∀ (M : List (List Row)), shortMat e M = true → ∀ x : ℕ → ℝ,
    quadV (fun t => ev t (G * y)) (scaleMat G e M) x = G ^ e * quadV (fun t => ev t y) M x
  | [], _, _ => by change (0 : ℝ) = _ * 0; ring
  | r :: M, h, x => by
    obtain ⟨h1, h2⟩ := and_of_cases h
    change x 0 * linV _ (scaleRow G e r) x + quadV _ (scaleMat G e M) (tl x) = _
    rw [linV_scaleRow_short y r h1, quadV_scaleMat_short y M h2, quadV]
    ring

noncomputable def testR (n G e : ℕ) (hs : List ℕ) (M : List (List Row)) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) (shortMat e M) false (pieces n G (scaleMat G e M) hs 0)

theorem quadV_nonneg_of_testR {n G e : ℕ} (hG : 0 < G) {hs : List ℕ} {M : List (List Row)} (hM : TriV n M) (h : testR n G e hs M = true)
    {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) (x : ℕ → ℝ) : 0 ≤ quadV (fun t => ev t y) M x := by
  obtain ⟨h2, h3⟩ := and_of_cases h
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  have h4 := quadV_nonneg_of_pieces (triV_scaleMat G e n M hM) hs 0 h3 (G * y) (by push_cast; positivity) (by nlinarith) x
  rw [quadV_scaleMat_short y M h2] at h4
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h4

theorem triV_map_norm : ∀ (n : ℕ) (M : List (List Row)), TriV n M → TriV n (M.map (List.map norm))
  | 0, [], _ => trivial
  | 0, _ :: _, h => h.elim
  | _ + 1, [], h => h.elim
  | n + 1, r :: M, h => ⟨(List.length_map _).trans h.1, triV_map_norm n M h.2⟩

/-! ## The derivative of the certificate -/

/-- `y ((1 - y²) p' - 2 y p)` -/
noncomputable def dwr (p : Row) : Row := cons 0 0 (dw p)

theorem ev_dwr (y : ℝ) (p : Row) : ev (dwr p) y = y * ((1 - y ^ 2) * ev (deriv p) y - 2 * y * ev p y) := by
  rw [dwr, ev_cons, ev_dw]; push_cast; ring

noncomputable def addCertRK (rows : List Lin) (C : Form) : List (List Row) → (List (List Row) → Bool) → Bool :=
  Form.rec (motive := fun _ => List (List Row) → (List (List Row) → Bool) → Bool) (fun M k => k M)
    (fun a b p _ ih M k => putK a b (dwr p) M fun M => addLinK b p (rowAt rows a) M fun M => addLinK a p (rowAt rows b) M fun M => ih M k) C

/-- `y` times the derivative of `(1 - y²) C(y, x)` if `(1 - y²) y x_a' = e_a`. -/
noncomputable def dcert (y : ℝ) (x e : ℕ → ℝ) : Form → ℝ
  | .nil => 0
  | .cons a b p C => ev (dwr p) y * (x a * x b) + ev p y * (e a * x b + e b * x a) + dcert y x e C

theorem dcert_add (y : ℝ) (x e c : ℕ → ℝ) : ∀ C : Form, dcert y x (fun a => e a + c a) C = dcert y x e C + cval y x c C
  | .nil => by change (0 : ℝ) = 0 + 0; ring
  | .cons a b p C => by rw [dcert, dcert, cval, dcert_add y x e c C]; ring

theorem dcert_combination (y : ℝ) (x e e' : ℕ → ℝ) (s t : ℝ) (hst : s + t = 1) : ∀ C : Form,
    dcert y x (fun a => s * e a + t * e' a) C = s * dcert y x e C + t * dcert y x e' C
  | .nil => by change (0 : ℝ) = s * 0 + t * 0; ring
  | .cons a b p C => by
    rw [dcert, dcert, dcert, dcert_combination y x e e' s t hst C]
    linear_combination (-(ev (dwr p) y * (x a * x b))) * hst

theorem dcert_congr {y : ℝ} {x e e' : ℕ → ℝ} (h : ∀ a, e a = e' a) (C : Form) : dcert y x e C = dcert y x e' C := by rw [funext h]

theorem addCertRK_spec (y : ℝ) {n : ℕ} {rows : List Lin} (hr : rowsOk n rows = true) : ∀ (C : Form), Form.ok n C = true → ∀ M, TriV n M →
    ∃ M', (∀ k, addCertRK rows C M k = k M') ∧ TriV n M' ∧
      ∀ x : ℕ → ℝ, quadV (fun t => ev t y) M' x = quadV (fun t => ev t y) M x + dcert y x (fun a => Lin.val y x (rowAt rows a)) C
  | .nil, _, M, h => ⟨M, fun _ => rfl, h, fun x => by change _ = _ + 0; simp⟩
  | .cons a b p C, hC, M, h => by
    obtain ⟨h1, h2, h3⟩ := Form.ok_cons hC
    have g1 := triV_put (dwr p) n a b M h
    obtain ⟨g2, g3⟩ := addLin_spec y p h2 (rowAt rows a) (ok_rowAt rows a hr) _ g1
    obtain ⟨g4, g5⟩ := addLin_spec y p h1 (rowAt rows b) (ok_rowAt rows b hr) _ g2
    obtain ⟨M', g6, g7, g8⟩ := addCertRK_spec y hr C h3 _ g4
    refine ⟨M', fun k => ?_, g7, fun x => (g8 x).trans ?_⟩
    · change putK a b (dwr p) M (fun M => addLinK b p (rowAt rows a) M fun M => addLinK a p (rowAt rows b) M fun M => addCertRK rows C M k) = _
      rw [putK_eq, addLinK_eq, addLinK_eq, g6]
    · rw [g5, g3, quadV_put y _ h1 h2 h, dcert]
      ring

/-! ## Controls with the factor `y` -/

noncomputable def bumpRow (r : List Row) : List Row := List.rec (motive := fun _ => List Row) [] (fun t _ ih => cons 0 0 t :: ih) r

/-- Multiplies the rows with the mark `true` by `y`. -/
noncomputable def bump (fl : List Bool) : List (List Row) → List (List Row) :=
  List.rec (motive := fun _ => List (List Row) → List (List Row)) (fun L => L)
    (fun b _ ih L => List.casesOn (motive := fun _ => List (List Row)) L [] fun r L =>
      Bool.casesOn (motive := fun _ => List Row) b r (bumpRow r) :: ih L) fl

/-- The factor of the control number `a`. -/
noncomputable def fac (fl : List Bool) (y : ℝ) : ℕ → ℝ :=
  List.rec (motive := fun _ => ℕ → ℝ) (fun _ => 1) (fun b _ ih a => Nat.casesOn (motive := fun _ => ℝ) a (bif b then y else 1) fun a => ih a) fl

theorem bumpRow_spec (y : ℝ) : ∀ r : List Row, (bumpRow r).length = r.length ∧ ∀ x : ℕ → ℝ, linV (fun t => ev t y) (bumpRow r) x = y * linV (fun t => ev t y) r x
  | [] => ⟨rfl, fun x => by change (0 : ℝ) = y * 0; ring⟩
  | t :: r => by
    obtain ⟨h1, h2⟩ := bumpRow_spec y r
    refine ⟨congrArg Nat.succ h1, fun x => ?_⟩
    change ev (cons 0 0 t) y * x 0 + linV _ (bumpRow r) (tl x) = _
    rw [h2, ev_cons, linV]; push_cast; ring

theorem bump_spec (y : ℝ) (x : ℕ → ℝ) {n : ℕ} : ∀ (fl : List Bool) (m : ℕ) (L : List (List Row)), Full n m L →
    Full n m (bump fl L) ∧ ∀ c : ℕ → ℝ, bil y x (bump fl L) c = bil y x L (fun a => fac fl y a * c a)
  | [], m, L, h => ⟨h, fun c => by
      change bil y x L c = bil y x L (fun a => 1 * c a)
      simp only [one_mul]⟩
  | b :: fl, 0, [], _ => ⟨trivial, fun c => rfl⟩
  | b :: fl, 0, _ :: _, h => h.elim
  | b :: fl, m + 1, [], h => h.elim
  | b :: fl, m + 1, r :: L, h => by
    obtain ⟨h1, h2⟩ := bump_spec y x fl m L h.2
    cases b with
    | false =>
      refine ⟨⟨h.1, h1⟩, fun c => ?_⟩
      change c 0 * linV _ r x + bil y x (bump fl L) (tl c) = 1 * c 0 * linV _ r x + bil y x L _
      rw [h2, one_mul]; rfl
    | true =>
      refine ⟨⟨(bumpRow_spec y r).1.trans h.1, h1⟩, fun c => ?_⟩
      change c 0 * linV _ (bumpRow r) x + bil y x (bump fl L) (tl c) = y * c 0 * linV _ r x + bil y x L _
      rw [h2, (bumpRow_spec y r).2]
      have : tl (fun a => fac (true :: fl) y a * c a) = fun a => fac fl y a * tl c a := rfl
      rw [← this]; ring

/-! ## The check -/

/-- As `check`, for the measure `dr / r`. The control number `a` has the factor `r` if `fl` marks it. -/
noncomputable def checkR (n G e mult : ℕ) (hs ms : List ℕ) (fl : List Bool) (rows : List Lin) (F C : Form) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) (Nat.ble 1 G) false <|
  Bool.casesOn (motive := fun _ => Bool) (Nat.ble 1 mult) false <|
  Bool.casesOn (motive := fun _ => Bool) (Nat.beq (List.length ms) n) false <|
  Bool.casesOn (motive := fun _ => Bool) (rowsOk n rows) false <|
  Bool.casesOn (motive := fun _ => Bool) (Form.ok n F) false <|
  Bool.casesOn (motive := fun _ => Bool) (Form.ok n C) false <|
  addFormK F (zeroTri n) fun M => addCertRK rows C M fun M => addCtrlK C (zeroFull n n) fun L =>
    matK (subAll ms (bump fl L) (mapMat mult M)) fun M => testR n G e hs M

/-- At every point the integrand and the derivative of the certificate together are nonnegative. -/
theorem nonneg_of_checkR {n G e mult : ℕ} {hs ms : List ℕ} {fl : List Bool} {rows : List Lin} {F C : Form}
    (h : checkR n G e mult hs ms fl rows F C = true) {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1) (x c : ℕ → ℝ) (hc : Free ms c) :
    0 ≤ Form.val y x F + ctl mult ms c + dcert y x (fun a => Lin.val y x (rowAt rows a) + fac fl y a * c a) C := by
  obtain ⟨h1, h⟩ := and_of_cases h
  obtain ⟨h2, h⟩ := and_of_cases h
  obtain ⟨h3, h⟩ := and_of_cases h
  obtain ⟨h4, h⟩ := and_of_cases h
  obtain ⟨h5, h⟩ := and_of_cases h
  obtain ⟨h6, h⟩ := and_of_cases h
  have hG : 0 < G := Nat.le_of_ble_eq_true h1
  have hm : 0 < mult := Nat.le_of_ble_eq_true h2
  have hl : ms.length = n := Nat.eq_of_beq_eq_true h3
  obtain ⟨a1, a2⟩ := addForm_spec y F h5 _ (triV_zeroTri n)
  obtain ⟨M', b0, b1, b2⟩ := addCertRK_spec y h4 C h6 _ a1
  rw [addFormK_eq, b0, addCtrlK_eq, matK_eq] at h
  obtain ⟨c1, c2⟩ := addCtrl_spec y x (fun a => fac fl y a * c a) C h6 _ (full_zeroFull n n)
  obtain ⟨k1, k2⟩ := bump_spec y x fl n _ c1
  obtain ⟨d1, d2⟩ := mapMat_spec y mult n _ b1
  obtain ⟨e1, e2⟩ := subAll_spec y n ms _ hl k1 _ d1
  have key := quadV_nonneg_of_testR hG (triV_map_norm n _ e1) h hy0 hy x
  rw [quadV_map_norm, e2, d2, b2, a2, quadV_zeroTri] at key
  have sq := squares_nonneg y x hm n ms _ hl k1 c hc
  rw [k2, c2, bil_zeroFull] at sq
  have hm' : (0 : ℝ) < mult := by exact_mod_cast hm
  rw [dcert_add]
  set S := sqs y x ms (bump fl (addCtrl C (zeroFull n n)))
  have key2 : S / mult ≤ Form.val y x F + dcert y x (fun a => Lin.val y x (rowAt rows a)) C := by
    rw [div_le_iff₀ hm']
    linarith
  linarith

/-! ## Balanced variables

If the variables have very different sizes, the matrix is multiplied from both sides by a diagonal matrix of natural numbers before the test. -/

/-- The product of `x_i` with the entry number `i`. -/
noncomputable def mulAt : List ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [], x => x
  | s :: ss, x => fun i => Nat.casesOn i (s * x 0) (mulAt ss (tl x))

noncomputable def divAt : List ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [], x => x
  | s :: ss, x => fun i => Nat.casesOn i (x 0 / s) (divAt ss (tl x))

noncomputable def allPos (ss : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun s _ ih => Bool.casesOn (motive := fun _ => Bool) (Nat.ble 1 s) false ih) ss

theorem mulAt_divAt : ∀ (ss : List ℕ), allPos ss = true → ∀ x, mulAt ss (divAt ss x) = x
  | [], _, _ => rfl
  | s :: ss, h, x => by
    obtain ⟨h1, h2⟩ := and_of_cases h
    have hs : (s : ℝ) ≠ 0 := by have := Nat.le_of_ble_eq_true h1; positivity
    funext i
    cases i with
    | zero => change (s : ℝ) * (x 0 / s) = x 0; field_simp
    | succ i => change mulAt ss (divAt ss (tl x)) i = x (i + 1); rw [mulAt_divAt ss h2]; rfl

noncomputable def balRow (s : ℕ) (r : List Row) : List ℕ → List Row :=
  List.rec (motive := fun _ => List ℕ → List Row) (fun _ => [])
    (fun t _ ih ss => List.casesOn (motive := fun _ => List Row) ss (scale s 0 t :: ih []) fun s' ss => scale (Nat.mul s s') 0 t :: ih ss) r
noncomputable def balMat (M : List (List Row)) : List ℕ → List (List Row) :=
  List.rec (motive := fun _ => List ℕ → List (List Row)) (fun _ => [])
    (fun r _ ih ss => List.casesOn (motive := fun _ => List (List Row)) ss (r :: ih []) fun s ss => balRow s r (s :: ss) :: ih ss) M

theorem balRow_spec (y : ℝ) (s : ℕ) : ∀ (r : List Row) (ss : List ℕ), (balRow s r ss).length = r.length ∧
    ∀ x : ℕ → ℝ, linV (fun t => ev t y) (balRow s r ss) x = s * linV (fun t => ev t y) r (mulAt ss x)
  | [], ss => ⟨rfl, fun x => by change (0 : ℝ) = _ * 0; ring⟩
  | t :: r, [] => by
    obtain ⟨h1, h2⟩ := balRow_spec y s r []
    refine ⟨congrArg Nat.succ h1, fun x => ?_⟩
    change ev (scale s 0 t) y * x 0 + linV _ (balRow s r []) (tl x) = s * (ev t y * x 0 + linV _ r (tl x))
    rw [h2, ev_scale]
    change _ + (s : ℝ) * linV _ r (tl x) = _
    push_cast; ring
  | t :: r, s' :: ss => by
    obtain ⟨h1, h2⟩ := balRow_spec y s r ss
    refine ⟨congrArg Nat.succ h1, fun x => ?_⟩
    change ev (scale (s * s') 0 t) y * x 0 + linV _ (balRow s r ss) (tl x) = s * (ev t y * (s' * x 0) + linV _ r (mulAt ss (tl x)))
    rw [h2, ev_scale]
    push_cast; ring

theorem balMat_spec (y : ℝ) : ∀ (n : ℕ) (M : List (List Row)) (ss : List ℕ), TriV n M → TriV n (balMat M ss) ∧
    ∀ x : ℕ → ℝ, quadV (fun t => ev t y) (balMat M ss) x = quadV (fun t => ev t y) M (mulAt ss x)
  | 0, [], _, _ => ⟨trivial, fun _ => rfl⟩
  | 0, _ :: _, _, h => h.elim
  | _ + 1, [], _, h => h.elim
  | n + 1, r :: M, [], h => by
    obtain ⟨h1, h2⟩ := balMat_spec y n M [] h.2
    refine ⟨⟨h.1, h1⟩, fun x => ?_⟩
    change x 0 * linV _ r x + quadV _ (balMat M []) (tl x) = x 0 * linV _ r x + quadV _ M (tl x)
    rw [h2]; rfl
  | n + 1, r :: M, s :: ss, h => by
    obtain ⟨h1, h2⟩ := balMat_spec y n M ss h.2
    obtain ⟨h3, h4⟩ := balRow_spec y s r (s :: ss)
    refine ⟨⟨h3.trans h.1, h1⟩, fun x => ?_⟩
    change x 0 * linV _ (balRow s r (s :: ss)) x + quadV _ (balMat M ss) (tl x) = s * x 0 * linV _ r (mulAt (s :: ss) x) + quadV _ M (mulAt ss (tl x))
    rw [h2, h4]; ring

/-- As `checkR`, with balanced variables. -/
noncomputable def checkS (n G e mult : ℕ) (ss hs ms : List ℕ) (fl : List Bool) (rows : List Lin) (F C : Form) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) (Nat.ble 1 G) false <|
  Bool.casesOn (motive := fun _ => Bool) (Nat.ble 1 mult) false <|
  Bool.casesOn (motive := fun _ => Bool) (Nat.beq (List.length ms) n) false <|
  Bool.casesOn (motive := fun _ => Bool) (rowsOk n rows) false <|
  Bool.casesOn (motive := fun _ => Bool) (Form.ok n F) false <|
  Bool.casesOn (motive := fun _ => Bool) (Form.ok n C) false <|
  Bool.casesOn (motive := fun _ => Bool) (allPos ss) false <|
  addFormK F (zeroTri n) fun M => addCertRK rows C M fun M => addCtrlK C (zeroFull n n) fun L =>
    matK (subAll ms (bump fl L) (mapMat mult M)) fun M => matK (balMat M ss) fun M => testR n G e hs M

theorem nonneg_of_checkS {n G e mult : ℕ} {ss hs ms : List ℕ} {fl : List Bool} {rows : List Lin} {F C : Form}
    (h : checkS n G e mult ss hs ms fl rows F C = true) {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1) (x c : ℕ → ℝ) (hc : Free ms c) :
    0 ≤ Form.val y x F + ctl mult ms c + dcert y x (fun a => Lin.val y x (rowAt rows a) + fac fl y a * c a) C := by
  obtain ⟨h1, h⟩ := and_of_cases h
  obtain ⟨h2, h⟩ := and_of_cases h
  obtain ⟨h3, h⟩ := and_of_cases h
  obtain ⟨h4, h⟩ := and_of_cases h
  obtain ⟨h5, h⟩ := and_of_cases h
  obtain ⟨h6, h⟩ := and_of_cases h
  obtain ⟨h7, h⟩ := and_of_cases h
  have hG : 0 < G := Nat.le_of_ble_eq_true h1
  have hm : 0 < mult := Nat.le_of_ble_eq_true h2
  have hl : ms.length = n := Nat.eq_of_beq_eq_true h3
  obtain ⟨a1, a2⟩ := addForm_spec y F h5 _ (triV_zeroTri n)
  obtain ⟨M', b0, b1, b2⟩ := addCertRK_spec y h4 C h6 _ a1
  rw [addFormK_eq, b0, addCtrlK_eq, matK_eq, matK_eq] at h
  obtain ⟨c1, c2⟩ := addCtrl_spec y x (fun a => fac fl y a * c a) C h6 _ (full_zeroFull n n)
  obtain ⟨k1, k2⟩ := bump_spec y x fl n _ c1
  obtain ⟨d1, d2⟩ := mapMat_spec y mult n _ b1
  obtain ⟨e1, e2⟩ := subAll_spec y n ms _ hl k1 _ d1
  obtain ⟨g1, g2⟩ := balMat_spec y n _ ss (triV_map_norm n _ e1)
  have key := quadV_nonneg_of_testR hG (triV_map_norm n _ g1) h hy0 hy (divAt ss x)
  rw [quadV_map_norm, g2, mulAt_divAt ss h7, quadV_map_norm, e2, d2, b2, a2, quadV_zeroTri] at key
  have sq := squares_nonneg y x hm n ms _ hl k1 c hc
  rw [k2, c2, bil_zeroFull] at sq
  have hm' : (0 : ℝ) < mult := by exact_mod_cast hm
  rw [dcert_add]
  set S := sqs y x ms (bump fl (addCtrl C (zeroFull n n)))
  have key2 : S / mult ≤ Form.val y x F + dcert y x (fun a => Lin.val y x (rowAt rows a)) C := by
    rw [div_le_iff₀ hm']
    linarith
  linarith

/-! ## The integral inequality -/

theorem hasDerivAt_dcert {x : ℕ → ℝ → ℝ} {e : ℕ → ℝ} {y : ℝ} (hy0 : y ≠ 0) (hy : 1 - y ^ 2 ≠ 0) (hd : ∀ a, HasDerivAt (x a) (e a / (y * (1 - y ^ 2))) y) : ∀ C : Form,
    HasDerivAt (fun t => (1 - t ^ 2) * Form.val t (fun a => x a t) C) (dcert y (fun a => x a y) e C / y) y
  | .nil => by
    have h := hasDerivAt_const y (0 : ℝ)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · change _ * (0 : ℝ) = 0; ring
    · change (0 : ℝ) = 0 / y; ring
  | .cons a b p C => by
    have h1 := hasDerivAt_dcert hy0 hy hd C
    have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * y)) y := by
      have := (hasDerivAt_pow 2 y).const_sub 1
      simpa using this
    have h3 := (h2.mul ((hasDerivAt_ev y p).mul ((hd a).mul (hd b)))).add h1
    refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · change (1 - t ^ 2) * (ev p t * (x a t * x b t) + Form.val t (fun a => x a t) C) = (1 - t ^ 2) * (ev p t * (x a t * x b t)) + _
      ring
    · rw [dcert, ev_dwr]
      simp only [Pi.mul_apply]
      field_simp
      ring

theorem Form.val_zero (y : ℝ) {x : ℕ → ℝ} (hx : ∀ a, x a = 0) : ∀ C : Form, Form.val y x C = 0
  | .nil => rfl
  | .cons a b p C => by rw [Form.val, hx a, Form.val_zero y hx C]; ring

/-- **The integral inequality on a radius.** -/
theorem integral_nonneg_of_dcert (C : Form) {x e : ℕ → ℝ → ℝ} {D : ℝ → ℝ} (hx : ∀ a, ContinuousOn (x a) (Icc 0 1)) (h0 : ∀ a, x a 0 = 0)
    (hD : ContinuousOn D (Icc 0 1)) (hd : ∀ a, ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (x a) (e a r / (r * (1 - r ^ 2))) r)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ r * D r + dcert r (fun a => x a r) (fun a => e a r) C) : 0 ≤ ∫ r in (0 : ℝ)..1, D r := by
  have i1 : IntervalIntegrable D volume 0 1 := ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  set H : ℝ → ℝ := fun r => (∫ t in (0 : ℝ)..r, D t) + (1 - r ^ 2) * Form.val r (fun a => x a r) C with hH
  have c1 : ContinuousOn H (Icc 0 1) := by
    refine ContinuousOn.add ?_ ((by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2).continuousOn.mul (continuousOn_form hx C))
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := D) (a := 0) (b := 1) (by
      rw [uIcc_of_le zero_le_one]; exact hD.integrableOn_Icc)
    rwa [uIcc_of_le zero_le_one] at this
  have d1 : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt H (D r + dcert r (fun a => x a r) (fun a => e a r) C / r) r := fun r hr => by
    have hne : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
    refine HasDerivAt.add ?_ (hasDerivAt_dcert hr.1.ne' hne (fun a => hd a r hr) C)
    have hc : ContinuousAt D r := hD.continuousAt (Icc_mem_nhds hr.1 hr.2)
    refine intervalIntegral.integral_hasDerivAt_right (i1.mono_set ?_) ?_ hc
    · rw [uIcc_of_le zero_le_one, uIcc_of_le hr.1.le]; exact Icc_subset_Icc_right hr.2.le
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hD.mono Ioo_subset_Icc_self) r hr
  have mono : MonotoneOn H (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) c1 ?_ ?_
    · rw [interior_Icc]; exact fun r hr => (d1 r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(d1 r hr).deriv]
      have h1 := hpos r hr
      have h2 : D r + dcert r (fun a => x a r) (fun a => e a r) C / r = (r * D r + dcert r (fun a => x a r) (fun a => e a r) C) / r := by
        have := hr.1.ne'; field_simp
      rw [h2]; exact div_nonneg h1 hr.1.le
  have key := mono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [hH, intervalIntegral.integral_same] at key
  rw [Form.val_zero 0 h0 C] at key
  norm_num at key
  exact key

/-- What a successful check says about a point. -/
def Pointwise (mult : ℕ) (ms : List ℕ) (fl : List Bool) (rows : List Lin) (F C : Form) : Prop :=
  ∀ ⦃y : ℝ⦄, 0 < y → y ≤ 1 → ∀ x c : ℕ → ℝ, Free ms c → 0 ≤ Form.val y x F + ctl mult ms c + dcert y x (fun a => Lin.val y x (rowAt rows a) + fac fl y a * c a) C

theorem pointwise_of_checkR {n G e mult : ℕ} {hs ms : List ℕ} {fl : List Bool} {rows : List Lin} {F C : Form} (h : checkR n G e mult hs ms fl rows F C = true) :
    Pointwise mult ms fl rows F C := fun _ h0 h1 x c hc => nonneg_of_checkR h h0 h1 x c hc
theorem pointwise_of_checkS {n G e mult : ℕ} {ss hs ms : List ℕ} {fl : List Bool} {rows : List Lin} {F C : Form} (h : checkS n G e mult ss hs ms fl rows F C = true) :
    Pointwise mult ms fl rows F C := fun _ h0 h1 x c hc => nonneg_of_checkS h h0 h1 x c hc

/-- **Two problems with one certificate** prove the inequality for all problems between them. -/
theorem integral_nonneg_of_two {mult : ℕ} {ms : List ℕ} {fl : List Bool} {rows₁ rows₂ : List Lin} {F₁ F₂ C : Form}
    (h₁ : Pointwise mult ms fl rows₁ F₁ C) (h₂ : Pointwise mult ms fl rows₂ F₂ C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    {x c : ℕ → ℝ → ℝ} {D : ℝ → ℝ} (hx : ∀ a, ContinuousOn (x a) (Icc 0 1)) (h0 : ∀ a, x a 0 = 0) (hfree : ∀ r, Free ms fun a => c a r)
    (hD : ContinuousOn D (Icc 0 1))
    (hd : ∀ a, ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (x a) ((s * Lin.val r (fun b => x b r) (rowAt rows₁ a) + t * Lin.val r (fun b => x b r) (rowAt rows₂ a) +
      fac fl r a * c a r) / (r * (1 - r ^ 2))) r)
    (hF : ∀ r ∈ Ioo (0 : ℝ) 1, s * Form.val r (fun a => x a r) F₁ + t * Form.val r (fun a => x a r) F₂ + ctl mult ms (fun a => c a r) ≤ r * D r) :
    0 ≤ ∫ r in (0 : ℝ)..1, D r := by
  refine integral_nonneg_of_dcert C hx h0 hD hd fun r hr => ?_
  have p1 := mul_nonneg hs (h₁ hr.1 hr.2.le (fun a => x a r) (fun a => c a r) (hfree r))
  have p2 := mul_nonneg ht (h₂ hr.1 hr.2.le (fun a => x a r) (fun a => c a r) (hfree r))
  have p3 := hF r hr
  have e : (fun a => s * Lin.val r (fun b => x b r) (rowAt rows₁ a) + t * Lin.val r (fun b => x b r) (rowAt rows₂ a) + fac fl r a * c a r) =
      fun a => s * (Lin.val r (fun b => x b r) (rowAt rows₁ a) + fac fl r a * c a r) + t * (Lin.val r (fun b => x b r) (rowAt rows₂ a) + fac fl r a * c a r) := by
    funext a; linear_combination (-(fac fl r a * c a r)) * hst
  rw [e, dcert_combination r _ _ _ s t hst]
  have p4 : ctl mult ms (fun a => c a r) = s * ctl mult ms (fun a => c a r) + t * ctl mult ms (fun a => c a r) := by rw [← add_mul, hst, one_mul]
  linarith

end ShearStability.Cert
