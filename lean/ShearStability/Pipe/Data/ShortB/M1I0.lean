-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 1, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m1i0 : Form :=
  .cons 0 0 (cons 46648036 0 (cons 0 0 (cons 563846452 0 (cons 0 0 (cons 0 975055281 (cons 0 0 (cons 470188578 0 nil))))))) <|
  .cons 0 2 (cons 41967181 0 (cons 0 0 (cons 439979658 0 (cons 0 0 (cons 0 164625224 (cons 0 0 (cons 0 83994081 nil))))))) <|
  .cons 0 3 (cons 224395956 0 (cons 0 0 (cons 0 1325203443 (cons 0 0 (cons 1785297009 0 (cons 0 0 (cons 0 678127180 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 14593061 0 (cons 0 0 (cons 0 678132764 (cons 0 0 (cons 1338967792 0 (cons 0 0 (cons 0 742271645 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2335071 0 (cons 0 0 (cons 0 6755272 (cons 0 0 (cons 0 220456367 (cons 0 0 (cons 243115099 0 nil)))))))) <|
  .cons 1 1 (cons 46648036 0 (cons 0 0 (cons 563846452 0 (cons 0 0 (cons 0 975055281 (cons 0 0 (cons 470188578 0 nil))))))) <|
  .cons 1 2 (cons 0 224395956 (cons 0 0 (cons 1325203443 0 (cons 0 0 (cons 0 1785297009 (cons 0 0 (cons 678127180 0 nil))))))) <|
  .cons 1 3 (cons 41967181 0 (cons 0 0 (cons 439979658 0 (cons 0 0 (cons 0 164625224 (cons 0 0 (cons 0 83994081 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2335071 (cons 0 0 (cons 6755272 0 (cons 0 0 (cons 220456367 0 (cons 0 0 (cons 0 243115099 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 14593061 0 (cons 0 0 (cons 0 678132764 (cons 0 0 (cons 1338967792 0 (cons 0 0 (cons 0 742271645 nil)))))))) <|
  .cons 2 2 (cons 0 3440333 (cons 0 0 (cons 89928597 0 (cons 0 0 (cons 716039299 0 (cons 0 0 (cons 0 535589778 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 190658104 0 (cons 0 0 (cons 0 1039663297 (cons 0 0 (cons 1517504453 0 (cons 0 0 (cons 0 774445719 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 37193264 (cons 0 0 (cons 21409069 0 (cons 0 0 (cons 0 149498580 (cons 0 0 (cons 215686185 0 nil)))))))) <|
  .cons 3 3 (cons 0 3440333 (cons 0 0 (cons 89928597 0 (cons 0 0 (cons 716039299 0 (cons 0 0 (cons 0 535589778 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 37193264 0 (cons 0 0 (cons 0 21409069 (cons 0 0 (cons 149498580 0 (cons 0 0 (cons 0 215686185 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 190658104 0 (cons 0 0 (cons 0 1039663297 (cons 0 0 (cons 1517504453 0 (cons 0 0 (cons 0 774445719 nil)))))))) <|
  .cons 4 4 (cons 0 55881661 (cons 0 0 (cons 307228459 0 (cons 0 0 (cons 0 426676722 (cons 0 0 (cons 212104734 0 nil))))))) <|
  .cons 5 5 (cons 0 55881661 (cons 0 0 (cons 307228459 0 (cons 0 0 (cons 0 426676722 (cons 0 0 (cons 212104734 0 nil))))))) <|
  .nil

noncomputable def m1i0_t : Row := (cons 0 0 (cons 0 7323254784 nil))
noncomputable def m1i0_x : Row := (cons 15232104 0 (cons 0 0 (cons 0 31787676 (cons 0 0 (cons 219405852 0 (cons 0 0 (cons 0 1531388664 (cons 0 0 (cons 4788460872 0 (cons 0 0 (cons 0 6930272088 (cons 0 0 (cons 4734628200 0 (cons 0 0 (cons 0 1247352876 nil)))))))))))))))
noncomputable def m1i0_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m1i0_n : numsOk 5242880 2 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m1i0_t m1i0_x m1i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i0_1 : checkOne 5242880 2 5 (cst 25 0) 512 22 [37, 22, 24, 20, 16, 18, 15, 16, 13, 14, 15, 16, 18, 15, 16, 13, 14, 15, 12, 13, 14, 11, 12, 13, 14, 11, 12, 13, 10, 11, 9, 9, 9, 9, 6, 7] m1i0_t m1i0_x m1i0_p m1i0 = true := by decide +kernel

theorem m1i0_pos {a : ℝ} (h : a = (5 / 2 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 5) (pipeNums_of_ok m1i0_n (by norm_num) (by norm_num) (by norm_num)) m1i0_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.ShortB
