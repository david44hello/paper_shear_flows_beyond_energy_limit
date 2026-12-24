-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 2, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m2i1 : Form :=
  .cons 0 0 (cons 0 56105167 (cons 0 0 (cons 367092171 0 (cons 0 0 (cons 0 576798256 (cons 0 0 (cons 278990601 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 626388032 0 (cons 0 0 (cons 0 315380675 (cons 0 0 (cons 0 1412920372 (cons 0 0 (cons 1305560093 0 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 2437312332 0 (cons 0 0 (cons 0 10290564256 (cons 0 0 (cons 12332566536 0 (cons 0 0 (cons 0 4457718330 nil)))))))) <|
  .cons 0 4 (cons 0 75544317 (cons 0 0 (cons 130824488 0 (cons 0 0 (cons 72218597 0 (cons 0 0 (cons 0 140803705 nil))))))) <|
  .cons 0 5 (cons 798160 0 (cons 0 0 (cons 0 3567412 (cons 0 0 (cons 0 69134859 (cons 0 0 (cons 71656496 0 nil))))))) <|
  .cons 1 1 (cons 0 56105167 (cons 0 0 (cons 367092171 0 (cons 0 0 (cons 0 576798256 (cons 0 0 (cons 278990601 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 2437312332 (cons 0 0 (cons 10290564256 0 (cons 0 0 (cons 0 12332566536 (cons 0 0 (cons 4457718330 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 626388032 0 (cons 0 0 (cons 0 315380675 (cons 0 0 (cons 0 1412920372 (cons 0 0 (cons 1305560093 0 nil)))))))) <|
  .cons 1 4 (cons 0 798160 (cons 0 0 (cons 3567412 0 (cons 0 0 (cons 69134859 0 (cons 0 0 (cons 0 71656496 nil))))))) <|
  .cons 1 5 (cons 0 75544317 (cons 0 0 (cons 130824488 0 (cons 0 0 (cons 72218597 0 (cons 0 0 (cons 0 140803705 nil))))))) <|
  .cons 2 2 (cons 2279692635 0 (cons 0 0 (cons 0 7962427784 (cons 0 0 (cons 12719950898 0 (cons 0 0 (cons 0 3918576211 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 321731163 0 (cons 0 0 (cons 0 1754783700 (cons 0 0 (cons 3233798822 0 (cons 0 0 (cons 0 1924536352 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 385694557 0 (cons 0 0 (cons 0 2214783111 (cons 0 0 (cons 2533072909 0 (cons 0 0 (cons 0 678253603 nil)))))))) <|
  .cons 3 3 (cons 2279692635 0 (cons 0 0 (cons 0 7962427784 (cons 0 0 (cons 12719950898 0 (cons 0 0 (cons 0 3918576211 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 385694557 (cons 0 0 (cons 2214783111 0 (cons 0 0 (cons 0 2533072909 (cons 0 0 (cons 678253603 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 321731163 0 (cons 0 0 (cons 0 1754783700 (cons 0 0 (cons 3233798822 0 (cons 0 0 (cons 0 1924536352 nil)))))))) <|
  .cons 4 4 (cons 0 59373760 (cons 0 0 (cons 203745609 0 (cons 0 0 (cons 0 252984608 (cons 0 0 (cons 149008306 0 nil))))))) <|
  .cons 5 5 (cons 0 59373760 (cons 0 0 (cons 203745609 0 (cons 0 0 (cons 0 252984608 (cons 0 0 (cons 149008306 0 nil))))))) <|
  .nil

noncomputable def m2i1_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m2i1_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m2i1_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m2i1_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m2i1_t m2i1_x m2i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i1_1 : checkHigh 327680 8 2 20 (cst 336 0) 256 24 [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 13, 9, 6, 3] m2i1_t m2i1_x m2i1_p m2i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i1_2 : checkHigh 327680 8 2 36 (cst 1232 0) 256 24 [9, 9, 9, 13, 14, 21, 23, 18, 20, 22, 18, 15, 12, 9, 6, 6, 6, 6, 6, 6, 6, 2] m2i1_t m2i1_x m2i1_p m2i1 = true := by decide +kernel

theorem m2i1_pos {a : ℝ} (h1 : (5 / 2 : ℝ) ≤ a) (h2 : a ≤ (9 / 2 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 20) (H := 8) (pipeNums_of_ok m2i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i1_1 m2i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
