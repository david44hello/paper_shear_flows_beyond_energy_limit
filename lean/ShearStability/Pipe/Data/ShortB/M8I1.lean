-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 8, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m8i1 : Form :=
  .cons 0 0 (cons 0 23267487 (cons 0 0 (cons 15910906 0 (cons 0 0 (cons 64885735 0 (cons 0 0 (cons 0 55644572 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1391733418 0 (cons 0 0 (cons 0 5451606028 (cons 0 0 (cons 7687117091 0 (cons 0 0 (cons 0 3553518469 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 300904281 0 (cons 0 0 (cons 0 1014459729 (cons 0 0 (cons 996749506 0 (cons 0 0 (cons 0 282928788 nil)))))))) <|
  .cons 0 4 (cons 0 128437005 (cons 0 0 (cons 410379153 0 (cons 0 0 (cons 0 536195653 (cons 0 0 (cons 244939906 0 nil))))))) <|
  .cons 0 5 (cons 900207 0 (cons 0 0 (cons 0 5719984 (cons 0 0 (cons 5292122 0 (cons 0 0 (cons 0 431043 nil))))))) <|
  .cons 1 1 (cons 0 23267487 (cons 0 0 (cons 15910906 0 (cons 0 0 (cons 64885735 0 (cons 0 0 (cons 0 55644572 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 300904281 (cons 0 0 (cons 1014459729 0 (cons 0 0 (cons 0 996749506 (cons 0 0 (cons 282928788 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1391733418 0 (cons 0 0 (cons 0 5451606028 (cons 0 0 (cons 7687117091 0 (cons 0 0 (cons 0 3553518469 nil)))))))) <|
  .cons 1 4 (cons 0 900207 (cons 0 0 (cons 5719984 0 (cons 0 0 (cons 0 5292122 (cons 0 0 (cons 431043 0 nil))))))) <|
  .cons 1 5 (cons 0 128437005 (cons 0 0 (cons 410379153 0 (cons 0 0 (cons 0 536195653 (cons 0 0 (cons 244939906 0 nil))))))) <|
  .cons 2 2 (cons 0 413569997 (cons 0 0 (cons 0 2482312171 (cons 0 0 (cons 4872604530 0 (cons 0 0 (cons 374776417 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 398870113 0 (cons 0 0 (cons 0 742579502 (cons 0 0 (cons 0 721802497 (cons 0 0 (cons 882064117 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 49265582 (cons 0 0 (cons 1317338517 0 (cons 0 0 (cons 0 2446508474 (cons 0 0 (cons 1180244959 0 nil)))))))) <|
  .cons 3 3 (cons 0 413569997 (cons 0 0 (cons 0 2482312171 (cons 0 0 (cons 4872604530 0 (cons 0 0 (cons 374776417 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 49265582 0 (cons 0 0 (cons 0 1317338517 (cons 0 0 (cons 2446508474 0 (cons 0 0 (cons 0 1180244959 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 398870113 0 (cons 0 0 (cons 0 742579502 (cons 0 0 (cons 0 721802497 (cons 0 0 (cons 882064117 0 nil)))))))) <|
  .cons 4 4 (cons 0 41109101 (cons 0 0 (cons 27270866 0 (cons 0 0 (cons 48311264 0 (cons 0 0 (cons 3739074 0 nil))))))) <|
  .cons 5 5 (cons 0 41109101 (cons 0 0 (cons 27270866 0 (cons 0 0 (cons 48311264 0 (cons 0 0 (cons 3739074 0 nil))))))) <|
  .nil

noncomputable def m8i1_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m8i1_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m8i1_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m8i1_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m8i1_t m8i1_x m8i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m8i1_1 : checkHigh 327680 8 8 32 (cst 448 0) 256 24 [60, 50, 31, 25, 20, 16, 13, 10, 11, 8, 6, 4, 2] m8i1_t m8i1_x m8i1_p m8i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m8i1_2 : checkHigh 327680 8 8 80 (cst 5824 0) 256 24 [60, 50, 42, 26, 21, 12, 13, 10, 8, 7, 5, 2] m8i1_t m8i1_x m8i1_p m8i1 = true := by decide +kernel

theorem m8i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((8 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m8i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m8i1_1 m8i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
