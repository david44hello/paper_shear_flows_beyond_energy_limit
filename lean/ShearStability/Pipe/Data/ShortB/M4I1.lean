-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 4, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m4i1 : Form :=
  .cons 0 0 (cons 0 38608707 (cons 0 0 (cons 118475729 0 (cons 0 0 (cons 0 87878662 (cons 0 0 (cons 10026223 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1143331883 0 (cons 0 0 (cons 0 4301491230 (cons 0 0 (cons 6494813142 0 (cons 0 0 (cons 0 3258290257 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 1081383219 0 (cons 0 0 (cons 0 4484809855 (cons 0 0 (cons 5512085357 0 (cons 0 0 (cons 0 2107930976 nil)))))))) <|
  .cons 0 4 (cons 0 72440841 (cons 0 0 (cons 216242791 0 (cons 0 0 (cons 0 285406331 (cons 0 0 (cons 136733449 0 nil))))))) <|
  .cons 0 5 (cons 5232647 0 (cons 0 0 (cons 0 23664352 (cons 0 0 (cons 15015710 0 (cons 0 0 (cons 3642880 0 nil))))))) <|
  .cons 1 1 (cons 0 38608707 (cons 0 0 (cons 118475729 0 (cons 0 0 (cons 0 87878662 (cons 0 0 (cons 10026223 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 1081383219 (cons 0 0 (cons 4484809855 0 (cons 0 0 (cons 0 5512085357 (cons 0 0 (cons 2107930976 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1143331883 0 (cons 0 0 (cons 0 4301491230 (cons 0 0 (cons 6494813142 0 (cons 0 0 (cons 0 3258290257 nil)))))))) <|
  .cons 1 4 (cons 0 5232647 (cons 0 0 (cons 23664352 0 (cons 0 0 (cons 0 15015710 (cons 0 0 (cons 0 3642880 nil))))))) <|
  .cons 1 5 (cons 0 72440841 (cons 0 0 (cons 216242791 0 (cons 0 0 (cons 0 285406331 (cons 0 0 (cons 136733449 0 nil))))))) <|
  .cons 2 2 (cons 0 210910328 (cons 0 0 (cons 0 6784278344 (cons 0 0 (cons 21011668920 0 (cons 0 0 (cons 0 11637440327 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 452096741 0 (cons 0 0 (cons 0 1047473551 (cons 0 0 (cons 0 255780852 (cons 0 0 (cons 755103049 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 239982267 0 (cons 0 0 (cons 0 363602004 (cons 0 0 (cons 95422451 0 (cons 0 0 (cons 35223672 0 nil)))))))) <|
  .cons 3 3 (cons 0 210910328 (cons 0 0 (cons 0 6784278344 (cons 0 0 (cons 21011668920 0 (cons 0 0 (cons 0 11637440327 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 239982267 (cons 0 0 (cons 363602004 0 (cons 0 0 (cons 0 95422451 (cons 0 0 (cons 0 35223672 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 452096741 0 (cons 0 0 (cons 0 1047473551 (cons 0 0 (cons 0 255780852 (cons 0 0 (cons 755103049 0 nil)))))))) <|
  .cons 4 4 (cons 0 42719922 (cons 0 0 (cons 41272679 0 (cons 0 0 (cons 73610310 0 (cons 0 0 (cons 0 42995608 nil))))))) <|
  .cons 5 5 (cons 0 42719922 (cons 0 0 (cons 41272679 0 (cons 0 0 (cons 73610310 0 (cons 0 0 (cons 0 42995608 nil))))))) <|
  .nil

noncomputable def m4i1_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m4i1_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m4i1_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m4i1_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m4i1_t m4i1_x m4i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m4i1_1 : checkHigh 327680 8 4 32 (cst 448 0) 256 24 [45, 37, 30, 24, 20, 16, 13, 10, 11, 9, 9, 9, 9, 10, 4] m4i1_t m4i1_x m4i1_p m4i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m4i1_2 : checkHigh 327680 8 4 80 (cst 5824 0) 256 24 [45, 50, 42, 35, 21, 17, 13, 10, 8, 8, 7] m4i1_t m4i1_x m4i1_p m4i1 = true := by decide +kernel

theorem m4i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((4 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m4i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m4i1_1 m4i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
