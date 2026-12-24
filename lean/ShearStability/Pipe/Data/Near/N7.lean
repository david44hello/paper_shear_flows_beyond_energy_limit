-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 7
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n21 : Form :=
  .cons 0 0 (cons 18569131 0 (cons 0 0 (cons 49269444 0 (cons 0 0 (cons 0 45887254 (cons 0 0 (cons 18997281 0 nil))))))) <|
  .cons 0 2 (cons 613229290 0 (cons 0 0 (cons 4906270589 0 (cons 0 0 (cons 813527246 0 (cons 0 0 (cons 0 1035208983 nil))))))) <|
  .cons 0 3 (cons 2487101985 0 (cons 0 0 (cons 0 14804344803 (cons 0 0 (cons 19956713034 0 (cons 0 0 (cons 0 7792228907 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 21865286 (cons 0 0 (cons 0 2291814 (cons 0 0 (cons 11287154 0 (cons 0 0 (cons 0 7968755 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2080136 0 (cons 0 0 (cons 0 18954407 (cons 0 0 (cons 25579118 0 (cons 0 0 (cons 0 9154243 nil)))))))) <|
  .cons 1 1 (cons 18569131 0 (cons 0 0 (cons 49269444 0 (cons 0 0 (cons 0 45887254 (cons 0 0 (cons 18997281 0 nil))))))) <|
  .cons 1 2 (cons 0 2487101985 (cons 0 0 (cons 14804344803 0 (cons 0 0 (cons 0 19956713034 (cons 0 0 (cons 7792228907 0 nil))))))) <|
  .cons 1 3 (cons 613229290 0 (cons 0 0 (cons 4906270589 0 (cons 0 0 (cons 813527246 0 (cons 0 0 (cons 0 1035208983 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2080136 (cons 0 0 (cons 18954407 0 (cons 0 0 (cons 0 25579118 (cons 0 0 (cons 9154243 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 21865286 (cons 0 0 (cons 0 2291814 (cons 0 0 (cons 11287154 0 (cons 0 0 (cons 0 7968755 nil)))))))) <|
  .cons 2 2 (cons 0 26083416401 (cons 0 0 (cons 247998084290 0 (cons 0 0 (cons 237811519342 0 (cons 0 0 (cons 0 111771734812 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 90262169 0 (cons 0 0 (cons 0 3016906959 (cons 0 0 (cons 1866395643 0 (cons 0 0 (cons 0 450298694 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 77992900 0 (cons 0 0 (cons 0 177198061 (cons 0 0 (cons 545402742 0 (cons 0 0 (cons 0 318900201 nil)))))))) <|
  .cons 3 3 (cons 0 26083416401 (cons 0 0 (cons 247998084290 0 (cons 0 0 (cons 237811519342 0 (cons 0 0 (cons 0 111771734812 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 77992900 (cons 0 0 (cons 177198061 0 (cons 0 0 (cons 0 545402742 (cons 0 0 (cons 318900201 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 90262169 0 (cons 0 0 (cons 0 3016906959 (cons 0 0 (cons 1866395643 0 (cons 0 0 (cons 0 450298694 nil)))))))) <|
  .cons 4 4 (cons 0 2285244 (cons 0 0 (cons 11923036 0 (cons 0 0 (cons 0 7519450 (cons 0 0 (cons 3382697 0 nil))))))) <|
  .cons 5 5 (cons 0 2285244 (cons 0 0 (cons 11923036 0 (cons 0 0 (cons 0 7519450 (cons 0 0 (cons 3382697 0 nil))))))) <|
  .nil

noncomputable def n21_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n21_x : Row := nil
noncomputable def n21_p : Row := nil

theorem n21_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n21_t n21_x n21_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n21_1 : checkOne 25 256 256 (cst 65535 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1] n21_t n21_x n21_p n21 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n21_2 : checkOne 25 256 258 (cst 66563 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n21_t n21_x n21_p n21 = true := by decide +kernel

theorem n21_pos {a : ℝ} (h1 : (1 : ℝ) ≤ a) (h2 : a ≤ (129 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 256) (H := 1) (pipeNums_of_ok n21_n (by norm_num) (by norm_num) (by norm_num)) n21_1 n21_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n22 : Form :=
  .cons 0 0 (cons 18493010 0 (cons 0 0 (cons 48944444 0 (cons 0 0 (cons 0 45618708 (cons 0 0 (cons 18777390 0 nil))))))) <|
  .cons 0 2 (cons 615317070 0 (cons 0 0 (cons 4917077336 0 (cons 0 0 (cons 798863956 0 (cons 0 0 (cons 0 1039072721 nil))))))) <|
  .cons 0 3 (cons 2485273343 0 (cons 0 0 (cons 0 14802846535 (cons 0 0 (cons 19970063297 0 (cons 0 0 (cons 0 7803157814 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 21753356 (cons 0 0 (cons 0 2311416 (cons 0 0 (cons 11379725 0 (cons 0 0 (cons 0 7973303 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2079018 0 (cons 0 0 (cons 0 19008786 (cons 0 0 (cons 25713300 0 (cons 0 0 (cons 0 9228193 nil)))))))) <|
  .cons 1 1 (cons 18493010 0 (cons 0 0 (cons 48944444 0 (cons 0 0 (cons 0 45618708 (cons 0 0 (cons 18777390 0 nil))))))) <|
  .cons 1 2 (cons 0 2485273343 (cons 0 0 (cons 14802846535 0 (cons 0 0 (cons 0 19970063297 (cons 0 0 (cons 7803157814 0 nil))))))) <|
  .cons 1 3 (cons 615317070 0 (cons 0 0 (cons 4917077336 0 (cons 0 0 (cons 798863956 0 (cons 0 0 (cons 0 1039072721 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2079018 (cons 0 0 (cons 19008786 0 (cons 0 0 (cons 0 25713300 (cons 0 0 (cons 9228193 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 21753356 (cons 0 0 (cons 0 2311416 (cons 0 0 (cons 11379725 0 (cons 0 0 (cons 0 7973303 nil)))))))) <|
  .cons 2 2 (cons 0 25966657350 (cons 0 0 (cons 248474317184 0 (cons 0 0 (cons 238998499873 0 (cons 0 0 (cons 0 112291016773 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 93064432 0 (cons 0 0 (cons 0 3030565559 (cons 0 0 (cons 1881043479 0 (cons 0 0 (cons 0 453207154 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 75449139 0 (cons 0 0 (cons 0 172608528 (cons 0 0 (cons 547244044 0 (cons 0 0 (cons 0 322414987 nil)))))))) <|
  .cons 3 3 (cons 0 25966657350 (cons 0 0 (cons 248474317184 0 (cons 0 0 (cons 238998499873 0 (cons 0 0 (cons 0 112291016773 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 75449139 (cons 0 0 (cons 172608528 0 (cons 0 0 (cons 0 547244044 (cons 0 0 (cons 322414987 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 93064432 0 (cons 0 0 (cons 0 3030565559 (cons 0 0 (cons 1881043479 0 (cons 0 0 (cons 0 453207154 nil)))))))) <|
  .cons 4 4 (cons 0 2286025 (cons 0 0 (cons 11912765 0 (cons 0 0 (cons 0 7549234 (cons 0 0 (cons 3398399 0 nil))))))) <|
  .cons 5 5 (cons 0 2286025 (cons 0 0 (cons 11912765 0 (cons 0 0 (cons 0 7549234 (cons 0 0 (cons 3398399 0 nil))))))) <|
  .nil

noncomputable def n22_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n22_x : Row := nil
noncomputable def n22_p : Row := nil

theorem n22_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n22_t n22_x n22_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n22_1 : checkOne 25 256 258 (cst 66563 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1] n22_t n22_x n22_p n22 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n22_2 : checkOne 25 256 260 (cst 67599 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n22_t n22_x n22_p n22 = true := by decide +kernel

theorem n22_pos {a : ℝ} (h1 : (129 / 128 : ℝ) ≤ a) (h2 : a ≤ (65 / 64 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 258) (H := 1) (pipeNums_of_ok n22_n (by norm_num) (by norm_num) (by norm_num)) n22_1 n22_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n23 : Form :=
  .cons 0 0 (cons 18414775 0 (cons 0 0 (cons 48630965 0 (cons 0 0 (cons 0 45359307 (cons 0 0 (cons 18559976 0 nil))))))) <|
  .cons 0 2 (cons 617299831 0 (cons 0 0 (cons 4927775703 0 (cons 0 0 (cons 783972488 0 (cons 0 0 (cons 0 1042761535 nil))))))) <|
  .cons 0 3 (cons 2483203491 0 (cons 0 0 (cons 0 14800245123 (cons 0 0 (cons 19982308336 0 (cons 0 0 (cons 0 7813864921 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 21641366 (cons 0 0 (cons 0 2333854 (cons 0 0 (cons 11472127 0 (cons 0 0 (cons 0 7976192 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2077380 0 (cons 0 0 (cons 0 19059643 (cons 0 0 (cons 25845052 0 (cons 0 0 (cons 0 9302896 nil)))))))) <|
  .cons 1 1 (cons 18414775 0 (cons 0 0 (cons 48630965 0 (cons 0 0 (cons 0 45359307 (cons 0 0 (cons 18559976 0 nil))))))) <|
  .cons 1 2 (cons 0 2483203491 (cons 0 0 (cons 14800245123 0 (cons 0 0 (cons 0 19982308336 (cons 0 0 (cons 7813864921 0 nil))))))) <|
  .cons 1 3 (cons 617299831 0 (cons 0 0 (cons 4927775703 0 (cons 0 0 (cons 783972488 0 (cons 0 0 (cons 0 1042761535 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2077380 (cons 0 0 (cons 19059643 0 (cons 0 0 (cons 0 25845052 (cons 0 0 (cons 9302896 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 21641366 (cons 0 0 (cons 0 2333854 (cons 0 0 (cons 11472127 0 (cons 0 0 (cons 0 7976192 nil)))))))) <|
  .cons 2 2 (cons 0 25857393076 (cons 0 0 (cons 248973114954 0 (cons 0 0 (cons 240129493605 0 (cons 0 0 (cons 0 112778517774 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 95874044 0 (cons 0 0 (cons 0 3043931393 (cons 0 0 (cons 1895277595 0 (cons 0 0 (cons 0 455912384 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 72881598 0 (cons 0 0 (cons 0 167758624 (cons 0 0 (cons 548891104 0 (cons 0 0 (cons 0 325990442 nil)))))))) <|
  .cons 3 3 (cons 0 25857393076 (cons 0 0 (cons 248973114954 0 (cons 0 0 (cons 240129493605 0 (cons 0 0 (cons 0 112778517774 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 72881598 (cons 0 0 (cons 167758624 0 (cons 0 0 (cons 0 548891104 (cons 0 0 (cons 325990442 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 95874044 0 (cons 0 0 (cons 0 3043931393 (cons 0 0 (cons 1895277595 0 (cons 0 0 (cons 0 455912384 nil)))))))) <|
  .cons 4 4 (cons 0 2286801 (cons 0 0 (cons 11902355 0 (cons 0 0 (cons 0 7577987 (cons 0 0 (cons 3413356 0 nil))))))) <|
  .cons 5 5 (cons 0 2286801 (cons 0 0 (cons 11902355 0 (cons 0 0 (cons 0 7577987 (cons 0 0 (cons 3413356 0 nil))))))) <|
  .nil

noncomputable def n23_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n23_x : Row := nil
noncomputable def n23_p : Row := nil

theorem n23_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n23_t n23_x n23_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n23_1 : checkOne 25 256 260 (cst 67599 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2] n23_t n23_x n23_p n23 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n23_2 : checkOne 25 256 262 (cst 68643 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n23_t n23_x n23_p n23 = true := by decide +kernel

theorem n23_pos {a : ℝ} (h1 : (65 / 64 : ℝ) ≤ a) (h2 : a ≤ (131 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 260) (H := 1) (pipeNums_of_ok n23_n (by norm_num) (by norm_num) (by norm_num)) n23_1 n23_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
