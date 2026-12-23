-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 21
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n63 : Form :=
  .cons 0 0 (cons 41692 0 (cons 0 0 (cons 91302 0 (cons 0 0 (cons 0 43448 (cons 0 0 (cons 0 66210 nil))))))) <|
  .cons 0 2 (cons 156199 0 (cons 0 0 (cons 464498 0 (cons 0 0 (cons 2714501 0 (cons 0 0 (cons 0 3028981 nil))))))) <|
  .cons 0 3 (cons 573021 0 (cons 0 0 (cons 0 3925433 (cons 0 0 (cons 6252545 0 (cons 0 0 (cons 0 2930204 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 26729 (cons 0 0 (cons 0 169110 (cons 0 0 (cons 378665 0 (cons 0 0 (cons 0 198221 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 39733 0 (cons 0 0 (cons 0 233014 (cons 0 0 (cons 333525 0 (cons 0 0 (cons 0 139892 nil)))))))) <|
  .cons 1 1 (cons 41692 0 (cons 0 0 (cons 91302 0 (cons 0 0 (cons 0 43448 (cons 0 0 (cons 0 66210 nil))))))) <|
  .cons 1 2 (cons 0 573021 (cons 0 0 (cons 3925433 0 (cons 0 0 (cons 0 6252545 (cons 0 0 (cons 2930204 0 nil))))))) <|
  .cons 1 3 (cons 156199 0 (cons 0 0 (cons 464498 0 (cons 0 0 (cons 2714501 0 (cons 0 0 (cons 0 3028981 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 39733 (cons 0 0 (cons 233014 0 (cons 0 0 (cons 0 333525 (cons 0 0 (cons 139892 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 26729 (cons 0 0 (cons 0 169110 (cons 0 0 (cons 378665 0 (cons 0 0 (cons 0 198221 nil)))))))) <|
  .cons 2 2 (cons 0 175508 (cons 0 0 (cons 1119538 0 (cons 0 0 (cons 17664377 0 (cons 0 0 (cons 0 14763438 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 324812 0 (cons 0 0 (cons 0 2193600 (cons 0 0 (cons 2778175 0 (cons 0 0 (cons 0 1059154 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 48387 (cons 0 0 (cons 0 419852 (cons 0 0 (cons 1384443 0 (cons 0 0 (cons 0 879400 nil)))))))) <|
  .cons 3 3 (cons 0 175508 (cons 0 0 (cons 1119538 0 (cons 0 0 (cons 17664377 0 (cons 0 0 (cons 0 14763438 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 48387 0 (cons 0 0 (cons 419852 0 (cons 0 0 (cons 0 1384443 (cons 0 0 (cons 879400 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 324812 0 (cons 0 0 (cons 0 2193600 (cons 0 0 (cons 2778175 0 (cons 0 0 (cons 0 1059154 nil)))))))) <|
  .cons 4 4 (cons 0 10944 (cons 0 0 (cons 78960 0 (cons 0 0 (cons 0 130670 (cons 0 0 (cons 75151 0 nil))))))) <|
  .cons 5 5 (cons 0 10944 (cons 0 0 (cons 78960 0 (cons 0 0 (cons 0 130670 (cons 0 0 (cons 75151 0 nil))))))) <|
  .nil

noncomputable def n63_t : Row := (cons 0 0 (cons 0 16672768 nil))
noncomputable def n63_x : Row := nil
noncomputable def n63_p : Row := nil

theorem n63_n : numsOk 25 16 100 8141 (2 ^ 21) tB nil nil n63_t n63_x n63_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n63_1 : checkOne 25 16 28 (cst 783 0) 512 14 [37, 22, 24, 20, 22, 24, 20, 16, 18, 15, 16, 18, 15, 16, 18, 15, 16, 18, 15, 16, 18, 20, 16, 18, 15, 12, 9, 9, 7, 7] n63_t n63_x n63_p n63 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n63_2 : checkOne 25 16 30 (cst 899 0) 512 14 [50, 42, 35, 39, 32, 27, 30, 24, 27, 22, 18, 20, 16, 13, 14, 11, 12, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 5] n63_t n63_x n63_p n63 = true := by decide +kernel

theorem n63_pos {a : ℝ} (h1 : (7 / 4 : ℝ) ≤ a) (h2 : a ≤ (15 / 8 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 28) (H := 1) (pipeNums_of_ok n63_n (by norm_num) (by norm_num) (by norm_num)) n63_1 n63_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n64 : Form :=
  .cons 0 0 (cons 37771 0 (cons 0 0 (cons 68348 0 (cons 0 0 (cons 0 4949 (cons 0 0 (cons 0 79226 nil))))))) <|
  .cons 0 2 (cons 151400 0 (cons 0 0 (cons 535421 0 (cons 0 0 (cons 2237024 0 (cons 0 0 (cons 0 2605110 nil))))))) <|
  .cons 0 3 (cons 576278 0 (cons 0 0 (cons 0 4081283 (cons 0 0 (cons 6552115 0 (cons 0 0 (cons 0 3074373 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 26397 (cons 0 0 (cons 0 136257 (cons 0 0 (cons 301975 0 (cons 0 0 (cons 0 153546 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 35761 0 (cons 0 0 (cons 0 235924 (cons 0 0 (cons 365602 0 (cons 0 0 (cons 0 165428 nil)))))))) <|
  .cons 1 1 (cons 37771 0 (cons 0 0 (cons 68348 0 (cons 0 0 (cons 0 4949 (cons 0 0 (cons 0 79226 nil))))))) <|
  .cons 1 2 (cons 0 576278 (cons 0 0 (cons 4081283 0 (cons 0 0 (cons 0 6552115 (cons 0 0 (cons 3074373 0 nil))))))) <|
  .cons 1 3 (cons 151400 0 (cons 0 0 (cons 535421 0 (cons 0 0 (cons 2237024 0 (cons 0 0 (cons 0 2605110 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 35761 (cons 0 0 (cons 235924 0 (cons 0 0 (cons 0 365602 (cons 0 0 (cons 165428 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 26397 (cons 0 0 (cons 0 136257 (cons 0 0 (cons 301975 0 (cons 0 0 (cons 0 153546 nil)))))))) <|
  .cons 2 2 (cons 0 120738 (cons 0 0 (cons 963931 0 (cons 0 0 (cons 16011840 0 (cons 0 0 (cons 0 12813262 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 301065 0 (cons 0 0 (cons 0 2042435 (cons 0 0 (cons 2477291 0 (cons 0 0 (cons 0 879868 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 71005 (cons 0 0 (cons 0 344286 (cons 0 0 (cons 1425821 0 (cons 0 0 (cons 0 982128 nil)))))))) <|
  .cons 3 3 (cons 0 120738 (cons 0 0 (cons 963931 0 (cons 0 0 (cons 16011840 0 (cons 0 0 (cons 0 12813262 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 71005 0 (cons 0 0 (cons 344286 0 (cons 0 0 (cons 0 1425821 (cons 0 0 (cons 982128 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 301065 0 (cons 0 0 (cons 0 2042435 (cons 0 0 (cons 2477291 0 (cons 0 0 (cons 0 879868 nil)))))))) <|
  .cons 4 4 (cons 0 9894 (cons 0 0 (cons 69246 0 (cons 0 0 (cons 0 114619 (cons 0 0 (cons 67721 0 nil))))))) <|
  .cons 5 5 (cons 0 9894 (cons 0 0 (cons 69246 0 (cons 0 0 (cons 0 114619 (cons 0 0 (cons 67721 0 nil))))))) <|
  .nil

noncomputable def n64_t : Row := (cons 0 0 (cons 0 16672768 nil))
noncomputable def n64_x : Row := nil
noncomputable def n64_p : Row := nil

theorem n64_n : numsOk 25 16 100 8141 (2 ^ 21) tB nil nil n64_t n64_x n64_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n64_1 : checkOne 25 16 30 (cst 899 0) 512 14 [50, 31, 25, 27, 22, 24, 20, 22, 24, 20, 22, 18, 20, 22, 18, 20, 22, 18, 20, 16, 13, 10, 11, 9, 8] n64_t n64_x n64_p n64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n64_2 : checkOne 25 16 32 (cst 1023 0) 512 14 [50, 42, 35, 39, 32, 36, 30, 33, 27, 22, 18, 20, 16, 13, 14, 11, 12, 13, 10, 8, 9, 9, 6, 7] n64_t n64_x n64_p n64 = true := by decide +kernel

theorem n64_pos {a : ℝ} (h1 : (15 / 8 : ℝ) ≤ a) (h2 : a ≤ (2 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 30) (H := 1) (pipeNums_of_ok n64_n (by norm_num) (by norm_num) (by norm_num)) n64_1 n64_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n65 : Form :=
  .cons 0 0 (cons 30718 0 (cons 0 0 (cons 65367 0 (cons 0 0 (cons 0 3795 (cons 0 0 (cons 0 70813 nil))))))) <|
  .cons 0 2 (cons 137461 0 (cons 0 0 (cons 530183 0 (cons 0 0 (cons 2072425 0 (cons 0 0 (cons 0 2405730 nil))))))) <|
  .cons 0 3 (cons 550505 0 (cons 0 0 (cons 0 4064365 (cons 0 0 (cons 6577586 0 (cons 0 0 (cons 0 3087837 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 19436 (cons 0 0 (cons 0 138121 (cons 0 0 (cons 291385 0 (cons 0 0 (cons 0 147847 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 33505 0 (cons 0 0 (cons 0 236652 (cons 0 0 (cons 372398 0 (cons 0 0 (cons 0 168960 nil)))))))) <|
  .cons 1 1 (cons 30718 0 (cons 0 0 (cons 65367 0 (cons 0 0 (cons 0 3795 (cons 0 0 (cons 0 70813 nil))))))) <|
  .cons 1 2 (cons 0 550505 (cons 0 0 (cons 4064365 0 (cons 0 0 (cons 0 6577586 (cons 0 0 (cons 3087837 0 nil))))))) <|
  .cons 1 3 (cons 137461 0 (cons 0 0 (cons 530183 0 (cons 0 0 (cons 2072425 0 (cons 0 0 (cons 0 2405730 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 33505 (cons 0 0 (cons 236652 0 (cons 0 0 (cons 0 372398 (cons 0 0 (cons 168960 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 19436 (cons 0 0 (cons 0 138121 (cons 0 0 (cons 291385 0 (cons 0 0 (cons 0 147847 nil)))))))) <|
  .cons 2 2 (cons 0 138482 (cons 0 0 (cons 765393 0 (cons 0 0 (cons 16204712 0 (cons 0 0 (cons 0 12650792 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 317033 0 (cons 0 0 (cons 0 2101389 (cons 0 0 (cons 2562240 0 (cons 0 0 (cons 0 923907 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 96282 (cons 0 0 (cons 0 339496 (cons 0 0 (cons 1483000 0 (cons 0 0 (cons 0 1018828 nil)))))))) <|
  .cons 3 3 (cons 0 138482 (cons 0 0 (cons 765393 0 (cons 0 0 (cons 16204712 0 (cons 0 0 (cons 0 12650792 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 96282 0 (cons 0 0 (cons 339496 0 (cons 0 0 (cons 0 1483000 (cons 0 0 (cons 1018828 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 317033 0 (cons 0 0 (cons 0 2101389 (cons 0 0 (cons 2562240 0 (cons 0 0 (cons 0 923907 nil)))))))) <|
  .cons 4 4 (cons 0 9943 (cons 0 0 (cons 68745 0 (cons 0 0 (cons 0 116364 (cons 0 0 (cons 69941 0 nil))))))) <|
  .cons 5 5 (cons 0 9943 (cons 0 0 (cons 68745 0 (cons 0 0 (cons 0 116364 (cons 0 0 (cons 69941 0 nil))))))) <|
  .nil

noncomputable def n65_t : Row := (cons 0 0 (cons 0 16672768 nil))
noncomputable def n65_x : Row := nil
noncomputable def n65_p : Row := nil

theorem n65_n : numsOk 25 16 100 8141 (2 ^ 21) tB nil nil n65_t n65_x n65_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n65_1 : checkOne 25 16 32 (cst 1023 0) 512 14 [50, 31, 34, 28, 31, 25, 27, 22, 24, 27, 22, 24, 20, 22, 18, 20, 16, 18, 15, 12, 9, 9, 8] n65_t n65_x n65_p n65 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n65_2 : checkOne 25 16 34 (cst 1155 0) 512 14 [67, 42, 47, 39, 32, 36, 30, 33, 27, 22, 18, 20, 16, 13, 14, 11, 12, 9, 9, 8, 7] n65_t n65_x n65_p n65 = true := by decide +kernel

theorem n65_pos {a : ℝ} (h1 : (2 : ℝ) ≤ a) (h2 : a ≤ (17 / 8 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 32) (H := 1) (pipeNums_of_ok n65_n (by norm_num) (by norm_num) (by norm_num)) n65_1 n65_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
