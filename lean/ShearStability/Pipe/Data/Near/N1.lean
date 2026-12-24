-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n3 : Form :=
  .cons 0 0 (cons 95673 0 (cons 0 0 (cons 0 117048 (cons 0 0 (cons 528743 0 (cons 0 0 (cons 0 451603 nil))))))) <|
  .cons 0 2 (cons 91757 0 (cons 0 0 (cons 0 144810 (cons 0 0 (cons 1826668 0 (cons 0 0 (cons 0 1566449 nil))))))) <|
  .cons 0 3 (cons 668132 0 (cons 0 0 (cons 0 5272819 (cons 0 0 (cons 8151114 0 (cons 0 0 (cons 0 3597410 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 45566 (cons 0 0 (cons 0 25882 (cons 0 0 (cons 0 61177 (cons 0 0 (cons 103002 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 12980 0 (cons 0 0 (cons 0 73578 (cons 0 0 (cons 117115 0 (cons 0 0 (cons 0 57676 nil)))))))) <|
  .cons 1 1 (cons 95673 0 (cons 0 0 (cons 0 117048 (cons 0 0 (cons 528743 0 (cons 0 0 (cons 0 451603 nil))))))) <|
  .cons 1 2 (cons 0 668132 (cons 0 0 (cons 5272819 0 (cons 0 0 (cons 0 8151114 (cons 0 0 (cons 3597410 0 nil))))))) <|
  .cons 1 3 (cons 91757 0 (cons 0 0 (cons 0 144810 (cons 0 0 (cons 1826668 0 (cons 0 0 (cons 0 1566449 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 12980 (cons 0 0 (cons 73578 0 (cons 0 0 (cons 0 117115 (cons 0 0 (cons 57676 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 45566 (cons 0 0 (cons 0 25882 (cons 0 0 (cons 0 61177 (cons 0 0 (cons 103002 0 nil)))))))) <|
  .cons 2 2 (cons 0 451422 (cons 0 0 (cons 2049998 0 (cons 0 0 (cons 1304988 0 (cons 0 0 (cons 0 56125 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 45524 0 (cons 0 0 (cons 0 229484 (cons 0 0 (cons 0 189316 (cons 0 0 (cons 297939 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 200507 (cons 0 0 (cons 628660 0 (cons 0 0 (cons 0 295501 (cons 0 0 (cons 0 103254 nil)))))))) <|
  .cons 3 3 (cons 0 451422 (cons 0 0 (cons 2049998 0 (cons 0 0 (cons 1304988 0 (cons 0 0 (cons 0 56125 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 200507 0 (cons 0 0 (cons 0 628660 (cons 0 0 (cons 295501 0 (cons 0 0 (cons 103254 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 45524 0 (cons 0 0 (cons 0 229484 (cons 0 0 (cons 0 189316 (cons 0 0 (cons 297939 0 nil)))))))) <|
  .cons 4 4 (cons 0 7925 (cons 0 0 (cons 20710 0 (cons 0 0 (cons 20325 0 (cons 0 0 (cons 0 17429 nil))))))) <|
  .cons 5 5 (cons 0 7925 (cons 0 0 (cons 20710 0 (cons 0 0 (cons 20325 0 (cons 0 0 (cons 0 17429 nil))))))) <|
  .nil

noncomputable def n3_t : Row := (cons 0 0 (cons 0 16672768 nil))
noncomputable def n3_x : Row := nil
noncomputable def n3_p : Row := nil

theorem n3_n : numsOk 25 16 100 8141 (2 ^ 21) tB nil nil n3_t n3_x n3_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n3_1 : checkOne 25 16 6 (cst 35 0) 512 14 [37, 30, 24, 20, 22, 18, 20, 22, 18, 20, 16, 18, 15, 12, 13, 10, 11, 12, 13, 10, 11, 12, 13, 14, 11, 12, 13, 14, 11, 12, 9, 9, 7, 3] n3_t n3_x n3_p n3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n3_2 : checkOne 25 16 8 (cst 63 0) 512 14 [37, 30, 33, 27, 30, 33, 27, 30, 24, 20, 16, 13, 14, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 8] n3_t n3_x n3_p n3 = true := by decide +kernel

theorem n3_pos {a : ℝ} (h1 : (3 / 8 : ℝ) ≤ a) (h2 : a ≤ (1 / 2 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 6) (H := 1) (pipeNums_of_ok n3_n (by norm_num) (by norm_num) (by norm_num)) n3_1 n3_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n4 : Form :=
  .cons 0 0 (cons 96184 0 (cons 0 0 (cons 0 55054 (cons 0 0 (cons 357616 0 (cons 0 0 (cons 0 345822 nil))))))) <|
  .cons 0 2 (cons 118131 0 (cons 0 0 (cons 0 16682 (cons 0 0 (cons 1768729 0 (cons 0 0 (cons 0 1620364 nil))))))) <|
  .cons 0 3 (cons 690655 0 (cons 0 0 (cons 0 5205459 (cons 0 0 (cons 8313109 0 (cons 0 0 (cons 0 3861072 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 66370 (cons 0 0 (cons 32209 0 (cons 0 0 (cons 0 81503 (cons 0 0 (cons 87000 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 16825 0 (cons 0 0 (cons 0 89219 (cons 0 0 (cons 144031 0 (cons 0 0 (cons 0 73143 nil)))))))) <|
  .cons 1 1 (cons 96184 0 (cons 0 0 (cons 0 55054 (cons 0 0 (cons 357616 0 (cons 0 0 (cons 0 345822 nil))))))) <|
  .cons 1 2 (cons 0 690655 (cons 0 0 (cons 5205459 0 (cons 0 0 (cons 0 8313109 (cons 0 0 (cons 3861072 0 nil))))))) <|
  .cons 1 3 (cons 118131 0 (cons 0 0 (cons 0 16682 (cons 0 0 (cons 1768729 0 (cons 0 0 (cons 0 1620364 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 16825 (cons 0 0 (cons 89219 0 (cons 0 0 (cons 0 144031 (cons 0 0 (cons 73143 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 66370 (cons 0 0 (cons 32209 0 (cons 0 0 (cons 0 81503 (cons 0 0 (cons 87000 0 nil)))))))) <|
  .cons 2 2 (cons 0 379423 (cons 0 0 (cons 1557667 0 (cons 0 0 (cons 3189301 0 (cons 0 0 (cons 0 1401055 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 48903 0 (cons 0 0 (cons 0 288133 (cons 0 0 (cons 0 111869 (cons 0 0 (cons 258253 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 133396 (cons 0 0 (cons 483989 0 (cons 0 0 (cons 0 126785 (cons 0 0 (cons 0 198177 nil)))))))) <|
  .cons 3 3 (cons 0 379423 (cons 0 0 (cons 1557667 0 (cons 0 0 (cons 3189301 0 (cons 0 0 (cons 0 1401055 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 133396 0 (cons 0 0 (cons 0 483989 (cons 0 0 (cons 126785 0 (cons 0 0 (cons 198177 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 48903 0 (cons 0 0 (cons 0 288133 (cons 0 0 (cons 0 111869 (cons 0 0 (cons 258253 0 nil)))))))) <|
  .cons 4 4 (cons 0 7436 (cons 0 0 (cons 20054 0 (cons 0 0 (cons 14848 0 (cons 0 0 (cons 0 11938 nil))))))) <|
  .cons 5 5 (cons 0 7436 (cons 0 0 (cons 20054 0 (cons 0 0 (cons 14848 0 (cons 0 0 (cons 0 11938 nil))))))) <|
  .nil

noncomputable def n4_t : Row := (cons 0 0 (cons 0 16672768 nil))
noncomputable def n4_x : Row := nil
noncomputable def n4_p : Row := nil

theorem n4_n : numsOk 25 16 100 8141 (2 ^ 21) tB nil nil n4_t n4_x n4_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n4_1 : checkOne 25 16 8 (cst 63 0) 512 14 [20, 16, 18, 15, 16, 13, 14, 11, 12, 13, 10, 11, 12, 13, 14, 15, 12, 9, 9, 9, 9, 9, 6, 6, 6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 13, 10, 11, 12, 13, 14, 11, 12, 9, 9, 9, 6, 5, 2] n4_t n4_x n4_p n4 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n4_2 : checkOne 25 16 10 (cst 99 0) 512 14 [37, 30, 24, 27, 30, 24, 27, 30, 24, 20, 16, 13, 14, 11, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5] n4_t n4_x n4_p n4 = true := by decide +kernel

theorem n4_pos {a : ℝ} (h1 : (1 / 2 : ℝ) ≤ a) (h2 : a ≤ (5 / 8 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 8) (H := 1) (pipeNums_of_ok n4_n (by norm_num) (by norm_num) (by norm_num)) n4_1 n4_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n5 : Form :=
  .cons 0 0 (cons 319722 0 (cons 0 0 (cons 735353 0 (cons 0 0 (cons 0 404280 (cons 0 0 (cons 0 195083 nil))))))) <|
  .cons 0 2 (cons 899973 0 (cons 0 0 (cons 3566478 0 (cons 0 0 (cons 11428048 0 (cons 0 0 (cons 0 11057404 nil))))))) <|
  .cons 0 3 (cons 4727227 0 (cons 0 0 (cons 0 32959273 (cons 0 0 (cons 50381641 0 (cons 0 0 (cons 0 22719543 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 394119 (cons 0 0 (cons 144893 0 (cons 0 0 (cons 0 6857 (cons 0 0 (cons 17174 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 96422 0 (cons 0 0 (cons 0 457505 (cons 0 0 (cons 600762 0 (cons 0 0 (cons 0 246274 nil)))))))) <|
  .cons 1 1 (cons 319722 0 (cons 0 0 (cons 735353 0 (cons 0 0 (cons 0 404280 (cons 0 0 (cons 0 195083 nil))))))) <|
  .cons 1 2 (cons 0 4727227 (cons 0 0 (cons 32959273 0 (cons 0 0 (cons 0 50381641 (cons 0 0 (cons 22719543 0 nil))))))) <|
  .cons 1 3 (cons 899973 0 (cons 0 0 (cons 3566478 0 (cons 0 0 (cons 11428048 0 (cons 0 0 (cons 0 11057404 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 96422 (cons 0 0 (cons 457505 0 (cons 0 0 (cons 0 600762 (cons 0 0 (cons 246274 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 394119 (cons 0 0 (cons 144893 0 (cons 0 0 (cons 0 6857 (cons 0 0 (cons 17174 0 nil)))))))) <|
  .cons 2 2 (cons 0 8567309 (cons 0 0 (cons 38322607 0 (cons 0 0 (cons 69319619 0 (cons 0 0 (cons 0 44154464 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 448264 0 (cons 0 0 (cons 0 4399077 (cons 0 0 (cons 1881965 0 (cons 0 0 (cons 560249 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 2593 0 (cons 0 0 (cons 599035 0 (cons 0 0 (cons 1200215 0 (cons 0 0 (cons 0 1592992 nil)))))))) <|
  .cons 3 3 (cons 0 8567309 (cons 0 0 (cons 38322607 0 (cons 0 0 (cons 69319619 0 (cons 0 0 (cons 0 44154464 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 2593 (cons 0 0 (cons 0 599035 (cons 0 0 (cons 0 1200215 (cons 0 0 (cons 1592992 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 448264 0 (cons 0 0 (cons 0 4399077 (cons 0 0 (cons 1881965 0 (cons 0 0 (cons 560249 0 nil)))))))) <|
  .cons 4 4 (cons 0 30605 (cons 0 0 (cons 143848 0 (cons 0 0 (cons 0 60305 (cons 0 0 (cons 24294 0 nil))))))) <|
  .cons 5 5 (cons 0 30605 (cons 0 0 (cons 143848 0 (cons 0 0 (cons 0 60305 (cons 0 0 (cons 24294 0 nil))))))) <|
  .nil

noncomputable def n5_t : Row := (cons 0 0 (cons 0 133382144 nil))
noncomputable def n5_x : Row := nil
noncomputable def n5_p : Row := nil

theorem n5_n : numsOk 25 32 100 8141 (2 ^ 21) tB nil nil n5_t n5_x n5_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n5_1 : checkOne 25 32 20 (cst 399 0) 512 14 [27, 16, 18, 15, 12, 13, 14, 11, 12, 13, 14, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 13, 14, 11, 12, 9, 9, 9, 9, 9, 6, 6, 6, 6, 4, 2] n5_t n5_x n5_p n5 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n5_2 : checkOne 25 32 22 (cst 483 0) 512 14 [37, 22, 18, 20, 16, 18, 20, 22, 18, 20, 16, 18, 15, 16, 13, 10, 11, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] n5_t n5_x n5_p n5 = true := by decide +kernel

theorem n5_pos {a : ℝ} (h1 : (5 / 8 : ℝ) ≤ a) (h2 : a ≤ (11 / 16 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 20) (H := 1) (pipeNums_of_ok n5_n (by norm_num) (by norm_num) (by norm_num)) n5_1 n5_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
