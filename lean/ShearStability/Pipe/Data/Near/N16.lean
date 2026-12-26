-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 16
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n48 : Form :=
  .cons 0 0 (cons 15974956 0 (cons 0 0 (cons 43521663 0 (cons 0 0 (cons 0 40908478 (cons 0 0 (cons 13863798 0 nil))))))) <|
  .cons 0 2 (cons 637065526 0 (cons 0 0 (cons 5156999218 0 (cons 0 0 (cons 375739042 0 (cons 0 0 (cons 0 1089523572 nil))))))) <|
  .cons 0 3 (cons 2374769900 0 (cons 0 0 (cons 0 14466399300 (cons 0 0 (cons 20040242644 0 (cons 0 0 (cons 0 8056773987 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 18755672 (cons 0 0 (cons 0 3707945 (cons 0 0 (cons 13617060 0 (cons 0 0 (cons 0 7621409 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1834118 0 (cons 0 0 (cons 0 19355115 (cons 0 0 (cons 28686284 0 (cons 0 0 (cons 0 11553139 nil)))))))) <|
  .cons 1 1 (cons 15974956 0 (cons 0 0 (cons 43521663 0 (cons 0 0 (cons 0 40908478 (cons 0 0 (cons 13863798 0 nil))))))) <|
  .cons 1 2 (cons 0 2374769900 (cons 0 0 (cons 14466399300 0 (cons 0 0 (cons 0 20040242644 (cons 0 0 (cons 8056773987 0 nil))))))) <|
  .cons 1 3 (cons 637065526 0 (cons 0 0 (cons 5156999218 0 (cons 0 0 (cons 375739042 0 (cons 0 0 (cons 0 1089523572 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1834118 (cons 0 0 (cons 19355115 0 (cons 0 0 (cons 0 28686284 (cons 0 0 (cons 11553139 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 18755672 (cons 0 0 (cons 0 3707945 (cons 0 0 (cons 13617060 0 (cons 0 0 (cons 0 7621409 nil)))))))) <|
  .cons 2 2 (cons 0 24978314707 (cons 0 0 (cons 267255100318 0 (cons 0 0 (cons 252783369084 0 (cons 0 0 (cons 0 115965178634 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 166296461 0 (cons 0 0 (cons 0 3282689153 (cons 0 0 (cons 2114343084 0 (cons 0 0 (cons 0 461701605 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 6165533 (cons 0 0 (cons 41068325 0 (cons 0 0 (cons 542556557 0 (cons 0 0 (cons 0 448026413 nil)))))))) <|
  .cons 3 3 (cons 0 24978314707 (cons 0 0 (cons 267255100318 0 (cons 0 0 (cons 252783369084 0 (cons 0 0 (cons 0 115965178634 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 6165533 0 (cons 0 0 (cons 0 41068325 (cons 0 0 (cons 0 542556557 (cons 0 0 (cons 448026413 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 166296461 0 (cons 0 0 (cons 0 3282689153 (cons 0 0 (cons 2114343084 0 (cons 0 0 (cons 0 461701605 nil)))))))) <|
  .cons 4 4 (cons 0 2302894 (cons 0 0 (cons 11556060 0 (cons 0 0 (cons 0 7918479 (cons 0 0 (cons 3548349 0 nil))))))) <|
  .cons 5 5 (cons 0 2302894 (cons 0 0 (cons 11556060 0 (cons 0 0 (cons 0 7918479 (cons 0 0 (cons 3548349 0 nil))))))) <|
  .nil

noncomputable def n48_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n48_x : Row := nil
noncomputable def n48_p : Row := nil

theorem n48_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n48_t n48_x n48_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n48_1 : checkOne 25 256 310 (cst 96099 0) 512 14 [15, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2] n48_t n48_x n48_p n48 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n48_2 : checkOne 25 256 312 (cst 97343 0) 512 14 [15, 12, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n48_t n48_x n48_p n48 = true := by decide +kernel

theorem n48_pos {a : ℝ} (h1 : (155 / 128 : ℝ) ≤ a) (h2 : a ≤ (39 / 32 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 310) (H := 1) (pipeNums_of_ok n48_n (by norm_num) (by norm_num) (by norm_num)) n48_1 n48_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n49 : Form :=
  .cons 0 0 (cons 4039897 0 (cons 0 0 (cons 12695674 0 (cons 0 0 (cons 0 17093262 (cons 0 0 (cons 8005939 0 nil))))))) <|
  .cons 0 2 (cons 81307076 0 (cons 0 0 (cons 628348351 0 (cons 0 0 (cons 84629562 0 (cons 0 0 (cons 0 202482598 nil))))))) <|
  .cons 0 3 (cons 301890969 0 (cons 0 0 (cons 0 1813402309 (cons 0 0 (cons 2513611571 0 (cons 0 0 (cons 0 1018407790 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 5267866 (cons 0 0 (cons 43329 0 (cons 0 0 (cons 6149114 0 (cons 0 0 (cons 0 4888234 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1163090 0 (cons 0 0 (cons 0 6812708 (cons 0 0 (cons 7943806 0 (cons 0 0 (cons 0 2328935 nil)))))))) <|
  .cons 1 1 (cons 4039897 0 (cons 0 0 (cons 12695674 0 (cons 0 0 (cons 0 17093262 (cons 0 0 (cons 8005939 0 nil))))))) <|
  .cons 1 2 (cons 0 301890969 (cons 0 0 (cons 1813402309 0 (cons 0 0 (cons 0 2513611571 (cons 0 0 (cons 1018407790 0 nil))))))) <|
  .cons 1 3 (cons 81307076 0 (cons 0 0 (cons 628348351 0 (cons 0 0 (cons 84629562 0 (cons 0 0 (cons 0 202482598 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1163090 (cons 0 0 (cons 6812708 0 (cons 0 0 (cons 0 7943806 (cons 0 0 (cons 2328935 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 5267866 (cons 0 0 (cons 43329 0 (cons 0 0 (cons 6149114 0 (cons 0 0 (cons 0 4888234 nil)))))))) <|
  .cons 2 2 (cons 0 1448565303 (cons 0 0 (cons 14213677529 0 (cons 0 0 (cons 24921263789 0 (cons 0 0 (cons 0 15006562591 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 40137085 0 (cons 0 0 (cons 0 508204550 (cons 0 0 (cons 452837891 0 (cons 0 0 (cons 0 160760367 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 26314767 0 (cons 0 0 (cons 0 96892925 (cons 0 0 (cons 159358352 0 (cons 0 0 (cons 0 70260033 nil)))))))) <|
  .cons 3 3 (cons 0 1448565303 (cons 0 0 (cons 14213677529 0 (cons 0 0 (cons 24921263789 0 (cons 0 0 (cons 0 15006562591 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 26314767 (cons 0 0 (cons 96892925 0 (cons 0 0 (cons 0 159358352 (cons 0 0 (cons 70260033 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 40137085 0 (cons 0 0 (cons 0 508204550 (cons 0 0 (cons 452837891 0 (cons 0 0 (cons 0 160760367 nil)))))))) <|
  .cons 4 4 (cons 0 585870 (cons 0 0 (cons 3315272 0 (cons 0 0 (cons 0 3350372 (cons 0 0 (cons 1828004 0 nil))))))) <|
  .cons 5 5 (cons 0 585870 (cons 0 0 (cons 3315272 0 (cons 0 0 (cons 0 3350372 (cons 0 0 (cons 1828004 0 nil))))))) <|
  .nil

noncomputable def n49_t : Row := (cons 0 0 (cons 0 8536457216 nil))
noncomputable def n49_x : Row := nil
noncomputable def n49_p : Row := nil

theorem n49_n : numsOk 25 128 100 8141 (2 ^ 21) tB nil nil n49_t n49_x n49_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n49_1 : checkOne 25 128 156 (cst 24335 0) 512 14 [11, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 1] n49_t n49_x n49_p n49 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n49_2 : checkOne 25 128 158 (cst 24963 0) 512 14 [20, 12, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n49_t n49_x n49_p n49 = true := by decide +kernel

theorem n49_pos {a : ℝ} (h1 : (39 / 32 : ℝ) ≤ a) (h2 : a ≤ (79 / 64 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 156) (H := 1) (pipeNums_of_ok n49_n (by norm_num) (by norm_num) (by norm_num)) n49_1 n49_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n50 : Form :=
  .cons 0 0 (cons 3982166 0 (cons 0 0 (cons 12584494 0 (cons 0 0 (cons 0 16811621 (cons 0 0 (cons 7759804 0 nil))))))) <|
  .cons 0 2 (cons 81190989 0 (cons 0 0 (cons 629217932 0 (cons 0 0 (cons 86641520 0 (cons 0 0 (cons 0 208028485 nil))))))) <|
  .cons 0 3 (cons 300256871 0 (cons 0 0 (cons 0 1808293807 (cons 0 0 (cons 2512377908 0 (cons 0 0 (cons 0 1020205027 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 5185392 (cons 0 0 (cons 0 107852 (cons 0 0 (cons 6281096 0 (cons 0 0 (cons 0 4882346 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1149379 0 (cons 0 0 (cons 0 6793080 (cons 0 0 (cons 7993334 0 (cons 0 0 (cons 0 2383560 nil)))))))) <|
  .cons 1 1 (cons 3982166 0 (cons 0 0 (cons 12584494 0 (cons 0 0 (cons 0 16811621 (cons 0 0 (cons 7759804 0 nil))))))) <|
  .cons 1 2 (cons 0 300256871 (cons 0 0 (cons 1808293807 0 (cons 0 0 (cons 0 2512377908 (cons 0 0 (cons 1020205027 0 nil))))))) <|
  .cons 1 3 (cons 81190989 0 (cons 0 0 (cons 629217932 0 (cons 0 0 (cons 86641520 0 (cons 0 0 (cons 0 208028485 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1149379 (cons 0 0 (cons 6793080 0 (cons 0 0 (cons 0 7993334 (cons 0 0 (cons 2383560 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 5185392 (cons 0 0 (cons 0 107852 (cons 0 0 (cons 6281096 0 (cons 0 0 (cons 0 4882346 nil)))))))) <|
  .cons 2 2 (cons 0 1453631764 (cons 0 0 (cons 14327235889 0 (cons 0 0 (cons 25002967346 0 (cons 0 0 (cons 0 15087396865 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 41084192 0 (cons 0 0 (cons 0 512007069 (cons 0 0 (cons 457067105 0 (cons 0 0 (cons 0 161488318 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 24959184 0 (cons 0 0 (cons 0 93549880 (cons 0 0 (cons 158895816 0 (cons 0 0 (cons 0 71735112 nil)))))))) <|
  .cons 3 3 (cons 0 1453631764 (cons 0 0 (cons 14327235889 0 (cons 0 0 (cons 25002967346 0 (cons 0 0 (cons 0 15087396865 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 24959184 (cons 0 0 (cons 93549880 0 (cons 0 0 (cons 0 158895816 (cons 0 0 (cons 71735112 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 41084192 0 (cons 0 0 (cons 0 512007069 (cons 0 0 (cons 457067105 0 (cons 0 0 (cons 0 161488318 nil)))))))) <|
  .cons 4 4 (cons 0 587317 (cons 0 0 (cons 3318429 0 (cons 0 0 (cons 0 3364410 (cons 0 0 (cons 1830243 0 nil))))))) <|
  .cons 5 5 (cons 0 587317 (cons 0 0 (cons 3318429 0 (cons 0 0 (cons 0 3364410 (cons 0 0 (cons 1830243 0 nil))))))) <|
  .nil

noncomputable def n50_t : Row := (cons 0 0 (cons 0 8536457216 nil))
noncomputable def n50_x : Row := nil
noncomputable def n50_p : Row := nil

theorem n50_n : numsOk 25 128 100 8141 (2 ^ 21) tB nil nil n50_t n50_x n50_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n50_1 : checkOne 25 128 158 (cst 24963 0) 512 14 [15, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2] n50_t n50_x n50_p n50 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n50_2 : checkOne 25 128 160 (cst 25599 0) 512 14 [20, 12, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n50_t n50_x n50_p n50 = true := by decide +kernel

theorem n50_pos {a : ℝ} (h1 : (79 / 64 : ℝ) ≤ a) (h2 : a ≤ (5 / 4 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 158) (H := 1) (pipeNums_of_ok n50_n (by norm_num) (by norm_num) (by norm_num)) n50_1 n50_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
