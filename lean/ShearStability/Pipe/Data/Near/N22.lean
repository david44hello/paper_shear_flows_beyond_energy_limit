-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 22
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n66 : Form :=
  .cons 0 0 (cons 21243 0 (cons 0 0 (cons 68655 0 (cons 0 0 (cons 0 15838 (cons 0 0 (cons 0 52455 nil))))))) <|
  .cons 0 2 (cons 116956 0 (cons 0 0 (cons 474127 0 (cons 0 0 (cons 1840015 0 (cons 0 0 (cons 0 2070645 nil))))))) <|
  .cons 0 3 (cons 499518 0 (cons 0 0 (cons 0 4034238 (cons 0 0 (cons 6652900 0 (cons 0 0 (cons 0 3137285 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 10738 (cons 0 0 (cons 0 135719 (cons 0 0 (cons 269965 0 (cons 0 0 (cons 0 137496 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 32661 0 (cons 0 0 (cons 0 239860 (cons 0 0 (cons 378997 0 (cons 0 0 (cons 0 171080 nil)))))))) <|
  .cons 1 1 (cons 21243 0 (cons 0 0 (cons 68655 0 (cons 0 0 (cons 0 15838 (cons 0 0 (cons 0 52455 nil))))))) <|
  .cons 1 2 (cons 0 499518 (cons 0 0 (cons 4034238 0 (cons 0 0 (cons 0 6652900 (cons 0 0 (cons 3137285 0 nil))))))) <|
  .cons 1 3 (cons 116956 0 (cons 0 0 (cons 474127 0 (cons 0 0 (cons 1840015 0 (cons 0 0 (cons 0 2070645 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 32661 (cons 0 0 (cons 239860 0 (cons 0 0 (cons 0 378997 (cons 0 0 (cons 171080 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 10738 (cons 0 0 (cons 0 135719 (cons 0 0 (cons 269965 0 (cons 0 0 (cons 0 137496 nil)))))))) <|
  .cons 2 2 (cons 0 225121 (cons 0 0 (cons 417369 0 (cons 0 0 (cons 15992922 0 (cons 0 0 (cons 0 11816199 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 341295 0 (cons 0 0 (cons 0 2101492 (cons 0 0 (cons 2544534 0 (cons 0 0 (cons 0 933449 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 130511 (cons 0 0 (cons 0 322266 (cons 0 0 (cons 1526383 0 (cons 0 0 (cons 0 1043473 nil)))))))) <|
  .cons 3 3 (cons 0 225121 (cons 0 0 (cons 417369 0 (cons 0 0 (cons 15992922 0 (cons 0 0 (cons 0 11816199 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 130511 0 (cons 0 0 (cons 322266 0 (cons 0 0 (cons 0 1526383 (cons 0 0 (cons 1043473 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 341295 0 (cons 0 0 (cons 0 2101492 (cons 0 0 (cons 2544534 0 (cons 0 0 (cons 0 933449 nil)))))))) <|
  .cons 4 4 (cons 0 9988 (cons 0 0 (cons 66286 0 (cons 0 0 (cons 0 114308 (cons 0 0 (cons 70337 0 nil))))))) <|
  .cons 5 5 (cons 0 9988 (cons 0 0 (cons 66286 0 (cons 0 0 (cons 0 114308 (cons 0 0 (cons 70337 0 nil))))))) <|
  .nil

noncomputable def n66_t : Row := (cons 0 0 (cons 0 16672768 nil))
noncomputable def n66_x : Row := nil
noncomputable def n66_p : Row := nil

theorem n66_n : numsOk 25 16 100 8141 (2 ^ 21) tB nil nil n66_t n66_x n66_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n66_1 : checkOne 25 16 34 (cst 1155 0) 512 14 [50, 42, 35, 29, 32, 27, 30, 24, 27, 30, 24, 27, 22, 24, 20, 16, 18, 14, 11, 10] n66_t n66_x n66_p n66 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n66_2 : checkOne 25 16 36 (cst 1295 0) 512 14 [67, 42, 47, 39, 32, 36, 30, 33, 27, 22, 24, 20, 16, 18, 15, 12, 13, 10, 9] n66_t n66_x n66_p n66 = true := by decide +kernel

theorem n66_pos {a : ℝ} (h1 : (17 / 8 : ℝ) ≤ a) (h2 : a ≤ (9 / 4 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 34) (H := 1) (pipeNums_of_ok n66_n (by norm_num) (by norm_num) (by norm_num)) n66_1 n66_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n67 : Form :=
  .cons 0 0 (cons 12120 0 (cons 0 0 (cons 70123 0 (cons 0 0 (cons 0 43522 (cons 0 0 (cons 0 15606 nil))))))) <|
  .cons 0 2 (cons 97820 0 (cons 0 0 (cons 514882 0 (cons 0 0 (cons 702047 0 (cons 0 0 (cons 0 890115 nil))))))) <|
  .cons 0 3 (cons 449215 0 (cons 0 0 (cons 0 4173998 (cons 0 0 (cons 7171103 0 (cons 0 0 (cons 0 3460527 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 13515 (cons 0 0 (cons 0 53487 (cons 0 0 (cons 117951 0 (cons 0 0 (cons 0 65003 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 34631 0 (cons 0 0 (cons 0 257395 (cons 0 0 (cons 427931 0 (cons 0 0 (cons 0 204613 nil)))))))) <|
  .cons 1 1 (cons 12120 0 (cons 0 0 (cons 70123 0 (cons 0 0 (cons 0 43522 (cons 0 0 (cons 0 15606 nil))))))) <|
  .cons 1 2 (cons 0 449215 (cons 0 0 (cons 4173998 0 (cons 0 0 (cons 0 7171103 (cons 0 0 (cons 3460527 0 nil))))))) <|
  .cons 1 3 (cons 97820 0 (cons 0 0 (cons 514882 0 (cons 0 0 (cons 702047 0 (cons 0 0 (cons 0 890115 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 34631 (cons 0 0 (cons 257395 0 (cons 0 0 (cons 0 427931 (cons 0 0 (cons 204613 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 13515 (cons 0 0 (cons 0 53487 (cons 0 0 (cons 117951 0 (cons 0 0 (cons 0 65003 nil)))))))) <|
  .cons 2 2 (cons 0 315889 (cons 0 0 (cons 93666 0 (cons 0 0 (cons 10635449 0 (cons 0 0 (cons 0 5591086 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 303530 0 (cons 0 0 (cons 0 1488553 (cons 0 0 (cons 1502438 0 (cons 0 0 (cons 0 469664 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 160130 (cons 0 0 (cons 0 206754 (cons 0 0 (cons 1611326 0 (cons 0 0 (cons 0 1221807 nil)))))))) <|
  .cons 3 3 (cons 0 315889 (cons 0 0 (cons 93666 0 (cons 0 0 (cons 10635449 0 (cons 0 0 (cons 0 5591086 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 160130 0 (cons 0 0 (cons 206754 0 (cons 0 0 (cons 0 1611326 (cons 0 0 (cons 1221807 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 303530 0 (cons 0 0 (cons 0 1488553 (cons 0 0 (cons 1502438 0 (cons 0 0 (cons 0 469664 nil)))))))) <|
  .cons 4 4 (cons 0 7721 (cons 0 0 (cons 42155 0 (cons 0 0 (cons 0 74929 (cons 0 0 (cons 52947 0 nil))))))) <|
  .cons 5 5 (cons 0 7721 (cons 0 0 (cons 42155 0 (cons 0 0 (cons 0 74929 (cons 0 0 (cons 52947 0 nil))))))) <|
  .nil

noncomputable def n67_t : Row := (cons 0 0 (cons 0 16672768 nil))
noncomputable def n67_x : Row := nil
noncomputable def n67_p : Row := nil

theorem n67_n : numsOk 25 16 100 8141 (2 ^ 21) tB nil nil n67_t n67_x n67_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n67_1 : checkOne 25 16 36 (cst 1295 0) 512 14 [67, 42, 35, 39, 32, 36, 30, 24, 27, 22, 24, 20, 22, 24, 20, 16, 13, 10, 9] n67_t n67_x n67_p n67 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n67_2 : checkOne 25 16 38 (cst 1443 0) 512 14 [67, 56, 47, 39, 43, 36, 30, 24, 27, 22, 24, 20, 16, 13, 14, 11, 12, 11] n67_t n67_x n67_p n67 = true := by decide +kernel

theorem n67_pos {a : ℝ} (h1 : (9 / 4 : ℝ) ≤ a) (h2 : a ≤ (19 / 8 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 36) (H := 1) (pipeNums_of_ok n67_n (by norm_num) (by norm_num) (by norm_num)) n67_1 n67_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n68 : Form :=
  .cons 0 0 (cons 10225 0 (cons 0 0 (cons 186854 0 (cons 0 0 (cons 0 326101 (cons 0 0 (cons 171353 0 nil))))))) <|
  .cons 0 2 (cons 96444 0 (cons 0 0 (cons 1699560 0 (cons 0 0 (cons 0 2506120 (cons 0 0 (cons 1573644 0 nil))))))) <|
  .cons 0 3 (cons 442860 0 (cons 0 0 (cons 0 2741618 (cons 0 0 (cons 3984704 0 (cons 0 0 (cons 0 1693331 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 49711 (cons 0 0 (cons 62927 0 (cons 0 0 (cons 0 32734 (cons 0 0 (cons 0 1876 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 9222 (cons 0 0 (cons 12488 0 (cons 0 0 (cons 0 5864 (cons 0 0 (cons 1681 0 nil)))))))) <|
  .cons 1 1 (cons 10225 0 (cons 0 0 (cons 186854 0 (cons 0 0 (cons 0 326101 (cons 0 0 (cons 171353 0 nil))))))) <|
  .cons 1 2 (cons 0 442860 (cons 0 0 (cons 2741618 0 (cons 0 0 (cons 0 3984704 (cons 0 0 (cons 1693331 0 nil))))))) <|
  .cons 1 3 (cons 96444 0 (cons 0 0 (cons 1699560 0 (cons 0 0 (cons 0 2506120 (cons 0 0 (cons 1573644 0 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 9222 0 (cons 0 0 (cons 0 12488 (cons 0 0 (cons 5864 0 (cons 0 0 (cons 0 1681 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 49711 (cons 0 0 (cons 62927 0 (cons 0 0 (cons 0 32734 (cons 0 0 (cons 0 1876 nil)))))))) <|
  .cons 2 2 (cons 0 263920 (cons 0 0 (cons 3975345 0 (cons 0 0 (cons 1495173 0 (cons 0 0 (cons 1864803 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 75598 0 (cons 0 0 (cons 0 384456 (cons 0 0 (cons 0 33982 (cons 0 0 (cons 93241 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 27736 (cons 0 0 (cons 335434 0 (cons 0 0 (cons 0 432205 (cons 0 0 (cons 138637 0 nil)))))))) <|
  .cons 3 3 (cons 0 263920 (cons 0 0 (cons 3975345 0 (cons 0 0 (cons 1495173 0 (cons 0 0 (cons 1864803 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 27736 0 (cons 0 0 (cons 0 335434 (cons 0 0 (cons 432205 0 (cons 0 0 (cons 0 138637 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 75598 0 (cons 0 0 (cons 0 384456 (cons 0 0 (cons 0 33982 (cons 0 0 (cons 93241 0 nil)))))))) <|
  .cons 4 4 (cons 0 8027 (cons 0 0 (cons 30981 0 (cons 0 0 (cons 0 23911 (cons 0 0 (cons 12848 0 nil))))))) <|
  .cons 5 5 (cons 0 8027 (cons 0 0 (cons 30981 0 (cons 0 0 (cons 0 23911 (cons 0 0 (cons 12848 0 nil))))))) <|
  .nil

noncomputable def n68_t : Row := (cons 0 0 (cons 0 16672768 nil))
noncomputable def n68_x : Row := nil
noncomputable def n68_p : Row := nil

theorem n68_n : numsOk 25 16 100 8141 (2 ^ 21) tB nil nil n68_t n68_x n68_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n68_1 : checkOne 25 16 38 (cst 1443 0) 512 14 [67, 42, 35, 39, 32, 36, 30, 33, 27, 22, 24, 27, 22, 24, 20, 18, 14] n68_t n68_x n68_p n68 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n68_2 : checkOne 25 16 40 (cst 1599 0) 512 14 [67, 56, 47, 39, 43, 36, 30, 24, 27, 22, 24, 20, 22, 18, 20, 17] n68_t n68_x n68_p n68 = true := by decide +kernel

theorem n68_pos {a : ℝ} (h1 : (19 / 8 : ℝ) ≤ a) (h2 : a ≤ (5 / 2 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 38) (H := 1) (pipeNums_of_ok n68_n (by norm_num) (by norm_num) (by norm_num)) n68_1 n68_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
