-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 10
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n30 : Form :=
  .cons 0 0 (cons 17813776 0 (cons 0 0 (cons 46725662 0 (cons 0 0 (cons 0 43759807 (cons 0 0 (cons 17098678 0 nil))))))) <|
  .cons 0 2 (cons 628338650 0 (cons 0 0 (cons 4999441155 0 (cons 0 0 (cons 675111102 0 (cons 0 0 (cons 0 1064326087 nil))))))) <|
  .cons 0 3 (cons 2462563722 0 (cons 0 0 (cons 0 14753741353 (cons 0 0 (cons 20040996187 0 (cons 0 0 (cons 0 7884726518 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 20851841 (cons 0 0 (cons 0 2570917 (cons 0 0 (cons 12109898 0 (cons 0 0 (cons 0 7951221 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2049649 0 (cons 0 0 (cons 0 19320966 (cons 0 0 (cons 26711923 0 (cons 0 0 (cons 0 9854274 nil)))))))) <|
  .cons 1 1 (cons 17813776 0 (cons 0 0 (cons 46725662 0 (cons 0 0 (cons 0 43759807 (cons 0 0 (cons 17098678 0 nil))))))) <|
  .cons 1 2 (cons 0 2462563722 (cons 0 0 (cons 14753741353 0 (cons 0 0 (cons 0 20040996187 (cons 0 0 (cons 7884726518 0 nil))))))) <|
  .cons 1 3 (cons 628338650 0 (cons 0 0 (cons 4999441155 0 (cons 0 0 (cons 675111102 0 (cons 0 0 (cons 0 1064326087 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2049649 (cons 0 0 (cons 19320966 0 (cons 0 0 (cons 0 26711923 (cons 0 0 (cons 9854274 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 20851841 (cons 0 0 (cons 0 2570917 (cons 0 0 (cons 12109898 0 (cons 0 0 (cons 0 7951221 nil)))))))) <|
  .cons 2 2 (cons 0 25287026487 (cons 0 0 (cons 253065106642 0 (cons 0 0 (cons 246531751226 0 (cons 0 0 (cons 0 115322998473 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 115675924 0 (cons 0 0 (cons 0 3129135233 (cons 0 0 (cons 1982884402 0 (cons 0 0 (cons 0 469099000 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 53909807 0 (cons 0 0 (cons 0 125998300 (cons 0 0 (cons 555214470 0 (cons 0 0 (cons 0 353214677 nil)))))))) <|
  .cons 3 3 (cons 0 25287026487 (cons 0 0 (cons 253065106642 0 (cons 0 0 (cons 246531751226 0 (cons 0 0 (cons 0 115322998473 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 53909807 (cons 0 0 (cons 125998300 0 (cons 0 0 (cons 0 555214470 (cons 0 0 (cons 353214677 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 115675924 0 (cons 0 0 (cons 0 3129135233 (cons 0 0 (cons 1982884402 0 (cons 0 0 (cons 0 469099000 nil)))))))) <|
  .cons 4 4 (cons 0 2292065 (cons 0 0 (cons 11823812 0 (cons 0 0 (cons 0 7747452 (cons 0 0 (cons 3496339 0 nil))))))) <|
  .cons 5 5 (cons 0 2292065 (cons 0 0 (cons 11823812 0 (cons 0 0 (cons 0 7747452 (cons 0 0 (cons 3496339 0 nil))))))) <|
  .nil

noncomputable def n30_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n30_x : Row := nil
noncomputable def n30_p : Row := nil

theorem n30_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n30_t n30_x n30_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n30_1 : checkOne 25 256 274 (cst 75075 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2] n30_t n30_x n30_p n30 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n30_2 : checkOne 25 256 276 (cst 76175 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n30_t n30_x n30_p n30 = true := by decide +kernel

theorem n30_pos {a : ℝ} (h1 : (137 / 128 : ℝ) ≤ a) (h2 : a ≤ (69 / 64 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 274) (H := 1) (pipeNums_of_ok n30_n (by norm_num) (by norm_num) (by norm_num)) n30_1 n30_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n31 : Form :=
  .cons 0 0 (cons 17721151 0 (cons 0 0 (cons 46490369 0 (cons 0 0 (cons 0 43557954 (cons 0 0 (cons 16898179 0 nil))))))) <|
  .cons 0 2 (cons 629526965 0 (cons 0 0 (cons 5009200950 0 (cons 0 0 (cons 659089952 0 (cons 0 0 (cons 0 1066862154 nil))))))) <|
  .cons 0 3 (cons 2458827447 0 (cons 0 0 (cons 0 14743433164 (cons 0 0 (cons 20046014139 0 (cons 0 0 (cons 0 7894495754 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 20737906 (cons 0 0 (cons 0 2615858 (cons 0 0 (cons 12199224 0 (cons 0 0 (cons 0 7941638 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2043204 0 (cons 0 0 (cons 0 19345482 (cons 0 0 (cons 26829428 0 (cons 0 0 (cons 0 9937837 nil)))))))) <|
  .cons 1 1 (cons 17721151 0 (cons 0 0 (cons 46490369 0 (cons 0 0 (cons 0 43557954 (cons 0 0 (cons 16898179 0 nil))))))) <|
  .cons 1 2 (cons 0 2458827447 (cons 0 0 (cons 14743433164 0 (cons 0 0 (cons 0 20046014139 (cons 0 0 (cons 7894495754 0 nil))))))) <|
  .cons 1 3 (cons 629526965 0 (cons 0 0 (cons 5009200950 0 (cons 0 0 (cons 659089952 0 (cons 0 0 (cons 0 1066862154 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2043204 (cons 0 0 (cons 19345482 0 (cons 0 0 (cons 0 26829428 (cons 0 0 (cons 9937837 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 20737906 (cons 0 0 (cons 0 2615858 (cons 0 0 (cons 12199224 0 (cons 0 0 (cons 0 7941638 nil)))))))) <|
  .cons 2 2 (cons 0 25230921488 (cons 0 0 (cons 253729427297 0 (cons 0 0 (cons 247240531031 0 (cons 0 0 (cons 0 115567896562 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 118514950 0 (cons 0 0 (cons 0 3140107726 (cons 0 0 (cons 1993658395 0 (cons 0 0 (cons 0 470173343 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 51022456 0 (cons 0 0 (cons 0 118889559 (cons 0 0 (cons 555435077 0 (cons 0 0 (cons 0 357479056 nil)))))))) <|
  .cons 3 3 (cons 0 25230921488 (cons 0 0 (cons 253729427297 0 (cons 0 0 (cons 247240531031 0 (cons 0 0 (cons 0 115567896562 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 51022456 (cons 0 0 (cons 118889559 0 (cons 0 0 (cons 0 555435077 (cons 0 0 (cons 357479056 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 118514950 0 (cons 0 0 (cons 0 3140107726 (cons 0 0 (cons 1993658395 0 (cons 0 0 (cons 0 470173343 nil)))))))) <|
  .cons 4 4 (cons 0 2292787 (cons 0 0 (cons 11811587 0 (cons 0 0 (cons 0 7766882 (cons 0 0 (cons 3505078 0 nil))))))) <|
  .cons 5 5 (cons 0 2292787 (cons 0 0 (cons 11811587 0 (cons 0 0 (cons 0 7766882 (cons 0 0 (cons 3505078 0 nil))))))) <|
  .nil

noncomputable def n31_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n31_x : Row := nil
noncomputable def n31_p : Row := nil

theorem n31_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n31_t n31_x n31_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n31_1 : checkOne 25 256 276 (cst 76175 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2] n31_t n31_x n31_p n31 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n31_2 : checkOne 25 256 278 (cst 77283 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n31_t n31_x n31_p n31 = true := by decide +kernel

theorem n31_pos {a : ℝ} (h1 : (69 / 64 : ℝ) ≤ a) (h2 : a ≤ (139 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 276) (H := 1) (pipeNums_of_ok n31_n (by norm_num) (by norm_num) (by norm_num)) n31_1 n31_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n32 : Form :=
  .cons 0 0 (cons 17627080 0 (cons 0 0 (cons 46262773 0 (cons 0 0 (cons 0 43360784 (cons 0 0 (cons 16699104 0 nil))))))) <|
  .cons 0 2 (cons 630623901 0 (cons 0 0 (cons 5018812608 0 (cons 0 0 (cons 643043583 0 (cons 0 0 (cons 0 1069301396 nil))))))) <|
  .cons 0 3 (cons 2454921236 0 (cons 0 0 (cons 0 14732338982 (cons 0 0 (cons 20050367510 0 (cons 0 0 (cons 0 7904254719 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 20623540 (cons 0 0 (cons 0 2663569 (cons 0 0 (cons 12287882 0 (cons 0 0 (cons 0 7930518 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2036119 0 (cons 0 0 (cons 0 19367124 (cons 0 0 (cons 26946010 0 (cons 0 0 (cons 0 10022916 nil)))))))) <|
  .cons 1 1 (cons 17627080 0 (cons 0 0 (cons 46262773 0 (cons 0 0 (cons 0 43360784 (cons 0 0 (cons 16699104 0 nil))))))) <|
  .cons 1 2 (cons 0 2454921236 (cons 0 0 (cons 14732338982 0 (cons 0 0 (cons 0 20050367510 (cons 0 0 (cons 7904254719 0 nil))))))) <|
  .cons 1 3 (cons 630623901 0 (cons 0 0 (cons 5018812608 0 (cons 0 0 (cons 643043583 0 (cons 0 0 (cons 0 1069301396 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2036119 (cons 0 0 (cons 19367124 0 (cons 0 0 (cons 0 26946010 (cons 0 0 (cons 10022916 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 20623540 (cons 0 0 (cons 0 2663569 (cons 0 0 (cons 12287882 0 (cons 0 0 (cons 0 7930518 nil)))))))) <|
  .cons 2 2 (cons 0 25180403014 (cons 0 0 (cons 254411375895 0 (cons 0 0 (cons 247900573376 0 (cons 0 0 (cons 0 115783849200 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 121356284 0 (cons 0 0 (cons 0 3150780919 (cons 0 0 (cons 2003983447 0 (cons 0 0 (cons 0 471039682 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 48078909 0 (cons 0 0 (cons 0 111482696 (cons 0 0 (cons 555502802 0 (cons 0 0 (cons 0 361857485 nil)))))))) <|
  .cons 3 3 (cons 0 25180403014 (cons 0 0 (cons 254411375895 0 (cons 0 0 (cons 247900573376 0 (cons 0 0 (cons 0 115783849200 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 48078909 (cons 0 0 (cons 111482696 0 (cons 0 0 (cons 0 555502802 (cons 0 0 (cons 361857485 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 121356284 0 (cons 0 0 (cons 0 3150780919 (cons 0 0 (cons 2003983447 0 (cons 0 0 (cons 0 471039682 nil)))))))) <|
  .cons 4 4 (cons 0 2293498 (cons 0 0 (cons 11799044 0 (cons 0 0 (cons 0 7785017 (cons 0 0 (cons 3513010 0 nil))))))) <|
  .cons 5 5 (cons 0 2293498 (cons 0 0 (cons 11799044 0 (cons 0 0 (cons 0 7785017 (cons 0 0 (cons 3513010 0 nil))))))) <|
  .nil

noncomputable def n32_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n32_x : Row := nil
noncomputable def n32_p : Row := nil

theorem n32_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n32_t n32_x n32_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n32_1 : checkOne 25 256 278 (cst 77283 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2] n32_t n32_x n32_p n32 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n32_2 : checkOne 25 256 280 (cst 78399 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n32_t n32_x n32_p n32 = true := by decide +kernel

theorem n32_pos {a : ℝ} (h1 : (139 / 128 : ℝ) ≤ a) (h2 : a ≤ (35 / 32 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 278) (H := 1) (pipeNums_of_ok n32_n (by norm_num) (by norm_num) (by norm_num)) n32_1 n32_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
