-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 10, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m10i1 : Form :=
  .cons 0 0 (cons 0 1431566 (cons 0 0 (cons 793208 0 (cons 0 0 (cons 4015600 0 (cons 0 0 (cons 0 3267100 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 89352294 0 (cons 0 0 (cons 0 338460031 (cons 0 0 (cons 453742150 0 (cons 0 0 (cons 0 200327393 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 12850407 0 (cons 0 0 (cons 0 39450234 (cons 0 0 (cons 34066473 0 (cons 0 0 (cons 0 7456263 nil)))))))) <|
  .cons 0 4 (cons 0 9960886 (cons 0 0 (cons 31143633 0 (cons 0 0 (cons 0 38196790 (cons 0 0 (cons 16332955 0 nil))))))) <|
  .cons 0 5 (cons 33980 0 (cons 0 0 (cons 0 247544 (cons 0 0 (cons 274589 0 (cons 0 0 (cons 0 59733 nil))))))) <|
  .cons 1 1 (cons 0 1431566 (cons 0 0 (cons 793208 0 (cons 0 0 (cons 4015600 0 (cons 0 0 (cons 0 3267100 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 12850407 (cons 0 0 (cons 39450234 0 (cons 0 0 (cons 0 34066473 (cons 0 0 (cons 7456263 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 89352294 0 (cons 0 0 (cons 0 338460031 (cons 0 0 (cons 453742150 0 (cons 0 0 (cons 0 200327393 nil)))))))) <|
  .cons 1 4 (cons 0 33980 (cons 0 0 (cons 247544 0 (cons 0 0 (cons 0 274589 (cons 0 0 (cons 59733 0 nil))))))) <|
  .cons 1 5 (cons 0 9960886 (cons 0 0 (cons 31143633 0 (cons 0 0 (cons 0 38196790 (cons 0 0 (cons 16332955 0 nil))))))) <|
  .cons 2 2 (cons 0 33246741 (cons 0 0 (cons 12019867 0 (cons 0 0 (cons 0 214188014 (cons 0 0 (cons 379494170 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 21761160 0 (cons 0 0 (cons 0 40320565 (cons 0 0 (cons 0 28995919 (cons 0 0 (cons 34096643 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 6770150 (cons 0 0 (cons 90636214 0 (cons 0 0 (cons 0 157411345 (cons 0 0 (cons 73614317 0 nil)))))))) <|
  .cons 3 3 (cons 0 33246741 (cons 0 0 (cons 12019867 0 (cons 0 0 (cons 0 214188014 (cons 0 0 (cons 379494170 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 6770150 0 (cons 0 0 (cons 0 90636214 (cons 0 0 (cons 157411345 0 (cons 0 0 (cons 0 73614317 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 21761160 0 (cons 0 0 (cons 0 40320565 (cons 0 0 (cons 0 28995919 (cons 0 0 (cons 34096643 0 nil)))))))) <|
  .cons 4 4 (cons 0 2633914 (cons 0 0 (cons 2364520 0 (cons 0 0 (cons 0 227464 (cons 0 0 (cons 3223645 0 nil))))))) <|
  .cons 5 5 (cons 0 2633914 (cons 0 0 (cons 2364520 0 (cons 0 0 (cons 0 227464 (cons 0 0 (cons 3223645 0 nil))))))) <|
  .nil

noncomputable def m10i1_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m10i1_x : Row := (cons 70789824 0 nil)
noncomputable def m10i1_p : Row := (cons 1106091 0 nil)

theorem m10i1_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m10i1_t m10i1_x m10i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m10i1_1 : checkHigh 20480 8 10 32 (cst 448 0) 256 14 [81, 50, 31, 25, 15, 12, 9, 9, 9, 6, 4, 3, 2] m10i1_t m10i1_x m10i1_p m10i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m10i1_2 : checkHigh 20480 8 10 80 (cst 5824 0) 256 14 [81, 50, 31, 25, 20, 12, 9, 9, 6, 6, 5, 2] m10i1_t m10i1_x m10i1_p m10i1 = true := by decide +kernel

theorem m10i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((10 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m10i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m10i1_1 m10i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
