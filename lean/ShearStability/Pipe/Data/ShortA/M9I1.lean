-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 9, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m9i1 : Form :=
  .cons 0 0 (cons 0 1427472 (cons 0 0 (cons 786376 0 (cons 0 0 (cons 4201356 0 (cons 0 0 (cons 0 3446088 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 88630332 0 (cons 0 0 (cons 0 341620084 (cons 0 0 (cons 469536774 0 (cons 0 0 (cons 0 212081198 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 15326315 0 (cons 0 0 (cons 0 48538747 (cons 0 0 (cons 43858862 0 (cons 0 0 (cons 0 10633062 nil)))))))) <|
  .cons 0 4 (cons 0 8998312 (cons 0 0 (cons 28519942 0 (cons 0 0 (cons 0 36153000 (cons 0 0 (cons 15996054 0 nil))))))) <|
  .cons 0 5 (cons 41770 0 (cons 0 0 (cons 0 279308 (cons 0 0 (cons 272152 0 (cons 0 0 (cons 0 32764 nil))))))) <|
  .cons 1 1 (cons 0 1427472 (cons 0 0 (cons 786376 0 (cons 0 0 (cons 4201356 0 (cons 0 0 (cons 0 3446088 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 15326315 (cons 0 0 (cons 48538747 0 (cons 0 0 (cons 0 43858862 (cons 0 0 (cons 10633062 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 88630332 0 (cons 0 0 (cons 0 341620084 (cons 0 0 (cons 469536774 0 (cons 0 0 (cons 0 212081198 nil)))))))) <|
  .cons 1 4 (cons 0 41770 (cons 0 0 (cons 279308 0 (cons 0 0 (cons 0 272152 (cons 0 0 (cons 32764 0 nil))))))) <|
  .cons 1 5 (cons 0 8998312 (cons 0 0 (cons 28519942 0 (cons 0 0 (cons 0 36153000 (cons 0 0 (cons 15996054 0 nil))))))) <|
  .cons 2 2 (cons 0 29458054 (cons 0 0 (cons 0 72183764 (cons 0 0 (cons 41408948 0 (cons 0 0 (cons 205863854 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 23187851 0 (cons 0 0 (cons 0 41726406 (cons 0 0 (cons 0 40552830 (cons 0 0 (cons 46556022 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 6064989 (cons 0 0 (cons 91030618 0 (cons 0 0 (cons 0 161013657 (cons 0 0 (cons 76137440 0 nil)))))))) <|
  .cons 3 3 (cons 0 29458054 (cons 0 0 (cons 0 72183764 (cons 0 0 (cons 41408948 0 (cons 0 0 (cons 205863854 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 6064989 0 (cons 0 0 (cons 0 91030618 (cons 0 0 (cons 161013657 0 (cons 0 0 (cons 0 76137440 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 23187851 0 (cons 0 0 (cons 0 41726406 (cons 0 0 (cons 0 40552830 (cons 0 0 (cons 46556022 0 nil)))))))) <|
  .cons 4 4 (cons 0 2596978 (cons 0 0 (cons 1947339 0 (cons 0 0 (cons 1622231 0 (cons 0 0 (cons 1582840 0 nil))))))) <|
  .cons 5 5 (cons 0 2596978 (cons 0 0 (cons 1947339 0 (cons 0 0 (cons 1622231 0 (cons 0 0 (cons 1582840 0 nil))))))) <|
  .nil

noncomputable def m9i1_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m9i1_x : Row := (cons 70789824 0 nil)
noncomputable def m9i1_p : Row := (cons 1106091 0 nil)

theorem m9i1_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m9i1_t m9i1_x m9i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m9i1_1 : checkHigh 20480 8 9 32 (cst 448 0) 256 14 [81, 50, 31, 25, 15, 12, 9, 9, 9, 6, 6, 3] m9i1_t m9i1_x m9i1_p m9i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m9i1_2 : checkHigh 20480 8 9 80 (cst 5824 0) 256 14 [81, 50, 31, 25, 20, 12, 9, 9, 6, 6, 5, 2] m9i1_t m9i1_x m9i1_p m9i1 = true := by decide +kernel

theorem m9i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((9 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m9i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m9i1_1 m9i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
