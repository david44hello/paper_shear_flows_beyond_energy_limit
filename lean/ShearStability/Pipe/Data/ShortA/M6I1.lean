-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 6, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m6i1 : Form :=
  .cons 0 0 (cons 0 1670743 (cons 0 0 (cons 2423304 0 (cons 0 0 (cons 2206182 0 (cons 0 0 (cons 0 2835462 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 81811514 0 (cons 0 0 (cons 0 324545953 (cons 0 0 (cons 479766312 0 (cons 0 0 (cons 0 232216167 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 32453310 0 (cons 0 0 (cons 0 118446005 (cons 0 0 (cons 128430501 0 (cons 0 0 (cons 0 42408542 nil)))))))) <|
  .cons 0 4 (cons 0 6147119 (cons 0 0 (cons 19435817 0 (cons 0 0 (cons 0 26486885 (cons 0 0 (cons 12743325 0 nil))))))) <|
  .cons 0 5 (cons 100993 0 (cons 0 0 (cons 0 411962 (cons 0 0 (cons 40429 0 (cons 0 0 (cons 276620 0 nil))))))) <|
  .cons 1 1 (cons 0 1670743 (cons 0 0 (cons 2423304 0 (cons 0 0 (cons 2206182 0 (cons 0 0 (cons 0 2835462 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 32453310 (cons 0 0 (cons 118446005 0 (cons 0 0 (cons 0 128430501 (cons 0 0 (cons 42408542 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 81811514 0 (cons 0 0 (cons 0 324545953 (cons 0 0 (cons 479766312 0 (cons 0 0 (cons 0 232216167 nil)))))))) <|
  .cons 1 4 (cons 0 100993 (cons 0 0 (cons 411962 0 (cons 0 0 (cons 0 40429 (cons 0 0 (cons 0 276620 nil))))))) <|
  .cons 1 5 (cons 0 6147119 (cons 0 0 (cons 19435817 0 (cons 0 0 (cons 0 26486885 (cons 0 0 (cons 12743325 0 nil))))))) <|
  .cons 2 2 (cons 0 18633307 (cons 0 0 (cons 0 333045880 (cons 0 0 (cons 897467653 0 (cons 0 0 (cons 0 397199364 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 28488354 0 (cons 0 0 (cons 0 64068192 (cons 0 0 (cons 0 28228755 (cons 0 0 (cons 54869346 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 900815 (cons 0 0 (cons 76283483 0 (cons 0 0 (cons 0 149867925 (cons 0 0 (cons 74706025 0 nil)))))))) <|
  .cons 3 3 (cons 0 18633307 (cons 0 0 (cons 0 333045880 (cons 0 0 (cons 897467653 0 (cons 0 0 (cons 0 397199364 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 900815 0 (cons 0 0 (cons 0 76283483 (cons 0 0 (cons 149867925 0 (cons 0 0 (cons 0 74706025 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 28488354 0 (cons 0 0 (cons 0 64068192 (cons 0 0 (cons 0 28228755 (cons 0 0 (cons 54869346 0 nil)))))))) <|
  .cons 4 4 (cons 0 2561204 (cons 0 0 (cons 2074523 0 (cons 0 0 (cons 3661296 0 (cons 0 0 (cons 0 1095093 nil))))))) <|
  .cons 5 5 (cons 0 2561204 (cons 0 0 (cons 2074523 0 (cons 0 0 (cons 3661296 0 (cons 0 0 (cons 0 1095093 nil))))))) <|
  .nil

noncomputable def m6i1_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m6i1_x : Row := (cons 70789824 0 nil)
noncomputable def m6i1_p : Row := (cons 1106091 0 nil)

theorem m6i1_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m6i1_t m6i1_x m6i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m6i1_1 : checkHigh 20480 8 6 32 (cst 448 0) 256 14 [60, 50, 31, 25, 20, 12, 13, 10, 11, 9, 8, 5, 2] m6i1_t m6i1_x m6i1_p m6i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m6i1_2 : checkHigh 20480 8 6 80 (cst 5824 0) 256 14 [60, 50, 42, 26, 21, 12, 9, 9, 9, 6, 6, 6] m6i1_t m6i1_x m6i1_p m6i1 = true := by decide +kernel

theorem m6i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((6 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m6i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m6i1_1 m6i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
