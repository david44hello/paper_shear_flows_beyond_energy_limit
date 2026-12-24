-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 7, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m7i1 : Form :=
  .cons 0 0 (cons 0 1529214 (cons 0 0 (cons 1478509 0 (cons 0 0 (cons 3502438 0 (cons 0 0 (cons 0 3330874 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 84868037 0 (cons 0 0 (cons 0 335445954 (cons 0 0 (cons 484440638 0 (cons 0 0 (cons 0 229136675 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 24142695 0 (cons 0 0 (cons 0 83419370 (cons 0 0 (cons 84737407 0 (cons 0 0 (cons 0 25438304 nil)))))))) <|
  .cons 0 4 (cons 0 7077979 (cons 0 0 (cons 22622176 0 (cons 0 0 (cons 0 30306959 (cons 0 0 (cons 14240972 0 nil))))))) <|
  .cons 0 5 (cons 70177 0 (cons 0 0 (cons 0 349091 (cons 0 0 (cons 163914 0 (cons 0 0 (cons 118993 0 nil))))))) <|
  .cons 1 1 (cons 0 1529214 (cons 0 0 (cons 1478509 0 (cons 0 0 (cons 3502438 0 (cons 0 0 (cons 0 3330874 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 24142695 (cons 0 0 (cons 83419370 0 (cons 0 0 (cons 0 84737407 (cons 0 0 (cons 25438304 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 84868037 0 (cons 0 0 (cons 0 335445954 (cons 0 0 (cons 484440638 0 (cons 0 0 (cons 0 229136675 nil)))))))) <|
  .cons 1 4 (cons 0 70177 (cons 0 0 (cons 349091 0 (cons 0 0 (cons 0 163914 (cons 0 0 (cons 0 118993 nil))))))) <|
  .cons 1 5 (cons 0 7077979 (cons 0 0 (cons 22622176 0 (cons 0 0 (cons 0 30306959 (cons 0 0 (cons 14240972 0 nil))))))) <|
  .cons 2 2 (cons 0 22063522 (cons 0 0 (cons 0 246596747 (cons 0 0 (cons 600394189 0 (cons 0 0 (cons 0 183775567 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 26846219 0 (cons 0 0 (cons 0 54922435 (cons 0 0 (cons 0 39249729 (cons 0 0 (cons 57060661 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 3351400 (cons 0 0 (cons 85632287 0 (cons 0 0 (cons 0 160182801 (cons 0 0 (cons 78060776 0 nil)))))))) <|
  .cons 3 3 (cons 0 22063522 (cons 0 0 (cons 0 246596747 (cons 0 0 (cons 600394189 0 (cons 0 0 (cons 0 183775567 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 3351400 0 (cons 0 0 (cons 0 85632287 (cons 0 0 (cons 160182801 0 (cons 0 0 (cons 0 78060776 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 26846219 0 (cons 0 0 (cons 0 54922435 (cons 0 0 (cons 0 39249729 (cons 0 0 (cons 57060661 0 nil)))))))) <|
  .cons 4 4 (cons 0 2561460 (cons 0 0 (cons 1852578 0 (cons 0 0 (cons 3439522 0 (cons 0 0 (cons 0 502308 nil))))))) <|
  .cons 5 5 (cons 0 2561460 (cons 0 0 (cons 1852578 0 (cons 0 0 (cons 3439522 0 (cons 0 0 (cons 0 502308 nil))))))) <|
  .nil

noncomputable def m7i1_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m7i1_x : Row := (cons 70789824 0 nil)
noncomputable def m7i1_p : Row := (cons 1106091 0 nil)

theorem m7i1_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m7i1_t m7i1_x m7i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m7i1_1 : checkHigh 20480 8 7 32 (cst 448 0) 256 14 [60, 50, 31, 25, 20, 16, 13, 10, 11, 8, 6, 4, 2] m7i1_t m7i1_x m7i1_p m7i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m7i1_2 : checkHigh 20480 8 7 80 (cst 5824 0) 256 14 [60, 50, 42, 26, 21, 12, 9, 9, 9, 6, 6, 4, 2] m7i1_t m7i1_x m7i1_p m7i1 = true := by decide +kernel

theorem m7i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((7 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m7i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m7i1_1 m7i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
