-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 2, interval 4
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m2i4 : Form :=
  .cons 0 0 (cons 0 963820 (cons 0 0 (cons 4244 0 (cons 0 0 (cons 4661498 0 (cons 0 0 (cons 0 3435007 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 83330343 0 (cons 0 0 (cons 0 277996658 (cons 0 0 (cons 379043349 0 (cons 0 0 (cons 0 172007349 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 12979230 0 (cons 0 0 (cons 0 47819950 (cons 0 0 (cons 49934958 0 (cons 0 0 (cons 0 15089137 nil)))))))) <|
  .cons 0 4 (cons 0 2977028 (cons 0 0 (cons 9058785 0 (cons 0 0 (cons 0 10802617 (cons 0 0 (cons 4386545 0 nil))))))) <|
  .cons 0 5 (cons 10656 0 (cons 0 0 (cons 0 533972 (cons 0 0 (cons 880340 0 (cons 0 0 (cons 0 353886 nil))))))) <|
  .cons 1 1 (cons 0 963820 (cons 0 0 (cons 4244 0 (cons 0 0 (cons 4661498 0 (cons 0 0 (cons 0 3435007 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 12979230 (cons 0 0 (cons 47819950 0 (cons 0 0 (cons 0 49934958 (cons 0 0 (cons 15089137 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 83330343 0 (cons 0 0 (cons 0 277996658 (cons 0 0 (cons 379043349 0 (cons 0 0 (cons 0 172007349 nil)))))))) <|
  .cons 1 4 (cons 0 10656 (cons 0 0 (cons 533972 0 (cons 0 0 (cons 0 880340 (cons 0 0 (cons 353886 0 nil))))))) <|
  .cons 1 5 (cons 0 2977028 (cons 0 0 (cons 9058785 0 (cons 0 0 (cons 0 10802617 (cons 0 0 (cons 4386545 0 nil))))))) <|
  .cons 2 2 (cons 0 12816132 (cons 0 0 (cons 0 132703863 (cons 0 0 (cons 439486286 0 (cons 0 0 (cons 0 46318966 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 54962136 0 (cons 0 0 (cons 0 182919866 (cons 0 0 (cons 184488877 0 (cons 0 0 (cons 0 64336434 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 1196615 0 (cons 0 0 (cons 29610149 0 (cons 0 0 (cons 0 63391946 (cons 0 0 (cons 32672331 0 nil)))))))) <|
  .cons 3 3 (cons 0 12816132 (cons 0 0 (cons 0 132703863 (cons 0 0 (cons 439486286 0 (cons 0 0 (cons 0 46318966 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 1196615 (cons 0 0 (cons 0 29610149 (cons 0 0 (cons 63391946 0 (cons 0 0 (cons 0 32672331 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 54962136 0 (cons 0 0 (cons 0 182919866 (cons 0 0 (cons 184488877 0 (cons 0 0 (cons 0 64336434 nil)))))))) <|
  .cons 4 4 (cons 0 1843253 (cons 0 0 (cons 9567607 0 (cons 0 0 (cons 0 17595060 (cons 0 0 (cons 11615916 0 nil))))))) <|
  .cons 5 5 (cons 0 1843253 (cons 0 0 (cons 9567607 0 (cons 0 0 (cons 0 17595060 (cons 0 0 (cons 11615916 0 nil))))))) <|
  .nil

noncomputable def m2i4_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m2i4_x : Row := (cons 70789824 0 nil)
noncomputable def m2i4_p : Row := (cons 1106091 0 nil)

theorem m2i4_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m2i4_t m2i4_x m2i4_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i4_1 : checkHigh 20480 8 2 64 (cst 4032 0) 256 14 [33, 36, 40, 33, 27, 22, 13, 10, 11, 9, 9, 6, 5, 2] m2i4_t m2i4_x m2i4_p m2i4 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i4_2 : checkHigh 20480 8 2 80 (cst 6336 0) 256 14 [33, 36, 40, 33, 27, 22, 13, 14, 11, 9, 9, 6, 3] m2i4_t m2i4_x m2i4_p m2i4 = true := by decide +kernel

theorem m2i4_pos {a : ℝ} (h1 : (8 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 64) (H := 8) (pipeNums_of_ok m2i4_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i4_1 m2i4_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
