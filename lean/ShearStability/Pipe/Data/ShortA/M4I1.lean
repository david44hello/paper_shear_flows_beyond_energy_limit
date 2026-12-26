-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 4, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m4i1 : Form :=
  .cons 0 0 (cons 0 2322227 (cons 0 0 (cons 6792351 0 (cons 0 0 (cons 0 4477767 (cons 0 0 (cons 133438 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 73353512 0 (cons 0 0 (cons 0 278247520 (cons 0 0 (cons 421396424 0 (cons 0 0 (cons 0 211613323 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 64878659 0 (cons 0 0 (cons 0 263348217 (cons 0 0 (cons 317635663 0 (cons 0 0 (cons 0 119117550 nil)))))))) <|
  .cons 0 4 (cons 0 4542893 (cons 0 0 (cons 13681792 0 (cons 0 0 (cons 0 18232354 (cons 0 0 (cons 8788559 0 nil))))))) <|
  .cons 0 5 (cons 281773 0 (cons 0 0 (cons 0 1069246 (cons 0 0 (cons 192008 0 (cons 0 0 (cons 610600 0 nil))))))) <|
  .cons 1 1 (cons 0 2322227 (cons 0 0 (cons 6792351 0 (cons 0 0 (cons 0 4477767 (cons 0 0 (cons 133438 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 64878659 (cons 0 0 (cons 263348217 0 (cons 0 0 (cons 0 317635663 (cons 0 0 (cons 119117550 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 73353512 0 (cons 0 0 (cons 0 278247520 (cons 0 0 (cons 421396424 0 (cons 0 0 (cons 0 211613323 nil)))))))) <|
  .cons 1 4 (cons 0 281773 (cons 0 0 (cons 1069246 0 (cons 0 0 (cons 0 192008 (cons 0 0 (cons 0 610600 nil))))))) <|
  .cons 1 5 (cons 0 4542893 (cons 0 0 (cons 13681792 0 (cons 0 0 (cons 0 18232354 (cons 0 0 (cons 8788559 0 nil))))))) <|
  .cons 2 2 (cons 0 12480339 (cons 0 0 (cons 0 448720352 (cons 0 0 (cons 1376784022 0 (cons 0 0 (cons 0 767048149 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 29366646 0 (cons 0 0 (cons 0 70220268 (cons 0 0 (cons 0 9641882 (cons 0 0 (cons 44478989 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 9149715 0 (cons 0 0 (cons 8053627 0 (cons 0 0 (cons 0 42373971 (cons 0 0 (cons 25639286 0 nil)))))))) <|
  .cons 3 3 (cons 0 12480339 (cons 0 0 (cons 0 448720352 (cons 0 0 (cons 1376784022 0 (cons 0 0 (cons 0 767048149 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 9149715 (cons 0 0 (cons 0 8053627 (cons 0 0 (cons 42373971 0 (cons 0 0 (cons 0 25639286 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 29366646 0 (cons 0 0 (cons 0 70220268 (cons 0 0 (cons 0 9641882 (cons 0 0 (cons 44478989 0 nil)))))))) <|
  .cons 4 4 (cons 0 2646507 (cons 0 0 (cons 2676226 0 (cons 0 0 (cons 4214382 0 (cons 0 0 (cons 0 2420945 nil))))))) <|
  .cons 5 5 (cons 0 2646507 (cons 0 0 (cons 2676226 0 (cons 0 0 (cons 4214382 0 (cons 0 0 (cons 0 2420945 nil))))))) <|
  .nil

noncomputable def m4i1_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m4i1_x : Row := (cons 70789824 0 nil)
noncomputable def m4i1_p : Row := (cons 1106091 0 nil)

theorem m4i1_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m4i1_t m4i1_x m4i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m4i1_1 : checkHigh 20480 8 4 32 (cst 448 0) 256 14 [45, 37, 30, 24, 20, 16, 13, 10, 11, 9, 9, 9, 9, 10, 4] m4i1_t m4i1_x m4i1_p m4i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m4i1_2 : checkHigh 20480 8 4 80 (cst 5824 0) 256 14 [45, 50, 42, 35, 21, 17, 13, 10, 8, 8, 7] m4i1_t m4i1_x m4i1_p m4i1 = true := by decide +kernel

theorem m4i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((4 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m4i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m4i1_1 m4i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
