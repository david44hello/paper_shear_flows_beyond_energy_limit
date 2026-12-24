-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 2, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m2i0 : Form :=
  .cons 0 0 (cons 0 3746574 (cons 0 0 (cons 17712199 0 (cons 0 0 (cons 0 20624395 (cons 0 0 (cons 8935255 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 7061901 0 (cons 0 0 (cons 0 57964540 (cons 0 0 (cons 152832506 0 (cons 0 0 (cons 0 97417215 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 68161062 0 (cons 0 0 (cons 0 418670518 (cons 0 0 (cons 513005208 0 (cons 0 0 (cons 0 161609085 nil)))))))) <|
  .cons 0 4 (cons 0 5253429 (cons 0 0 (cons 13910239 0 (cons 0 0 (cons 0 10072145 (cons 0 0 (cons 0 932905 nil))))))) <|
  .cons 0 5 (cons 0 60209 (cons 0 0 (cons 2549305 0 (cons 0 0 (cons 0 9171798 (cons 0 0 (cons 6703934 0 nil))))))) <|
  .cons 1 1 (cons 0 3746574 (cons 0 0 (cons 17712199 0 (cons 0 0 (cons 0 20624395 (cons 0 0 (cons 8935255 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 68161062 (cons 0 0 (cons 418670518 0 (cons 0 0 (cons 0 513005208 (cons 0 0 (cons 161609085 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 7061901 0 (cons 0 0 (cons 0 57964540 (cons 0 0 (cons 152832506 0 (cons 0 0 (cons 0 97417215 nil)))))))) <|
  .cons 1 4 (cons 60209 0 (cons 0 0 (cons 0 2549305 (cons 0 0 (cons 9171798 0 (cons 0 0 (cons 0 6703934 nil))))))) <|
  .cons 1 5 (cons 0 5253429 (cons 0 0 (cons 13910239 0 (cons 0 0 (cons 0 10072145 (cons 0 0 (cons 0 932905 nil))))))) <|
  .cons 2 2 (cons 0 83581525 (cons 0 0 (cons 5189474 0 (cons 0 0 (cons 511899079 0 (cons 0 0 (cons 0 286511929 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 2798986 0 (cons 0 0 (cons 0 4332184 (cons 0 0 (cons 0 33143390 (cons 0 0 (cons 31664937 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 14910300 (cons 0 0 (cons 0 16649024 (cons 0 0 (cons 46662264 0 (cons 0 0 (cons 0 13103497 nil)))))))) <|
  .cons 3 3 (cons 0 83581525 (cons 0 0 (cons 5189474 0 (cons 0 0 (cons 511899079 0 (cons 0 0 (cons 0 286511929 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 14910300 0 (cons 0 0 (cons 16649024 0 (cons 0 0 (cons 0 46662264 (cons 0 0 (cons 13103497 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 2798986 0 (cons 0 0 (cons 0 4332184 (cons 0 0 (cons 0 33143390 (cons 0 0 (cons 31664937 0 nil)))))))) <|
  .cons 4 4 (cons 0 3978031 (cons 0 0 (cons 10344832 0 (cons 0 0 (cons 0 6408034 (cons 0 0 (cons 3059945 0 nil))))))) <|
  .cons 5 5 (cons 0 3978031 (cons 0 0 (cons 10344832 0 (cons 0 0 (cons 0 6408034 (cons 0 0 (cons 3059945 0 nil))))))) <|
  .nil

noncomputable def m2i0_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m2i0_x : Row := (cons 70789824 0 nil)
noncomputable def m2i0_p : Row := (cons 1106091 0 nil)

theorem m2i0_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m2i0_t m2i0_x m2i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i0_1 : checkHigh 20480 8 2 0 (cst 0 16) 256 14 [13, 14, 15, 16, 18, 15, 16, 13, 14, 15, 16, 13, 10, 11, 12, 13, 10, 8, 7, 7] m2i0_t m2i0_x m2i0_p m2i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i0_2 : checkHigh 20480 8 2 8 (cst 48 0) 256 14 [13, 14, 15, 16, 18, 15, 16, 18, 20, 16, 13, 14, 11, 12, 13, 10, 8, 7, 7] m2i0_t m2i0_x m2i0_p m2i0 = true := by decide +kernel

theorem m2i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (1 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 4) (pipeNums_of_ok m2i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i0_1 m2i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
