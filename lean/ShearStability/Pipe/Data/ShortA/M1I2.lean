-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 1, interval 2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m1i2 : Form :=
  .cons 0 0 (cons 0 1848353 (cons 0 0 (cons 10590961 0 (cons 0 0 (cons 0 12722705 (cons 0 0 (cons 4168858 0 nil))))))) <|
  .cons 0 2 (cons 17676102 0 (cons 0 0 (cons 0 27166059 (cons 0 0 (cons 103283455 0 (cons 0 0 (cons 0 86185220 nil))))))) <|
  .cons 0 3 (cons 19651611 0 (cons 0 0 (cons 0 71620286 (cons 0 0 (cons 72170995 0 (cons 0 0 (cons 0 20206165 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 10591844 (cons 0 0 (cons 36618543 0 (cons 0 0 (cons 0 46805880 (cons 0 0 (cons 20672915 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2804431 0 (cons 0 0 (cons 0 13948041 (cons 0 0 (cons 20091138 0 (cons 0 0 (cons 0 8952283 nil)))))))) <|
  .cons 1 1 (cons 0 1848353 (cons 0 0 (cons 10590961 0 (cons 0 0 (cons 0 12722705 (cons 0 0 (cons 4168858 0 nil))))))) <|
  .cons 1 2 (cons 0 19651611 (cons 0 0 (cons 71620286 0 (cons 0 0 (cons 0 72170995 (cons 0 0 (cons 20206165 0 nil))))))) <|
  .cons 1 3 (cons 17676102 0 (cons 0 0 (cons 0 27166059 (cons 0 0 (cons 103283455 0 (cons 0 0 (cons 0 86185220 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2804431 (cons 0 0 (cons 13948041 0 (cons 0 0 (cons 0 20091138 (cons 0 0 (cons 8952283 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 10591844 (cons 0 0 (cons 36618543 0 (cons 0 0 (cons 0 46805880 (cons 0 0 (cons 20672915 0 nil)))))))) <|
  .cons 2 2 (cons 0 8696931 (cons 0 0 (cons 0 293188066 (cons 0 0 (cons 1186963656 0 (cons 0 0 (cons 0 706308372 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 53521299 0 (cons 0 0 (cons 0 139428726 (cons 0 0 (cons 78504150 0 (cons 0 0 (cons 5342983 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 544777 (cons 0 0 (cons 10309571 0 (cons 0 0 (cons 0 4188932 (cons 0 0 (cons 0 5697356 nil)))))))) <|
  .cons 3 3 (cons 0 8696931 (cons 0 0 (cons 0 293188066 (cons 0 0 (cons 1186963656 0 (cons 0 0 (cons 0 706308372 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 544777 0 (cons 0 0 (cons 0 10309571 (cons 0 0 (cons 4188932 0 (cons 0 0 (cons 5697356 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 53521299 0 (cons 0 0 (cons 0 139428726 (cons 0 0 (cons 78504150 0 (cons 0 0 (cons 5342983 0 nil)))))))) <|
  .cons 4 4 (cons 0 1451166 (cons 0 0 (cons 8700923 0 (cons 0 0 (cons 0 15352382 (cons 0 0 (cons 9779719 0 nil))))))) <|
  .cons 5 5 (cons 0 1451166 (cons 0 0 (cons 8700923 0 (cons 0 0 (cons 0 15352382 (cons 0 0 (cons 9779719 0 nil))))))) <|
  .nil

noncomputable def m1i2_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m1i2_x : Row := (cons 70789824 0 nil)
noncomputable def m1i2_p : Row := (cons 1106091 0 nil)

theorem m1i2_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m1i2_t m1i2_x m1i2_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i2_1 : checkOne 20480 8 44 (cst 1680 0) 256 14 [45, 37, 30, 24, 27, 16, 13, 14, 11, 12, 9, 9, 6, 3] m1i2_t m1i2_x m1i2_p m1i2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i2_2 : checkOne 20480 8 76 (cst 5520 0) 256 14 [33, 36, 40, 33, 27, 22, 18, 15, 12, 8, 6, 6] m1i2_t m1i2_x m1i2_p m1i2 = true := by decide +kernel

theorem m1i2_pos {a : ℝ} (h1 : (11 / 2 : ℝ) ≤ a) (h2 : a ≤ (19 / 2 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 44) (H := 16) (pipeNums_of_ok m1i2_n (by norm_num) (by norm_num) (by norm_num)) m1i2_1 m1i2_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
