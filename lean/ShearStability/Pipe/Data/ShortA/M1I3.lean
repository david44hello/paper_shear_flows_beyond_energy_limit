-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 1, interval 3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m1i3 : Form :=
  .cons 0 0 (cons 0 1310795 (cons 0 0 (cons 4821855 0 (cons 0 0 (cons 0 4653392 (cons 0 0 (cons 1527131 0 nil))))))) <|
  .cons 0 2 (cons 35989184 0 (cons 0 0 (cons 0 62984952 (cons 0 0 (cons 51657829 0 (cons 0 0 (cons 0 6020588 nil))))))) <|
  .cons 0 3 (cons 7304274 0 (cons 0 0 (cons 0 15466310 (cons 0 0 (cons 2234661 0 (cons 0 0 (cons 5923681 0 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 11680689 (cons 0 0 (cons 39718877 0 (cons 0 0 (cons 0 47505698 (cons 0 0 (cons 19228950 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 829871 0 (cons 0 0 (cons 0 3862072 (cons 0 0 (cons 5470242 0 (cons 0 0 (cons 0 2442784 nil)))))))) <|
  .cons 1 1 (cons 0 1310795 (cons 0 0 (cons 4821855 0 (cons 0 0 (cons 0 4653392 (cons 0 0 (cons 1527131 0 nil))))))) <|
  .cons 1 2 (cons 0 7304274 (cons 0 0 (cons 15466310 0 (cons 0 0 (cons 0 2234661 (cons 0 0 (cons 0 5923681 nil))))))) <|
  .cons 1 3 (cons 35989184 0 (cons 0 0 (cons 0 62984952 (cons 0 0 (cons 51657829 0 (cons 0 0 (cons 0 6020588 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 829871 (cons 0 0 (cons 3862072 0 (cons 0 0 (cons 0 5470242 (cons 0 0 (cons 2442784 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 11680689 (cons 0 0 (cons 39718877 0 (cons 0 0 (cons 0 47505698 (cons 0 0 (cons 19228950 0 nil)))))))) <|
  .cons 2 2 (cons 0 7830257 (cons 0 0 (cons 0 27906092 (cons 0 0 (cons 0 165458634 (cons 0 0 (cons 532229940 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 60820468 0 (cons 0 0 (cons 0 207281384 (cons 0 0 (cons 231208129 0 (cons 0 0 (cons 0 90547453 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 136379 0 (cons 0 0 (cons 2765047 0 (cons 0 0 (cons 2106727 0 (cons 0 0 (cons 0 5135854 nil)))))))) <|
  .cons 3 3 (cons 0 7830257 (cons 0 0 (cons 0 27906092 (cons 0 0 (cons 0 165458634 (cons 0 0 (cons 532229940 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 136379 (cons 0 0 (cons 0 2765047 (cons 0 0 (cons 0 2106727 (cons 0 0 (cons 5135854 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 60820468 0 (cons 0 0 (cons 0 207281384 (cons 0 0 (cons 231208129 0 (cons 0 0 (cons 0 90547453 nil)))))))) <|
  .cons 4 4 (cons 0 1369961 (cons 0 0 (cons 11282231 0 (cons 0 0 (cons 0 23744972 (cons 0 0 (cons 15509248 0 nil))))))) <|
  .cons 5 5 (cons 0 1369961 (cons 0 0 (cons 11282231 0 (cons 0 0 (cons 0 23744972 (cons 0 0 (cons 15509248 0 nil))))))) <|
  .nil

noncomputable def m1i3_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m1i3_x : Row := (cons 70789824 0 nil)
noncomputable def m1i3_p : Row := (cons 1106091 0 nil)

theorem m1i3_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m1i3_t m1i3_x m1i3_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i3_1 : checkOne 20480 8 76 (cst 5772 0) 256 14 [33, 36, 40, 33, 27, 22, 18, 11, 12, 9, 6, 6, 3] m1i3_t m1i3_x m1i3_p m1i3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i3_2 : checkOne 20480 8 80 (cst 6396 0) 256 14 [33, 36, 40, 33, 27, 22, 18, 15, 12, 8, 6, 4, 2] m1i3_t m1i3_x m1i3_p m1i3 = true := by decide +kernel

theorem m1i3_pos {a : ℝ} (h1 : (19 / 2 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 76) (H := 2) (pipeNums_of_ok m1i3_n (by norm_num) (by norm_num) (by norm_num)) m1i3_1 m1i3_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
