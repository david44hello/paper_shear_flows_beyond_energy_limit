-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 1, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m1i0 : Form :=
  .cons 0 0 (cons 8266850 0 (cons 0 0 (cons 0 20488139 (cons 0 0 (cons 29564871 0 (cons 0 0 (cons 0 16989045 nil))))))) <|
  .cons 0 2 (cons 17155904 0 (cons 0 0 (cons 0 29436022 (cons 0 0 (cons 90910871 0 (cons 0 0 (cons 0 73988969 nil))))))) <|
  .cons 0 3 (cons 88279310 0 (cons 0 0 (cons 0 591126807 (cons 0 0 (cons 953760711 0 (cons 0 0 (cons 0 452176032 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 4953548 (cons 0 0 (cons 20766308 0 (cons 0 0 (cons 0 26261043 (cons 0 0 (cons 10038934 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 19677023 0 (cons 0 0 (cons 0 101552349 (cons 0 0 (cons 157007666 0 (cons 0 0 (cons 0 75261643 nil)))))))) <|
  .cons 1 1 (cons 8266850 0 (cons 0 0 (cons 0 20488139 (cons 0 0 (cons 29564871 0 (cons 0 0 (cons 0 16989045 nil))))))) <|
  .cons 1 2 (cons 0 88279310 (cons 0 0 (cons 591126807 0 (cons 0 0 (cons 0 953760711 (cons 0 0 (cons 452176032 0 nil))))))) <|
  .cons 1 3 (cons 17155904 0 (cons 0 0 (cons 0 29436022 (cons 0 0 (cons 90910871 0 (cons 0 0 (cons 0 73988969 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 19677023 (cons 0 0 (cons 101552349 0 (cons 0 0 (cons 0 157007666 (cons 0 0 (cons 75261643 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 4953548 (cons 0 0 (cons 20766308 0 (cons 0 0 (cons 0 26261043 (cons 0 0 (cons 10038934 0 nil)))))))) <|
  .cons 2 2 (cons 53287570 0 (cons 0 0 (cons 0 362818093 (cons 0 0 (cons 715141899 0 (cons 0 0 (cons 0 231306026 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 56789202 0 (cons 0 0 (cons 0 126104515 (cons 0 0 (cons 62090239 0 (cons 0 0 (cons 3905912 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 12739705 (cons 0 0 (cons 0 60997210 (cons 0 0 (cons 305341333 0 (cons 0 0 (cons 0 231466374 nil)))))))) <|
  .cons 3 3 (cons 53287570 0 (cons 0 0 (cons 0 362818093 (cons 0 0 (cons 715141899 0 (cons 0 0 (cons 0 231306026 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 12739705 0 (cons 0 0 (cons 60997210 0 (cons 0 0 (cons 0 305341333 (cons 0 0 (cons 231466374 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 56789202 0 (cons 0 0 (cons 0 126104515 (cons 0 0 (cons 62090239 0 (cons 0 0 (cons 3905912 0 nil)))))))) <|
  .cons 4 4 (cons 0 517331 (cons 0 0 (cons 1651143 0 (cons 0 0 (cons 0 8682954 (cons 0 0 (cons 9966634 0 nil))))))) <|
  .cons 5 5 (cons 0 517331 (cons 0 0 (cons 1651143 0 (cons 0 0 (cons 0 8682954 (cons 0 0 (cons 9966634 0 nil))))))) <|
  .nil

noncomputable def m1i0_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m1i0_x : Row := (cons 70789824 0 nil)
noncomputable def m1i0_p : Row := (cons 1106091 0 nil)

theorem m1i0_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m1i0_t m1i0_x m1i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i0_1 : checkOne 20480 8 20 (cst 384 0) 256 14 [24, 15, 12, 13, 14, 15, 12, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 13, 9, 7, 3, 3, 1] m1i0_t m1i0_x m1i0_p m1i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i0_2 : checkOne 20480 8 28 (cst 768 0) 256 14 [45, 37, 30, 24, 20, 16, 13, 10, 8, 6, 6, 6, 6, 6, 6, 4, 4, 3, 3, 3] m1i0_t m1i0_x m1i0_p m1i0 = true := by decide +kernel

theorem m1i0_pos {a : ℝ} (h1 : (5 / 2 : ℝ) ≤ a) (h2 : a ≤ (7 / 2 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 20) (H := 4) (pipeNums_of_ok m1i0_n (by norm_num) (by norm_num) (by norm_num)) m1i0_1 m1i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
