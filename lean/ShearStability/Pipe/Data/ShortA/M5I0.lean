-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 5, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m5i0 : Form :=
  .cons 0 0 (cons 0 2022462 (cons 0 0 (cons 3617294 0 (cons 0 0 (cons 2561079 0 (cons 0 0 (cons 0 3702385 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 27748720 0 (cons 0 0 (cons 0 128545169 (cons 0 0 (cons 221791264 0 (cons 0 0 (cons 0 116190385 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 65396272 0 (cons 0 0 (cons 0 255721867 (cons 0 0 (cons 289525997 0 (cons 0 0 (cons 0 99106169 nil)))))))) <|
  .cons 0 4 (cons 0 5250072 (cons 0 0 (cons 16957898 0 (cons 0 0 (cons 0 28033716 (cons 0 0 (cons 15017468 0 nil))))))) <|
  .cons 0 5 (cons 39063 0 (cons 0 0 (cons 109711 0 (cons 0 0 (cons 0 816228 (cons 0 0 (cons 673295 0 nil))))))) <|
  .cons 1 1 (cons 0 2022462 (cons 0 0 (cons 3617294 0 (cons 0 0 (cons 2561079 0 (cons 0 0 (cons 0 3702385 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 65396272 (cons 0 0 (cons 255721867 0 (cons 0 0 (cons 0 289525997 (cons 0 0 (cons 99106169 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 27748720 0 (cons 0 0 (cons 0 128545169 (cons 0 0 (cons 221791264 0 (cons 0 0 (cons 0 116190385 nil)))))))) <|
  .cons 1 4 (cons 0 39063 (cons 0 0 (cons 0 109711 (cons 0 0 (cons 816228 0 (cons 0 0 (cons 0 673295 nil))))))) <|
  .cons 1 5 (cons 0 5250072 (cons 0 0 (cons 16957898 0 (cons 0 0 (cons 0 28033716 (cons 0 0 (cons 15017468 0 nil))))))) <|
  .cons 2 2 (cons 0 25567751 (cons 0 0 (cons 0 250643456 (cons 0 0 (cons 582124582 0 (cons 0 0 (cons 0 191130945 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 7964784 0 (cons 0 0 (cons 0 5775032 (cons 0 0 (cons 0 69010960 (cons 0 0 (cons 59390035 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 6608543 0 (cons 0 0 (cons 30629658 0 (cons 0 0 (cons 0 86104935 (cons 0 0 (cons 49491458 0 nil)))))))) <|
  .cons 3 3 (cons 0 25567751 (cons 0 0 (cons 0 250643456 (cons 0 0 (cons 582124582 0 (cons 0 0 (cons 0 191130945 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 6608543 (cons 0 0 (cons 0 30629658 (cons 0 0 (cons 86104935 0 (cons 0 0 (cons 0 49491458 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 7964784 0 (cons 0 0 (cons 0 5775032 (cons 0 0 (cons 0 69010960 (cons 0 0 (cons 59390035 0 nil)))))))) <|
  .cons 4 4 (cons 0 2628717 (cons 0 0 (cons 0 146936 (cons 0 0 (cons 14068930 0 (cons 0 0 (cons 0 8606660 nil))))))) <|
  .cons 5 5 (cons 0 2628717 (cons 0 0 (cons 0 146936 (cons 0 0 (cons 14068930 0 (cons 0 0 (cons 0 8606660 nil))))))) <|
  .nil

noncomputable def m5i0_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m5i0_x : Row := (cons 70789824 0 nil)
noncomputable def m5i0_p : Row := (cons 1106091 0 nil)

theorem m5i0_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m5i0_t m5i0_x m5i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m5i0_1 : checkHigh 20480 8 5 0 (cst 0 256) 256 14 [60, 37, 30, 24, 20, 16, 13, 14, 15, 11, 9, 7] m5i0_t m5i0_x m5i0_p m5i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m5i0_2 : checkHigh 20480 8 5 32 (cst 768 0) 256 14 [60, 50, 31, 25, 20, 16, 13, 10, 11, 11, 9] m5i0_t m5i0_x m5i0_p m5i0 = true := by decide +kernel

theorem m5i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((5 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m5i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m5i0_1 m5i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
