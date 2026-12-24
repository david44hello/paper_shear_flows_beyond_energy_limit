-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 1, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m1i1 : Form :=
  .cons 0 0 (cons 0 2115654 (cons 0 0 (cons 24500405 0 (cons 0 0 (cons 0 38308422 (cons 0 0 (cons 16999065 0 nil))))))) <|
  .cons 0 2 (cons 4333313 0 (cons 0 0 (cons 107463258 0 (cons 0 0 (cons 0 144402918 (cons 0 0 (cons 54877109 0 nil))))))) <|
  .cons 0 3 (cons 38739642 0 (cons 0 0 (cons 0 224357289 (cons 0 0 (cons 316604089 0 (cons 0 0 (cons 0 130935974 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 8420682 (cons 0 0 (cons 25912574 0 (cons 0 0 (cons 0 33235308 (cons 0 0 (cons 15200182 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 3111914 0 (cons 0 0 (cons 0 20009250 (cons 0 0 (cons 31462737 0 (cons 0 0 (cons 0 14596859 nil)))))))) <|
  .cons 1 1 (cons 0 2115654 (cons 0 0 (cons 24500405 0 (cons 0 0 (cons 0 38308422 (cons 0 0 (cons 16999065 0 nil))))))) <|
  .cons 1 2 (cons 0 38739642 (cons 0 0 (cons 224357289 0 (cons 0 0 (cons 0 316604089 (cons 0 0 (cons 130935974 0 nil))))))) <|
  .cons 1 3 (cons 4333313 0 (cons 0 0 (cons 107463258 0 (cons 0 0 (cons 0 144402918 (cons 0 0 (cons 54877109 0 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 3111914 (cons 0 0 (cons 20009250 0 (cons 0 0 (cons 0 31462737 (cons 0 0 (cons 14596859 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 8420682 (cons 0 0 (cons 25912574 0 (cons 0 0 (cons 0 33235308 (cons 0 0 (cons 15200182 0 nil)))))))) <|
  .cons 2 2 (cons 0 6968087 (cons 0 0 (cons 0 143880907 (cons 0 0 (cons 860701885 0 (cons 0 0 (cons 0 477112084 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 36117151 0 (cons 0 0 (cons 0 94895376 (cons 0 0 (cons 36489461 0 (cons 0 0 (cons 15603401 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 1787914 (cons 0 0 (cons 16355351 0 (cons 0 0 (cons 0 16367613 (cons 0 0 (cons 2357718 0 nil)))))))) <|
  .cons 3 3 (cons 0 6968087 (cons 0 0 (cons 0 143880907 (cons 0 0 (cons 860701885 0 (cons 0 0 (cons 0 477112084 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 1787914 0 (cons 0 0 (cons 0 16355351 (cons 0 0 (cons 16367613 0 (cons 0 0 (cons 0 2357718 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 36117151 0 (cons 0 0 (cons 0 94895376 (cons 0 0 (cons 36489461 0 (cons 0 0 (cons 15603401 0 nil)))))))) <|
  .cons 4 4 (cons 0 1514256 (cons 0 0 (cons 5855565 0 (cons 0 0 (cons 0 6810847 (cons 0 0 (cons 4254472 0 nil))))))) <|
  .cons 5 5 (cons 0 1514256 (cons 0 0 (cons 5855565 0 (cons 0 0 (cons 0 6810847 (cons 0 0 (cons 4254472 0 nil))))))) <|
  .nil

noncomputable def m1i1_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m1i1_x : Row := (cons 70789824 0 nil)
noncomputable def m1i1_p : Row := (cons 1106091 0 nil)

theorem m1i1_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m1i1_t m1i1_x m1i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i1_1 : checkOne 20480 8 28 (cst 720 0) 256 14 [45, 27, 22, 18, 20, 16, 18, 15, 16, 13, 14, 11, 11, 10] m1i1_t m1i1_x m1i1_p m1i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i1_2 : checkOne 20480 8 44 (cst 1872 0) 256 14 [45, 37, 41, 33, 20, 16, 13, 10, 11, 9, 9, 6, 6] m1i1_t m1i1_x m1i1_p m1i1 = true := by decide +kernel

theorem m1i1_pos {a : ℝ} (h1 : (7 / 2 : ℝ) ≤ a) (h2 : a ≤ (11 / 2 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 28) (H := 8) (pipeNums_of_ok m1i1_n (by norm_num) (by norm_num) (by norm_num)) m1i1_1 m1i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
