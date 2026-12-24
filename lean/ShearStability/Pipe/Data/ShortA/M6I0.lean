-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 6, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m6i0 : Form :=
  .cons 0 0 (cons 0 1785038 (cons 0 0 (cons 2258179 0 (cons 0 0 (cons 3805975 0 (cons 0 0 (cons 0 3889100 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 27276089 0 (cons 0 0 (cons 0 118927794 (cons 0 0 (cons 193142772 0 (cons 0 0 (cons 0 97098548 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 44323532 0 (cons 0 0 (cons 0 161086742 (cons 0 0 (cons 169434921 0 (cons 0 0 (cons 0 52594095 nil)))))))) <|
  .cons 0 4 (cons 0 6165392 (cons 0 0 (cons 20586179 0 (cons 0 0 (cons 0 32142904 (cons 0 0 (cons 16325578 0 nil))))))) <|
  .cons 0 5 (cons 29757 0 (cons 0 0 (cons 15662 0 (cons 0 0 (cons 0 424610 (cons 0 0 (cons 384437 0 nil))))))) <|
  .cons 1 1 (cons 0 1785038 (cons 0 0 (cons 2258179 0 (cons 0 0 (cons 3805975 0 (cons 0 0 (cons 0 3889100 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 44323532 (cons 0 0 (cons 161086742 0 (cons 0 0 (cons 0 169434921 (cons 0 0 (cons 52594095 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 27276089 0 (cons 0 0 (cons 0 118927794 (cons 0 0 (cons 193142772 0 (cons 0 0 (cons 0 97098548 nil)))))))) <|
  .cons 1 4 (cons 0 29757 (cons 0 0 (cons 0 15662 (cons 0 0 (cons 424610 0 (cons 0 0 (cons 0 384437 nil))))))) <|
  .cons 1 5 (cons 0 6165392 (cons 0 0 (cons 20586179 0 (cons 0 0 (cons 0 32142904 (cons 0 0 (cons 16325578 0 nil))))))) <|
  .cons 2 2 (cons 0 28219441 (cons 0 0 (cons 0 172633141 (cons 0 0 (cons 339190299 0 (cons 0 0 (cons 0 25471737 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 9560147 0 (cons 0 0 (cons 0 17415677 (cons 0 0 (cons 0 40306555 (cons 0 0 (cons 40254230 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 581479 0 (cons 0 0 (cons 74178166 0 (cons 0 0 (cons 0 154552926 (cons 0 0 (cons 80152898 0 nil)))))))) <|
  .cons 3 3 (cons 0 28219441 (cons 0 0 (cons 0 172633141 (cons 0 0 (cons 339190299 0 (cons 0 0 (cons 0 25471737 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 581479 (cons 0 0 (cons 0 74178166 (cons 0 0 (cons 154552926 0 (cons 0 0 (cons 0 80152898 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 9560147 0 (cons 0 0 (cons 0 17415677 (cons 0 0 (cons 0 40306555 (cons 0 0 (cons 40254230 0 nil)))))))) <|
  .cons 4 4 (cons 0 2577650 (cons 0 0 (cons 0 766876 (cons 0 0 (cons 14189552 0 (cons 0 0 (cons 0 7889806 nil))))))) <|
  .cons 5 5 (cons 0 2577650 (cons 0 0 (cons 0 766876 (cons 0 0 (cons 14189552 0 (cons 0 0 (cons 0 7889806 nil))))))) <|
  .nil

noncomputable def m6i0_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m6i0_x : Row := (cons 70789824 0 nil)
noncomputable def m6i0_p : Row := (cons 1106091 0 nil)

theorem m6i0_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m6i0_t m6i0_x m6i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m6i0_1 : checkHigh 20480 8 6 0 (cst 0 256) 256 14 [60, 50, 31, 25, 20, 16, 13, 14, 11, 9, 7] m6i0_t m6i0_x m6i0_p m6i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m6i0_2 : checkHigh 20480 8 6 32 (cst 768 0) 256 14 [60, 50, 31, 25, 20, 16, 13, 10, 11, 11, 6, 3] m6i0_t m6i0_x m6i0_p m6i0 = true := by decide +kernel

theorem m6i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((6 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m6i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m6i0_1 m6i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
