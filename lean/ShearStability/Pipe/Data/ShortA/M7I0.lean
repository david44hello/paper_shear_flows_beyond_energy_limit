-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 7, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m7i0 : Form :=
  .cons 0 0 (cons 0 1721505 (cons 0 0 (cons 2054571 0 (cons 0 0 (cons 3167218 0 (cons 0 0 (cons 0 3166961 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 27010067 0 (cons 0 0 (cons 0 110795068 (cons 0 0 (cons 166744557 0 (cons 0 0 (cons 0 78775439 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 32890038 0 (cons 0 0 (cons 0 112456626 (cons 0 0 (cons 110919526 0 (cons 0 0 (cons 0 31306673 nil)))))))) <|
  .cons 0 4 (cons 0 7181831 (cons 0 0 (cons 24067391 0 (cons 0 0 (cons 0 34748641 (cons 0 0 (cons 16418969 0 nil))))))) <|
  .cons 0 5 (cons 23592 0 (cons 0 0 (cons 0 96884 (cons 0 0 (cons 0 58941 (cons 0 0 (cons 135536 0 nil))))))) <|
  .cons 1 1 (cons 0 1721505 (cons 0 0 (cons 2054571 0 (cons 0 0 (cons 3167218 0 (cons 0 0 (cons 0 3166961 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 32890038 (cons 0 0 (cons 112456626 0 (cons 0 0 (cons 0 110919526 (cons 0 0 (cons 31306673 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 27010067 0 (cons 0 0 (cons 0 110795068 (cons 0 0 (cons 166744557 0 (cons 0 0 (cons 0 78775439 nil)))))))) <|
  .cons 1 4 (cons 0 23592 (cons 0 0 (cons 96884 0 (cons 0 0 (cons 58941 0 (cons 0 0 (cons 0 135536 nil))))))) <|
  .cons 1 5 (cons 0 7181831 (cons 0 0 (cons 24067391 0 (cons 0 0 (cons 0 34748641 (cons 0 0 (cons 16418969 0 nil))))))) <|
  .cons 2 2 (cons 0 31332290 (cons 0 0 (cons 0 94233620 (cons 0 0 (cons 102534206 0 (cons 0 0 (cons 135083946 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 15902748 0 (cons 0 0 (cons 0 61605536 (cons 0 0 (cons 49205449 0 (cons 0 0 (cons 0 12105731 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 1746803 (cons 0 0 (cons 84451115 0 (cons 0 0 (cons 0 164329636 (cons 0 0 (cons 81768760 0 nil)))))))) <|
  .cons 3 3 (cons 0 31332290 (cons 0 0 (cons 0 94233620 (cons 0 0 (cons 102534206 0 (cons 0 0 (cons 135083946 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 1746803 0 (cons 0 0 (cons 0 84451115 (cons 0 0 (cons 164329636 0 (cons 0 0 (cons 0 81768760 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 15902748 0 (cons 0 0 (cons 0 61605536 (cons 0 0 (cons 49205449 0 (cons 0 0 (cons 0 12105731 nil)))))))) <|
  .cons 4 4 (cons 0 2695196 (cons 0 0 (cons 597272 0 (cons 0 0 (cons 9537182 0 (cons 0 0 (cons 0 4236399 nil))))))) <|
  .cons 5 5 (cons 0 2695196 (cons 0 0 (cons 597272 0 (cons 0 0 (cons 9537182 0 (cons 0 0 (cons 0 4236399 nil))))))) <|
  .nil

noncomputable def m7i0_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m7i0_x : Row := (cons 70789824 0 nil)
noncomputable def m7i0_p : Row := (cons 1106091 0 nil)

theorem m7i0_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m7i0_t m7i0_x m7i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m7i0_1 : checkHigh 20480 8 7 0 (cst 0 256) 256 14 [60, 50, 31, 25, 20, 16, 13, 10, 11, 11, 6, 3] m7i0_t m7i0_x m7i0_p m7i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m7i0_2 : checkHigh 20480 8 7 32 (cst 768 0) 256 14 [81, 50, 31, 25, 15, 12, 13, 10, 10, 6, 3] m7i0_t m7i0_x m7i0_p m7i0 = true := by decide +kernel

theorem m7i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((7 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m7i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m7i0_1 m7i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
