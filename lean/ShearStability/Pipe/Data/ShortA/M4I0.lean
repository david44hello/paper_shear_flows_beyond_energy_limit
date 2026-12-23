-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 4, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m4i0 : Form :=
  .cons 0 0 (cons 0 2485606 (cons 0 0 (cons 6656240 0 (cons 0 0 (cons 0 1755954 (cons 0 0 (cons 0 1937465 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 26301400 0 (cons 0 0 (cons 0 133793456 (cons 0 0 (cons 244624043 0 (cons 0 0 (cons 0 132329110 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 101619653 0 (cons 0 0 (cons 0 433563888 (cons 0 0 (cons 527527219 0 (cons 0 0 (cons 0 195475796 nil)))))))) <|
  .cons 0 4 (cons 0 4430575 (cons 0 0 (cons 12801046 0 (cons 0 0 (cons 0 20522405 (cons 0 0 (cons 11074215 0 nil))))))) <|
  .cons 0 5 (cons 75777 0 (cons 0 0 (cons 0 7175 (cons 0 0 (cons 0 956049 (cons 0 0 (cons 893668 0 nil))))))) <|
  .cons 1 1 (cons 0 2485606 (cons 0 0 (cons 6656240 0 (cons 0 0 (cons 0 1755954 (cons 0 0 (cons 0 1937465 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 101619653 (cons 0 0 (cons 433563888 0 (cons 0 0 (cons 0 527527219 (cons 0 0 (cons 195475796 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 26301400 0 (cons 0 0 (cons 0 133793456 (cons 0 0 (cons 244624043 0 (cons 0 0 (cons 0 132329110 nil)))))))) <|
  .cons 1 4 (cons 0 75777 (cons 0 0 (cons 7175 0 (cons 0 0 (cons 956049 0 (cons 0 0 (cons 0 893668 nil))))))) <|
  .cons 1 5 (cons 0 4430575 (cons 0 0 (cons 12801046 0 (cons 0 0 (cons 0 20522405 (cons 0 0 (cons 11074215 0 nil))))))) <|
  .cons 2 2 (cons 0 18905587 (cons 0 0 (cons 0 362685896 (cons 0 0 (cons 898414048 0 (cons 0 0 (cons 0 399887474 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 7538045 0 (cons 0 0 (cons 0 6600598 (cons 0 0 (cons 0 66268441 (cons 0 0 (cons 59110218 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 15916849 0 (cons 0 0 (cons 0 66108268 (cons 0 0 (cons 85184452 0 (cons 0 0 (cons 0 33873925 nil)))))))) <|
  .cons 3 3 (cons 0 18905587 (cons 0 0 (cons 0 362685896 (cons 0 0 (cons 898414048 0 (cons 0 0 (cons 0 399887474 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 15916849 (cons 0 0 (cons 66108268 0 (cons 0 0 (cons 0 85184452 (cons 0 0 (cons 33873925 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 7538045 0 (cons 0 0 (cons 0 6600598 (cons 0 0 (cons 0 66268441 (cons 0 0 (cons 59110218 0 nil)))))))) <|
  .cons 4 4 (cons 0 2876194 (cons 0 0 (cons 1850115 0 (cons 0 0 (cons 10502829 0 (cons 0 0 (cons 0 7110312 nil))))))) <|
  .cons 5 5 (cons 0 2876194 (cons 0 0 (cons 1850115 0 (cons 0 0 (cons 10502829 0 (cons 0 0 (cons 0 7110312 nil))))))) <|
  .nil

noncomputable def m4i0_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m4i0_x : Row := (cons 70789824 0 nil)
noncomputable def m4i0_p : Row := (cons 1106091 0 nil)

theorem m4i0_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m4i0_t m4i0_x m4i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m4i0_1 : checkHigh 20480 8 4 0 (cst 0 256) 256 14 [45, 37, 30, 18, 20, 22, 13, 14, 11, 12, 13, 11, 10] m4i0_t m4i0_x m4i0_p m4i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m4i0_2 : checkHigh 20480 8 4 32 (cst 768 0) 256 14 [45, 37, 30, 33, 27, 16, 13, 14, 11, 12, 13, 5] m4i0_t m4i0_x m4i0_p m4i0 = true := by decide +kernel

theorem m4i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((4 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m4i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m4i0_1 m4i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
