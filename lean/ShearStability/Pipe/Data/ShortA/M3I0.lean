-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 3, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m3i0 : Form :=
  .cons 0 0 (cons 0 3712175 (cons 0 0 (cons 15630210 0 (cons 0 0 (cons 0 19233874 (cons 0 0 (cons 7781430 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 18131800 (cons 0 0 (cons 75083610 0 (cons 0 0 (cons 0 73902574 (cons 0 0 (cons 21322507 0 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 129477101 0 (cons 0 0 (cons 0 625408156 (cons 0 0 (cons 797540868 0 (cons 0 0 (cons 0 300490655 nil)))))))) <|
  .cons 0 4 (cons 0 3273230 (cons 0 0 (cons 2319677 0 (cons 0 0 (cons 10680606 0 (cons 0 0 (cons 0 10524308 nil))))))) <|
  .cons 0 5 (cons 78886 0 (cons 0 0 (cons 0 5630574 (cons 0 0 (cons 9735171 0 (cons 0 0 (cons 0 4177393 nil))))))) <|
  .cons 1 1 (cons 0 3712175 (cons 0 0 (cons 15630210 0 (cons 0 0 (cons 0 19233874 (cons 0 0 (cons 7781430 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 129477101 (cons 0 0 (cons 625408156 0 (cons 0 0 (cons 0 797540868 (cons 0 0 (cons 300490655 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 0 18131800 (cons 0 0 (cons 75083610 0 (cons 0 0 (cons 0 73902574 (cons 0 0 (cons 21322507 0 nil)))))))) <|
  .cons 1 4 (cons 0 78886 (cons 0 0 (cons 5630574 0 (cons 0 0 (cons 0 9735171 (cons 0 0 (cons 4177393 0 nil))))))) <|
  .cons 1 5 (cons 0 3273230 (cons 0 0 (cons 2319677 0 (cons 0 0 (cons 10680606 0 (cons 0 0 (cons 0 10524308 nil))))))) <|
  .cons 2 2 (cons 0 17508132 (cons 0 0 (cons 0 432654443 (cons 0 0 (cons 1167058949 0 (cons 0 0 (cons 0 566153541 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 13343447 (cons 0 0 (cons 0 34406197 (cons 0 0 (cons 110404819 0 (cons 0 0 (cons 0 66029147 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 2335721 0 (cons 0 0 (cons 0 121092662 (cons 0 0 (cons 214623781 0 (cons 0 0 (cons 0 94828245 nil)))))))) <|
  .cons 3 3 (cons 0 17508132 (cons 0 0 (cons 0 432654443 (cons 0 0 (cons 1167058949 0 (cons 0 0 (cons 0 566153541 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 2335721 (cons 0 0 (cons 121092662 0 (cons 0 0 (cons 0 214623781 (cons 0 0 (cons 94828245 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 13343447 (cons 0 0 (cons 0 34406197 (cons 0 0 (cons 110404819 0 (cons 0 0 (cons 0 66029147 nil)))))))) <|
  .cons 4 4 (cons 0 4569935 (cons 0 0 (cons 14136139 0 (cons 0 0 (cons 0 17885472 (cons 0 0 (cons 11040683 0 nil))))))) <|
  .cons 5 5 (cons 0 4569935 (cons 0 0 (cons 14136139 0 (cons 0 0 (cons 0 17885472 (cons 0 0 (cons 11040683 0 nil))))))) <|
  .nil

noncomputable def m3i0_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m3i0_x : Row := (cons 70789824 0 nil)
noncomputable def m3i0_p : Row := (cons 1106091 0 nil)

theorem m3i0_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m3i0_t m3i0_x m3i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m3i0_1 : checkHigh 20480 8 3 0 (cst 0 256) 256 14 [13, 14, 15, 16, 13, 14, 11, 12, 13, 14, 15, 12, 13, 10, 11, 12, 13, 14, 11, 7, 3] m3i0_t m3i0_x m3i0_p m3i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m3i0_2 : checkHigh 20480 8 3 32 (cst 768 0) 256 14 [13, 14, 15, 22, 24, 27, 30, 24, 15, 12, 13, 10, 8, 9, 9, 8, 3] m3i0_t m3i0_x m3i0_p m3i0 = true := by decide +kernel

theorem m3i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((3 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m3i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m3i0_1 m3i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
