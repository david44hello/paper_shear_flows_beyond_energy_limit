-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 5, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m5i0 : Form :=
  .cons 0 0 (cons 0 33273514 (cons 0 0 (cons 63966452 0 (cons 0 0 (cons 30939815 0 (cons 0 0 (cons 0 54347351 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 431686016 0 (cons 0 0 (cons 0 2008577415 (cons 0 0 (cons 3480853669 0 (cons 0 0 (cons 0 1826861336 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 1082241116 0 (cons 0 0 (cons 0 4346273197 (cons 0 0 (cons 5064539361 0 (cons 0 0 (cons 0 1799390668 nil)))))))) <|
  .cons 0 4 (cons 0 83655457 (cons 0 0 (cons 268964323 0 (cons 0 0 (cons 0 443640660 (cons 0 0 (cons 237341239 0 nil))))))) <|
  .cons 0 5 (cons 736948 0 (cons 0 0 (cons 411248 0 (cons 0 0 (cons 0 10265958 (cons 0 0 (cons 9197375 0 nil))))))) <|
  .cons 1 1 (cons 0 33273514 (cons 0 0 (cons 63966452 0 (cons 0 0 (cons 30939815 0 (cons 0 0 (cons 0 54347351 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 1082241116 (cons 0 0 (cons 4346273197 0 (cons 0 0 (cons 0 5064539361 (cons 0 0 (cons 1799390668 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 431686016 0 (cons 0 0 (cons 0 2008577415 (cons 0 0 (cons 3480853669 0 (cons 0 0 (cons 0 1826861336 nil)))))))) <|
  .cons 1 4 (cons 0 736948 (cons 0 0 (cons 0 411248 (cons 0 0 (cons 10265958 0 (cons 0 0 (cons 0 9197375 nil))))))) <|
  .cons 1 5 (cons 0 83655457 (cons 0 0 (cons 268964323 0 (cons 0 0 (cons 0 443640660 (cons 0 0 (cons 237341239 0 nil))))))) <|
  .cons 2 2 (cons 0 411498514 (cons 0 0 (cons 0 3879261259 (cons 0 0 (cons 8976338923 0 (cons 0 0 (cons 0 2847242340 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 124908845 0 (cons 0 0 (cons 0 81123591 (cons 0 0 (cons 0 1121931291 (cons 0 0 (cons 958935989 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 180893071 0 (cons 0 0 (cons 120915439 0 (cons 0 0 (cons 0 815068124 (cons 0 0 (cons 522815467 0 nil)))))))) <|
  .cons 3 3 (cons 0 411498514 (cons 0 0 (cons 0 3879261259 (cons 0 0 (cons 8976338923 0 (cons 0 0 (cons 0 2847242340 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 180893071 (cons 0 0 (cons 0 120915439 (cons 0 0 (cons 815068124 0 (cons 0 0 (cons 0 522815467 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 124908845 0 (cons 0 0 (cons 0 81123591 (cons 0 0 (cons 0 1121931291 (cons 0 0 (cons 958935989 0 nil)))))))) <|
  .cons 4 4 (cons 0 42222904 (cons 0 0 (cons 0 3813848 (cons 0 0 (cons 230071571 0 (cons 0 0 (cons 0 140986208 nil))))))) <|
  .cons 5 5 (cons 0 42222904 (cons 0 0 (cons 0 3813848 (cons 0 0 (cons 230071571 0 (cons 0 0 (cons 0 140986208 nil))))))) <|
  .nil

noncomputable def m5i0_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m5i0_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m5i0_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m5i0_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m5i0_t m5i0_x m5i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m5i0_1 : checkHigh 327680 8 5 0 (cst 0 256) 256 24 [60, 37, 30, 24, 20, 16, 13, 14, 15, 11, 9, 7] m5i0_t m5i0_x m5i0_p m5i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m5i0_2 : checkHigh 327680 8 5 32 (cst 768 0) 256 24 [60, 37, 30, 24, 27, 16, 13, 14, 11, 12, 9, 3] m5i0_t m5i0_x m5i0_p m5i0 = true := by decide +kernel

theorem m5i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((5 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m5i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m5i0_1 m5i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
