-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 6, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m6i0 : Form :=
  .cons 0 0 (cons 0 28868789 (cons 0 0 (cons 38483072 0 (cons 0 0 (cons 56891141 0 (cons 0 0 (cons 0 60259463 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 431113175 0 (cons 0 0 (cons 0 1883775088 (cons 0 0 (cons 3064699362 0 (cons 0 0 (cons 0 1541680134 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 724372239 0 (cons 0 0 (cons 0 2705883562 (cons 0 0 (cons 2940823777 0 (cons 0 0 (cons 0 958241628 nil)))))))) <|
  .cons 0 4 (cons 0 98375520 (cons 0 0 (cons 328013873 0 (cons 0 0 (cons 0 512093227 (cons 0 0 (cons 260095402 0 nil))))))) <|
  .cons 0 5 (cons 555826 0 (cons 0 0 (cons 0 723715 (cons 0 0 (cons 0 4778277 (cons 0 0 (cons 5021971 0 nil))))))) <|
  .cons 1 1 (cons 0 28868789 (cons 0 0 (cons 38483072 0 (cons 0 0 (cons 56891141 0 (cons 0 0 (cons 0 60259463 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 724372239 (cons 0 0 (cons 2705883562 0 (cons 0 0 (cons 0 2940823777 (cons 0 0 (cons 958241628 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 431113175 0 (cons 0 0 (cons 0 1883775088 (cons 0 0 (cons 3064699362 0 (cons 0 0 (cons 0 1541680134 nil)))))))) <|
  .cons 1 4 (cons 0 555826 (cons 0 0 (cons 723715 0 (cons 0 0 (cons 4778277 0 (cons 0 0 (cons 0 5021971 nil))))))) <|
  .cons 1 5 (cons 0 98375520 (cons 0 0 (cons 328013873 0 (cons 0 0 (cons 0 512093227 (cons 0 0 (cons 260095402 0 nil))))))) <|
  .cons 2 2 (cons 0 455409113 (cons 0 0 (cons 0 2648345519 (cons 0 0 (cons 5148712730 0 (cons 0 0 (cons 0 238504749 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 152049615 0 (cons 0 0 (cons 0 272246998 (cons 0 0 (cons 0 658412927 (cons 0 0 (cons 651991260 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 63760505 0 (cons 0 0 (cons 944810750 0 (cons 0 0 (cons 0 2122802271 (cons 0 0 (cons 1119665739 0 nil)))))))) <|
  .cons 3 3 (cons 0 455409113 (cons 0 0 (cons 0 2648345519 (cons 0 0 (cons 5148712730 0 (cons 0 0 (cons 0 238504749 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 63760505 (cons 0 0 (cons 0 944810750 (cons 0 0 (cons 2122802271 0 (cons 0 0 (cons 0 1119665739 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 152049615 0 (cons 0 0 (cons 0 272246998 (cons 0 0 (cons 0 658412927 (cons 0 0 (cons 651991260 0 nil)))))))) <|
  .cons 4 4 (cons 0 41235524 (cons 0 0 (cons 0 14066520 (cons 0 0 (cons 231961814 0 (cons 0 0 (cons 0 129358081 nil))))))) <|
  .cons 5 5 (cons 0 41235524 (cons 0 0 (cons 0 14066520 (cons 0 0 (cons 231961814 0 (cons 0 0 (cons 0 129358081 nil))))))) <|
  .nil

noncomputable def m6i0_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m6i0_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m6i0_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m6i0_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m6i0_t m6i0_x m6i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m6i0_1 : checkHigh 327680 8 6 0 (cst 0 256) 256 24 [60, 50, 31, 25, 20, 16, 13, 14, 11, 9, 7] m6i0_t m6i0_x m6i0_p m6i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m6i0_2 : checkHigh 327680 8 6 32 (cst 768 0) 256 24 [60, 50, 31, 25, 20, 16, 13, 10, 11, 11, 6, 3] m6i0_t m6i0_x m6i0_p m6i0 = true := by decide +kernel

theorem m6i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((6 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m6i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m6i0_1 m6i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
