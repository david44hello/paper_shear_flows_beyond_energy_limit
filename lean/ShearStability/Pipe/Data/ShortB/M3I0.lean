-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 3, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m3i0 : Form :=
  .cons 0 0 (cons 0 54868483 (cons 0 0 (cons 228025251 0 (cons 0 0 (cons 0 268675388 (cons 0 0 (cons 102372173 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 325040739 (cons 0 0 (cons 1347386684 0 (cons 0 0 (cons 0 1356391397 (cons 0 0 (cons 394398223 0 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 1942228043 0 (cons 0 0 (cons 0 9856878508 (cons 0 0 (cons 12783024681 0 (cons 0 0 (cons 0 4841653051 nil)))))))) <|
  .cons 0 4 (cons 0 37192456 (cons 0 0 (cons 1696041 0 (cons 0 0 (cons 182950705 0 (cons 0 0 (cons 0 158440637 nil))))))) <|
  .cons 0 5 (cons 1118724 0 (cons 0 0 (cons 0 101495424 (cons 0 0 (cons 187456525 0 (cons 0 0 (cons 0 86991329 nil))))))) <|
  .cons 1 1 (cons 0 54868483 (cons 0 0 (cons 228025251 0 (cons 0 0 (cons 0 268675388 (cons 0 0 (cons 102372173 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 1942228043 (cons 0 0 (cons 9856878508 0 (cons 0 0 (cons 0 12783024681 (cons 0 0 (cons 4841653051 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 0 325040739 (cons 0 0 (cons 1347386684 0 (cons 0 0 (cons 0 1356391397 (cons 0 0 (cons 394398223 0 nil)))))))) <|
  .cons 1 4 (cons 0 1118724 (cons 0 0 (cons 101495424 0 (cons 0 0 (cons 0 187456525 (cons 0 0 (cons 86991329 0 nil))))))) <|
  .cons 1 5 (cons 0 37192456 (cons 0 0 (cons 1696041 0 (cons 0 0 (cons 182950705 0 (cons 0 0 (cons 0 158440637 nil))))))) <|
  .cons 2 2 (cons 0 834438064 (cons 0 0 (cons 0 4366926798 (cons 0 0 (cons 14873772858 0 (cons 0 0 (cons 0 7161402904 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 262940096 (cons 0 0 (cons 0 378167096 (cons 0 0 (cons 1489563753 0 (cons 0 0 (cons 0 896550375 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 82043154 (cons 0 0 (cons 0 1848096643 (cons 0 0 (cons 3729595574 0 (cons 0 0 (cons 0 1776476307 nil)))))))) <|
  .cons 3 3 (cons 0 834438064 (cons 0 0 (cons 0 4366926798 (cons 0 0 (cons 14873772858 0 (cons 0 0 (cons 0 7161402904 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 82043154 0 (cons 0 0 (cons 1848096643 0 (cons 0 0 (cons 0 3729595574 (cons 0 0 (cons 1776476307 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 262940096 (cons 0 0 (cons 0 378167096 (cons 0 0 (cons 1489563753 0 (cons 0 0 (cons 0 896550375 nil)))))))) <|
  .cons 4 4 (cons 0 64005655 (cons 0 0 (cons 206458805 0 (cons 0 0 (cons 0 261333226 (cons 0 0 (cons 163245751 0 nil))))))) <|
  .cons 5 5 (cons 0 64005655 (cons 0 0 (cons 206458805 0 (cons 0 0 (cons 0 261333226 (cons 0 0 (cons 163245751 0 nil))))))) <|
  .nil

noncomputable def m3i0_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m3i0_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m3i0_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m3i0_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m3i0_t m3i0_x m3i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m3i0_1 : checkHigh 327680 8 3 0 (cst 0 256) 256 24 [13, 14, 11, 12, 13, 10, 11, 9, 9, 9, 9, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3] m3i0_t m3i0_x m3i0_p m3i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m3i0_2 : checkHigh 327680 8 3 32 (cst 768 0) 256 24 [13, 14, 15, 16, 24, 27, 30, 24, 15, 12, 9, 9, 9, 6, 6, 6, 6, 6, 6, 3] m3i0_t m3i0_x m3i0_p m3i0 = true := by decide +kernel

theorem m3i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((3 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m3i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m3i0_1 m3i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
