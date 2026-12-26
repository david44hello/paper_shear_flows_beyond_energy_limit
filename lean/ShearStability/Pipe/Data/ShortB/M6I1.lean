-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 6, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m6i1 : Form :=
  .cons 0 0 (cons 0 26881840 (cons 0 0 (cons 40288882 0 (cons 0 0 (cons 32579996 0 (cons 0 0 (cons 0 44014363 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1300378591 0 (cons 0 0 (cons 0 5163453257 (cons 0 0 (cons 7638496960 0 (cons 0 0 (cons 0 3698349734 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 525095600 0 (cons 0 0 (cons 0 1962239868 (cons 0 0 (cons 2180121264 0 (cons 0 0 (cons 0 742528700 nil)))))))) <|
  .cons 0 4 (cons 0 98154564 (cons 0 0 (cons 309836076 0 (cons 0 0 (cons 0 421990979 (cons 0 0 (cons 203033541 0 nil))))))) <|
  .cons 0 5 (cons 1766708 0 (cons 0 0 (cons 0 8258729 (cons 0 0 (cons 3847834 0 (cons 0 0 (cons 2737329 0 nil))))))) <|
  .cons 1 1 (cons 0 26881840 (cons 0 0 (cons 40288882 0 (cons 0 0 (cons 32579996 0 (cons 0 0 (cons 0 44014363 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 525095600 (cons 0 0 (cons 1962239868 0 (cons 0 0 (cons 0 2180121264 (cons 0 0 (cons 742528700 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1300378591 0 (cons 0 0 (cons 0 5163453257 (cons 0 0 (cons 7638496960 0 (cons 0 0 (cons 0 3698349734 nil)))))))) <|
  .cons 1 4 (cons 0 1766708 (cons 0 0 (cons 8258729 0 (cons 0 0 (cons 0 3847834 (cons 0 0 (cons 0 2737329 nil))))))) <|
  .cons 1 5 (cons 0 98154564 (cons 0 0 (cons 309836076 0 (cons 0 0 (cons 0 421990979 (cons 0 0 (cons 203033541 0 nil))))))) <|
  .cons 2 2 (cons 0 302119863 (cons 0 0 (cons 0 5229896218 (cons 0 0 (cons 14121778137 0 (cons 0 0 (cons 0 6211688754 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 452703170 0 (cons 0 0 (cons 0 1005683614 (cons 0 0 (cons 0 489753090 (cons 0 0 (cons 899814978 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 29209606 0 (cons 0 0 (cons 1038440377 0 (cons 0 0 (cons 0 2146662158 (cons 0 0 (cons 1082394880 0 nil)))))))) <|
  .cons 3 3 (cons 0 302119863 (cons 0 0 (cons 0 5229896218 (cons 0 0 (cons 14121778137 0 (cons 0 0 (cons 0 6211688754 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 29209606 (cons 0 0 (cons 0 1038440377 (cons 0 0 (cons 2146662158 0 (cons 0 0 (cons 0 1082394880 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 452703170 0 (cons 0 0 (cons 0 1005683614 (cons 0 0 (cons 0 489753090 (cons 0 0 (cons 899814978 0 nil)))))))) <|
  .cons 4 4 (cons 0 40952904 (cons 0 0 (cons 31723473 0 (cons 0 0 (cons 62361481 0 (cons 0 0 (cons 0 19855334 nil))))))) <|
  .cons 5 5 (cons 0 40952904 (cons 0 0 (cons 31723473 0 (cons 0 0 (cons 62361481 0 (cons 0 0 (cons 0 19855334 nil))))))) <|
  .nil

noncomputable def m6i1_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m6i1_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m6i1_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m6i1_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m6i1_t m6i1_x m6i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m6i1_1 : checkHigh 327680 8 6 32 (cst 448 0) 256 24 [60, 50, 31, 25, 20, 12, 13, 10, 11, 12, 6, 6] m6i1_t m6i1_x m6i1_p m6i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m6i1_2 : checkHigh 327680 8 6 80 (cst 5824 0) 256 24 [60, 50, 42, 26, 21, 12, 13, 10, 8, 7, 5, 2] m6i1_t m6i1_x m6i1_p m6i1 = true := by decide +kernel

theorem m6i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((6 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m6i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m6i1_1 m6i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
