-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 5, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m5i1 : Form :=
  .cons 0 0 (cons 0 31136781 (cons 0 0 (cons 68646628 0 (cons 0 0 (cons 0 9698500 (cons 0 0 (cons 0 25812214 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1233503283 0 (cons 0 0 (cons 0 4847819983 (cons 0 0 (cons 7308628556 0 (cons 0 0 (cons 0 3616355952 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 748309928 0 (cons 0 0 (cons 0 2958329316 (cons 0 0 (cons 3483710215 0 (cons 0 0 (cons 0 1273109937 nil)))))))) <|
  .cons 0 4 (cons 0 84146890 (cons 0 0 (cons 258911858 0 (cons 0 0 (cons 0 352882017 (cons 0 0 (cons 172007001 0 nil))))))) <|
  .cons 0 5 (cons 2877701 0 (cons 0 0 (cons 0 12096494 (cons 0 0 (cons 4366263 0 (cons 0 0 (cons 4997416 0 nil))))))) <|
  .cons 1 1 (cons 0 31136781 (cons 0 0 (cons 68646628 0 (cons 0 0 (cons 0 9698500 (cons 0 0 (cons 0 25812214 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 748309928 (cons 0 0 (cons 2958329316 0 (cons 0 0 (cons 0 3483710215 (cons 0 0 (cons 1273109937 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1233503283 0 (cons 0 0 (cons 0 4847819983 (cons 0 0 (cons 7308628556 0 (cons 0 0 (cons 0 3616355952 nil)))))))) <|
  .cons 1 4 (cons 0 2877701 (cons 0 0 (cons 12096494 0 (cons 0 0 (cons 0 4366263 (cons 0 0 (cons 0 4997416 nil))))))) <|
  .cons 1 5 (cons 0 84146890 (cons 0 0 (cons 258911858 0 (cons 0 0 (cons 0 352882017 (cons 0 0 (cons 172007001 0 nil))))))) <|
  .cons 2 2 (cons 0 253907339 (cons 0 0 (cons 0 6405913119 (cons 0 0 (cons 18565067383 0 (cons 0 0 (cons 0 9523898797 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 459401859 0 (cons 0 0 (cons 0 1074569398 (cons 0 0 (cons 0 345514040 (cons 0 0 (cons 840702905 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 106699482 0 (cons 0 0 (cons 617277692 0 (cons 0 0 (cons 0 1532032455 (cons 0 0 (cons 812890930 0 nil)))))))) <|
  .cons 3 3 (cons 0 253907339 (cons 0 0 (cons 0 6405913119 (cons 0 0 (cons 18565067383 0 (cons 0 0 (cons 0 9523898797 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 106699482 (cons 0 0 (cons 0 617277692 (cons 0 0 (cons 1532032455 0 (cons 0 0 (cons 0 812890930 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 459401859 0 (cons 0 0 (cons 0 1074569398 (cons 0 0 (cons 0 345514040 (cons 0 0 (cons 840702905 0 nil)))))))) <|
  .cons 4 4 (cons 0 41293859 (cons 0 0 (cons 36022968 0 (cons 0 0 (cons 65626331 0 (cons 0 0 (cons 0 29239876 nil))))))) <|
  .cons 5 5 (cons 0 41293859 (cons 0 0 (cons 36022968 0 (cons 0 0 (cons 65626331 0 (cons 0 0 (cons 0 29239876 nil))))))) <|
  .nil

noncomputable def m5i1_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m5i1_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m5i1_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m5i1_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m5i1_t m5i1_x m5i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m5i1_1 : checkHigh 327680 8 5 32 (cst 448 0) 256 24 [45, 50, 31, 25, 20, 16, 13, 10, 11, 12, 9, 7, 7] m5i1_t m5i1_x m5i1_p m5i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m5i1_2 : checkHigh 327680 8 5 80 (cst 5824 0) 256 24 [45, 50, 42, 35, 21, 17, 13, 10, 8, 8, 7] m5i1_t m5i1_x m5i1_p m5i1 = true := by decide +kernel

theorem m5i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((5 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m5i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m5i1_1 m5i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
