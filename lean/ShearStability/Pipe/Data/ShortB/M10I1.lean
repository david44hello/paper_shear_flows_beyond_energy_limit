-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 10, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m10i1 : Form :=
  .cons 0 0 (cons 0 22867843 (cons 0 0 (cons 12618663 0 (cons 0 0 (cons 64281158 0 (cons 0 0 (cons 0 52269646 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1429081671 0 (cons 0 0 (cons 0 5420837992 (cons 0 0 (cons 7272062537 0 (cons 0 0 (cons 0 3211389169 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 203823792 0 (cons 0 0 (cons 0 639136322 (cons 0 0 (cons 568963265 0 (cons 0 0 (cons 0 133491340 nil)))))))) <|
  .cons 0 4 (cons 0 159313007 (cons 0 0 (cons 498247021 0 (cons 0 0 (cons 0 611301019 (cons 0 0 (cons 261469512 0 nil))))))) <|
  .cons 0 5 (cons 568727 0 (cons 0 0 (cons 0 4342004 (cons 0 0 (cons 5161817 0 (cons 0 0 (cons 0 1368707 nil))))))) <|
  .cons 1 1 (cons 0 22867843 (cons 0 0 (cons 12618663 0 (cons 0 0 (cons 64281158 0 (cons 0 0 (cons 0 52269646 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 203823792 (cons 0 0 (cons 639136322 0 (cons 0 0 (cons 0 568963265 (cons 0 0 (cons 133491340 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1429081671 0 (cons 0 0 (cons 0 5420837992 (cons 0 0 (cons 7272062537 0 (cons 0 0 (cons 0 3211389169 nil)))))))) <|
  .cons 1 4 (cons 0 568727 (cons 0 0 (cons 4342004 0 (cons 0 0 (cons 0 5161817 (cons 0 0 (cons 1368707 0 nil))))))) <|
  .cons 1 5 (cons 0 159313007 (cons 0 0 (cons 498247021 0 (cons 0 0 (cons 0 611301019 (cons 0 0 (cons 261469512 0 nil))))))) <|
  .cons 2 2 (cons 0 533618251 (cons 0 0 (cons 234685399 0 (cons 0 0 (cons 0 3530438527 (cons 0 0 (cons 6134843572 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 348494051 0 (cons 0 0 (cons 0 642624750 (cons 0 0 (cons 0 473685917 (cons 0 0 (cons 552497096 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 84087326 (cons 0 0 (cons 1358736802 0 (cons 0 0 (cons 0 2403833892 (cons 0 0 (cons 1130244460 0 nil)))))))) <|
  .cons 3 3 (cons 0 533618251 (cons 0 0 (cons 234685399 0 (cons 0 0 (cons 0 3530438527 (cons 0 0 (cons 6134843572 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 84087326 0 (cons 0 0 (cons 0 1358736802 (cons 0 0 (cons 2403833892 0 (cons 0 0 (cons 0 1130244460 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 348494051 0 (cons 0 0 (cons 0 642624750 (cons 0 0 (cons 0 473685917 (cons 0 0 (cons 552497096 0 nil)))))))) <|
  .cons 4 4 (cons 0 42080338 (cons 0 0 (cons 36629497 0 (cons 0 0 (cons 0 824563 (cons 0 0 (cons 49905514 0 nil))))))) <|
  .cons 5 5 (cons 0 42080338 (cons 0 0 (cons 36629497 0 (cons 0 0 (cons 0 824563 (cons 0 0 (cons 49905514 0 nil))))))) <|
  .nil

noncomputable def m10i1_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m10i1_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m10i1_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m10i1_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m10i1_t m10i1_x m10i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m10i1_1 : checkHigh 327680 8 10 32 (cst 448 0) 256 24 [81, 50, 31, 25, 15, 12, 9, 9, 9, 6, 4, 3, 2] m10i1_t m10i1_x m10i1_p m10i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m10i1_2 : checkHigh 327680 8 10 80 (cst 5824 0) 256 24 [81, 50, 31, 25, 20, 12, 9, 9, 6, 6, 5, 2] m10i1_t m10i1_x m10i1_p m10i1 = true := by decide +kernel

theorem m10i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((10 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m10i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m10i1_1 m10i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
