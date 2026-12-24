-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 9, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m9i1 : Form :=
  .cons 0 0 (cons 0 22804928 (cons 0 0 (cons 12589856 0 (cons 0 0 (cons 67092115 0 (cons 0 0 (cons 0 55050226 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1416693639 0 (cons 0 0 (cons 0 5468439758 (cons 0 0 (cons 7521054015 0 (cons 0 0 (cons 0 3397848232 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 243757260 0 (cons 0 0 (cons 0 789488631 (cons 0 0 (cons 735290996 0 (cons 0 0 (cons 0 189354321 nil)))))))) <|
  .cons 0 4 (cons 0 143890647 (cons 0 0 (cons 456120935 0 (cons 0 0 (cons 0 578367053 (cons 0 0 (cons 255971810 0 nil))))))) <|
  .cons 0 5 (cons 705260 0 (cons 0 0 (cons 0 4992508 (cons 0 0 (cons 5401183 0 (cons 0 0 (cons 0 1085536 nil))))))) <|
  .cons 1 1 (cons 0 22804928 (cons 0 0 (cons 12589856 0 (cons 0 0 (cons 67092115 0 (cons 0 0 (cons 0 55050226 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 243757260 (cons 0 0 (cons 789488631 0 (cons 0 0 (cons 0 735290996 (cons 0 0 (cons 189354321 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1416693639 0 (cons 0 0 (cons 0 5468439758 (cons 0 0 (cons 7521054015 0 (cons 0 0 (cons 0 3397848232 nil)))))))) <|
  .cons 1 4 (cons 0 705260 (cons 0 0 (cons 4992508 0 (cons 0 0 (cons 0 5401183 (cons 0 0 (cons 1085536 0 nil))))))) <|
  .cons 1 5 (cons 0 143890647 (cons 0 0 (cons 456120935 0 (cons 0 0 (cons 0 578367053 (cons 0 0 (cons 255971810 0 nil))))))) <|
  .cons 2 2 (cons 0 473277981 (cons 0 0 (cons 0 1105557401 (cons 0 0 (cons 542249901 0 (cons 0 0 (cons 3366947059 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 371157461 0 (cons 0 0 (cons 0 663971003 (cons 0 0 (cons 0 661220759 (cons 0 0 (cons 753499064 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 70178014 (cons 0 0 (cons 1353732218 0 (cons 0 0 (cons 0 2445258318 (cons 0 0 (cons 1163077543 0 nil)))))))) <|
  .cons 3 3 (cons 0 473277981 (cons 0 0 (cons 0 1105557401 (cons 0 0 (cons 542249901 0 (cons 0 0 (cons 3366947059 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 70178014 0 (cons 0 0 (cons 0 1353732218 (cons 0 0 (cons 2445258318 0 (cons 0 0 (cons 0 1163077543 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 371157461 0 (cons 0 0 (cons 0 663971003 (cons 0 0 (cons 0 661220759 (cons 0 0 (cons 753499064 0 nil)))))))) <|
  .cons 4 4 (cons 0 41487856 (cons 0 0 (cons 29890287 0 (cons 0 0 (cons 28945290 0 (cons 0 0 (cons 23541029 0 nil))))))) <|
  .cons 5 5 (cons 0 41487856 (cons 0 0 (cons 29890287 0 (cons 0 0 (cons 28945290 0 (cons 0 0 (cons 23541029 0 nil))))))) <|
  .nil

noncomputable def m9i1_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m9i1_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m9i1_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m9i1_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m9i1_t m9i1_x m9i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m9i1_1 : checkHigh 327680 8 9 32 (cst 448 0) 256 24 [81, 50, 31, 25, 15, 12, 9, 9, 9, 6, 6, 3] m9i1_t m9i1_x m9i1_p m9i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m9i1_2 : checkHigh 327680 8 9 80 (cst 5824 0) 256 24 [81, 50, 31, 25, 20, 12, 9, 9, 6, 6, 5, 2] m9i1_t m9i1_x m9i1_p m9i1 = true := by decide +kernel

theorem m9i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((9 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m9i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m9i1_1 m9i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
