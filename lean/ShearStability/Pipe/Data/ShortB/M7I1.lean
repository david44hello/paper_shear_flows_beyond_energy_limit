-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 7, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m7i1 : Form :=
  .cons 0 0 (cons 0 24494026 (cons 0 0 (cons 24250687 0 (cons 0 0 (cons 54869660 0 (cons 0 0 (cons 0 52692473 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1352994352 0 (cons 0 0 (cons 0 5355081013 (cons 0 0 (cons 7739145075 0 (cons 0 0 (cons 0 3661428191 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 387390711 0 (cons 0 0 (cons 0 1370567819 (cons 0 0 (cons 1430201422 0 (cons 0 0 (cons 0 446680067 nil)))))))) <|
  .cons 0 4 (cons 0 113099547 (cons 0 0 (cons 361260147 0 (cons 0 0 (cons 0 483969896 (cons 0 0 (cons 227461541 0 nil))))))) <|
  .cons 0 5 (cons 1210286 0 (cons 0 0 (cons 0 6655128 (cons 0 0 (cons 4717100 0 (cons 0 0 (cons 789023 0 nil))))))) <|
  .cons 1 1 (cons 0 24494026 (cons 0 0 (cons 24250687 0 (cons 0 0 (cons 54869660 0 (cons 0 0 (cons 0 52692473 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 387390711 (cons 0 0 (cons 1370567819 0 (cons 0 0 (cons 0 1430201422 (cons 0 0 (cons 446680067 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1352994352 0 (cons 0 0 (cons 0 5355081013 (cons 0 0 (cons 7739145075 0 (cons 0 0 (cons 0 3661428191 nil)))))))) <|
  .cons 1 4 (cons 0 1210286 (cons 0 0 (cons 6655128 0 (cons 0 0 (cons 0 4717100 (cons 0 0 (cons 0 789023 nil))))))) <|
  .cons 1 5 (cons 0 113099547 (cons 0 0 (cons 361260147 0 (cons 0 0 (cons 0 483969896 (cons 0 0 (cons 227461541 0 nil))))))) <|
  .cons 2 2 (cons 0 355971737 (cons 0 0 (cons 0 3871796463 (cons 0 0 (cons 9428321878 0 (cons 0 0 (cons 0 2832754045 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 428497018 0 (cons 0 0 (cons 0 868979482 (cons 0 0 (cons 0 651358486 (cons 0 0 (cons 927667143 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 18187506 (cons 0 0 (cons 1228516366 0 (cons 0 0 (cons 0 2374410559 (cons 0 0 (cons 1166520410 0 nil)))))))) <|
  .cons 3 3 (cons 0 355971737 (cons 0 0 (cons 0 3871796463 (cons 0 0 (cons 9428321878 0 (cons 0 0 (cons 0 2832754045 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 18187506 0 (cons 0 0 (cons 0 1228516366 (cons 0 0 (cons 2374410559 0 (cons 0 0 (cons 0 1166520410 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 428497018 0 (cons 0 0 (cons 0 868979482 (cons 0 0 (cons 0 651358486 (cons 0 0 (cons 927667143 0 nil)))))))) <|
  .cons 4 4 (cons 0 40930558 (cons 0 0 (cons 28253646 0 (cons 0 0 (cons 58434190 0 (cons 0 0 (cons 0 10100749 nil))))))) <|
  .cons 5 5 (cons 0 40930558 (cons 0 0 (cons 28253646 0 (cons 0 0 (cons 58434190 0 (cons 0 0 (cons 0 10100749 nil))))))) <|
  .nil

noncomputable def m7i1_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m7i1_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m7i1_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m7i1_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m7i1_t m7i1_x m7i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m7i1_1 : checkHigh 327680 8 7 32 (cst 448 0) 256 24 [60, 50, 31, 25, 20, 16, 13, 10, 11, 8, 6, 4, 2] m7i1_t m7i1_x m7i1_p m7i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m7i1_2 : checkHigh 327680 8 7 80 (cst 5824 0) 256 24 [60, 50, 42, 26, 21, 12, 13, 10, 8, 7, 5, 2] m7i1_t m7i1_x m7i1_p m7i1 = true := by decide +kernel

theorem m7i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((7 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m7i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m7i1_1 m7i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
