-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 3, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m3i1 : Form :=
  .cons 0 0 (cons 0 53211104 (cons 0 0 (cons 218032334 0 (cons 0 0 (cons 0 254659904 (cons 0 0 (cons 91891969 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 985331176 0 (cons 0 0 (cons 0 3087254846 (cons 0 0 (cons 4134782334 0 (cons 0 0 (cons 0 1953100847 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 1492674738 0 (cons 0 0 (cons 0 6341820270 (cons 0 0 (cons 7888347199 0 (cons 0 0 (cons 0 3038402168 nil)))))))) <|
  .cons 0 4 (cons 0 68784899 (cons 0 0 (cons 208503711 0 (cons 0 0 (cons 0 242605713 (cons 0 0 (cons 99105701 0 nil))))))) <|
  .cons 0 5 (cons 9522290 0 (cons 0 0 (cons 0 57607321 (cons 0 0 (cons 66488830 0 (cons 0 0 (cons 0 18073548 nil))))))) <|
  .cons 1 1 (cons 0 53211104 (cons 0 0 (cons 218032334 0 (cons 0 0 (cons 0 254659904 (cons 0 0 (cons 91891969 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 1492674738 (cons 0 0 (cons 6341820270 0 (cons 0 0 (cons 0 7888347199 (cons 0 0 (cons 3038402168 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 985331176 0 (cons 0 0 (cons 0 3087254846 (cons 0 0 (cons 4134782334 0 (cons 0 0 (cons 0 1953100847 nil)))))))) <|
  .cons 1 4 (cons 0 9522290 (cons 0 0 (cons 57607321 0 (cons 0 0 (cons 0 66488830 (cons 0 0 (cons 18073548 0 nil))))))) <|
  .cons 1 5 (cons 0 68784899 (cons 0 0 (cons 208503711 0 (cons 0 0 (cons 0 242605713 (cons 0 0 (cons 99105701 0 nil))))))) <|
  .cons 2 2 (cons 0 86219704 (cons 0 0 (cons 0 4932631805 (cons 0 0 (cons 16214288093 0 (cons 0 0 (cons 0 8809953419 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 587258387 0 (cons 0 0 (cons 0 1701967052 (cons 0 0 (cons 1188578311 0 (cons 0 0 (cons 0 151767866 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 317200529 0 (cons 0 0 (cons 0 1934760994 (cons 0 0 (cons 3176207384 0 (cons 0 0 (cons 0 1549021752 nil)))))))) <|
  .cons 3 3 (cons 0 86219704 (cons 0 0 (cons 0 4932631805 (cons 0 0 (cons 16214288093 0 (cons 0 0 (cons 0 8809953419 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 317200529 (cons 0 0 (cons 1934760994 0 (cons 0 0 (cons 0 3176207384 (cons 0 0 (cons 1549021752 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 587258387 0 (cons 0 0 (cons 0 1701967052 (cons 0 0 (cons 1188578311 0 (cons 0 0 (cons 0 151767866 nil)))))))) <|
  .cons 4 4 (cons 0 50701777 (cons 0 0 (cons 70426941 0 (cons 0 0 (cons 58213248 0 (cons 0 0 (cons 0 50649018 nil))))))) <|
  .cons 5 5 (cons 0 50701777 (cons 0 0 (cons 70426941 0 (cons 0 0 (cons 58213248 0 (cons 0 0 (cons 0 50649018 nil))))))) <|
  .nil

noncomputable def m3i1_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m3i1_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m3i1_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m3i1_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m3i1_t m3i1_x m3i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m3i1_1 : checkHigh 327680 8 3 32 (cst 448 0) 256 24 [24, 27, 22, 18, 15, 16, 13, 14, 15, 12, 9, 9, 9, 9, 9, 9, 9, 9, 8] m3i1_t m3i1_x m3i1_p m3i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m3i1_2 : checkHigh 327680 8 3 80 (cst 5824 0) 256 24 [24, 27, 30, 33, 36, 30, 18, 15, 12, 9, 6, 6, 5, 5] m3i1_t m3i1_x m3i1_p m3i1 = true := by decide +kernel

theorem m3i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((3 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m3i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m3i1_1 m3i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
