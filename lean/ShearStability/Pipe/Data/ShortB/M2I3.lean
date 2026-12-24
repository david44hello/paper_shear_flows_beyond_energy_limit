-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 2, interval 3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m2i3 : Form :=
  .cons 0 0 (cons 0 15349067 (cons 0 0 (cons 4340109 0 (cons 0 0 (cons 60416013 0 (cons 0 0 (cons 0 44622190 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1350010150 0 (cons 0 0 (cons 0 4358968094 (cons 0 0 (cons 5651126537 0 (cons 0 0 (cons 0 2416746118 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 197363441 0 (cons 0 0 (cons 0 754958170 (cons 0 0 (cons 822983591 0 (cons 0 0 (cons 0 265320253 nil)))))))) <|
  .cons 0 4 (cons 0 47470173 (cons 0 0 (cons 142759558 0 (cons 0 0 (cons 0 164393777 (cons 0 0 (cons 63124431 0 nil))))))) <|
  .cons 0 5 (cons 124167 0 (cons 0 0 (cons 0 8862274 (cons 0 0 (cons 15488774 0 (cons 0 0 (cons 0 6708512 nil))))))) <|
  .cons 1 1 (cons 0 15349067 (cons 0 0 (cons 4340109 0 (cons 0 0 (cons 60416013 0 (cons 0 0 (cons 0 44622190 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 197363441 (cons 0 0 (cons 754958170 0 (cons 0 0 (cons 0 822983591 (cons 0 0 (cons 265320253 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1350010150 0 (cons 0 0 (cons 0 4358968094 (cons 0 0 (cons 5651126537 0 (cons 0 0 (cons 0 2416746118 nil)))))))) <|
  .cons 1 4 (cons 0 124167 (cons 0 0 (cons 8862274 0 (cons 0 0 (cons 0 15488774 (cons 0 0 (cons 6708512 0 nil))))))) <|
  .cons 1 5 (cons 0 47470173 (cons 0 0 (cons 142759558 0 (cons 0 0 (cons 0 164393777 (cons 0 0 (cons 63124431 0 nil))))))) <|
  .cons 2 2 (cons 0 209424894 (cons 0 0 (cons 0 1339693982 (cons 0 0 (cons 3645294254 0 (cons 0 0 (cons 2234048212 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 877139031 0 (cons 0 0 (cons 0 2938411962 (cons 0 0 (cons 3053486848 0 (cons 0 0 (cons 0 1133983132 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 39737700 0 (cons 0 0 (cons 357086107 0 (cons 0 0 (cons 0 832040945 (cons 0 0 (cons 436388044 0 nil)))))))) <|
  .cons 3 3 (cons 0 209424894 (cons 0 0 (cons 0 1339693982 (cons 0 0 (cons 3645294254 0 (cons 0 0 (cons 2234048212 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 39737700 (cons 0 0 (cons 0 357086107 (cons 0 0 (cons 832040945 0 (cons 0 0 (cons 0 436388044 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 877139031 0 (cons 0 0 (cons 0 2938411962 (cons 0 0 (cons 3053486848 0 (cons 0 0 (cons 0 1133983132 nil)))))))) <|
  .cons 4 4 (cons 0 29250428 (cons 0 0 (cons 157459888 0 (cons 0 0 (cons 0 296348469 (cons 0 0 (cons 196253129 0 nil))))))) <|
  .cons 5 5 (cons 0 29250428 (cons 0 0 (cons 157459888 0 (cons 0 0 (cons 0 296348469 (cons 0 0 (cons 196253129 0 nil))))))) <|
  .nil

noncomputable def m2i3_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m2i3_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m2i3_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m2i3_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m2i3_t m2i3_x m2i3_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i3_1 : checkHigh 327680 8 2 68 (cst 4588 0) 256 24 [24, 27, 40, 33, 27, 30, 18, 11, 12, 9, 9, 9, 5, 2] m2i3_t m2i3_x m2i3_p m2i3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i3_2 : checkHigh 327680 8 2 80 (cst 6364 0) 256 24 [24, 27, 40, 33, 27, 30, 18, 15, 12, 9, 9, 6, 6] m2i3_t m2i3_x m2i3_p m2i3 = true := by decide +kernel

theorem m2i3_pos {a : ℝ} (h1 : (17 / 2 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 68) (H := 6) (pipeNums_of_ok m2i3_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i3_1 m2i3_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
