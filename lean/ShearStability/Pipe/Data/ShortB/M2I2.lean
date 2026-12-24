-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 2, interval 2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m2i2 : Form :=
  .cons 0 0 (cons 0 35146025 (cons 0 0 (cons 133181372 0 (cons 0 0 (cons 0 121133181 (cons 0 0 (cons 26420322 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 943471447 0 (cons 0 0 (cons 0 3023572169 (cons 0 0 (cons 4633274607 0 (cons 0 0 (cons 0 2436181392 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 1071644257 0 (cons 0 0 (cons 0 4876866325 (cons 0 0 (cons 6342700485 0 (cons 0 0 (cons 0 2536760744 nil)))))))) <|
  .cons 0 4 (cons 0 58429979 (cons 0 0 (cons 204363483 0 (cons 0 0 (cons 0 281704058 (cons 0 0 (cons 131822632 0 nil))))))) <|
  .cons 0 5 (cons 3710282 0 (cons 0 0 (cons 0 36645558 (cons 0 0 (cons 42533490 0 (cons 0 0 (cons 0 9218180 nil))))))) <|
  .cons 1 1 (cons 0 35146025 (cons 0 0 (cons 133181372 0 (cons 0 0 (cons 0 121133181 (cons 0 0 (cons 26420322 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 1071644257 (cons 0 0 (cons 4876866325 0 (cons 0 0 (cons 0 6342700485 (cons 0 0 (cons 2536760744 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 943471447 0 (cons 0 0 (cons 0 3023572169 (cons 0 0 (cons 4633274607 0 (cons 0 0 (cons 0 2436181392 nil)))))))) <|
  .cons 1 4 (cons 0 3710282 (cons 0 0 (cons 36645558 0 (cons 0 0 (cons 0 42533490 (cons 0 0 (cons 9218180 0 nil))))))) <|
  .cons 1 5 (cons 0 58429979 (cons 0 0 (cons 204363483 0 (cons 0 0 (cons 0 281704058 (cons 0 0 (cons 131822632 0 nil))))))) <|
  .cons 2 2 (cons 0 132148941 (cons 0 0 (cons 0 3685763535 (cons 0 0 (cons 16322545473 0 (cons 0 0 (cons 0 9860626489 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 687948516 0 (cons 0 0 (cons 0 2036874188 (cons 0 0 (cons 1248465605 0 (cons 0 0 (cons 30226220 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 39358045 0 (cons 0 0 (cons 0 173351024 (cons 0 0 (cons 291072148 0 (cons 0 0 (cons 0 147979700 nil)))))))) <|
  .cons 3 3 (cons 0 132148941 (cons 0 0 (cons 0 3685763535 (cons 0 0 (cons 16322545473 0 (cons 0 0 (cons 0 9860626489 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 39358045 (cons 0 0 (cons 173351024 0 (cons 0 0 (cons 0 291072148 (cons 0 0 (cons 147979700 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 687948516 0 (cons 0 0 (cons 0 2036874188 (cons 0 0 (cons 1248465605 0 (cons 0 0 (cons 30226220 0 nil)))))))) <|
  .cons 4 4 (cons 0 38956204 (cons 0 0 (cons 98007222 0 (cons 0 0 (cons 0 52978618 (cons 0 0 (cons 20838295 0 nil))))))) <|
  .cons 5 5 (cons 0 38956204 (cons 0 0 (cons 98007222 0 (cons 0 0 (cons 0 52978618 (cons 0 0 (cons 20838295 0 nil))))))) <|
  .nil

noncomputable def m2i2_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m2i2_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m2i2_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m2i2_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m2i2_t m2i2_x m2i2_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i2_1 : checkHigh 327680 8 2 36 (cst 1040 0) 256 24 [24, 20, 22, 24, 20, 16, 18, 15, 16, 13, 10, 11, 12, 9, 9, 9, 8] m2i2_t m2i2_x m2i2_p m2i2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i2_2 : checkHigh 327680 8 2 68 (cst 4368 0) 256 24 [24, 27, 30, 33, 36, 30, 18, 15, 12, 9, 9, 9, 4] m2i2_t m2i2_x m2i2_p m2i2 = true := by decide +kernel

theorem m2i2_pos {a : ℝ} (h1 : (9 / 2 : ℝ) ≤ a) (h2 : a ≤ (17 / 2 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 36) (H := 16) (pipeNums_of_ok m2i2_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i2_1 m2i2_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
