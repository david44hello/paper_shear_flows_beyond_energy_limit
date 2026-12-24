-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, B6
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def B6 : Form :=
  .cons 0 0 (cons 8662549 0 (cons 0 0 (cons 15024134 0 (cons 0 0 (cons 0 32471118 (cons 0 0 (cons 18841277 0 nil))))))) <|
  .cons 0 2 (cons 30299893 0 (cons 0 0 (cons 150365598 0 (cons 0 0 (cons 72938595 0 (cons 0 0 (cons 0 118463726 nil))))))) <|
  .cons 0 3 (cons 113029293 0 (cons 0 0 (cons 0 639101529 (cons 0 0 (cons 796357043 0 (cons 0 0 (cons 0 266716609 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 6679804 (cons 0 0 (cons 0 16381970 (cons 0 0 (cons 48959995 0 (cons 0 0 (cons 0 31662604 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 4884229 0 (cons 0 0 (cons 0 22233394 (cons 0 0 (cons 12380937 0 (cons 0 0 (cons 5999406 0 nil)))))))) <|
  .cons 1 1 (cons 8662549 0 (cons 0 0 (cons 15024134 0 (cons 0 0 (cons 0 32471118 (cons 0 0 (cons 18841277 0 nil))))))) <|
  .cons 1 2 (cons 0 113029293 (cons 0 0 (cons 639101529 0 (cons 0 0 (cons 0 796357043 (cons 0 0 (cons 266716609 0 nil))))))) <|
  .cons 1 3 (cons 30299893 0 (cons 0 0 (cons 150365598 0 (cons 0 0 (cons 72938595 0 (cons 0 0 (cons 0 118463726 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 4884229 (cons 0 0 (cons 22233394 0 (cons 0 0 (cons 0 12380937 (cons 0 0 (cons 0 5999406 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 6679804 (cons 0 0 (cons 0 16381970 (cons 0 0 (cons 48959995 0 (cons 0 0 (cons 0 31662604 nil)))))))) <|
  .cons 2 2 (cons 23485760 0 (cons 0 0 (cons 138552277 0 (cons 0 0 (cons 2541935840 0 (cons 0 0 (cons 0 1807500226 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 59758332 0 (cons 0 0 (cons 0 395174810 (cons 0 0 (cons 527348352 0 (cons 0 0 (cons 0 240968760 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 14634185 0 (cons 0 0 (cons 0 109342576 (cons 0 0 (cons 76084758 0 (cons 0 0 (cons 36300249 0 nil)))))))) <|
  .cons 3 3 (cons 23485760 0 (cons 0 0 (cons 138552277 0 (cons 0 0 (cons 2541935840 0 (cons 0 0 (cons 0 1807500226 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 14634185 (cons 0 0 (cons 109342576 0 (cons 0 0 (cons 0 76084758 (cons 0 0 (cons 0 36300249 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 59758332 0 (cons 0 0 (cons 0 395174810 (cons 0 0 (cons 527348352 0 (cons 0 0 (cons 0 240968760 nil)))))))) <|
  .cons 4 4 (cons 0 2318287 (cons 0 0 (cons 15190139 0 (cons 0 0 (cons 0 23363629 (cons 0 0 (cons 12864141 0 nil))))))) <|
  .cons 5 5 (cons 0 2318287 (cons 0 0 (cons 15190139 0 (cons 0 0 (cons 0 23363629 (cons 0 0 (cons 12864141 0 nil))))))) <|
  .nil

noncomputable def B6_t : Row := (cons 0 0 (cons 0 2751463424 nil))
noncomputable def B6_x : Row := (cons 93372416 0 (cons 0 0 (cons 0 273410304 (cons 0 0 (cons 0 1181765632 (cons 0 0 (cons 15855068672 0 (cons 0 0 (cons 0 51841853696 (cons 0 0 (cons 76573945856 0 (cons 0 0 (cons 0 53655153152 (cons 0 0 (cons 14506721024 0 nil)))))))))))))))
noncomputable def B6_p : Row := (cons 490319 0 (cons 0 0 (cons 6325234 0 (cons 0 0 (cons 0 60953470 (cons 0 0 (cons 292205606 0 (cons 0 0 (cons 0 733495412 (cons 0 0 (cons 968339353 0 (cons 0 0 (cons 0 635610331 (cons 0 0 (cons 163750228 0 nil)))))))))))))))

theorem B6_n : numsOk 4096 16 1 82 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B6_t B6_x B6_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B6_1 : checkOne 4096 16 30 (cst 900 0) 256 22 [18, 11, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2] B6_t B6_x B6_p B6 = true := by decide +kernel

theorem B6_pos {a : ℝ} (h : a = (15 / 8 : ℝ)) : ModePos ((1 : ℕ) / (82 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one (R := ℤ)]
  exact modePos_one_at (A := 30) (pipeNums_of_ok B6_n (by norm_num) (by norm_num) (by norm_num)) B6_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
