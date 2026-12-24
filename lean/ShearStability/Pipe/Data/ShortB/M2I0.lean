-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 2, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m2i0 : Form :=
  .cons 0 0 (cons 0 55999298 (cons 0 0 (cons 289078691 0 (cons 0 0 (cons 0 288701853 (cons 0 0 (cons 327378691 0 nil))))))) <|
  .cons 0 3 (cons 0 0 (cons 155402159 0 (cons 0 0 (cons 0 736086781 (cons 0 0 (cons 747594371 0 (cons 0 0 (cons 0 169309574 nil)))))))) <|
  .cons 0 4 (cons 0 71734469 (cons 0 0 (cons 177327580 0 (cons 0 0 (cons 0 487800738 (cons 0 0 (cons 108841202 0 nil))))))) <|
  .cons 1 1 (cons 0 55999298 (cons 0 0 (cons 289078691 0 (cons 0 0 (cons 0 288701853 (cons 0 0 (cons 327378691 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 155402159 (cons 0 0 (cons 736086781 0 (cons 0 0 (cons 0 747594371 (cons 0 0 (cons 169309574 0 nil)))))))) <|
  .cons 1 5 (cons 0 71734469 (cons 0 0 (cons 177327580 0 (cons 0 0 (cons 0 487800738 (cons 0 0 (cons 108841202 0 nil))))))) <|
  .cons 2 2 (cons 0 16966009 (cons 0 0 (cons 72017219 0 (cons 0 0 (cons 0 105887024 (cons 0 0 (cons 86310318 0 nil))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 9797053 (cons 0 0 (cons 76059761 0 (cons 0 0 (cons 0 107350307 (cons 0 0 (cons 45634615 0 nil)))))))) <|
  .cons 3 3 (cons 0 16966009 (cons 0 0 (cons 72017219 0 (cons 0 0 (cons 0 105887024 (cons 0 0 (cons 86310318 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 9797053 0 (cons 0 0 (cons 0 76059761 (cons 0 0 (cons 107350307 0 (cons 0 0 (cons 0 45634615 nil)))))))) <|
  .cons 4 4 (cons 0 57025802 (cons 0 0 (cons 197643247 0 (cons 0 0 (cons 0 20382164 (cons 0 0 (cons 0 11581783 nil))))))) <|
  .cons 5 5 (cons 0 57025802 (cons 0 0 (cons 197643247 0 (cons 0 0 (cons 0 20382164 (cons 0 0 (cons 0 11581783 nil))))))) <|
  .nil

noncomputable def m2i0_t : Row := (cons 0 0 (cons 0 3661627392 nil))
noncomputable def m2i0_x : Row := (cons 3808026 0 (cons 0 0 (cons 0 7946919 (cons 0 0 (cons 54851463 0 (cons 0 0 (cons 0 382847166 (cons 0 0 (cons 1197115218 0 (cons 0 0 (cons 0 1732568022 (cons 0 0 (cons 1183657050 0 (cons 0 0 (cons 0 311838219 nil)))))))))))))))
noncomputable def m2i0_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m2i0_n : numsOk 20971520 1 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m2i0_t m2i0_x m2i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i0_1 : checkHigh 20971520 1 2 0 (cst 0 0) 512 24 [27, 30, 24, 27, 22, 24, 20, 22, 18, 20, 16, 18, 15, 16, 18, 15, 16, 13, 14, 15, 16, 13, 14, 15, 16, 13, 14, 15, 6] m2i0_t m2i0_x m2i0_p m2i0 = true := by decide +kernel

theorem m2i0_pos {a : ℝ} (h : a = (0 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_at (A := 0) (pipeNums_of_ok m2i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i0_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.ShortB
