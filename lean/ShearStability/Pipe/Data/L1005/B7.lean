-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, B7
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def B7 : Form :=
  .cons 0 0 (cons 4609726 0 (cons 0 0 (cons 16019671 0 (cons 0 0 (cons 0 26318919 (cons 0 0 (cons 13063410 0 nil))))))) <|
  .cons 0 2 (cons 21317903 0 (cons 0 0 (cons 126252640 0 (cons 0 0 (cons 50367098 0 (cons 0 0 (cons 0 77982179 nil))))))) <|
  .cons 0 3 (cons 90735127 0 (cons 0 0 (cons 0 575772912 (cons 0 0 (cons 749094519 0 (cons 0 0 (cons 0 258674971 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1944493 (cons 0 0 (cons 0 20977396 (cons 0 0 (cons 41067219 0 (cons 0 0 (cons 0 22272310 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 3096704 0 (cons 0 0 (cons 0 15214115 (cons 0 0 (cons 7863081 0 (cons 0 0 (cons 5192109 0 nil)))))))) <|
  .cons 1 1 (cons 4609726 0 (cons 0 0 (cons 16019671 0 (cons 0 0 (cons 0 26318919 (cons 0 0 (cons 13063410 0 nil))))))) <|
  .cons 1 2 (cons 0 90735127 (cons 0 0 (cons 575772912 0 (cons 0 0 (cons 0 749094519 (cons 0 0 (cons 258674971 0 nil))))))) <|
  .cons 1 3 (cons 21317903 0 (cons 0 0 (cons 126252640 0 (cons 0 0 (cons 50367098 0 (cons 0 0 (cons 0 77982179 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 3096704 (cons 0 0 (cons 15214115 0 (cons 0 0 (cons 0 7863081 (cons 0 0 (cons 0 5192109 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1944493 (cons 0 0 (cons 0 20977396 (cons 0 0 (cons 41067219 0 (cons 0 0 (cons 0 22272310 nil)))))))) <|
  .cons 2 2 (cons 0 16411931 (cons 0 0 (cons 198059830 0 (cons 0 0 (cons 2163600177 0 (cons 0 0 (cons 0 1414762109 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 68558156 0 (cons 0 0 (cons 0 369854862 (cons 0 0 (cons 453241502 0 (cons 0 0 (cons 0 194515242 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 5826471 (cons 0 0 (cons 0 44890433 (cons 0 0 (cons 13038546 0 (cons 0 0 (cons 55151602 0 nil)))))))) <|
  .cons 3 3 (cons 0 16411931 (cons 0 0 (cons 198059830 0 (cons 0 0 (cons 2163600177 0 (cons 0 0 (cons 0 1414762109 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 5826471 0 (cons 0 0 (cons 44890433 0 (cons 0 0 (cons 0 13038546 (cons 0 0 (cons 0 55151602 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 68558156 0 (cons 0 0 (cons 0 369854862 (cons 0 0 (cons 453241502 0 (cons 0 0 (cons 0 194515242 nil)))))))) <|
  .cons 4 4 (cons 0 2387364 (cons 0 0 (cons 13629328 0 (cons 0 0 (cons 0 18746841 (cons 0 0 (cons 9575795 0 nil))))))) <|
  .cons 5 5 (cons 0 2387364 (cons 0 0 (cons 13629328 0 (cons 0 0 (cons 0 18746841 (cons 0 0 (cons 9575795 0 nil))))))) <|
  .nil

noncomputable def B7_t : Row := (cons 0 0 (cons 0 2751463424 nil))
noncomputable def B7_x : Row := (cons 93372416 0 (cons 0 0 (cons 0 273410304 (cons 0 0 (cons 0 1181765632 (cons 0 0 (cons 15855068672 0 (cons 0 0 (cons 0 51841853696 (cons 0 0 (cons 76573945856 0 (cons 0 0 (cons 0 53655153152 (cons 0 0 (cons 14506721024 0 nil)))))))))))))))
noncomputable def B7_p : Row := (cons 490319 0 (cons 0 0 (cons 6325234 0 (cons 0 0 (cons 0 60953470 (cons 0 0 (cons 292205606 0 (cons 0 0 (cons 0 733495412 (cons 0 0 (cons 968339353 0 (cons 0 0 (cons 0 635610331 (cons 0 0 (cons 163750228 0 nil)))))))))))))))

theorem B7_n : numsOk 4096 16 1 82 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B7_t B7_x B7_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B7_1 : checkOne 4096 16 35 (cst 1225 0) 256 22 [24, 15, 16, 13, 14, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6] B7_t B7_x B7_p B7 = true := by decide +kernel

theorem B7_pos {a : ℝ} (h : a = (35 / 16 : ℝ)) : ModePos ((1 : ℕ) / (82 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one (R := ℤ)]
  exact modePos_one_at (A := 35) (pipeNums_of_ok B7_n (by norm_num) (by norm_num) (by norm_num)) B7_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
