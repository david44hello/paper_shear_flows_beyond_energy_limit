-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 1, interval 2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m1i2 : Form :=
  .cons 0 0 (cons 0 12835968 (cons 0 0 (cons 39856785 0 (cons 0 0 (cons 0 15008731 (cons 0 0 (cons 0 6512730 nil))))))) <|
  .cons 0 2 (cons 574535717 0 (cons 0 0 (cons 0 1342888905 (cons 0 0 (cons 1804464103 0 (cons 0 0 (cons 0 772891809 nil))))))) <|
  .cons 0 3 (cons 133650699 0 (cons 0 0 (cons 0 310038348 (cons 0 0 (cons 104252821 0 (cons 0 0 (cons 72085163 0 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 189053883 (cons 0 0 (cons 652706631 0 (cons 0 0 (cons 0 795789682 (cons 0 0 (cons 328777005 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 12463903 0 (cons 0 0 (cons 0 59713015 (cons 0 0 (cons 85574033 0 (cons 0 0 (cons 0 38388986 nil)))))))) <|
  .cons 1 1 (cons 0 12835968 (cons 0 0 (cons 39856785 0 (cons 0 0 (cons 0 15008731 (cons 0 0 (cons 0 6512730 nil))))))) <|
  .cons 1 2 (cons 0 133650699 (cons 0 0 (cons 310038348 0 (cons 0 0 (cons 0 104252821 (cons 0 0 (cons 0 72085163 nil))))))) <|
  .cons 1 3 (cons 574535717 0 (cons 0 0 (cons 0 1342888905 (cons 0 0 (cons 1804464103 0 (cons 0 0 (cons 0 772891809 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 12463903 (cons 0 0 (cons 59713015 0 (cons 0 0 (cons 0 85574033 (cons 0 0 (cons 38388986 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 189053883 (cons 0 0 (cons 652706631 0 (cons 0 0 (cons 0 795789682 (cons 0 0 (cons 328777005 0 nil)))))))) <|
  .cons 2 2 (cons 0 122352429 (cons 0 0 (cons 0 1355125705 (cons 0 0 (cons 1655177716 0 (cons 0 0 (cons 4651867064 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 957436031 0 (cons 0 0 (cons 0 3090055953 (cons 0 0 (cons 3148639134 0 (cons 0 0 (cons 0 1096529779 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 3541523 0 (cons 0 0 (cons 79306077 0 (cons 0 0 (cons 0 48895912 (cons 0 0 (cons 0 35676611 nil)))))))) <|
  .cons 3 3 (cons 0 122352429 (cons 0 0 (cons 0 1355125705 (cons 0 0 (cons 1655177716 0 (cons 0 0 (cons 4651867064 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 3541523 (cons 0 0 (cons 0 79306077 (cons 0 0 (cons 48895912 0 (cons 0 0 (cons 35676611 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 957436031 0 (cons 0 0 (cons 0 3090055953 (cons 0 0 (cons 3148639134 0 (cons 0 0 (cons 0 1096529779 nil)))))))) <|
  .cons 4 4 (cons 0 22049667 (cons 0 0 (cons 176579267 0 (cons 0 0 (cons 0 367172512 (cons 0 0 (cons 239458372 0 nil))))))) <|
  .cons 5 5 (cons 0 22049667 (cons 0 0 (cons 176579267 0 (cons 0 0 (cons 0 367172512 (cons 0 0 (cons 239458372 0 nil))))))) <|
  .nil

noncomputable def m1i2_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m1i2_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m1i2_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m1i2_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m1i2_t m1i2_x m1i2_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i2_1 : checkOne 327680 8 72 (cst 5168 0) 256 22 [33, 36, 40, 33, 27, 22, 18, 11, 12, 9, 8, 5, 2] m1i2_t m1i2_x m1i2_p m1i2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i2_2 : checkOne 327680 8 80 (cst 6384 0) 256 22 [33, 36, 40, 33, 27, 22, 18, 15, 12, 8, 6, 4, 2] m1i2_t m1i2_x m1i2_p m1i2 = true := by decide +kernel

theorem m1i2_pos {a : ℝ} (h1 : (9 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 72) (H := 4) (pipeNums_of_ok m1i2_n (by norm_num) (by norm_num) (by norm_num)) m1i2_1 m1i2_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
