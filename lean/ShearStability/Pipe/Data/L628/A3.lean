-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# One wavevector, A3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def A3 : Form :=
  .cons 0 0 (cons 10596206 0 (cons 0 0 (cons 16396621 0 (cons 0 0 (cons 6508431 0 (cons 0 0 (cons 0 13000701 nil))))))) <|
  .cons 0 2 (cons 4091381 0 (cons 0 0 (cons 28649069 0 (cons 0 0 (cons 10711141 0 (cons 0 0 (cons 0 11878070 nil))))))) <|
  .cons 0 3 (cons 14453914 0 (cons 0 0 (cons 0 88128932 (cons 0 0 (cons 125520619 0 (cons 0 0 (cons 0 52589307 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 7857795 (cons 0 0 (cons 0 9389786 (cons 0 0 (cons 1009583 0 (cons 0 0 (cons 5939600 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 1238258 (cons 0 0 (cons 0 12825196 (cons 0 0 (cons 31366753 0 (cons 0 0 (cons 0 17913223 nil)))))))) <|
  .cons 1 1 (cons 10596206 0 (cons 0 0 (cons 16396621 0 (cons 0 0 (cons 6508431 0 (cons 0 0 (cons 0 13000701 nil))))))) <|
  .cons 1 2 (cons 0 14453914 (cons 0 0 (cons 88128932 0 (cons 0 0 (cons 0 125520619 (cons 0 0 (cons 52589307 0 nil))))))) <|
  .cons 1 3 (cons 4091381 0 (cons 0 0 (cons 28649069 0 (cons 0 0 (cons 10711141 0 (cons 0 0 (cons 0 11878070 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 1238258 0 (cons 0 0 (cons 12825196 0 (cons 0 0 (cons 0 31366753 (cons 0 0 (cons 17913223 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 7857795 (cons 0 0 (cons 0 9389786 (cons 0 0 (cons 1009583 0 (cons 0 0 (cons 5939600 0 nil)))))))) <|
  .cons 2 2 (cons 0 966714 (cons 0 0 (cons 15751143 0 (cons 0 0 (cons 7097919 0 (cons 0 0 (cons 0 723064 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 1071989 0 (cons 0 0 (cons 0 16097560 (cons 0 0 (cons 877519 0 (cons 0 0 (cons 5129110 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 3378764 (cons 0 0 (cons 8985013 0 (cons 0 0 (cons 28557 0 (cons 0 0 (cons 0 5215504 nil)))))))) <|
  .cons 3 3 (cons 0 966714 (cons 0 0 (cons 15751143 0 (cons 0 0 (cons 7097919 0 (cons 0 0 (cons 0 723064 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 3378764 0 (cons 0 0 (cons 0 8985013 (cons 0 0 (cons 0 28557 (cons 0 0 (cons 5215504 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 1071989 0 (cons 0 0 (cons 0 16097560 (cons 0 0 (cons 877519 0 (cons 0 0 (cons 5129110 0 nil)))))))) <|
  .cons 4 4 (cons 0 1817715 (cons 0 0 (cons 6462959 0 (cons 0 0 (cons 0 225672 (cons 0 0 (cons 0 940148 nil))))))) <|
  .cons 5 5 (cons 0 1817715 (cons 0 0 (cons 6462959 0 (cons 0 0 (cons 0 225672 (cons 0 0 (cons 0 940148 nil))))))) <|
  .nil

noncomputable def A3_t : Row := (cons 0 0 (cons 0 415063968 (cons 0 0 (cons 0 42402048 (cons 0 0 (cons 27402192 0 nil))))))
noncomputable def A3_x : Row := (cons 787476 0 nil)
noncomputable def A3_p : Row := (cons 196869 0 nil)

theorem A3_n : numsOk 327680 2 5 411 (2 ^ 24) F.tA F.xA F.xA A3_t A3_x A3_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A3_1 : checkOne 327680 2 3 (cst 9 0) 256 14 [18, 15, 12, 13, 14, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 5, 2] A3_t A3_x A3_p A3 = true := by decide +kernel

theorem A3_pos {a : ℝ} (h : a = (3 / 2 : ℝ)) : ModePos ((5 : ℕ) / (411 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 3) (pipeNums_of_ok A3_n (by norm_num) (by norm_num) (by norm_num)) A3_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L628
