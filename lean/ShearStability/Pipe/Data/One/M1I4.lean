-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 1, interval 4
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.One

open ShearStability.Tube Row

noncomputable def m1i4 : Form :=
  .cons 0 0 (cons 0 19734 (cons 0 0 (cons 413514 0 (cons 0 0 (cons 0 681482 (cons 0 0 (cons 322764 0 nil))))))) <|
  .cons 0 2 (cons 69049 0 (cons 0 0 (cons 2050786 0 (cons 0 0 (cons 0 2952274 (cons 0 0 (cons 1461841 0 nil))))))) <|
  .cons 0 3 (cons 612420 0 (cons 0 0 (cons 0 3521771 (cons 0 0 (cons 5080790 0 (cons 0 0 (cons 0 2174962 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 127196 (cons 0 0 (cons 333912 0 (cons 0 0 (cons 0 400591 (cons 0 0 (cons 175652 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 4415 0 (cons 0 0 (cons 0 96337 (cons 0 0 (cons 168855 0 (cons 0 0 (cons 0 77237 nil)))))))) <|
  .cons 1 1 (cons 0 19734 (cons 0 0 (cons 413514 0 (cons 0 0 (cons 0 681482 (cons 0 0 (cons 322764 0 nil))))))) <|
  .cons 1 2 (cons 0 612420 (cons 0 0 (cons 3521771 0 (cons 0 0 (cons 0 5080790 (cons 0 0 (cons 2174962 0 nil))))))) <|
  .cons 1 3 (cons 69049 0 (cons 0 0 (cons 2050786 0 (cons 0 0 (cons 0 2952274 (cons 0 0 (cons 1461841 0 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 4415 (cons 0 0 (cons 96337 0 (cons 0 0 (cons 0 168855 (cons 0 0 (cons 77237 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 127196 (cons 0 0 (cons 333912 0 (cons 0 0 (cons 0 400591 (cons 0 0 (cons 175652 0 nil)))))))) <|
  .cons 2 2 (cons 0 157866 (cons 0 0 (cons 0 35096 (cons 0 0 (cons 8659359 0 (cons 0 0 (cons 0 3753371 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 430854 0 (cons 0 0 (cons 0 992941 (cons 0 0 (cons 0 149973 (cons 0 0 (cons 529557 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 52216 (cons 0 0 (cons 704300 0 (cons 0 0 (cons 0 1183871 (cons 0 0 (cons 542914 0 nil)))))))) <|
  .cons 3 3 (cons 0 157866 (cons 0 0 (cons 0 35096 (cons 0 0 (cons 8659359 0 (cons 0 0 (cons 0 3753371 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 52216 0 (cons 0 0 (cons 0 704300 (cons 0 0 (cons 1183871 0 (cons 0 0 (cons 0 542914 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 430854 0 (cons 0 0 (cons 0 992941 (cons 0 0 (cons 0 149973 (cons 0 0 (cons 529557 0 nil)))))))) <|
  .cons 4 4 (cons 0 24395 (cons 0 0 (cons 95152 0 (cons 0 0 (cons 0 101601 (cons 0 0 (cons 60034 0 nil))))))) <|
  .cons 5 5 (cons 0 24395 (cons 0 0 (cons 95152 0 (cons 0 0 (cons 0 101601 (cons 0 0 (cons 60034 0 nil))))))) <|
  .nil

noncomputable def m1i4_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m1i4_x : Row := (cons 2752256 0 nil)
noncomputable def m1i4_p : Row := (cons 43004 0 nil)

theorem m1i4_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 53248 0) (cst 53248 0) m1i4_t m1i4_x m1i4_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i4_1 : checkOne 320 8 28 (cst 768 0) 256 14 [45, 27, 22, 18, 20, 16, 18, 15, 16, 13, 14, 11, 11, 10] m1i4_t m1i4_x m1i4_p m1i4 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i4_2 : checkOne 320 8 36 (cst 1280 0) 256 14 [45, 37, 30, 33, 20, 16, 18, 15, 12, 9, 9, 9, 3] m1i4_t m1i4_x m1i4_p m1i4 = true := by decide +kernel

theorem m1i4_pos {a : ℝ} (h1 : (7 / 2 : ℝ) ≤ a) (h2 : a ≤ (9 / 2 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 28) (H := 4) (pipeNums_of_ok m1i4_n (by norm_num) (by norm_num) (by norm_num)) m1i4_1 m1i4_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.One
