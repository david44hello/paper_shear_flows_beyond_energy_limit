-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 4, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m4i0 : Form :=
  .cons 0 0 (cons 0 42355093 (cons 0 0 (cons 123420614 0 (cons 0 0 (cons 0 56697767 (cons 0 0 (cons 0 16542011 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 383832776 0 (cons 0 0 (cons 0 1977513479 (cons 0 0 (cons 3659788490 0 (cons 0 0 (cons 0 1988105497 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 1682603361 0 (cons 0 0 (cons 0 7364664709 (cons 0 0 (cons 9163659500 0 (cons 0 0 (cons 0 3480554299 nil)))))))) <|
  .cons 0 4 (cons 0 70378559 (cons 0 0 (cons 197856861 0 (cons 0 0 (cons 0 308710601 (cons 0 0 (cons 163667363 0 nil))))))) <|
  .cons 0 5 (cons 1483683 0 (cons 0 0 (cons 0 3820800 (cons 0 0 (cons 0 7427131 (cons 0 0 (cons 9827946 0 nil))))))) <|
  .cons 1 1 (cons 0 42355093 (cons 0 0 (cons 123420614 0 (cons 0 0 (cons 0 56697767 (cons 0 0 (cons 0 16542011 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 1682603361 (cons 0 0 (cons 7364664709 0 (cons 0 0 (cons 0 9163659500 (cons 0 0 (cons 3480554299 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 383832776 0 (cons 0 0 (cons 0 1977513479 (cons 0 0 (cons 3659788490 0 (cons 0 0 (cons 0 1988105497 nil)))))))) <|
  .cons 1 4 (cons 0 1483683 (cons 0 0 (cons 3820800 0 (cons 0 0 (cons 7427131 0 (cons 0 0 (cons 0 9827946 nil))))))) <|
  .cons 1 5 (cons 0 70378559 (cons 0 0 (cons 197856861 0 (cons 0 0 (cons 0 308710601 (cons 0 0 (cons 163667363 0 nil))))))) <|
  .cons 2 2 (cons 0 293352824 (cons 0 0 (cons 0 5634900783 (cons 0 0 (cons 13853954869 0 (cons 0 0 (cons 0 6044069629 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 109293190 0 (cons 0 0 (cons 0 95347522 (cons 0 0 (cons 0 1019039818 (cons 0 0 (cons 903583678 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 369626852 0 (cons 0 0 (cons 0 1716980304 (cons 0 0 (cons 2431254409 0 (cons 0 0 (cons 0 1065973160 nil)))))))) <|
  .cons 3 3 (cons 0 293352824 (cons 0 0 (cons 0 5634900783 (cons 0 0 (cons 13853954869 0 (cons 0 0 (cons 0 6044069629 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 369626852 (cons 0 0 (cons 1716980304 0 (cons 0 0 (cons 0 2431254409 (cons 0 0 (cons 1065973160 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 109293190 0 (cons 0 0 (cons 0 95347522 (cons 0 0 (cons 0 1019039818 (cons 0 0 (cons 903583678 0 nil)))))))) <|
  .cons 4 4 (cons 0 47047561 (cons 0 0 (cons 33521640 0 (cons 0 0 (cons 162827592 0 (cons 0 0 (cons 0 111086410 nil))))))) <|
  .cons 5 5 (cons 0 47047561 (cons 0 0 (cons 33521640 0 (cons 0 0 (cons 162827592 0 (cons 0 0 (cons 0 111086410 nil))))))) <|
  .nil

noncomputable def m4i0_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m4i0_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m4i0_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m4i0_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m4i0_t m4i0_x m4i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m4i0_1 : checkHigh 327680 8 4 0 (cst 0 256) 256 24 [45, 37, 22, 18, 20, 22, 13, 14, 11, 12, 13, 14, 11, 4] m4i0_t m4i0_x m4i0_p m4i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m4i0_2 : checkHigh 327680 8 4 32 (cst 768 0) 256 24 [45, 37, 30, 24, 27, 22, 18, 15, 12, 13, 9, 4] m4i0_t m4i0_x m4i0_p m4i0 = true := by decide +kernel

theorem m4i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((4 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m4i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m4i0_1 m4i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
