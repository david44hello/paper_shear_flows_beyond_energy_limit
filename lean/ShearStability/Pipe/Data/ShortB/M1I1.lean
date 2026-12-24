-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 1, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m1i1 : Form :=
  .cons 0 0 (cons 0 38466350 (cons 0 0 (cons 246458230 0 (cons 0 0 (cons 0 334914660 (cons 0 0 (cons 130115530 0 nil))))))) <|
  .cons 0 2 (cons 165545098 0 (cons 0 0 (cons 419048184 0 (cons 0 0 (cons 109062939 0 (cons 0 0 (cons 0 572916754 nil))))))) <|
  .cons 0 3 (cons 513743912 0 (cons 0 0 (cons 0 2450132388 (cons 0 0 (cons 3212346551 0 (cons 0 0 (cons 0 1275968097 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 148418940 (cons 0 0 (cons 531667531 0 (cons 0 0 (cons 0 711386327 (cons 0 0 (cons 326451505 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 45373123 0 (cons 0 0 (cons 0 248414507 (cons 0 0 (cons 369224489 0 (cons 0 0 (cons 0 166196424 nil)))))))) <|
  .cons 1 1 (cons 0 38466350 (cons 0 0 (cons 246458230 0 (cons 0 0 (cons 0 334914660 (cons 0 0 (cons 130115530 0 nil))))))) <|
  .cons 1 2 (cons 0 513743912 (cons 0 0 (cons 2450132388 0 (cons 0 0 (cons 0 3212346551 (cons 0 0 (cons 1275968097 0 nil))))))) <|
  .cons 1 3 (cons 165545098 0 (cons 0 0 (cons 419048184 0 (cons 0 0 (cons 109062939 0 (cons 0 0 (cons 0 572916754 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 45373123 (cons 0 0 (cons 248414507 0 (cons 0 0 (cons 0 369224489 (cons 0 0 (cons 166196424 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 148418940 (cons 0 0 (cons 531667531 0 (cons 0 0 (cons 0 711386327 (cons 0 0 (cons 326451505 0 nil)))))))) <|
  .cons 2 2 (cons 0 135272804 (cons 0 0 (cons 0 3856470359 (cons 0 0 (cons 16934420576 0 (cons 0 0 (cons 0 10176408183 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 777548360 0 (cons 0 0 (cons 0 1763049489 (cons 0 0 (cons 390609995 0 (cons 0 0 (cons 565556131 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 16772610 (cons 0 0 (cons 199433377 0 (cons 0 0 (cons 0 130433796 (cons 0 0 (cons 0 52541005 nil)))))))) <|
  .cons 3 3 (cons 0 135272804 (cons 0 0 (cons 0 3856470359 (cons 0 0 (cons 16934420576 0 (cons 0 0 (cons 0 10176408183 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 16772610 0 (cons 0 0 (cons 0 199433377 (cons 0 0 (cons 130433796 0 (cons 0 0 (cons 52541005 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 777548360 0 (cons 0 0 (cons 0 1763049489 (cons 0 0 (cons 390609995 0 (cons 0 0 (cons 565556131 0 nil)))))))) <|
  .cons 4 4 (cons 0 23600684 (cons 0 0 (cons 126259844 0 (cons 0 0 (cons 0 208967729 (cons 0 0 (cons 133362638 0 nil))))))) <|
  .cons 5 5 (cons 0 23600684 (cons 0 0 (cons 126259844 0 (cons 0 0 (cons 0 208967729 (cons 0 0 (cons 133362638 0 nil))))))) <|
  .nil

noncomputable def m1i1_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m1i1_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m1i1_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m1i1_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m1i1_t m1i1_x m1i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i1_1 : checkOne 327680 8 40 (cst 1344 0) 256 22 [45, 27, 22, 24, 20, 16, 18, 15, 12, 13, 10, 11, 12, 8, 3] m1i1_t m1i1_x m1i1_p m1i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i1_2 : checkOne 327680 8 72 (cst 4928 0) 256 22 [33, 36, 40, 33, 27, 22, 18, 11, 9, 9, 6, 6, 6] m1i1_t m1i1_x m1i1_p m1i1 = true := by decide +kernel

theorem m1i1_pos {a : ℝ} (h1 : (5 : ℝ) ≤ a) (h2 : a ≤ (9 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 40) (H := 16) (pipeNums_of_ok m1i1_n (by norm_num) (by norm_num) (by norm_num)) m1i1_1 m1i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
