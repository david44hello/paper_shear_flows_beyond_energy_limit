-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L503.Profile

/-!
# One wavevector, A3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L503

open ShearStability.Tube Row

noncomputable def A3 : Form :=
  .cons 0 0 (cons 1371740 0 (cons 0 0 (cons 5683660 0 (cons 0 0 (cons 0 3365591 (cons 0 0 (cons 0 17206 nil))))))) <|
  .cons 0 2 (cons 3094718 0 (cons 0 0 (cons 32275006 0 (cons 0 0 (cons 0 7471981 (cons 0 0 (cons 345663 0 nil))))))) <|
  .cons 0 3 (cons 11602655 0 (cons 0 0 (cons 0 77723269 (cons 0 0 (cons 115543276 0 (cons 0 0 (cons 0 50033525 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1340453 (cons 0 0 (cons 0 1474342 (cons 0 0 (cons 0 479799 (cons 0 0 (cons 1419168 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 778387 (cons 0 0 (cons 0 2112680 (cons 0 0 (cons 7278670 0 (cons 0 0 (cons 0 4512054 nil)))))))) <|
  .cons 1 1 (cons 1371740 0 (cons 0 0 (cons 5683660 0 (cons 0 0 (cons 0 3365591 (cons 0 0 (cons 0 17206 nil))))))) <|
  .cons 1 2 (cons 0 11602655 (cons 0 0 (cons 77723269 0 (cons 0 0 (cons 0 115543276 (cons 0 0 (cons 50033525 0 nil))))))) <|
  .cons 1 3 (cons 3094718 0 (cons 0 0 (cons 32275006 0 (cons 0 0 (cons 0 7471981 (cons 0 0 (cons 345663 0 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 778387 0 (cons 0 0 (cons 2112680 0 (cons 0 0 (cons 0 7278670 (cons 0 0 (cons 4512054 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1340453 (cons 0 0 (cons 0 1474342 (cons 0 0 (cons 0 479799 (cons 0 0 (cons 1419168 0 nil)))))))) <|
  .cons 2 2 (cons 0 5602447 (cons 0 0 (cons 72141018 0 (cons 0 0 (cons 12662264 0 (cons 0 0 (cons 11390872 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 858114 0 (cons 0 0 (cons 0 12089131 (cons 0 0 (cons 0 3622525 (cons 0 0 (cons 6631495 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 4624764 (cons 0 0 (cons 11345091 0 (cons 0 0 (cons 511603 0 (cons 0 0 (cons 0 6943140 nil)))))))) <|
  .cons 3 3 (cons 0 5602447 (cons 0 0 (cons 72141018 0 (cons 0 0 (cons 12662264 0 (cons 0 0 (cons 11390872 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 4624764 0 (cons 0 0 (cons 0 11345091 (cons 0 0 (cons 0 511603 (cons 0 0 (cons 6943140 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 858114 0 (cons 0 0 (cons 0 12089131 (cons 0 0 (cons 0 3622525 (cons 0 0 (cons 6631495 0 nil)))))))) <|
  .cons 4 4 (cons 0 424992 (cons 0 0 (cons 1202579 0 (cons 0 0 (cons 266773 0 (cons 0 0 (cons 0 277952 nil))))))) <|
  .cons 5 5 (cons 0 424992 (cons 0 0 (cons 1202579 0 (cons 0 0 (cons 266773 0 (cons 0 0 (cons 0 277952 nil))))))) <|
  .nil

noncomputable def A3_t : Row := (cons 0 0 (cons 0 415351640 (cons 0 0 (cons 0 43151536 (cons 0 0 (cons 27968832 0 nil))))))
noncomputable def A3_x : Row := (cons 3212992 0 nil)
noncomputable def A3_p : Row := (cons 50203 0 nil)

theorem A3_n : numsOk 5120 8 10 823 (2 ^ 24) F.tA F.xA F.xA A3_t A3_x A3_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A3_1 : checkOne 5120 8 15 (cst 225 0) 256 14 [33, 20, 16, 18, 20, 16, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 2] A3_t A3_x A3_p A3 = true := by decide +kernel

theorem A3_pos {a : ℝ} (h : a = (15 / 8 : ℝ)) : ModePos ((10 : ℕ) / (823 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 15) (pipeNums_of_ok A3_n (by norm_num) (by norm_num) (by norm_num)) A3_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L503
