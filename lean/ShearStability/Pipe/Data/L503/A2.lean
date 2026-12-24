-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L503.Profile

/-!
# One wavevector, A2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L503

open ShearStability.Tube Row

noncomputable def A2 : Form :=
  .cons 0 0 (cons 3462870 0 (cons 0 0 (cons 2264301 0 (cons 0 0 (cons 7706150 0 (cons 0 0 (cons 0 6868050 nil))))))) <|
  .cons 0 2 (cons 2205265 0 (cons 0 0 (cons 11560731 0 (cons 0 0 (cons 14474356 0 (cons 0 0 (cons 0 11464425 nil))))))) <|
  .cons 0 3 (cons 8015966 0 (cons 0 0 (cons 0 48717279 (cons 0 0 (cons 67659920 0 (cons 0 0 (cons 0 27363269 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 2120450 (cons 0 0 (cons 0 3893135 (cons 0 0 (cons 1243893 0 (cons 0 0 (cons 1463355 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 8098 (cons 0 0 (cons 0 4343340 (cons 0 0 (cons 8695050 0 (cons 0 0 (cons 0 4483814 nil)))))))) <|
  .cons 1 1 (cons 3462870 0 (cons 0 0 (cons 2264301 0 (cons 0 0 (cons 7706150 0 (cons 0 0 (cons 0 6868050 nil))))))) <|
  .cons 1 2 (cons 0 8015966 (cons 0 0 (cons 48717279 0 (cons 0 0 (cons 0 67659920 (cons 0 0 (cons 27363269 0 nil))))))) <|
  .cons 1 3 (cons 2205265 0 (cons 0 0 (cons 11560731 0 (cons 0 0 (cons 14474356 0 (cons 0 0 (cons 0 11464425 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 8098 0 (cons 0 0 (cons 4343340 0 (cons 0 0 (cons 0 8695050 (cons 0 0 (cons 4483814 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 2120450 (cons 0 0 (cons 0 3893135 (cons 0 0 (cons 1243893 0 (cons 0 0 (cons 1463355 0 nil)))))))) <|
  .cons 2 2 (cons 0 838121 (cons 0 0 (cons 13340067 0 (cons 0 0 (cons 10280016 0 (cons 0 0 (cons 0 3171297 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 666284 0 (cons 0 0 (cons 0 9643017 (cons 0 0 (cons 2217983 0 (cons 0 0 (cons 2009777 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 1560178 (cons 0 0 (cons 3693099 0 (cons 0 0 (cons 253211 0 (cons 0 0 (cons 0 2102659 nil)))))))) <|
  .cons 3 3 (cons 0 838121 (cons 0 0 (cons 13340067 0 (cons 0 0 (cons 10280016 0 (cons 0 0 (cons 0 3171297 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 1560178 0 (cons 0 0 (cons 0 3693099 (cons 0 0 (cons 0 253211 (cons 0 0 (cons 2102659 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 666284 0 (cons 0 0 (cons 0 9643017 (cons 0 0 (cons 2217983 0 (cons 0 0 (cons 2009777 0 nil)))))))) <|
  .cons 4 4 (cons 0 477410 (cons 0 0 (cons 1927279 0 (cons 0 0 (cons 0 320315 (cons 0 0 (cons 0 151147 nil))))))) <|
  .cons 5 5 (cons 0 477410 (cons 0 0 (cons 1927279 0 (cons 0 0 (cons 0 320315 (cons 0 0 (cons 0 151147 nil))))))) <|
  .nil

noncomputable def A2_t : Row := (cons 0 0 (cons 0 207675820 (cons 0 0 (cons 0 21575768 (cons 0 0 (cons 13984416 0 nil))))))
noncomputable def A2_x : Row := (cons 803248 0 nil)
noncomputable def A2_p : Row := (cons 50203 0 nil)

theorem A2_n : numsOk 20480 4 10 823 (2 ^ 24) F.tA F.xA F.xA A2_t A2_x A2_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A2_1 : checkOne 20480 4 5 (cst 25 0) 256 14 [6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1] A2_t A2_x A2_p A2 = true := by decide +kernel

theorem A2_pos {a : ℝ} (h : a = (5 / 4 : ℝ)) : ModePos ((10 : ℕ) / (823 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 5) (pipeNums_of_ok A2_n (by norm_num) (by norm_num) (by norm_num)) A2_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L503
