-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 10, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m10i0 : Form :=
  .cons 0 0 (cons 0 29089687 (cons 0 0 (cons 48758568 0 (cons 0 0 (cons 3110927 0 (cons 0 0 (cons 0 18754300 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 360997253 0 (cons 0 0 (cons 0 1231797590 (cons 0 0 (cons 1500096999 0 (cons 0 0 (cons 0 578805559 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 252205278 0 (cons 0 0 (cons 0 753423547 (cons 0 0 (cons 609183173 0 (cons 0 0 (cons 0 107551172 nil)))))))) <|
  .cons 0 4 (cons 0 158922554 (cons 0 0 (cons 474836355 0 (cons 0 0 (cons 0 543653944 (cons 0 0 (cons 202971508 0 nil))))))) <|
  .cons 0 5 (cons 0 9916 (cons 0 0 (cons 351545 0 (cons 0 0 (cons 0 1857945 (cons 0 0 (cons 1536958 0 nil))))))) <|
  .cons 1 1 (cons 0 29089687 (cons 0 0 (cons 48758568 0 (cons 0 0 (cons 3110927 0 (cons 0 0 (cons 0 18754300 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 252205278 (cons 0 0 (cons 753423547 0 (cons 0 0 (cons 0 609183173 (cons 0 0 (cons 107551172 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 360997253 0 (cons 0 0 (cons 0 1231797590 (cons 0 0 (cons 1500096999 0 (cons 0 0 (cons 0 578805559 nil)))))))) <|
  .cons 1 4 (cons 9916 0 (cons 0 0 (cons 0 351545 (cons 0 0 (cons 1857945 0 (cons 0 0 (cons 0 1536958 nil))))))) <|
  .cons 1 5 (cons 0 158922554 (cons 0 0 (cons 474836355 0 (cons 0 0 (cons 0 543653944 (cons 0 0 (cons 202971508 0 nil))))))) <|
  .cons 2 2 (cons 0 579514096 (cons 0 0 (cons 834111515 0 (cons 0 0 (cons 0 5755462142 (cons 0 0 (cons 7252831717 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 236135828 0 (cons 0 0 (cons 0 1113016657 (cons 0 0 (cons 1569031193 0 (cons 0 0 (cons 0 844228053 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 108431092 (cons 0 0 (cons 1645637793 0 (cons 0 0 (cons 0 2959647460 (cons 0 0 (cons 1424041267 0 nil)))))))) <|
  .cons 3 3 (cons 0 579514096 (cons 0 0 (cons 834111515 0 (cons 0 0 (cons 0 5755462142 (cons 0 0 (cons 7252831717 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 108431092 0 (cons 0 0 (cons 0 1645637793 (cons 0 0 (cons 2959647460 0 (cons 0 0 (cons 0 1424041267 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 236135828 0 (cons 0 0 (cons 0 1113016657 (cons 0 0 (cons 1569031193 0 (cons 0 0 (cons 0 844228053 nil)))))))) <|
  .cons 4 4 (cons 0 44586051 (cons 0 0 (cons 36165306 0 (cons 0 0 (cons 5536755 0 (cons 0 0 (cons 67596609 0 nil))))))) <|
  .cons 5 5 (cons 0 44586051 (cons 0 0 (cons 36165306 0 (cons 0 0 (cons 5536755 0 (cons 0 0 (cons 67596609 0 nil))))))) <|
  .nil

noncomputable def m10i0_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m10i0_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m10i0_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m10i0_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m10i0_t m10i0_x m10i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m10i0_1 : checkHigh 327680 8 10 0 (cst 0 256) 256 24 [81, 50, 31, 25, 20, 12, 13, 9, 8, 5, 2] m10i0_t m10i0_x m10i0_p m10i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m10i0_2 : checkHigh 327680 8 10 32 (cst 768 0) 256 24 [81, 50, 31, 25, 20, 12, 9, 9, 9, 5, 5] m10i0_t m10i0_x m10i0_p m10i0 = true := by decide +kernel

theorem m10i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((10 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m10i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m10i0_1 m10i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
