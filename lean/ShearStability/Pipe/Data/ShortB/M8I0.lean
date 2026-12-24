-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 8, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortB

open ShearStability.Tube Row

noncomputable def m8i0 : Form :=
  .cons 0 0 (cons 0 27434610 (cons 0 0 (cons 35737817 0 (cons 0 0 (cons 35912949 0 (cons 0 0 (cons 0 39308287 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 405260257 0 (cons 0 0 (cons 0 1564916207 (cons 0 0 (cons 2200703722 0 (cons 0 0 (cons 0 979427789 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 400588499 0 (cons 0 0 (cons 0 1329102698 (cons 0 0 (cons 1261377331 0 (cons 0 0 (cons 0 332290136 nil)))))))) <|
  .cons 0 4 (cons 0 129593135 (cons 0 0 (cons 418676318 0 (cons 0 0 (cons 0 557812254 (cons 0 0 (cons 244474428 0 nil))))))) <|
  .cons 0 5 (cons 223815 0 (cons 0 0 (cons 0 1172602 (cons 0 0 (cons 0 281755 (cons 0 0 (cons 1266324 0 nil))))))) <|
  .cons 1 1 (cons 0 27434610 (cons 0 0 (cons 35737817 0 (cons 0 0 (cons 35912949 0 (cons 0 0 (cons 0 39308287 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 400588499 (cons 0 0 (cons 1329102698 0 (cons 0 0 (cons 0 1261377331 (cons 0 0 (cons 332290136 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 405260257 0 (cons 0 0 (cons 0 1564916207 (cons 0 0 (cons 2200703722 0 (cons 0 0 (cons 0 979427789 nil)))))))) <|
  .cons 1 4 (cons 0 223815 (cons 0 0 (cons 1172602 0 (cons 0 0 (cons 281755 0 (cons 0 0 (cons 0 1266324 nil))))))) <|
  .cons 1 5 (cons 0 129593135 (cons 0 0 (cons 418676318 0 (cons 0 0 (cons 0 557812254 (cons 0 0 (cons 244474428 0 nil))))))) <|
  .cons 2 2 (cons 0 530394033 (cons 0 0 (cons 0 572537202 (cons 0 0 (cons 0 1316797792 (cons 0 0 (cons 4201701918 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 251066370 0 (cons 0 0 (cons 0 1044890419 (cons 0 0 (cons 1100387402 0 (cons 0 0 (cons 0 453197375 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 47367501 (cons 0 0 (cons 1458652707 0 (cons 0 0 (cons 0 2775136992 (cons 0 0 (cons 1365764367 0 nil)))))))) <|
  .cons 3 3 (cons 0 530394033 (cons 0 0 (cons 0 572537202 (cons 0 0 (cons 0 1316797792 (cons 0 0 (cons 4201701918 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 47367501 0 (cons 0 0 (cons 0 1458652707 (cons 0 0 (cons 2775136992 0 (cons 0 0 (cons 0 1365764367 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 251066370 0 (cons 0 0 (cons 0 1044890419 (cons 0 0 (cons 1100387402 0 (cons 0 0 (cons 0 453197375 nil)))))))) <|
  .cons 4 4 (cons 0 43163086 (cons 0 0 (cons 10752308 0 (cons 0 0 (cons 120762768 0 (cons 0 0 (cons 0 32014235 nil))))))) <|
  .cons 5 5 (cons 0 43163086 (cons 0 0 (cons 10752308 0 (cons 0 0 (cons 120762768 0 (cons 0 0 (cons 0 32014235 nil))))))) <|
  .nil

noncomputable def m8i0_t : Row := (cons 0 0 (cons 0 29293019136 nil))
noncomputable def m8i0_x : Row := (cons 243713664 0 (cons 0 0 (cons 0 508602816 (cons 0 0 (cons 3510493632 0 (cons 0 0 (cons 0 24502218624 (cons 0 0 (cons 76615373952 0 (cons 0 0 (cons 0 110884353408 (cons 0 0 (cons 75754051200 0 (cons 0 0 (cons 0 19957646016 nil)))))))))))))))
noncomputable def m8i0_p : Row := (cons 12146922 0 (cons 0 0 (cons 464429016 0 (cons 0 0 (cons 0 3388292838 (cons 0 0 (cons 14355178119 0 (cons 0 0 (cons 0 35966024235 (cons 0 0 (cons 50029862175 0 (cons 0 0 (cons 0 35148605526 (cons 0 0 (cons 9713563704 0 nil)))))))))))))))

theorem m8i0_n : numsOk 327680 8 10 873 (2 ^ 21) tB (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) m8i0_t m8i0_x m8i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m8i0_1 : checkHigh 327680 8 8 0 (cst 0 256) 256 24 [60, 50, 31, 25, 27, 16, 13, 10, 11, 6, 5, 2] m8i0_t m8i0_x m8i0_p m8i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m8i0_2 : checkHigh 327680 8 8 32 (cst 768 0) 256 24 [81, 50, 31, 25, 15, 12, 13, 10, 10, 6, 3] m8i0_t m8i0_x m8i0_p m8i0 = true := by decide +kernel

theorem m8i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX L126.b₀ L126.b₁ L126.b₂)) (2 ^ 21)) (rf (Row.sq (rowP L126.b₀ L126.b₁ L126.b₂ L126.b₃ L126.b₄)) (2 ^ 21)) a ((8 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m8i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m8i0_1 m8i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortB
