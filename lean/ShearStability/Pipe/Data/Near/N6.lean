-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 6
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n18 : Form :=
  .cons 0 0 (cons 18784220 0 (cons 0 0 (cons 50317608 0 (cons 0 0 (cons 0 46753648 (cons 0 0 (cons 19673751 0 nil))))))) <|
  .cons 0 2 (cons 606328472 0 (cons 0 0 (cons 4873206989 0 (cons 0 0 (cons 855916149 0 (cons 0 0 (cons 0 1022479527 nil))))))) <|
  .cons 0 3 (cons 2491080542 0 (cons 0 0 (cons 0 14801959958 (cons 0 0 (cons 19909561268 0 (cons 0 0 (cons 0 7757813608 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 22201406 (cons 0 0 (cons 0 2249420 (cons 0 0 (cons 11008966 0 (cons 0 0 (cons 0 7945303 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2080702 0 (cons 0 0 (cons 0 18770085 (cons 0 0 (cons 25160597 0 (cons 0 0 (cons 0 8935841 nil)))))))) <|
  .cons 1 1 (cons 18784220 0 (cons 0 0 (cons 50317608 0 (cons 0 0 (cons 0 46753648 (cons 0 0 (cons 19673751 0 nil))))))) <|
  .cons 1 2 (cons 0 2491080542 (cons 0 0 (cons 14801959958 0 (cons 0 0 (cons 0 19909561268 (cons 0 0 (cons 7757813608 0 nil))))))) <|
  .cons 1 3 (cons 606328472 0 (cons 0 0 (cons 4873206989 0 (cons 0 0 (cons 855916149 0 (cons 0 0 (cons 0 1022479527 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2080702 (cons 0 0 (cons 18770085 0 (cons 0 0 (cons 0 25160597 (cons 0 0 (cons 8935841 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 22201406 (cons 0 0 (cons 0 2249420 (cons 0 0 (cons 11008966 0 (cons 0 0 (cons 0 7945303 nil)))))))) <|
  .cons 2 2 (cons 0 26480061224 (cons 0 0 (cons 246705621413 0 (cons 0 0 (cons 233913194388 0 (cons 0 0 (cons 0 110023477864 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 81912652 0 (cons 0 0 (cons 0 2974217477 (cons 0 0 (cons 1820067668 0 (cons 0 0 (cons 0 440382000 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 85533587 0 (cons 0 0 (cons 0 189517218 (cons 0 0 (cons 538724720 0 (cons 0 0 (cons 0 308658362 nil)))))))) <|
  .cons 3 3 (cons 0 26480061224 (cons 0 0 (cons 246705621413 0 (cons 0 0 (cons 233913194388 0 (cons 0 0 (cons 0 110023477864 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 85533587 (cons 0 0 (cons 189517218 0 (cons 0 0 (cons 0 538724720 (cons 0 0 (cons 308658362 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 81912652 0 (cons 0 0 (cons 0 2974217477 (cons 0 0 (cons 1820067668 0 (cons 0 0 (cons 0 440382000 nil)))))))) <|
  .cons 4 4 (cons 0 2282870 (cons 0 0 (cons 11953272 0 (cons 0 0 (cons 0 7424440 (cons 0 0 (cons 3331340 0 nil))))))) <|
  .cons 5 5 (cons 0 2282870 (cons 0 0 (cons 11953272 0 (cons 0 0 (cons 0 7424440 (cons 0 0 (cons 3331340 0 nil))))))) <|
  .nil

noncomputable def n18_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n18_x : Row := nil
noncomputable def n18_p : Row := nil

theorem n18_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n18_t n18_x n18_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n18_1 : checkOne 25 256 250 (cst 62499 0) 512 14 [15, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1] n18_t n18_x n18_p n18 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n18_2 : checkOne 25 256 252 (cst 63503 0) 512 14 [15, 12, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n18_t n18_x n18_p n18 = true := by decide +kernel

theorem n18_pos {a : ℝ} (h1 : (125 / 128 : ℝ) ≤ a) (h2 : a ≤ (63 / 64 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 250) (H := 1) (pipeNums_of_ok n18_n (by norm_num) (by norm_num) (by norm_num)) n18_1 n18_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n19 : Form :=
  .cons 0 0 (cons 18714793 0 (cons 0 0 (cons 49955630 0 (cons 0 0 (cons 0 46454112 (cons 0 0 (cons 19445246 0 nil))))))) <|
  .cons 0 2 (cons 608735541 0 (cons 0 0 (cons 4884335598 0 (cons 0 0 (cons 842076458 0 (cons 0 0 (cons 0 1026921202 nil))))))) <|
  .cons 0 3 (cons 2490011052 0 (cons 0 0 (cons 0 14803925206 (cons 0 0 (cons 19926508152 0 (cons 0 0 (cons 0 7769587785 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 22089238 (cons 0 0 (cons 0 2260895 (cons 0 0 (cons 11101721 0 (cons 0 0 (cons 0 7954732 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2080939 0 (cons 0 0 (cons 0 18835045 (cons 0 0 (cons 25302898 0 (cons 0 0 (cons 0 9008179 nil)))))))) <|
  .cons 1 1 (cons 18714793 0 (cons 0 0 (cons 49955630 0 (cons 0 0 (cons 0 46454112 (cons 0 0 (cons 19445246 0 nil))))))) <|
  .cons 1 2 (cons 0 2490011052 (cons 0 0 (cons 14803925206 0 (cons 0 0 (cons 0 19926508152 (cons 0 0 (cons 7769587785 0 nil))))))) <|
  .cons 1 3 (cons 608735541 0 (cons 0 0 (cons 4884335598 0 (cons 0 0 (cons 842076458 0 (cons 0 0 (cons 0 1026921202 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2080939 (cons 0 0 (cons 18835045 0 (cons 0 0 (cons 0 25302898 (cons 0 0 (cons 9008179 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 22089238 (cons 0 0 (cons 0 2260895 (cons 0 0 (cons 11101721 0 (cons 0 0 (cons 0 7954732 nil)))))))) <|
  .cons 2 2 (cons 0 26339997370 (cons 0 0 (cons 247113761204 0 (cons 0 0 (cons 235268840743 0 (cons 0 0 (cons 0 110637841248 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 84684789 0 (cons 0 0 (cons 0 2988727825 (cons 0 0 (cons 1835896598 0 (cons 0 0 (cons 0 443882729 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 83029575 0 (cons 0 0 (cons 0 185639514 (cons 0 0 (cons 541140552 0 (cons 0 0 (cons 0 312028012 nil)))))))) <|
  .cons 3 3 (cons 0 26339997370 (cons 0 0 (cons 247113761204 0 (cons 0 0 (cons 235268840743 0 (cons 0 0 (cons 0 110637841248 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 83029575 (cons 0 0 (cons 185639514 0 (cons 0 0 (cons 0 541140552 (cons 0 0 (cons 312028012 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 84684789 0 (cons 0 0 (cons 0 2988727825 (cons 0 0 (cons 1835896598 0 (cons 0 0 (cons 0 443882729 nil)))))))) <|
  .cons 4 4 (cons 0 2283667 (cons 0 0 (cons 11943262 0 (cons 0 0 (cons 0 7456995 (cons 0 0 (cons 3349141 0 nil))))))) <|
  .cons 5 5 (cons 0 2283667 (cons 0 0 (cons 11943262 0 (cons 0 0 (cons 0 7456995 (cons 0 0 (cons 3349141 0 nil))))))) <|
  .nil

noncomputable def n19_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n19_x : Row := nil
noncomputable def n19_p : Row := nil

theorem n19_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n19_t n19_x n19_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n19_1 : checkOne 25 256 252 (cst 63503 0) 512 14 [11, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1] n19_t n19_x n19_p n19 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n19_2 : checkOne 25 256 254 (cst 64515 0) 512 14 [15, 12, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n19_t n19_x n19_p n19 = true := by decide +kernel

theorem n19_pos {a : ℝ} (h1 : (63 / 64 : ℝ) ≤ a) (h2 : a ≤ (127 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 252) (H := 1) (pipeNums_of_ok n19_n (by norm_num) (by norm_num) (by norm_num)) n19_1 n19_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n20 : Form :=
  .cons 0 0 (cons 18643079 0 (cons 0 0 (cons 49606372 0 (cons 0 0 (cons 0 46165522 (cons 0 0 (cons 19219832 0 nil))))))) <|
  .cons 0 2 (cons 611035664 0 (cons 0 0 (cons 4895356561 0 (cons 0 0 (cons 827939185 0 (cons 0 0 (cons 0 1031161447 nil))))))) <|
  .cons 0 3 (cons 2488683143 0 (cons 0 0 (cons 0 14804712705 (cons 0 0 (cons 19942210245 0 (cons 0 0 (cons 0 7781049061 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 21977224 (cons 0 0 (cons 0 2274997 (cons 0 0 (cons 11194468 0 (cons 0 0 (cons 0 7962558 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2080764 0 (cons 0 0 (cons 0 18896492 (cons 0 0 (cons 25442363 0 (cons 0 0 (cons 0 9080942 nil)))))))) <|
  .cons 1 1 (cons 18643079 0 (cons 0 0 (cons 49606372 0 (cons 0 0 (cons 0 46165522 (cons 0 0 (cons 19219832 0 nil))))))) <|
  .cons 1 2 (cons 0 2488683143 (cons 0 0 (cons 14804712705 0 (cons 0 0 (cons 0 19942210245 (cons 0 0 (cons 7781049061 0 nil))))))) <|
  .cons 1 3 (cons 611035664 0 (cons 0 0 (cons 4895356561 0 (cons 0 0 (cons 827939185 0 (cons 0 0 (cons 0 1031161447 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2080764 (cons 0 0 (cons 18896492 0 (cons 0 0 (cons 0 25442363 (cons 0 0 (cons 9080942 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 21977224 (cons 0 0 (cons 0 2274997 (cons 0 0 (cons 11194468 0 (cons 0 0 (cons 0 7962558 nil)))))))) <|
  .cons 2 2 (cons 0 26207819337 (cons 0 0 (cons 247544554251 0 (cons 0 0 (cons 236568321579 0 (cons 0 0 (cons 0 111220651598 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 87468490 0 (cons 0 0 (cons 0 3002959489 (cons 0 0 (cons 1851343196 0 (cons 0 0 (cons 0 447189520 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 80517917 0 (cons 0 0 (cons 0 181537695 (cons 0 0 (cons 543367644 0 (cons 0 0 (cons 0 315439930 nil)))))))) <|
  .cons 3 3 (cons 0 26207819337 (cons 0 0 (cons 247544554251 0 (cons 0 0 (cons 236568321579 0 (cons 0 0 (cons 0 111220651598 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 80517917 (cons 0 0 (cons 181537695 0 (cons 0 0 (cons 0 543367644 (cons 0 0 (cons 315439930 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 87468490 0 (cons 0 0 (cons 0 3002959489 (cons 0 0 (cons 1851343196 0 (cons 0 0 (cons 0 447189520 nil)))))))) <|
  .cons 4 4 (cons 0 2284458 (cons 0 0 (cons 11933193 0 (cons 0 0 (cons 0 7488685 (cons 0 0 (cons 3366269 0 nil))))))) <|
  .cons 5 5 (cons 0 2284458 (cons 0 0 (cons 11933193 0 (cons 0 0 (cons 0 7488685 (cons 0 0 (cons 3366269 0 nil))))))) <|
  .nil

noncomputable def n20_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n20_x : Row := nil
noncomputable def n20_p : Row := nil

theorem n20_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n20_t n20_x n20_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n20_1 : checkOne 25 256 254 (cst 64515 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2] n20_t n20_x n20_p n20 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n20_2 : checkOne 25 256 256 (cst 65535 0) 512 14 [15, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n20_t n20_x n20_p n20 = true := by decide +kernel

theorem n20_pos {a : ℝ} (h1 : (127 / 128 : ℝ) ≤ a) (h2 : a ≤ (1 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 254) (H := 1) (pipeNums_of_ok n20_n (by norm_num) (by norm_num) (by norm_num)) n20_1 n20_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
