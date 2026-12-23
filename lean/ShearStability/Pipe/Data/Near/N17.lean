-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 17
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n51 : Form :=
  .cons 0 0 (cons 3923109 0 (cons 0 0 (cons 12479038 0 (cons 0 0 (cons 0 16531287 (cons 0 0 (cons 7512869 0 nil))))))) <|
  .cons 0 2 (cons 81027251 0 (cons 0 0 (cons 630251088 0 (cons 0 0 (cons 88114511 0 (cons 0 0 (cons 0 213181405 nil))))))) <|
  .cons 0 3 (cons 298533134 0 (cons 0 0 (cons 0 1802718643 (cons 0 0 (cons 2510578279 0 (cons 0 0 (cons 0 1021826989 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 5102184 (cons 0 0 (cons 0 259237 (cons 0 0 (cons 6403640 0 (cons 0 0 (cons 0 4868505 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1132420 0 (cons 0 0 (cons 0 6762527 (cons 0 0 (cons 8035706 0 (cons 0 0 (cons 0 2439018 nil)))))))) <|
  .cons 1 1 (cons 3923109 0 (cons 0 0 (cons 12479038 0 (cons 0 0 (cons 0 16531287 (cons 0 0 (cons 7512869 0 nil))))))) <|
  .cons 1 2 (cons 0 298533134 (cons 0 0 (cons 1802718643 0 (cons 0 0 (cons 0 2510578279 (cons 0 0 (cons 1021826989 0 nil))))))) <|
  .cons 1 3 (cons 81027251 0 (cons 0 0 (cons 630251088 0 (cons 0 0 (cons 88114511 0 (cons 0 0 (cons 0 213181405 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1132420 (cons 0 0 (cons 6762527 0 (cons 0 0 (cons 0 8035706 (cons 0 0 (cons 2439018 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 5102184 (cons 0 0 (cons 0 259237 (cons 0 0 (cons 6403640 0 (cons 0 0 (cons 0 4868505 nil)))))))) <|
  .cons 2 2 (cons 0 1460402652 (cons 0 0 (cons 14453127465 0 (cons 0 0 (cons 25049985669 0 (cons 0 0 (cons 0 15145382030 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 41944368 0 (cons 0 0 (cons 0 515328018 (cons 0 0 (cons 460594499 0 (cons 0 0 (cons 0 161887137 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 23515012 0 (cons 0 0 (cons 0 89836150 (cons 0 0 (cons 158141865 0 (cons 0 0 (cons 0 73216816 nil)))))))) <|
  .cons 3 3 (cons 0 1460402652 (cons 0 0 (cons 14453127465 0 (cons 0 0 (cons 25049985669 0 (cons 0 0 (cons 0 15145382030 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 23515012 (cons 0 0 (cons 89836150 0 (cons 0 0 (cons 0 158141865 (cons 0 0 (cons 73216816 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 41944368 0 (cons 0 0 (cons 0 515328018 (cons 0 0 (cons 460594499 0 (cons 0 0 (cons 0 161887137 nil)))))))) <|
  .cons 4 4 (cons 0 588684 (cons 0 0 (cons 3319890 0 (cons 0 0 (cons 0 3373581 (cons 0 0 (cons 1829319 0 nil))))))) <|
  .cons 5 5 (cons 0 588684 (cons 0 0 (cons 3319890 0 (cons 0 0 (cons 0 3373581 (cons 0 0 (cons 1829319 0 nil))))))) <|
  .nil

noncomputable def n51_t : Row := (cons 0 0 (cons 0 8536457216 nil))
noncomputable def n51_x : Row := nil
noncomputable def n51_p : Row := nil

theorem n51_n : numsOk 25 128 100 8141 (2 ^ 21) tB nil nil n51_t n51_x n51_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n51_1 : checkOne 25 128 160 (cst 25599 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3] n51_t n51_x n51_p n51 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n51_2 : checkOne 25 128 162 (cst 26243 0) 512 14 [20, 12, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3] n51_t n51_x n51_p n51 = true := by decide +kernel

theorem n51_pos {a : ℝ} (h1 : (5 / 4 : ℝ) ≤ a) (h2 : a ≤ (81 / 64 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 160) (H := 1) (pipeNums_of_ok n51_n (by norm_num) (by norm_num) (by norm_num)) n51_1 n51_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n52 : Form :=
  .cons 0 0 (cons 3862962 0 (cons 0 0 (cons 12378857 0 (cons 0 0 (cons 0 16253685 (cons 0 0 (cons 7266856 0 nil))))))) <|
  .cons 0 2 (cons 80819890 0 (cons 0 0 (cons 631446415 0 (cons 0 0 (cons 89000010 0 (cons 0 0 (cons 0 217885981 nil))))))) <|
  .cons 0 3 (cons 296734236 0 (cons 0 0 (cons 0 1796725844 (cons 0 0 (cons 2508242045 0 (cons 0 0 (cons 0 1023269445 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 5018463 (cons 0 0 (cons 0 409804 (cons 0 0 (cons 6516296 0 (cons 0 0 (cons 0 4847125 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1112366 0 (cons 0 0 (cons 0 6721577 (cons 0 0 (cons 8071031 0 (cons 0 0 (cons 0 2495031 nil)))))))) <|
  .cons 1 1 (cons 3862962 0 (cons 0 0 (cons 12378857 0 (cons 0 0 (cons 0 16253685 (cons 0 0 (cons 7266856 0 nil))))))) <|
  .cons 1 2 (cons 0 296734236 (cons 0 0 (cons 1796725844 0 (cons 0 0 (cons 0 2508242045 (cons 0 0 (cons 1023269445 0 nil))))))) <|
  .cons 1 3 (cons 80819890 0 (cons 0 0 (cons 631446415 0 (cons 0 0 (cons 89000010 0 (cons 0 0 (cons 0 217885981 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1112366 (cons 0 0 (cons 6721577 0 (cons 0 0 (cons 0 8071031 (cons 0 0 (cons 2495031 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 5018463 (cons 0 0 (cons 0 409804 (cons 0 0 (cons 6516296 0 (cons 0 0 (cons 0 4847125 nil)))))))) <|
  .cons 2 2 (cons 0 1468642732 (cons 0 0 (cons 14590462011 0 (cons 0 0 (cons 25063152698 0 (cons 0 0 (cons 0 15180596140 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 42718534 0 (cons 0 0 (cons 0 518168345 (cons 0 0 (cons 463428217 0 (cons 0 0 (cons 0 161968078 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 21988572 0 (cons 0 0 (cons 0 85777279 (cons 0 0 (cons 157111106 0 (cons 0 0 (cons 0 74700572 nil)))))))) <|
  .cons 3 3 (cons 0 1468642732 (cons 0 0 (cons 14590462011 0 (cons 0 0 (cons 25063152698 0 (cons 0 0 (cons 0 15180596140 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 21988572 (cons 0 0 (cons 85777279 0 (cons 0 0 (cons 0 157111106 (cons 0 0 (cons 74700572 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 42718534 0 (cons 0 0 (cons 0 518168345 (cons 0 0 (cons 463428217 0 (cons 0 0 (cons 0 161968078 nil)))))))) <|
  .cons 4 4 (cons 0 589965 (cons 0 0 (cons 3319637 0 (cons 0 0 (cons 0 3377996 (cons 0 0 (cons 1825368 0 nil))))))) <|
  .cons 5 5 (cons 0 589965 (cons 0 0 (cons 3319637 0 (cons 0 0 (cons 0 3377996 (cons 0 0 (cons 1825368 0 nil))))))) <|
  .nil

noncomputable def n52_t : Row := (cons 0 0 (cons 0 8536457216 nil))
noncomputable def n52_x : Row := nil
noncomputable def n52_p : Row := nil

theorem n52_n : numsOk 25 128 100 8141 (2 ^ 21) tB nil nil n52_t n52_x n52_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n52_1 : checkOne 25 128 162 (cst 26243 0) 512 14 [15, 12, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 2] n52_t n52_x n52_p n52 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n52_2 : checkOne 25 128 164 (cst 26895 0) 512 14 [20, 16, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 1] n52_t n52_x n52_p n52 = true := by decide +kernel

theorem n52_pos {a : ℝ} (h1 : (81 / 64 : ℝ) ≤ a) (h2 : a ≤ (41 / 32 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 162) (H := 1) (pipeNums_of_ok n52_n (by norm_num) (by norm_num) (by norm_num)) n52_1 n52_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n53 : Form :=
  .cons 0 0 (cons 3801958 0 (cons 0 0 (cons 12283464 0 (cons 0 0 (cons 0 15980059 (cons 0 0 (cons 7023335 0 nil))))))) <|
  .cons 0 2 (cons 80573026 0 (cons 0 0 (cons 632797077 0 (cons 0 0 (cons 89265421 0 (cons 0 0 (cons 0 222098655 nil))))))) <|
  .cons 0 3 (cons 294874614 0 (cons 0 0 (cons 0 1790367938 (cons 0 0 (cons 2505406256 0 (cons 0 0 (cons 0 1024532089 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 4934447 (cons 0 0 (cons 0 558622 (cons 0 0 (cons 6618769 0 (cons 0 0 (cons 0 4818685 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1089409 0 (cons 0 0 (cons 0 6670898 (cons 0 0 (cons 8099557 0 (cons 0 0 (cons 0 2551352 nil)))))))) <|
  .cons 1 1 (cons 3801958 0 (cons 0 0 (cons 12283464 0 (cons 0 0 (cons 0 15980059 (cons 0 0 (cons 7023335 0 nil))))))) <|
  .cons 1 2 (cons 0 294874614 (cons 0 0 (cons 1790367938 0 (cons 0 0 (cons 0 2505406256 (cons 0 0 (cons 1024532089 0 nil))))))) <|
  .cons 1 3 (cons 80573026 0 (cons 0 0 (cons 632797077 0 (cons 0 0 (cons 89265421 0 (cons 0 0 (cons 0 222098655 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1089409 (cons 0 0 (cons 6670898 0 (cons 0 0 (cons 0 8099557 (cons 0 0 (cons 2551352 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 4934447 (cons 0 0 (cons 0 558622 (cons 0 0 (cons 6618769 0 (cons 0 0 (cons 0 4818685 nil)))))))) <|
  .cons 2 2 (cons 0 1478113197 (cons 0 0 (cons 14738196081 0 (cons 0 0 (cons 25043712089 0 (cons 0 0 (cons 0 15193400972 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 43409105 0 (cons 0 0 (cons 0 520535482 (cons 0 0 (cons 465584480 0 (cons 0 0 (cons 0 161745241 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 20386687 0 (cons 0 0 (cons 0 81401765 (cons 0 0 (cons 155821773 0 (cons 0 0 (cons 0 76182788 nil)))))))) <|
  .cons 3 3 (cons 0 1478113197 (cons 0 0 (cons 14738196081 0 (cons 0 0 (cons 25043712089 0 (cons 0 0 (cons 0 15193400972 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 20386687 (cons 0 0 (cons 81401765 0 (cons 0 0 (cons 0 155821773 (cons 0 0 (cons 76182788 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 43409105 0 (cons 0 0 (cons 0 520535482 (cons 0 0 (cons 465584480 0 (cons 0 0 (cons 0 161745241 nil)))))))) <|
  .cons 4 4 (cons 0 591157 (cons 0 0 (cons 3317679 0 (cons 0 0 (cons 0 3377822 (cons 0 0 (cons 1818552 0 nil))))))) <|
  .cons 5 5 (cons 0 591157 (cons 0 0 (cons 3317679 0 (cons 0 0 (cons 0 3377822 (cons 0 0 (cons 1818552 0 nil))))))) <|
  .nil

noncomputable def n53_t : Row := (cons 0 0 (cons 0 8536457216 nil))
noncomputable def n53_x : Row := nil
noncomputable def n53_p : Row := nil

theorem n53_n : numsOk 25 128 100 8141 (2 ^ 21) tB nil nil n53_t n53_x n53_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n53_1 : checkOne 25 128 164 (cst 26895 0) 512 14 [15, 12, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2] n53_t n53_x n53_p n53 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n53_2 : checkOne 25 128 166 (cst 27555 0) 512 14 [20, 16, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] n53_t n53_x n53_p n53 = true := by decide +kernel

theorem n53_pos {a : ℝ} (h1 : (41 / 32 : ℝ) ≤ a) (h2 : a ≤ (83 / 64 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 164) (H := 1) (pipeNums_of_ok n53_n (by norm_num) (by norm_num) (by norm_num)) n53_1 n53_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
