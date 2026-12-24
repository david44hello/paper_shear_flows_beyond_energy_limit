-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 8
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n24 : Form :=
  .cons 0 0 (cons 18334494 0 (cons 0 0 (cons 48328595 0 (cons 0 0 (cons 0 45108496 (cons 0 0 (cons 18344876 0 nil))))))) <|
  .cons 0 2 (cons 619178560 0 (cons 0 0 (cons 4938364083 0 (cons 0 0 (cons 768875625 0 (cons 0 0 (cons 0 1046284280 nil))))))) <|
  .cons 0 3 (cons 2480899126 0 (cons 0 0 (cons 0 14796569563 (cons 0 0 (cons 19993495360 0 (cons 0 0 (cons 0 7824377723 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 21529258 (cons 0 0 (cons 0 2359166 (cons 0 0 (cons 11564304 0 (cons 0 0 (cons 0 7977417 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2075193 0 (cons 0 0 (cons 0 19107001 (cons 0 0 (cons 25974520 0 (cons 0 0 (cons 0 9378453 nil)))))))) <|
  .cons 1 1 (cons 18334494 0 (cons 0 0 (cons 48328595 0 (cons 0 0 (cons 0 45108496 (cons 0 0 (cons 18344876 0 nil))))))) <|
  .cons 1 2 (cons 0 2480899126 (cons 0 0 (cons 14796569563 0 (cons 0 0 (cons 0 19993495360 (cons 0 0 (cons 7824377723 0 nil))))))) <|
  .cons 1 3 (cons 619178560 0 (cons 0 0 (cons 4938364083 0 (cons 0 0 (cons 768875625 0 (cons 0 0 (cons 0 1046284280 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2075193 (cons 0 0 (cons 19107001 0 (cons 0 0 (cons 0 25974520 (cons 0 0 (cons 9378453 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 21529258 (cons 0 0 (cons 0 2359166 (cons 0 0 (cons 11564304 0 (cons 0 0 (cons 0 7977417 nil)))))))) <|
  .cons 2 2 (cons 0 25755459097 (cons 0 0 (cons 249494257394 0 (cons 0 0 (cons 241204853643 0 (cons 0 0 (cons 0 113234330513 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 98689861 0 (cons 0 0 (cons 0 3057001179 (cons 0 0 (cons 1909090005 0 (cons 0 0 (cons 0 458412304 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 70285543 0 (cons 0 0 (cons 0 162639297 (cons 0 0 (cons 550344605 0 (cons 0 0 (cons 0 329632635 nil)))))))) <|
  .cons 3 3 (cons 0 25755459097 (cons 0 0 (cons 249494257394 0 (cons 0 0 (cons 241204853643 0 (cons 0 0 (cons 0 113234330513 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 70285543 (cons 0 0 (cons 162639297 0 (cons 0 0 (cons 0 550344605 (cons 0 0 (cons 329632635 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 98689861 0 (cons 0 0 (cons 0 3057001179 (cons 0 0 (cons 1909090005 0 (cons 0 0 (cons 0 458412304 nil)))))))) <|
  .cons 4 4 (cons 0 2287572 (cons 0 0 (cons 11891782 0 (cons 0 0 (cons 0 7605662 (cons 0 0 (cons 3427550 0 nil))))))) <|
  .cons 5 5 (cons 0 2287572 (cons 0 0 (cons 11891782 0 (cons 0 0 (cons 0 7605662 (cons 0 0 (cons 3427550 0 nil))))))) <|
  .nil

noncomputable def n24_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n24_x : Row := nil
noncomputable def n24_p : Row := nil

theorem n24_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n24_t n24_x n24_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n24_1 : checkOne 25 256 262 (cst 68643 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1] n24_t n24_x n24_p n24 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n24_2 : checkOne 25 256 264 (cst 69695 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n24_t n24_x n24_p n24 = true := by decide +kernel

theorem n24_pos {a : ℝ} (h1 : (131 / 128 : ℝ) ≤ a) (h2 : a ≤ (33 / 32 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 262) (H := 1) (pipeNums_of_ok n24_n (by norm_num) (by norm_num) (by norm_num)) n24_1 n24_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n25 : Form :=
  .cons 0 0 (cons 18252234 0 (cons 0 0 (cons 48036911 0 (cons 0 0 (cons 0 44865708 (cons 0 0 (cons 18131914 0 nil))))))) <|
  .cons 0 2 (cons 620954384 0 (cons 0 0 (cons 4948840814 0 (cons 0 0 (cons 753595516 0 (cons 0 0 (cons 0 1049650057 nil))))))) <|
  .cons 0 3 (cons 2478367276 0 (cons 0 0 (cons 0 14791850108 (cons 0 0 (cons 20003670512 0 (cons 0 0 (cons 0 7834721470 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 21416975 (cons 0 0 (cons 0 2387388 (cons 0 0 (cons 11656201 0 (cons 0 0 (cons 0 7976970 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2072427 0 (cons 0 0 (cons 0 19150883 (cons 0 0 (cons 26101845 0 (cons 0 0 (cons 0 9454957 nil)))))))) <|
  .cons 1 1 (cons 18252234 0 (cons 0 0 (cons 48036911 0 (cons 0 0 (cons 0 44865708 (cons 0 0 (cons 18131914 0 nil))))))) <|
  .cons 1 2 (cons 0 2478367276 (cons 0 0 (cons 14791850108 0 (cons 0 0 (cons 0 20003670512 (cons 0 0 (cons 7834721470 0 nil))))))) <|
  .cons 1 3 (cons 620954384 0 (cons 0 0 (cons 4948840814 0 (cons 0 0 (cons 753595516 0 (cons 0 0 (cons 0 1049650057 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2072427 (cons 0 0 (cons 19150883 0 (cons 0 0 (cons 0 26101845 (cons 0 0 (cons 9454957 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 21416975 (cons 0 0 (cons 0 2387388 (cons 0 0 (cons 11656201 0 (cons 0 0 (cons 0 7976970 nil)))))))) <|
  .cons 2 2 (cons 0 25660678683 (cons 0 0 (cons 250037492637 0 (cons 0 0 (cons 242224945726 0 (cons 0 0 (cons 0 113658558086 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 101510656 0 (cons 0 0 (cons 0 3069771776 (cons 0 0 (cons 1922473080 0 (cons 0 0 (cons 0 460704765 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 67656359 0 (cons 0 0 (cons 0 157242295 (cons 0 0 (cons 551605779 0 (cons 0 0 (cons 0 333347406 nil)))))))) <|
  .cons 3 3 (cons 0 25660678683 (cons 0 0 (cons 250037492637 0 (cons 0 0 (cons 242224945726 0 (cons 0 0 (cons 0 113658558086 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 67656359 (cons 0 0 (cons 157242295 0 (cons 0 0 (cons 0 551605779 (cons 0 0 (cons 333347406 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 101510656 0 (cons 0 0 (cons 0 3069771776 (cons 0 0 (cons 1922473080 0 (cons 0 0 (cons 0 460704765 nil)))))))) <|
  .cons 4 4 (cons 0 2288337 (cons 0 0 (cons 11881024 0 (cons 0 0 (cons 0 7632215 (cons 0 0 (cons 3440963 0 nil))))))) <|
  .cons 5 5 (cons 0 2288337 (cons 0 0 (cons 11881024 0 (cons 0 0 (cons 0 7632215 (cons 0 0 (cons 3440963 0 nil))))))) <|
  .nil

noncomputable def n25_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n25_x : Row := nil
noncomputable def n25_p : Row := nil

theorem n25_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n25_t n25_x n25_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n25_1 : checkOne 25 256 264 (cst 69695 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1] n25_t n25_x n25_p n25 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n25_2 : checkOne 25 256 266 (cst 70755 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n25_t n25_x n25_p n25 = true := by decide +kernel

theorem n25_pos {a : ℝ} (h1 : (33 / 32 : ℝ) ≤ a) (h2 : a ≤ (133 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 264) (H := 1) (pipeNums_of_ok n25_n (by norm_num) (by norm_num) (by norm_num)) n25_1 n25_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n26 : Form :=
  .cons 0 0 (cons 18168065 0 (cons 0 0 (cons 47755462 0 (cons 0 0 (cons 0 44630268 (cons 0 0 (cons 17920829 0 nil))))))) <|
  .cons 0 2 (cons 622628532 0 (cons 0 0 (cons 4959205161 0 (cons 0 0 (cons 738153545 0 (cons 0 0 (cons 0 1052869215 nil))))))) <|
  .cons 0 3 (cons 2475615161 0 (cons 0 0 (cons 0 14786117520 (cons 0 0 (cons 20012876963 0 (cons 0 0 (cons 0 7844917768 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 21304453 (cons 0 0 (cons 0 2418577 (cons 0 0 (cons 11747753 0 (cons 0 0 (cons 0 7974810 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2069042 0 (cons 0 0 (cons 0 19191279 (cons 0 0 (cons 26227145 0 (cons 0 0 (cons 0 9532500 nil)))))))) <|
  .cons 1 1 (cons 18168065 0 (cons 0 0 (cons 47755462 0 (cons 0 0 (cons 0 44630268 (cons 0 0 (cons 17920829 0 nil))))))) <|
  .cons 1 2 (cons 0 2475615161 (cons 0 0 (cons 14786117520 0 (cons 0 0 (cons 0 20012876963 (cons 0 0 (cons 7844917768 0 nil))))))) <|
  .cons 1 3 (cons 622628532 0 (cons 0 0 (cons 4959205161 0 (cons 0 0 (cons 738153545 0 (cons 0 0 (cons 0 1052869215 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2069042 (cons 0 0 (cons 19191279 0 (cons 0 0 (cons 0 26227145 (cons 0 0 (cons 9532500 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 21304453 (cons 0 0 (cons 0 2418577 (cons 0 0 (cons 11747753 0 (cons 0 0 (cons 0 7974810 nil)))))))) <|
  .cons 2 2 (cons 0 25572867758 (cons 0 0 (cons 250602673927 0 (cons 0 0 (cons 243189823302 0 (cons 0 0 (cons 0 114051119684 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 104334618 0 (cons 0 0 (cons 0 3082238688 (cons 0 0 (cons 1935417017 0 (cons 0 0 (cons 0 462785904 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 64988923 0 (cons 0 0 (cons 0 151558228 (cons 0 0 (cons 552674745 0 (cons 0 0 (cons 0 337140024 nil)))))))) <|
  .cons 3 3 (cons 0 25572867758 (cons 0 0 (cons 250602673927 0 (cons 0 0 (cons 243189823302 0 (cons 0 0 (cons 0 114051119684 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 64988923 (cons 0 0 (cons 151558228 0 (cons 0 0 (cons 0 552674745 (cons 0 0 (cons 337140024 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 104334618 0 (cons 0 0 (cons 0 3082238688 (cons 0 0 (cons 1935417017 0 (cons 0 0 (cons 0 462785904 nil)))))))) <|
  .cons 4 4 (cons 0 2289098 (cons 0 0 (cons 11870055 0 (cons 0 0 (cons 0 7657593 (cons 0 0 (cons 3453567 0 nil))))))) <|
  .cons 5 5 (cons 0 2289098 (cons 0 0 (cons 11870055 0 (cons 0 0 (cons 0 7657593 (cons 0 0 (cons 3453567 0 nil))))))) <|
  .nil

noncomputable def n26_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n26_x : Row := nil
noncomputable def n26_p : Row := nil

theorem n26_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n26_t n26_x n26_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n26_1 : checkOne 25 256 266 (cst 70755 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2] n26_t n26_x n26_p n26 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n26_2 : checkOne 25 256 268 (cst 71823 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n26_t n26_x n26_p n26 = true := by decide +kernel

theorem n26_pos {a : ℝ} (h1 : (133 / 128 : ℝ) ≤ a) (h2 : a ≤ (67 / 64 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 266) (H := 1) (pipeNums_of_ok n26_n (by norm_num) (by norm_num) (by norm_num)) n26_1 n26_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
