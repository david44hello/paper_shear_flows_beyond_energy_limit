-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 5
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n15 : Form :=
  .cons 0 0 (cons 4709727 0 (cons 0 0 (cons 15677564 0 (cons 0 0 (cons 0 20579440 (cons 0 0 (cons 10520828 0 nil))))))) <|
  .cons 0 2 (cons 73612221 0 (cons 0 0 (cons 609163732 0 (cons 0 0 (cons 66940254 0 (cons 0 0 (cons 0 126899770 nil))))))) <|
  .cons 0 3 (cons 308463491 0 (cons 0 0 (cons 0 1818119836 (cons 0 0 (cons 2461928124 0 (cons 0 0 (cons 0 977167815 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 6441680 (cons 0 0 (cons 1652841 0 (cons 0 0 (cons 3231564 0 (cons 0 0 (cons 0 3753273 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 991608 0 (cons 0 0 (cons 0 5765702 (cons 0 0 (cons 6458460 0 (cons 0 0 (cons 0 1776899 nil)))))))) <|
  .cons 1 1 (cons 4709727 0 (cons 0 0 (cons 15677564 0 (cons 0 0 (cons 0 20579440 (cons 0 0 (cons 10520828 0 nil))))))) <|
  .cons 1 2 (cons 0 308463491 (cons 0 0 (cons 1818119836 0 (cons 0 0 (cons 0 2461928124 (cons 0 0 (cons 977167815 0 nil))))))) <|
  .cons 1 3 (cons 73612221 0 (cons 0 0 (cons 609163732 0 (cons 0 0 (cons 66940254 0 (cons 0 0 (cons 0 126899770 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 991608 (cons 0 0 (cons 5765702 0 (cons 0 0 (cons 0 6458460 (cons 0 0 (cons 1776899 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 6441680 (cons 0 0 (cons 1652841 0 (cons 0 0 (cons 3231564 0 (cons 0 0 (cons 0 3753273 nil)))))))) <|
  .cons 2 2 (cons 0 1745387723 (cons 0 0 (cons 13966319888 0 (cons 0 0 (cons 19153394886 0 (cons 0 0 (cons 0 11051239165 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 16311468 0 (cons 0 0 (cons 0 391898182 (cons 0 0 (cons 296403865 0 (cons 0 0 (cons 0 101131081 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 34884614 0 (cons 0 0 (cons 0 94695786 (cons 0 0 (cons 126711677 0 (cons 0 0 (cons 0 50918621 nil)))))))) <|
  .cons 3 3 (cons 0 1745387723 (cons 0 0 (cons 13966319888 0 (cons 0 0 (cons 19153394886 0 (cons 0 0 (cons 0 11051239165 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 34884614 (cons 0 0 (cons 94695786 0 (cons 0 0 (cons 0 126711677 (cons 0 0 (cons 50918621 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 16311468 0 (cons 0 0 (cons 0 391898182 (cons 0 0 (cons 296403865 0 (cons 0 0 (cons 0 101131081 nil)))))))) <|
  .cons 4 4 (cons 0 555808 (cons 0 0 (cons 3102877 0 (cons 0 0 (cons 0 2491971 (cons 0 0 (cons 1341302 0 nil))))))) <|
  .cons 5 5 (cons 0 555808 (cons 0 0 (cons 3102877 0 (cons 0 0 (cons 0 2491971 (cons 0 0 (cons 1341302 0 nil))))))) <|
  .nil

noncomputable def n15_t : Row := (cons 0 0 (cons 0 8536457216 nil))
noncomputable def n15_x : Row := nil
noncomputable def n15_p : Row := nil

theorem n15_n : numsOk 25 128 100 8141 (2 ^ 21) tB nil nil n15_t n15_x n15_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n15_1 : checkOne 25 128 120 (cst 14399 0) 512 14 [15, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3] n15_t n15_x n15_p n15 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n15_2 : checkOne 25 128 122 (cst 14883 0) 512 14 [20, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n15_t n15_x n15_p n15 = true := by decide +kernel

theorem n15_pos {a : ℝ} (h1 : (15 / 16 : ℝ) ≤ a) (h2 : a ≤ (61 / 64 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 120) (H := 1) (pipeNums_of_ok n15_n (by norm_num) (by norm_num) (by norm_num)) n15_1 n15_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n16 : Form :=
  .cons 0 0 (cons 4690214 0 (cons 0 0 (cons 15485033 0 (cons 0 0 (cons 0 20528201 (cons 0 0 (cons 10522163 0 nil))))))) <|
  .cons 0 2 (cons 74465954 0 (cons 0 0 (cons 612471213 0 (cons 0 0 (cons 62328764 0 (cons 0 0 (cons 0 126650446 nil))))))) <|
  .cons 0 3 (cons 309112911 0 (cons 0 0 (cons 0 1820688118 (cons 0 0 (cons 2466051624 0 (cons 0 0 (cons 0 978946230 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 6395144 (cons 0 0 (cons 1645484 0 (cons 0 0 (cons 3374747 0 (cons 0 0 (cons 0 3856884 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1007800 0 (cons 0 0 (cons 0 5846365 (cons 0 0 (cons 6530845 0 (cons 0 0 (cons 0 1780685 nil)))))))) <|
  .cons 1 1 (cons 4690214 0 (cons 0 0 (cons 15485033 0 (cons 0 0 (cons 0 20528201 (cons 0 0 (cons 10522163 0 nil))))))) <|
  .cons 1 2 (cons 0 309112911 (cons 0 0 (cons 1820688118 0 (cons 0 0 (cons 0 2466051624 (cons 0 0 (cons 978946230 0 nil))))))) <|
  .cons 1 3 (cons 74465954 0 (cons 0 0 (cons 612471213 0 (cons 0 0 (cons 62328764 0 (cons 0 0 (cons 0 126650446 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1007800 (cons 0 0 (cons 5846365 0 (cons 0 0 (cons 0 6530845 (cons 0 0 (cons 1780685 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 6395144 (cons 0 0 (cons 1645484 0 (cons 0 0 (cons 3374747 0 (cons 0 0 (cons 0 3856884 nil)))))))) <|
  .cons 2 2 (cons 0 1713209438 (cons 0 0 (cons 13941696987 0 (cons 0 0 (cons 19566902681 0 (cons 0 0 (cons 0 11315369217 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 17441982 0 (cons 0 0 (cons 0 398674355 (cons 0 0 (cons 306438930 0 (cons 0 0 (cons 0 105766720 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 35005567 0 (cons 0 0 (cons 0 96946635 (cons 0 0 (cons 129609412 0 (cons 0 0 (cons 0 51529974 nil)))))))) <|
  .cons 3 3 (cons 0 1713209438 (cons 0 0 (cons 13941696987 0 (cons 0 0 (cons 19566902681 0 (cons 0 0 (cons 0 11315369217 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 35005567 (cons 0 0 (cons 96946635 0 (cons 0 0 (cons 0 129609412 (cons 0 0 (cons 51529974 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 17441982 0 (cons 0 0 (cons 0 398674355 (cons 0 0 (cons 306438930 0 (cons 0 0 (cons 0 105766720 nil)))))))) <|
  .cons 4 4 (cons 0 557244 (cons 0 0 (cons 3114970 0 (cons 0 0 (cons 0 2552351 (cons 0 0 (cons 1380164 0 nil))))))) <|
  .cons 5 5 (cons 0 557244 (cons 0 0 (cons 3114970 0 (cons 0 0 (cons 0 2552351 (cons 0 0 (cons 1380164 0 nil))))))) <|
  .nil

noncomputable def n16_t : Row := (cons 0 0 (cons 0 8536457216 nil))
noncomputable def n16_x : Row := nil
noncomputable def n16_p : Row := nil

theorem n16_n : numsOk 25 128 100 8141 (2 ^ 21) tB nil nil n16_t n16_x n16_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n16_1 : checkOne 25 128 122 (cst 14883 0) 512 14 [11, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2] n16_t n16_x n16_p n16 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n16_2 : checkOne 25 128 124 (cst 15375 0) 512 14 [20, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n16_t n16_x n16_p n16 = true := by decide +kernel

theorem n16_pos {a : ℝ} (h1 : (61 / 64 : ℝ) ≤ a) (h2 : a ≤ (31 / 32 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 122) (H := 1) (pipeNums_of_ok n16_n (by norm_num) (by norm_num) (by norm_num)) n16_1 n16_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n17 : Form :=
  .cons 0 0 (cons 18851311 0 (cons 0 0 (cons 50692690 0 (cons 0 0 (cons 0 47064794 (cons 0 0 (cons 19905611 0 nil))))))) <|
  .cons 0 2 (cons 603814208 0 (cons 0 0 (cons 4861969180 0 (cons 0 0 (cons 869435073 0 (cons 0 0 (cons 0 1017827467 nil))))))) <|
  .cons 0 3 (cons 2491887065 0 (cons 0 0 (cons 0 14798797190 (cons 0 0 (cons 19891324917 0 (cons 0 0 (cons 0 7745693743 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 22313813 (cons 0 0 (cons 0 2240461 (cons 0 0 (cons 10916252 0 (cons 0 0 (cons 0 7934311 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2080100 0 (cons 0 0 (cons 0 18701651 (cons 0 0 (cons 25015342 0 (cons 0 0 (cons 0 8863808 nil)))))))) <|
  .cons 1 1 (cons 18851311 0 (cons 0 0 (cons 50692690 0 (cons 0 0 (cons 0 47064794 (cons 0 0 (cons 19905611 0 nil))))))) <|
  .cons 1 2 (cons 0 2491887065 (cons 0 0 (cons 14798797190 0 (cons 0 0 (cons 0 19891324917 (cons 0 0 (cons 7745693743 0 nil))))))) <|
  .cons 1 3 (cons 603814208 0 (cons 0 0 (cons 4861969180 0 (cons 0 0 (cons 869435073 0 (cons 0 0 (cons 0 1017827467 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2080100 (cons 0 0 (cons 18701651 0 (cons 0 0 (cons 0 25015342 (cons 0 0 (cons 8863808 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 22313813 (cons 0 0 (cons 0 2240461 (cons 0 0 (cons 10916252 0 (cons 0 0 (cons 0 7934311 nil)))))))) <|
  .cons 2 2 (cons 0 26628100281 (cons 0 0 (cons 246319928325 0 (cons 0 0 (cons 232501709381 0 (cons 0 0 (cons 0 109377859278 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 79153854 0 (cons 0 0 (cons 0 2959434846 (cons 0 0 (cons 1803869852 0 (cons 0 0 (cons 0 436691800 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 88036074 0 (cons 0 0 (cons 0 193186409 (cons 0 0 (cons 536125021 0 (cons 0 0 (cons 0 305324922 nil)))))))) <|
  .cons 3 3 (cons 0 26628100281 (cons 0 0 (cons 246319928325 0 (cons 0 0 (cons 232501709381 0 (cons 0 0 (cons 0 109377859278 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 88036074 (cons 0 0 (cons 193186409 0 (cons 0 0 (cons 0 536125021 (cons 0 0 (cons 305324922 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 79153854 0 (cons 0 0 (cons 0 2959434846 (cons 0 0 (cons 1803869852 0 (cons 0 0 (cons 0 436691800 nil)))))))) <|
  .cons 4 4 (cons 0 2282068 (cons 0 0 (cons 11963249 0 (cons 0 0 (cons 0 7391088 (cons 0 0 (cons 3312900 0 nil))))))) <|
  .cons 5 5 (cons 0 2282068 (cons 0 0 (cons 11963249 0 (cons 0 0 (cons 0 7391088 (cons 0 0 (cons 3312900 0 nil))))))) <|
  .nil

noncomputable def n17_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n17_x : Row := nil
noncomputable def n17_p : Row := nil

theorem n17_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n17_t n17_x n17_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n17_1 : checkOne 25 256 248 (cst 61503 0) 512 14 [15, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1] n17_t n17_x n17_p n17 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n17_2 : checkOne 25 256 250 (cst 62499 0) 512 14 [15, 12, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n17_t n17_x n17_p n17 = true := by decide +kernel

theorem n17_pos {a : ℝ} (h1 : (31 / 32 : ℝ) ≤ a) (h2 : a ≤ (125 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 248) (H := 1) (pipeNums_of_ok n17_n (by norm_num) (by norm_num) (by norm_num)) n17_1 n17_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
