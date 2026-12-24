-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 9
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n27 : Form :=
  .cons 0 0 (cons 18082011 0 (cons 0 0 (cons 47485004 0 (cons 0 0 (cons 0 44404875 (cons 0 0 (cons 17713581 0 nil))))))) <|
  .cons 0 2 (cons 624200929 0 (cons 0 0 (cons 4969489391 0 (cons 0 0 (cons 722466709 0 (cons 0 0 (cons 0 1055882520 nil))))))) <|
  .cons 0 3 (cons 2472644776 0 (cons 0 0 (cons 0 14779348989 (cons 0 0 (cons 20021064678 0 (cons 0 0 (cons 0 7854943550 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 21191927 (cons 0 0 (cons 0 2452108 (cons 0 0 (cons 11839144 0 (cons 0 0 (cons 0 7971552 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2065129 0 (cons 0 0 (cons 0 19228351 (cons 0 0 (cons 26350214 0 (cons 0 0 (cons 0 9610794 nil)))))))) <|
  .cons 1 1 (cons 18082011 0 (cons 0 0 (cons 47485004 0 (cons 0 0 (cons 0 44404875 (cons 0 0 (cons 17713581 0 nil))))))) <|
  .cons 1 2 (cons 0 2472644776 (cons 0 0 (cons 14779348989 0 (cons 0 0 (cons 0 20021064678 (cons 0 0 (cons 7854943550 0 nil))))))) <|
  .cons 1 3 (cons 624200929 0 (cons 0 0 (cons 4969489391 0 (cons 0 0 (cons 722466709 0 (cons 0 0 (cons 0 1055882520 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2065129 (cons 0 0 (cons 19228351 0 (cons 0 0 (cons 0 26350214 (cons 0 0 (cons 9610794 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 21191927 (cons 0 0 (cons 0 2452108 (cons 0 0 (cons 11839144 0 (cons 0 0 (cons 0 7971552 nil)))))))) <|
  .cons 2 2 (cons 0 25492007120 (cons 0 0 (cons 251188814585 0 (cons 0 0 (cons 244104047850 0 (cons 0 0 (cons 0 114415788504 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 107163022 0 (cons 0 0 (cons 0 3094416268 (cons 0 0 (cons 1947967585 0 (cons 0 0 (cons 0 464691998 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 62296734 0 (cons 0 0 (cons 0 145627526 (cons 0 0 (cons 553576200 0 (cons 0 0 (cons 0 341007738 nil)))))))) <|
  .cons 3 3 (cons 0 25492007120 (cons 0 0 (cons 251188814585 0 (cons 0 0 (cons 244104047850 0 (cons 0 0 (cons 0 114415788504 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 62296734 (cons 0 0 (cons 145627526 0 (cons 0 0 (cons 0 553576200 (cons 0 0 (cons 341007738 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 107163022 0 (cons 0 0 (cons 0 3094416268 (cons 0 0 (cons 1947967585 0 (cons 0 0 (cons 0 464691998 nil)))))))) <|
  .cons 4 4 (cons 0 2289850 (cons 0 0 (cons 11858917 0 (cons 0 0 (cons 0 7681992 (cons 0 0 (cons 3465522 0 nil))))))) <|
  .cons 5 5 (cons 0 2289850 (cons 0 0 (cons 11858917 0 (cons 0 0 (cons 0 7681992 (cons 0 0 (cons 3465522 0 nil))))))) <|
  .nil

noncomputable def n27_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n27_x : Row := nil
noncomputable def n27_p : Row := nil

theorem n27_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n27_t n27_x n27_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n27_1 : checkOne 25 256 268 (cst 71823 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2] n27_t n27_x n27_p n27 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n27_2 : checkOne 25 256 270 (cst 72899 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n27_t n27_x n27_p n27 = true := by decide +kernel

theorem n27_pos {a : ℝ} (h1 : (67 / 64 : ℝ) ≤ a) (h2 : a ≤ (135 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 268) (H := 1) (pipeNums_of_ok n27_n (by norm_num) (by norm_num) (by norm_num)) n27_1 n27_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n28 : Form :=
  .cons 0 0 (cons 17994300 0 (cons 0 0 (cons 47222346 0 (cons 0 0 (cons 0 44182419 (cons 0 0 (cons 17506100 0 nil))))))) <|
  .cons 0 2 (cons 625677954 0 (cons 0 0 (cons 4979566837 0 (cons 0 0 (cons 706845936 0 (cons 0 0 (cons 0 1058854968 nil))))))) <|
  .cons 0 3 (cons 2469482950 0 (cons 0 0 (cons 0 14771755039 (cons 0 0 (cons 20028603542 0 (cons 0 0 (cons 0 7864989177 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 21078789 (cons 0 0 (cons 0 2489046 (cons 0 0 (cons 11929766 0 (cons 0 0 (cons 0 7966167 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2060624 0 (cons 0 0 (cons 0 19262596 (cons 0 0 (cons 26472651 0 (cons 0 0 (cons 0 9690906 nil)))))))) <|
  .cons 1 1 (cons 17994300 0 (cons 0 0 (cons 47222346 0 (cons 0 0 (cons 0 44182419 (cons 0 0 (cons 17506100 0 nil))))))) <|
  .cons 1 2 (cons 0 2469482950 (cons 0 0 (cons 14771755039 0 (cons 0 0 (cons 0 20028603542 (cons 0 0 (cons 7864989177 0 nil))))))) <|
  .cons 1 3 (cons 625677954 0 (cons 0 0 (cons 4979566837 0 (cons 0 0 (cons 706845936 0 (cons 0 0 (cons 0 1058854968 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2060624 (cons 0 0 (cons 19262596 0 (cons 0 0 (cons 0 26472651 (cons 0 0 (cons 9690906 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 21078789 (cons 0 0 (cons 0 2489046 (cons 0 0 (cons 11929766 0 (cons 0 0 (cons 0 7966167 nil)))))))) <|
  .cons 2 2 (cons 0 25417264881 (cons 0 0 (cons 251793642498 0 (cons 0 0 (cons 244964874469 0 (cons 0 0 (cons 0 114747242154 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 110001236 0 (cons 0 0 (cons 0 3106292041 (cons 0 0 (cons 1960034984 0 (cons 0 0 (cons 0 466356411 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 59542273 0 (cons 0 0 (cons 0 139362329 (cons 0 0 (cons 554292864 0 (cons 0 0 (cons 0 344987991 nil)))))))) <|
  .cons 3 3 (cons 0 25417264881 (cons 0 0 (cons 251793642498 0 (cons 0 0 (cons 244964874469 0 (cons 0 0 (cons 0 114747242154 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 59542273 (cons 0 0 (cons 139362329 0 (cons 0 0 (cons 0 554292864 (cons 0 0 (cons 344987991 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 110001236 0 (cons 0 0 (cons 0 3106292041 (cons 0 0 (cons 1960034984 0 (cons 0 0 (cons 0 466356411 nil)))))))) <|
  .cons 4 4 (cons 0 2290596 (cons 0 0 (cons 11847452 0 (cons 0 0 (cons 0 7704973 (cons 0 0 (cons 3476555 0 nil))))))) <|
  .cons 5 5 (cons 0 2290596 (cons 0 0 (cons 11847452 0 (cons 0 0 (cons 0 7704973 (cons 0 0 (cons 3476555 0 nil))))))) <|
  .nil

noncomputable def n28_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n28_x : Row := nil
noncomputable def n28_p : Row := nil

theorem n28_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n28_t n28_x n28_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n28_1 : checkOne 25 256 270 (cst 72899 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1] n28_t n28_x n28_p n28 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n28_2 : checkOne 25 256 272 (cst 73983 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n28_t n28_x n28_p n28 = true := by decide +kernel

theorem n28_pos {a : ℝ} (h1 : (135 / 128 : ℝ) ≤ a) (h2 : a ≤ (17 / 16 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 270) (H := 1) (pipeNums_of_ok n28_n (by norm_num) (by norm_num) (by norm_num)) n28_1 n28_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n29 : Form :=
  .cons 0 0 (cons 17904836 0 (cons 0 0 (cons 46969747 0 (cons 0 0 (cons 0 43968308 (cons 0 0 (cons 17301555 0 nil))))))) <|
  .cons 0 2 (cons 627055751 0 (cons 0 0 (cons 4989575034 0 (cons 0 0 (cons 691008103 0 (cons 0 0 (cons 0 1061646152 nil))))))) <|
  .cons 0 3 (cons 2466116438 0 (cons 0 0 (cons 0 14763176451 (cons 0 0 (cons 20035173570 0 (cons 0 0 (cons 0 7874878348 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 20965501 (cons 0 0 (cons 0 2528575 (cons 0 0 (cons 12020111 0 (cons 0 0 (cons 0 7959468 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2055442 0 (cons 0 0 (cons 0 19293278 (cons 0 0 (cons 26592881 0 (cons 0 0 (cons 0 9771891 nil)))))))) <|
  .cons 1 1 (cons 17904836 0 (cons 0 0 (cons 46969747 0 (cons 0 0 (cons 0 43968308 (cons 0 0 (cons 17301555 0 nil))))))) <|
  .cons 1 2 (cons 0 2466116438 (cons 0 0 (cons 14763176451 0 (cons 0 0 (cons 0 20035173570 (cons 0 0 (cons 7874878348 0 nil))))))) <|
  .cons 1 3 (cons 627055751 0 (cons 0 0 (cons 4989575034 0 (cons 0 0 (cons 691008103 0 (cons 0 0 (cons 0 1061646152 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2055442 (cons 0 0 (cons 19293278 0 (cons 0 0 (cons 0 26592881 (cons 0 0 (cons 9771891 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 20965501 (cons 0 0 (cons 0 2528575 (cons 0 0 (cons 12020111 0 (cons 0 0 (cons 0 7959468 nil)))))))) <|
  .cons 2 2 (cons 0 25349126903 (cons 0 0 (cons 252419986007 0 (cons 0 0 (cons 245773426587 0 (cons 0 0 (cons 0 115049892389 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 112836539 0 (cons 0 0 (cons 0 3117862726 (cons 0 0 (cons 1971681402 0 (cons 0 0 (cons 0 467831179 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 56751209 0 (cons 0 0 (cons 0 132827703 (cons 0 0 (cons 554835663 0 (cons 0 0 (cons 0 349049035 nil)))))))) <|
  .cons 3 3 (cons 0 25349126903 (cons 0 0 (cons 252419986007 0 (cons 0 0 (cons 245773426587 0 (cons 0 0 (cons 0 115049892389 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 56751209 (cons 0 0 (cons 132827703 0 (cons 0 0 (cons 0 554835663 (cons 0 0 (cons 349049035 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 112836539 0 (cons 0 0 (cons 0 3117862726 (cons 0 0 (cons 1971681402 0 (cons 0 0 (cons 0 467831179 nil)))))))) <|
  .cons 4 4 (cons 0 2291335 (cons 0 0 (cons 11835774 0 (cons 0 0 (cons 0 7726837 (cons 0 0 (cons 3486844 0 nil))))))) <|
  .cons 5 5 (cons 0 2291335 (cons 0 0 (cons 11835774 0 (cons 0 0 (cons 0 7726837 (cons 0 0 (cons 3486844 0 nil))))))) <|
  .nil

noncomputable def n29_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n29_x : Row := nil
noncomputable def n29_p : Row := nil

theorem n29_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n29_t n29_x n29_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n29_1 : checkOne 25 256 272 (cst 73983 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2] n29_t n29_x n29_p n29 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n29_2 : checkOne 25 256 274 (cst 75075 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n29_t n29_x n29_p n29 = true := by decide +kernel

theorem n29_pos {a : ℝ} (h1 : (17 / 16 : ℝ) ≤ a) (h2 : a ≤ (137 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 272) (H := 1) (pipeNums_of_ok n29_n (by norm_num) (by norm_num) (by norm_num)) n29_1 n29_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
