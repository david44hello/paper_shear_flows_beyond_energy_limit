-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L314.Profile

/-!
# A wavevector with a weight, C1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L314

open ShearStability.Tube Row

noncomputable def C1 : Form :=
  .cons 0 0 (cons 37050517991 0 (cons 0 0 (cons 0 65440790913 (cons 0 0 (cons 33057235076 0 nil))))) <|
  .cons 0 2 (cons 644412570 0 (cons 0 0 (cons 2256996291 0 (cons 0 0 (cons 0 78267000 nil))))) <|
  .cons 0 3 (cons 0 395466710 (cons 0 0 (cons 449192017 0 (cons 0 0 (cons 0 41385993 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 6575366892 0 (cons 0 0 (cons 0 19787159657 (cons 0 0 (cons 10443879443 0 nil)))))) <|
  .cons 0 5 (cons 0 0 (cons 0 3975467993 (cons 0 0 (cons 10983313071 0 (cons 0 0 (cons 0 6958897585 nil)))))) <|
  .cons 0 6 (cons 0 295733288 (cons 0 0 (cons 356451804 0 (cons 0 0 (cons 0 90778375 nil))))) <|
  .cons 0 7 (cons 546943513 0 (cons 0 0 (cons 0 1116145929 (cons 0 0 (cons 562389809 0 nil))))) <|
  .cons 0 8 (cons 0 34032703 (cons 0 0 (cons 22014267 0 (cons 0 0 (cons 8949365 0 nil))))) <|
  .cons 0 9 (cons 10605811 0 (cons 0 0 (cons 0 4365955 (cons 0 0 (cons 0 5719152 nil))))) <|
  .cons 1 1 (cons 37050517991 0 (cons 0 0 (cons 0 65440790913 (cons 0 0 (cons 33057235076 0 nil))))) <|
  .cons 1 2 (cons 395466710 0 (cons 0 0 (cons 0 449192017 (cons 0 0 (cons 41385993 0 nil))))) <|
  .cons 1 3 (cons 644412570 0 (cons 0 0 (cons 2256996291 0 (cons 0 0 (cons 0 78267000 nil))))) <|
  .cons 1 4 (cons 0 0 (cons 3975467993 0 (cons 0 0 (cons 0 10983313071 (cons 0 0 (cons 6958897585 0 nil)))))) <|
  .cons 1 5 (cons 0 0 (cons 6575366892 0 (cons 0 0 (cons 0 19787159657 (cons 0 0 (cons 10443879443 0 nil)))))) <|
  .cons 1 6 (cons 0 546943513 (cons 0 0 (cons 1116145929 0 (cons 0 0 (cons 0 562389809 nil))))) <|
  .cons 1 7 (cons 0 295733288 (cons 0 0 (cons 356451804 0 (cons 0 0 (cons 0 90778375 nil))))) <|
  .cons 1 8 (cons 0 10605811 (cons 0 0 (cons 4365955 0 (cons 0 0 (cons 5719152 0 nil))))) <|
  .cons 1 9 (cons 0 34032703 (cons 0 0 (cons 22014267 0 (cons 0 0 (cons 8949365 0 nil))))) <|
  .cons 2 2 (cons 0 84308183 (cons 0 0 (cons 20952840 0 (cons 0 0 (cons 848405854 0 nil))))) <|
  .cons 2 4 (cons 0 0 (cons 374277655 0 (cons 0 0 (cons 0 1869846775 (cons 0 0 (cons 647586792 0 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 282148313 0 (cons 0 0 (cons 0 301450412 (cons 0 0 (cons 42359068 0 nil)))))) <|
  .cons 2 6 (cons 0 2063323 (cons 0 0 (cons 0 19965508 (cons 0 0 (cons 17479683 0 nil))))) <|
  .cons 2 7 (cons 0 6453619 (cons 0 0 (cons 0 30103155 (cons 0 0 (cons 34554447 0 nil))))) <|
  .cons 2 8 (cons 0 260828 (cons 0 0 (cons 0 3456751 (cons 0 0 (cons 3213327 0 nil))))) <|
  .cons 2 9 (cons 633995 0 (cons 0 0 (cons 0 2670545 (cons 0 0 (cons 2423914 0 nil))))) <|
  .cons 3 3 (cons 0 84308183 (cons 0 0 (cons 20952840 0 (cons 0 0 (cons 848405854 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 282148313 (cons 0 0 (cons 301450412 0 (cons 0 0 (cons 0 42359068 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 374277655 0 (cons 0 0 (cons 0 1869846775 (cons 0 0 (cons 647586792 0 nil)))))) <|
  .cons 3 6 (cons 6453619 0 (cons 0 0 (cons 30103155 0 (cons 0 0 (cons 0 34554447 nil))))) <|
  .cons 3 7 (cons 0 2063323 (cons 0 0 (cons 0 19965508 (cons 0 0 (cons 17479683 0 nil))))) <|
  .cons 3 8 (cons 0 633995 (cons 0 0 (cons 2670545 0 (cons 0 0 (cons 0 2423914 nil))))) <|
  .cons 3 9 (cons 0 260828 (cons 0 0 (cons 0 3456751 (cons 0 0 (cons 3213327 0 nil))))) <|
  .cons 4 4 (cons 0 411183284 (cons 0 0 (cons 663438016 0 (cons 0 0 (cons 560147947 0 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 0 132397971 (cons 0 0 (cons 334624605 0 (cons 0 0 (cons 0 193266789 nil)))))) <|
  .cons 4 7 (cons 0 0 (cons 178987749 0 (cons 0 0 (cons 0 506765513 (cons 0 0 (cons 322885549 0 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 5491980 0 (cons 0 0 (cons 0 29931346 (cons 0 0 (cons 27195152 0 nil)))))) <|
  .cons 4 9 (cons 0 0 (cons 0 5086404 (cons 0 0 (cons 16165551 0 (cons 0 0 (cons 0 10756262 nil)))))) <|
  .cons 5 5 (cons 0 411183284 (cons 0 0 (cons 663438016 0 (cons 0 0 (cons 560147947 0 nil))))) <|
  .cons 5 6 (cons 0 0 (cons 0 178987749 (cons 0 0 (cons 506765513 0 (cons 0 0 (cons 0 322885549 nil)))))) <|
  .cons 5 7 (cons 0 0 (cons 0 132397971 (cons 0 0 (cons 334624605 0 (cons 0 0 (cons 0 193266789 nil)))))) <|
  .cons 5 8 (cons 0 0 (cons 5086404 0 (cons 0 0 (cons 0 16165551 (cons 0 0 (cons 10756262 0 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 5491980 0 (cons 0 0 (cons 0 29931346 (cons 0 0 (cons 27195152 0 nil)))))) <|
  .cons 6 6 (cons 13587032 0 (cons 0 0 (cons 0 159381 (cons 0 0 (cons 3155481 0 nil))))) <|
  .cons 6 8 (cons 0 456927 (cons 0 0 (cons 602662 0 (cons 0 0 (cons 0 476930 nil))))) <|
  .cons 6 9 (cons 0 64326 (cons 0 0 (cons 174517 0 (cons 0 0 (cons 0 327193 nil))))) <|
  .cons 7 7 (cons 13587032 0 (cons 0 0 (cons 0 159381 (cons 0 0 (cons 3155481 0 nil))))) <|
  .cons 7 8 (cons 64326 0 (cons 0 0 (cons 0 174517 (cons 0 0 (cons 327193 0 nil))))) <|
  .cons 7 9 (cons 0 456927 (cons 0 0 (cons 602662 0 (cons 0 0 (cons 0 476930 nil))))) <|
  .cons 8 8 (cons 27644 0 (cons 0 0 (cons 0 28809 (cons 0 0 (cons 33246 0 nil))))) <|
  .cons 9 9 (cons 27644 0 (cons 0 0 (cons 0 28809 (cons 0 0 (cons 33246 0 nil))))) <|
  .nil

noncomputable def C1_t : Row := nil
noncomputable def C1_x : Row := nil
noncomputable def C1_p : Row := nil
noncomputable def C1_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 118 0 (cons 0 0 (cons 0 566 (cons 0 0 (cons 730 0 (cons 0 0 (cons 0 306 (cons 0 0 (cons 24 0 nil))))))))))), (cons 0 0 (cons 0 0 (cons 38 0 (cons 0 0 (cons 0 516 (cons 0 0 (cons 1084 0 (cons 0 0 (cons 0 858 (cons 0 0 (cons 252 0 nil))))))))))), (cons 114 0 (cons 0 0 (cons 0 106 (cons 0 0 (cons 0 1018 (cons 0 0 (cons 1614 0 (cons 0 0 (cons 0 604 nil))))))))), (cons 256 0 (cons 0 0 (cons 0 1638 (cons 0 0 (cons 3318 0 (cons 0 0 (cons 0 2884 (cons 0 0 (cons 948 0 nil))))))))), (cons 0 0 (cons 0 57 (cons 0 0 (cons 109 0 (cons 0 0 (cons 754 0 (cons 0 0 (cons 0 1321 (cons 0 0 (cons 513 0 (cons 0 0 (cons 2 0 nil)))))))))))), (cons 0 0 (cons 0 128 (cons 0 0 (cons 1238 0 (cons 0 0 (cons 0 2851 (cons 0 0 (cons 2659 0 (cons 0 0 (cons 0 939 (cons 0 0 (cons 21 0 nil))))))))))))⟩
noncomputable def C1_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 4646 0 (cons 0 0 (cons 0 18086 (cons 0 0 (cons 15418 0 (cons 0 0 (cons 0 2226 (cons 0 0 (cons 24 0 nil))))))))))), (cons 0 0 (cons 0 0 (cons 4166 0 (cons 0 0 (cons 0 26532 (cons 0 0 (cons 42268 0 (cons 0 0 (cons 0 21018 (cons 0 0 (cons 252 0 nil))))))))))), (cons 538 0 (cons 0 0 (cons 16182 0 (cons 0 0 (cons 0 59122 (cons 0 0 (cons 40270 0 (cons 0 0 (cons 0 604 nil))))))))), (cons 6808 0 (cons 0 0 (cons 0 54726 (cons 0 0 (cons 107142 0 (cons 0 0 (cons 0 63556 (cons 0 0 (cons 948 0 nil))))))))), (cons 0 0 (cons 0 269 (cons 0 0 (cons 0 10975 (cons 0 0 (cons 46254 0 (cons 0 0 (cons 0 33309 (cons 0 0 (cons 321 0 (cons 0 0 (cons 2 0 nil)))))))))))), (cons 0 0 (cons 0 3404 (cons 0 0 (cons 42086 0 (cons 0 0 (cons 0 93707 (cons 0 0 (cons 60895 0 (cons 0 0 (cons 0 2955 (cons 0 0 (cons 21 0 nil))))))))))))⟩

theorem C1_n : numsOk 4294967296 1 1 1 (1) nil nil nil C1_t C1_x C1_p = true := by decide +kernel

theorem C1_zok : PD.sixOk 1 128 P1.D P1.zRow C1_z = true := by decide +kernel

theorem C1_lok : PD.sixOk 1 128 (P1.D * 1 * P1.d ^ 2) (P1.lRow 1 1 0) C1_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C1_1 : checkTen 4294967296 1 1 131072 (cst 1 0) 512 20 [1, 1, 4, 4, 2, 2, 32, 32, 1024, 1024] [90, 75, 63, 52, 43, 48, 40, 24, 20, 16, 13, 14, 10, 4] C1_t C1_x C1_p C1_z C1_l C1 = true := by decide +kernel

theorem C1_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P1.a (zU P1.gx) (zV P1.gm) (zP P1.gp P1.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P1.a P1.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P1.a P1.gm P1.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P1.a P1.gp P1.gm P1.gx) :=
  PD.modePosW_of_ok (P := P1) (vn := 1) (vd := 1) (k := 0) (M := 128) (M' := 128) P1_ok (pipeNums_of_ok C1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C1_zok C1_lok C1_1 (by change 1 = 1 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 131072 * 128 * 128 * 1 = 4294967296 * 1 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L314
