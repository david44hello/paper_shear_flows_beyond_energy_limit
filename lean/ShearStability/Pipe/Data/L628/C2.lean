-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# A wavevector with a weight, C2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def C2 : Form :=
  .cons 0 0 (cons 37102126914 0 (cons 0 0 (cons 0 65232964464 (cons 0 0 (cons 32878601938 0 nil))))) <|
  .cons 0 2 (cons 597721126 0 (cons 0 0 (cons 2287284959 0 (cons 0 0 (cons 0 23721928 nil))))) <|
  .cons 0 3 (cons 0 397322045 (cons 0 0 (cons 378433279 0 (cons 0 0 (cons 31721837 0 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 6840830396 0 (cons 0 0 (cons 0 20595687532 (cons 0 0 (cons 10952881996 0 nil)))))) <|
  .cons 0 5 (cons 0 0 (cons 0 4130244350 (cons 0 0 (cons 11341353741 0 (cons 0 0 (cons 0 7159367423 nil)))))) <|
  .cons 0 6 (cons 0 305663529 (cons 0 0 (cons 381060482 0 (cons 0 0 (cons 0 108344022 nil))))) <|
  .cons 0 7 (cons 556509304 0 (cons 0 0 (cons 0 1139048631 (cons 0 0 (cons 575651048 0 nil))))) <|
  .cons 0 8 (cons 0 33705468 (cons 0 0 (cons 20838184 0 (cons 0 0 (cons 9846739 0 nil))))) <|
  .cons 0 9 (cons 10056011 0 (cons 0 0 (cons 0 2609920 (cons 0 0 (cons 0 6934366 nil))))) <|
  .cons 1 1 (cons 37102126914 0 (cons 0 0 (cons 0 65232964464 (cons 0 0 (cons 32878601938 0 nil))))) <|
  .cons 1 2 (cons 397322045 0 (cons 0 0 (cons 0 378433279 (cons 0 0 (cons 0 31721837 nil))))) <|
  .cons 1 3 (cons 597721126 0 (cons 0 0 (cons 2287284959 0 (cons 0 0 (cons 0 23721928 nil))))) <|
  .cons 1 4 (cons 0 0 (cons 4130244350 0 (cons 0 0 (cons 0 11341353741 (cons 0 0 (cons 7159367423 0 nil)))))) <|
  .cons 1 5 (cons 0 0 (cons 6840830396 0 (cons 0 0 (cons 0 20595687532 (cons 0 0 (cons 10952881996 0 nil)))))) <|
  .cons 1 6 (cons 0 556509304 (cons 0 0 (cons 1139048631 0 (cons 0 0 (cons 0 575651048 nil))))) <|
  .cons 1 7 (cons 0 305663529 (cons 0 0 (cons 381060482 0 (cons 0 0 (cons 0 108344022 nil))))) <|
  .cons 1 8 (cons 0 10056011 (cons 0 0 (cons 2609920 0 (cons 0 0 (cons 6934366 0 nil))))) <|
  .cons 1 9 (cons 0 33705468 (cons 0 0 (cons 20838184 0 (cons 0 0 (cons 9846739 0 nil))))) <|
  .cons 2 2 (cons 0 84904850 (cons 0 0 (cons 6576736 0 (cons 0 0 (cons 874324364 0 nil))))) <|
  .cons 2 4 (cons 0 0 (cons 339918462 0 (cons 0 0 (cons 0 1749847888 (cons 0 0 (cons 549783806 0 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 252692386 0 (cons 0 0 (cons 0 226580683 (cons 0 0 (cons 0 2070150 nil)))))) <|
  .cons 2 6 (cons 0 1350201 (cons 0 0 (cons 0 25298386 (cons 0 0 (cons 21756591 0 nil))))) <|
  .cons 2 7 (cons 0 7428363 (cons 0 0 (cons 0 27019440 (cons 0 0 (cons 32715900 0 nil))))) <|
  .cons 2 8 (cons 0 297784 (cons 0 0 (cons 0 3060827 (cons 0 0 (cons 2833650 0 nil))))) <|
  .cons 2 9 (cons 677290 0 (cons 0 0 (cons 0 2938014 (cons 0 0 (cons 2650301 0 nil))))) <|
  .cons 3 3 (cons 0 84904850 (cons 0 0 (cons 6576736 0 (cons 0 0 (cons 874324364 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 252692386 (cons 0 0 (cons 226580683 0 (cons 0 0 (cons 2070150 0 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 339918462 0 (cons 0 0 (cons 0 1749847888 (cons 0 0 (cons 549783806 0 nil)))))) <|
  .cons 3 6 (cons 7428363 0 (cons 0 0 (cons 27019440 0 (cons 0 0 (cons 0 32715900 nil))))) <|
  .cons 3 7 (cons 0 1350201 (cons 0 0 (cons 0 25298386 (cons 0 0 (cons 21756591 0 nil))))) <|
  .cons 3 8 (cons 0 677290 (cons 0 0 (cons 2938014 0 (cons 0 0 (cons 0 2650301 nil))))) <|
  .cons 3 9 (cons 0 297784 (cons 0 0 (cons 0 3060827 (cons 0 0 (cons 2833650 0 nil))))) <|
  .cons 4 4 (cons 0 422886140 (cons 0 0 (cons 693314036 0 (cons 0 0 (cons 554692698 0 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 0 135637407 (cons 0 0 (cons 339190534 0 (cons 0 0 (cons 0 193573091 nil)))))) <|
  .cons 4 7 (cons 0 0 (cons 185103987 0 (cons 0 0 (cons 0 522014111 (cons 0 0 (cons 331783179 0 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 5372781 0 (cons 0 0 (cons 0 29579553 (cons 0 0 (cons 27008995 0 nil)))))) <|
  .cons 4 9 (cons 0 0 (cons 0 5202522 (cons 0 0 (cons 16391974 0 (cons 0 0 (cons 0 10874756 nil)))))) <|
  .cons 5 5 (cons 0 422886140 (cons 0 0 (cons 693314036 0 (cons 0 0 (cons 554692698 0 nil))))) <|
  .cons 5 6 (cons 0 0 (cons 0 185103987 (cons 0 0 (cons 522014111 0 (cons 0 0 (cons 0 331783179 nil)))))) <|
  .cons 5 7 (cons 0 0 (cons 0 135637407 (cons 0 0 (cons 339190534 0 (cons 0 0 (cons 0 193573091 nil)))))) <|
  .cons 5 8 (cons 0 0 (cons 5202522 0 (cons 0 0 (cons 0 16391974 (cons 0 0 (cons 10874756 0 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 5372781 0 (cons 0 0 (cons 0 29579553 (cons 0 0 (cons 27008995 0 nil)))))) <|
  .cons 6 6 (cons 13591957 0 (cons 0 0 (cons 46696 0 (cons 0 0 (cons 2870519 0 nil))))) <|
  .cons 6 8 (cons 0 456965 (cons 0 0 (cons 602388 0 (cons 0 0 (cons 0 476325 nil))))) <|
  .cons 6 9 (cons 0 64192 (cons 0 0 (cons 177530 0 (cons 0 0 (cons 0 331552 nil))))) <|
  .cons 7 7 (cons 13591957 0 (cons 0 0 (cons 46696 0 (cons 0 0 (cons 2870519 0 nil))))) <|
  .cons 7 8 (cons 64192 0 (cons 0 0 (cons 0 177530 (cons 0 0 (cons 331552 0 nil))))) <|
  .cons 7 9 (cons 0 456965 (cons 0 0 (cons 602388 0 (cons 0 0 (cons 0 476325 nil))))) <|
  .cons 8 8 (cons 26816 0 (cons 0 0 (cons 0 26613 (cons 0 0 (cons 31391 0 nil))))) <|
  .cons 9 9 (cons 26816 0 (cons 0 0 (cons 0 26613 (cons 0 0 (cons 31391 0 nil))))) <|
  .nil

noncomputable def C2_t : Row := nil
noncomputable def C2_x : Row := nil
noncomputable def C2_p : Row := nil
noncomputable def C2_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 122 0 (cons 0 0 (cons 0 576 (cons 0 0 (cons 734 0 (cons 0 0 (cons 0 304 (cons 0 0 (cons 24 0 nil))))))))))), (cons 0 0 (cons 0 0 (cons 40 0 (cons 0 0 (cons 0 522 (cons 0 0 (cons 1088 0 (cons 0 0 (cons 0 858 (cons 0 0 (cons 252 0 nil))))))))))), (cons 116 0 (cons 0 0 (cons 0 114 (cons 0 0 (cons 0 1014 (cons 0 0 (cons 1618 0 (cons 0 0 (cons 0 606 nil))))))))), (cons 258 0 (cons 0 0 (cons 0 1652 (cons 0 0 (cons 3348 0 (cons 0 0 (cons 0 2912 (cons 0 0 (cons 958 0 nil))))))))), (cons 0 0 (cons 0 58 (cons 0 0 (cons 116 0 (cons 0 0 (cons 749 0 (cons 0 0 (cons 0 1324 (cons 0 0 (cons 515 0 (cons 0 0 (cons 2 0 nil)))))))))))), (cons 0 0 (cons 0 129 (cons 0 0 (cons 1249 0 (cons 0 0 (cons 0 2877 (cons 0 0 (cons 2684 0 (cons 0 0 (cons 0 948 (cons 0 0 (cons 21 0 nil))))))))))))⟩
noncomputable def C2_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 4730 0 (cons 0 0 (cons 0 18192 (cons 0 0 (cons 15326 0 (cons 0 0 (cons 0 2224 (cons 0 0 (cons 24 0 nil))))))))))), (cons 0 0 (cons 0 0 (cons 4216 0 (cons 0 0 (cons 0 26634 (cons 0 0 (cons 42272 0 (cons 0 0 (cons 0 21018 (cons 0 0 (cons 252 0 nil))))))))))), (cons 572 0 (cons 0 0 (cons 16110 0 (cons 0 0 (cons 0 59262 (cons 0 0 (cons 40402 0 (cons 0 0 (cons 0 606 nil))))))))), (cons 6866 0 (cons 0 0 (cons 0 55220 (cons 0 0 (cons 108180 0 (cons 0 0 (cons 0 64224 (cons 0 0 (cons 958 0 nil))))))))), (cons 0 0 (cons 0 286 (cons 0 0 (cons 0 10900 (cons 0 0 (cons 46353 0 (cons 0 0 (cons 0 33436 (cons 0 0 (cons 323 0 (cons 0 0 (cons 2 0 nil)))))))))))), (cons 0 0 (cons 0 3433 (cons 0 0 (cons 42469 0 (cons 0 0 (cons 0 94589 (cons 0 0 (cons 61480 0 (cons 0 0 (cons 0 2964 (cons 0 0 (cons 21 0 nil))))))))))))⟩

theorem C2_n : numsOk 4294967296 1 1 1 (1) nil nil nil C2_t C2_x C2_p = true := by decide +kernel

theorem C2_zok : PD.sixOk 1 128 P2.D P2.zRow C2_z = true := by decide +kernel

theorem C2_lok : PD.sixOk 1 128 (P2.D * 1 * P2.d ^ 2) (P2.lRow 1 1 0) C2_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C2_1 : checkTen 4294967296 1 1 131072 (cst 1 0) 512 20 [1, 1, 4, 4, 2, 2, 32, 32, 1024, 1024] [90, 75, 63, 52, 43, 48, 40, 24, 20, 16, 13, 14, 10, 4] C2_t C2_x C2_p C2_z C2_l C2 = true := by decide +kernel

theorem C2_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P2.a (zU P2.gx) (zV P2.gm) (zP P2.gp P2.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P2.a P2.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P2.a P2.gm P2.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P2.a P2.gp P2.gm P2.gx) :=
  PD.modePosW_of_ok (P := P2) (vn := 1) (vd := 1) (k := 0) (M := 128) (M' := 128) P2_ok (pipeNums_of_ok C2_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C2_zok C2_lok C2_1 (by change 1 = 1 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 131072 * 128 * 128 * 1 = 4294967296 * 1 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L628
