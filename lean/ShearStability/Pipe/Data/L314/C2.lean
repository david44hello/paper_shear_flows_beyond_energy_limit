-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L314.Profile

/-!
# A wavevector with a weight, C2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L314

open ShearStability.Tube Row

noncomputable def C2 : Form :=
  .cons 0 0 (cons 22789082858 0 (cons 0 0 (cons 0 45427772075 (cons 0 0 (cons 24670186826 0 nil))))) <|
  .cons 0 2 (cons 199606281 0 (cons 0 0 (cons 957197450 0 (cons 0 0 (cons 1416347824 0 nil))))) <|
  .cons 0 3 (cons 0 391349436 (cons 0 0 (cons 0 124216017 (cons 0 0 (cons 527122205 0 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1004675475 (cons 0 0 (cons 1424441822 0 (cons 0 0 (cons 0 1736084290 nil)))))) <|
  .cons 0 5 (cons 0 0 (cons 0 2483398643 (cons 0 0 (cons 3680946259 0 (cons 0 0 (cons 0 1168133183 nil)))))) <|
  .cons 0 6 (cons 101024467 0 (cons 0 0 (cons 0 163840805 (cons 0 0 (cons 60584598 0 nil))))) <|
  .cons 0 7 (cons 0 107270504 (cons 0 0 (cons 232974067 0 (cons 0 0 (cons 0 127124826 nil))))) <|
  .cons 0 8 (cons 273989808 0 (cons 0 0 (cons 0 254938468 (cons 0 0 (cons 0 7830925 nil))))) <|
  .cons 0 9 (cons 181275315 0 (cons 0 0 (cons 0 34108515 (cons 0 0 (cons 0 118967235 nil))))) <|
  .cons 1 1 (cons 22789082858 0 (cons 0 0 (cons 0 45427772075 (cons 0 0 (cons 24670186826 0 nil))))) <|
  .cons 1 2 (cons 391349436 0 (cons 0 0 (cons 124216017 0 (cons 0 0 (cons 0 527122205 nil))))) <|
  .cons 1 3 (cons 199606281 0 (cons 0 0 (cons 957197450 0 (cons 0 0 (cons 1416347824 0 nil))))) <|
  .cons 1 4 (cons 0 0 (cons 2483398643 0 (cons 0 0 (cons 0 3680946259 (cons 0 0 (cons 1168133183 0 nil)))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1004675475 (cons 0 0 (cons 1424441822 0 (cons 0 0 (cons 0 1736084290 nil)))))) <|
  .cons 1 6 (cons 107270504 0 (cons 0 0 (cons 0 232974067 (cons 0 0 (cons 127124826 0 nil))))) <|
  .cons 1 7 (cons 101024467 0 (cons 0 0 (cons 0 163840805 (cons 0 0 (cons 60584598 0 nil))))) <|
  .cons 1 8 (cons 0 181275315 (cons 0 0 (cons 34108515 0 (cons 0 0 (cons 118967235 0 nil))))) <|
  .cons 1 9 (cons 273989808 0 (cons 0 0 (cons 0 254938468 (cons 0 0 (cons 0 7830925 nil))))) <|
  .cons 2 2 (cons 0 14294181 (cons 0 0 (cons 0 505265466 (cons 0 0 (cons 1696752270 0 nil))))) <|
  .cons 2 4 (cons 0 0 (cons 357226749 0 (cons 0 0 (cons 0 504509257 (cons 0 0 (cons 0 674794628 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 477506158 0 (cons 0 0 (cons 0 1167510761 (cons 0 0 (cons 711980951 0 nil)))))) <|
  .cons 2 6 (cons 0 976320 (cons 0 0 (cons 1460593 0 (cons 0 0 (cons 0 1986784 nil))))) <|
  .cons 2 7 (cons 1334466 0 (cons 0 0 (cons 2827117 0 (cons 0 0 (cons 0 4693478 nil))))) <|
  .cons 2 8 (cons 18920686 0 (cons 0 0 (cons 0 126530523 (cons 0 0 (cons 115915662 0 nil))))) <|
  .cons 2 9 (cons 6235400 0 (cons 0 0 (cons 8634478 0 (cons 0 0 (cons 0 959077 nil))))) <|
  .cons 3 3 (cons 0 14294181 (cons 0 0 (cons 0 505265466 (cons 0 0 (cons 1696752270 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 477506158 (cons 0 0 (cons 1167510761 0 (cons 0 0 (cons 0 711980951 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 357226749 0 (cons 0 0 (cons 0 504509257 (cons 0 0 (cons 0 674794628 nil)))))) <|
  .cons 3 6 (cons 0 1334466 (cons 0 0 (cons 0 2827117 (cons 0 0 (cons 4693478 0 nil))))) <|
  .cons 3 7 (cons 0 976320 (cons 0 0 (cons 1460593 0 (cons 0 0 (cons 0 1986784 nil))))) <|
  .cons 3 8 (cons 0 6235400 (cons 0 0 (cons 0 8634478 (cons 0 0 (cons 959077 0 nil))))) <|
  .cons 3 9 (cons 18920686 0 (cons 0 0 (cons 0 126530523 (cons 0 0 (cons 115915662 0 nil))))) <|
  .cons 4 4 (cons 0 425521898 (cons 0 0 (cons 794514399 0 (cons 0 0 (cons 216965788 0 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 14416697 0 (cons 0 0 (cons 0 42291535 (cons 0 0 (cons 28347693 0 nil)))))) <|
  .cons 4 7 (cons 0 0 (cons 11098394 0 (cons 0 0 (cons 0 48580814 (cons 0 0 (cons 39269461 0 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 12648876 0 (cons 0 0 (cons 0 114914196 (cons 0 0 (cons 103134080 0 nil)))))) <|
  .cons 4 9 (cons 0 0 (cons 0 146711951 (cons 0 0 (cons 677678799 0 (cons 0 0 (cons 0 555647963 nil)))))) <|
  .cons 5 5 (cons 0 425521898 (cons 0 0 (cons 794514399 0 (cons 0 0 (cons 216965788 0 nil))))) <|
  .cons 5 6 (cons 0 0 (cons 0 11098394 (cons 0 0 (cons 48580814 0 (cons 0 0 (cons 0 39269461 nil)))))) <|
  .cons 5 7 (cons 0 0 (cons 14416697 0 (cons 0 0 (cons 0 42291535 (cons 0 0 (cons 28347693 0 nil)))))) <|
  .cons 5 8 (cons 0 0 (cons 146711951 0 (cons 0 0 (cons 0 677678799 (cons 0 0 (cons 555647963 0 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 12648876 0 (cons 0 0 (cons 0 114914196 (cons 0 0 (cons 103134080 0 nil)))))) <|
  .cons 6 6 (cons 13555542 0 (cons 0 0 (cons 0 2899334 (cons 0 0 (cons 6974277 0 nil))))) <|
  .cons 6 8 (cons 0 1284042 (cons 0 0 (cons 146760 0 (cons 0 0 (cons 40070 0 nil))))) <|
  .cons 6 9 (cons 0 739888 (cons 0 0 (cons 3389427 0 (cons 0 0 (cons 0 3031570 nil))))) <|
  .cons 7 7 (cons 13555542 0 (cons 0 0 (cons 0 2899334 (cons 0 0 (cons 6974277 0 nil))))) <|
  .cons 7 8 (cons 739888 0 (cons 0 0 (cons 0 3389427 (cons 0 0 (cons 3031570 0 nil))))) <|
  .cons 7 9 (cons 0 1284042 (cons 0 0 (cons 146760 0 (cons 0 0 (cons 40070 0 nil))))) <|
  .cons 8 8 (cons 8092629 0 (cons 0 0 (cons 0 17979397 (cons 0 0 (cons 19101150 0 nil))))) <|
  .cons 9 9 (cons 8092629 0 (cons 0 0 (cons 0 17979397 (cons 0 0 (cons 19101150 0 nil))))) <|
  .nil

noncomputable def C2_t : Row := nil
noncomputable def C2_x : Row := nil
noncomputable def C2_p : Row := nil
noncomputable def C2_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 88 (cons 0 0 (cons 546 0 (cons 0 0 (cons 0 934 (cons 0 0 (cons 638 0 (cons 0 0 (cons 0 162 nil))))))))))), (cons 0 0 (cons 0 0 (cons 31 0 (cons 0 0 (cons 67 0 (cons 0 0 (cons 0 482 (cons 0 0 (cons 630 0 (cons 0 0 (cons 0 246 nil))))))))))), (cons 0 38 (cons 0 0 (cons 112 0 (cons 0 0 (cons 0 126 (cons 0 0 (cons 68 0 (cons 0 0 (cons 0 16 nil))))))))), (cons 0 68 (cons 0 0 (cons 598 0 (cons 0 0 (cons 0 1544 (cons 0 0 (cons 1524 0 (cons 0 0 (cons 0 510 nil))))))))), (cons 0 0 (cons 19 0 (cons 0 0 (cons 0 128 (cons 0 0 (cons 287 0 (cons 0 0 (cons 0 293 (cons 0 0 (cons 142 0 (cons 0 0 (cons 0 27 nil)))))))))))), (cons 0 0 (cons 34 0 (cons 0 0 (cons 0 433 (cons 0 0 (cons 1309 0 (cons 0 0 (cons 0 1454 (cons 0 0 (cons 585 0 (cons 0 0 (cons 0 41 nil))))))))))))⟩
noncomputable def C2_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 1180 (cons 0 0 (cons 6150 0 (cons 0 0 (cons 0 8590 (cons 0 0 (cons 3878 0 (cons 0 0 (cons 0 162 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 103 (cons 0 0 (cons 2959 0 (cons 0 0 (cons 0 8042 (cons 0 0 (cons 5550 0 (cons 0 0 (cons 0 246 nil))))))))))), (cons 0 150 (cons 0 0 (cons 616 0 (cons 0 0 (cons 0 738 (cons 0 0 (cons 324 0 (cons 0 0 (cons 0 16 nil))))))))), (cons 0 666 (cons 0 0 (cons 6774 0 (cons 0 0 (cons 0 15260 (cons 0 0 (cons 9684 0 (cons 0 0 (cons 0 510 nil))))))))), (cons 0 0 (cons 75 0 (cons 0 0 (cons 0 1052 (cons 0 0 (cons 2665 0 (cons 0 0 (cons 0 2431 (cons 0 0 (cons 790 0 (cons 0 0 (cons 0 27 nil)))))))))))), (cons 0 0 (cons 333 0 (cons 0 0 (cons 0 5132 (cons 0 0 (cons 13703 0 (cons 0 0 (cons 0 10484 (cons 0 0 (cons 1569 0 (cons 0 0 (cons 0 41 nil))))))))))))⟩

theorem C2_n : numsOk 4294967296 1 1 1 (1) nil nil nil C2_t C2_x C2_p = true := by decide +kernel

theorem C2_zok : PD.sixOk 1 128 P2.D P2.zRow C2_z = true := by decide +kernel

theorem C2_lok : PD.sixOk 1 32 (P2.D * 1 * P2.d ^ 2) (P2.lRow 1 1 0) C2_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C2_1 : checkTen 4294967296 1 2 524288 (cst 4 0) 512 20 [1, 1, 2, 2, 2, 2, 32, 32, 64, 64] [90, 75, 63, 39, 43, 36, 40, 33, 20, 16, 13, 14, 11, 10, 9] C2_t C2_x C2_p C2_z C2_l C2 = true := by decide +kernel

theorem C2_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P2.a (zU P2.gx) (zV P2.gm) (zP P2.gp P2.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P2.a P2.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P2.a P2.gm P2.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P2.a P2.gp P2.gm P2.gx) :=
  PD.modePosW_of_ok (P := P2) (vn := 1) (vd := 1) (k := 0) (M := 128) (M' := 32) P2_ok (pipeNums_of_ok C2_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C2_zok C2_lok C2_1 (by change 4 = 2 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 524288 * 128 * 32 * 1 = 4294967296 * 1 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L314
