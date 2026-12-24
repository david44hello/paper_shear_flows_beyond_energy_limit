-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# A wavevector with a weight, C4
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def C4 : Form :=
  .cons 0 0 (cons 22922755678 0 (cons 0 0 (cons 0 45848257825 (cons 0 0 (cons 24959576219 0 nil))))) <|
  .cons 0 2 (cons 180816329 0 (cons 0 0 (cons 881175935 0 (cons 0 0 (cons 1514832620 0 nil))))) <|
  .cons 0 3 (cons 0 355660624 (cons 0 0 (cons 0 275012171 (cons 0 0 (cons 641897763 0 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1346703638 (cons 0 0 (cons 2041211102 0 (cons 0 0 (cons 0 2010245039 nil)))))) <|
  .cons 0 5 (cons 0 0 (cons 0 2622993920 (cons 0 0 (cons 3835484429 0 (cons 0 0 (cons 0 1182970872 nil)))))) <|
  .cons 0 6 (cons 36502415 0 (cons 0 0 (cons 0 27315059 (cons 0 0 (cons 0 12048966 nil))))) <|
  .cons 0 7 (cons 0 159961137 (cons 0 0 (cons 318610998 0 (cons 0 0 (cons 0 158630983 nil))))) <|
  .cons 0 8 (cons 294495351 0 (cons 0 0 (cons 0 211527987 (cons 0 0 (cons 0 62159219 nil))))) <|
  .cons 0 9 (cons 20156308 0 (cons 0 0 (cons 44421677 0 (cons 0 0 (cons 0 49753652 nil))))) <|
  .cons 1 1 (cons 22922755678 0 (cons 0 0 (cons 0 45848257825 (cons 0 0 (cons 24959576219 0 nil))))) <|
  .cons 1 2 (cons 355660624 0 (cons 0 0 (cons 275012171 0 (cons 0 0 (cons 0 641897763 nil))))) <|
  .cons 1 3 (cons 180816329 0 (cons 0 0 (cons 881175935 0 (cons 0 0 (cons 1514832620 0 nil))))) <|
  .cons 1 4 (cons 0 0 (cons 2622993920 0 (cons 0 0 (cons 0 3835484429 (cons 0 0 (cons 1182970872 0 nil)))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1346703638 (cons 0 0 (cons 2041211102 0 (cons 0 0 (cons 0 2010245039 nil)))))) <|
  .cons 1 6 (cons 159961137 0 (cons 0 0 (cons 0 318610998 (cons 0 0 (cons 158630983 0 nil))))) <|
  .cons 1 7 (cons 36502415 0 (cons 0 0 (cons 0 27315059 (cons 0 0 (cons 0 12048966 nil))))) <|
  .cons 1 8 (cons 0 20156308 (cons 0 0 (cons 0 44421677 (cons 0 0 (cons 49753652 0 nil))))) <|
  .cons 1 9 (cons 294495351 0 (cons 0 0 (cons 0 211527987 (cons 0 0 (cons 0 62159219 nil))))) <|
  .cons 2 2 (cons 0 10507183 (cons 0 0 (cons 0 538890970 (cons 0 0 (cons 1728479472 0 nil))))) <|
  .cons 2 4 (cons 0 0 (cons 384215080 0 (cons 0 0 (cons 0 574056748 (cons 0 0 (cons 0 630612314 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 462944957 0 (cons 0 0 (cons 0 1153334321 (cons 0 0 (cons 712130142 0 nil)))))) <|
  .cons 2 6 (cons 0 303068 (cons 0 0 (cons 3902195 0 (cons 0 0 (cons 0 5319298 nil))))) <|
  .cons 2 7 (cons 1920305 0 (cons 0 0 (cons 728736 0 (cons 0 0 (cons 0 2250188 nil))))) <|
  .cons 2 8 (cons 17566820 0 (cons 0 0 (cons 0 94841587 (cons 0 0 (cons 89416512 0 nil))))) <|
  .cons 2 9 (cons 0 5451289 (cons 0 0 (cons 71403603 0 (cons 0 0 (cons 0 59854575 nil))))) <|
  .cons 3 3 (cons 0 10507183 (cons 0 0 (cons 0 538890970 (cons 0 0 (cons 1728479472 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 462944957 (cons 0 0 (cons 1153334321 0 (cons 0 0 (cons 0 712130142 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 384215080 0 (cons 0 0 (cons 0 574056748 (cons 0 0 (cons 0 630612314 nil)))))) <|
  .cons 3 6 (cons 0 1920305 (cons 0 0 (cons 0 728736 (cons 0 0 (cons 2250188 0 nil))))) <|
  .cons 3 7 (cons 0 303068 (cons 0 0 (cons 3902195 0 (cons 0 0 (cons 0 5319298 nil))))) <|
  .cons 3 8 (cons 5451289 0 (cons 0 0 (cons 0 71403603 (cons 0 0 (cons 59854575 0 nil))))) <|
  .cons 3 9 (cons 17566820 0 (cons 0 0 (cons 0 94841587 (cons 0 0 (cons 89416512 0 nil))))) <|
  .cons 4 4 (cons 0 422365766 (cons 0 0 (cons 810194887 0 (cons 0 0 (cons 198931778 0 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 18882677 0 (cons 0 0 (cons 0 63341498 (cons 0 0 (cons 45831751 0 nil)))))) <|
  .cons 4 7 (cons 0 0 (cons 3894846 0 (cons 0 0 (cons 0 26931198 (cons 0 0 (cons 24430656 0 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 0 55055917 (cons 0 0 (cons 204995160 0 (cons 0 0 (cons 0 160304506 nil)))))) <|
  .cons 4 9 (cons 0 0 (cons 0 117866847 (cons 0 0 (cons 572809244 0 (cons 0 0 (cons 0 473438902 nil)))))) <|
  .cons 5 5 (cons 0 422365766 (cons 0 0 (cons 810194887 0 (cons 0 0 (cons 198931778 0 nil))))) <|
  .cons 5 6 (cons 0 0 (cons 0 3894846 (cons 0 0 (cons 26931198 0 (cons 0 0 (cons 0 24430656 nil)))))) <|
  .cons 5 7 (cons 0 0 (cons 18882677 0 (cons 0 0 (cons 0 63341498 (cons 0 0 (cons 45831751 0 nil)))))) <|
  .cons 5 8 (cons 0 0 (cons 117866847 0 (cons 0 0 (cons 0 572809244 (cons 0 0 (cons 473438902 0 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 0 55055917 (cons 0 0 (cons 204995160 0 (cons 0 0 (cons 0 160304506 nil)))))) <|
  .cons 6 6 (cons 13559273 0 (cons 0 0 (cons 0 2908144 (cons 0 0 (cons 6980056 0 nil))))) <|
  .cons 6 8 (cons 0 1328365 (cons 0 0 (cons 284908 0 (cons 0 0 (cons 0 44218 nil))))) <|
  .cons 6 9 (cons 0 691888 (cons 0 0 (cons 3253442 0 (cons 0 0 (cons 0 2927882 nil))))) <|
  .cons 7 7 (cons 13559273 0 (cons 0 0 (cons 0 2908144 (cons 0 0 (cons 6980056 0 nil))))) <|
  .cons 7 8 (cons 691888 0 (cons 0 0 (cons 0 3253442 (cons 0 0 (cons 2927882 0 nil))))) <|
  .cons 7 9 (cons 0 1328365 (cons 0 0 (cons 284908 0 (cons 0 0 (cons 0 44218 nil))))) <|
  .cons 8 8 (cons 6474672 0 (cons 0 0 (cons 0 14307482 (cons 0 0 (cons 15023418 0 nil))))) <|
  .cons 9 9 (cons 6474672 0 (cons 0 0 (cons 0 14307482 (cons 0 0 (cons 15023418 0 nil))))) <|
  .nil

noncomputable def C4_t : Row := nil
noncomputable def C4_x : Row := nil
noncomputable def C4_p : Row := nil
noncomputable def C4_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 102 (cons 0 0 (cons 487 0 (cons 0 0 (cons 0 625 (cons 0 0 (cons 258 0 (cons 0 0 (cons 0 18 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 23 (cons 0 0 (cons 378 0 (cons 0 0 (cons 0 985 (cons 0 0 (cons 954 0 (cons 0 0 (cons 0 324 nil))))))))))), (cons 2 0 (cons 0 0 (cons 0 232 (cons 0 0 (cons 754 0 (cons 0 0 (cons 0 798 (cons 0 0 (cons 274 0 nil))))))))), (cons 0 86 (cons 0 0 (cons 634 0 (cons 0 0 (cons 0 1548 (cons 0 0 (cons 1498 0 (cons 0 0 (cons 0 498 nil))))))))), (cons 0 0 (cons 0 1 (cons 0 0 (cons 123 0 (cons 0 0 (cons 0 466 (cons 0 0 (cons 542 0 (cons 0 0 (cons 0 195 (cons 0 0 (cons 0 3 nil)))))))))))), (cons 0 0 (cons 43 0 (cons 0 0 (cons 0 487 (cons 0 0 (cons 1416 0 (cons 0 0 (cons 0 1557 (cons 0 0 (cons 639 0 (cons 0 0 (cons 0 54 nil))))))))))))⟩
noncomputable def C4_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 1076 (cons 0 0 (cons 4237 0 (cons 0 0 (cons 0 3721 (cons 0 0 (cons 618 0 (cons 0 0 (cons 0 18 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 779 (cons 0 0 (cons 6288 0 (cons 0 0 (cons 0 12433 (cons 0 0 (cons 7434 0 (cons 0 0 (cons 0 324 nil))))))))))), (cons 234 0 (cons 0 0 (cons 0 3248 (cons 0 0 (cons 7936 0 (cons 0 0 (cons 0 5182 (cons 0 0 (cons 274 0 nil))))))))), (cons 0 720 (cons 0 0 (cons 6826 0 (cons 0 0 (cons 0 15030 (cons 0 0 (cons 9466 0 (cons 0 0 (cons 0 498 nil))))))))), (cons 0 0 (cons 0 117 (cons 0 0 (cons 1898 0 (cons 0 0 (cons 0 5201 (cons 0 0 (cons 3604 0 (cons 0 0 (cons 0 123 (cons 0 0 (cons 0 3 nil)))))))))))), (cons 0 0 (cons 360 0 (cons 0 0 (cons 0 5509 (cons 0 0 (cons 14621 0 (cons 0 0 (cons 0 11391 (cons 0 0 (cons 1935 0 (cons 0 0 (cons 0 54 nil))))))))))))⟩

theorem C4_n : numsOk 4294967296 1 1 1 (1) nil nil nil C4_t C4_x C4_p = true := by decide +kernel

theorem C4_zok : PD.sixOk 1 128 P4.D P4.zRow C4_z = true := by decide +kernel

theorem C4_lok : PD.sixOk 1 32 (P4.D * 1 * P4.d ^ 2) (P4.lRow 1 1 0) C4_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C4_1 : checkTen 4294967296 1 2 524288 (cst 4 0) 512 20 [1, 1, 2, 2, 2, 2, 32, 32, 64, 64] [90, 75, 47, 39, 43, 36, 40, 33, 27, 16, 13, 14, 15, 13, 8, 3] C4_t C4_x C4_p C4_z C4_l C4 = true := by decide +kernel

theorem C4_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P4.a (zU P4.gx) (zV P4.gm) (zP P4.gp P4.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P4.a P4.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P4.a P4.gm P4.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P4.a P4.gp P4.gm P4.gx) :=
  PD.modePosW_of_ok (P := P4) (vn := 1) (vd := 1) (k := 0) (M := 128) (M' := 32) P4_ok (pipeNums_of_ok C4_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C4_zok C4_lok C4_1 (by change 4 = 2 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 524288 * 128 * 32 * 1 = 4294967296 * 1 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L628
