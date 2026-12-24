-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# A wavevector with a weight, C1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def C1 : Form :=
  .cons 0 0 (cons 937685069227 0 (cons 0 0 (cons 0 1375869764733 (cons 0 0 (cons 533675742372 0 nil))))) <|
  .cons 0 2 (cons 25907653181 0 (cons 0 0 (cons 200598288321 0 (cons 0 0 (cons 0 167311065177 nil))))) <|
  .cons 0 3 (cons 0 11748185640 (cons 0 0 (cons 25218133061 0 (cons 0 0 (cons 0 13399086194 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 153371637658 0 (cons 0 0 (cons 0 541726849856 (cons 0 0 (cons 330074687275 0 nil)))))) <|
  .cons 0 5 (cons 0 0 (cons 0 22744010296 (cons 0 0 (cons 79093982663 0 (cons 0 0 (cons 0 56048517764 nil)))))) <|
  .cons 0 6 (cons 0 324017621 (cons 0 0 (cons 2307127797 0 (cons 0 0 (cons 0 1704420343 nil))))) <|
  .cons 0 7 (cons 0 7223790660 (cons 0 0 (cons 12354221023 0 (cons 0 0 (cons 0 5143210377 nil))))) <|
  .cons 0 8 (cons 102918419 0 (cons 0 0 (cons 0 27807244 (cons 0 0 (cons 0 66590531 nil))))) <|
  .cons 0 9 (cons 0 280357162 (cons 0 0 (cons 129676528 0 (cons 0 0 (cons 126070223 0 nil))))) <|
  .cons 1 1 (cons 937685069227 0 (cons 0 0 (cons 0 1375869764733 (cons 0 0 (cons 533675742372 0 nil))))) <|
  .cons 1 2 (cons 11748185640 0 (cons 0 0 (cons 0 25218133061 (cons 0 0 (cons 13399086194 0 nil))))) <|
  .cons 1 3 (cons 25907653181 0 (cons 0 0 (cons 200598288321 0 (cons 0 0 (cons 0 167311065177 nil))))) <|
  .cons 1 4 (cons 0 0 (cons 22744010296 0 (cons 0 0 (cons 0 79093982663 (cons 0 0 (cons 56048517764 0 nil)))))) <|
  .cons 1 5 (cons 0 0 (cons 153371637658 0 (cons 0 0 (cons 0 541726849856 (cons 0 0 (cons 330074687275 0 nil)))))) <|
  .cons 1 6 (cons 7223790660 0 (cons 0 0 (cons 0 12354221023 (cons 0 0 (cons 5143210377 0 nil))))) <|
  .cons 1 7 (cons 0 324017621 (cons 0 0 (cons 2307127797 0 (cons 0 0 (cons 0 1704420343 nil))))) <|
  .cons 1 8 (cons 280357162 0 (cons 0 0 (cons 0 129676528 (cons 0 0 (cons 0 126070223 nil))))) <|
  .cons 1 9 (cons 102918419 0 (cons 0 0 (cons 0 27807244 (cons 0 0 (cons 0 66590531 nil))))) <|
  .cons 2 2 (cons 0 6349633202 (cons 0 0 (cons 13564572441 0 (cons 0 0 (cons 21716412887 0 nil))))) <|
  .cons 2 4 (cons 0 0 (cons 22258545322 0 (cons 0 0 (cons 0 109582431551 (cons 0 0 (cons 69692940607 0 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 10000910145 0 (cons 0 0 (cons 0 21037349280 (cons 0 0 (cons 11277341653 0 nil)))))) <|
  .cons 2 6 (cons 138643788 0 (cons 0 0 (cons 311128447 0 (cons 0 0 (cons 0 403869889 nil))))) <|
  .cons 2 7 (cons 0 109101506 (cons 0 0 (cons 1584135573 0 (cons 0 0 (cons 0 1455979322 nil))))) <|
  .cons 2 8 (cons 0 918153 (cons 0 0 (cons 41547043 0 (cons 0 0 (cons 0 40825091 nil))))) <|
  .cons 2 9 (cons 2468939 0 (cons 0 0 (cons 0 87213456 (cons 0 0 (cons 81215837 0 nil))))) <|
  .cons 3 3 (cons 0 6349633202 (cons 0 0 (cons 13564572441 0 (cons 0 0 (cons 21716412887 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 10000910145 (cons 0 0 (cons 21037349280 0 (cons 0 0 (cons 0 11277341653 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 22258545322 0 (cons 0 0 (cons 0 109582431551 (cons 0 0 (cons 69692940607 0 nil)))))) <|
  .cons 3 6 (cons 109101506 0 (cons 0 0 (cons 0 1584135573 (cons 0 0 (cons 1455979322 0 nil))))) <|
  .cons 3 7 (cons 138643788 0 (cons 0 0 (cons 311128447 0 (cons 0 0 (cons 0 403869889 nil))))) <|
  .cons 3 8 (cons 0 2468939 (cons 0 0 (cons 87213456 0 (cons 0 0 (cons 0 81215837 nil))))) <|
  .cons 3 9 (cons 0 918153 (cons 0 0 (cons 41547043 0 (cons 0 0 (cons 0 40825091 nil))))) <|
  .cons 4 4 (cons 0 7781221424 (cons 0 0 (cons 21389957664 0 (cons 0 0 (cons 523881235 0 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 23383933 0 (cons 0 0 (cons 190285591 0 (cons 0 0 (cons 0 278843551 nil)))))) <|
  .cons 4 7 (cons 0 0 (cons 0 2765596787 (cons 0 0 (cons 7661341870 0 (cons 0 0 (cons 0 4848300816 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 6535512 0 (cons 0 0 (cons 0 9767509 (cons 0 0 (cons 0 1829214 nil)))))) <|
  .cons 4 9 (cons 0 0 (cons 9003476 0 (cons 0 0 (cons 0 58684322 (cons 0 0 (cons 59690109 0 nil)))))) <|
  .cons 5 5 (cons 0 7781221424 (cons 0 0 (cons 21389957664 0 (cons 0 0 (cons 523881235 0 nil))))) <|
  .cons 5 6 (cons 0 0 (cons 2765596787 0 (cons 0 0 (cons 0 7661341870 (cons 0 0 (cons 4848300816 0 nil)))))) <|
  .cons 5 7 (cons 0 0 (cons 23383933 0 (cons 0 0 (cons 190285591 0 (cons 0 0 (cons 0 278843551 nil)))))) <|
  .cons 5 8 (cons 0 0 (cons 0 9003476 (cons 0 0 (cons 58684322 0 (cons 0 0 (cons 0 59690109 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 6535512 0 (cons 0 0 (cons 0 9767509 (cons 0 0 (cons 0 1829214 nil)))))) <|
  .cons 6 6 (cons 215137770 0 (cons 0 0 (cons 0 16417024 (cons 0 0 (cons 70432898 0 nil))))) <|
  .cons 6 8 (cons 0 1851215 (cons 0 0 (cons 1213821 0 (cons 0 0 (cons 0 730337 nil))))) <|
  .cons 6 9 (cons 93187 0 (cons 0 0 (cons 0 390754 (cons 0 0 (cons 0 125032 nil))))) <|
  .cons 7 7 (cons 215137770 0 (cons 0 0 (cons 0 16417024 (cons 0 0 (cons 70432898 0 nil))))) <|
  .cons 7 8 (cons 0 93187 (cons 0 0 (cons 390754 0 (cons 0 0 (cons 125032 0 nil))))) <|
  .cons 7 9 (cons 0 1851215 (cons 0 0 (cons 1213821 0 (cons 0 0 (cons 0 730337 nil))))) <|
  .cons 8 8 (cons 50283 0 (cons 0 0 (cons 0 28800 (cons 0 0 (cons 19533 0 nil))))) <|
  .cons 9 9 (cons 50283 0 (cons 0 0 (cons 0 28800 (cons 0 0 (cons 19533 0 nil))))) <|
  .nil

noncomputable def C1_t : Row := nil
noncomputable def C1_x : Row := nil
noncomputable def C1_p : Row := nil
noncomputable def C1_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 80 (cons 0 0 (cons 176 0 (cons 0 0 (cons 0 96 (cons 0 0 (cons 0 48 (cons 0 0 (cons 48 0 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 40 (cons 0 0 (cons 448 0 (cons 0 0 (cons 0 816 (cons 0 0 (cons 504 0 (cons 0 0 (cons 0 96 nil))))))))))), (cons 0 2 (cons 0 0 (cons 0 212 (cons 0 0 (cons 910 0 (cons 0 0 (cons 0 1088 (cons 0 0 (cons 392 0 nil))))))))), (cons 0 230 (cons 0 0 (cons 1146 0 (cons 0 0 (cons 0 1522 (cons 0 0 (cons 812 0 (cons 0 0 (cons 0 206 nil))))))))), (cons 0 0 (cons 1 0 (cons 0 0 (cons 154 0 (cons 0 0 (cons 0 751 (cons 0 0 (cons 949 0 (cons 0 0 (cons 0 354 (cons 0 0 (cons 1 0 nil)))))))))))), (cons 0 0 (cons 115 0 (cons 0 0 (cons 0 862 (cons 0 0 (cons 1287 0 (cons 0 0 (cons 0 736 (cons 0 0 (cons 198 0 (cons 0 0 (cons 0 2 nil))))))))))))⟩
noncomputable def C1_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 5712 (cons 0 0 (cons 9392 0 (cons 0 0 (cons 9120 0 (cons 0 0 (cons 0 15408 (cons 0 0 (cons 48 0 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 14376 (cons 0 0 (cons 78784 0 (cons 0 0 (cons 0 97584 (cons 0 0 (cons 31224 0 (cons 0 0 (cons 0 96 nil))))))))))), (cons 3390 0 (cons 0 0 (cons 0 58452 (cons 0 0 (cons 157582 0 (cons 0 0 (cons 0 101440 (cons 0 0 (cons 392 0 nil))))))))), (cons 0 18566 (cons 0 0 (cons 98554 0 (cons 0 0 (cons 0 118450 (cons 0 0 (cons 53548 0 (cons 0 0 (cons 0 206 nil))))))))), (cons 0 0 (cons 0 1695 (cons 0 0 (cons 43482 0 (cons 0 0 (cons 0 130927 (cons 0 0 (cons 89045 0 (cons 0 0 (cons 0 738 (cons 0 0 (cons 1 0 nil)))))))))))), (cons 0 0 (cons 9283 0 (cons 0 0 (cons 0 74814 (cons 0 0 (cons 101991 0 (cons 0 0 (cons 0 49904 (cons 0 0 (cons 966 0 (cons 0 0 (cons 0 2 nil))))))))))))⟩

theorem C1_n : numsOk 17179869184 2 1 1 (1) nil nil nil C1_t C1_x C1_p = true := by decide +kernel

theorem C1_zok : PD.sixOk 2 128 P1.D P1.zRow C1_z = true := by decide +kernel

theorem C1_lok : PD.sixOk 2 512 (P1.D * 1 * P1.d ^ 2) (P1.lRow 1 1 0) C1_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C1_1 : checkTen 17179869184 2 1 524288 (cst 1 0) 512 20 [1, 1, 2, 2, 4, 4, 32, 32, 4096, 4096] [90, 75, 63, 52, 43, 48, 40, 33, 20, 16, 13, 14, 5] C1_t C1_x C1_p C1_z C1_l C1 = true := by decide +kernel

theorem C1_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P1.a (zU P1.gx) (zV P1.gm) (zP P1.gp P1.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P1.a P1.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P1.a P1.gm P1.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P1.a P1.gp P1.gm P1.gx) :=
  PD.modePosW_of_ok (P := P1) (vn := 1) (vd := 1) (k := 0) (M := 128) (M' := 512) P1_ok (pipeNums_of_ok C1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C1_zok C1_lok C1_1 (by change 1 = 1 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 524288 * 128 * 512 * 1 = 17179869184 * 2 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L628
