-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L503.Profile

/-!
# A wavevector with a weight, C2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L503

open ShearStability.Tube Row

noncomputable def C2 : Form :=
  .cons 0 0 (cons 202278546565104 0 (cons 0 0 (cons 0 380852507881857 (cons 0 0 (cons 200428694589127 0 nil))))) <|
  .cons 0 2 (cons 11531412612593 0 (cons 0 0 (cons 39819654759284 0 (cons 0 0 (cons 16910527093366 0 nil))))) <|
  .cons 0 3 (cons 0 5766868631977 (cons 0 0 (cons 0 2680738351669 (cons 0 0 (cons 9061140212650 0 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 20568448474066 0 (cons 0 0 (cons 0 60387969536767 (cons 0 0 (cons 26206935206863 0 nil)))))) <|
  .cons 0 5 (cons 0 0 (cons 0 18499316351714 (cons 0 0 (cons 46709503424900 0 (cons 0 0 (cons 0 27844459426858 nil)))))) <|
  .cons 0 6 (cons 144600877896 0 (cons 0 0 (cons 0 62567061485 (cons 0 0 (cons 0 72176852449 nil))))) <|
  .cons 0 7 (cons 0 642857603118 (cons 0 0 (cons 1332869635319 0 (cons 0 0 (cons 0 685549775548 nil))))) <|
  .cons 0 8 (cons 2911394832 0 (cons 0 0 (cons 0 2493028251 (cons 0 0 (cons 0 136718312 nil))))) <|
  .cons 0 9 (cons 0 1210750594 (cons 0 0 (cons 1137040911 0 (cons 0 0 (cons 5303274 0 nil))))) <|
  .cons 1 1 (cons 202278546565104 0 (cons 0 0 (cons 0 380852507881857 (cons 0 0 (cons 200428694589127 0 nil))))) <|
  .cons 1 2 (cons 5766868631977 0 (cons 0 0 (cons 2680738351669 0 (cons 0 0 (cons 0 9061140212650 nil))))) <|
  .cons 1 3 (cons 11531412612593 0 (cons 0 0 (cons 39819654759284 0 (cons 0 0 (cons 16910527093366 0 nil))))) <|
  .cons 1 4 (cons 0 0 (cons 18499316351714 0 (cons 0 0 (cons 0 46709503424900 (cons 0 0 (cons 27844459426858 0 nil)))))) <|
  .cons 1 5 (cons 0 0 (cons 20568448474066 0 (cons 0 0 (cons 0 60387969536767 (cons 0 0 (cons 26206935206863 0 nil)))))) <|
  .cons 1 6 (cons 642857603118 0 (cons 0 0 (cons 0 1332869635319 (cons 0 0 (cons 685549775548 0 nil))))) <|
  .cons 1 7 (cons 144600877896 0 (cons 0 0 (cons 0 62567061485 (cons 0 0 (cons 0 72176852449 nil))))) <|
  .cons 1 8 (cons 1210750594 0 (cons 0 0 (cons 0 1137040911 (cons 0 0 (cons 0 5303274 nil))))) <|
  .cons 1 9 (cons 2911394832 0 (cons 0 0 (cons 0 2493028251 (cons 0 0 (cons 0 136718312 nil))))) <|
  .cons 2 2 (cons 0 4921282915665 (cons 0 0 (cons 0 20803169688834 (cons 0 0 (cons 111760449556688 0 nil))))) <|
  .cons 2 4 (cons 0 0 (cons 3560551730363 0 (cons 0 0 (cons 0 22065810850126 (cons 0 0 (cons 0 2632246764142 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 10715511056678 0 (cons 0 0 (cons 0 21217486202548 (cons 0 0 (cons 11288312184185 0 nil)))))) <|
  .cons 2 6 (cons 7193702190 0 (cons 0 0 (cons 74350052340 0 (cons 0 0 (cons 0 70572160963 nil))))) <|
  .cons 2 7 (cons 26580906814 0 (cons 0 0 (cons 57336630488 0 (cons 0 0 (cons 0 68933597916 nil))))) <|
  .cons 2 8 (cons 128945214 0 (cons 0 0 (cons 684766265 0 (cons 0 0 (cons 0 545035373 nil))))) <|
  .cons 2 9 (cons 0 303016742 (cons 0 0 (cons 1659996189 0 (cons 0 0 (cons 0 1593234274 nil))))) <|
  .cons 3 3 (cons 0 4921282915665 (cons 0 0 (cons 0 20803169688834 (cons 0 0 (cons 111760449556688 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 10715511056678 (cons 0 0 (cons 21217486202548 0 (cons 0 0 (cons 0 11288312184185 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 3560551730363 0 (cons 0 0 (cons 0 22065810850126 (cons 0 0 (cons 0 2632246764142 nil)))))) <|
  .cons 3 6 (cons 0 26580906814 (cons 0 0 (cons 0 57336630488 (cons 0 0 (cons 68933597916 0 nil))))) <|
  .cons 3 7 (cons 7193702190 0 (cons 0 0 (cons 74350052340 0 (cons 0 0 (cons 0 70572160963 nil))))) <|
  .cons 3 8 (cons 303016742 0 (cons 0 0 (cons 0 1659996189 (cons 0 0 (cons 1593234274 0 nil))))) <|
  .cons 3 9 (cons 128945214 0 (cons 0 0 (cons 684766265 0 (cons 0 0 (cons 0 545035373 nil))))) <|
  .cons 4 4 (cons 0 2577311620008 (cons 0 0 (cons 3532565727738 0 (cons 0 0 (cons 3346253757952 0 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 86146865790 0 (cons 0 0 (cons 0 222697932953 (cons 0 0 (cons 135121234183 0 nil)))))) <|
  .cons 4 7 (cons 0 0 (cons 0 140405486648 (cons 0 0 (cons 373313924651 0 (cons 0 0 (cons 0 227943485118 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 0 572246168 (cons 0 0 (cons 2902451217 0 (cons 0 0 (cons 0 2536979342 nil)))))) <|
  .cons 4 9 (cons 0 0 (cons 275286888 0 (cons 0 0 (cons 0 755643327 (cons 0 0 (cons 428481335 0 nil)))))) <|
  .cons 5 5 (cons 0 2577311620008 (cons 0 0 (cons 3532565727738 0 (cons 0 0 (cons 3346253757952 0 nil))))) <|
  .cons 5 6 (cons 0 0 (cons 140405486648 0 (cons 0 0 (cons 0 373313924651 (cons 0 0 (cons 227943485118 0 nil)))))) <|
  .cons 5 7 (cons 0 0 (cons 86146865790 0 (cons 0 0 (cons 0 222697932953 (cons 0 0 (cons 135121234183 0 nil)))))) <|
  .cons 5 8 (cons 0 0 (cons 0 275286888 (cons 0 0 (cons 755643327 0 (cons 0 0 (cons 0 428481335 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 0 572246168 (cons 0 0 (cons 2902451217 0 (cons 0 0 (cons 0 2536979342 nil)))))) <|
  .cons 6 6 (cons 3470171208 0 (cons 0 0 (cons 0 466435774 (cons 0 0 (cons 1402189460 0 nil))))) <|
  .cons 6 8 (cons 0 6244647 (cons 0 0 (cons 7349784 0 (cons 0 0 (cons 0 5807581 nil))))) <|
  .cons 6 9 (cons 0 1481701 (cons 0 0 (cons 4404663 0 (cons 0 0 (cons 0 5927630 nil))))) <|
  .cons 7 7 (cons 3470171208 0 (cons 0 0 (cons 0 466435774 (cons 0 0 (cons 1402189460 0 nil))))) <|
  .cons 7 8 (cons 1481701 0 (cons 0 0 (cons 0 4404663 (cons 0 0 (cons 5927630 0 nil))))) <|
  .cons 7 9 (cons 0 6244647 (cons 0 0 (cons 7349784 0 (cons 0 0 (cons 0 5807581 nil))))) <|
  .cons 8 8 (cons 39932 0 (cons 0 0 (cons 0 56885 (cons 0 0 (cons 59279 0 nil))))) <|
  .cons 9 9 (cons 39932 0 (cons 0 0 (cons 0 56885 (cons 0 0 (cons 59279 0 nil))))) <|
  .nil

noncomputable def C2_t : Row := nil
noncomputable def C2_x : Row := nil
noncomputable def C2_p : Row := nil
noncomputable def C2_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 2624 (cons 0 0 (cons 11168 0 (cons 0 0 (cons 0 11872 (cons 0 0 (cons 2368 0 (cons 0 0 (cons 960 0 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 1632 (cons 0 0 (cons 15360 0 (cons 0 0 (cons 0 30944 (cons 0 0 (cons 24320 0 (cons 0 0 (cons 0 7104 nil))))))))))), (cons 0 140 (cons 0 0 (cons 0 2180 (cons 0 0 (cons 10040 0 (cons 0 0 (cons 0 11930 (cons 0 0 (cons 4210 0 nil))))))))), (cons 0 1210 (cons 0 0 (cons 7610 0 (cons 0 0 (cons 0 15600 (cons 0 0 (cons 13750 0 (cons 0 0 (cons 0 4550 nil))))))))), (cons 0 0 (cons 70 0 (cons 0 0 (cons 1430 0 (cons 0 0 (cons 0 7785 (cons 0 0 (cons 9975 0 (cons 0 0 (cons 0 3715 (cons 0 0 (cons 25 0 nil)))))))))))), (cons 0 0 (cons 605 0 (cons 0 0 (cons 0 5835 (cons 0 0 (cons 13800 0 (cons 0 0 (cons 0 13240 (cons 0 0 (cons 4855 0 (cons 0 0 (cons 0 185 nil))))))))))))⟩
noncomputable def C2_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 1495104 (cons 0 0 (cons 4838048 0 (cons 0 0 (cons 0 2115424 (cons 0 0 (cons 0 1169600 (cons 0 0 (cons 24000 0 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 2006880 (cons 0 0 (cons 12266496 0 (cons 0 0 (cons 0 19451360 (cons 0 0 (cons 9701120 0 (cons 0 0 (cons 0 177600 nil))))))))))), (cons 136020 0 (cons 0 0 (cons 0 2624740 (cons 0 0 (cons 7122680 0 (cons 0 0 (cons 0 4609290 (cons 0 0 (cons 105250 0 nil))))))))), (cons 0 517290 (cons 0 0 (cons 4183850 0 (cons 0 0 (cons 0 8310000 (cons 0 0 (cons 5002950 0 (cons 0 0 (cons 0 113750 nil))))))))), (cons 0 0 (cons 0 68010 (cons 0 0 (cons 1851750 0 (cons 0 0 (cons 0 5683585 (cons 0 0 (cons 3950495 0 (cons 0 0 (cons 0 131275 (cons 0 0 (cons 625 0 nil)))))))))))), (cons 0 0 (cons 258645 0 (cons 0 0 (cons 0 3294675 (cons 0 0 (cons 7563880 0 (cons 0 0 (cons 0 5137400 (cons 0 0 (cons 405535 0 (cons 0 0 (cons 0 4625 nil))))))))))))⟩

theorem C2_n : numsOk 1717986918400 4 1 1 (1) nil nil nil C2_t C2_x C2_p = true := by decide +kernel

theorem C2_zok : PD.sixOk 4 640 P2.D P2.zRow C2_z = true := by decide +kernel

theorem C2_lok : PD.sixOk 4 10240 (P2.D * 1 * P2.d ^ 2) (P2.lRow 1 1 0) C2_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C2_1 : checkTen 1717986918400 4 5 2097152 (cst 25 0) 512 20 [2, 2, 1, 1, 4, 4, 256, 256, 65536, 65536] [90, 56, 63, 52, 43, 48, 40, 33, 27, 16, 18, 14, 12] C2_t C2_x C2_p C2_z C2_l C2 = true := by decide +kernel

theorem C2_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P2.a (zU P2.gx) (zV P2.gm) (zP P2.gp P2.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P2.a P2.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P2.a P2.gm P2.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P2.a P2.gp P2.gm P2.gx) :=
  PD.modePosW_of_ok (P := P2) (vn := 1) (vd := 1) (k := 0) (M := 640) (M' := 10240) P2_ok (pipeNums_of_ok C2_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C2_zok C2_lok C2_1 (by change 25 = 5 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 2097152 * 640 * 10240 * 1 = 1717986918400 * 4 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L503
