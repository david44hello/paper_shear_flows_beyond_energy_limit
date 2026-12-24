-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# A wavevector with a weight, B0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def B0 : Form :=
  .cons 0 0 (cons 144432789979 0 (cons 0 0 (cons 0 68118947564 (cons 0 0 (cons 1163628474736 0 (cons 0 0 (cons 0 841803375107 nil))))))) <|
  .cons 0 3 (cons 59379023058 0 (cons 0 0 (cons 0 484223725962 (cons 0 0 (cons 873266842362 0 (cons 0 0 (cons 0 460684052081 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 152281482765 (cons 0 0 (cons 40885544730 0 (cons 0 0 (cons 0 346065401979 (cons 0 0 (cons 251437256778 0 nil)))))))) <|
  .cons 0 6 (cons 0 1808027664 (cons 0 0 (cons 57626301915 0 (cons 0 0 (cons 0 82611148514 (cons 0 0 (cons 27757282248 0 nil))))))) <|
  .cons 0 8 (cons 159309702 0 (cons 0 0 (cons 0 8750345497 (cons 0 0 (cons 16181352125 0 (cons 0 0 (cons 0 7799600970 nil))))))) <|
  .cons 1 1 (cons 144432789979 0 (cons 0 0 (cons 0 68118947564 (cons 0 0 (cons 1163628474736 0 (cons 0 0 (cons 0 841803375107 nil))))))) <|
  .cons 1 2 (cons 0 59379023058 (cons 0 0 (cons 484223725962 0 (cons 0 0 (cons 0 873266842362 (cons 0 0 (cons 460684052081 0 nil))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 152281482765 (cons 0 0 (cons 40885544730 0 (cons 0 0 (cons 0 346065401979 (cons 0 0 (cons 251437256778 0 nil)))))))) <|
  .cons 1 7 (cons 0 1808027664 (cons 0 0 (cons 57626301915 0 (cons 0 0 (cons 0 82611148514 (cons 0 0 (cons 27757282248 0 nil))))))) <|
  .cons 1 9 (cons 159309702 0 (cons 0 0 (cons 0 8750345497 (cons 0 0 (cons 16181352125 0 (cons 0 0 (cons 0 7799600970 nil))))))) <|
  .cons 2 2 (cons 0 1841800782 (cons 0 0 (cons 0 2104767610 (cons 0 0 (cons 42609679159 0 (cons 0 0 (cons 0 25640688010 nil))))))) <|
  .cons 2 5 (cons 0 0 (cons 929626278 0 (cons 0 0 (cons 196361483 0 (cons 0 0 (cons 30547094058 0 (cons 0 0 (cons 0 30082303331 nil)))))))) <|
  .cons 2 7 (cons 0 1002176150 (cons 0 0 (cons 0 62657830 (cons 0 0 (cons 980299668 0 (cons 0 0 (cons 160408715 0 nil))))))) <|
  .cons 2 9 (cons 62583401 0 (cons 0 0 (cons 226388974 0 (cons 0 0 (cons 0 558305279 (cons 0 0 (cons 311401838 0 nil))))))) <|
  .cons 3 3 (cons 0 1841800782 (cons 0 0 (cons 0 2104767610 (cons 0 0 (cons 42609679159 0 (cons 0 0 (cons 0 25640688010 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 929626278 (cons 0 0 (cons 0 196361483 (cons 0 0 (cons 0 30547094058 (cons 0 0 (cons 30082303331 0 nil)))))))) <|
  .cons 3 6 (cons 1002176150 0 (cons 0 0 (cons 62657830 0 (cons 0 0 (cons 0 980299668 (cons 0 0 (cons 0 160408715 nil))))))) <|
  .cons 3 8 (cons 0 62583401 (cons 0 0 (cons 0 226388974 (cons 0 0 (cons 558305279 0 (cons 0 0 (cons 0 311401838 nil))))))) <|
  .cons 4 4 (cons 0 9469219065 (cons 0 0 (cons 50995203031 0 (cons 0 0 (cons 21464131658 0 (cons 0 0 (cons 0 20551404212 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 0 10276376143 (cons 0 0 (cons 11662269150 0 (cons 0 0 (cons 4738381832 0 (cons 0 0 (cons 0 6482167472 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 1599539009 0 (cons 0 0 (cons 0 3656665424 (cons 0 0 (cons 1826097916 0 (cons 0 0 (cons 235952268 0 nil)))))))) <|
  .cons 5 5 (cons 0 9469219065 (cons 0 0 (cons 50995203031 0 (cons 0 0 (cons 21464131658 0 (cons 0 0 (cons 0 20551404212 nil))))))) <|
  .cons 5 7 (cons 0 0 (cons 0 10276376143 (cons 0 0 (cons 11662269150 0 (cons 0 0 (cons 4738381832 0 (cons 0 0 (cons 0 6482167472 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 1599539009 0 (cons 0 0 (cons 0 3656665424 (cons 0 0 (cons 1826097916 0 (cons 0 0 (cons 235952268 0 nil)))))))) <|
  .cons 6 6 (cons 1924740764 0 (cons 0 0 (cons 5195834770 0 (cons 0 0 (cons 0 6087163991 (cons 0 0 (cons 1233203225 0 nil))))))) <|
  .cons 6 8 (cons 0 551601375 (cons 0 0 (cons 0 1471401438 (cons 0 0 (cons 3158139871 0 (cons 0 0 (cons 0 1175629707 nil))))))) <|
  .cons 7 7 (cons 1924740764 0 (cons 0 0 (cons 5195834770 0 (cons 0 0 (cons 0 6087163991 (cons 0 0 (cons 1233203225 0 nil))))))) <|
  .cons 7 9 (cons 0 551601375 (cons 0 0 (cons 0 1471401438 (cons 0 0 (cons 3158139871 0 (cons 0 0 (cons 0 1175629707 nil))))))) <|
  .cons 8 8 (cons 42761359 0 (cons 0 0 (cons 103037097 0 (cons 0 0 (cons 0 322548447 (cons 0 0 (cons 186086130 0 nil))))))) <|
  .cons 9 9 (cons 42761359 0 (cons 0 0 (cons 103037097 0 (cons 0 0 (cons 0 322548447 (cons 0 0 (cons 186086130 0 nil))))))) <|
  .nil

noncomputable def B0_t : Row := (cons 0 0 (cons 0 1408749273088 nil))
noncomputable def B0_x : Row := (cons 2987917312 0 (cons 0 0 (cons 0 8749129728 (cons 0 0 (cons 0 37816500224 (cons 0 0 (cons 507362197504 0 (cons 0 0 (cons 0 1658939318272 (cons 0 0 (cons 2450366267392 0 (cons 0 0 (cons 0 1716964900864 (cons 0 0 (cons 464215072768 0 nil)))))))))))))))
noncomputable def B0_p : Row := (cons 4016693248 0 (cons 0 0 (cons 51816316928 0 (cons 0 0 (cons 0 499330826240 (cons 0 0 (cons 2393748324352 0 (cons 0 0 (cons 0 6008794415104 (cons 0 0 (cons 7932635979776 0 (cons 0 0 (cons 0 5206919831552 (cons 0 0 (cons 1341441867776 0 nil)))))))))))))))
noncomputable def B0_z : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 0 9 (cons 0 0 (cons 13 0 (cons 0 0 (cons 0 5 (cons 0 0 (cons 2 0 (cons 0 0 (cons 0 1 nil))))))))))), (cons 62 0 (cons 0 0 (cons 0 300 (cons 0 0 (cons 360 0 (cons 0 0 (cons 0 152 (cons 0 0 (cons 30 0 nil))))))))), nil, (cons 0 0 (cons 0 31 (cons 0 0 (cons 225 0 (cons 0 0 (cons 0 300 (cons 0 0 (cons 133 0 (cons 0 0 (cons 0 27 nil)))))))))), nil⟩
noncomputable def B0_l : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 0 26 (cons 0 0 (cons 30 0 (cons 0 0 (cons 0 24 (cons 0 0 (cons 20 0 nil))))))))), (cons 300 0 (cons 0 0 (cons 0 1809 (cons 0 0 (cons 1901 0 (cons 0 0 (cons 0 685 (cons 0 0 (cons 82 0 (cons 0 0 (cons 0 41 nil))))))))))), nil, (cons 0 0 (cons 0 150 (cons 0 0 (cons 1080 0 (cons 0 0 (cons 0 1140 (cons 0 0 (cons 420 0 nil)))))))), nil⟩

theorem B0_n : numsOk 8589934592 1 1 82 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B0_t B0_x B0_p = true := by decide +kernel

theorem B0_zok : PD.sixOk 1 64 P0.D P0.zRow B0_z = true := by decide +kernel

theorem B0_lok : PD.sixOk 1 1312 (P0.D * 82 * P0.d ^ 2) (P0.lRow 1 82 1) B0_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B0_1 : checkTen 8589934592 1 0 4194304 (cst 0 0) 512 23 [1, 1, 8, 8, 4, 4, 16, 16, 128, 128] [20, 22, 18, 15, 16, 18, 15, 16, 13, 14, 15, 16, 13, 14, 15, 12, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6] B0_t B0_x B0_p B0_z B0_l B0 = true := by decide +kernel

theorem B0_pos : ModePosW ((1 : ℕ) / (82 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P0.a (zU P0.gx) (zV P0.gm) (zP P0.gp P0.gm)
    (lU ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P0.a P0.gx) (lV ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P0.a P0.gm P0.gx) (lP ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P0.a P0.gp P0.gm P0.gx) :=
  PD.modePosW_of_ok (P := P0) (vn := 1) (vd := 82) (k := 1) (M := 64) (M' := 1312) P0_ok (pipeNums_of_ok B0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B0_zok B0_lok B0_1 (by change 0 = 0 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 4194304 * 64 * 1312 * 1 = 8589934592 * 1 ^ 2 * 82; norm_num)

end ShearStability.Cert.PipeData.L1005
