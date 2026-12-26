-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The data of the pipe with the length `2 π / (5/16)`
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def b₀ : Row := (cons 456 0 (cons 18131 0 (cons 0 197018 (cons 895924 0 (cons 0 2019314 (cons 2415013 0 (cons 0 1479261 (cons 366092 0 nil))))))))
noncomputable def b₁ : Row := (cons 23 0 (cons 18030 0 (cons 0 32942 (cons 0 164799 (cons 740623 0 (cons 0 1101076 (cons 722373 0 (cons 0 178603 nil))))))))
noncomputable def b₂ : Row := (cons 7953 0 (cons 0 80341 (cons 314386 0 (cons 0 116467 (cons 0 1641196 (cons 3566586 0 (cons 0 2875813 (cons 828538 0 nil))))))))
noncomputable def b₃ : Row := (cons 2 0 (cons 12748 0 (cons 100211 0 (cons 0 329944 (cons 178717 0 (cons 412669 0 (cons 0 556438 (cons 191205 0 nil))))))))
noncomputable def b₄ : Row := (cons 3517 0 (cons 185706 0 (cons 0 1671307 (cons 6842252 0 (cons 0 15148962 (cons 18324841 0 (cons 0 11313552 (cons 2786676 0 nil))))))))
noncomputable def P0_pr : Row := (cons 150 0 (cons 0 240 (cons 114 0 (cons 0 24 nil))))
noncomputable def P0_pi : Row := nil
noncomputable def P0_mr : Row := (cons 62 0 (cons 0 300 (cons 360 0 (cons 0 152 (cons 30 0 nil)))))
noncomputable def P0_mi : Row := nil
noncomputable def P0_xr : Row := nil
noncomputable def P0_xi : Row := (cons 0 9 (cons 13 0 (cons 0 5 (cons 2 0 (cons 0 1 nil)))))
/-- The profile of the wavevector `(0, 1)`. -/
noncomputable def P0 : PD := ⟨128, 0, 1, 28655697973, 98422524, P0_pr, P0_pi, P0_mr, P0_mi, P0_xr, P0_xi⟩
noncomputable def P1_pr : Row := (cons 0 20 (cons 0 370 (cons 660 0 (cons 0 270 nil))))
noncomputable def P1_pi : Row := (cons 0 870 (cons 1525 0 (cons 0 885 (cons 235 0 (cons 0 5 nil)))))
noncomputable def P1_mr : Row := (cons 0 45 (cons 20 0 (cons 570 0 (cons 0 880 (cons 335 0 nil)))))
noncomputable def P1_mi : Row := (cons 0 350 (cons 1735 0 (cons 0 2255 (cons 1145 0 (cons 0 275 nil)))))
noncomputable def P1_xr : Row := (cons 0 64 (cons 96 0 (cons 0 0 (cons 0 32 nil))))
noncomputable def P1_xi : Row := (cons 0 16 (cons 208 0 (cons 0 336 (cons 240 0 (cons 0 96 nil)))))
/-- The profile of the wavevector `(1, 1)`. -/
noncomputable def P1 : PD := ⟨640, 5, 16, 36684752270, 39375, P1_pr, P1_pi, P1_mr, P1_mi, P1_xr, P1_xi⟩
noncomputable def P2_pr : Row := (cons 0 385 (cons 1705 0 (cons 0 2125 (cons 810 0 (cons 0 5 nil)))))
noncomputable def P2_pi : Row := (cons 1090 0 (cons 0 1975 (cons 1235 0 (cons 0 365 (cons 15 0 nil)))))
noncomputable def P2_mr : Row := (cons 0 60 (cons 825 0 (cons 0 2595 (cons 2820 0 (cons 0 990 nil)))))
noncomputable def P2_mi : Row := (cons 440 0 (cons 0 2145 (cons 2790 0 (cons 0 1445 (cons 360 0 nil)))))
noncomputable def P2_xr : Row := (cons 88 0 (cons 0 120 (cons 0 64 (cons 144 0 (cons 0 48 nil)))))
noncomputable def P2_xi : Row := (cons 56 0 (cons 0 552 (cons 968 0 (cons 0 616 (cons 144 0 nil)))))
/-- The profile of the wavevector `(2, 1)`. -/
noncomputable def P2 : PD := ⟨640, 5, 8, 55470537344, 238153, P2_pr, P2_pi, P2_mr, P2_mi, P2_xr, P2_xi⟩
noncomputable def P3_pr : Row := (cons 0 4185 (cons 12825 0 (cons 0 13665 (cons 5190 0 (cons 0 165 nil)))))
noncomputable def P3_pi : Row := (cons 2055 0 (cons 0 1425 (cons 0 1455 (cons 750 0 (cons 75 0 nil)))))
noncomputable def P3_mr : Row := (cons 0 1170 (cons 8355 0 (cons 0 18480 (cons 16980 0 (cons 0 5685 nil)))))
noncomputable def P3_mi : Row := (cons 1080 0 (cons 0 3600 (cons 615 0 (cons 3465 0 (cons 0 1560 nil)))))
noncomputable def P3_xr : Row := (cons 0 16 (cons 1616 0 (cons 0 3968 (cons 3424 0 (cons 0 1056 nil)))))
noncomputable def P3_xi : Row := (cons 544 0 (cons 0 3248 (cons 4880 0 (cons 0 2656 (cons 480 0 nil)))))
/-- The profile of the wavevector `(3, 1)`. -/
noncomputable def P3 : PD := ⟨1920, 15, 16, 73910159436, 8815, P3_pr, P3_pi, P3_mr, P3_mi, P3_xr, P3_xi⟩
noncomputable def P4_pr : Row := (cons 0 815 (cons 1120 0 (cons 0 400 (cons 170 0 (cons 0 75 nil)))))
noncomputable def P4_pi : Row := (cons 0 1650 (cons 5795 0 (cons 0 6710 (cons 2710 0 (cons 0 145 nil)))))
noncomputable def P4_mr : Row := (cons 0 365 (cons 1200 0 (cons 0 440 (cons 0 730 (cons 335 0 nil)))))
noncomputable def P4_mi : Row := (cons 0 405 (cons 3340 0 (cons 0 8295 (cons 8115 0 (cons 0 2755 nil)))))
noncomputable def P4_xr : Row := (cons 0 344 (cons 1984 0 (cons 0 3032 (cons 1752 0 (cons 0 360 nil)))))
noncomputable def P4_xi : Row := (cons 32 0 (cons 636 0 (cons 0 1996 (cons 2024 0 (cons 0 696 nil)))))
/-- The profile of the wavevector `(4, 1)`. -/
noncomputable def P4 : PD := ⟨640, 5, 4, 73028628890, 1254142, P4_pr, P4_pi, P4_mr, P4_mi, P4_xr, P4_xi⟩
noncomputable def P5_pr : Row := (cons 250 0 (cons 0 5950 (cons 9550 0 (cons 0 3800 (cons 0 50 nil)))))
noncomputable def P5_pi : Row := (cons 0 8025 (cons 27625 0 (cons 0 32350 (cons 14100 0 (cons 0 1350 nil)))))
noncomputable def P5_mr : Row := (cons 0 350 (cons 0 3400 (cons 15850 0 (cons 0 18550 (cons 6450 0 nil)))))
noncomputable def P5_mi : Row := (cons 0 2100 (cons 15100 0 (cons 0 35425 (cons 33775 0 (cons 0 11350 nil)))))
noncomputable def P5_xr : Row := (cons 0 1856 (cons 8864 0 (cons 0 11168 (cons 4352 0 (cons 0 192 nil)))))
noncomputable def P5_xi : Row := (cons 0 608 (cons 7696 0 (cons 0 17968 (cons 16064 0 (cons 0 5184 nil)))))
/-- The profile of the wavevector `(5, 1)`. -/
noncomputable def P5 : PD := ⟨3200, 25, 16, 42249004120, 1814, P5_pr, P5_pi, P5_mr, P5_mi, P5_xr, P5_xi⟩

/-- The other profiles. -/
noncomputable def ps : List PD := [P1, P2, P3, P4, P5]

/-- The mean flow. -/
noncomputable def F : FD := ⟨(cons 93952 0 (cons 0 389120 (cons 518400 0 (cons 0 223232 nil)))), (cons 0 46493 (cons 193439 0 (cons 0 258045 (cons 110933 0 (cons 166 0 nil))))), 302, 67076, 499524⟩

theorem listOk_ps : listOk 5 16 7203 P0 ps = true := by decide +kernel

theorem flowOk : F.ok 1 82 1 80 7203 = true := by decide +kernel

theorem P0_ok : P0.ok = true := by decide +kernel
theorem P1_ok : P1.ok = true := by decide +kernel
theorem P2_ok : P2.ok = true := by decide +kernel
theorem P3_ok : P3.ok = true := by decide +kernel
theorem P4_ok : P4.ok = true := by decide +kernel
theorem P5_ok : P5.ok = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound0 : boundOk 0 b₀ P0 ps 256 7 [18, 20, 30, 45, 67, 57, 14, 5] 256 16 [4, 3, 2, 2, 3, 4, 8, 6, 6, 6, 6, 9, 13, 7, 7, 14, 21, 23, 13, 10, 11, 12, 18, 20, 8, 6, 6, 6, 2] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound1 : boundOk 1 b₁ P0 ps 256 7 [9, 18, 36, 54, 81, 58] 256 16 [1, 2, 3, 3, 4, 8, 12, 18, 11, 9, 9, 13, 19, 21, 12, 13, 19, 21, 23, 14, 15, 6] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound2 : boundOk 2 b₂ P0 ps 256 7 [33, 27, 40, 45, 37, 55, 19] 256 16 [6, 2, 2, 3, 6, 12, 18, 11, 6, 6, 4, 8, 16, 24, 15, 9, 6, 4, 6, 9, 13, 10, 8, 6, 12, 13, 8, 6, 5, 2] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound3 : boundOk 3 b₃ P0 ps 256 7 [4, 8, 16, 32, 64, 72, 60] 1024 16 [1, 2, 4, 8, 16, 32, 36, 30, 24, 36, 54, 81, 90, 56, 47, 70, 78, 87, 72, 60, 67, 73] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound4 : boundOk 4 b₄ P0 ps 256 7 [18, 27, 40, 45, 37, 41, 48] 1024 16 [12, 9, 4, 4, 8, 16, 32, 48, 40, 33, 20, 22, 33, 66, 99, 46, 38, 23, 18, 36, 54, 81, 67, 31, 25, 27, 30, 45, 31, 19, 7] = true := by decide +kernel

end ShearStability.Cert.PipeData.L1005
