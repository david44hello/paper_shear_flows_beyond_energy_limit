-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The data of the pipe with the length `2 π / (5/8)`
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L503

open ShearStability.Tube Row

noncomputable def b₀ : Row := (cons 478 0 (cons 19793 0 (cons 0 219946 (cons 1016234 0 (cons 0 2315398 (cons 2792470 0 (cons 0 1722255 (cons 428653 0 nil))))))))
noncomputable def b₁ : Row := (cons 29 0 (cons 20263 0 (cons 0 34139 (cons 0 220748 (cons 955333 0 (cons 0 1423468 (cons 943482 0 (cons 0 236461 nil))))))))
noncomputable def b₂ : Row := (cons 9251 0 (cons 0 91057 (cons 331247 0 (cons 35694 0 (cons 0 2302181 (cons 4605515 0 (cons 0 3606771 (cons 1022613 0 nil))))))))
noncomputable def b₃ : Row := (cons 3 0 (cons 14599 0 (cons 116442 0 (cons 0 384775 (cons 223989 0 (cons 443621 0 (cons 0 616253 (cons 213140 0 nil))))))))
noncomputable def b₄ : Row := (cons 4058 0 (cons 214600 0 (cons 0 1929720 (cons 7914754 0 (cons 0 17570818 (cons 21310234 0 (cons 0 13187046 (cons 3254706 0 nil))))))))
noncomputable def P0_pr : Row := (cons 0 188 (cons 300 0 (cons 0 144 (cons 32 0 nil))))
noncomputable def P0_pi : Row := nil
noncomputable def P0_mr : Row := (cons 0 78 (cons 376 0 (cons 0 450 (cons 192 0 (cons 0 40 nil)))))
noncomputable def P0_mi : Row := nil
noncomputable def P0_xr : Row := nil
noncomputable def P0_xi : Row := (cons 12 0 (cons 0 18 (cons 8 0 (cons 0 3 (cons 1 0 nil)))))
/-- The profile of the wavevector `(0, 1)`. -/
noncomputable def P0 : PD := ⟨128, 0, 1, 45630379142, 252112963, P0_pr, P0_pi, P0_mr, P0_mi, P0_xr, P0_xi⟩
noncomputable def P1_pr : Row := (cons 435 0 (cons 0 1945 (cons 2430 0 (cons 0 925 (cons 5 0 nil)))))
noncomputable def P1_pi : Row := (cons 0 1260 (cons 2285 0 (cons 0 1435 (cons 430 0 (cons 0 20 nil)))))
noncomputable def P1_mr : Row := (cons 65 0 (cons 0 930 (cons 2960 0 (cons 0 3230 (cons 1135 0 nil)))))
noncomputable def P1_mi : Row := (cons 0 500 (cons 2460 0 (cons 0 3220 (cons 1685 0 (cons 0 425 nil)))))
noncomputable def P1_xr : Row := (cons 0 96 (cons 136 0 (cons 48 0 (cons 0 136 (cons 48 0 nil)))))
noncomputable def P1_xi : Row := (cons 0 96 (cons 664 0 (cons 0 1096 (cons 720 0 (cons 0 192 nil)))))
/-- The profile of the wavevector `(1, 1)`. -/
noncomputable def P1 : PD := ⟨640, 5, 8, 72279003124, 499187, P1_pr, P1_pi, P1_mr, P1_mi, P1_xr, P1_xi⟩
noncomputable def P2_pr : Row := (cons 340 0 (cons 0 2765 (cons 4010 0 (cons 0 1610 (cons 25 0 nil)))))
noncomputable def P2_pi : Row := (cons 0 2030 (cons 6000 0 (cons 0 6365 (cons 2580 0 (cons 0 185 nil)))))
noncomputable def P2_mr : Row := (cons 0 70 (cons 0 1090 (cons 5020 0 (cons 0 5965 (cons 2105 0 nil)))))
noncomputable def P2_mi : Row := (cons 0 605 (cons 3805 0 (cons 0 7800 (cons 6875 0 (cons 0 2275 nil)))))
noncomputable def P2_xr : Row := (cons 0 328 (cons 1396 0 (cons 0 1484 (cons 296 0 (cons 120 0 nil)))))
noncomputable def P2_xi : Row := (cons 0 204 (cons 1920 0 (cons 0 3868 (cons 3040 0 (cons 0 888 nil)))))
/-- The profile of the wavevector `(2, 1)`. -/
noncomputable def P2 : PD := ⟨640, 5, 4, 91381102682, 2524455, P2_pr, P2_pi, P2_mr, P2_mi, P2_xr, P2_xi⟩
noncomputable def P3_pr : Row := (cons 0 1785 (cons 6360 0 (cons 0 7740 (cons 3660 0 (cons 0 495 nil)))))
noncomputable def P3_pi : Row := (cons 0 600 (cons 3015 0 (cons 0 4110 (cons 1815 0 (cons 0 120 nil)))))
noncomputable def P3_mr : Row := (cons 0 465 (cons 3060 0 (cons 0 7080 (cons 6720 0 (cons 0 2235 nil)))))
noncomputable def P3_mi : Row := (cons 0 120 (cons 2085 0 (cons 0 6270 (cons 6525 0 (cons 0 2220 nil)))))
noncomputable def P3_xr : Row := (cons 0 272 (cons 2624 0 (cons 0 5760 (cons 4992 0 (cons 0 1584 nil)))))
noncomputable def P3_xi : Row := (cons 472 0 (cons 0 1864 (cons 1672 0 (cons 104 0 (cons 0 384 nil)))))
/-- The profile of the wavevector `(3, 1)`. -/
noncomputable def P3 : PD := ⟨1920, 15, 8, 5839973903, 4482, P3_pr, P3_pi, P3_mr, P3_mi, P3_xr, P3_xi⟩

/-- The other profiles. -/
noncomputable def ps : List PD := [P1, P2, P3]

/-- The mean flow. -/
noncomputable def F : FD := ⟨(cons 151040 0 (cons 0 627456 (cons 838912 0 (cons 0 362496 nil)))), (cons 0 74250 (cons 310787 0 (cons 0 416424 (cons 179450 0 (cons 438 0 (cons 0 1 nil)))))), 488, 173463, 4841256⟩

theorem listOk_ps : listOk 5 8 11587 P0 ps = true := by decide +kernel

theorem flowOk : F.ok 10 823 1 80 11587 = true := by decide +kernel

theorem P0_ok : P0.ok = true := by decide +kernel
theorem P1_ok : P1.ok = true := by decide +kernel
theorem P2_ok : P2.ok = true := by decide +kernel
theorem P3_ok : P3.ok = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound0 : boundOk 0 b₀ P0 ps 256 7 [18, 20, 30, 45, 67, 57, 14, 5] 256 16 [4, 3, 2, 2, 3, 6, 6, 6, 6, 6, 9, 13, 7, 7, 10, 15, 22, 24, 15, 12, 13, 19, 15, 9, 6, 6, 5, 5] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound1 : boundOk 1 b₁ P0 ps 256 7 [9, 18, 36, 40, 60, 69, 24] 256 16 [1, 2, 2, 2, 3, 4, 8, 12, 18, 11, 6, 9, 13, 19, 21, 12, 13, 14, 15, 22, 13, 14, 16, 6] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound2 : boundOk 2 b₂ P0 ps 256 7 [33, 27, 40, 45, 37, 55, 19] 256 16 [6, 2, 2, 4, 8, 12, 13, 10, 8, 6, 3, 6, 12, 18, 20, 12, 9, 6, 6, 9, 13, 14, 8, 9, 9, 13, 6, 6, 6] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound3 : boundOk 3 b₃ P0 ps 256 7 [4, 8, 16, 32, 64, 72, 60] 1024 16 [1, 2, 4, 8, 16, 32, 36, 30, 24, 36, 54, 81, 90, 56, 47, 70, 78, 87, 72, 60, 67, 73] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound4 : boundOk 4 b₄ P0 ps 256 7 [18, 27, 40, 45, 37, 41, 48] 1024 16 [12, 9, 4, 4, 8, 16, 32, 48, 40, 33, 20, 22, 33, 66, 99, 46, 38, 23, 18, 36, 54, 81, 67, 31, 25, 27, 30, 45, 31, 19, 7] = true := by decide +kernel

end ShearStability.Cert.PipeData.L503
