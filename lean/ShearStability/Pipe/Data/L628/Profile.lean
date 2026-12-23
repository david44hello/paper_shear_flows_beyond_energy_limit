-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The data of the pipe with the length `2 π / (1/2)`
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def b₀ : Row := (cons 992 0 (cons 40888 0 (cons 0 438830 (cons 1966164 0 (cons 0 4383588 (cons 5201776 0 (cons 0 3168183 (cons 780827 0 nil))))))))
noncomputable def b₁ : Row := (cons 59 0 (cons 38266 0 (cons 0 64357 (cons 0 353658 (cons 1462738 0 (cons 0 2047036 (cons 1264697 0 (cons 0 293454 nil))))))))
noncomputable def b₂ : Row := (cons 15885 0 (cons 0 163368 (cons 666724 0 (cons 0 409732 (cons 0 2911199 (cons 6749674 0 (cons 0 5562555 (cons 1621865 0 nil))))))))
noncomputable def b₃ : Row := (cons 4 0 (cons 24700 0 (cons 183420 0 (cons 0 591314 (cons 240735 0 (cons 931766 0 (cons 0 1166406 (cons 394476 0 nil))))))))
noncomputable def b₄ : Row := (cons 6644 0 (cons 351028 0 (cons 0 3163863 (cons 12965074 0 (cons 0 28711343 (cons 34722942 0 (cons 0 21427730 (cons 5274633 0 nil))))))))
noncomputable def P0_pr : Row := (cons 121 0 (cons 0 194 (cons 93 0 (cons 0 20 nil))))
noncomputable def P0_pi : Row := nil
noncomputable def P0_mr : Row := (cons 50 0 (cons 0 242 (cons 291 0 (cons 0 124 (cons 25 0 nil)))))
noncomputable def P0_mi : Row := nil
noncomputable def P0_xr : Row := nil
noncomputable def P0_xi : Row := (cons 0 8 (cons 12 0 (cons 0 5 (cons 2 0 (cons 0 1 nil)))))
/-- The profile of the wavevector `(0, 1)`. -/
noncomputable def P0 : PD := ⟨64, 0, 1, 74680661256, 1645490645, P0_pr, P0_pi, P0_mr, P0_mi, P0_xr, P0_xi⟩
noncomputable def P1_pr : Row := (cons 48 0 (cons 0 296 (cons 405 0 (cons 0 158 (cons 1 0 nil)))))
noncomputable def P1_pi : Row := (cons 0 289 (cons 526 0 (cons 0 330 (cons 95 0 (cons 0 2 nil)))))
noncomputable def P1_mr : Row := (cons 0 1 (cons 0 106 (cons 455 0 (cons 0 544 (cons 196 0 nil)))))
noncomputable def P1_mi : Row := (cons 0 115 (cons 573 0 (cons 0 761 (cons 406 0 (cons 0 103 nil)))))
noncomputable def P1_xr : Row := (cons 0 20 (cons 44 0 (cons 0 24 (cons 0 12 (cons 12 0 nil)))))
noncomputable def P1_xi : Row := (cons 0 10 (cons 112 0 (cons 0 204 (cons 126 0 (cons 0 24 nil)))))
/-- The profile of the wavevector `(1, 1)`. -/
noncomputable def P1 : PD := ⟨128, 1, 2, 94769026669, 261013937, P1_pr, P1_pi, P1_mr, P1_mi, P1_xr, P1_xi⟩
noncomputable def P2_pr : Row := (cons 59 0 (cons 242 0 (cons 0 515 (cons 212 0 (cons 2 0 nil)))))
noncomputable def P2_pi : Row := (cons 423 0 (cons 0 1203 (cons 1228 0 (cons 0 469 (cons 21 0 nil)))))
noncomputable def P2_mr : Row := (cons 58 0 (cons 0 57 (cons 0 507 (cons 809 0 (cons 0 303 nil)))))
noncomputable def P2_mi : Row := (cons 129 0 (cons 0 826 (cons 1674 0 (cons 0 1456 (cons 479 0 nil)))))
noncomputable def P2_xr : Row := (cons 61 0 (cons 0 288 (cons 367 0 (cons 0 152 (cons 12 0 nil)))))
noncomputable def P2_xi : Row := (cons 20 0 (cons 0 261 (cons 544 0 (cons 0 429 (cons 126 0 nil)))))
/-- The profile of the wavevector `(2, 1)`. -/
noncomputable def P2 : PD := ⟨128, 1, 1, 131355580949, 1447124168, P2_pr, P2_pi, P2_mr, P2_mi, P2_xr, P2_xi⟩
noncomputable def P3_pr : Row := (cons 0 1014 (cons 2769 0 (cons 0 2862 (cons 1278 0 (cons 0 171 nil)))))
noncomputable def P3_pi : Row := (cons 0 1008 (cons 4128 0 (cons 0 5163 (cons 2199 0 (cons 0 156 nil)))))
noncomputable def P3_mr : Row := (cons 0 327 (cons 1557 0 (cons 0 2553 (cons 1938 0 (cons 0 615 nil)))))
noncomputable def P3_mi : Row := (cons 0 210 (cons 2271 0 (cons 0 6342 (cons 6486 0 (cons 0 2205 nil)))))
noncomputable def P3_xr : Row := (cons 0 314 (cons 2134 0 (cons 0 3756 (cons 2620 0 (cons 0 684 nil)))))
noncomputable def P3_xi : Row := (cons 170 0 (cons 0 200 (cons 0 796 (cons 1450 0 (cons 0 624 nil)))))
/-- The profile of the wavevector `(3, 1)`. -/
noncomputable def P3 : PD := ⟨384, 3, 2, 101035211130, 30919149, P3_pr, P3_pi, P3_mr, P3_mi, P3_xr, P3_xi⟩
noncomputable def P4_pr : Row := (cons 14 0 (cons 0 178 (cons 286 0 (cons 0 116 (cons 0 6 nil)))))
noncomputable def P4_pi : Row := (cons 0 340 (cons 1284 0 (cons 0 1616 (cons 780 0 (cons 0 108 nil)))))
noncomputable def P4_mr : Row := (cons 2 0 (cons 0 232 (cons 754 0 (cons 0 798 (cons 274 0 nil)))))
noncomputable def P4_mi : Row := (cons 0 86 (cons 634 0 (cons 0 1548 (cons 1498 0 (cons 0 498 nil)))))
noncomputable def P4_xr : Row := (cons 0 102 (cons 487 0 (cons 0 625 (cons 258 0 (cons 0 18 nil)))))
noncomputable def P4_xi : Row := (cons 0 23 (cons 378 0 (cons 0 985 (cons 954 0 (cons 0 324 nil)))))
/-- The profile of the wavevector `(4, 1)`. -/
noncomputable def P4 : PD := ⟨256, 2, 1, 10575849777, 29128127, P4_pr, P4_pi, P4_mr, P4_mi, P4_xr, P4_xi⟩

/-- The other profiles. -/
noncomputable def ps : List PD := [P1, P2, P3, P4]

/-- The mean flow. -/
noncomputable def F : FD := ⟨(cons 149248 0 (cons 0 619008 (cons 825344 0 (cons 0 355584 nil)))), (cons 0 73394 (cons 306656 0 (cons 0 409740 (cons 176058 0 (cons 421 0 (cons 0 1 nil)))))), 479, 169808, 2424571⟩

theorem listOk_ps : listOk 1 2 11552 P0 ps = true := by decide +kernel

theorem flowOk : F.ok 5 411 1 80 11552 = true := by decide +kernel

theorem P0_ok : P0.ok = true := by decide +kernel
theorem P1_ok : P1.ok = true := by decide +kernel
theorem P2_ok : P2.ok = true := by decide +kernel
theorem P3_ok : P3.ok = true := by decide +kernel
theorem P4_ok : P4.ok = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound0 : boundOk 0 b₀ P0 ps 256 7 [18, 20, 30, 45, 67, 57, 14, 5] 256 16 [4, 3, 1, 1, 2, 3, 6, 9, 6, 6, 6, 6, 9, 9, 6, 6, 9, 13, 19, 21, 17, 9, 9, 13, 19, 15, 8, 6, 6, 4, 5] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound1 : boundOk 1 b₁ P0 ps 256 7 [13, 26, 52, 58, 80, 27] 256 16 [2, 3, 2, 3, 4, 8, 12, 18, 11, 9, 6, 12, 18, 27, 16, 13, 14, 15, 22, 16, 13, 12] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound2 : boundOk 2 b₂ P0 ps 256 7 [33, 27, 40, 45, 37, 41, 33] 256 16 [6, 2, 2, 3, 6, 12, 13, 10, 8, 6, 4, 6, 9, 18, 20, 12, 9, 6, 4, 6, 9, 13, 10, 8, 6, 12, 13, 9, 5, 4, 5] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound3 : boundOk 3 b₃ P0 ps 256 7 [4, 8, 16, 32, 64, 72, 60] 1024 16 [1, 2, 4, 8, 16, 32, 36, 30, 24, 36, 54, 81, 90, 56, 47, 70, 78, 87, 54, 60, 67, 68, 23] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound4 : boundOk 4 b₄ P0 ps 256 7 [18, 27, 40, 45, 37, 41, 48] 1024 16 [12, 9, 4, 4, 8, 16, 32, 48, 40, 33, 20, 22, 44, 66, 99, 46, 38, 23, 25, 50, 75, 84, 39, 32, 20, 30, 45, 33, 20, 7] = true := by decide +kernel

end ShearStability.Cert.PipeData.L628
