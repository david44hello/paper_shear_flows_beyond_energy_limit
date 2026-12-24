-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The data of the pipe with the length `2 π / (1)`
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L314

open ShearStability.Tube Row

noncomputable def b₀ : Row := (cons 517 0 (cons 20241 0 (cons 0 219742 (cons 1024824 0 (cons 0 2359183 (cons 2867746 0 (cons 0 1779354 (cons 444980 0 nil))))))))
noncomputable def b₁ : Row := (cons 16 0 (cons 24785 0 (cons 0 57982 (cons 0 203035 (cons 1138917 0 (cons 0 1883256 (cons 1345750 0 (cons 0 359645 nil))))))))
noncomputable def b₂ : Row := (cons 12076 0 (cons 0 113221 (cons 339594 0 (cons 595211 0 (cons 0 4492149 (cons 8040153 0 (cons 0 6068500 (cons 1692419 0 nil))))))))
noncomputable def b₃ : Row := (cons 4 0 (cons 19279 0 (cons 171631 0 (cons 0 591825 (cons 541361 0 (cons 218480 0 (cons 0 554244 (cons 212199 0 nil))))))))
noncomputable def b₄ : Row := (cons 5923 0 (cons 308348 0 (cons 0 2715791 (cons 11204196 0 (cons 0 25380717 (cons 31522588 0 (cons 0 19961188 (cons 5033549 0 nil))))))))
noncomputable def P0_pr : Row := (cons 0 238 (cons 384 0 (cons 0 186 (cons 40 0 nil))))
noncomputable def P0_pi : Row := nil
noncomputable def P0_mr : Row := (cons 0 98 (cons 476 0 (cons 0 576 (cons 248 0 (cons 0 50 nil)))))
noncomputable def P0_mi : Row := nil
noncomputable def P0_xr : Row := nil
noncomputable def P0_xi : Row := (cons 15 0 (cons 0 22 (cons 9 0 (cons 0 4 (cons 2 0 nil)))))
/-- The profile of the wavevector `(0, 1)`. -/
noncomputable def P0 : PD := ⟨128, 0, 1, 71399357372, 696544387, P0_pr, P0_pi, P0_mr, P0_mi, P0_xr, P0_xi⟩
noncomputable def P1_pr : Row := (cons 56 0 (cons 245 0 (cons 0 514 (cons 211 0 (cons 2 0 nil)))))
noncomputable def P1_pi : Row := (cons 419 0 (cons 0 1192 (cons 1217 0 (cons 0 465 (cons 21 0 nil)))))
noncomputable def P1_mr : Row := (cons 57 0 (cons 0 53 (cons 0 509 (cons 807 0 (cons 0 302 nil)))))
noncomputable def P1_mi : Row := (cons 128 0 (cons 0 819 (cons 1659 0 (cons 0 1442 (cons 474 0 nil)))))
noncomputable def P1_xr : Row := (cons 59 0 (cons 0 283 (cons 365 0 (cons 0 153 (cons 12 0 nil)))))
noncomputable def P1_xi : Row := (cons 19 0 (cons 0 258 (cons 542 0 (cons 0 429 (cons 126 0 nil)))))
/-- The profile of the wavevector `(1, 1)`. -/
noncomputable def P1 : PD := ⟨128, 1, 1, 128380261529, 2504855891, P1_pr, P1_pi, P1_mr, P1_mi, P1_xr, P1_xi⟩
noncomputable def P2_pr : Row := (cons 0 144 (cons 448 0 (cons 0 518 (cons 268 0 (cons 0 54 nil)))))
noncomputable def P2_pi : Row := (cons 0 268 (cons 1074 0 (cons 0 1384 (cons 660 0 (cons 0 82 nil)))))
noncomputable def P2_mr : Row := (cons 0 38 (cons 112 0 (cons 0 126 (cons 68 0 (cons 0 16 nil)))))
noncomputable def P2_mi : Row := (cons 0 68 (cons 598 0 (cons 0 1544 (cons 1524 0 (cons 0 510 nil)))))
noncomputable def P2_xr : Row := (cons 0 88 (cons 546 0 (cons 0 934 (cons 638 0 (cons 0 162 nil)))))
noncomputable def P2_xi : Row := (cons 31 0 (cons 67 0 (cons 0 482 (cons 630 0 (cons 0 246 nil)))))
/-- The profile of the wavevector `(2, 1)`. -/
noncomputable def P2 : PD := ⟨256, 2, 1, 8583491222, 41868603, P2_pr, P2_pi, P2_mr, P2_mi, P2_xr, P2_xi⟩

/-- The other profiles. -/
noncomputable def ps : List PD := [P1, P2]

/-- The mean flow. -/
noncomputable def F : FD := ⟨(cons 258304 0 (cons 0 1073664 (cons 1434368 0 (cons 0 619008 nil)))), (cons 0 125439 (cons 528260 0 (cons 0 708387 (cons 304300 0 (cons 1269 0 (cons 0 3 nil)))))), 818, 510405, 4566394⟩

theorem listOk_ps : listOk 1 1 20459 P0 ps = true := by decide +kernel

theorem flowOk : F.ok 10 827 1 80 20459 = true := by decide +kernel

theorem P0_ok : P0.ok = true := by decide +kernel
theorem P1_ok : P1.ok = true := by decide +kernel
theorem P2_ok : P2.ok = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound0 : boundOk 0 b₀ P0 ps 256 7 [18, 20, 30, 45, 67, 57, 14, 5] 256 16 [4, 3, 2, 1, 2, 4, 6, 9, 13, 14, 11, 6, 6, 12, 18, 27, 16, 13, 10, 11, 16, 18, 13, 6, 6, 4, 5] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound1 : boundOk 1 b₁ P0 ps 256 7 [9, 18, 36, 54, 60, 79] 256 16 [1, 2, 2, 3, 4, 8, 12, 13, 7, 7, 10, 15, 22, 18, 11, 9, 13, 19, 21, 12, 9, 9, 13, 12, 4] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound2 : boundOk 2 b₂ P0 ps 256 7 [33, 27, 40, 45, 37, 41, 33] 256 16 [6, 3, 3, 6, 12, 18, 11, 6, 6, 4, 8, 16, 24, 15, 9, 6, 4, 6, 9, 13, 10, 8, 6, 9, 9, 13, 6, 5, 5] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound3 : boundOk 3 b₃ P0 ps 256 7 [4, 8, 16, 32, 64, 96, 36] 1024 16 [1, 2, 4, 8, 16, 32, 36, 30, 33, 49, 73, 109, 68, 57, 63, 94, 105, 65, 72, 80, 27] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound4 : boundOk 4 b₄ P0 ps 256 7 [18, 27, 40, 45, 37, 41, 48] 1024 16 [12, 9, 4, 3, 6, 12, 24, 48, 40, 33, 27, 16, 32, 48, 72, 81, 37, 30, 18, 27, 40, 80, 67, 42, 26, 21, 31, 34, 51, 21, 13, 14, 5] = true := by decide +kernel

end ShearStability.Cert.PipeData.L314
