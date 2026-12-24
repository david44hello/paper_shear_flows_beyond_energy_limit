-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The data of the pipe with the length `2 π / (5/2)`
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L126

open ShearStability.Tube Row

noncomputable def b₀ : Row := nil
noncomputable def b₁ : Row := (cons 1 0 (cons 6384 0 (cons 0 5521 (cons 3624 0 (cons 0 2070 nil)))))
noncomputable def b₂ : Row := (cons 4353 0 (cons 0 15487 (cons 68352 0 (cons 0 442166 (cons 1373336 0 (cons 0 1984614 (cons 1355850 0 (cons 0 357203 nil))))))))
noncomputable def b₃ : Row := (cons 8 0 (cons 15111 0 (cons 216472 0 (cons 0 625298 (cons 1034226 0 (cons 0 1070139 (cons 616082 0 (cons 0 147803 nil))))))))
noncomputable def b₄ : Row := (cons 9544 0 (cons 525984 0 (cons 0 4160509 (cons 17507343 0 (cons 0 43603687 (cons 60362728 0 (cons 0 42233794 (cons 11631654 0 nil))))))))
noncomputable def P0_pr : Row := (cons 0 396 (cons 632 0 (cons 0 300 (cons 64 0 nil))))
noncomputable def P0_pi : Row := nil
noncomputable def P0_mr : Row := (cons 0 164 (cons 792 0 (cons 0 948 (cons 400 0 (cons 0 80 nil)))))
noncomputable def P0_mi : Row := nil
noncomputable def P0_xr : Row := nil
noncomputable def P0_xi : Row := (cons 25 0 (cons 0 37 (cons 16 0 (cons 0 7 (cons 3 0 nil)))))
/-- The profile of the wavevector `(0, 1)`. -/
noncomputable def P0 : PD := ⟨128, 0, 1, 201162361697, 7800255819, P0_pr, P0_pi, P0_mr, P0_mi, P0_xr, P0_xi⟩

/-- The other profiles. -/
noncomputable def ps : List PD := []

/-- The mean flow. -/
noncomputable def F : FD := ⟨(cons 879104 0 (cons 0 3741184 (cons 5031424 0 (cons 0 2169344 nil)))), (cons 0 395053 (cons 1768472 0 (cons 0 2411666 (cons 1023262 0 (cons 15112 0 (cons 0 128 (cons 1 0 nil))))))), 2534, 6060271, 3030698⟩

theorem listOk_ps : listOk 5 2 81319 P0 ps = true := by decide +kernel

theorem flowOk : F.ok 10 873 1 80 81319 = true := by decide +kernel

theorem P0_ok : P0.ok = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound0 : boundOk 0 b₀ P0 ps 1 0 [1] 1 0 [1] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound1 : boundOk 1 b₁ P0 ps 256 4 [13, 26, 52, 104, 61] 256 16 [6, 12, 24, 48, 96, 70] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound2 : boundOk 2 b₂ P0 ps 256 7 [33, 36, 40, 45, 50, 52] 256 16 [4, 3, 3, 4, 8, 12, 13, 10, 8, 6, 9, 13, 19, 21, 12, 9, 6, 9, 13, 19, 15, 12, 13, 11, 4] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound3 : boundOk 3 b₃ P0 ps 256 7 [4, 8, 16, 32, 64, 128, 4] 1024 16 [2, 4, 8, 16, 32, 36, 40, 60, 67, 100, 84, 94, 141, 118, 93, 96, 33] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bound4 : boundOk 4 b₄ P0 ps 256 7 [18, 27, 40, 45, 37, 41, 48] 256 16 [4, 2, 1, 1, 2, 4, 8, 12, 9, 6, 6, 6, 12, 18, 11, 9, 6, 4, 8, 12, 18, 20, 6, 4, 4, 4, 8, 12, 18, 8, 3, 3, 3, 4] = true := by decide +kernel

end ShearStability.Cert.PipeData.L126
