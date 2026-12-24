-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# A wavevector with a weight, C0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L126

open ShearStability.Tube Row

noncomputable def C0 : Form :=
  .cons 0 0 (cons 18732473117 0 (cons 0 0 (cons 0 13145173761 (cons 0 0 (cons 0 3128814426 nil))))) <|
  .cons 0 3 (cons 0 264941480 (cons 0 0 (cons 357621220 0 (cons 0 0 (cons 0 82358398 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 5697794940 0 (cons 0 0 (cons 0 22666401369 (cons 0 0 (cons 15595236485 0 nil)))))) <|
  .cons 0 6 (cons 284500376 0 (cons 0 0 (cons 0 184259330 (cons 0 0 (cons 0 78048547 nil))))) <|
  .cons 0 8 (cons 218886239 0 (cons 0 0 (cons 272723689 0 (cons 0 0 (cons 0 465899733 nil))))) <|
  .cons 1 1 (cons 18732473117 0 (cons 0 0 (cons 0 13145173761 (cons 0 0 (cons 0 3128814426 nil))))) <|
  .cons 1 2 (cons 264941480 0 (cons 0 0 (cons 0 357621220 (cons 0 0 (cons 82358398 0 nil))))) <|
  .cons 1 5 (cons 0 0 (cons 5697794940 0 (cons 0 0 (cons 0 22666401369 (cons 0 0 (cons 15595236485 0 nil)))))) <|
  .cons 1 7 (cons 284500376 0 (cons 0 0 (cons 0 184259330 (cons 0 0 (cons 0 78048547 nil))))) <|
  .cons 1 9 (cons 218886239 0 (cons 0 0 (cons 272723689 0 (cons 0 0 (cons 0 465899733 nil))))) <|
  .cons 2 2 (cons 0 43585219 (cons 0 0 (cons 0 15392974 (cons 0 0 (cons 180078821 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 33423325 0 (cons 0 0 (cons 0 125242395 (cons 0 0 (cons 95657186 0 nil)))))) <|
  .cons 2 7 (cons 2058990 0 (cons 0 0 (cons 12086861 0 (cons 0 0 (cons 0 17069277 nil))))) <|
  .cons 2 9 (cons 0 202811 (cons 0 0 (cons 6771642 0 (cons 0 0 (cons 0 7378368 nil))))) <|
  .cons 3 3 (cons 0 43585219 (cons 0 0 (cons 0 15392974 (cons 0 0 (cons 180078821 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 33423325 (cons 0 0 (cons 125242395 0 (cons 0 0 (cons 0 95657186 nil)))))) <|
  .cons 3 6 (cons 0 2058990 (cons 0 0 (cons 0 12086861 (cons 0 0 (cons 17069277 0 nil))))) <|
  .cons 3 8 (cons 202811 0 (cons 0 0 (cons 0 6771642 (cons 0 0 (cons 7378368 0 nil))))) <|
  .cons 4 4 (cons 0 307220965 (cons 0 0 (cons 1238462188 0 (cons 0 0 (cons 0 585201123 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 160975695 0 (cons 0 0 (cons 0 450941327 (cons 0 0 (cons 275805651 0 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 3318374 0 (cons 0 0 (cons 5138212 0 (cons 0 0 (cons 0 24135776 nil)))))) <|
  .cons 5 5 (cons 0 307220965 (cons 0 0 (cons 1238462188 0 (cons 0 0 (cons 0 585201123 nil))))) <|
  .cons 5 7 (cons 0 0 (cons 160975695 0 (cons 0 0 (cons 0 450941327 (cons 0 0 (cons 275805651 0 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 3318374 0 (cons 0 0 (cons 5138212 0 (cons 0 0 (cons 0 24135776 nil)))))) <|
  .cons 6 6 (cons 13480318 0 (cons 0 0 (cons 4254356 0 (cons 0 0 (cons 0 3301273 nil))))) <|
  .cons 6 8 (cons 0 4706836 (cons 0 0 (cons 6921202 0 (cons 0 0 (cons 0 5134026 nil))))) <|
  .cons 7 7 (cons 13480318 0 (cons 0 0 (cons 4254356 0 (cons 0 0 (cons 0 3301273 nil))))) <|
  .cons 7 9 (cons 0 4706836 (cons 0 0 (cons 6921202 0 (cons 0 0 (cons 0 5134026 nil))))) <|
  .cons 8 8 (cons 1525707 0 (cons 0 0 (cons 1711533 0 (cons 0 0 (cons 0 1237212 nil))))) <|
  .cons 9 9 (cons 1525707 0 (cons 0 0 (cons 1711533 0 (cons 0 0 (cons 0 1237212 nil))))) <|
  .nil

noncomputable def C0_t : Row := nil
noncomputable def C0_x : Row := nil
noncomputable def C0_p : Row := nil
noncomputable def C0_z : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 25 0 (cons 0 0 (cons 0 37 (cons 0 0 (cons 16 0 (cons 0 0 (cons 0 7 (cons 0 0 (cons 3 0 nil))))))))))), (cons 0 164 (cons 0 0 (cons 792 0 (cons 0 0 (cons 0 948 (cons 0 0 (cons 400 0 (cons 0 0 (cons 0 80 nil))))))))), nil, (cons 0 0 (cons 82 0 (cons 0 0 (cons 0 594 (cons 0 0 (cons 790 0 (cons 0 0 (cons 0 350 (cons 0 0 (cons 72 0 nil)))))))))), nil⟩
noncomputable def C0_l : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 37 0 (cons 0 0 (cons 0 48 (cons 0 0 (cons 42 0 (cons 0 0 (cons 0 30 nil))))))))), (cons 0 396 (cons 0 0 (cons 1896 0 (cons 0 0 (cons 0 1800 (cons 0 0 (cons 640 0 nil))))))), nil, (cons 0 0 (cons 198 0 (cons 0 0 (cons 0 1422 (cons 0 0 (cons 1500 0 (cons 0 0 (cons 0 560 nil)))))))), nil⟩

theorem C0_n : numsOk 1073741824 1 1 1 (1) nil nil nil C0_t C0_x C0_p = true := by decide +kernel

theorem C0_zok : PD.sixOk 1 64 P0.D P0.zRow C0_z = true := by decide +kernel

theorem C0_lok : PD.sixOk 1 8 (P0.D * 1 * P0.d ^ 2) (P0.lRow 1 1 0) C0_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C0_1 : checkTen 1073741824 1 0 1048576 (cst 0 0) 512 19 [1, 1, 8, 8, 4, 4, 32, 32, 64, 64] [90, 75, 63, 52, 43, 48, 40, 33, 20, 16, 18, 14] C0_t C0_x C0_p C0_z C0_l C0 = true := by decide +kernel

theorem C0_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P0.a (zU P0.gx) (zV P0.gm) (zP P0.gp P0.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P0.a P0.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P0.a P0.gm P0.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P0.a P0.gp P0.gm P0.gx) :=
  PD.modePosW_of_ok (P := P0) (vn := 1) (vd := 1) (k := 0) (M := 64) (M' := 8) P0_ok (pipeNums_of_ok C0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C0_zok C0_lok C0_1 (by change 0 = 0 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 1048576 * 64 * 8 * 1 = 1073741824 * 1 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L126
