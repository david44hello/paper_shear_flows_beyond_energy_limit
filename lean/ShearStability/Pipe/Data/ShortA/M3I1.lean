-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 3, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m3i1 : Form :=
  .cons 0 0 (cons 0 3025793 (cons 0 0 (cons 11732775 0 (cons 0 0 (cons 0 12729418 (cons 0 0 (cons 4149519 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 66339711 0 (cons 0 0 (cons 0 222047003 (cons 0 0 (cons 314096814 0 (cons 0 0 (cons 0 153465248 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 87401857 0 (cons 0 0 (cons 0 365135001 (cons 0 0 (cons 448016223 0 (cons 0 0 (cons 0 170224997 nil)))))))) <|
  .cons 0 4 (cons 0 4237876 (cons 0 0 (cons 13147388 0 (cons 0 0 (cons 0 16185610 (cons 0 0 (cons 7044518 0 nil))))))) <|
  .cons 0 5 (cons 490920 0 (cons 0 0 (cons 0 2502370 (cons 0 0 (cons 2048815 0 (cons 0 0 (cons 0 13309 nil))))))) <|
  .cons 1 1 (cons 0 3025793 (cons 0 0 (cons 11732775 0 (cons 0 0 (cons 0 12729418 (cons 0 0 (cons 4149519 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 87401857 (cons 0 0 (cons 365135001 0 (cons 0 0 (cons 0 448016223 (cons 0 0 (cons 170224997 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 66339711 0 (cons 0 0 (cons 0 222047003 (cons 0 0 (cons 314096814 0 (cons 0 0 (cons 0 153465248 nil)))))))) <|
  .cons 1 4 (cons 0 490920 (cons 0 0 (cons 2502370 0 (cons 0 0 (cons 0 2048815 (cons 0 0 (cons 13309 0 nil))))))) <|
  .cons 1 5 (cons 0 4237876 (cons 0 0 (cons 13147388 0 (cons 0 0 (cons 0 16185610 (cons 0 0 (cons 7044518 0 nil))))))) <|
  .cons 2 2 (cons 0 5944939 (cons 0 0 (cons 0 382148709 (cons 0 0 (cons 1239372818 0 (cons 0 0 (cons 0 702901867 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 36825135 0 (cons 0 0 (cons 0 99696025 (cons 0 0 (cons 50796768 0 (cons 0 0 (cons 7349102 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 12383552 0 (cons 0 0 (cons 0 67686043 (cons 0 0 (cons 105243713 0 (cons 0 0 (cons 0 49240919 nil)))))))) <|
  .cons 3 3 (cons 0 5944939 (cons 0 0 (cons 0 382148709 (cons 0 0 (cons 1239372818 0 (cons 0 0 (cons 0 702901867 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 12383552 (cons 0 0 (cons 67686043 0 (cons 0 0 (cons 0 105243713 (cons 0 0 (cons 49240919 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 36825135 0 (cons 0 0 (cons 0 99696025 (cons 0 0 (cons 50796768 0 (cons 0 0 (cons 7349102 0 nil)))))))) <|
  .cons 4 4 (cons 0 2986191 (cons 0 0 (cons 3946219 0 (cons 0 0 (cons 3916751 0 (cons 0 0 (cons 0 3170176 nil))))))) <|
  .cons 5 5 (cons 0 2986191 (cons 0 0 (cons 3946219 0 (cons 0 0 (cons 3916751 0 (cons 0 0 (cons 0 3170176 nil))))))) <|
  .nil

noncomputable def m3i1_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m3i1_x : Row := (cons 70789824 0 nil)
noncomputable def m3i1_p : Row := (cons 1106091 0 nil)

theorem m3i1_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m3i1_t m3i1_x m3i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m3i1_1 : checkHigh 20480 8 3 32 (cst 448 0) 256 14 [33, 27, 22, 24, 20, 16, 18, 15, 12, 9, 9, 9, 9, 9, 9, 8, 7] m3i1_t m3i1_x m3i1_p m3i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m3i1_2 : checkHigh 20480 8 3 80 (cst 5824 0) 256 14 [24, 27, 40, 45, 27, 22, 18, 15, 12, 9, 6, 6, 5] m3i1_t m3i1_x m3i1_p m3i1 = true := by decide +kernel

theorem m3i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((3 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m3i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m3i1_1 m3i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
