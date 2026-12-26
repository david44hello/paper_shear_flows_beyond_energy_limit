-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 18
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n54 : Form :=
  .cons 0 0 (cons 3740320 0 (cons 0 0 (cons 12192356 0 (cons 0 0 (cons 0 15711463 (cons 0 0 (cons 6783697 0 nil))))))) <|
  .cons 0 2 (cons 80290744 0 (cons 0 0 (cons 634291724 0 (cons 0 0 (cons 88893016 0 (cons 0 0 (cons 0 225787423 nil))))))) <|
  .cons 0 3 (cons 292968253 0 (cons 0 0 (cons 0 1783699197 (cons 0 0 (cons 2502113943 0 (cons 0 0 (cons 0 1025618172 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 4850335 (cons 0 0 (cons 0 704871 (cons 0 0 (cons 6710909 0 (cons 0 0 (cons 0 4783708 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1063772 0 (cons 0 0 (cons 0 6611267 (cons 0 0 (cons 8121647 0 (cons 0 0 (cons 0 2607768 nil)))))))) <|
  .cons 1 1 (cons 3740320 0 (cons 0 0 (cons 12192356 0 (cons 0 0 (cons 0 15711463 (cons 0 0 (cons 6783697 0 nil))))))) <|
  .cons 1 2 (cons 0 292968253 (cons 0 0 (cons 1783699197 0 (cons 0 0 (cons 0 2502113943 (cons 0 0 (cons 1025618172 0 nil))))))) <|
  .cons 1 3 (cons 80290744 0 (cons 0 0 (cons 634291724 0 (cons 0 0 (cons 88893016 0 (cons 0 0 (cons 0 225787423 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1063772 (cons 0 0 (cons 6611267 0 (cons 0 0 (cons 0 8121647 (cons 0 0 (cons 2607768 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 4850335 (cons 0 0 (cons 0 704871 (cons 0 0 (cons 6710909 0 (cons 0 0 (cons 0 4783708 nil)))))))) <|
  .cons 2 2 (cons 0 1488579115 (cons 0 0 (cons 14895176463 0 (cons 0 0 (cons 24993238120 0 (cons 0 0 (cons 0 15184397665 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 44019718 0 (cons 0 0 (cons 0 522442359 (cons 0 0 (cons 467086144 0 (cons 0 0 (cons 0 161234823 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 18716443 0 (cons 0 0 (cons 0 76740006 (cons 0 0 (cons 154294921 0 (cons 0 0 (cons 0 77660878 nil)))))))) <|
  .cons 3 3 (cons 0 1488579115 (cons 0 0 (cons 14895176463 0 (cons 0 0 (cons 24993238120 0 (cons 0 0 (cons 0 15184397665 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 18716443 (cons 0 0 (cons 76740006 0 (cons 0 0 (cons 0 154294921 (cons 0 0 (cons 77660878 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 44019718 0 (cons 0 0 (cons 0 522442359 (cons 0 0 (cons 467086144 0 (cons 0 0 (cons 0 161234823 nil)))))))) <|
  .cons 4 4 (cons 0 592257 (cons 0 0 (cons 3314041 0 (cons 0 0 (cons 0 3373264 (cons 0 0 (cons 1809061 0 nil))))))) <|
  .cons 5 5 (cons 0 592257 (cons 0 0 (cons 3314041 0 (cons 0 0 (cons 0 3373264 (cons 0 0 (cons 1809061 0 nil))))))) <|
  .nil

noncomputable def n54_t : Row := (cons 0 0 (cons 0 8536457216 nil))
noncomputable def n54_x : Row := nil
noncomputable def n54_p : Row := nil

theorem n54_n : numsOk 25 128 100 8141 (2 ^ 21) tB nil nil n54_t n54_x n54_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n54_1 : checkOne 25 128 166 (cst 27555 0) 512 14 [15, 12, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2] n54_t n54_x n54_p n54 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n54_2 : checkOne 25 128 168 (cst 28223 0) 512 14 [20, 16, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] n54_t n54_x n54_p n54 = true := by decide +kernel

theorem n54_pos {a : ℝ} (h1 : (83 / 64 : ℝ) ≤ a) (h2 : a ≤ (21 / 16 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 166) (H := 1) (pipeNums_of_ok n54_n (by norm_num) (by norm_num) (by norm_num)) n54_1 n54_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n55 : Form :=
  .cons 0 0 (cons 916205 0 (cons 0 0 (cons 3645921 0 (cons 0 0 (cons 0 5664637 (cons 0 0 (cons 2591919 0 nil))))))) <|
  .cons 0 2 (cons 10064691 0 (cons 0 0 (cons 76665314 0 (cons 0 0 (cons 28852494 0 (cons 0 0 (cons 0 54902316 nil))))))) <|
  .cons 0 3 (cons 36460708 0 (cons 0 0 (cons 0 219177195 (cons 0 0 (cons 310745097 0 (cons 0 0 (cons 0 130237147 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1332041 (cons 0 0 (cons 0 221400 (cons 0 0 (cons 2961169 0 (cons 0 0 (cons 0 2207453 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 457604 0 (cons 0 0 (cons 0 2179160 (cons 0 0 (cons 2247139 0 (cons 0 0 (cons 0 517116 nil)))))))) <|
  .cons 1 1 (cons 916205 0 (cons 0 0 (cons 3645921 0 (cons 0 0 (cons 0 5664637 (cons 0 0 (cons 2591919 0 nil))))))) <|
  .cons 1 2 (cons 0 36460708 (cons 0 0 (cons 219177195 0 (cons 0 0 (cons 0 310745097 (cons 0 0 (cons 130237147 0 nil))))))) <|
  .cons 1 3 (cons 10064691 0 (cons 0 0 (cons 76665314 0 (cons 0 0 (cons 28852494 0 (cons 0 0 (cons 0 54902316 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 457604 (cons 0 0 (cons 2179160 0 (cons 0 0 (cons 0 2247139 (cons 0 0 (cons 517116 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1332041 (cons 0 0 (cons 0 221400 (cons 0 0 (cons 2961169 0 (cons 0 0 (cons 0 2207453 nil)))))))) <|
  .cons 2 2 (cons 0 91745206 (cons 0 0 (cons 772686129 0 (cons 0 0 (cons 2373731724 0 (cons 0 0 (cons 0 1733977714 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 8660098 0 (cons 0 0 (cons 0 83739004 (cons 0 0 (cons 94027024 0 (cons 0 0 (cons 0 38303035 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 6018458 0 (cons 0 0 (cons 0 24492656 (cons 0 0 (cons 34645607 0 (cons 0 0 (cons 0 13469827 nil)))))))) <|
  .cons 3 3 (cons 0 91745206 (cons 0 0 (cons 772686129 0 (cons 0 0 (cons 2373731724 0 (cons 0 0 (cons 0 1733977714 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 6018458 (cons 0 0 (cons 24492656 0 (cons 0 0 (cons 0 34645607 (cons 0 0 (cons 13469827 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 8660098 0 (cons 0 0 (cons 0 83739004 (cons 0 0 (cons 94027024 0 (cons 0 0 (cons 0 38303035 nil)))))))) <|
  .cons 4 4 (cons 0 154798 (cons 0 0 (cons 1000285 0 (cons 0 0 (cons 0 1331589 (cons 0 0 (cons 763008 0 nil))))))) <|
  .cons 5 5 (cons 0 154798 (cons 0 0 (cons 1000285 0 (cons 0 0 (cons 0 1331589 (cons 0 0 (cons 763008 0 nil))))))) <|
  .nil

noncomputable def n55_t : Row := (cons 0 0 (cons 0 1067057152 nil))
noncomputable def n55_x : Row := nil
noncomputable def n55_p : Row := nil

theorem n55_n : numsOk 25 64 100 8141 (2 ^ 21) tB nil nil n55_t n55_x n55_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n55_1 : checkOne 25 64 84 (cst 7055 0) 512 14 [11, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 3, 2] n55_t n55_x n55_p n55 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n55_2 : checkOne 25 64 86 (cst 7395 0) 512 14 [27, 16, 18, 15, 16, 13, 14, 15, 12, 13, 14, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 1] n55_t n55_x n55_p n55 = true := by decide +kernel

theorem n55_pos {a : ℝ} (h1 : (21 / 16 : ℝ) ≤ a) (h2 : a ≤ (43 / 32 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 84) (H := 1) (pipeNums_of_ok n55_n (by norm_num) (by norm_num) (by norm_num)) n55_1 n55_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n56 : Form :=
  .cons 0 0 (cons 885668 0 (cons 0 0 (cons 3570626 0 (cons 0 0 (cons 0 5431345 (cons 0 0 (cons 2413053 0 nil))))))) <|
  .cons 0 2 (cons 9976417 0 (cons 0 0 (cons 77094337 0 (cons 0 0 (cons 29057026 0 (cons 0 0 (cons 0 56088588 nil))))))) <|
  .cons 0 3 (cons 35985752 0 (cons 0 0 (cons 0 217385696 (cons 0 0 (cons 308949912 0 (cons 0 0 (cons 0 129622860 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1276726 (cons 0 0 (cons 0 343794 (cons 0 0 (cons 3034376 0 (cons 0 0 (cons 0 2186078 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 434206 0 (cons 0 0 (cons 0 2116276 (cons 0 0 (cons 2222759 0 (cons 0 0 (cons 0 532112 nil)))))))) <|
  .cons 1 1 (cons 885668 0 (cons 0 0 (cons 3570626 0 (cons 0 0 (cons 0 5431345 (cons 0 0 (cons 2413053 0 nil))))))) <|
  .cons 1 2 (cons 0 35985752 (cons 0 0 (cons 217385696 0 (cons 0 0 (cons 0 308949912 (cons 0 0 (cons 129622860 0 nil))))))) <|
  .cons 1 3 (cons 9976417 0 (cons 0 0 (cons 77094337 0 (cons 0 0 (cons 29057026 0 (cons 0 0 (cons 0 56088588 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 434206 (cons 0 0 (cons 2116276 0 (cons 0 0 (cons 0 2222759 (cons 0 0 (cons 532112 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1276726 (cons 0 0 (cons 0 343794 (cons 0 0 (cons 3034376 0 (cons 0 0 (cons 0 2186078 nil)))))))) <|
  .cons 2 2 (cons 0 93129570 (cons 0 0 (cons 798048123 0 (cons 0 0 (cons 2363674109 0 (cons 0 0 (cons 0 1737889273 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 8782981 0 (cons 0 0 (cons 0 84481077 (cons 0 0 (cons 94981072 0 (cons 0 0 (cons 0 38486818 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 5428469 0 (cons 0 0 (cons 0 23005279 (cons 0 0 (cons 33834457 0 (cons 0 0 (cons 0 13527994 nil)))))))) <|
  .cons 3 3 (cons 0 93129570 (cons 0 0 (cons 798048123 0 (cons 0 0 (cons 2363674109 0 (cons 0 0 (cons 0 1737889273 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 5428469 (cons 0 0 (cons 23005279 0 (cons 0 0 (cons 0 33834457 (cons 0 0 (cons 13527994 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 8782981 0 (cons 0 0 (cons 0 84481077 (cons 0 0 (cons 94981072 0 (cons 0 0 (cons 0 38486818 nil)))))))) <|
  .cons 4 4 (cons 0 156108 (cons 0 0 (cons 1002918 0 (cons 0 0 (cons 0 1330974 (cons 0 0 (cons 756705 0 nil))))))) <|
  .cons 5 5 (cons 0 156108 (cons 0 0 (cons 1002918 0 (cons 0 0 (cons 0 1330974 (cons 0 0 (cons 756705 0 nil))))))) <|
  .nil

noncomputable def n56_t : Row := (cons 0 0 (cons 0 1067057152 nil))
noncomputable def n56_x : Row := nil
noncomputable def n56_p : Row := nil

theorem n56_n : numsOk 25 64 100 8141 (2 ^ 21) tB nil nil n56_t n56_x n56_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n56_1 : checkOne 25 64 86 (cst 7395 0) 512 14 [15, 12, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 3, 4] n56_t n56_x n56_p n56 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n56_2 : checkOne 25 64 88 (cst 7743 0) 512 14 [27, 16, 18, 15, 16, 13, 14, 15, 16, 13, 14, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] n56_t n56_x n56_p n56 = true := by decide +kernel

theorem n56_pos {a : ℝ} (h1 : (43 / 32 : ℝ) ≤ a) (h2 : a ≤ (11 / 8 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 86) (H := 1) (pipeNums_of_ok n56_n (by norm_num) (by norm_num) (by norm_num)) n56_1 n56_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
