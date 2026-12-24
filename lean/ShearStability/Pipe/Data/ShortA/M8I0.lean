-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 8, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m8i0 : Form :=
  .cons 0 0 (cons 0 1716763 (cons 0 0 (cons 2227681 0 (cons 0 0 (cons 2265287 0 (cons 0 0 (cons 0 2469544 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 25397323 0 (cons 0 0 (cons 0 97874286 (cons 0 0 (cons 137532195 0 (cons 0 0 (cons 0 61205979 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 24924186 0 (cons 0 0 (cons 0 80546247 (cons 0 0 (cons 73630706 0 (cons 0 0 (cons 0 17970243 nil)))))))) <|
  .cons 0 4 (cons 0 8109011 (cons 0 0 (cons 26193535 0 (cons 0 0 (cons 0 34886952 (cons 0 0 (cons 15286927 0 nil))))))) <|
  .cons 0 5 (cons 11490 0 (cons 0 0 (cons 0 40769 (cons 0 0 (cons 0 83934 (cons 0 0 (cons 115611 0 nil))))))) <|
  .cons 1 1 (cons 0 1716763 (cons 0 0 (cons 2227681 0 (cons 0 0 (cons 2265287 0 (cons 0 0 (cons 0 2469544 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 24924186 (cons 0 0 (cons 80546247 0 (cons 0 0 (cons 0 73630706 (cons 0 0 (cons 17970243 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 25397323 0 (cons 0 0 (cons 0 97874286 (cons 0 0 (cons 137532195 0 (cons 0 0 (cons 0 61205979 nil)))))))) <|
  .cons 1 4 (cons 0 11490 (cons 0 0 (cons 40769 0 (cons 0 0 (cons 83934 0 (cons 0 0 (cons 0 115611 nil))))))) <|
  .cons 1 5 (cons 0 8109011 (cons 0 0 (cons 26193535 0 (cons 0 0 (cons 0 34886952 (cons 0 0 (cons 15286927 0 nil))))))) <|
  .cons 2 2 (cons 0 32945035 (cons 0 0 (cons 0 41060918 (cons 0 0 (cons 0 69584608 (cons 0 0 (cons 254948335 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 15665757 0 (cons 0 0 (cons 0 65281014 (cons 0 0 (cons 68877723 0 (cons 0 0 (cons 0 28422386 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 5240010 (cons 0 0 (cons 100424151 0 (cons 0 0 (cons 0 185958002 (cons 0 0 (cons 90902013 0 nil)))))))) <|
  .cons 3 3 (cons 0 32945035 (cons 0 0 (cons 0 41060918 (cons 0 0 (cons 0 69584608 (cons 0 0 (cons 254948335 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 5240010 0 (cons 0 0 (cons 0 100424151 (cons 0 0 (cons 185958002 0 (cons 0 0 (cons 0 90902013 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 15665757 0 (cons 0 0 (cons 0 65281014 (cons 0 0 (cons 68877723 0 (cons 0 0 (cons 0 28422386 nil)))))))) <|
  .cons 4 4 (cons 0 2703059 (cons 0 0 (cons 782799 0 (cons 0 0 (cons 7283759 0 (cons 0 0 (cons 0 1842933 nil))))))) <|
  .cons 5 5 (cons 0 2703059 (cons 0 0 (cons 782799 0 (cons 0 0 (cons 7283759 0 (cons 0 0 (cons 0 1842933 nil))))))) <|
  .nil

noncomputable def m8i0_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m8i0_x : Row := (cons 70789824 0 nil)
noncomputable def m8i0_p : Row := (cons 1106091 0 nil)

theorem m8i0_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m8i0_t m8i0_x m8i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m8i0_1 : checkHigh 20480 8 8 0 (cst 0 256) 256 14 [81, 50, 31, 25, 15, 12, 13, 10, 10, 6, 3] m8i0_t m8i0_x m8i0_p m8i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m8i0_2 : checkHigh 20480 8 8 32 (cst 768 0) 256 14 [81, 50, 31, 25, 15, 12, 13, 10, 10, 6, 3] m8i0_t m8i0_x m8i0_p m8i0 = true := by decide +kernel

theorem m8i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((8 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m8i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m8i0_1 m8i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
