-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 13
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n39 : Form :=
  .cons 0 0 (cons 16933173 0 (cons 0 0 (cons 44874469 0 (cons 0 0 (cons 0 42131356 (cons 0 0 (cons 15370419 0 nil))))))) <|
  .cons 0 2 (cons 635869041 0 (cons 0 0 (cons 5082623948 0 (cons 0 0 (cons 528908190 0 (cons 0 0 (cons 0 1082874505 nil))))))) <|
  .cons 0 3 (cons 2423370419 0 (cons 0 0 (cons 0 14634319172 (cons 0 0 (cons 20062951835 0 (cons 0 0 (cons 0 7971939726 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 19813970 (cons 0 0 (cons 0 3063130 (cons 0 0 (cons 12891310 0 (cons 0 0 (cons 0 7820486 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1968581 0 (cons 0 0 (cons 0 19441378 (cons 0 0 (cons 27734986 0 (cons 0 0 (cons 0 10656021 nil)))))))) <|
  .cons 1 1 (cons 16933173 0 (cons 0 0 (cons 44874469 0 (cons 0 0 (cons 0 42131356 (cons 0 0 (cons 15370419 0 nil))))))) <|
  .cons 1 2 (cons 0 2423370419 (cons 0 0 (cons 14634319172 0 (cons 0 0 (cons 0 20062951835 (cons 0 0 (cons 7971939726 0 nil))))))) <|
  .cons 1 3 (cons 635869041 0 (cons 0 0 (cons 5082623948 0 (cons 0 0 (cons 528908190 0 (cons 0 0 (cons 0 1082874505 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1968581 (cons 0 0 (cons 19441378 0 (cons 0 0 (cons 0 27734986 (cons 0 0 (cons 10656021 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 19813970 (cons 0 0 (cons 0 3063130 (cons 0 0 (cons 12891310 0 (cons 0 0 (cons 0 7820486 nil)))))))) <|
  .cons 2 2 (cons 0 24968090578 (cons 0 0 (cons 259631868366 0 (cons 0 0 (cons 251271533307 0 (cons 0 0 (cons 0 116571834600 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 141221176 0 (cons 0 0 (cons 0 3217343814 (cons 0 0 (cons 2064509353 0 (cons 0 0 (cons 0 471956236 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 26003704 0 (cons 0 0 (cons 0 52096629 (cons 0 0 (cons 552481819 0 (cons 0 0 (cons 0 395765725 nil)))))))) <|
  .cons 3 3 (cons 0 24968090578 (cons 0 0 (cons 259631868366 0 (cons 0 0 (cons 251271533307 0 (cons 0 0 (cons 0 116571834600 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 26003704 (cons 0 0 (cons 52096629 0 (cons 0 0 (cons 0 552481819 (cons 0 0 (cons 395765725 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 141221176 0 (cons 0 0 (cons 0 3217343814 (cons 0 0 (cons 2064509353 0 (cons 0 0 (cons 0 471956236 nil)))))))) <|
  .cons 4 4 (cons 0 2298133 (cons 0 0 (cons 11702662 0 (cons 0 0 (cons 0 7878505 (cons 0 0 (cons 3548422 0 nil))))))) <|
  .cons 5 5 (cons 0 2298133 (cons 0 0 (cons 11702662 0 (cons 0 0 (cons 0 7878505 (cons 0 0 (cons 3548422 0 nil))))))) <|
  .nil

noncomputable def n39_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n39_x : Row := nil
noncomputable def n39_p : Row := nil

theorem n39_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n39_t n39_x n39_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n39_1 : checkOne 25 256 292 (cst 85263 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2] n39_t n39_x n39_p n39 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n39_2 : checkOne 25 256 294 (cst 86435 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n39_t n39_x n39_p n39 = true := by decide +kernel

theorem n39_pos {a : ℝ} (h1 : (73 / 64 : ℝ) ≤ a) (h2 : a ≤ (147 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 292) (H := 1) (pipeNums_of_ok n39_n (by norm_num) (by norm_num) (by norm_num)) n39_1 n39_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n40 : Form :=
  .cons 0 0 (cons 16829777 0 (cons 0 0 (cons 44702171 0 (cons 0 0 (cons 0 41975642 (cons 0 0 (cons 15190607 0 nil))))))) <|
  .cons 0 2 (cons 636292315 0 (cons 0 0 (cons 5091260515 0 (cons 0 0 (cons 512352100 0 (cons 0 0 (cons 0 1084290930 nil))))))) <|
  .cons 0 3 (cons 2418350058 0 (cons 0 0 (cons 0 14617751635 (cons 0 0 (cons 20062478408 0 (cons 0 0 (cons 0 7981550500 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 19697122 (cons 0 0 (cons 0 3128555 (cons 0 0 (cons 12974820 0 (cons 0 0 (cons 0 7800873 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1956335 0 (cons 0 0 (cons 0 19441629 (cons 0 0 (cons 27844426 0 (cons 0 0 (cons 0 10751678 nil)))))))) <|
  .cons 1 1 (cons 16829777 0 (cons 0 0 (cons 44702171 0 (cons 0 0 (cons 0 41975642 (cons 0 0 (cons 15190607 0 nil))))))) <|
  .cons 1 2 (cons 0 2418350058 (cons 0 0 (cons 14617751635 0 (cons 0 0 (cons 0 20062478408 (cons 0 0 (cons 7981550500 0 nil))))))) <|
  .cons 1 3 (cons 636292315 0 (cons 0 0 (cons 5091260515 0 (cons 0 0 (cons 512352100 0 (cons 0 0 (cons 0 1084290930 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1956335 (cons 0 0 (cons 19441629 0 (cons 0 0 (cons 0 27844426 (cons 0 0 (cons 10751678 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 19697122 (cons 0 0 (cons 0 3128555 (cons 0 0 (cons 12974820 0 (cons 0 0 (cons 0 7800873 nil)))))))) <|
  .cons 2 2 (cons 0 24955429059 (cons 0 0 (cons 260433777964 0 (cons 0 0 (cons 251587143011 0 (cons 0 0 (cons 0 116588325899 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 144045774 0 (cons 0 0 (cons 0 3225710537 (cons 0 0 (cons 2071532728 0 (cons 0 0 (cons 0 471398399 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 22634532 0 (cons 0 0 (cons 0 42600367 (cons 0 0 (cons 551643811 0 (cons 0 0 (cons 0 401097444 nil)))))))) <|
  .cons 3 3 (cons 0 24955429059 (cons 0 0 (cons 260433777964 0 (cons 0 0 (cons 251587143011 0 (cons 0 0 (cons 0 116588325899 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 22634532 (cons 0 0 (cons 42600367 0 (cons 0 0 (cons 0 551643811 (cons 0 0 (cons 401097444 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 144045774 0 (cons 0 0 (cons 0 3225710537 (cons 0 0 (cons 2071532728 0 (cons 0 0 (cons 0 471398399 nil)))))))) <|
  .cons 4 4 (cons 0 2298735 (cons 0 0 (cons 11687620 0 (cons 0 0 (cons 0 7887198 (cons 0 0 (cons 3550769 0 nil))))))) <|
  .cons 5 5 (cons 0 2298735 (cons 0 0 (cons 11687620 0 (cons 0 0 (cons 0 7887198 (cons 0 0 (cons 3550769 0 nil))))))) <|
  .nil

noncomputable def n40_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n40_x : Row := nil
noncomputable def n40_p : Row := nil

theorem n40_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n40_t n40_x n40_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n40_1 : checkOne 25 256 294 (cst 86435 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1] n40_t n40_x n40_p n40 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n40_2 : checkOne 25 256 296 (cst 87615 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n40_t n40_x n40_p n40 = true := by decide +kernel

theorem n40_pos {a : ℝ} (h1 : (147 / 128 : ℝ) ≤ a) (h2 : a ≤ (37 / 32 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 294) (H := 1) (pipeNums_of_ok n40_n (by norm_num) (by norm_num) (by norm_num)) n40_1 n40_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n41 : Form :=
  .cons 0 0 (cons 16725493 0 (cons 0 0 (cons 44535748 0 (cons 0 0 (cons 0 41824829 (cons 0 0 (cons 15013629 0 nil))))))) <|
  .cons 0 2 (cons 636639259 0 (cons 0 0 (cons 5099789082 0 (cons 0 0 (cons 495712887 0 (cons 0 0 (cons 0 1085559707 nil))))))) <|
  .cons 0 3 (cons 2413221438 0 (cons 0 0 (cons 0 14600616096 (cons 0 0 (cons 20061480988 0 (cons 0 0 (cons 0 7991136925 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 19580032 (cons 0 0 (cons 0 3195767 (cons 0 0 (cons 13057629 0 (cons 0 0 (cons 0 7780493 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1943432 0 (cons 0 0 (cons 0 19439406 (cons 0 0 (cons 27953058 0 (cons 0 0 (cons 0 10848509 nil)))))))) <|
  .cons 1 1 (cons 16725493 0 (cons 0 0 (cons 44535748 0 (cons 0 0 (cons 0 41824829 (cons 0 0 (cons 15013629 0 nil))))))) <|
  .cons 1 2 (cons 0 2413221438 (cons 0 0 (cons 14600616096 0 (cons 0 0 (cons 0 20061480988 (cons 0 0 (cons 7991136925 0 nil))))))) <|
  .cons 1 3 (cons 636639259 0 (cons 0 0 (cons 5099789082 0 (cons 0 0 (cons 495712887 0 (cons 0 0 (cons 0 1085559707 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1943432 (cons 0 0 (cons 19439406 0 (cons 0 0 (cons 0 27953058 (cons 0 0 (cons 10848509 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 19580032 (cons 0 0 (cons 0 3195767 (cons 0 0 (cons 13057629 0 (cons 0 0 (cons 0 7780493 nil)))))))) <|
  .cons 2 2 (cons 0 24946606804 (cons 0 0 (cons 261247986386 0 (cons 0 0 (cons 251864209292 0 (cons 0 0 (cons 0 116582689366 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 146864001 0 (cons 0 0 (cons 0 3233797641 (cons 0 0 (cons 2078169350 0 (cons 0 0 (cons 0 470683311 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 19212376 0 (cons 0 0 (cons 0 32872430 (cons 0 0 (cons 550726494 0 (cons 0 0 (cons 0 406552028 nil)))))))) <|
  .cons 3 3 (cons 0 24946606804 (cons 0 0 (cons 261247986386 0 (cons 0 0 (cons 251864209292 0 (cons 0 0 (cons 0 116582689366 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 19212376 (cons 0 0 (cons 32872430 0 (cons 0 0 (cons 0 550726494 (cons 0 0 (cons 406552028 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 146864001 0 (cons 0 0 (cons 0 3233797641 (cons 0 0 (cons 2078169350 0 (cons 0 0 (cons 0 470683311 nil)))))))) <|
  .cons 4 4 (cons 0 2299321 (cons 0 0 (cons 11672259 0 (cons 0 0 (cons 0 7894780 (cons 0 0 (cons 3552489 0 nil))))))) <|
  .cons 5 5 (cons 0 2299321 (cons 0 0 (cons 11672259 0 (cons 0 0 (cons 0 7894780 (cons 0 0 (cons 3552489 0 nil))))))) <|
  .nil

noncomputable def n41_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n41_x : Row := nil
noncomputable def n41_p : Row := nil

theorem n41_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n41_t n41_x n41_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n41_1 : checkOne 25 256 296 (cst 87615 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1] n41_t n41_x n41_p n41 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n41_2 : checkOne 25 256 298 (cst 88803 0) 512 14 [15, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n41_t n41_x n41_p n41 = true := by decide +kernel

theorem n41_pos {a : ℝ} (h1 : (37 / 32 : ℝ) ≤ a) (h2 : a ≤ (149 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 296) (H := 1) (pipeNums_of_ok n41_n (by norm_num) (by norm_num) (by norm_num)) n41_1 n41_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
