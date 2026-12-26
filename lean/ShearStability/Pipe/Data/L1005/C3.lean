-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# A wavevector with a weight, C3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def C3 : Form :=
  .cons 0 0 (cons 586494007233451776 0 (cons 0 0 (cons 0 1026262122912583168 (cons 0 0 (cons 501744671470835648 0 nil))))) <|
  .cons 0 2 (cons 197679611687992576 0 (cons 0 0 (cons 659495358354564480 0 (cons 0 0 (cons 0 270842560270968384 nil))))) <|
  .cons 0 3 (cons 0 43708286600461392 (cons 0 0 (cons 37583411374532920 0 (cons 0 0 (cons 9735141752054664 0 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 73725931555036128 0 (cons 0 0 (cons 0 232186124100175584 (cons 0 0 (cons 119794963710533376 0 nil)))))) <|
  .cons 0 5 (cons 0 0 (cons 0 24325933098174004 (cons 0 0 (cons 75613376102179408 0 (cons 0 0 (cons 0 50820106189008776 nil)))))) <|
  .cons 0 6 (cons 305025322691675 0 (cons 0 0 (cons 0 714500118386866 (cons 0 0 (cons 403895453783785 0 nil))))) <|
  .cons 0 7 (cons 287773377669927 0 (cons 0 0 (cons 0 464793034103030 (cons 0 0 (cons 182534979750111 0 nil))))) <|
  .cons 0 8 (cons 42814192380 0 (cons 0 0 (cons 0 73996379817 (cons 0 0 (cons 33810849946 0 nil))))) <|
  .cons 0 9 (cons 230912440823 0 (cons 0 0 (cons 0 184816475624 (cons 0 0 (cons 0 26542507531 nil))))) <|
  .cons 1 1 (cons 586494007233451776 0 (cons 0 0 (cons 0 1026262122912583168 (cons 0 0 (cons 501744671470835648 0 nil))))) <|
  .cons 1 2 (cons 43708286600461392 0 (cons 0 0 (cons 0 37583411374532920 (cons 0 0 (cons 0 9735141752054664 nil))))) <|
  .cons 1 3 (cons 197679611687992576 0 (cons 0 0 (cons 659495358354564480 0 (cons 0 0 (cons 0 270842560270968384 nil))))) <|
  .cons 1 4 (cons 0 0 (cons 24325933098174004 0 (cons 0 0 (cons 0 75613376102179408 (cons 0 0 (cons 50820106189008776 0 nil)))))) <|
  .cons 1 5 (cons 0 0 (cons 73725931555036128 0 (cons 0 0 (cons 0 232186124100175584 (cons 0 0 (cons 119794963710533376 0 nil)))))) <|
  .cons 1 6 (cons 0 287773377669927 (cons 0 0 (cons 464793034103030 0 (cons 0 0 (cons 0 182534979750111 nil))))) <|
  .cons 1 7 (cons 305025322691675 0 (cons 0 0 (cons 0 714500118386866 (cons 0 0 (cons 403895453783785 0 nil))))) <|
  .cons 1 8 (cons 0 230912440823 (cons 0 0 (cons 184816475624 0 (cons 0 0 (cons 26542507531 0 nil))))) <|
  .cons 1 9 (cons 42814192380 0 (cons 0 0 (cons 0 73996379817 (cons 0 0 (cons 33810849946 0 nil))))) <|
  .cons 2 2 (cons 0 282319076289490208 (cons 0 0 (cons 455300900052871040 0 (cons 0 0 (cons 2342328289033304576 0 nil))))) <|
  .cons 2 4 (cons 0 0 (cons 54953765612382448 0 (cons 0 0 (cons 0 338649715736254016 (cons 0 0 (cons 104100914393799632 0 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 94729108487196784 0 (cons 0 0 (cons 0 187841217584176640 (cons 0 0 (cons 96513396258141808 0 nil)))))) <|
  .cons 2 6 (cons 0 30169937735073 (cons 0 0 (cons 0 397290281093348 (cons 0 0 (cons 387894156606286 0 nil))))) <|
  .cons 2 7 (cons 21344150462859 0 (cons 0 0 (cons 0 51349790251351 (cons 0 0 (cons 46524956232820 0 nil))))) <|
  .cons 2 8 (cons 25657892367 0 (cons 0 0 (cons 0 166572772373 (cons 0 0 (cons 169701359167 0 nil))))) <|
  .cons 2 9 (cons 22400206237 0 (cons 0 0 (cons 400592359742 0 (cons 0 0 (cons 0 361718464372 nil))))) <|
  .cons 3 3 (cons 0 282319076289490208 (cons 0 0 (cons 455300900052871040 0 (cons 0 0 (cons 2342328289033304576 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 94729108487196784 (cons 0 0 (cons 187841217584176640 0 (cons 0 0 (cons 0 96513396258141808 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 54953765612382448 0 (cons 0 0 (cons 0 338649715736254016 (cons 0 0 (cons 104100914393799632 0 nil)))))) <|
  .cons 3 6 (cons 0 21344150462859 (cons 0 0 (cons 51349790251351 0 (cons 0 0 (cons 0 46524956232820 nil))))) <|
  .cons 3 7 (cons 0 30169937735073 (cons 0 0 (cons 0 397290281093348 (cons 0 0 (cons 387894156606286 0 nil))))) <|
  .cons 3 8 (cons 0 22400206237 (cons 0 0 (cons 0 400592359742 (cons 0 0 (cons 361718464372 0 nil))))) <|
  .cons 3 9 (cons 25657892367 0 (cons 0 0 (cons 0 166572772373 (cons 0 0 (cons 169701359167 0 nil))))) <|
  .cons 4 4 (cons 0 5571752945550801 (cons 0 0 (cons 8562305981891245 0 (cons 0 0 (cons 7649150632605529 0 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 76693716189518 0 (cons 0 0 (cons 0 219058812902524 (cons 0 0 (cons 141444231877265 0 nil)))))) <|
  .cons 4 7 (cons 0 0 (cons 94291834100824 0 (cons 0 0 (cons 0 236518680049248 (cons 0 0 (cons 140160476838889 0 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 0 10729480927 (cons 0 0 (cons 33223402557 0 (cons 0 0 (cons 0 20697551581 nil)))))) <|
  .cons 4 9 (cons 0 0 (cons 0 19255446067 (cons 0 0 (cons 108413728389 0 (cons 0 0 (cons 0 98004237393 nil)))))) <|
  .cons 5 5 (cons 0 5571752945550801 (cons 0 0 (cons 8562305981891245 0 (cons 0 0 (cons 7649150632605529 0 nil))))) <|
  .cons 5 6 (cons 0 0 (cons 0 94291834100824 (cons 0 0 (cons 236518680049248 0 (cons 0 0 (cons 0 140160476838889 nil)))))) <|
  .cons 5 7 (cons 0 0 (cons 76693716189518 0 (cons 0 0 (cons 0 219058812902524 (cons 0 0 (cons 141444231877265 0 nil)))))) <|
  .cons 5 8 (cons 0 0 (cons 19255446067 0 (cons 0 0 (cons 0 108413728389 (cons 0 0 (cons 98004237393 0 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 0 10729480927 (cons 0 0 (cons 33223402557 0 (cons 0 0 (cons 0 20697551581 nil)))))) <|
  .cons 6 6 (cons 885414325512 0 (cons 0 0 (cons 0 130060737561 (cons 0 0 (cons 376150824393 0 nil))))) <|
  .cons 6 8 (cons 0 109168468 (cons 0 0 (cons 79727919 0 (cons 0 0 (cons 0 43303416 nil))))) <|
  .cons 6 9 (cons 0 7189005 (cons 0 0 (cons 0 14287523 (cons 0 0 (cons 0 16995563 nil))))) <|
  .cons 7 7 (cons 885414325512 0 (cons 0 0 (cons 0 130060737561 (cons 0 0 (cons 376150824393 0 nil))))) <|
  .cons 7 8 (cons 7189005 0 (cons 0 0 (cons 14287523 0 (cons 0 0 (cons 16995563 0 nil))))) <|
  .cons 7 9 (cons 0 109168468 (cons 0 0 (cons 79727919 0 (cons 0 0 (cons 0 43303416 nil))))) <|
  .cons 8 8 (cons 62352 0 (cons 0 0 (cons 0 77486 (cons 0 0 (cons 66190 0 nil))))) <|
  .cons 9 9 (cons 62352 0 (cons 0 0 (cons 0 77486 (cons 0 0 (cons 66190 0 nil))))) <|
  .nil

noncomputable def C3_t : Row := nil
noncomputable def C3_x : Row := nil
noncomputable def C3_p : Row := nil
noncomputable def C3_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 512 (cons 0 0 (cons 51712 0 (cons 0 0 (cons 0 126976 (cons 0 0 (cons 109568 0 (cons 0 0 (cons 0 33792 nil))))))))))), (cons 0 0 (cons 0 0 (cons 17408 0 (cons 0 0 (cons 0 103936 (cons 0 0 (cons 156160 0 (cons 0 0 (cons 0 84992 (cons 0 0 (cons 15360 0 nil))))))))))), (cons 0 2340 (cons 0 0 (cons 16710 0 (cons 0 0 (cons 0 36960 (cons 0 0 (cons 33960 0 (cons 0 0 (cons 0 11370 nil))))))))), (cons 2160 0 (cons 0 0 (cons 0 7200 (cons 0 0 (cons 1230 0 (cons 0 0 (cons 6930 0 (cons 0 0 (cons 0 3120 nil))))))))), (cons 0 0 (cons 1170 0 (cons 0 0 (cons 0 12540 (cons 0 0 (cons 31305 0 (cons 0 0 (cons 0 30645 (cons 0 0 (cons 10875 0 (cons 0 0 (cons 0 165 nil)))))))))))), (cons 0 0 (cons 0 1080 (cons 0 0 (cons 5655 0 (cons 0 0 (cons 0 2040 (cons 0 0 (cons 0 4920 (cons 0 0 (cons 2310 0 (cons 0 0 (cons 75 0 nil))))))))))))⟩
noncomputable def C3_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 106021376 (cons 0 0 (cons 791775744 0 (cons 0 0 (cons 0 1374941184 (cons 0 0 (cons 716712960 0 (cons 0 0 (cons 0 7603200 nil))))))))))), (cons 0 0 (cons 0 0 (cons 216777728 0 (cons 0 0 (cons 0 982832640 (cons 0 0 (cons 1079517696 0 (cons 0 0 (cons 0 333696000 (cons 0 0 (cons 3456000 0 nil))))))))))), (cons 0 17637540 (cons 0 0 (cons 155147910 0 (cons 0 0 (cons 0 321291360 (cons 0 0 (cons 193927080 0 (cons 0 0 (cons 0 2558250 nil))))))))), (cons 7858800 0 (cons 0 0 (cons 0 6658080 (cons 0 0 (cons 0 63590130 (cons 0 0 (cons 52677330 0 (cons 0 0 (cons 0 702000 nil))))))))), (cons 0 0 (cons 8818770 0 (cons 0 0 (cons 0 117913980 (cons 0 0 (cons 275474985 0 (cons 0 0 (cons 0 179756565 (cons 0 0 (cons 6501915 0 (cons 0 0 (cons 0 37125 nil)))))))))))), (cons 0 0 (cons 0 3929400 (cons 0 0 (cons 8169015 0 (cons 0 0 (cons 43393800 0 (cons 0 0 (cons 0 38186040 (cons 0 0 (cons 0 1323450 (cons 0 0 (cons 16875 0 nil))))))))))))⟩

theorem C3_n : numsOk 247390116249600 16 1 1 (1) nil nil nil C3_t C3_x C3_p = true := by decide +kernel

theorem C3_zok : PD.sixOk 16 1920 P3.D P3.zRow C3_z = true := by decide +kernel

theorem C3_lok : PD.sixOk 16 491520 (P3.D * 1 * P3.d ^ 2) (P3.lRow 1 1 0) C3_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C3_1 : checkTen 247390116249600 16 15 33554432 (cst 225 0) 512 20 [4, 4, 1, 1, 16, 16, 2048, 2048, 16777216, 16777216] [90, 75, 63, 52, 43, 36, 30, 33, 27, 22, 16, 13, 12] C3_t C3_x C3_p C3_z C3_l C3 = true := by decide +kernel

theorem C3_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P3.a (zU P3.gx) (zV P3.gm) (zP P3.gp P3.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P3.a P3.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P3.a P3.gm P3.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P3.a P3.gp P3.gm P3.gx) :=
  PD.modePosW_of_ok (P := P3) (vn := 1) (vd := 1) (k := 0) (M := 1920) (M' := 491520) P3_ok (pipeNums_of_ok C3_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C3_zok C3_lok C3_1 (by change 225 = 15 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 33554432 * 1920 * 491520 * 1 = 247390116249600 * 16 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L1005
