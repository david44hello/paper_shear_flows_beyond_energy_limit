-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L503.Profile

/-!
# A wavevector with a weight, C3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L503

open ShearStability.Tube Row

noncomputable def C3 : Form :=
  .cons 0 0 (cons 22027137050145604 0 (cons 0 0 (cons 0 44099124652604392 (cons 0 0 (cons 24083280883859888 0 nil))))) <|
  .cons 0 2 (cons 2091884399899082 0 (cons 0 0 (cons 5770087338962072 0 (cons 0 0 (cons 11264247476991748 0 nil))))) <|
  .cons 0 3 (cons 0 2226718191310818 (cons 0 0 (cons 0 2840116742143060 (cons 0 0 (cons 5159549151235288 0 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1041254289651674 (cons 0 0 (cons 1549192792847856 0 (cons 0 0 (cons 0 1806658232803052 nil)))))) <|
  .cons 0 5 (cons 0 0 (cons 0 2461594387331977 (cons 0 0 (cons 3927045138129562 0 (cons 0 0 (cons 0 1434140190776217 nil)))))) <|
  .cons 0 6 (cons 7687688975916 0 (cons 0 0 (cons 0 14897456193554 (cons 0 0 (cons 7161230346886 0 nil))))) <|
  .cons 0 7 (cons 0 258388562206 (cons 0 0 (cons 2713376555820 0 (cons 0 0 (cons 0 2570768220368 nil))))) <|
  .cons 0 8 (cons 31093295951 0 (cons 0 0 (cons 0 41310418535 (cons 0 0 (cons 8966237814 0 nil))))) <|
  .cons 0 9 (cons 102487537399 0 (cons 0 0 (cons 0 84557487083 (cons 0 0 (cons 0 8964335432 nil))))) <|
  .cons 1 1 (cons 22027137050145604 0 (cons 0 0 (cons 0 44099124652604392 (cons 0 0 (cons 24083280883859888 0 nil))))) <|
  .cons 1 2 (cons 2226718191310818 0 (cons 0 0 (cons 2840116742143060 0 (cons 0 0 (cons 0 5159549151235288 nil))))) <|
  .cons 1 3 (cons 2091884399899082 0 (cons 0 0 (cons 5770087338962072 0 (cons 0 0 (cons 11264247476991748 0 nil))))) <|
  .cons 1 4 (cons 0 0 (cons 2461594387331977 0 (cons 0 0 (cons 0 3927045138129562 (cons 0 0 (cons 1434140190776217 0 nil)))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1041254289651674 (cons 0 0 (cons 1549192792847856 0 (cons 0 0 (cons 0 1806658232803052 nil)))))) <|
  .cons 1 6 (cons 258388562206 0 (cons 0 0 (cons 0 2713376555820 (cons 0 0 (cons 2570768220368 0 nil))))) <|
  .cons 1 7 (cons 7687688975916 0 (cons 0 0 (cons 0 14897456193554 (cons 0 0 (cons 7161230346886 0 nil))))) <|
  .cons 1 8 (cons 0 102487537399 (cons 0 0 (cons 84557487083 0 (cons 0 0 (cons 8964335432 0 nil))))) <|
  .cons 1 9 (cons 31093295951 0 (cons 0 0 (cons 0 41310418535 (cons 0 0 (cons 8966237814 0 nil))))) <|
  .cons 2 2 (cons 0 514509276341772 (cons 0 0 (cons 0 29606573753673568 (cons 0 0 (cons 96267263030840544 0 nil))))) <|
  .cons 2 4 (cons 0 0 (cons 1260216328278125 0 (cons 0 0 (cons 0 1134847372762951 (cons 0 0 (cons 0 6213705431141730 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 3930342667767843 0 (cons 0 0 (cons 0 9999843605606706 (cons 0 0 (cons 6248562403875101 0 nil)))))) <|
  .cons 2 6 (cons 0 677465709945 (cons 0 0 (cons 0 10406441320 (cons 0 0 (cons 319553316652 0 nil))))) <|
  .cons 2 7 (cons 177576592080 0 (cons 0 0 (cons 863764763860 0 (cons 0 0 (cons 0 1512918060008 nil))))) <|
  .cons 2 8 (cons 31917478228 0 (cons 0 0 (cons 0 269064604539 (cons 0 0 (cons 238723834827 0 nil))))) <|
  .cons 2 9 (cons 33911257412 0 (cons 0 0 (cons 0 130920754316 (cons 0 0 (cons 135637040646 0 nil))))) <|
  .cons 3 3 (cons 0 514509276341772 (cons 0 0 (cons 0 29606573753673568 (cons 0 0 (cons 96267263030840544 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 3930342667767843 (cons 0 0 (cons 9999843605606706 0 (cons 0 0 (cons 0 6248562403875101 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 1260216328278125 0 (cons 0 0 (cons 0 1134847372762951 (cons 0 0 (cons 0 6213705431141730 nil)))))) <|
  .cons 3 6 (cons 0 177576592080 (cons 0 0 (cons 0 863764763860 (cons 0 0 (cons 1512918060008 0 nil))))) <|
  .cons 3 7 (cons 0 677465709945 (cons 0 0 (cons 0 10406441320 (cons 0 0 (cons 319553316652 0 nil))))) <|
  .cons 3 8 (cons 0 33911257412 (cons 0 0 (cons 130920754316 0 (cons 0 0 (cons 0 135637040646 nil))))) <|
  .cons 3 9 (cons 31917478228 0 (cons 0 0 (cons 0 269064604539 (cons 0 0 (cons 238723834827 0 nil))))) <|
  .cons 4 4 (cons 0 392389314969210 (cons 0 0 (cons 743905535022097 0 (cons 0 0 (cons 189637483004207 0 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 258696303984 0 (cons 0 0 (cons 0 232510661606 (cons 0 0 (cons 0 67584361112 nil)))))) <|
  .cons 4 7 (cons 0 0 (cons 986564956669 0 (cons 0 0 (cons 0 3431213682210 (cons 0 0 (cons 2520124400666 0 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 24730008096 0 (cons 0 0 (cons 0 130284186479 (cons 0 0 (cons 110034742909 0 nil)))))) <|
  .cons 4 9 (cons 0 0 (cons 0 31220496397 (cons 0 0 (cons 135845047928 0 (cons 0 0 (cons 0 109432795407 nil)))))) <|
  .cons 5 5 (cons 0 392389314969210 (cons 0 0 (cons 743905535022097 0 (cons 0 0 (cons 189637483004207 0 nil))))) <|
  .cons 5 6 (cons 0 0 (cons 0 986564956669 (cons 0 0 (cons 3431213682210 0 (cons 0 0 (cons 0 2520124400666 nil)))))) <|
  .cons 5 7 (cons 0 0 (cons 258696303984 0 (cons 0 0 (cons 0 232510661606 (cons 0 0 (cons 0 67584361112 nil)))))) <|
  .cons 5 8 (cons 0 0 (cons 31220496397 0 (cons 0 0 (cons 0 135845047928 (cons 0 0 (cons 109432795407 0 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 24730008096 0 (cons 0 0 (cons 0 130284186479 (cons 0 0 (cons 110034742909 0 nil)))))) <|
  .cons 6 6 (cons 55482169438 0 (cons 0 0 (cons 0 11822860049 (cons 0 0 (cons 28514010297 0 nil))))) <|
  .cons 6 8 (cons 0 21184294 (cons 0 0 (cons 8307783 0 (cons 0 0 (cons 0 4017497 nil))))) <|
  .cons 6 9 (cons 0 10663812 (cons 0 0 (cons 48459184 0 (cons 0 0 (cons 0 44352223 nil))))) <|
  .cons 7 7 (cons 55482169438 0 (cons 0 0 (cons 0 11822860049 (cons 0 0 (cons 28514010297 0 nil))))) <|
  .cons 7 8 (cons 10663812 0 (cons 0 0 (cons 0 48459184 (cons 0 0 (cons 44352223 0 nil))))) <|
  .cons 7 9 (cons 0 21184294 (cons 0 0 (cons 8307783 0 (cons 0 0 (cons 0 4017497 nil))))) <|
  .cons 8 8 (cons 765159 0 (cons 0 0 (cons 0 1682002 (cons 0 0 (cons 1715542 0 nil))))) <|
  .cons 9 9 (cons 765159 0 (cons 0 0 (cons 0 1682002 (cons 0 0 (cons 1715542 0 nil))))) <|
  .nil

noncomputable def C3_t : Row := nil
noncomputable def C3_x : Row := nil
noncomputable def C3_p : Row := nil
noncomputable def C3_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 4352 (cons 0 0 (cons 41984 0 (cons 0 0 (cons 0 92160 (cons 0 0 (cons 79872 0 (cons 0 0 (cons 0 25344 nil))))))))))), (cons 0 0 (cons 0 0 (cons 7552 0 (cons 0 0 (cons 0 29824 (cons 0 0 (cons 26752 0 (cons 0 0 (cons 1664 0 (cons 0 0 (cons 0 6144 nil))))))))))), (cons 0 930 (cons 0 0 (cons 6120 0 (cons 0 0 (cons 0 14160 (cons 0 0 (cons 13440 0 (cons 0 0 (cons 0 4470 nil))))))))), (cons 0 240 (cons 0 0 (cons 4170 0 (cons 0 0 (cons 0 12540 (cons 0 0 (cons 13050 0 (cons 0 0 (cons 0 4440 nil))))))))), (cons 0 0 (cons 465 0 (cons 0 0 (cons 0 4845 (cons 0 0 (cons 13440 0 (cons 0 0 (cons 0 14460 (cons 0 0 (cons 5895 0 (cons 0 0 (cons 0 495 nil)))))))))))), (cons 0 0 (cons 120 0 (cons 0 0 (cons 0 2685 (cons 0 0 (cons 9285 0 (cons 0 0 (cons 0 10635 (cons 0 0 (cons 4035 0 (cons 0 0 (cons 0 120 nil))))))))))))⟩
noncomputable def C3_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 22475008 (cons 0 0 (cons 151004160 0 (cons 0 0 (cons 0 266102784 (cons 0 0 (cons 147732480 0 (cons 0 0 (cons 0 5702400 nil))))))))))), (cons 0 0 (cons 0 0 (cons 16969088 0 (cons 0 0 (cons 0 47801472 (cons 0 0 (cons 907392 0 (cons 0 0 (cons 31831680 0 (cons 0 0 (cons 0 1382400 nil))))))))))), (cons 0 1775970 (cons 0 0 (cons 15876840 0 (cons 0 0 (cons 0 34151760 (cons 0 0 (cons 21333120 0 (cons 0 0 (cons 0 1005750 nil))))))))), (cons 0 1121520 (cons 0 0 (cons 13779210 0 (cons 0 0 (cons 0 32888700 (cons 0 0 (cons 21122490 0 (cons 0 0 (cons 0 999000 nil))))))))), (cons 0 0 (cons 887985 0 (cons 0 0 (cons 0 13224525 (cons 0 0 (cons 34358400 0 (cons 0 0 (cons 0 26462460 (cons 0 0 (cons 4367655 0 (cons 0 0 (cons 0 111375 nil)))))))))))), (cons 0 0 (cons 560760 0 (cons 0 0 (cons 0 9340125 (cons 0 0 (cons 25540005 0 (cons 0 0 (cons 0 18455595 (cons 0 0 (cons 1645155 0 (cons 0 0 (cons 0 27000 nil))))))))))))⟩

theorem C3_n : numsOk 61847529062400 8 1 1 (1) nil nil nil C3_t C3_x C3_p = true := by decide +kernel

theorem C3_zok : PD.sixOk 8 1920 P3.D P3.zRow C3_z = true := by decide +kernel

theorem C3_lok : PD.sixOk 8 122880 (P3.D * 1 * P3.d ^ 2) (P3.lRow 1 1 0) C3_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C3_1 : checkTen 61847529062400 8 15 8388608 (cst 225 0) 512 20 [4, 4, 1, 1, 8, 8, 2048, 2048, 1048576, 1048576] [90, 75, 47, 39, 43, 36, 40, 33, 27, 16, 13, 14, 11, 12, 9, 7] C3_t C3_x C3_p C3_z C3_l C3 = true := by decide +kernel

theorem C3_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P3.a (zU P3.gx) (zV P3.gm) (zP P3.gp P3.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P3.a P3.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P3.a P3.gm P3.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P3.a P3.gp P3.gm P3.gx) :=
  PD.modePosW_of_ok (P := P3) (vn := 1) (vd := 1) (k := 0) (M := 1920) (M' := 122880) P3_ok (pipeNums_of_ok C3_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C3_zok C3_lok C3_1 (by change 225 = 15 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 8388608 * 1920 * 122880 * 1 = 61847529062400 * 8 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L503
