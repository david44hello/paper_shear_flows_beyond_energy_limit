-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# A wavevector with a weight, C1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def C1 : Form :=
  .cons 0 0 (cons 129554666045832096 0 (cons 0 0 (cons 0 180187796129572096 (cons 0 0 (cons 61286712689714328 0 nil))))) <|
  .cons 0 2 (cons 19340907190399820 0 (cons 0 0 (cons 8514670292382298 0 (cons 0 0 (cons 4863304800712120 0 nil))))) <|
  .cons 0 3 (cons 0 15044026544224434 (cons 0 0 (cons 4652439134761508 0 (cons 0 0 (cons 10830566884060874 0 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 15983061677515006 0 (cons 0 0 (cons 0 64604155722624184 (cons 0 0 (cons 41896263210101856 0 nil)))))) <|
  .cons 0 5 (cons 0 0 (cons 68887521246611 0 (cons 0 0 (cons 0 90477105911393 (cons 0 0 (cons 49180305722102 0 nil)))))) <|
  .cons 0 6 (cons 3897247179836 0 (cons 0 0 (cons 0 5214776446136 (cons 0 0 (cons 2878360476984 0 nil))))) <|
  .cons 0 7 (cons 0 89313998001978 (cons 0 0 (cons 183033304687588 0 (cons 0 0 (cons 0 91981693498346 nil))))) <|
  .cons 0 8 (cons 70491108796 0 (cons 0 0 (cons 0 10554678625 (cons 0 0 (cons 0 54985368560 nil))))) <|
  .cons 0 9 (cons 0 257059206425 (cons 0 0 (cons 170694601085 0 (cons 0 0 (cons 68386771365 0 nil))))) <|
  .cons 1 1 (cons 129554666045832096 0 (cons 0 0 (cons 0 180187796129572096 (cons 0 0 (cons 61286712689714328 0 nil))))) <|
  .cons 1 2 (cons 15044026544224434 0 (cons 0 0 (cons 0 4652439134761508 (cons 0 0 (cons 0 10830566884060874 nil))))) <|
  .cons 1 3 (cons 19340907190399820 0 (cons 0 0 (cons 8514670292382298 0 (cons 0 0 (cons 4863304800712120 0 nil))))) <|
  .cons 1 4 (cons 0 0 (cons 0 68887521246611 (cons 0 0 (cons 90477105911393 0 (cons 0 0 (cons 0 49180305722102 nil)))))) <|
  .cons 1 5 (cons 0 0 (cons 15983061677515006 0 (cons 0 0 (cons 0 64604155722624184 (cons 0 0 (cons 41896263210101856 0 nil)))))) <|
  .cons 1 6 (cons 89313998001978 0 (cons 0 0 (cons 0 183033304687588 (cons 0 0 (cons 91981693498346 0 nil))))) <|
  .cons 1 7 (cons 3897247179836 0 (cons 0 0 (cons 0 5214776446136 (cons 0 0 (cons 2878360476984 0 nil))))) <|
  .cons 1 8 (cons 257059206425 0 (cons 0 0 (cons 0 170694601085 (cons 0 0 (cons 0 68386771365 nil))))) <|
  .cons 1 9 (cons 70491108796 0 (cons 0 0 (cons 0 10554678625 (cons 0 0 (cons 0 54985368560 nil))))) <|
  .cons 2 2 (cons 0 21023880995336176 (cons 0 0 (cons 0 168206020917906816 (cons 0 0 (cons 329741689038413888 0 nil))))) <|
  .cons 2 4 (cons 0 0 (cons 0 15770979612254544 (cons 0 0 (cons 26444592984345292 0 (cons 0 0 (cons 0 21235239448775824 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 1089118199791156 0 (cons 0 0 (cons 0 7187809208351641 (cons 0 0 (cons 6263924987614078 0 nil)))))) <|
  .cons 2 6 (cons 0 1402766255417 (cons 0 0 (cons 94246383493418 0 (cons 0 0 (cons 0 95524317259447 nil))))) <|
  .cons 2 7 (cons 34252547105085 0 (cons 0 0 (cons 0 183256050578062 (cons 0 0 (cons 150195724770559 0 nil))))) <|
  .cons 2 8 (cons 24003453318 0 (cons 0 0 (cons 9979162633 0 (cons 0 0 (cons 0 35813874013 nil))))) <|
  .cons 2 9 (cons 0 34491093641 (cons 0 0 (cons 116313134077 0 (cons 0 0 (cons 0 93653105294 nil))))) <|
  .cons 3 3 (cons 0 21023880995336176 (cons 0 0 (cons 0 168206020917906816 (cons 0 0 (cons 329741689038413888 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 1089118199791156 (cons 0 0 (cons 7187809208351641 0 (cons 0 0 (cons 0 6263924987614078 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 0 15770979612254544 (cons 0 0 (cons 26444592984345292 0 (cons 0 0 (cons 0 21235239448775824 nil)))))) <|
  .cons 3 6 (cons 0 34252547105085 (cons 0 0 (cons 183256050578062 0 (cons 0 0 (cons 0 150195724770559 nil))))) <|
  .cons 3 7 (cons 0 1402766255417 (cons 0 0 (cons 94246383493418 0 (cons 0 0 (cons 0 95524317259447 nil))))) <|
  .cons 3 8 (cons 34491093641 0 (cons 0 0 (cons 0 116313134077 (cons 0 0 (cons 93653105294 0 nil))))) <|
  .cons 3 9 (cons 24003453318 0 (cons 0 0 (cons 9979162633 0 (cons 0 0 (cons 0 35813874013 nil))))) <|
  .cons 4 4 (cons 0 952410823656547 (cons 0 0 (cons 2782085813958940 0 (cons 0 0 (cons 0 317089078812074 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 0 369663268394 (cons 0 0 (cons 6559842300303 0 (cons 0 0 (cons 0 6744060357937 nil)))))) <|
  .cons 4 7 (cons 0 0 (cons 0 21008657972668 (cons 0 0 (cons 48113877985216 0 (cons 0 0 (cons 0 27490786189703 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 4376706657 0 (cons 0 0 (cons 0 13915072763 (cons 0 0 (cons 7626067920 0 nil)))))) <|
  .cons 4 9 (cons 0 0 (cons 0 11030773500 (cons 0 0 (cons 33226161629 0 (cons 0 0 (cons 0 16602589404 nil)))))) <|
  .cons 5 5 (cons 0 952410823656547 (cons 0 0 (cons 2782085813958940 0 (cons 0 0 (cons 0 317089078812074 nil))))) <|
  .cons 5 6 (cons 0 0 (cons 21008657972668 0 (cons 0 0 (cons 0 48113877985216 (cons 0 0 (cons 27490786189703 0 nil)))))) <|
  .cons 5 7 (cons 0 0 (cons 0 369663268394 (cons 0 0 (cons 6559842300303 0 (cons 0 0 (cons 0 6744060357937 nil)))))) <|
  .cons 5 8 (cons 0 0 (cons 11030773500 0 (cons 0 0 (cons 0 33226161629 (cons 0 0 (cons 16602589404 0 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 4376706657 0 (cons 0 0 (cons 0 13915072763 (cons 0 0 (cons 7626067920 0 nil)))))) <|
  .cons 6 6 (cons 871245617005 0 (cons 0 0 (cons 0 168807671445 (cons 0 0 (cons 422042343972 0 nil))))) <|
  .cons 6 8 (cons 0 105171258 (cons 0 0 (cons 0 31264026 (cons 0 0 (cons 77329639 0 nil))))) <|
  .cons 6 9 (cons 0 1217376 (cons 0 0 (cons 0 10072545 (cons 0 0 (cons 0 737641 nil))))) <|
  .cons 7 7 (cons 871245617005 0 (cons 0 0 (cons 0 168807671445 (cons 0 0 (cons 422042343972 0 nil))))) <|
  .cons 7 8 (cons 1217376 0 (cons 0 0 (cons 10072545 0 (cons 0 0 (cons 737641 0 nil))))) <|
  .cons 7 9 (cons 0 105171258 (cons 0 0 (cons 0 31264026 (cons 0 0 (cons 77329639 0 nil))))) <|
  .cons 8 8 (cons 219002 0 (cons 0 0 (cons 0 143471 (cons 0 0 (cons 26067 0 nil))))) <|
  .cons 9 9 (cons 219002 0 (cons 0 0 (cons 0 143471 (cons 0 0 (cons 26067 0 nil))))) <|
  .nil

noncomputable def C1_t : Row := nil
noncomputable def C1_x : Row := nil
noncomputable def C1_p : Row := nil
noncomputable def C1_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 2048 (cons 0 0 (cons 3072 0 (cons 0 0 (cons 0 0 (cons 0 0 (cons 0 1024 nil))))))))), (cons 0 0 (cons 0 0 (cons 0 512 (cons 0 0 (cons 6656 0 (cons 0 0 (cons 0 10752 (cons 0 0 (cons 7680 0 (cons 0 0 (cons 0 3072 nil))))))))))), (cons 0 90 (cons 0 0 (cons 40 0 (cons 0 0 (cons 1140 0 (cons 0 0 (cons 0 1760 (cons 0 0 (cons 670 0 nil))))))))), (cons 0 700 (cons 0 0 (cons 3470 0 (cons 0 0 (cons 0 4510 (cons 0 0 (cons 2290 0 (cons 0 0 (cons 0 550 nil))))))))), (cons 0 0 (cons 45 0 (cons 0 0 (cons 0 40 (cons 0 0 (cons 0 940 (cons 0 0 (cons 1540 0 (cons 0 0 (cons 0 605 nil)))))))))), (cons 0 0 (cons 350 0 (cons 0 0 (cons 0 2605 (cons 0 0 (cons 3780 0 (cons 0 0 (cons 0 2030 (cons 0 0 (cons 510 0 (cons 0 0 (cons 0 5 nil))))))))))))⟩
noncomputable def C1_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 6342656 (cons 0 0 (cons 76800 0 (cons 0 0 (cons 12582912 0 (cons 0 0 (cons 0 25600 nil))))))))), (cons 0 0 (cons 0 0 (cons 0 13644288 (cons 0 0 (cons 66226688 0 (cons 0 0 (cons 0 94640640 (cons 0 0 (cons 63106560 0 (cons 0 0 (cons 0 76800 nil))))))))))), (cons 0 43210 (cons 0 0 (cons 0 4668440 (cons 0 0 (cons 16248660 0 (cons 0 0 (cons 0 11021280 (cons 0 0 (cons 16750 0 nil))))))))), (cons 0 3570780 (cons 0 0 (cons 18559710 0 (cons 0 0 (cons 0 21217390 (cons 0 0 (cons 9068450 0 (cons 0 0 (cons 0 13750 nil))))))))), (cons 0 0 (cons 21605 0 (cons 0 0 (cons 3470360 0 (cons 0 0 (cons 0 13540300 (cons 0 0 (cons 9674340 0 (cons 0 0 (cons 0 15125 nil)))))))))), (cons 0 0 (cons 1785390 0 (cons 0 0 (cons 0 13986405 (cons 0 0 (cons 17896740 0 (cons 0 0 (cons 0 8165950 (cons 0 0 (cons 135630 0 (cons 0 0 (cons 0 125 nil))))))))))))⟩

theorem C1_n : numsOk 27487790694400 16 1 1 (1) nil nil nil C1_t C1_x C1_p = true := by decide +kernel

theorem C1_zok : PD.sixOk 16 640 P1.D P1.zRow C1_z = true := by decide +kernel

theorem C1_lok : PD.sixOk 16 163840 (P1.D * 1 * P1.d ^ 2) (P1.lRow 1 1 0) C1_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C1_1 : checkTen 27487790694400 16 5 33554432 (cst 25 0) 512 20 [2, 2, 1, 1, 8, 8, 512, 512, 2097152, 2097152] [90, 75, 47, 52, 43, 36, 40, 33, 27, 22, 18, 15, 10, 4] C1_t C1_x C1_p C1_z C1_l C1 = true := by decide +kernel

theorem C1_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P1.a (zU P1.gx) (zV P1.gm) (zP P1.gp P1.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P1.a P1.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P1.a P1.gm P1.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P1.a P1.gp P1.gm P1.gx) :=
  PD.modePosW_of_ok (P := P1) (vn := 1) (vd := 1) (k := 0) (M := 640) (M' := 163840) P1_ok (pipeNums_of_ok C1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C1_zok C1_lok C1_1 (by change 25 = 5 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 33554432 * 640 * 163840 * 1 = 27487790694400 * 16 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L1005
