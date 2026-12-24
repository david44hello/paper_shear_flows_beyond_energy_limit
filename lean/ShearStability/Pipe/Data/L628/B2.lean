-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# A wavevector with a weight, B2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def B2 : Form :=
  .cons 0 0 (cons 318258290524476 0 (cons 0 0 (cons 161284217389530 0 (cons 0 0 (cons 0 35207778209817 (cons 0 0 (cons 0 211523111320026 nil))))))) <|
  .cons 0 2 (cons 31675871934988 0 (cons 0 0 (cons 175931055645717 0 (cons 0 0 (cons 0 36305877056390 (cons 0 0 (cons 0 55012919264551 nil))))))) <|
  .cons 0 3 (cons 45650464051054 0 (cons 0 0 (cons 0 462080870123946 (cons 0 0 (cons 780233837360005 0 (cons 0 0 (cons 0 364410330037227 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 236021311129890 (cons 0 0 (cons 528899098639034 0 (cons 0 0 (cons 0 1100174536829093 (cons 0 0 (cons 690537206832955 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 7953489787848 (cons 0 0 (cons 0 175288203084808 (cons 0 0 (cons 501152338075038 0 (cons 0 0 (cons 0 318613745886454 nil)))))))) <|
  .cons 0 6 (cons 0 22345197164971 (cons 0 0 (cons 0 28961051021851 (cons 0 0 (cons 60464130848380 0 (cons 0 0 (cons 0 4450969829851 nil))))))) <|
  .cons 0 7 (cons 30236317346412 0 (cons 0 0 (cons 0 65242259084490 (cons 0 0 (cons 567301206542 0 (cons 0 0 (cons 32409134583334 0 nil))))))) <|
  .cons 0 8 (cons 79730357111 0 (cons 0 0 (cons 0 117720970644 (cons 0 0 (cons 0 49966166362 (cons 0 0 (cons 89720195911 0 nil))))))) <|
  .cons 0 9 (cons 22215063780 0 (cons 0 0 (cons 132178724252 0 (cons 0 0 (cons 0 187795915649 (cons 0 0 (cons 20959395148 0 nil))))))) <|
  .cons 1 1 (cons 318258290524476 0 (cons 0 0 (cons 161284217389530 0 (cons 0 0 (cons 0 35207778209817 (cons 0 0 (cons 0 211523111320026 nil))))))) <|
  .cons 1 2 (cons 0 45650464051054 (cons 0 0 (cons 462080870123946 0 (cons 0 0 (cons 0 780233837360005 (cons 0 0 (cons 364410330037227 0 nil))))))) <|
  .cons 1 3 (cons 31675871934988 0 (cons 0 0 (cons 175931055645717 0 (cons 0 0 (cons 0 36305877056390 (cons 0 0 (cons 0 55012919264551 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 7953489787848 0 (cons 0 0 (cons 175288203084808 0 (cons 0 0 (cons 0 501152338075038 (cons 0 0 (cons 318613745886454 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 236021311129890 (cons 0 0 (cons 528899098639034 0 (cons 0 0 (cons 0 1100174536829093 (cons 0 0 (cons 690537206832955 0 nil)))))))) <|
  .cons 1 6 (cons 0 30236317346412 (cons 0 0 (cons 65242259084490 0 (cons 0 0 (cons 0 567301206542 (cons 0 0 (cons 0 32409134583334 nil))))))) <|
  .cons 1 7 (cons 0 22345197164971 (cons 0 0 (cons 0 28961051021851 (cons 0 0 (cons 60464130848380 0 (cons 0 0 (cons 0 4450969829851 nil))))))) <|
  .cons 1 8 (cons 0 22215063780 (cons 0 0 (cons 0 132178724252 (cons 0 0 (cons 187795915649 0 (cons 0 0 (cons 0 20959395148 nil))))))) <|
  .cons 1 9 (cons 79730357111 0 (cons 0 0 (cons 0 117720970644 (cons 0 0 (cons 0 49966166362 (cons 0 0 (cons 89720195911 0 nil))))))) <|
  .cons 2 2 (cons 0 2116852004645 (cons 0 0 (cons 31655248449409 0 (cons 0 0 (cons 19095074646468 0 (cons 0 0 (cons 0 15353708915602 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 18093631388152 (cons 0 0 (cons 4226155784733 0 (cons 0 0 (cons 0 95596977362061 (cons 0 0 (cons 76634897703618 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 5997159788793 0 (cons 0 0 (cons 6113426241292 0 (cons 0 0 (cons 16433260966926 0 (cons 0 0 (cons 0 24261985427642 nil)))))))) <|
  .cons 2 6 (cons 0 2602861409657 (cons 0 0 (cons 0 3589571726552 (cons 0 0 (cons 14048080070339 0 (cons 0 0 (cons 0 5359548563151 nil))))))) <|
  .cons 2 7 (cons 50264351381 0 (cons 0 0 (cons 0 8598818205880 (cons 0 0 (cons 8085295940526 0 (cons 0 0 (cons 905293770625 0 nil))))))) <|
  .cons 2 8 (cons 2352957297 0 (cons 0 0 (cons 0 17783844050 (cons 0 0 (cons 15632638825 0 (cons 0 0 (cons 1307922876 0 nil))))))) <|
  .cons 2 9 (cons 5902272755 0 (cons 0 0 (cons 14757109282 0 (cons 0 0 (cons 0 44233559946 (cons 0 0 (cons 17371671918 0 nil))))))) <|
  .cons 3 3 (cons 0 2116852004645 (cons 0 0 (cons 31655248449409 0 (cons 0 0 (cons 19095074646468 0 (cons 0 0 (cons 0 15353708915602 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 5997159788793 (cons 0 0 (cons 0 6113426241292 (cons 0 0 (cons 0 16433260966926 (cons 0 0 (cons 24261985427642 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 18093631388152 (cons 0 0 (cons 4226155784733 0 (cons 0 0 (cons 0 95596977362061 (cons 0 0 (cons 76634897703618 0 nil)))))))) <|
  .cons 3 6 (cons 0 50264351381 (cons 0 0 (cons 8598818205880 0 (cons 0 0 (cons 0 8085295940526 (cons 0 0 (cons 0 905293770625 nil))))))) <|
  .cons 3 7 (cons 0 2602861409657 (cons 0 0 (cons 0 3589571726552 (cons 0 0 (cons 14048080070339 0 (cons 0 0 (cons 0 5359548563151 nil))))))) <|
  .cons 3 8 (cons 0 5902272755 (cons 0 0 (cons 0 14757109282 (cons 0 0 (cons 44233559946 0 (cons 0 0 (cons 0 17371671918 nil))))))) <|
  .cons 3 9 (cons 2352957297 0 (cons 0 0 (cons 0 17783844050 (cons 0 0 (cons 15632638825 0 (cons 0 0 (cons 1307922876 0 nil))))))) <|
  .cons 4 4 (cons 0 9750729095550 (cons 0 0 (cons 33125696573382 0 (cons 0 0 (cons 93853415378240 0 (cons 0 0 (cons 0 83364623344782 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 1993146807735 0 (cons 0 0 (cons 0 22563531451227 (cons 0 0 (cons 37376341748326 0 (cons 0 0 (cons 0 18343437398902 nil)))))))) <|
  .cons 4 7 (cons 0 0 (cons 0 643223081588 (cons 0 0 (cons 9553335867562 0 (cons 0 0 (cons 0 29097163231109 (cons 0 0 (cons 21941792491565 0 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 0 1256618074 (cons 0 0 (cons 23351025488 0 (cons 0 0 (cons 0 75541739900 (cons 0 0 (cons 54894566877 0 nil)))))))) <|
  .cons 4 9 (cons 0 0 (cons 0 2804951621 (cons 0 0 (cons 43671103816 0 (cons 0 0 (cons 0 72247365216 (cons 0 0 (cons 34546127739 0 nil)))))))) <|
  .cons 5 5 (cons 0 9750729095550 (cons 0 0 (cons 33125696573382 0 (cons 0 0 (cons 93853415378240 0 (cons 0 0 (cons 0 83364623344782 nil))))))) <|
  .cons 5 6 (cons 0 0 (cons 643223081588 0 (cons 0 0 (cons 0 9553335867562 (cons 0 0 (cons 29097163231109 0 (cons 0 0 (cons 0 21941792491565 nil)))))))) <|
  .cons 5 7 (cons 0 0 (cons 1993146807735 0 (cons 0 0 (cons 0 22563531451227 (cons 0 0 (cons 37376341748326 0 (cons 0 0 (cons 0 18343437398902 nil)))))))) <|
  .cons 5 8 (cons 0 0 (cons 2804951621 0 (cons 0 0 (cons 0 43671103816 (cons 0 0 (cons 72247365216 0 (cons 0 0 (cons 0 34546127739 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 0 1256618074 (cons 0 0 (cons 23351025488 0 (cons 0 0 (cons 0 75541739900 (cons 0 0 (cons 54894566877 0 nil)))))))) <|
  .cons 6 6 (cons 1900937326478 0 (cons 0 0 (cons 0 1567654484436 (cons 0 0 (cons 170940872415 0 (cons 0 0 (cons 1424155354406 0 nil))))))) <|
  .cons 6 8 (cons 0 3415745930 (cons 0 0 (cons 5041263734 0 (cons 0 0 (cons 0 4175331920 (cons 0 0 (cons 1597677537 0 nil))))))) <|
  .cons 6 9 (cons 0 8401818264 (cons 0 0 (cons 7625630219 0 (cons 0 0 (cons 297394380 0 (cons 0 0 (cons 0 7325285192 nil))))))) <|
  .cons 7 7 (cons 1900937326478 0 (cons 0 0 (cons 0 1567654484436 (cons 0 0 (cons 170940872415 0 (cons 0 0 (cons 1424155354406 0 nil))))))) <|
  .cons 7 8 (cons 8401818264 0 (cons 0 0 (cons 0 7625630219 (cons 0 0 (cons 0 297394380 (cons 0 0 (cons 7325285192 0 nil))))))) <|
  .cons 7 9 (cons 0 3415745930 (cons 0 0 (cons 5041263734 0 (cons 0 0 (cons 0 4175331920 (cons 0 0 (cons 1597677537 0 nil))))))) <|
  .cons 8 8 (cons 10823721 0 (cons 0 0 (cons 0 12057651 (cons 0 0 (cons 1615169 0 (cons 0 0 (cons 7922384 0 nil))))))) <|
  .cons 9 9 (cons 10823721 0 (cons 0 0 (cons 0 12057651 (cons 0 0 (cons 1615169 0 (cons 0 0 (cons 7922384 0 nil))))))) <|
  .nil

noncomputable def B2_t : Row := (cons 0 0 (cons 0 1807597116063744 nil))
noncomputable def B2_x : Row := (cons 7729783504896 0 (cons 0 0 (cons 0 18671978151936 (cons 0 0 (cons 0 118641575067648 (cons 0 0 (cons 1365700528570368 0 (cons 0 0 (cons 0 4402579302776832 (cons 0 0 (cons 6510235185315840 0 (cons 0 0 (cons 0 4582975538724864 (cons 0 0 (cons 1245516099747840 0 nil)))))))))))))))
noncomputable def B2_p : Row := (cons 10167320051712 0 (cons 0 0 (cons 125632254050304 0 (cons 0 0 (cons 0 1213987150626816 (cons 0 0 (cons 5851007391105024 0 (cons 0 0 (cons 0 14783235518103552 (cons 0 0 (cons 19634374985121792 0 (cons 0 0 (cons 0 12954876244918272 (cons 0 0 (cons 3352193261371392 0 nil)))))))))))))))
noncomputable def B2_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 122 0 (cons 0 0 (cons 0 576 (cons 0 0 (cons 734 0 (cons 0 0 (cons 0 304 (cons 0 0 (cons 24 0 nil))))))))))), (cons 0 0 (cons 0 0 (cons 40 0 (cons 0 0 (cons 0 522 (cons 0 0 (cons 1088 0 (cons 0 0 (cons 0 858 (cons 0 0 (cons 252 0 nil))))))))))), (cons 116 0 (cons 0 0 (cons 0 114 (cons 0 0 (cons 0 1014 (cons 0 0 (cons 1618 0 (cons 0 0 (cons 0 606 nil))))))))), (cons 258 0 (cons 0 0 (cons 0 1652 (cons 0 0 (cons 3348 0 (cons 0 0 (cons 0 2912 (cons 0 0 (cons 958 0 nil))))))))), (cons 0 0 (cons 0 58 (cons 0 0 (cons 116 0 (cons 0 0 (cons 749 0 (cons 0 0 (cons 0 1324 (cons 0 0 (cons 515 0 (cons 0 0 (cons 2 0 nil)))))))))))), (cons 0 0 (cons 0 129 (cons 0 0 (cons 1249 0 (cons 0 0 (cons 0 2877 (cons 0 0 (cons 2684 0 (cons 0 0 (cons 0 948 (cons 0 0 (cons 21 0 nil))))))))))))⟩
noncomputable def B2_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 40090 0 (cons 0 0 (cons 0 321942 (cons 0 0 (cons 738340 0 (cons 0 0 (cons 0 810926 (cons 0 0 (cons 456330 0 (cons 0 0 (cons 0 103572 nil))))))))))))), (cons 0 0 (cons 0 0 (cons 0 29062 (cons 0 0 (cons 153708 0 (cons 0 0 (cons 0 327050 (cons 0 0 (cons 321528 0 (cons 0 0 (cons 0 133548 (cons 0 0 (cons 9864 0 nil))))))))))))), (cons 108898 0 (cons 0 0 (cons 0 671580 (cons 0 0 (cons 1329606 0 (cons 0 0 (cons 0 1476514 (cons 0 0 (cons 882264 0 (cons 0 0 (cons 0 186594 nil))))))))))), (cons 0 13346 (cons 0 0 (cons 0 281854 (cons 0 0 (cons 1384272 0 (cons 0 0 (cons 0 2006220 (cons 0 0 (cons 1168742 0 (cons 0 0 (cons 0 268794 nil))))))))))), (cons 0 0 (cons 0 54449 (cons 0 0 (cons 511858 0 (cons 0 0 (cons 0 1464021 (cons 0 0 (cons 2118391 0 (cons 0 0 (cons 0 1491137 (cons 0 0 (cons 398269 0 (cons 0 0 (cons 0 8631 nil)))))))))))))), (cons 0 0 (cons 6673 0 (cons 0 0 (cons 140831 0 (cons 0 0 (cons 0 733108 (cons 0 0 (cons 1159403 0 (cons 0 0 (cons 0 770649 (cons 0 0 (cons 210948 0 (cons 0 0 (cons 822 0 nil))))))))))))))⟩

theorem B2_n : numsOk 10995116277760 1 5 411 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B2_t B2_x B2_p = true := by decide +kernel

theorem B2_zok : PD.sixOk 1 128 P2.D P2.zRow B2_z = true := by decide +kernel

theorem B2_lok : PD.sixOk 1 52608 (P2.D * 411 * P2.d ^ 2) (P2.lRow 5 411 1) B2_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B2_1 : checkTen 10995116277760 1 1 67108864 (cst 1 0) 512 24 [1, 1, 4, 4, 4, 4, 16, 16, 8192, 8192] [11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 2] B2_t B2_x B2_p B2_z B2_l B2 = true := by decide +kernel

theorem B2_pos : ModePosW ((5 : ℕ) / (411 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P2.a (zU P2.gx) (zV P2.gm) (zP P2.gp P2.gm)
    (lU ((5 : ℕ) / (411 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P2.a P2.gx) (lV ((5 : ℕ) / (411 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P2.a P2.gm P2.gx) (lP ((5 : ℕ) / (411 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P2.a P2.gp P2.gm P2.gx) :=
  PD.modePosW_of_ok (P := P2) (vn := 5) (vd := 411) (k := 1) (M := 128) (M' := 52608) P2_ok (pipeNums_of_ok B2_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B2_zok B2_lok B2_1 (by change 1 = 1 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 67108864 * 128 * 52608 * 5 = 10995116277760 * 1 ^ 2 * 411; norm_num)

end ShearStability.Cert.PipeData.L628
