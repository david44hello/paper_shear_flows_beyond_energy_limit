-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# A wavevector with a weight, B1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def B1 : Form :=
  .cons 0 0 (cons 14478692146866808832 0 (cons 0 0 (cons 7841606450075049984 0 (cons 0 0 (cons 75269861432430215168 0 (cons 0 0 (cons 0 59087471184080838656 nil))))))) <|
  .cons 0 2 (cons 12824808903469488128 0 (cons 0 0 (cons 51552325842793357312 0 (cons 0 0 (cons 101577223651473915904 0 (cons 0 0 (cons 0 65662200816601612288 nil))))))) <|
  .cons 0 3 (cons 91806163301674024960 0 (cons 0 0 (cons 0 761952112589886717952 (cons 0 0 (cons 1351521515074385870848 0 (cons 0 0 (cons 0 698349212023611195392 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 16694309426588753920 (cons 0 0 (cons 15083120216645093376 0 (cons 0 0 (cons 0 48237268798753046528 (cons 0 0 (cons 30017966425218572288 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2238502350928139776 0 (cons 0 0 (cons 0 9772227924768391168 (cons 0 0 (cons 14676847869975091200 0 (cons 0 0 (cons 0 7477226305671888896 nil)))))))) <|
  .cons 0 6 (cons 41059376273512904 0 (cons 0 0 (cons 481025526568500800 0 (cons 0 0 (cons 0 800898764693103104 (cons 0 0 (cons 277836052065779040 0 nil))))))) <|
  .cons 0 7 (cons 0 40346890028075128 (cons 0 0 (cons 77893015735961264 0 (cons 0 0 (cons 96551082208223072 0 (cons 0 0 (cons 0 117469327270391072 nil))))))) <|
  .cons 0 8 (cons 0 4055185977358 (cons 0 0 (cons 0 43228606511945 (cons 0 0 (cons 116211706797790 0 (cons 0 0 (cons 0 70531592842062 nil))))))) <|
  .cons 0 9 (cons 222594385332 0 (cons 0 0 (cons 0 40574163485084 (cons 0 0 (cons 59969328300874 0 (cons 0 0 (cons 0 20368325829390 nil))))))) <|
  .cons 1 1 (cons 14478692146866808832 0 (cons 0 0 (cons 7841606450075049984 0 (cons 0 0 (cons 75269861432430215168 0 (cons 0 0 (cons 0 59087471184080838656 nil))))))) <|
  .cons 1 2 (cons 0 91806163301674024960 (cons 0 0 (cons 761952112589886717952 0 (cons 0 0 (cons 0 1351521515074385870848 (cons 0 0 (cons 698349212023611195392 0 nil))))))) <|
  .cons 1 3 (cons 12824808903469488128 0 (cons 0 0 (cons 51552325842793357312 0 (cons 0 0 (cons 101577223651473915904 0 (cons 0 0 (cons 0 65662200816601612288 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2238502350928139776 (cons 0 0 (cons 9772227924768391168 0 (cons 0 0 (cons 0 14676847869975091200 (cons 0 0 (cons 7477226305671888896 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 16694309426588753920 (cons 0 0 (cons 15083120216645093376 0 (cons 0 0 (cons 0 48237268798753046528 (cons 0 0 (cons 30017966425218572288 0 nil)))))))) <|
  .cons 1 6 (cons 40346890028075128 0 (cons 0 0 (cons 0 77893015735961264 (cons 0 0 (cons 0 96551082208223072 (cons 0 0 (cons 117469327270391072 0 nil))))))) <|
  .cons 1 7 (cons 41059376273512904 0 (cons 0 0 (cons 481025526568500800 0 (cons 0 0 (cons 0 800898764693103104 (cons 0 0 (cons 277836052065779040 0 nil))))))) <|
  .cons 1 8 (cons 0 222594385332 (cons 0 0 (cons 40574163485084 0 (cons 0 0 (cons 0 59969328300874 (cons 0 0 (cons 20368325829390 0 nil))))))) <|
  .cons 1 9 (cons 0 4055185977358 (cons 0 0 (cons 0 43228606511945 (cons 0 0 (cons 116211706797790 0 (cons 0 0 (cons 0 70531592842062 nil))))))) <|
  .cons 2 2 (cons 0 49124157826830811136 (cons 0 0 (cons 12722384003880642560 0 (cons 0 0 (cons 1092301221466096140288 0 (cons 0 0 (cons 0 637276192159991201792 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 1175260420321299968 (cons 0 0 (cons 0 43625062783922946048 (cons 0 0 (cons 22807614511422013440 0 (cons 0 0 (cons 0 6103160575627001856 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 3351630577468447232 0 (cons 0 0 (cons 0 10336593509938927616 (cons 0 0 (cons 64642058519594795008 0 (cons 0 0 (cons 0 54643505224871124992 nil)))))))) <|
  .cons 2 6 (cons 342765671373254784 0 (cons 0 0 (cons 0 827124047040362624 (cons 0 0 (cons 837230455381804160 0 (cons 0 0 (cons 0 368125802958012608 nil))))))) <|
  .cons 2 7 (cons 94026885144925936 0 (cons 0 0 (cons 0 147637684028565248 (cons 0 0 (cons 74513901509546016 0 (cons 0 0 (cons 30104337607304168 0 nil))))))) <|
  .cons 2 8 (cons 0 14846043743087 (cons 0 0 (cons 46997558329081 0 (cons 0 0 (cons 0 55713626002919 (cons 0 0 (cons 17778193886571 0 nil))))))) <|
  .cons 2 9 (cons 0 29440223829315 (cons 0 0 (cons 73150985345873 0 (cons 0 0 (cons 0 77686458401056 (cons 0 0 (cons 38803888950742 0 nil))))))) <|
  .cons 3 3 (cons 0 49124157826830811136 (cons 0 0 (cons 12722384003880642560 0 (cons 0 0 (cons 1092301221466096140288 0 (cons 0 0 (cons 0 637276192159991201792 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 3351630577468447232 (cons 0 0 (cons 10336593509938927616 0 (cons 0 0 (cons 0 64642058519594795008 (cons 0 0 (cons 54643505224871124992 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 1175260420321299968 (cons 0 0 (cons 0 43625062783922946048 (cons 0 0 (cons 22807614511422013440 0 (cons 0 0 (cons 0 6103160575627001856 nil)))))))) <|
  .cons 3 6 (cons 0 94026885144925936 (cons 0 0 (cons 147637684028565248 0 (cons 0 0 (cons 0 74513901509546016 (cons 0 0 (cons 0 30104337607304168 nil))))))) <|
  .cons 3 7 (cons 342765671373254784 0 (cons 0 0 (cons 0 827124047040362624 (cons 0 0 (cons 837230455381804160 0 (cons 0 0 (cons 0 368125802958012608 nil))))))) <|
  .cons 3 8 (cons 29440223829315 0 (cons 0 0 (cons 0 73150985345873 (cons 0 0 (cons 77686458401056 0 (cons 0 0 (cons 0 38803888950742 nil))))))) <|
  .cons 3 9 (cons 0 14846043743087 (cons 0 0 (cons 46997558329081 0 (cons 0 0 (cons 0 55713626002919 (cons 0 0 (cons 17778193886571 0 nil))))))) <|
  .cons 4 4 (cons 0 964057958137013760 (cons 0 0 (cons 4684369238129792000 0 (cons 0 0 (cons 2850591661389924352 0 (cons 0 0 (cons 0 2374857122247248384 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 0 37297399877929840 (cons 0 0 (cons 141056892826100416 0 (cons 0 0 (cons 0 122495930480277248 (cons 0 0 (cons 18621347493173976 0 nil)))))))) <|
  .cons 4 7 (cons 0 0 (cons 0 48180520074681240 (cons 0 0 (cons 19881516846668336 0 (cons 0 0 (cons 87657255869749120 0 (cons 0 0 (cons 0 64273753179460536 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 0 191129551775 (cons 0 0 (cons 0 9722200123754 (cons 0 0 (cons 21234130819819 0 (cons 0 0 (cons 0 11087610738100 nil)))))))) <|
  .cons 4 9 (cons 0 0 (cons 7176184623329 0 (cons 0 0 (cons 0 21439185346988 (cons 0 0 (cons 15290481714541 0 (cons 0 0 (cons 0 1136585818945 nil)))))))) <|
  .cons 5 5 (cons 0 964057958137013760 (cons 0 0 (cons 4684369238129792000 0 (cons 0 0 (cons 2850591661389924352 0 (cons 0 0 (cons 0 2374857122247248384 nil))))))) <|
  .cons 5 6 (cons 0 0 (cons 48180520074681240 0 (cons 0 0 (cons 0 19881516846668336 (cons 0 0 (cons 0 87657255869749120 (cons 0 0 (cons 64273753179460536 0 nil)))))))) <|
  .cons 5 7 (cons 0 0 (cons 0 37297399877929840 (cons 0 0 (cons 141056892826100416 0 (cons 0 0 (cons 0 122495930480277248 (cons 0 0 (cons 18621347493173976 0 nil)))))))) <|
  .cons 5 8 (cons 0 0 (cons 0 7176184623329 (cons 0 0 (cons 21439185346988 0 (cons 0 0 (cons 0 15290481714541 (cons 0 0 (cons 1136585818945 0 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 0 191129551775 (cons 0 0 (cons 0 9722200123754 (cons 0 0 (cons 21234130819819 0 (cons 0 0 (cons 0 11087610738100 nil)))))))) <|
  .cons 6 6 (cons 2412045539517182 0 (cons 0 0 (cons 0 861671514744484 (cons 0 0 (cons 554826831806783 0 (cons 0 0 (cons 0 494081918199222 nil))))))) <|
  .cons 6 8 (cons 0 393527400272 (cons 0 0 (cons 112588838690 0 (cons 0 0 (cons 496617088364 0 (cons 0 0 (cons 0 157107713902 nil))))))) <|
  .cons 6 9 (cons 0 325322635804 (cons 0 0 (cons 135645023115 0 (cons 0 0 (cons 183640757711 0 (cons 0 0 (cons 0 164114514195 nil))))))) <|
  .cons 7 7 (cons 2412045539517182 0 (cons 0 0 (cons 0 861671514744484 (cons 0 0 (cons 554826831806783 0 (cons 0 0 (cons 0 494081918199222 nil))))))) <|
  .cons 7 8 (cons 325322635804 0 (cons 0 0 (cons 0 135645023115 (cons 0 0 (cons 0 183640757711 (cons 0 0 (cons 164114514195 0 nil))))))) <|
  .cons 7 9 (cons 0 393527400272 (cons 0 0 (cons 112588838690 0 (cons 0 0 (cons 496617088364 0 (cons 0 0 (cons 0 157107713902 nil))))))) <|
  .cons 8 8 (cons 28175824 0 (cons 0 0 (cons 0 4821671 (cons 0 0 (cons 0 71552180 (cons 0 0 (cons 57513061 0 nil))))))) <|
  .cons 9 9 (cons 28175824 0 (cons 0 0 (cons 0 4821671 (cons 0 0 (cons 0 71552180 (cons 0 0 (cons 57513061 0 nil))))))) <|
  .nil

noncomputable def B1_t : Row := (cons 0 0 (cons 0 2363489084444036300800 nil))
noncomputable def B1_x : Row := (cons 80206294613701427200 0 (cons 0 0 (cons 0 234857662813883596800 (cons 0 0 (cons 0 1015128948195354214400 (cons 0 0 (cons 13619400284414830182400 0 (cons 0 0 (cons 0 44531813237667345203200 (cons 0 0 (cons 65776518635438945075200 0 (cons 0 0 (cons 0 46089425609942263398400 (cons 0 0 (cons 12461178474055126220800 0 nil)))))))))))))))
noncomputable def B1_p : Row := (cons 421180813921484800 0 (cons 0 0 (cons 5433334633909452800 0 (cons 0 0 (cons 0 52358632045543424000 (cons 0 0 (cons 251002704295572275200 0 (cons 0 0 (cons 0 630067761261209190400 (cons 0 0 (cons 831797170512959897600 0 (cons 0 0 (cons 0 545985116928946995200 (cons 0 0 (cons 140660374794508697600 0 nil)))))))))))))))
noncomputable def B1_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 2048 (cons 0 0 (cons 3072 0 (cons 0 0 (cons 0 0 (cons 0 0 (cons 0 1024 nil))))))))), (cons 0 0 (cons 0 0 (cons 0 512 (cons 0 0 (cons 6656 0 (cons 0 0 (cons 0 10752 (cons 0 0 (cons 7680 0 (cons 0 0 (cons 0 3072 nil))))))))))), (cons 0 90 (cons 0 0 (cons 40 0 (cons 0 0 (cons 1140 0 (cons 0 0 (cons 0 1760 (cons 0 0 (cons 670 0 nil))))))))), (cons 0 700 (cons 0 0 (cons 3470 0 (cons 0 0 (cons 0 4510 (cons 0 0 (cons 2290 0 (cons 0 0 (cons 0 550 nil))))))))), (cons 0 0 (cons 45 0 (cons 0 0 (cons 0 40 (cons 0 0 (cons 0 940 (cons 0 0 (cons 1540 0 (cons 0 0 (cons 0 605 nil)))))))))), (cons 0 0 (cons 350 0 (cons 0 0 (cons 0 2605 (cons 0 0 (cons 3780 0 (cons 0 0 (cons 0 2030 (cons 0 0 (cons 510 0 (cons 0 0 (cons 0 5 nil))))))))))))⟩
noncomputable def B1_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 9701376 (cons 0 0 (cons 47098880 0 (cons 0 0 (cons 0 101613568 (cons 0 0 (cons 120888320 0 (cons 0 0 (cons 0 70533120 (cons 0 0 (cons 20152320 0 nil))))))))))))), (cons 0 0 (cons 0 0 (cons 0 209408 (cons 0 0 (cons 32639488 0 (cons 0 0 (cons 0 74488320 (cons 0 0 (cons 69824000 0 (cons 0 0 (cons 0 6794240 nil))))))))))), (cons 0 4635210 (cons 0 0 (cons 21343272 0 (cons 0 0 (cons 0 18634796 (cons 0 0 (cons 5373472 0 (cons 0 0 (cons 1538670 0 (cons 0 0 (cons 0 4452928 nil))))))))))), (cons 0 2980380 (cons 0 0 (cons 23080862 0 (cons 0 0 (cons 0 36494318 (cons 0 0 (cons 28092450 0 (cons 0 0 (cons 0 13267574 (cons 0 0 (cons 4395200 0 nil))))))))))), (cons 0 0 (cons 2317605 0 (cons 0 0 (cons 0 15914440 (cons 0 0 (cons 28345300 0 (cons 0 0 (cons 0 28439260 (cons 0 0 (cons 16647275 0 (cons 0 0 (cons 0 3378400 (cons 0 0 (cons 32800 0 nil)))))))))))))), (cons 0 0 (cons 1490190 0 (cons 0 0 (cons 0 13428805 (cons 0 0 (cons 23800740 0 (cons 0 0 (cons 0 24434750 (cons 0 0 (cons 14206830 0 (cons 0 0 (cons 0 3968925 nil))))))))))))⟩

theorem B1_n : numsOk 3518437208883200 16 1 82 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B1_t B1_x B1_p = true := by decide +kernel

theorem B1_zok : PD.sixOk 16 640 P1.D P1.zRow B1_z = true := by decide +kernel

theorem B1_lok : PD.sixOk 16 13434880 (P1.D * 82 * P1.d ^ 2) (P1.lRow 1 82 1) B1_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B1_1 : checkTen 3518437208883200 16 5 4294967296 (cst 25 0) 512 24 [2, 2, 1, 1, 8, 8, 512, 512, 8388608, 8388608] [20, 16, 18, 15, 16, 18, 15, 16, 13, 14, 15, 12, 13, 14, 11, 12, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5] B1_t B1_x B1_p B1_z B1_l B1 = true := by decide +kernel

theorem B1_pos : ModePosW ((1 : ℕ) / (82 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P1.a (zU P1.gx) (zV P1.gm) (zP P1.gp P1.gm)
    (lU ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P1.a P1.gx) (lV ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P1.a P1.gm P1.gx) (lP ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P1.a P1.gp P1.gm P1.gx) :=
  PD.modePosW_of_ok (P := P1) (vn := 1) (vd := 82) (k := 1) (M := 640) (M' := 13434880) P1_ok (pipeNums_of_ok B1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B1_zok B1_lok B1_1 (by change 25 = 5 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 4294967296 * 640 * 13434880 * 1 = 3518437208883200 * 16 ^ 2 * 82; norm_num)

end ShearStability.Cert.PipeData.L1005
