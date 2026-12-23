-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# A wavevector with a weight, B4
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def B4 : Form :=
  .cons 0 0 (cons 87693913061397952 0 (cons 0 0 (cons 0 11205959813901656 (cons 0 0 (cons 102815767010024064 0 (cons 0 0 (cons 0 120723595374644384 nil))))))) <|
  .cons 0 2 (cons 36560468651395176 0 (cons 0 0 (cons 191260875091691968 0 (cons 0 0 (cons 88170147672196496 0 (cons 0 0 (cons 0 168582631161358016 nil))))))) <|
  .cons 0 3 (cons 63722638868378288 0 (cons 0 0 (cons 0 524046384408644544 (cons 0 0 (cons 837562577237507200 0 (cons 0 0 (cons 0 375655734531597184 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 69354893780307864 (cons 0 0 (cons 116475662334520912 0 (cons 0 0 (cons 0 228060359879405280 (cons 0 0 (cons 152075570713997984 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 12610540931786574 (cons 0 0 (cons 0 38360516580436512 (cons 0 0 (cons 162836529365491424 0 (cons 0 0 (cons 0 111845461341289392 nil)))))))) <|
  .cons 0 6 (cons 2080222614760827 0 (cons 0 0 (cons 0 617290587072812 (cons 0 0 (cons 0 1579875207849582 (cons 0 0 (cons 0 420064142377602 nil))))))) <|
  .cons 0 7 (cons 0 1752992964030626 (cons 0 0 (cons 5766437220758754 0 (cons 0 0 (cons 0 1999926483322110 (cons 0 0 (cons 0 1725762859314718 nil))))))) <|
  .cons 0 8 (cons 0 1321202638702 (cons 0 0 (cons 3349755010144 0 (cons 0 0 (cons 0 1333808371157 (cons 0 0 (cons 0 629304273630 nil))))))) <|
  .cons 0 9 (cons 0 747176803822 (cons 0 0 (cons 0 1027652216005 (cons 0 0 (cons 1507361643058 0 (cons 0 0 (cons 560308468693 0 nil))))))) <|
  .cons 1 1 (cons 87693913061397952 0 (cons 0 0 (cons 0 11205959813901656 (cons 0 0 (cons 102815767010024064 0 (cons 0 0 (cons 0 120723595374644384 nil))))))) <|
  .cons 1 2 (cons 0 63722638868378288 (cons 0 0 (cons 524046384408644544 0 (cons 0 0 (cons 0 837562577237507200 (cons 0 0 (cons 375655734531597184 0 nil))))))) <|
  .cons 1 3 (cons 36560468651395176 0 (cons 0 0 (cons 191260875091691968 0 (cons 0 0 (cons 88170147672196496 0 (cons 0 0 (cons 0 168582631161358016 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 12610540931786574 0 (cons 0 0 (cons 38360516580436512 0 (cons 0 0 (cons 0 162836529365491424 (cons 0 0 (cons 111845461341289392 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 69354893780307864 (cons 0 0 (cons 116475662334520912 0 (cons 0 0 (cons 0 228060359879405280 (cons 0 0 (cons 152075570713997984 0 nil)))))))) <|
  .cons 1 6 (cons 1752992964030626 0 (cons 0 0 (cons 0 5766437220758754 (cons 0 0 (cons 1999926483322110 0 (cons 0 0 (cons 1725762859314718 0 nil))))))) <|
  .cons 1 7 (cons 2080222614760827 0 (cons 0 0 (cons 0 617290587072812 (cons 0 0 (cons 0 1579875207849582 (cons 0 0 (cons 0 420064142377602 nil))))))) <|
  .cons 1 8 (cons 747176803822 0 (cons 0 0 (cons 1027652216005 0 (cons 0 0 (cons 0 1507361643058 (cons 0 0 (cons 0 560308468693 nil))))))) <|
  .cons 1 9 (cons 0 1321202638702 (cons 0 0 (cons 3349755010144 0 (cons 0 0 (cons 0 1333808371157 (cons 0 0 (cons 0 629304273630 nil))))))) <|
  .cons 2 2 (cons 0 12003409020862076 (cons 0 0 (cons 206863369128911360 0 (cons 0 0 (cons 65062586903171608 0 (cons 0 0 (cons 0 68403392393334968 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 22148868559775720 (cons 0 0 (cons 12146780501381452 0 (cons 0 0 (cons 0 152174765963483936 (cons 0 0 (cons 121167661131558496 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 1731840667821790 (cons 0 0 (cons 26379094952073984 0 (cons 0 0 (cons 25517128671403160 0 (cons 0 0 (cons 0 44741266520778928 nil)))))))) <|
  .cons 2 6 (cons 580429483542198 0 (cons 0 0 (cons 63278505475495 0 (cons 0 0 (cons 0 2354223593042084 (cons 0 0 (cons 943041013303508 0 nil))))))) <|
  .cons 2 7 (cons 73032119563263 0 (cons 0 0 (cons 3576647059231266 0 (cons 0 0 (cons 0 4369017842548682 (cons 0 0 (cons 401794110449738 0 nil))))))) <|
  .cons 2 8 (cons 0 66564555882 (cons 0 0 (cons 2077905810679 0 (cons 0 0 (cons 0 3066087801029 (cons 0 0 (cons 839570049924 0 nil))))))) <|
  .cons 2 9 (cons 0 361787934292 (cons 0 0 (cons 0 689169767839 (cons 0 0 (cons 2033467926337 0 (cons 0 0 (cons 0 442010403678 nil))))))) <|
  .cons 3 3 (cons 0 12003409020862076 (cons 0 0 (cons 206863369128911360 0 (cons 0 0 (cons 65062586903171608 0 (cons 0 0 (cons 0 68403392393334968 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 1731840667821790 0 (cons 0 0 (cons 0 26379094952073984 (cons 0 0 (cons 0 25517128671403160 (cons 0 0 (cons 44741266520778928 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 22148868559775720 (cons 0 0 (cons 12146780501381452 0 (cons 0 0 (cons 0 152174765963483936 (cons 0 0 (cons 121167661131558496 0 nil)))))))) <|
  .cons 3 6 (cons 0 73032119563263 (cons 0 0 (cons 0 3576647059231266 (cons 0 0 (cons 4369017842548682 0 (cons 0 0 (cons 0 401794110449738 nil))))))) <|
  .cons 3 7 (cons 580429483542198 0 (cons 0 0 (cons 63278505475495 0 (cons 0 0 (cons 0 2354223593042084 (cons 0 0 (cons 943041013303508 0 nil))))))) <|
  .cons 3 8 (cons 361787934292 0 (cons 0 0 (cons 689169767839 0 (cons 0 0 (cons 0 2033467926337 (cons 0 0 (cons 442010403678 0 nil))))))) <|
  .cons 3 9 (cons 0 66564555882 (cons 0 0 (cons 2077905810679 0 (cons 0 0 (cons 0 3066087801029 (cons 0 0 (cons 839570049924 0 nil))))))) <|
  .cons 4 4 (cons 0 3549148174878544 (cons 0 0 (cons 13585591533249506 0 (cons 0 0 (cons 19083410315297248 0 (cons 0 0 (cons 0 19418682506045952 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 0 219777672963491 (cons 0 0 (cons 1389581377503747 0 (cons 0 0 (cons 0 3190747318485878 (cons 0 0 (cons 2288596378531356 0 nil)))))))) <|
  .cons 4 7 (cons 0 0 (cons 300886498869822 0 (cons 0 0 (cons 0 154012298107657 (cons 0 0 (cons 0 147300482013702 (cons 0 0 (cons 0 181588058850851 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 198006197056 0 (cons 0 0 (cons 0 121280575764 (cons 0 0 (cons 148014176569 0 (cons 0 0 (cons 0 307546714397 nil)))))))) <|
  .cons 4 9 (cons 0 0 (cons 21452226259 0 (cons 0 0 (cons 0 581224827352 (cons 0 0 (cons 1735752766777 0 (cons 0 0 (cons 0 1287624160674 nil)))))))) <|
  .cons 5 5 (cons 0 3549148174878544 (cons 0 0 (cons 13585591533249506 0 (cons 0 0 (cons 19083410315297248 0 (cons 0 0 (cons 0 19418682506045952 nil))))))) <|
  .cons 5 6 (cons 0 0 (cons 0 300886498869822 (cons 0 0 (cons 154012298107657 0 (cons 0 0 (cons 147300482013702 0 (cons 0 0 (cons 181588058850851 0 nil)))))))) <|
  .cons 5 7 (cons 0 0 (cons 0 219777672963491 (cons 0 0 (cons 1389581377503747 0 (cons 0 0 (cons 0 3190747318485878 (cons 0 0 (cons 2288596378531356 0 nil)))))))) <|
  .cons 5 8 (cons 0 0 (cons 0 21452226259 (cons 0 0 (cons 581224827352 0 (cons 0 0 (cons 0 1735752766777 (cons 0 0 (cons 1287624160674 0 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 198006197056 0 (cons 0 0 (cons 0 121280575764 (cons 0 0 (cons 148014176569 0 (cons 0 0 (cons 0 307546714397 nil)))))))) <|
  .cons 6 6 (cons 35443376491925 0 (cons 0 0 (cons 0 25783461169608 (cons 0 0 (cons 0 5673250917729 (cons 0 0 (cons 38108743619533 0 nil))))))) <|
  .cons 6 8 (cons 0 15354815405 (cons 0 0 (cons 20065674518 0 (cons 0 0 (cons 0 18142973743 (cons 0 0 (cons 2591240324 0 nil))))))) <|
  .cons 6 9 (cons 0 39704084872 (cons 0 0 (cons 30676364142 0 (cons 0 0 (cons 8059632871 0 (cons 0 0 (cons 0 43315056748 nil))))))) <|
  .cons 7 7 (cons 35443376491925 0 (cons 0 0 (cons 0 25783461169608 (cons 0 0 (cons 0 5673250917729 (cons 0 0 (cons 38108743619533 0 nil))))))) <|
  .cons 7 8 (cons 39704084872 0 (cons 0 0 (cons 0 30676364142 (cons 0 0 (cons 0 8059632871 (cons 0 0 (cons 43315056748 0 nil))))))) <|
  .cons 7 9 (cons 0 15354815405 (cons 0 0 (cons 20065674518 0 (cons 0 0 (cons 0 18142973743 (cons 0 0 (cons 2591240324 0 nil))))))) <|
  .cons 8 8 (cons 12791392 0 (cons 0 0 (cons 0 11644032 (cons 0 0 (cons 938443 0 (cons 0 0 (cons 10680560 0 nil))))))) <|
  .cons 9 9 (cons 12791392 0 (cons 0 0 (cons 0 11644032 (cons 0 0 (cons 938443 0 (cons 0 0 (cons 10680560 0 nil))))))) <|
  .nil

noncomputable def B4_t : Row := (cons 0 0 (cons 0 2308094809027379200 nil))
noncomputable def B4_x : Row := (cons 19581614895923200 0 (cons 0 0 (cons 0 57338296585420800 (cons 0 0 (cons 0 247834215868006400 (cons 0 0 (cons 3325048897562214400 0 (cons 0 0 (cons 0 10872024716227379200 (cons 0 0 (cons 16058720369980211200 0 (cons 0 0 (cons 0 11252301174302310400 (cons 0 0 (cons 3042279900892364800 0 nil)))))))))))))))
noncomputable def B4_p : Row := (cons 1645237554380800 0 (cons 0 0 (cons 21223963413708800 0 (cons 0 0 (cons 0 204525906427904000 (cons 0 0 (cons 980479313654579200 0 (cons 0 0 (cons 0 2461202192426598400 (cons 0 0 (cons 3249207697316249600 0 (cons 0 0 (cons 0 2132754363003699200 (cons 0 0 (cons 549454589041049600 0 nil)))))))))))))))
noncomputable def B4_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 2752 (cons 0 0 (cons 15872 0 (cons 0 0 (cons 0 24256 (cons 0 0 (cons 14016 0 (cons 0 0 (cons 0 2880 nil))))))))))), (cons 0 0 (cons 0 0 (cons 256 0 (cons 0 0 (cons 5088 0 (cons 0 0 (cons 0 15968 (cons 0 0 (cons 16192 0 (cons 0 0 (cons 0 5568 nil))))))))))), (cons 0 730 (cons 0 0 (cons 2400 0 (cons 0 0 (cons 0 880 (cons 0 0 (cons 0 1460 (cons 0 0 (cons 670 0 nil))))))))), (cons 0 810 (cons 0 0 (cons 6680 0 (cons 0 0 (cons 0 16590 (cons 0 0 (cons 16230 0 (cons 0 0 (cons 0 5510 nil))))))))), (cons 0 0 (cons 365 0 (cons 0 0 (cons 0 2015 (cons 0 0 (cons 1560 0 (cons 0 0 (cons 330 0 (cons 0 0 (cons 0 165 (cons 0 0 (cons 0 75 nil)))))))))))), (cons 0 0 (cons 405 0 (cons 0 0 (cons 0 4990 (cons 0 0 (cons 14090 0 (cons 0 0 (cons 0 14825 (cons 0 0 (cons 5465 0 (cons 0 0 (cons 0 145 nil))))))))))))⟩
noncomputable def B4_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 1680576 (cons 0 0 (cons 17635584 0 (cons 0 0 (cons 0 45902528 (cons 0 0 (cons 56779200 0 (cons 0 0 (cons 0 35758400 (cons 0 0 (cons 9131520 0 nil))))))))))))), (cons 0 0 (cons 0 0 (cons 3868416 0 (cons 0 0 (cons 0 24284448 (cons 0 0 (cons 52975264 0 (cons 0 0 (cons 0 55234240 (cons 0 0 (cons 27570240 0 (cons 0 0 (cons 0 4723200 nil))))))))))))), (cons 0 1500250 (cons 0 0 (cons 12736816 0 (cons 0 0 (cons 0 34006112 (cons 0 0 (cons 42627212 0 (cons 0 0 (cons 0 25014898 (cons 0 0 (cons 5383792 0 nil))))))))))), (cons 749430 0 (cons 0 0 (cons 1086152 0 (cons 0 0 (cons 0 14796062 (cons 0 0 (cons 22911126 0 (cons 0 0 (cons 0 12825446 (cons 0 0 (cons 2988080 0 nil))))))))))), (cons 0 0 (cons 750125 0 (cons 0 0 (cons 0 9225855 (cons 0 0 (cons 31114520 0 (cons 0 0 (cons 0 47232510 (cons 0 0 (cons 33386675 0 (cons 0 0 (cons 0 9202275 (cons 0 0 (cons 237800 0 nil)))))))))))))), (cons 0 0 (cons 0 374715 (cons 0 0 (cons 542290 0 (cons 0 0 (cons 2599010 0 (cons 0 0 (cons 0 3776145 (cons 0 0 (cons 1171145 0 (cons 0 0 (cons 0 151225 (cons 0 0 (cons 0 123000 nil))))))))))))))⟩

theorem B4_n : numsOk 219902325555200 4 1 82 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B4_t B4_x B4_p = true := by decide +kernel

theorem B4_zok : PD.sixOk 4 640 P4.D P4.zRow B4_z = true := by decide +kernel

theorem B4_lok : PD.sixOk 4 839680 (P4.D * 82 * P4.d ^ 2) (P4.lRow 1 82 1) B4_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B4_1 : checkTen 219902325555200 4 5 268435456 (cst 25 0) 512 24 [1, 1, 1, 1, 4, 4, 64, 64, 131072, 131072] [15, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 3, 2] B4_t B4_x B4_p B4_z B4_l B4 = true := by decide +kernel

theorem B4_pos : ModePosW ((1 : ℕ) / (82 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P4.a (zU P4.gx) (zV P4.gm) (zP P4.gp P4.gm)
    (lU ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P4.a P4.gx) (lV ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P4.a P4.gm P4.gx) (lP ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P4.a P4.gp P4.gm P4.gx) :=
  PD.modePosW_of_ok (P := P4) (vn := 1) (vd := 82) (k := 1) (M := 640) (M' := 839680) P4_ok (pipeNums_of_ok B4_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B4_zok B4_lok B4_1 (by change 25 = 5 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 268435456 * 640 * 839680 * 1 = 219902325555200 * 4 ^ 2 * 82; norm_num)

end ShearStability.Cert.PipeData.L1005
