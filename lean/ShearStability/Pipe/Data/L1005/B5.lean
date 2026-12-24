-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# A wavevector with a weight, B5
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def B5 : Form :=
  .cons 0 0 (cons 456580835421070622720 0 (cons 0 0 (cons 0 463207178148732534784 (cons 0 0 (cons 1171372207302278512640 0 (cons 0 0 (cons 0 888616024850099863552 nil))))))) <|
  .cons 0 2 (cons 1160481489402613858304 0 (cons 0 0 (cons 1006638525249347911680 0 (cons 0 0 (cons 9381639683728894590976 0 (cons 0 0 (cons 0 8025951348696754946048 nil))))))) <|
  .cons 0 3 (cons 2057237832321685782528 0 (cons 0 0 (cons 0 12833177681945287458816 (cons 0 0 (cons 18855701801621180645376 0 (cons 0 0 (cons 0 8120200930351778889728 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 376380122906082344960 (cons 0 0 (cons 364722193367906582528 0 (cons 0 0 (cons 0 501948024556369477632 (cons 0 0 (cons 376954579910094487552 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 83694921755046543360 (cons 0 0 (cons 0 86547513407777865728 (cons 0 0 (cons 603188181836137889792 0 (cons 0 0 (cons 0 438109583953209851904 nil)))))))) <|
  .cons 0 6 (cons 1395753149561225216 0 (cons 0 0 (cons 0 2854045609193566208 (cons 0 0 (cons 4750014119457375232 0 (cons 0 0 (cons 0 3616597549207620096 nil))))))) <|
  .cons 0 7 (cons 0 2550393961670559232 (cons 0 0 (cons 7421436501599545344 0 (cons 0 0 (cons 0 6748915941509702656 (cons 0 0 (cons 2554768455354703360 0 nil))))))) <|
  .cons 0 8 (cons 0 73242242982221 (cons 0 0 (cons 213453388574562 0 (cons 0 0 (cons 0 256827664732446 (cons 0 0 (cons 135192129166267 0 nil))))))) <|
  .cons 0 9 (cons 0 12681249957726 (cons 0 0 (cons 0 3360981857685 (cons 0 0 (cons 0 61031729495462 (cons 0 0 (cons 83888769061642 0 nil))))))) <|
  .cons 1 1 (cons 456580835421070622720 0 (cons 0 0 (cons 0 463207178148732534784 (cons 0 0 (cons 1171372207302278512640 0 (cons 0 0 (cons 0 888616024850099863552 nil))))))) <|
  .cons 1 2 (cons 0 2057237832321685782528 (cons 0 0 (cons 12833177681945287458816 0 (cons 0 0 (cons 0 18855701801621180645376 (cons 0 0 (cons 8120200930351778889728 0 nil))))))) <|
  .cons 1 3 (cons 1160481489402613858304 0 (cons 0 0 (cons 1006638525249347911680 0 (cons 0 0 (cons 9381639683728894590976 0 (cons 0 0 (cons 0 8025951348696754946048 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 83694921755046543360 0 (cons 0 0 (cons 86547513407777865728 0 (cons 0 0 (cons 0 603188181836137889792 (cons 0 0 (cons 438109583953209851904 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 376380122906082344960 (cons 0 0 (cons 364722193367906582528 0 (cons 0 0 (cons 0 501948024556369477632 (cons 0 0 (cons 376954579910094487552 0 nil)))))))) <|
  .cons 1 6 (cons 2550393961670559232 0 (cons 0 0 (cons 0 7421436501599545344 (cons 0 0 (cons 6748915941509702656 0 (cons 0 0 (cons 0 2554768455354703360 nil))))))) <|
  .cons 1 7 (cons 1395753149561225216 0 (cons 0 0 (cons 0 2854045609193566208 (cons 0 0 (cons 4750014119457375232 0 (cons 0 0 (cons 0 3616597549207620096 nil))))))) <|
  .cons 1 8 (cons 12681249957726 0 (cons 0 0 (cons 3360981857685 0 (cons 0 0 (cons 61031729495462 0 (cons 0 0 (cons 0 83888769061642 nil))))))) <|
  .cons 1 9 (cons 0 73242242982221 (cons 0 0 (cons 213453388574562 0 (cons 0 0 (cons 0 256827664732446 (cons 0 0 (cons 135192129166267 0 nil))))))) <|
  .cons 2 2 (cons 0 675922740074657349632 (cons 0 0 (cons 15726299524589521207296 0 (cons 0 0 (cons 24291491018047206981632 0 (cons 0 0 (cons 0 18035134647999097995264 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 322951660736791314432 (cons 0 0 (cons 0 851645324293231345664 (cons 0 0 (cons 0 1720031915468969213952 (cons 0 0 (cons 1876376452482631991296 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 112585895817471885312 (cons 0 0 (cons 862023854118441058304 0 (cons 0 0 (cons 131614586375445331968 0 (cons 0 0 (cons 0 785707052080332931072 nil)))))))) <|
  .cons 2 6 (cons 1805736248395726080 0 (cons 0 0 (cons 0 4322204085033197568 (cons 0 0 (cons 1235688322384048640 0 (cons 0 0 (cons 0 1294281158582286592 nil))))))) <|
  .cons 2 7 (cons 0 2721476012662376960 (cons 0 0 (cons 26729893879427158016 0 (cons 0 0 (cons 0 40322179027073212416 (cons 0 0 (cons 18568155813718978560 0 nil))))))) <|
  .cons 2 8 (cons 0 85904352156665 (cons 0 0 (cons 782067256716412 0 (cons 0 0 (cons 0 1352336953383193 (cons 0 0 (cons 730188355947977 0 nil))))))) <|
  .cons 2 9 (cons 0 35866953000104 (cons 0 0 (cons 0 152893306947959 (cons 0 0 (cons 448388085544710 0 (cons 0 0 (cons 0 184919340369121 nil))))))) <|
  .cons 3 3 (cons 0 675922740074657349632 (cons 0 0 (cons 15726299524589521207296 0 (cons 0 0 (cons 24291491018047206981632 0 (cons 0 0 (cons 0 18035134647999097995264 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 112585895817471885312 0 (cons 0 0 (cons 0 862023854118441058304 (cons 0 0 (cons 0 131614586375445331968 (cons 0 0 (cons 785707052080332931072 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 322951660736791314432 (cons 0 0 (cons 0 851645324293231345664 (cons 0 0 (cons 0 1720031915468969213952 (cons 0 0 (cons 1876376452482631991296 0 nil)))))))) <|
  .cons 3 6 (cons 2721476012662376960 0 (cons 0 0 (cons 0 26729893879427158016 (cons 0 0 (cons 40322179027073212416 0 (cons 0 0 (cons 0 18568155813718978560 nil))))))) <|
  .cons 3 7 (cons 1805736248395726080 0 (cons 0 0 (cons 0 4322204085033197568 (cons 0 0 (cons 1235688322384048640 0 (cons 0 0 (cons 0 1294281158582286592 nil))))))) <|
  .cons 3 8 (cons 35866953000104 0 (cons 0 0 (cons 152893306947959 0 (cons 0 0 (cons 0 448388085544710 (cons 0 0 (cons 184919340369121 0 nil))))))) <|
  .cons 3 9 (cons 0 85904352156665 (cons 0 0 (cons 782067256716412 0 (cons 0 0 (cons 0 1352336953383193 (cons 0 0 (cons 730188355947977 0 nil))))))) <|
  .cons 4 4 (cons 0 26855476421934698496 (cons 0 0 (cons 138350481470799626240 0 (cons 0 0 (cons 0 24813841204591337472 (cons 0 0 (cons 0 31977127191177953280 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 0 569682269044115 (cons 0 0 (cons 608157039253968896 0 (cons 0 0 (cons 0 2915743736662531584 (cons 0 0 (cons 2481603110629345792 0 nil)))))))) <|
  .cons 4 7 (cons 0 0 (cons 635717284503328256 0 (cons 0 0 (cons 0 528774707835054272 (cons 0 0 (cons 0 214411433677747648 (cons 0 0 (cons 0 174087068267787904 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 14451667775875 0 (cons 0 0 (cons 0 347014038963 (cons 0 0 (cons 0 2005059386103 (cons 0 0 (cons 0 19845579249277 nil)))))))) <|
  .cons 4 9 (cons 0 0 (cons 0 8439956773822 (cons 0 0 (cons 0 5756258655518 (cons 0 0 (cons 82601572996925 0 (cons 0 0 (cons 0 71045304473305 nil)))))))) <|
  .cons 5 5 (cons 0 26855476421934698496 (cons 0 0 (cons 138350481470799626240 0 (cons 0 0 (cons 0 24813841204591337472 (cons 0 0 (cons 0 31977127191177953280 nil))))))) <|
  .cons 5 6 (cons 0 0 (cons 0 635717284503328256 (cons 0 0 (cons 528774707835054272 0 (cons 0 0 (cons 214411433677747648 0 (cons 0 0 (cons 174087068267787904 0 nil)))))))) <|
  .cons 5 7 (cons 0 0 (cons 0 569682269044115 (cons 0 0 (cons 608157039253968896 0 (cons 0 0 (cons 0 2915743736662531584 (cons 0 0 (cons 2481603110629345792 0 nil)))))))) <|
  .cons 5 8 (cons 0 0 (cons 8439956773822 0 (cons 0 0 (cons 5756258655518 0 (cons 0 0 (cons 0 82601572996925 (cons 0 0 (cons 71045304473305 0 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 14451667775875 0 (cons 0 0 (cons 0 347014038963 (cons 0 0 (cons 0 2005059386103 (cons 0 0 (cons 0 19845579249277 nil)))))))) <|
  .cons 6 6 (cons 8078334504354787 0 (cons 0 0 (cons 0 10950534243933402 (cons 0 0 (cons 4831642911621923 0 (cons 0 0 (cons 6307148062490794 0 nil))))))) <|
  .cons 6 8 (cons 0 165226423899 (cons 0 0 (cons 334358060908 0 (cons 0 0 (cons 0 377361019441 (cons 0 0 (cons 21340453690 0 nil))))))) <|
  .cons 6 9 (cons 0 430999612372 (cons 0 0 (cons 553649607844 0 (cons 0 0 (cons 0 283896087838 (cons 0 0 (cons 0 295298932856 nil))))))) <|
  .cons 7 7 (cons 8078334504354787 0 (cons 0 0 (cons 0 10950534243933402 (cons 0 0 (cons 4831642911621923 0 (cons 0 0 (cons 6307148062490794 0 nil))))))) <|
  .cons 7 8 (cons 430999612372 0 (cons 0 0 (cons 0 553649607844 (cons 0 0 (cons 283896087838 0 (cons 0 0 (cons 295298932856 0 nil))))))) <|
  .cons 7 9 (cons 0 165226423899 (cons 0 0 (cons 334358060908 0 (cons 0 0 (cons 0 377361019441 (cons 0 0 (cons 21340453690 0 nil))))))) <|
  .cons 8 8 (cons 6620767 0 (cons 0 0 (cons 0 8726400 (cons 0 0 (cons 7439209 0 (cons 0 0 (cons 2271211 0 nil))))))) <|
  .cons 9 9 (cons 6620767 0 (cons 0 0 (cons 0 8726400 (cons 0 0 (cons 7439209 0 (cons 0 0 (cons 2271211 0 nil))))))) <|
  .nil

noncomputable def B5_t : Row := (cons 0 0 (cons 0 59087227111100907520000 nil))
noncomputable def B5_x : Row := (cons 2005157365342535680000 0 (cons 0 0 (cons 0 5871441570347089920000 (cons 0 0 (cons 0 25378223704883855360000 (cons 0 0 (cons 340485007110370754560000 0 (cons 0 0 (cons 0 1113295330941683630080000 (cons 0 0 (cons 1644412965885973626880000 0 (cons 0 0 (cons 0 1152235640248556584960000 (cons 0 0 (cons 311529461851378155520000 0 nil)))))))))))))))
noncomputable def B5_p : Row := (cons 10529520348037120000 0 (cons 0 0 (cons 135833365847736320000 0 (cons 0 0 (cons 0 1308965801138585600000 (cons 0 0 (cons 6275067607389306880000 0 (cons 0 0 (cons 0 15751694031530229760000 (cons 0 0 (cons 20794929262823997440000 0 (cons 0 0 (cons 0 13649627923223674880000 (cons 0 0 (cons 3516509369862717440000 0 nil)))))))))))))))
noncomputable def B5_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 59392 (cons 0 0 (cons 283648 0 (cons 0 0 (cons 0 357376 (cons 0 0 (cons 139264 0 (cons 0 0 (cons 0 6144 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 19456 (cons 0 0 (cons 246272 0 (cons 0 0 (cons 0 574976 (cons 0 0 (cons 514048 0 (cons 0 0 (cons 0 165888 nil))))))))))), (cons 0 700 (cons 0 0 (cons 0 6800 (cons 0 0 (cons 31700 0 (cons 0 0 (cons 0 37100 (cons 0 0 (cons 12900 0 nil))))))))), (cons 0 4200 (cons 0 0 (cons 30200 0 (cons 0 0 (cons 0 70850 (cons 0 0 (cons 67550 0 (cons 0 0 (cons 0 22700 nil))))))))), (cons 0 0 (cons 350 0 (cons 0 0 (cons 3650 0 (cons 0 0 (cons 0 21800 (cons 0 0 (cons 28100 0 (cons 0 0 (cons 0 10250 (cons 0 0 (cons 0 50 nil)))))))))))), (cons 0 0 (cons 2100 0 (cons 0 0 (cons 0 23125 (cons 0 0 (cons 63050 0 (cons 0 0 (cons 0 66125 (cons 0 0 (cons 25450 0 (cons 0 0 (cons 0 1350 nil))))))))))))⟩
noncomputable def B5_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 1256187904 (cons 0 0 (cons 11088876544 0 (cons 0 0 (cons 0 28871570432 (cons 0 0 (cons 35932856320 0 (cons 0 0 (cons 0 22305740800 (cons 0 0 (cons 5441126400 0 nil))))))))))))), (cons 0 0 (cons 0 0 (cons 1431532544 0 (cons 0 0 (cons 0 7565139456 (cons 0 0 (cons 14349605376 0 (cons 0 0 (cons 0 12571125760 (cons 0 0 (cons 4665702400 0 (cons 0 0 (cons 0 201523200 nil))))))))))))), (cons 0 131234300 (cons 0 0 (cons 943174256 0 (cons 0 0 (cons 0 2306496172 (cons 0 0 (cons 2796241876 0 (cons 0 0 (cons 0 1603275548 (cons 0 0 (cons 309269888 0 nil))))))))))), (cons 0 10589800 (cons 0 0 (cons 665001208 0 (cons 0 0 (cons 0 2673914402 (cons 0 0 (cons 3608530174 0 (cons 0 0 (cons 0 2019616236 (cons 0 0 (cons 439241856 0 nil))))))))))), (cons 0 0 (cons 65617150 0 (cons 0 0 (cons 0 741898750 (cons 0 0 (cons 2563724600 0 (cons 0 0 (cons 0 4055332700 (cons 0 0 (cons 2998482550 0 (cons 0 0 (cons 0 879071250 (cons 0 0 (cons 44280000 0 nil)))))))))))))), (cons 0 0 (cons 5294900 0 (cons 0 0 (cons 0 352657925 (cons 0 0 (cons 1450447850 0 (cons 0 0 (cons 0 2080582525 (cons 0 0 (cons 1306963850 0 (cons 0 0 (cons 0 335403750 (cons 0 0 (cons 0 1640000 nil))))))))))))))⟩

theorem B5_n : numsOk 87960930222080000 16 1 82 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B5_t B5_x B5_p = true := by decide +kernel

theorem B5_zok : PD.sixOk 16 3200 P5.D P5.zRow B5_z = true := by decide +kernel

theorem B5_lok : PD.sixOk 16 67174400 (P5.D * 82 * P5.d ^ 2) (P5.lRow 1 82 1) B5_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B5_1 : checkTen 87960930222080000 16 25 4294967296 (cst 625 0) 512 24 [8, 8, 1, 1, 16, 16, 2048, 2048, 67108864, 67108864] [15, 16, 13, 14, 11, 12, 13, 10, 11, 12, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 3, 2] B5_t B5_x B5_p B5_z B5_l B5 = true := by decide +kernel

theorem B5_pos : ModePosW ((1 : ℕ) / (82 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P5.a (zU P5.gx) (zV P5.gm) (zP P5.gp P5.gm)
    (lU ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P5.a P5.gx) (lV ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P5.a P5.gm P5.gx) (lP ((1 : ℕ) / (82 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P5.a P5.gp P5.gm P5.gx) :=
  PD.modePosW_of_ok (P := P5) (vn := 1) (vd := 82) (k := 1) (M := 3200) (M' := 67174400) P5_ok (pipeNums_of_ok B5_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B5_zok B5_lok B5_1 (by change 625 = 25 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 4294967296 * 3200 * 67174400 * 1 = 87960930222080000 * 16 ^ 2 * 82; norm_num)

end ShearStability.Cert.PipeData.L1005
