-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L503.Profile

/-!
# A wavevector with a weight, B3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L503

open ShearStability.Tube Row

noncomputable def B3 : Form :=
  .cons 0 0 (cons 186104198894674378752 0 (cons 0 0 (cons 0 358813466582389424128 (cons 0 0 (cons 595685478737154670592 0 (cons 0 0 (cons 0 320675997835139022848 nil))))))) <|
  .cons 0 2 (cons 293295553810485411840 0 (cons 0 0 (cons 0 258957529864082259968 (cons 0 0 (cons 2100353040220313878528 0 (cons 0 0 (cons 0 1357032844943379136512 nil))))))) <|
  .cons 0 3 (cons 480645507190422831104 0 (cons 0 0 (cons 0 2926498420771050225664 (cons 0 0 (cons 4048436616220586803200 0 (cons 0 0 (cons 0 1610232469153008582656 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 172205454946685485056 (cons 0 0 (cons 376005635834637975552 0 (cons 0 0 (cons 0 502166545203348242432 (cons 0 0 (cons 247552735370371235840 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 27365304331680030720 (cons 0 0 (cons 21520114913355583488 0 (cons 0 0 (cons 34246723467804381184 0 (cons 0 0 (cons 0 30105064111012741120 nil)))))))) <|
  .cons 0 6 (cons 4506147627239350784 0 (cons 0 0 (cons 0 17157194631865509888 (cons 0 0 (cons 22227069825386221568 0 (cons 0 0 (cons 0 10308263546809907200 nil))))))) <|
  .cons 0 7 (cons 1286434476649132288 0 (cons 0 0 (cons 0 4285098351882417152 (cons 0 0 (cons 4801042923736877056 0 (cons 0 0 (cons 0 1734350870613368064 nil))))))) <|
  .cons 0 8 (cons 225647152690 0 (cons 0 0 (cons 24768721330987 0 (cons 0 0 (cons 0 69689426730056 (cons 0 0 (cons 49844110879937 0 nil))))))) <|
  .cons 0 9 (cons 0 68340732265915 (cons 0 0 (cons 297329179101272 0 (cons 0 0 (cons 0 439125637367242 (cons 0 0 (cons 221089479041659 0 nil))))))) <|
  .cons 1 1 (cons 186104198894674378752 0 (cons 0 0 (cons 0 358813466582389424128 (cons 0 0 (cons 595685478737154670592 0 (cons 0 0 (cons 0 320675997835139022848 nil))))))) <|
  .cons 1 2 (cons 0 480645507190422831104 (cons 0 0 (cons 2926498420771050225664 0 (cons 0 0 (cons 0 4048436616220586803200 (cons 0 0 (cons 1610232469153008582656 0 nil))))))) <|
  .cons 1 3 (cons 293295553810485411840 0 (cons 0 0 (cons 0 258957529864082259968 (cons 0 0 (cons 2100353040220313878528 0 (cons 0 0 (cons 0 1357032844943379136512 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 27365304331680030720 0 (cons 0 0 (cons 0 21520114913355583488 (cons 0 0 (cons 0 34246723467804381184 (cons 0 0 (cons 30105064111012741120 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 172205454946685485056 (cons 0 0 (cons 376005635834637975552 0 (cons 0 0 (cons 0 502166545203348242432 (cons 0 0 (cons 247552735370371235840 0 nil)))))))) <|
  .cons 1 6 (cons 0 1286434476649132288 (cons 0 0 (cons 4285098351882417152 0 (cons 0 0 (cons 0 4801042923736877056 (cons 0 0 (cons 1734350870613368064 0 nil))))))) <|
  .cons 1 7 (cons 4506147627239350784 0 (cons 0 0 (cons 0 17157194631865509888 (cons 0 0 (cons 22227069825386221568 0 (cons 0 0 (cons 0 10308263546809907200 nil))))))) <|
  .cons 1 8 (cons 68340732265915 0 (cons 0 0 (cons 0 297329179101272 (cons 0 0 (cons 439125637367242 0 (cons 0 0 (cons 0 221089479041659 nil))))))) <|
  .cons 1 9 (cons 225647152690 0 (cons 0 0 (cons 24768721330987 0 (cons 0 0 (cons 0 69689426730056 (cons 0 0 (cons 49844110879937 0 nil))))))) <|
  .cons 2 2 (cons 0 52620693453452451840 (cons 0 0 (cons 1350965017625471483904 0 (cons 0 0 (cons 2844218622161604050944 0 (cons 0 0 (cons 0 1515375881215891210240 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 48055674279702732800 (cons 0 0 (cons 122126485323148115968 0 (cons 0 0 (cons 0 970405381096843509760 (cons 0 0 (cons 669202617693798268928 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 482799868882074368 (cons 0 0 (cons 80223890257612963840 0 (cons 0 0 (cons 0 55454744649464971264 (cons 0 0 (cons 0 2816952414193785856 nil)))))))) <|
  .cons 2 6 (cons 4113225815155917824 0 (cons 0 0 (cons 0 34077922243163791360 (cons 0 0 (cons 52084508103306035200 0 (cons 0 0 (cons 0 23606517739023286272 nil))))))) <|
  .cons 2 7 (cons 150005573589358176 0 (cons 0 0 (cons 4438434564413694464 0 (cons 0 0 (cons 0 18570864619819753472 (cons 0 0 (cons 13677594183137574912 0 nil))))))) <|
  .cons 2 8 (cons 0 7012237896229 (cons 0 0 (cons 317364275198259 0 (cons 0 0 (cons 0 835831157570554 (cons 0 0 (cons 530224737906470 0 nil))))))) <|
  .cons 2 9 (cons 0 69946921012837 (cons 0 0 (cons 563822903082848 0 (cons 0 0 (cons 0 810907047113751 (cons 0 0 (cons 339741706633437 0 nil))))))) <|
  .cons 3 3 (cons 0 52620693453452451840 (cons 0 0 (cons 1350965017625471483904 0 (cons 0 0 (cons 2844218622161604050944 0 (cons 0 0 (cons 0 1515375881215891210240 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 482799868882074368 0 (cons 0 0 (cons 0 80223890257612963840 (cons 0 0 (cons 55454744649464971264 0 (cons 0 0 (cons 2816952414193785856 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 48055674279702732800 (cons 0 0 (cons 122126485323148115968 0 (cons 0 0 (cons 0 970405381096843509760 (cons 0 0 (cons 669202617693798268928 0 nil)))))))) <|
  .cons 3 6 (cons 0 150005573589358176 (cons 0 0 (cons 0 4438434564413694464 (cons 0 0 (cons 18570864619819753472 0 (cons 0 0 (cons 0 13677594183137574912 nil))))))) <|
  .cons 3 7 (cons 4113225815155917824 0 (cons 0 0 (cons 0 34077922243163791360 (cons 0 0 (cons 52084508103306035200 0 (cons 0 0 (cons 0 23606517739023286272 nil))))))) <|
  .cons 3 8 (cons 69946921012837 0 (cons 0 0 (cons 0 563822903082848 (cons 0 0 (cons 810907047113751 0 (cons 0 0 (cons 0 339741706633437 nil))))))) <|
  .cons 3 9 (cons 0 7012237896229 (cons 0 0 (cons 317364275198259 0 (cons 0 0 (cons 0 835831157570554 (cons 0 0 (cons 530224737906470 0 nil))))))) <|
  .cons 4 4 (cons 0 12611612370422935552 (cons 0 0 (cons 63131620604292808704 0 (cons 0 0 (cons 0 36655204392455507968 (cons 0 0 (cons 9075088210880742400 0 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 0 1039914031988759040 (cons 0 0 (cons 1935910730364899072 0 (cons 0 0 (cons 0 2518913393433753088 (cons 0 0 (cons 2017543205584243200 0 nil)))))))) <|
  .cons 4 7 (cons 0 0 (cons 0 28438055943629720 (cons 0 0 (cons 2372999624268889600 0 (cons 0 0 (cons 0 6494449122594109440 (cons 0 0 (cons 4221038196755844096 0 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 4509066229873 0 (cons 0 0 (cons 43760069095751 0 (cons 0 0 (cons 0 123536595127934 (cons 0 0 (cons 74570765076914 0 nil)))))))) <|
  .cons 4 9 (cons 0 0 (cons 10040463316964 0 (cons 0 0 (cons 0 22438940153962 (cons 0 0 (cons 73060150374000 0 (cons 0 0 (cons 0 67359382249867 nil)))))))) <|
  .cons 5 5 (cons 0 12611612370422935552 (cons 0 0 (cons 63131620604292808704 0 (cons 0 0 (cons 0 36655204392455507968 (cons 0 0 (cons 9075088210880742400 0 nil))))))) <|
  .cons 5 6 (cons 0 0 (cons 28438055943629720 0 (cons 0 0 (cons 0 2372999624268889600 (cons 0 0 (cons 6494449122594109440 0 (cons 0 0 (cons 0 4221038196755844096 nil)))))))) <|
  .cons 5 7 (cons 0 0 (cons 0 1039914031988759040 (cons 0 0 (cons 1935910730364899072 0 (cons 0 0 (cons 0 2518913393433753088 (cons 0 0 (cons 2017543205584243200 0 nil)))))))) <|
  .cons 5 8 (cons 0 0 (cons 0 10040463316964 (cons 0 0 (cons 22438940153962 0 (cons 0 0 (cons 0 73060150374000 (cons 0 0 (cons 67359382249867 0 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 4509066229873 0 (cons 0 0 (cons 43760069095751 0 (cons 0 0 (cons 0 123536595127934 (cons 0 0 (cons 74570765076914 0 nil)))))))) <|
  .cons 6 6 (cons 47336721529486112 0 (cons 0 0 (cons 0 79285320856103984 (cons 0 0 (cons 35504162567061620 0 (cons 0 0 (cons 34298542017943772 0 nil))))))) <|
  .cons 6 8 (cons 0 517157164263 (cons 0 0 (cons 1295554646566 0 (cons 0 0 (cons 0 1258247946543 (cons 0 0 (cons 0 336836141514 nil))))))) <|
  .cons 6 9 (cons 0 1475258226901 (cons 0 0 (cons 2190852919566 0 (cons 0 0 (cons 0 1278986033518 (cons 0 0 (cons 0 911485852178 nil))))))) <|
  .cons 7 7 (cons 47336721529486112 0 (cons 0 0 (cons 0 79285320856103984 (cons 0 0 (cons 35504162567061620 0 (cons 0 0 (cons 34298542017943772 0 nil))))))) <|
  .cons 7 8 (cons 1475258226901 0 (cons 0 0 (cons 0 2190852919566 (cons 0 0 (cons 1278986033518 0 (cons 0 0 (cons 911485852178 0 nil))))))) <|
  .cons 7 9 (cons 0 517157164263 (cons 0 0 (cons 1295554646566 0 (cons 0 0 (cons 0 1258247946543 (cons 0 0 (cons 0 336836141514 nil))))))) <|
  .cons 8 8 (cons 13525616 0 (cons 0 0 (cons 0 17525300 (cons 0 0 (cons 17821742 0 (cons 0 0 (cons 5979368 0 nil))))))) <|
  .cons 9 9 (cons 13525616 0 (cons 0 0 (cons 0 17525300 (cons 0 0 (cons 17821742 0 (cons 0 0 (cons 5979368 0 nil))))))) <|
  .nil

noncomputable def B3_t : Row := (cons 0 0 (cons 0 13343264975973305548800 nil))
noncomputable def B3_x : Row := (cons 260712445094815334400 0 (cons 0 0 (cons 0 794251658192014540800 (cons 0 0 (cons 0 3633889668139214438400 (cons 0 0 (cons 47017163319249626726400 0 (cons 0 0 (cons 0 152132583282541225574400 (cons 0 0 (cons 223122082866503299891200 0 (cons 0 0 (cons 0 155445061639756736102400 (cons 0 0 (cons 41826430455938600140800 0 nil)))))))))))))))
noncomputable def B3_p : Row := (cons 5498448754035916800 0 (cons 0 0 (cons 70862267380609843200 0 (cons 0 0 (cons 0 690384382516946534400 (cons 0 0 (cons 3324900866843580825600 0 (cons 0 0 (cons 0 8354474741968404480000 (cons 0 0 (cons 11026472298752036044800 0 (cons 0 0 (cons 0 7232980482440508211200 (cons 0 0 (cons 1862104328960370278400 0 nil)))))))))))))))
noncomputable def B3_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 4352 (cons 0 0 (cons 41984 0 (cons 0 0 (cons 0 92160 (cons 0 0 (cons 79872 0 (cons 0 0 (cons 0 25344 nil))))))))))), (cons 0 0 (cons 0 0 (cons 7552 0 (cons 0 0 (cons 0 29824 (cons 0 0 (cons 26752 0 (cons 0 0 (cons 1664 0 (cons 0 0 (cons 0 6144 nil))))))))))), (cons 0 930 (cons 0 0 (cons 6120 0 (cons 0 0 (cons 0 14160 (cons 0 0 (cons 13440 0 (cons 0 0 (cons 0 4470 nil))))))))), (cons 0 240 (cons 0 0 (cons 4170 0 (cons 0 0 (cons 0 12540 (cons 0 0 (cons 13050 0 (cons 0 0 (cons 0 4440 nil))))))))), (cons 0 0 (cons 465 0 (cons 0 0 (cons 0 4845 (cons 0 0 (cons 13440 0 (cons 0 0 (cons 0 14460 (cons 0 0 (cons 5895 0 (cons 0 0 (cons 0 495 nil)))))))))))), (cons 0 0 (cons 120 0 (cons 0 0 (cons 0 2685 (cons 0 0 (cons 9285 0 (cons 0 0 (cons 0 10635 (cons 0 0 (cons 4035 0 (cons 0 0 (cons 0 120 nil))))))))))))⟩
noncomputable def B3_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 260542720 0 (cons 0 0 (cons 0 1090606080 (cons 0 0 (cons 1463208960 0 (cons 0 0 (cons 0 500183040 (cons 0 0 (cons 0 414071040 (cons 0 0 (cons 303390720 0 nil))))))))))))), (cons 0 0 (cons 0 0 (cons 299747200 0 (cons 0 0 (cons 0 2527079040 (cons 0 0 (cons 6628567680 0 (cons 0 0 (cons 0 8335781760 (cons 0 0 (cons 5188654080 0 (cons 0 0 (cons 0 1251486720 nil))))))))))))), (cons 0 20731050 (cons 0 0 (cons 346872368 0 (cons 0 0 (cons 0 1192259816 (cons 0 0 (cons 1546434968 0 (cons 0 0 (cons 0 857729174 (cons 0 0 (cons 178795104 0 nil))))))))))), (cons 40315800 0 (cons 0 0 (cons 0 250579382 (cons 0 0 (cons 560560244 0 (cons 0 0 (cons 0 650494110 (cons 0 0 (cons 353523552 0 (cons 0 0 (cons 0 53863704 nil))))))))))), (cons 0 0 (cons 10365525 0 (cons 0 0 (cons 0 204633525 (cons 0 0 (cons 762870600 0 (cons 0 0 (cons 0 1115961900 (cons 0 0 (cons 746242875 0 (cons 0 0 (cons 0 205730775 (cons 0 0 (cons 5925600 0 nil)))))))))))))), (cons 0 0 (cons 0 20157900 (cons 0 0 (cons 215507175 0 (cons 0 0 (cons 0 775213275 (cons 0 0 (cons 1285424025 0 (cons 0 0 (cons 0 996904125 (cons 0 0 (cons 315403200 0 (cons 0 0 (cons 0 24443100 nil))))))))))))))⟩

theorem B3_n : numsOk 158329674399744000 8 10 823 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B3_t B3_x B3_p = true := by decide +kernel

theorem B3_zok : PD.sixOk 8 1920 P3.D P3.zRow B3_z = true := by decide +kernel

theorem B3_lok : PD.sixOk 8 50565120 (P3.D * 823 * P3.d ^ 2) (P3.lRow 10 823 1) B3_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B3_1 : checkTen 158329674399744000 8 15 4294967296 (cst 225 0) 512 24 [4, 4, 1, 1, 8, 8, 512, 512, 16777216, 16777216] [20, 16, 13, 14, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 3, 2] B3_t B3_x B3_p B3_z B3_l B3 = true := by decide +kernel

theorem B3_pos : ModePosW ((10 : ℕ) / (823 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P3.a (zU P3.gx) (zV P3.gm) (zP P3.gp P3.gm)
    (lU ((10 : ℕ) / (823 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P3.a P3.gx) (lV ((10 : ℕ) / (823 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P3.a P3.gm P3.gx) (lP ((10 : ℕ) / (823 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P3.a P3.gp P3.gm P3.gx) :=
  PD.modePosW_of_ok (P := P3) (vn := 10) (vd := 823) (k := 1) (M := 1920) (M' := 50565120) P3_ok (pipeNums_of_ok B3_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B3_zok B3_lok B3_1 (by change 225 = 15 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 4294967296 * 1920 * 50565120 * 10 = 158329674399744000 * 8 ^ 2 * 823; norm_num)

end ShearStability.Cert.PipeData.L503
