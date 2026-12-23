-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# A wavevector with a weight, B3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def B3 : Form :=
  .cons 0 0 (cons 30199397456771572 0 (cons 0 0 (cons 0 12653943986822496 (cons 0 0 (cons 69043312713039024 0 (cons 0 0 (cons 0 66859279758061152 nil))))))) <|
  .cons 0 2 (cons 8402271720823024 0 (cons 0 0 (cons 28376523616926364 0 (cons 0 0 (cons 59147889056179024 0 (cons 0 0 (cons 0 66066578498676152 nil))))))) <|
  .cons 0 3 (cons 17996909094481630 0 (cons 0 0 (cons 0 119519450305563600 (cons 0 0 (cons 178947304399040640 0 (cons 0 0 (cons 0 77156592778482048 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 27177242077216912 (cons 0 0 (cons 29638794448906764 0 (cons 0 0 (cons 0 56315583628751008 (cons 0 0 (cons 44190976679161320 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 4683432633320468 (cons 0 0 (cons 0 22866005899071144 (cons 0 0 (cons 77181873522299248 0 (cons 0 0 (cons 0 49637106154985072 nil)))))))) <|
  .cons 0 6 (cons 957807320927565 0 (cons 0 0 (cons 0 1654281739813288 (cons 0 0 (cons 1425996754075992 0 (cons 0 0 (cons 0 1020971344316981 nil))))))) <|
  .cons 0 7 (cons 0 167048294881686 (cons 0 0 (cons 1047159704331667 0 (cons 0 0 (cons 516372438405151 0 (cons 0 0 (cons 0 1287775221114137 nil))))))) <|
  .cons 0 8 (cons 0 131802533882 (cons 0 0 (cons 475089961491 0 (cons 0 0 (cons 29387915143 0 (cons 0 0 (cons 0 343243247416 nil))))))) <|
  .cons 0 9 (cons 0 279742301695 (cons 0 0 (cons 299530299747 0 (cons 0 0 (cons 0 661571621408 (cons 0 0 (cons 740946728490 0 nil))))))) <|
  .cons 1 1 (cons 30199397456771572 0 (cons 0 0 (cons 0 12653943986822496 (cons 0 0 (cons 69043312713039024 0 (cons 0 0 (cons 0 66859279758061152 nil))))))) <|
  .cons 1 2 (cons 0 17996909094481630 (cons 0 0 (cons 119519450305563600 0 (cons 0 0 (cons 0 178947304399040640 (cons 0 0 (cons 77156592778482048 0 nil))))))) <|
  .cons 1 3 (cons 8402271720823024 0 (cons 0 0 (cons 28376523616926364 0 (cons 0 0 (cons 59147889056179024 0 (cons 0 0 (cons 0 66066578498676152 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 4683432633320468 0 (cons 0 0 (cons 22866005899071144 0 (cons 0 0 (cons 0 77181873522299248 (cons 0 0 (cons 49637106154985072 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 27177242077216912 (cons 0 0 (cons 29638794448906764 0 (cons 0 0 (cons 0 56315583628751008 (cons 0 0 (cons 44190976679161320 0 nil)))))))) <|
  .cons 1 6 (cons 167048294881686 0 (cons 0 0 (cons 0 1047159704331667 (cons 0 0 (cons 0 516372438405151 (cons 0 0 (cons 1287775221114137 0 nil))))))) <|
  .cons 1 7 (cons 957807320927565 0 (cons 0 0 (cons 0 1654281739813288 (cons 0 0 (cons 1425996754075992 0 (cons 0 0 (cons 0 1020971344316981 nil))))))) <|
  .cons 1 8 (cons 279742301695 0 (cons 0 0 (cons 0 299530299747 (cons 0 0 (cons 661571621408 0 (cons 0 0 (cons 0 740946728490 nil))))))) <|
  .cons 1 9 (cons 0 131802533882 (cons 0 0 (cons 475089961491 0 (cons 0 0 (cons 29387915143 0 (cons 0 0 (cons 0 343243247416 nil))))))) <|
  .cons 2 2 (cons 0 379328037797128 (cons 0 0 (cons 19017303042343020 0 (cons 0 0 (cons 22483259579648460 0 (cons 0 0 (cons 0 18625234648445600 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 3898678131642002 (cons 0 0 (cons 0 4113198242480692 (cons 0 0 (cons 0 24452917585505232 (cons 0 0 (cons 23980655506545568 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 1688704434224366 (cons 0 0 (cons 5684950433870655 0 (cons 0 0 (cons 8846420102077327 0 (cons 0 0 (cons 0 11658007079974356 nil)))))))) <|
  .cons 2 6 (cons 107566316605170 0 (cons 0 0 (cons 0 558243758812860 (cons 0 0 (cons 703746428691113 0 (cons 0 0 (cons 0 389338784638514 nil))))))) <|
  .cons 2 7 (cons 72432731311858 0 (cons 0 0 (cons 417796411943132 0 (cons 0 0 (cons 0 426124915941094 (cons 0 0 (cons 0 157582929387642 nil))))))) <|
  .cons 2 8 (cons 21264918495 0 (cons 0 0 (cons 203868540138 0 (cons 0 0 (cons 0 374234803661 (cons 0 0 (cons 95187185696 0 nil))))))) <|
  .cons 2 9 (cons 0 51229721661 (cons 0 0 (cons 146182054773 0 (cons 0 0 (cons 0 335336645342 (cons 0 0 (cons 317033938780 0 nil))))))) <|
  .cons 3 3 (cons 0 379328037797128 (cons 0 0 (cons 19017303042343020 0 (cons 0 0 (cons 22483259579648460 0 (cons 0 0 (cons 0 18625234648445600 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 1688704434224366 0 (cons 0 0 (cons 0 5684950433870655 (cons 0 0 (cons 0 8846420102077327 (cons 0 0 (cons 11658007079974356 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 3898678131642002 (cons 0 0 (cons 0 4113198242480692 (cons 0 0 (cons 0 24452917585505232 (cons 0 0 (cons 23980655506545568 0 nil)))))))) <|
  .cons 3 6 (cons 0 72432731311858 (cons 0 0 (cons 0 417796411943132 (cons 0 0 (cons 426124915941094 0 (cons 0 0 (cons 157582929387642 0 nil))))))) <|
  .cons 3 7 (cons 107566316605170 0 (cons 0 0 (cons 0 558243758812860 (cons 0 0 (cons 703746428691113 0 (cons 0 0 (cons 0 389338784638514 nil))))))) <|
  .cons 3 8 (cons 51229721661 0 (cons 0 0 (cons 0 146182054773 (cons 0 0 (cons 335336645342 0 (cons 0 0 (cons 0 317033938780 nil))))))) <|
  .cons 3 9 (cons 21264918495 0 (cons 0 0 (cons 203868540138 0 (cons 0 0 (cons 0 374234803661 (cons 0 0 (cons 95187185696 0 nil))))))) <|
  .cons 4 4 (cons 0 1701241041428795 (cons 0 0 (cons 7059783250725925 0 (cons 0 0 (cons 5563856094402815 0 (cons 0 0 (cons 0 7033224322938135 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 0 228787577869446 (cons 0 0 (cons 384636372650918 0 (cons 0 0 (cons 0 888933328619823 (cons 0 0 (cons 906173012669891 0 nil)))))))) <|
  .cons 4 7 (cons 0 0 (cons 122515171560179 0 (cons 0 0 (cons 190490715263778 0 (cons 0 0 (cons 0 1258079757370036 (cons 0 0 (cons 905271532649501 0 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 73764025688 0 (cons 0 0 (cons 85298527854 0 (cons 0 0 (cons 0 456989291226 (cons 0 0 (cons 270241547436 0 nil)))))))) <|
  .cons 4 9 (cons 0 0 (cons 46359496202 0 (cons 0 0 (cons 0 37693902727 (cons 0 0 (cons 372872436583 0 (cons 0 0 (cons 0 432532167699 nil)))))))) <|
  .cons 5 5 (cons 0 1701241041428795 (cons 0 0 (cons 7059783250725925 0 (cons 0 0 (cons 5563856094402815 0 (cons 0 0 (cons 0 7033224322938135 nil))))))) <|
  .cons 5 6 (cons 0 0 (cons 0 122515171560179 (cons 0 0 (cons 0 190490715263778 (cons 0 0 (cons 1258079757370036 0 (cons 0 0 (cons 0 905271532649501 nil)))))))) <|
  .cons 5 7 (cons 0 0 (cons 0 228787577869446 (cons 0 0 (cons 384636372650918 0 (cons 0 0 (cons 0 888933328619823 (cons 0 0 (cons 906173012669891 0 nil)))))))) <|
  .cons 5 8 (cons 0 0 (cons 0 46359496202 (cons 0 0 (cons 37693902727 0 (cons 0 0 (cons 0 372872436583 (cons 0 0 (cons 432532167699 0 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 73764025688 0 (cons 0 0 (cons 85298527854 0 (cons 0 0 (cons 0 456989291226 (cons 0 0 (cons 270241547436 0 nil)))))))) <|
  .cons 6 6 (cons 16069573756754 0 (cons 0 0 (cons 0 12737135651898 (cons 0 0 (cons 0 1910299192154 (cons 0 0 (cons 20732196258200 0 nil))))))) <|
  .cons 6 8 (cons 0 4415246613 (cons 0 0 (cons 6245945073 0 (cons 0 0 (cons 0 8199703504 (cons 0 0 (cons 0 879730148 nil))))))) <|
  .cons 6 9 (cons 0 11757232317 (cons 0 0 (cons 8413264216 0 (cons 0 0 (cons 751470652 0 (cons 0 0 (cons 0 14166249913 nil))))))) <|
  .cons 7 7 (cons 16069573756754 0 (cons 0 0 (cons 0 12737135651898 (cons 0 0 (cons 0 1910299192154 (cons 0 0 (cons 20732196258200 0 nil))))))) <|
  .cons 7 8 (cons 11757232317 0 (cons 0 0 (cons 0 8413264216 (cons 0 0 (cons 0 751470652 (cons 0 0 (cons 14166249913 0 nil))))))) <|
  .cons 7 9 (cons 0 4415246613 (cons 0 0 (cons 6245945073 0 (cons 0 0 (cons 0 8199703504 (cons 0 0 (cons 0 879730148 nil))))))) <|
  .cons 8 8 (cons 2460180 0 (cons 0 0 (cons 0 1654875 (cons 0 0 (cons 1026831 0 (cons 0 0 (cons 2102626 0 nil))))))) <|
  .cons 9 9 (cons 2460180 0 (cons 0 0 (cons 0 1654875 (cons 0 0 (cons 1026831 0 (cons 0 0 (cons 2102626 0 nil))))))) <|
  .nil

noncomputable def B3_t : Row := (cons 0 0 (cons 0 520587969426358272 nil))
noncomputable def B3_x : Row := (cons 4452355298820096 0 (cons 0 0 (cons 0 10755059415515136 (cons 0 0 (cons 0 68337547238965248 (cons 0 0 (cons 786643504456531968 0 (cons 0 0 (cons 0 2535885678399455232 (cons 0 0 (cons 3749895466741923840 0 (cons 0 0 (cons 0 2639793910305521664 (cons 0 0 (cons 717417273454755840 0 nil)))))))))))))))
noncomputable def B3_p : Row := (cons 1464094087446528 0 (cons 0 0 (cons 18091044583243776 0 (cons 0 0 (cons 0 174814149690261504 (cons 0 0 (cons 842545064319123456 0 (cons 0 0 (cons 0 2128785914606911488 (cons 0 0 (cons 2827349997857538048 0 (cons 0 0 (cons 0 1865502179268231168 (cons 0 0 (cons 482715829637480448 0 nil)))))))))))))))
noncomputable def B3_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 1256 (cons 0 0 (cons 8536 0 (cons 0 0 (cons 0 15024 (cons 0 0 (cons 10480 0 (cons 0 0 (cons 0 2736 nil))))))))))), (cons 0 0 (cons 0 0 (cons 680 0 (cons 0 0 (cons 0 800 (cons 0 0 (cons 0 3184 (cons 0 0 (cons 5800 0 (cons 0 0 (cons 0 2496 nil))))))))))), (cons 0 654 (cons 0 0 (cons 3114 0 (cons 0 0 (cons 0 5106 (cons 0 0 (cons 3876 0 (cons 0 0 (cons 0 1230 nil))))))))), (cons 0 420 (cons 0 0 (cons 4542 0 (cons 0 0 (cons 0 12684 (cons 0 0 (cons 12972 0 (cons 0 0 (cons 0 4410 nil))))))))), (cons 0 0 (cons 327 0 (cons 0 0 (cons 0 2571 (cons 0 0 (cons 5322 0 (cons 0 0 (cons 0 4800 (cons 0 0 (cons 1893 0 (cons 0 0 (cons 0 171 nil)))))))))))), (cons 0 0 (cons 210 0 (cons 0 0 (cons 0 3279 (cons 0 0 (cons 10470 0 (cons 0 0 (cons 0 11649 (cons 0 0 (cons 4404 0 (cons 0 0 (cons 0 156 nil))))))))))))⟩
noncomputable def B3_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 254600 0 (cons 0 0 (cons 3945960 0 (cons 0 0 (cons 0 16615824 (cons 0 0 (cons 27003744 0 (cons 0 0 (cons 0 20581056 (cons 0 0 (cons 6155136 0 nil))))))))))))), (cons 0 0 (cons 0 0 (cons 3255896 0 (cons 0 0 (cons 0 22654752 (cons 0 0 (cons 52387680 0 (cons 0 0 (cons 0 58638264 (cons 0 0 (cons 32478336 0 (cons 0 0 (cons 0 6746976 nil))))))))))))), (cons 0 1314270 (cons 0 0 (cons 15128262 0 (cons 0 0 (cons 0 46815006 (cons 0 0 (cons 59782020 0 (cons 0 0 (cons 0 33384162 (cons 0 0 (cons 6771636 0 nil))))))))))), (cons 1230504 0 (cons 0 0 (cons 0 2963754 (cons 0 0 (cons 0 3673284 (cons 0 0 (cons 8778384 0 (cons 0 0 (cons 0 4836174 (cons 0 0 (cons 1464804 0 nil))))))))))), (cons 0 0 (cons 657135 0 (cons 0 0 (cons 0 10201089 (cons 0 0 (cons 37371564 0 (cons 0 0 (cons 0 57082254 (cons 0 0 (cons 40000203 0 (cons 0 0 (cons 0 11252655 (cons 0 0 (cons 384696 0 nil)))))))))))))), (cons 0 0 (cons 0 615252 (cons 0 0 (cons 3978753 0 (cons 0 0 (cons 0 11018748 (cons 0 0 (cons 18975447 0 (cons 0 0 (cons 0 16007238 (cons 0 0 (cons 5082804 0 (cons 0 0 (cons 0 421686 nil))))))))))))))⟩

theorem B3_n : numsOk 395824185999360 2 5 411 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B3_t B3_x B3_p = true := by decide +kernel

theorem B3_zok : PD.sixOk 2 384 P3.D P3.zRow B3_z = true := by decide +kernel

theorem B3_lok : PD.sixOk 2 631296 (P3.D * 411 * P3.d ^ 2) (P3.lRow 5 411 1) B3_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B3_1 : checkTen 395824185999360 2 3 268435456 (cst 9 0) 512 24 [1, 1, 1, 1, 2, 2, 64, 64, 131072, 131072] [15, 12, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 1] B3_t B3_x B3_p B3_z B3_l B3 = true := by decide +kernel

theorem B3_pos : ModePosW ((5 : ℕ) / (411 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P3.a (zU P3.gx) (zV P3.gm) (zP P3.gp P3.gm)
    (lU ((5 : ℕ) / (411 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P3.a P3.gx) (lV ((5 : ℕ) / (411 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P3.a P3.gm P3.gx) (lP ((5 : ℕ) / (411 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P3.a P3.gp P3.gm P3.gx) :=
  PD.modePosW_of_ok (P := P3) (vn := 5) (vd := 411) (k := 1) (M := 384) (M' := 631296) P3_ok (pipeNums_of_ok B3_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B3_zok B3_lok B3_1 (by change 9 = 3 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 268435456 * 384 * 631296 * 5 = 395824185999360 * 2 ^ 2 * 411; norm_num)

end ShearStability.Cert.PipeData.L628
