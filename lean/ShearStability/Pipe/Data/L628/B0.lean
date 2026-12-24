-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# A wavevector with a weight, B0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def B0 : Form :=
  .cons 0 0 (cons 2971757605930 0 (cons 0 0 (cons 0 2338678458910 (cons 0 0 (cons 25150968280381 0 (cons 0 0 (cons 0 17857903650351 nil))))))) <|
  .cons 0 3 (cons 1202158805239 0 (cons 0 0 (cons 0 9958849823056 (cons 0 0 (cons 18138333827341 0 (cons 0 0 (cons 0 9639198273033 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 2998237335714 (cons 0 0 (cons 1254846726432 0 (cons 0 0 (cons 0 7840937514934 (cons 0 0 (cons 5475243972598 0 nil)))))))) <|
  .cons 0 6 (cons 0 13895349455 (cons 0 0 (cons 701933356729 0 (cons 0 0 (cons 0 1098383124337 (cons 0 0 (cons 423462798351 0 nil))))))) <|
  .cons 0 8 (cons 0 450076267 (cons 0 0 (cons 0 18420218507 (cons 0 0 (cons 36861662287 0 (cons 0 0 (cons 0 18636830854 nil))))))) <|
  .cons 1 1 (cons 2971757605930 0 (cons 0 0 (cons 0 2338678458910 (cons 0 0 (cons 25150968280381 0 (cons 0 0 (cons 0 17857903650351 nil))))))) <|
  .cons 1 2 (cons 0 1202158805239 (cons 0 0 (cons 9958849823056 0 (cons 0 0 (cons 0 18138333827341 (cons 0 0 (cons 9639198273033 0 nil))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 2998237335714 (cons 0 0 (cons 1254846726432 0 (cons 0 0 (cons 0 7840937514934 (cons 0 0 (cons 5475243972598 0 nil)))))))) <|
  .cons 1 7 (cons 0 13895349455 (cons 0 0 (cons 701933356729 0 (cons 0 0 (cons 0 1098383124337 (cons 0 0 (cons 423462798351 0 nil))))))) <|
  .cons 1 9 (cons 0 450076267 (cons 0 0 (cons 0 18420218507 (cons 0 0 (cons 36861662287 0 (cons 0 0 (cons 0 18636830854 nil))))))) <|
  .cons 2 2 (cons 0 32023580776 (cons 0 0 (cons 0 66321892753 (cons 0 0 (cons 889721525562 0 (cons 0 0 (cons 0 529471900143 nil))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 1274961750 (cons 0 0 (cons 48405845312 0 (cons 0 0 (cons 643124261287 0 (cons 0 0 (cons 0 661255452227 nil)))))))) <|
  .cons 2 7 (cons 0 21561821370 (cons 0 0 (cons 28257203651 0 (cons 0 0 (cons 0 19824510290 (cons 0 0 (cons 14958896890 0 nil))))))) <|
  .cons 2 9 (cons 342630434 0 (cons 0 0 (cons 4729819 0 (cons 0 0 (cons 0 864018321 (cons 0 0 (cons 560849463 0 nil))))))) <|
  .cons 3 3 (cons 0 32023580776 (cons 0 0 (cons 0 66321892753 (cons 0 0 (cons 889721525562 0 (cons 0 0 (cons 0 529471900143 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 1274961750 0 (cons 0 0 (cons 0 48405845312 (cons 0 0 (cons 0 643124261287 (cons 0 0 (cons 661255452227 0 nil)))))))) <|
  .cons 3 6 (cons 21561821370 0 (cons 0 0 (cons 0 28257203651 (cons 0 0 (cons 19824510290 0 (cons 0 0 (cons 0 14958896890 nil))))))) <|
  .cons 3 8 (cons 0 342630434 (cons 0 0 (cons 0 4729819 (cons 0 0 (cons 864018321 0 (cons 0 0 (cons 0 560849463 nil))))))) <|
  .cons 4 4 (cons 0 175475097239 (cons 0 0 (cons 944196923560 0 (cons 0 0 (cons 522081509765 0 (cons 0 0 (cons 0 442942825060 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 0 154693723563 (cons 0 0 (cons 159076185895 0 (cons 0 0 (cons 127051327269 0 (cons 0 0 (cons 0 138183693046 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 4801458651 0 (cons 0 0 (cons 0 10941412116 (cons 0 0 (cons 4958472038 0 (cons 0 0 (cons 1189510246 0 nil)))))))) <|
  .cons 5 5 (cons 0 175475097239 (cons 0 0 (cons 944196923560 0 (cons 0 0 (cons 522081509765 0 (cons 0 0 (cons 0 442942825060 nil))))))) <|
  .cons 5 7 (cons 0 0 (cons 0 154693723563 (cons 0 0 (cons 159076185895 0 (cons 0 0 (cons 127051327269 0 (cons 0 0 (cons 0 138183693046 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 4801458651 0 (cons 0 0 (cons 0 10941412116 (cons 0 0 (cons 4958472038 0 (cons 0 0 (cons 1189510246 0 nil)))))))) <|
  .cons 6 6 (cons 15213875475 0 (cons 0 0 (cons 52657295355 0 (cons 0 0 (cons 0 59414278634 (cons 0 0 (cons 10662617735 0 nil))))))) <|
  .cons 6 8 (cons 0 825662065 (cons 0 0 (cons 0 3027464494 (cons 0 0 (cons 6158910464 0 (cons 0 0 (cons 0 2354677180 nil))))))) <|
  .cons 7 7 (cons 15213875475 0 (cons 0 0 (cons 52657295355 0 (cons 0 0 (cons 0 59414278634 (cons 0 0 (cons 10662617735 0 nil))))))) <|
  .cons 7 9 (cons 0 825662065 (cons 0 0 (cons 0 3027464494 (cons 0 0 (cons 6158910464 0 (cons 0 0 (cons 0 2354677180 nil))))))) <|
  .cons 8 8 (cons 12129785 0 (cons 0 0 (cons 42421172 0 (cons 0 0 (cons 0 120692725 (cons 0 0 (cons 69932013 0 nil))))))) <|
  .cons 9 9 (cons 12129785 0 (cons 0 0 (cons 42421172 0 (cons 0 0 (cons 0 120692725 (cons 0 0 (cons 69932013 0 nil))))))) <|
  .nil

noncomputable def B0_t : Row := (cons 0 0 (cons 0 28243704938496 nil))
noncomputable def B0_x : Row := (cons 120777867264 0 (cons 0 0 (cons 0 291749658624 (cons 0 0 (cons 0 1853774610432 (cons 0 0 (cons 21339070758912 0 (cons 0 0 (cons 0 68790301605888 (cons 0 0 (cons 101722424770560 0 (cons 0 0 (cons 0 71608992792576 (cons 0 0 (cons 19461189058560 0 nil)))))))))))))))
noncomputable def B0_p : Row := (cons 158864375808 0 (cons 0 0 (cons 1963003969536 0 (cons 0 0 (cons 0 18968549228544 (cons 0 0 (cons 91421990486016 0 (cons 0 0 (cons 0 230988054970368 (cons 0 0 (cons 306787109142528 0 (cons 0 0 (cons 0 202419941326848 (cons 0 0 (cons 52378019708928 0 nil)))))))))))))))
noncomputable def B0_z : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 0 16 (cons 0 0 (cons 24 0 (cons 0 0 (cons 0 10 (cons 0 0 (cons 4 0 (cons 0 0 (cons 0 2 nil))))))))))), (cons 100 0 (cons 0 0 (cons 0 484 (cons 0 0 (cons 582 0 (cons 0 0 (cons 0 248 (cons 0 0 (cons 50 0 nil))))))))), nil, (cons 0 0 (cons 0 50 (cons 0 0 (cons 363 0 (cons 0 0 (cons 0 485 (cons 0 0 (cons 217 0 (cons 0 0 (cons 0 45 nil)))))))))), nil⟩
noncomputable def B0_l : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 0 240 (cons 0 0 (cons 300 0 (cons 0 0 (cons 0 240 (cons 0 0 (cons 200 0 nil))))))))), (cons 2420 0 (cons 0 0 (cons 0 14928 (cons 0 0 (cons 16092 0 (cons 0 0 (cons 0 6055 (cons 0 0 (cons 822 0 (cons 0 0 (cons 0 411 nil))))))))))), nil, (cons 0 0 (cons 0 1210 (cons 0 0 (cons 8730 0 (cons 0 0 (cons 0 9300 (cons 0 0 (cons 3500 0 nil)))))))), nil⟩

theorem B0_n : numsOk 171798691840 1 5 411 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B0_t B0_x B0_p = true := by decide +kernel

theorem B0_zok : PD.sixOk 1 64 P0.D P0.zRow B0_z = true := by decide +kernel

theorem B0_lok : PD.sixOk 1 6576 (P0.D * 411 * P0.d ^ 2) (P0.lRow 5 411 1) B0_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B0_1 : checkTen 171798691840 1 0 16777216 (cst 0 0) 512 23 [1, 1, 8, 8, 4, 4, 16, 16, 1024, 1024] [20, 16, 18, 15, 16, 13, 14, 15, 12, 13, 14, 11, 12, 13, 10, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3] B0_t B0_x B0_p B0_z B0_l B0 = true := by decide +kernel

theorem B0_pos : ModePosW ((5 : ℕ) / (411 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P0.a (zU P0.gx) (zV P0.gm) (zP P0.gp P0.gm)
    (lU ((5 : ℕ) / (411 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P0.a P0.gx) (lV ((5 : ℕ) / (411 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P0.a P0.gm P0.gx) (lP ((5 : ℕ) / (411 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P0.a P0.gp P0.gm P0.gx) :=
  PD.modePosW_of_ok (P := P0) (vn := 5) (vd := 411) (k := 1) (M := 64) (M' := 6576) P0_ok (pipeNums_of_ok B0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B0_zok B0_lok B0_1 (by change 0 = 0 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 16777216 * 64 * 6576 * 5 = 171798691840 * 1 ^ 2 * 411; norm_num)

end ShearStability.Cert.PipeData.L628
