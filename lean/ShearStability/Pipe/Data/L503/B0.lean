-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L503.Profile

/-!
# A wavevector with a weight, B0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L503

open ShearStability.Tube Row

noncomputable def B0 : Form :=
  .cons 0 0 (cons 44716869527234 0 (cons 0 0 (cons 0 4520260296155 (cons 0 0 (cons 326339095852996 0 (cons 0 0 (cons 0 238570609510473 nil))))))) <|
  .cons 0 3 (cons 18633330019649 0 (cons 0 0 (cons 0 149982258065515 (cons 0 0 (cons 267207469043786 0 (cons 0 0 (cons 0 139610703104559 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 48683569215389 (cons 0 0 (cons 11821052259047 0 (cons 0 0 (cons 0 101734162965093 (cons 0 0 (cons 72464232151687 0 nil)))))))) <|
  .cons 0 6 (cons 29555158518 0 (cons 0 0 (cons 0 11319959801363 (cons 0 0 (cons 16820770967471 0 (cons 0 0 (cons 0 5802388610614 nil))))))) <|
  .cons 0 8 (cons 1563663559 0 (cons 0 0 (cons 82664817731 0 (cons 0 0 (cons 0 161518822348 (cons 0 0 (cons 80086325166 0 nil))))))) <|
  .cons 1 1 (cons 44716869527234 0 (cons 0 0 (cons 0 4520260296155 (cons 0 0 (cons 326339095852996 0 (cons 0 0 (cons 0 238570609510473 nil))))))) <|
  .cons 1 2 (cons 0 18633330019649 (cons 0 0 (cons 149982258065515 0 (cons 0 0 (cons 0 267207469043786 (cons 0 0 (cons 139610703104559 0 nil))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 48683569215389 (cons 0 0 (cons 11821052259047 0 (cons 0 0 (cons 0 101734162965093 (cons 0 0 (cons 72464232151687 0 nil)))))))) <|
  .cons 1 7 (cons 29555158518 0 (cons 0 0 (cons 0 11319959801363 (cons 0 0 (cons 16820770967471 0 (cons 0 0 (cons 0 5802388610614 nil))))))) <|
  .cons 1 9 (cons 1563663559 0 (cons 0 0 (cons 82664817731 0 (cons 0 0 (cons 0 161518822348 (cons 0 0 (cons 80086325166 0 nil))))))) <|
  .cons 2 2 (cons 0 587230769351 (cons 0 0 (cons 0 187279755430 (cons 0 0 (cons 12380662643106 0 (cons 0 0 (cons 0 7429017275513 nil))))))) <|
  .cons 2 5 (cons 0 0 (cons 32615252731 0 (cons 0 0 (cons 1551889064169 0 (cons 0 0 (cons 6971841526885 0 (cons 0 0 (cons 0 8012883180955 nil)))))))) <|
  .cons 2 7 (cons 376504863397 0 (cons 0 0 (cons 0 576523882724 (cons 0 0 (cons 557820998849 0 (cons 0 0 (cons 0 357890896466 nil))))))) <|
  .cons 2 9 (cons 0 1455527665 (cons 0 0 (cons 1060574614 0 (cons 0 0 (cons 872070185 0 (cons 0 0 (cons 0 1025720588 nil))))))) <|
  .cons 3 3 (cons 0 587230769351 (cons 0 0 (cons 0 187279755430 (cons 0 0 (cons 12380662643106 0 (cons 0 0 (cons 0 7429017275513 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 32615252731 (cons 0 0 (cons 0 1551889064169 (cons 0 0 (cons 0 6971841526885 (cons 0 0 (cons 8012883180955 0 nil)))))))) <|
  .cons 3 6 (cons 0 376504863397 (cons 0 0 (cons 576523882724 0 (cons 0 0 (cons 0 557820998849 (cons 0 0 (cons 357890896466 0 nil))))))) <|
  .cons 3 8 (cons 1455527665 0 (cons 0 0 (cons 0 1060574614 (cons 0 0 (cons 0 872070185 (cons 0 0 (cons 1025720588 0 nil))))))) <|
  .cons 4 4 (cons 0 2967011789394 (cons 0 0 (cons 15981679029722 0 (cons 0 0 (cons 6805027526298 0 (cons 0 0 (cons 0 6228781980184 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 2321939250777 0 (cons 0 0 (cons 0 2283822402241 (cons 0 0 (cons 0 1848100609769 (cons 0 0 (cons 1909314586495 0 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 0 18560958812 (cons 0 0 (cons 42072745193 0 (cons 0 0 (cons 0 19612499686 (cons 0 0 (cons 0 3875461231 nil)))))))) <|
  .cons 5 5 (cons 0 2967011789394 (cons 0 0 (cons 15981679029722 0 (cons 0 0 (cons 6805027526298 0 (cons 0 0 (cons 0 6228781980184 nil))))))) <|
  .cons 5 7 (cons 0 0 (cons 2321939250777 0 (cons 0 0 (cons 0 2283822402241 (cons 0 0 (cons 0 1848100609769 (cons 0 0 (cons 1909314586495 0 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 0 18560958812 (cons 0 0 (cons 42072745193 0 (cons 0 0 (cons 0 19612499686 (cons 0 0 (cons 0 3875461231 nil)))))))) <|
  .cons 6 6 (cons 339981748084 0 (cons 0 0 (cons 736120498268 0 (cons 0 0 (cons 0 789229406086 (cons 0 0 (cons 92050204337 0 nil))))))) <|
  .cons 6 8 (cons 0 4667434294 (cons 0 0 (cons 0 10898290182 (cons 0 0 (cons 24066434995 0 (cons 0 0 (cons 0 8763313103 nil))))))) <|
  .cons 7 7 (cons 339981748084 0 (cons 0 0 (cons 736120498268 0 (cons 0 0 (cons 0 789229406086 (cons 0 0 (cons 92050204337 0 nil))))))) <|
  .cons 7 9 (cons 0 4667434294 (cons 0 0 (cons 0 10898290182 (cons 0 0 (cons 24066434995 0 (cons 0 0 (cons 0 8763313103 nil))))))) <|
  .cons 8 8 (cons 17403291 0 (cons 0 0 (cons 39728331 0 (cons 0 0 (cons 0 128346790 (cons 0 0 (cons 75311019 0 nil))))))) <|
  .cons 9 9 (cons 17403291 0 (cons 0 0 (cons 39728331 0 (cons 0 0 (cons 0 128346790 (cons 0 0 (cons 75311019 0 nil))))))) <|
  .nil

noncomputable def B0_t : Row := (cons 0 0 (cons 0 452449034829824 nil))
noncomputable def B0_x : Row := (cons 1105043390464 0 (cons 0 0 (cons 0 3366477365248 (cons 0 0 (cons 0 15402432200704 (cons 0 0 (cons 199284715945984 0 (cons 0 0 (cons 0 644821943844864 (cons 0 0 (cons 945714666012672 0 (cons 0 0 (cons 0 658862057324544 (cons 0 0 (cons 177283522101248 0 nil)))))))))))))))
noncomputable def B0_p : Row := (cons 1491549683712 0 (cons 0 0 (cons 19222620274688 0 (cons 0 0 (cons 0 187278749597696 (cons 0 0 (cons 901937084104704 0 (cons 0 0 (cons 0 2266296316723200 (cons 0 0 (cons 2991122042847232 0 (cons 0 0 (cons 0 1962071528439808 (cons 0 0 (cons 505128127430656 0 nil)))))))))))))))
noncomputable def B0_z : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 12 0 (cons 0 0 (cons 0 18 (cons 0 0 (cons 8 0 (cons 0 0 (cons 0 3 (cons 0 0 (cons 1 0 nil))))))))))), (cons 0 78 (cons 0 0 (cons 376 0 (cons 0 0 (cons 0 450 (cons 0 0 (cons 192 0 (cons 0 0 (cons 0 40 nil))))))))), nil, (cons 0 0 (cons 39 0 (cons 0 0 (cons 0 282 (cons 0 0 (cons 375 0 (cons 0 0 (cons 0 168 (cons 0 0 (cons 36 0 nil)))))))))), nil⟩
noncomputable def B0_l : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 720 0 (cons 0 0 (cons 0 960 (cons 0 0 (cons 720 0 (cons 0 0 (cons 0 400 nil))))))))), (cons 0 7520 (cons 0 0 (cons 45876 0 (cons 0 0 (cons 0 49374 (cons 0 0 (cons 19384 0 (cons 0 0 (cons 0 2469 (cons 0 0 (cons 823 0 nil))))))))))), nil, (cons 0 0 (cons 3760 0 (cons 0 0 (cons 0 27000 (cons 0 0 (cons 28800 0 (cons 0 0 (cons 0 11200 nil)))))))), nil⟩

theorem B0_n : numsOk 2748779069440 1 10 823 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B0_t B0_x B0_p = true := by decide +kernel

theorem B0_zok : PD.sixOk 1 64 P0.D P0.zRow B0_z = true := by decide +kernel

theorem B0_lok : PD.sixOk 1 26336 (P0.D * 823 * P0.d ^ 2) (P0.lRow 10 823 1) B0_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B0_1 : checkTen 2748779069440 1 0 67108864 (cst 0 0) 512 23 [1, 1, 8, 8, 4, 4, 16, 16, 4096, 4096] [27, 22, 18, 20, 16, 18, 20, 16, 18, 15, 16, 18, 15, 16, 13, 14, 15, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4] B0_t B0_x B0_p B0_z B0_l B0 = true := by decide +kernel

theorem B0_pos : ModePosW ((10 : ℕ) / (823 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P0.a (zU P0.gx) (zV P0.gm) (zP P0.gp P0.gm)
    (lU ((10 : ℕ) / (823 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P0.a P0.gx) (lV ((10 : ℕ) / (823 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P0.a P0.gm P0.gx) (lP ((10 : ℕ) / (823 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P0.a P0.gp P0.gm P0.gx) :=
  PD.modePosW_of_ok (P := P0) (vn := 10) (vd := 823) (k := 1) (M := 64) (M' := 26336) P0_ok (pipeNums_of_ok B0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B0_zok B0_lok B0_1 (by change 0 = 0 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 67108864 * 64 * 26336 * 10 = 2748779069440 * 1 ^ 2 * 823; norm_num)

end ShearStability.Cert.PipeData.L503
