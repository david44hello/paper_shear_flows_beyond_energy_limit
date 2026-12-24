-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L314.Profile

/-!
# A wavevector with a weight, B0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L314

open ShearStability.Tube Row

noncomputable def B0 : Form :=
  .cons 0 0 (cons 45545403637736 0 (cons 0 0 (cons 0 14465837976790 (cons 0 0 (cons 346279212135598 0 (cons 0 0 (cons 0 249648053845309 nil))))))) <|
  .cons 0 3 (cons 18912166215244 0 (cons 0 0 (cons 0 153429099793771 (cons 0 0 (cons 274991748022315 0 (cons 0 0 (cons 0 144339050787875 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 48384606304705 (cons 0 0 (cons 16769672524269 0 (cons 0 0 (cons 0 112204366647860 (cons 0 0 (cons 77770266447915 0 nil)))))))) <|
  .cons 0 6 (cons 0 36241765299 (cons 0 0 (cons 0 9732012809175 (cons 0 0 (cons 15515026467360 0 (cons 0 0 (cons 0 6009875523750 nil))))))) <|
  .cons 0 8 (cons 3097618770 0 (cons 0 0 (cons 63813013293 0 (cons 0 0 (cons 0 131131917115 (cons 0 0 (cons 66955453296 0 nil))))))) <|
  .cons 1 1 (cons 45545403637736 0 (cons 0 0 (cons 0 14465837976790 (cons 0 0 (cons 346279212135598 0 (cons 0 0 (cons 0 249648053845309 nil))))))) <|
  .cons 1 2 (cons 0 18912166215244 (cons 0 0 (cons 153429099793771 0 (cons 0 0 (cons 0 274991748022315 (cons 0 0 (cons 144339050787875 0 nil))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 48384606304705 (cons 0 0 (cons 16769672524269 0 (cons 0 0 (cons 0 112204366647860 (cons 0 0 (cons 77770266447915 0 nil)))))))) <|
  .cons 1 7 (cons 0 36241765299 (cons 0 0 (cons 0 9732012809175 (cons 0 0 (cons 15515026467360 0 (cons 0 0 (cons 0 6009875523750 nil))))))) <|
  .cons 1 9 (cons 3097618770 0 (cons 0 0 (cons 63813013293 0 (cons 0 0 (cons 0 131131917115 (cons 0 0 (cons 66955453296 0 nil))))))) <|
  .cons 2 2 (cons 0 522807801026 (cons 0 0 (cons 0 552895976624 (cons 0 0 (cons 12965179991103 0 (cons 0 0 (cons 0 7702622486936 nil))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 80247316072 (cons 0 0 (cons 1758884209723 0 (cons 0 0 (cons 7425530871059 0 (cons 0 0 (cons 0 8585131557815 nil)))))))) <|
  .cons 2 7 (cons 385246390702 0 (cons 0 0 (cons 0 597135383131 (cons 0 0 (cons 540974863801 0 (cons 0 0 (cons 0 337602341343 nil))))))) <|
  .cons 2 9 (cons 0 1566055190 (cons 0 0 (cons 1083920713 0 (cons 0 0 (cons 1485777187 0 (cons 0 0 (cons 0 1374562093 nil))))))) <|
  .cons 3 3 (cons 0 522807801026 (cons 0 0 (cons 0 552895976624 (cons 0 0 (cons 12965179991103 0 (cons 0 0 (cons 0 7702622486936 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 80247316072 0 (cons 0 0 (cons 0 1758884209723 (cons 0 0 (cons 0 7425530871059 (cons 0 0 (cons 8585131557815 0 nil)))))))) <|
  .cons 3 6 (cons 0 385246390702 (cons 0 0 (cons 597135383131 0 (cons 0 0 (cons 0 540974863801 (cons 0 0 (cons 337602341343 0 nil))))))) <|
  .cons 3 8 (cons 1566055190 0 (cons 0 0 (cons 0 1083920713 (cons 0 0 (cons 0 1485777187 (cons 0 0 (cons 1374562093 0 nil))))))) <|
  .cons 4 4 (cons 0 2823837155436 (cons 0 0 (cons 15154333403850 0 (cons 0 0 (cons 7979776605337 0 (cons 0 0 (cons 0 6723884028992 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 2307155872430 0 (cons 0 0 (cons 0 2344379273057 (cons 0 0 (cons 0 2058260177617 (cons 0 0 (cons 2202598939748 0 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 0 18207949271 (cons 0 0 (cons 41601349536 0 (cons 0 0 (cons 0 18872334366 (cons 0 0 (cons 0 4487374202 nil)))))))) <|
  .cons 5 5 (cons 0 2823837155436 (cons 0 0 (cons 15154333403850 0 (cons 0 0 (cons 7979776605337 0 (cons 0 0 (cons 0 6723884028992 nil))))))) <|
  .cons 5 7 (cons 0 0 (cons 2307155872430 0 (cons 0 0 (cons 0 2344379273057 (cons 0 0 (cons 0 2058260177617 (cons 0 0 (cons 2202598939748 0 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 0 18207949271 (cons 0 0 (cons 41601349536 0 (cons 0 0 (cons 0 18872334366 (cons 0 0 (cons 0 4487374202 nil)))))))) <|
  .cons 6 6 (cons 235622638099 0 (cons 0 0 (cons 805749913467 0 (cons 0 0 (cons 0 914079543632 (cons 0 0 (cons 160261913364 0 nil))))))) <|
  .cons 6 8 (cons 0 3154462986 (cons 0 0 (cons 0 11704434443 (cons 0 0 (cons 23782371919 0 (cons 0 0 (cons 0 9170954535 nil))))))) <|
  .cons 7 7 (cons 235622638099 0 (cons 0 0 (cons 805749913467 0 (cons 0 0 (cons 0 914079543632 (cons 0 0 (cons 160261913364 0 nil))))))) <|
  .cons 7 9 (cons 0 3154462986 (cons 0 0 (cons 0 11704434443 (cons 0 0 (cons 23782371919 0 (cons 0 0 (cons 0 9170954535 nil))))))) <|
  .cons 8 8 (cons 11464981 0 (cons 0 0 (cons 41243800 0 (cons 0 0 (cons 0 116245896 (cons 0 0 (cons 67301306 0 nil))))))) <|
  .cons 9 9 (cons 11464981 0 (cons 0 0 (cons 41243800 0 (cons 0 0 (cons 0 116245896 (cons 0 0 (cons 67301306 0 nil))))))) <|
  .nil

noncomputable def B0_t : Row := (cons 0 0 (cons 0 454648058085376 nil))
noncomputable def B0_x : Row := (cons 1423680208896 0 (cons 0 0 (cons 0 5198047870976 (cons 0 0 (cons 0 17112779194368 (cons 0 0 (cons 264685282656256 0 (cons 0 0 (cons 0 874933327757312 (cons 0 0 (cons 1289093867503616 0 (cons 0 0 (cons 0 897681426481152 (cons 0 0 (cons 240936683831296 0 nil)))))))))))))))
noncomputable def B0_p : Row := (cons 2010105511936 0 (cons 0 0 (cons 28121532203008 0 (cons 0 0 (cons 0 269071657205760 (cons 0 0 (cons 1303942242893824 0 (cons 0 0 (cons 0 3311706389479424 (cons 0 0 (cons 4418862186102784 0 (cons 0 0 (cons 0 2928607529795584 (cons 0 0 (cons 761323343577088 0 nil)))))))))))))))
noncomputable def B0_z : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 15 0 (cons 0 0 (cons 0 22 (cons 0 0 (cons 9 0 (cons 0 0 (cons 0 4 (cons 0 0 (cons 2 0 nil))))))))))), (cons 0 98 (cons 0 0 (cons 476 0 (cons 0 0 (cons 0 576 (cons 0 0 (cons 248 0 (cons 0 0 (cons 0 50 nil))))))))), nil, (cons 0 0 (cons 49 0 (cons 0 0 (cons 0 357 (cons 0 0 (cons 480 0 (cons 0 0 (cons 0 217 (cons 0 0 (cons 45 0 nil)))))))))), nil⟩
noncomputable def B0_l : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 880 0 (cons 0 0 (cons 0 1080 (cons 0 0 (cons 960 0 (cons 0 0 (cons 0 800 nil))))))))), (cons 0 9520 (cons 0 0 (cons 58485 0 (cons 0 0 (cons 0 62834 (cons 0 0 (cons 23443 0 (cons 0 0 (cons 0 3308 (cons 0 0 (cons 1654 0 nil))))))))))), nil, (cons 0 0 (cons 4760 0 (cons 0 0 (cons 0 34560 (cons 0 0 (cons 37200 0 (cons 0 0 (cons 0 14000 nil)))))))), nil⟩

theorem B0_n : numsOk 2748779069440 1 10 827 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B0_t B0_x B0_p = true := by decide +kernel

theorem B0_zok : PD.sixOk 1 64 P0.D P0.zRow B0_z = true := by decide +kernel

theorem B0_lok : PD.sixOk 1 26464 (P0.D * 827 * P0.d ^ 2) (P0.lRow 10 827 1) B0_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B0_1 : checkTen 2748779069440 1 0 67108864 (cst 0 0) 512 23 [1, 1, 8, 8, 4, 4, 16, 16, 4096, 4096] [20, 22, 18, 15, 16, 18, 15, 16, 13, 14, 15, 16, 13, 14, 15, 12, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3] B0_t B0_x B0_p B0_z B0_l B0 = true := by decide +kernel

theorem B0_pos : ModePosW ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P0.a (zU P0.gx) (zV P0.gm) (zP P0.gp P0.gm)
    (lU ((10 : ℕ) / (827 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P0.a P0.gx) (lV ((10 : ℕ) / (827 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P0.a P0.gm P0.gx) (lP ((10 : ℕ) / (827 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P0.a P0.gp P0.gm P0.gx) :=
  PD.modePosW_of_ok (P := P0) (vn := 10) (vd := 827) (k := 1) (M := 64) (M' := 26464) P0_ok (pipeNums_of_ok B0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B0_zok B0_lok B0_1 (by change 0 = 0 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 67108864 * 64 * 26464 * 10 = 2748779069440 * 1 ^ 2 * 827; norm_num)

end ShearStability.Cert.PipeData.L314
