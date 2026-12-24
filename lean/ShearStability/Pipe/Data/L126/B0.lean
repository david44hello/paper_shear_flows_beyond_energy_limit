-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# A wavevector with a weight, B0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L126

open ShearStability.Tube Row

noncomputable def B0 : Form :=
  .cons 0 0 (cons 38045187278790 0 (cons 0 0 (cons 184384121931633 0 (cons 0 0 (cons 0 219943452199179 (cons 0 0 (cons 123264173053016 0 nil))))))) <|
  .cons 0 3 (cons 14912442514693 0 (cons 0 0 (cons 0 90353743223077 (cons 0 0 (cons 100410531590572 0 (cons 0 0 (cons 0 26009943708638 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 58885993786786 (cons 0 0 (cons 36970368018217 0 (cons 0 0 (cons 0 61801152849036 (cons 0 0 (cons 20280252607370 0 nil)))))))) <|
  .cons 0 6 (cons 470796395754 0 (cons 0 0 (cons 0 6448032499436 (cons 0 0 (cons 13271597876450 0 (cons 0 0 (cons 0 7619216242104 nil))))))) <|
  .cons 0 8 (cons 5342328206 0 (cons 0 0 (cons 19732913366 0 (cons 0 0 (cons 0 63447117845 (cons 0 0 (cons 38923811145 0 nil))))))) <|
  .cons 1 1 (cons 38045187278790 0 (cons 0 0 (cons 184384121931633 0 (cons 0 0 (cons 0 219943452199179 (cons 0 0 (cons 123264173053016 0 nil))))))) <|
  .cons 1 2 (cons 0 14912442514693 (cons 0 0 (cons 90353743223077 0 (cons 0 0 (cons 0 100410531590572 (cons 0 0 (cons 26009943708638 0 nil))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 58885993786786 (cons 0 0 (cons 36970368018217 0 (cons 0 0 (cons 0 61801152849036 (cons 0 0 (cons 20280252607370 0 nil)))))))) <|
  .cons 1 7 (cons 470796395754 0 (cons 0 0 (cons 0 6448032499436 (cons 0 0 (cons 13271597876450 0 (cons 0 0 (cons 0 7619216242104 nil))))))) <|
  .cons 1 9 (cons 5342328206 0 (cons 0 0 (cons 19732913366 0 (cons 0 0 (cons 0 63447117845 (cons 0 0 (cons 38923811145 0 nil))))))) <|
  .cons 2 2 (cons 0 816611937288 (cons 0 0 (cons 5786857187597 0 (cons 0 0 (cons 0 1483352192880 (cons 0 0 (cons 781702175847 0 nil))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 1143932805413 (cons 0 0 (cons 11368679817178 0 (cons 0 0 (cons 0 22375344838429 (cons 0 0 (cons 13299718384512 0 nil)))))))) <|
  .cons 2 7 (cons 401628156186 0 (cons 0 0 (cons 0 1059590356316 (cons 0 0 (cons 1708541743783 0 (cons 0 0 (cons 0 1010842898260 nil))))))) <|
  .cons 2 9 (cons 0 1669936961 (cons 0 0 (cons 5020696386 0 (cons 0 0 (cons 0 6348956046 (cons 0 0 (cons 2146339606 0 nil))))))) <|
  .cons 3 3 (cons 0 816611937288 (cons 0 0 (cons 5786857187597 0 (cons 0 0 (cons 0 1483352192880 (cons 0 0 (cons 781702175847 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 1143932805413 0 (cons 0 0 (cons 0 11368679817178 (cons 0 0 (cons 22375344838429 0 (cons 0 0 (cons 0 13299718384512 nil)))))))) <|
  .cons 3 6 (cons 0 401628156186 (cons 0 0 (cons 1059590356316 0 (cons 0 0 (cons 0 1708541743783 (cons 0 0 (cons 1010842898260 0 nil))))))) <|
  .cons 3 8 (cons 1669936961 0 (cons 0 0 (cons 0 5020696386 (cons 0 0 (cons 6348956046 0 (cons 0 0 (cons 0 2146339606 nil))))))) <|
  .cons 4 4 (cons 0 2066478994517 (cons 0 0 (cons 10973099602866 0 (cons 0 0 (cons 13106208053798 0 (cons 0 0 (cons 0 8948853230942 nil))))))) <|
  .cons 4 6 (cons 0 0 (cons 884192616205 0 (cons 0 0 (cons 132966002967 0 (cons 0 0 (cons 0 4412769408848 (cons 0 0 (cons 3504578385897 0 nil)))))))) <|
  .cons 4 8 (cons 0 0 (cons 0 10911817385 (cons 0 0 (cons 25705694091 0 (cons 0 0 (cons 0 6982080610 (cons 0 0 (cons 0 6722381683 nil)))))))) <|
  .cons 5 5 (cons 0 2066478994517 (cons 0 0 (cons 10973099602866 0 (cons 0 0 (cons 13106208053798 0 (cons 0 0 (cons 0 8948853230942 nil))))))) <|
  .cons 5 7 (cons 0 0 (cons 884192616205 0 (cons 0 0 (cons 132966002967 0 (cons 0 0 (cons 0 4412769408848 (cons 0 0 (cons 3504578385897 0 nil)))))))) <|
  .cons 5 9 (cons 0 0 (cons 0 10911817385 (cons 0 0 (cons 25705694091 0 (cons 0 0 (cons 0 6982080610 (cons 0 0 (cons 0 6722381683 nil)))))))) <|
  .cons 6 6 (cons 109066215184 0 (cons 0 0 (cons 26013653315 0 (cons 0 0 (cons 93359902036 0 (cons 0 0 (cons 0 150658397785 nil))))))) <|
  .cons 6 8 (cons 0 1082397676 (cons 0 0 (cons 0 1725445071 (cons 0 0 (cons 3933366751 0 (cons 0 0 (cons 0 1328417620 nil))))))) <|
  .cons 7 7 (cons 109066215184 0 (cons 0 0 (cons 26013653315 0 (cons 0 0 (cons 93359902036 0 (cons 0 0 (cons 0 150658397785 nil))))))) <|
  .cons 7 9 (cons 0 1082397676 (cons 0 0 (cons 0 1725445071 (cons 0 0 (cons 3933366751 0 (cons 0 0 (cons 0 1328417620 nil))))))) <|
  .cons 8 8 (cons 2967678 0 (cons 0 0 (cons 8501953 0 (cons 0 0 (cons 0 25400724 (cons 0 0 (cons 15417407 0 nil))))))) <|
  .cons 9 9 (cons 2967678 0 (cons 0 0 (cons 8501953 0 (cons 0 0 (cons 0 25400724 (cons 0 0 (cons 15417407 0 nil))))))) <|
  .nil

noncomputable def B0_t : Row := (cons 0 0 (cons 0 479936825524224 nil))
noncomputable def B0_x : Row := (cons 499125583872 0 (cons 0 0 (cons 0 1041618567168 (cons 0 0 (cons 7189490958336 0 (cons 0 0 (cons 0 50180543741952 (cons 0 0 (cons 156908285853696 0 (cons 0 0 (cons 0 227091155779584 (cons 0 0 (cons 155144296857600 0 (cons 0 0 (cons 0 40873259040768 nil)))))))))))))))
noncomputable def B0_p : Row := (cons 1592121360384 0 (cons 0 0 (cons 60873639985152 0 (cons 0 0 (cons 0 444110318862336 (cons 0 0 (cons 1881561906413568 0 (cons 0 0 (cons 0 4714138728529920 (cons 0 0 (cons 6557514095001600 0 (cons 0 0 (cons 0 4606998023503872 (cons 0 0 (cons 1273176221810688 0 nil)))))))))))))))
noncomputable def B0_z : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 25 0 (cons 0 0 (cons 0 37 (cons 0 0 (cons 16 0 (cons 0 0 (cons 0 7 (cons 0 0 (cons 3 0 nil))))))))))), (cons 0 164 (cons 0 0 (cons 792 0 (cons 0 0 (cons 0 948 (cons 0 0 (cons 400 0 (cons 0 0 (cons 0 80 nil))))))))), nil, (cons 0 0 (cons 82 0 (cons 0 0 (cons 0 594 (cons 0 0 (cons 790 0 (cons 0 0 (cons 0 350 (cons 0 0 (cons 72 0 nil)))))))))), nil⟩
noncomputable def B0_l : Six := ⟨nil, (cons 0 0 (cons 0 0 (cons 1480 0 (cons 0 0 (cons 0 1920 (cons 0 0 (cons 1680 0 (cons 0 0 (cons 0 1200 nil))))))))), (cons 0 15840 (cons 0 0 (cons 97665 0 (cons 0 0 (cons 0 104301 (cons 0 0 (cons 39568 0 (cons 0 0 (cons 0 6111 (cons 0 0 (cons 2619 0 nil))))))))))), nil, (cons 0 0 (cons 7920 0 (cons 0 0 (cons 0 56880 (cons 0 0 (cons 60000 0 (cons 0 0 (cons 0 22400 nil)))))))), nil⟩

theorem B0_n : numsOk 2748779069440 1 10 873 (2 ^ 21) tB (Row.sq (rowX b₀ b₁ b₂)) (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) B0_t B0_x B0_p = true := by decide +kernel

theorem B0_zok : PD.sixOk 1 64 P0.D P0.zRow B0_z = true := by decide +kernel

theorem B0_lok : PD.sixOk 1 27936 (P0.D * 873 * P0.d ^ 2) (P0.lRow 10 873 1) B0_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem B0_1 : checkTen 2748779069440 1 0 67108864 (cst 0 0) 512 23 [1, 1, 8, 8, 4, 4, 32, 32, 8192, 8192] [27, 22, 18, 20, 16, 18, 20, 16, 18, 15, 16, 18, 20, 16, 18, 15, 12, 13, 14, 11, 12, 13, 14, 11, 12, 13, 10, 11, 9, 9, 9, 9, 6, 6, 6, 6, 6, 5, 2] B0_t B0_x B0_p B0_z B0_l B0 = true := by decide +kernel

theorem B0_pos : ModePosW ((10 : ℕ) / (873 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (Row.sq (rowX b₀ b₁ b₂)) (2 ^ 21)) (rf (Row.sq (rowP b₀ b₁ b₂ b₃ b₄)) (2 ^ 21)) P0.a (zU P0.gx) (zV P0.gm) (zP P0.gp P0.gm)
    (lU ((10 : ℕ) / (873 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P0.a P0.gx) (lV ((10 : ℕ) / (873 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P0.a P0.gm P0.gx) (lP ((10 : ℕ) / (873 : ℕ) : ℝ) ((1 : ℕ) : ℝ) P0.a P0.gp P0.gm P0.gx) :=
  PD.modePosW_of_ok (P := P0) (vn := 10) (vd := 873) (k := 1) (M := 64) (M' := 27936) P0_ok (pipeNums_of_ok B0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) B0_zok B0_lok B0_1 (by change 0 = 0 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 67108864 * 64 * 27936 * 10 = 2748779069440 * 1 ^ 2 * 873; norm_num)

end ShearStability.Cert.PipeData.L126
