-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L628.Profile

/-!
# A wavevector with a weight, C3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L628

open ShearStability.Tube Row

noncomputable def C3 : Form :=
  .cons 0 0 (cons 3979977559876 0 (cons 0 0 (cons 0 7788830960731 (cons 0 0 (cons 4227521232603 0 nil))))) <|
  .cons 0 2 (cons 0 17205022903 (cons 0 0 (cons 486870926967 0 (cons 0 0 (cons 312331635399 0 nil))))) <|
  .cons 0 3 (cons 0 69148933716 (cons 0 0 (cons 0 45933720013 (cons 0 0 (cons 122555359176 0 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 269505133076 0 (cons 0 0 (cons 0 724574230546 (cons 0 0 (cons 191655259720 0 nil)))))) <|
  .cons 0 5 (cons 0 0 (cons 0 552829280097 (cons 0 0 (cons 1224990414474 0 (cons 0 0 (cons 0 662424189500 nil)))))) <|
  .cons 0 6 (cons 24840727995 0 (cons 0 0 (cons 0 45564654005 (cons 0 0 (cons 20509455527 0 nil))))) <|
  .cons 0 7 (cons 0 10594835456 (cons 0 0 (cons 29086730299 0 (cons 0 0 (cons 0 18446488051 nil))))) <|
  .cons 0 8 (cons 232441893 0 (cons 0 0 (cons 0 164036686 (cons 0 0 (cons 0 52731136 nil))))) <|
  .cons 0 9 (cons 290346586 0 (cons 0 0 (cons 0 288036984 (cons 0 0 (cons 32083270 0 nil))))) <|
  .cons 1 1 (cons 3979977559876 0 (cons 0 0 (cons 0 7788830960731 (cons 0 0 (cons 4227521232603 0 nil))))) <|
  .cons 1 2 (cons 69148933716 0 (cons 0 0 (cons 45933720013 0 (cons 0 0 (cons 0 122555359176 nil))))) <|
  .cons 1 3 (cons 0 17205022903 (cons 0 0 (cons 486870926967 0 (cons 0 0 (cons 312331635399 0 nil))))) <|
  .cons 1 4 (cons 0 0 (cons 552829280097 0 (cons 0 0 (cons 0 1224990414474 (cons 0 0 (cons 662424189500 0 nil)))))) <|
  .cons 1 5 (cons 0 0 (cons 269505133076 0 (cons 0 0 (cons 0 724574230546 (cons 0 0 (cons 191655259720 0 nil)))))) <|
  .cons 1 6 (cons 10594835456 0 (cons 0 0 (cons 0 29086730299 (cons 0 0 (cons 18446488051 0 nil))))) <|
  .cons 1 7 (cons 24840727995 0 (cons 0 0 (cons 0 45564654005 (cons 0 0 (cons 20509455527 0 nil))))) <|
  .cons 1 8 (cons 0 290346586 (cons 0 0 (cons 288036984 0 (cons 0 0 (cons 0 32083270 nil))))) <|
  .cons 1 9 (cons 232441893 0 (cons 0 0 (cons 0 164036686 (cons 0 0 (cons 0 52731136 nil))))) <|
  .cons 2 2 (cons 0 26790974069 (cons 0 0 (cons 0 231029728090 (cons 0 0 (cons 819353908832 0 nil))))) <|
  .cons 2 4 (cons 0 0 (cons 155569983246 0 (cons 0 0 (cons 0 451764780563 (cons 0 0 (cons 51158810646 0 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 126186669880 0 (cons 0 0 (cons 0 254781153982 (cons 0 0 (cons 141903353805 0 nil)))))) <|
  .cons 2 6 (cons 0 886270135 (cons 0 0 (cons 1508100044 0 (cons 0 0 (cons 0 993188217 nil))))) <|
  .cons 2 7 (cons 446371121 0 (cons 0 0 (cons 1700038190 0 (cons 0 0 (cons 0 2098840120 nil))))) <|
  .cons 2 8 (cons 32928222 0 (cons 0 0 (cons 0 181447310 (cons 0 0 (cons 175301142 0 nil))))) <|
  .cons 2 9 (cons 3778114 0 (cons 0 0 (cons 33923806 0 (cons 0 0 (cons 0 21487848 nil))))) <|
  .cons 3 3 (cons 0 26790974069 (cons 0 0 (cons 0 231029728090 (cons 0 0 (cons 819353908832 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 126186669880 (cons 0 0 (cons 254781153982 0 (cons 0 0 (cons 0 141903353805 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 155569983246 0 (cons 0 0 (cons 0 451764780563 (cons 0 0 (cons 51158810646 0 nil)))))) <|
  .cons 3 6 (cons 0 446371121 (cons 0 0 (cons 0 1700038190 (cons 0 0 (cons 2098840120 0 nil))))) <|
  .cons 3 7 (cons 0 886270135 (cons 0 0 (cons 1508100044 0 (cons 0 0 (cons 0 993188217 nil))))) <|
  .cons 3 8 (cons 0 3778114 (cons 0 0 (cons 0 33923806 (cons 0 0 (cons 21487848 0 nil))))) <|
  .cons 3 9 (cons 32928222 0 (cons 0 0 (cons 0 181447310 (cons 0 0 (cons 175301142 0 nil))))) <|
  .cons 4 4 (cons 0 58055184073 (cons 0 0 (cons 72002929270 0 (cons 0 0 (cons 79918975872 0 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 5494701456 0 (cons 0 0 (cons 0 14602852053 (cons 0 0 (cons 8953131591 0 nil)))))) <|
  .cons 4 7 (cons 0 0 (cons 1902660752 0 (cons 0 0 (cons 0 7736734668 (cons 0 0 (cons 6059404415 0 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 0 56185132 (cons 0 0 (cons 172887810 0 (cons 0 0 (cons 0 113543789 nil)))))) <|
  .cons 4 9 (cons 0 0 (cons 0 99222235 (cons 0 0 (cons 510094799 0 (cons 0 0 (cons 0 449530618 nil)))))) <|
  .cons 5 5 (cons 0 58055184073 (cons 0 0 (cons 72002929270 0 (cons 0 0 (cons 79918975872 0 nil))))) <|
  .cons 5 6 (cons 0 0 (cons 0 1902660752 (cons 0 0 (cons 7736734668 0 (cons 0 0 (cons 0 6059404415 nil)))))) <|
  .cons 5 7 (cons 0 0 (cons 5494701456 0 (cons 0 0 (cons 0 14602852053 (cons 0 0 (cons 8953131591 0 nil)))))) <|
  .cons 5 8 (cons 0 0 (cons 99222235 0 (cons 0 0 (cons 0 510094799 (cons 0 0 (cons 449530618 0 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 0 56185132 (cons 0 0 (cons 172887810 0 (cons 0 0 (cons 0 113543789 nil)))))) <|
  .cons 6 6 (cons 218021792 0 (cons 0 0 (cons 0 36397157 (cons 0 0 (cons 94732732 0 nil))))) <|
  .cons 6 8 (cons 0 1459310 (cons 0 0 (cons 1784206 0 (cons 0 0 (cons 0 1668787 nil))))) <|
  .cons 6 9 (cons 0 505801 (cons 0 0 (cons 2153591 0 (cons 0 0 (cons 0 2340336 nil))))) <|
  .cons 7 7 (cons 218021792 0 (cons 0 0 (cons 0 36397157 (cons 0 0 (cons 94732732 0 nil))))) <|
  .cons 7 8 (cons 505801 0 (cons 0 0 (cons 0 2153591 (cons 0 0 (cons 2340336 0 nil))))) <|
  .cons 7 9 (cons 0 1459310 (cons 0 0 (cons 1784206 0 (cons 0 0 (cons 0 1668787 nil))))) <|
  .cons 8 8 (cons 32101 0 (cons 0 0 (cons 0 49691 (cons 0 0 (cons 58315 0 nil))))) <|
  .cons 9 9 (cons 32101 0 (cons 0 0 (cons 0 49691 (cons 0 0 (cons 58315 0 nil))))) <|
  .nil

noncomputable def C3_t : Row := nil
noncomputable def C3_x : Row := nil
noncomputable def C3_p : Row := nil
noncomputable def C3_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 1256 (cons 0 0 (cons 8536 0 (cons 0 0 (cons 0 15024 (cons 0 0 (cons 10480 0 (cons 0 0 (cons 0 2736 nil))))))))))), (cons 0 0 (cons 0 0 (cons 680 0 (cons 0 0 (cons 0 800 (cons 0 0 (cons 0 3184 (cons 0 0 (cons 5800 0 (cons 0 0 (cons 0 2496 nil))))))))))), (cons 0 654 (cons 0 0 (cons 3114 0 (cons 0 0 (cons 0 5106 (cons 0 0 (cons 3876 0 (cons 0 0 (cons 0 1230 nil))))))))), (cons 0 420 (cons 0 0 (cons 4542 0 (cons 0 0 (cons 0 12684 (cons 0 0 (cons 12972 0 (cons 0 0 (cons 0 4410 nil))))))))), (cons 0 0 (cons 327 0 (cons 0 0 (cons 0 2571 (cons 0 0 (cons 5322 0 (cons 0 0 (cons 0 4800 (cons 0 0 (cons 1893 0 (cons 0 0 (cons 0 171 nil)))))))))))), (cons 0 0 (cons 210 0 (cons 0 0 (cons 0 3279 (cons 0 0 (cons 10470 0 (cons 0 0 (cons 0 11649 (cons 0 0 (cons 4404 0 (cons 0 0 (cons 0 156 nil))))))))))))⟩
noncomputable def C3_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 284456 (cons 0 0 (cons 1519128 0 (cons 0 0 (cons 0 2147376 (cons 0 0 (cons 969840 0 (cons 0 0 (cons 0 24624 nil))))))))))), (cons 0 0 (cons 0 0 (cons 31720 0 (cons 0 0 (cons 298464 0 (cons 0 0 (cons 0 1142256 (cons 0 0 (cons 850920 0 (cons 0 0 (cons 0 22464 nil))))))))))), (cons 0 55710 (cons 0 0 (cons 354810 0 (cons 0 0 (cons 0 604098 (cons 0 0 (cons 349764 0 (cons 0 0 (cons 0 11070 nil))))))))), (cons 0 76452 (cons 0 0 (cons 852654 0 (cons 0 0 (cons 0 1982124 (cons 0 0 (cons 1245708 0 (cons 0 0 (cons 0 39690 nil))))))))), (cons 0 0 (cons 27855 0 (cons 0 0 (cons 0 319443 (cons 0 0 (cons 693306 0 (cons 0 0 (cons 0 507360 (cons 0 0 (cons 82701 0 (cons 0 0 (cons 0 1539 nil)))))))))))), (cons 0 0 (cons 38226 0 (cons 0 0 (cons 0 633543 (cons 0 0 (cons 1689078 0 (cons 0 0 (cons 0 1197081 (cons 0 0 (cons 99540 0 (cons 0 0 (cons 0 1404 nil))))))))))))⟩

theorem C3_n : numsOk 154618822656 2 1 1 (1) nil nil nil C3_t C3_x C3_p = true := by decide +kernel

theorem C3_zok : PD.sixOk 2 384 P3.D P3.zRow C3_z = true := by decide +kernel

theorem C3_lok : PD.sixOk 2 1536 (P3.D * 1 * P3.d ^ 2) (P3.lRow 1 1 0) C3_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C3_1 : checkTen 154618822656 2 3 524288 (cst 9 0) 512 20 [1, 1, 1, 1, 2, 2, 64, 64, 8192, 8192] [90, 75, 63, 52, 43, 36, 40, 33, 20, 16, 13, 14, 12, 5] C3_t C3_x C3_p C3_z C3_l C3 = true := by decide +kernel

theorem C3_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P3.a (zU P3.gx) (zV P3.gm) (zP P3.gp P3.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P3.a P3.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P3.a P3.gm P3.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P3.a P3.gp P3.gm P3.gx) :=
  PD.modePosW_of_ok (P := P3) (vn := 1) (vd := 1) (k := 0) (M := 384) (M' := 1536) P3_ok (pipeNums_of_ok C3_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C3_zok C3_lok C3_1 (by change 9 = 3 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 524288 * 384 * 1536 * 1 = 154618822656 * 2 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L628
