-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L503.Profile

/-!
# A wavevector with a weight, C1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L503

open ShearStability.Tube Row

noncomputable def C1 : Form :=
  .cons 0 0 (cons 5389574698248655 0 (cons 0 0 (cons 0 8111122695250494 (cons 0 0 (cons 3275393060304306 0 nil))))) <|
  .cons 0 2 (cons 754421113828299 0 (cons 0 0 (cons 3680886857664078 0 (cons 0 0 (cons 0 2712901020539882 nil))))) <|
  .cons 0 3 (cons 0 279957206291159 (cons 0 0 (cons 100570409615409 0 (cons 0 0 (cons 196084026519022 0 nil))))) <|
  .cons 0 4 (cons 0 0 (cons 846069412940645 0 (cons 0 0 (cons 0 2893506134991300 (cons 0 0 (cons 1703635404413565 0 nil)))))) <|
  .cons 0 5 (cons 0 0 (cons 0 97744885375450 (cons 0 0 (cons 348497018941812 0 (cons 0 0 (cons 0 247592889322209 nil)))))) <|
  .cons 0 6 (cons 0 1870537209090 (cons 0 0 (cons 4732552558043 0 (cons 0 0 (cons 0 2586930402338 nil))))) <|
  .cons 0 7 (cons 0 8222698112865 (cons 0 0 (cons 18035911761657 0 (cons 0 0 (cons 0 9857113168285 nil))))) <|
  .cons 0 8 (cons 7577192730 0 (cons 0 0 (cons 0 130812202 (cons 0 0 (cons 0 6752807820 nil))))) <|
  .cons 0 9 (cons 0 26100757120 (cons 0 0 (cons 13412736733 0 (cons 0 0 (cons 10248945548 0 nil))))) <|
  .cons 1 1 (cons 5389574698248655 0 (cons 0 0 (cons 0 8111122695250494 (cons 0 0 (cons 3275393060304306 0 nil))))) <|
  .cons 1 2 (cons 279957206291159 0 (cons 0 0 (cons 0 100570409615409 (cons 0 0 (cons 0 196084026519022 nil))))) <|
  .cons 1 3 (cons 754421113828299 0 (cons 0 0 (cons 3680886857664078 0 (cons 0 0 (cons 0 2712901020539882 nil))))) <|
  .cons 1 4 (cons 0 0 (cons 97744885375450 0 (cons 0 0 (cons 0 348497018941812 (cons 0 0 (cons 247592889322209 0 nil)))))) <|
  .cons 1 5 (cons 0 0 (cons 846069412940645 0 (cons 0 0 (cons 0 2893506134991300 (cons 0 0 (cons 1703635404413565 0 nil)))))) <|
  .cons 1 6 (cons 8222698112865 0 (cons 0 0 (cons 0 18035911761657 (cons 0 0 (cons 9857113168285 0 nil))))) <|
  .cons 1 7 (cons 0 1870537209090 (cons 0 0 (cons 4732552558043 0 (cons 0 0 (cons 0 2586930402338 nil))))) <|
  .cons 1 8 (cons 26100757120 0 (cons 0 0 (cons 0 13412736733 (cons 0 0 (cons 0 10248945548 nil))))) <|
  .cons 1 9 (cons 7577192730 0 (cons 0 0 (cons 0 130812202 (cons 0 0 (cons 0 6752807820 nil))))) <|
  .cons 2 2 (cons 0 594794709142448 (cons 0 0 (cons 1445844115251374 0 (cons 0 0 (cons 2381646116792621 0 nil))))) <|
  .cons 2 4 (cons 0 0 (cons 54722295151555 0 (cons 0 0 (cons 0 1015306621220969 (cons 0 0 (cons 425532081444634 0 nil)))))) <|
  .cons 2 5 (cons 0 0 (cons 231766048344059 0 (cons 0 0 (cons 0 513410334836057 (cons 0 0 (cons 290505887525033 0 nil)))))) <|
  .cons 2 6 (cons 369891328135 0 (cons 0 0 (cons 3295054655843 0 (cons 0 0 (cons 0 3383433218493 nil))))) <|
  .cons 2 7 (cons 358486057631 0 (cons 0 0 (cons 231778257613 0 (cons 0 0 (cons 0 576663737868 nil))))) <|
  .cons 2 8 (cons 217175616 0 (cons 0 0 (cons 12942943639 0 (cons 0 0 (cons 0 13134680228 nil))))) <|
  .cons 2 9 (cons 0 1419224053 (cons 0 0 (cons 0 17248939892 (cons 0 0 (cons 16378595194 0 nil))))) <|
  .cons 3 3 (cons 0 594794709142448 (cons 0 0 (cons 1445844115251374 0 (cons 0 0 (cons 2381646116792621 0 nil))))) <|
  .cons 3 4 (cons 0 0 (cons 0 231766048344059 (cons 0 0 (cons 513410334836057 0 (cons 0 0 (cons 0 290505887525033 nil)))))) <|
  .cons 3 5 (cons 0 0 (cons 54722295151555 0 (cons 0 0 (cons 0 1015306621220969 (cons 0 0 (cons 425532081444634 0 nil)))))) <|
  .cons 3 6 (cons 0 358486057631 (cons 0 0 (cons 0 231778257613 (cons 0 0 (cons 576663737868 0 nil))))) <|
  .cons 3 7 (cons 369891328135 0 (cons 0 0 (cons 3295054655843 0 (cons 0 0 (cons 0 3383433218493 nil))))) <|
  .cons 3 8 (cons 1419224053 0 (cons 0 0 (cons 17248939892 0 (cons 0 0 (cons 0 16378595194 nil))))) <|
  .cons 3 9 (cons 217175616 0 (cons 0 0 (cons 12942943639 0 (cons 0 0 (cons 0 13134680228 nil))))) <|
  .cons 4 4 (cons 0 46655657094550 (cons 0 0 (cons 100249169524860 0 (cons 0 0 (cons 30701176124612 0 nil))))) <|
  .cons 4 6 (cons 0 0 (cons 0 504216700596 (cons 0 0 (cons 1901986165992 0 (cons 0 0 (cons 0 1463722104521 nil)))))) <|
  .cons 4 7 (cons 0 0 (cons 0 2429205089018 (cons 0 0 (cons 6034661581191 0 (cons 0 0 (cons 0 3558832388910 nil)))))) <|
  .cons 4 8 (cons 0 0 (cons 674318635 0 (cons 0 0 (cons 0 1237483674 (cons 0 0 (cons 151938060 0 nil)))))) <|
  .cons 4 9 (cons 0 0 (cons 323750572 0 (cons 0 0 (cons 0 3791956681 (cons 0 0 (cons 4360094859 0 nil)))))) <|
  .cons 5 5 (cons 0 46655657094550 (cons 0 0 (cons 100249169524860 0 (cons 0 0 (cons 30701176124612 0 nil))))) <|
  .cons 5 6 (cons 0 0 (cons 2429205089018 0 (cons 0 0 (cons 0 6034661581191 (cons 0 0 (cons 3558832388910 0 nil)))))) <|
  .cons 5 7 (cons 0 0 (cons 0 504216700596 (cons 0 0 (cons 1901986165992 0 (cons 0 0 (cons 0 1463722104521 nil)))))) <|
  .cons 5 8 (cons 0 0 (cons 0 323750572 (cons 0 0 (cons 3791956681 0 (cons 0 0 (cons 0 4360094859 nil)))))) <|
  .cons 5 9 (cons 0 0 (cons 674318635 0 (cons 0 0 (cons 0 1237483674 (cons 0 0 (cons 151938060 0 nil)))))) <|
  .cons 6 6 (cons 55155535302 0 (cons 0 0 (cons 0 7775844669 (cons 0 0 (cons 22864240878 0 nil))))) <|
  .cons 6 8 (cons 0 27500675 (cons 0 0 (cons 1104499 0 (cons 0 0 (cons 6882148 0 nil))))) <|
  .cons 6 9 (cons 1163236 0 (cons 0 0 (cons 0 7440767 (cons 0 0 (cons 0 935109 nil))))) <|
  .cons 7 7 (cons 55155535302 0 (cons 0 0 (cons 0 7775844669 (cons 0 0 (cons 22864240878 0 nil))))) <|
  .cons 7 8 (cons 0 1163236 (cons 0 0 (cons 7440767 0 (cons 0 0 (cons 935109 0 nil))))) <|
  .cons 7 9 (cons 0 27500675 (cons 0 0 (cons 1104499 0 (cons 0 0 (cons 6882148 0 nil))))) <|
  .cons 8 8 (cons 70878 0 (cons 0 0 (cons 0 45980 (cons 0 0 (cons 27876 0 nil))))) <|
  .cons 9 9 (cons 70878 0 (cons 0 0 (cons 0 45980 (cons 0 0 (cons 27876 0 nil))))) <|
  .nil

noncomputable def C1_t : Row := nil
noncomputable def C1_x : Row := nil
noncomputable def C1_p : Row := nil
noncomputable def C1_z : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 1536 (cons 0 0 (cons 2176 0 (cons 0 0 (cons 768 0 (cons 0 0 (cons 0 2176 (cons 0 0 (cons 768 0 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 1536 (cons 0 0 (cons 10624 0 (cons 0 0 (cons 0 17536 (cons 0 0 (cons 11520 0 (cons 0 0 (cons 0 3072 nil))))))))))), (cons 130 0 (cons 0 0 (cons 0 1860 (cons 0 0 (cons 5920 0 (cons 0 0 (cons 0 6460 (cons 0 0 (cons 2270 0 nil))))))))), (cons 0 1000 (cons 0 0 (cons 4920 0 (cons 0 0 (cons 0 6440 (cons 0 0 (cons 3370 0 (cons 0 0 (cons 0 850 nil))))))))), (cons 0 0 (cons 0 65 (cons 0 0 (cons 1365 0 (cons 0 0 (cons 0 4905 (cons 0 0 (cons 5660 0 (cons 0 0 (cons 0 2060 (cons 0 0 (cons 5 0 nil)))))))))))), (cons 0 0 (cons 500 0 (cons 0 0 (cons 0 3720 (cons 0 0 (cons 5505 0 (cons 0 0 (cons 0 3120 (cons 0 0 (cons 855 0 (cons 0 0 (cons 0 20 nil))))))))))))⟩
noncomputable def C1_l : Six := ⟨(cons 0 0 (cons 0 0 (cons 0 1152512 (cons 0 0 (cons 0 1125248 (cons 0 0 (cons 6703872 0 (cons 0 0 (cons 0 3986560 (cons 0 0 (cons 19200 0 nil))))))))))), (cons 0 0 (cons 0 0 (cons 0 5477888 (cons 0 0 (cons 27200896 0 (cons 0 0 (cons 0 35827840 (cons 0 0 (cons 16016640 0 (cons 0 0 (cons 0 76800 nil))))))))))), (cons 479410 0 (cons 0 0 (cons 0 6108580 (cons 0 0 (cons 15031840 0 (cons 0 0 (cons 0 9459420 (cons 0 0 (cons 56750 0 nil))))))))), (cons 0 1284520 (cons 0 0 (cons 6717560 0 (cons 0 0 (cons 0 7925480 (cons 0 0 (cons 3565850 0 (cons 0 0 (cons 0 21250 nil))))))))), (cons 0 0 (cons 0 239705 (cons 0 0 (cons 4558925 0 (cons 0 0 (cons 0 12541185 (cons 0 0 (cons 8342460 0 (cons 0 0 (cons 0 82220 (cons 0 0 (cons 125 0 nil)))))))))))), (cons 0 0 (cons 642260 0 (cons 0 0 (cons 0 5145160 (cons 0 0 (cons 6958745 0 (cons 0 0 (cons 0 3470000 (cons 0 0 (cons 144255 0 (cons 0 0 (cons 0 500 nil))))))))))))⟩

theorem C1_n : numsOk 6871947673600 8 1 1 (1) nil nil nil C1_t C1_x C1_p = true := by decide +kernel

theorem C1_zok : PD.sixOk 8 640 P1.D P1.zRow C1_z = true := by decide +kernel

theorem C1_lok : PD.sixOk 8 40960 (P1.D * 1 * P1.d ^ 2) (P1.lRow 1 1 0) C1_l = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem C1_1 : checkTen 6871947673600 8 5 8388608 (cst 25 0) 512 20 [2, 2, 1, 1, 4, 4, 512, 512, 524288, 524288] [90, 75, 63, 52, 43, 36, 40, 33, 27, 15, 16, 12, 10] C1_t C1_x C1_p C1_z C1_l C1 = true := by decide +kernel

theorem C1_pos : ModePosW ((1 : ℕ) / (1 : ℕ) : ℝ) (rf nil (1)) (rf nil (1)) (rf nil (1)) P1.a (zU P1.gx) (zV P1.gm) (zP P1.gp P1.gm)
    (lU ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P1.a P1.gx) (lV ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P1.a P1.gm P1.gx) (lP ((1 : ℕ) / (1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) P1.a P1.gp P1.gm P1.gx) :=
  PD.modePosW_of_ok (P := P1) (vn := 1) (vd := 1) (k := 0) (M := 640) (M' := 40960) P1_ok (pipeNums_of_ok C1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) C1_zok C1_lok C1_1 (by change 25 = 5 ^ 2; norm_num) (by norm_num) (by norm_num) (by change 2 * 8388608 * 640 * 40960 * 1 = 6871947673600 * 8 ^ 2 * 1; norm_num)

end ShearStability.Cert.PipeData.L503
