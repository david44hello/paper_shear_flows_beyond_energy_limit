-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Couette.Cert

/-!
# Plane Couette flow: kernel checks for `a = 0` at `r = 5289 / 256`
-/

@[expose] public section

namespace ShearStability.Cert.CouData

open Row MeasureTheory
open scoped Interval

noncomputable def near0_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2693708990213 0 (cons 0 0 (cons 1802554730356 0 (cons 0 0 (cons 0 10097310408683 (cons 0 0 (cons 18229829386824 0 (cons 0 0 (cons 0 9353507989631 nil)))))))))) <|
  .cons 0 1 (cons 599904358561 0 (cons 0 0 (cons 1659664893537 0 (cons 0 0 (cons 0 5056315395444 (cons 0 0 (cons 9354581420964 0 (cons 0 0 (cons 0 4919628057983 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 554176594347 (cons 0 0 (cons 995819251053 0 (cons 0 0 (cons 0 248542789784 (cons 0 0 (cons 0 646759641434 (cons 0 0 (cons 477231010603 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 403842092770 0 (cons 0 0 (cons 0 640537820668 (cons 0 0 (cons 1214372509841 0 (cons 0 0 (cons 0 649752909981 (cons 0 0 (cons 220744940 0 nil)))))))))) <|
  .cons 1 2 (cons 25281111184 0 (cons 0 0 (cons 17985646785 0 (cons 0 0 (cons 23751953206 0 (cons 0 0 (cons 0 170672101709 (cons 0 0 (cons 125933504431 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 73627830670 0 (cons 0 0 (cons 47542196769 0 (cons 0 0 (cons 0 3621330215 (cons 0 0 (cons 2041648292 0 (cons 0 0 (cons 0 6552774418 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near0_1 : checkFlat 68719476736 110942929152 0 87916806144 0 1608316354560 32 18 [3, 3, 3, 3, 2, 2, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1] near0_a = true := by decide +kernel

noncomputable def near0_b : Form :=
  .cons 0 0 (cons 0 0 (cons 2900999088016 0 (cons 0 0 (cons 1444806647347 0 (cons 0 0 (cons 0 9366536876484 (cons 0 0 (cons 17133267509703 0 (cons 0 0 (cons 0 8766543009756 nil)))))))))) <|
  .cons 0 1 (cons 618673685272 0 (cons 0 0 (cons 1617662101112 0 (cons 0 0 (cons 0 4638426342983 (cons 0 0 (cons 8595162645386 0 (cons 0 0 (cons 0 4499383524456 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 572957030128 (cons 0 0 (cons 1004649140120 0 (cons 0 0 (cons 0 424157493603 (cons 0 0 (cons 0 315059547655 (cons 0 0 (cons 281074851601 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 402083787447 0 (cons 0 0 (cons 0 573857094767 (cons 0 0 (cons 1091404669921 0 (cons 0 0 (cons 0 580054074207 (cons 0 0 (cons 183821582 0 nil)))))))))) <|
  .cons 1 2 (cons 27025790616 0 (cons 0 0 (cons 22689861559 0 (cons 0 0 (cons 0 19461103499 (cons 0 0 (cons 0 82809260168 (cons 0 0 (cons 72841269027 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 76948606716 0 (cons 0 0 (cons 38770858877 0 (cons 0 0 (cons 0 3960535631 (cons 0 0 (cons 0 1508269611 (cons 0 0 (cons 0 2889180885 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near0_2 : checkFlat 68719476736 169623486720 0 108452118528 0 1785785745408 64 18 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1] near0_b = true := by decide +kernel

theorem near0_pos {κ : ℝ} (h₁ : (145/128 : ℝ) ≤ κ) (h₂ : κ ≤ (161/128 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, flatDens (5289 / 256) κ v e y :=
  flat_near (A := 145) (H := 8) (d := 128) (L := 256) (rn := 5289) (rd := 256) near0_1 near0_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near1_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2901333683172 0 (cons 0 0 (cons 1444353701756 0 (cons 0 0 (cons 0 9366210531427 (cons 0 0 (cons 17133241980493 0 (cons 0 0 (cons 0 8766544853776 nil)))))))))) <|
  .cons 0 1 (cons 618693737533 0 (cons 0 0 (cons 1617796318233 0 (cons 0 0 (cons 0 4638552375835 (cons 0 0 (cons 8595251126235 0 (cons 0 0 (cons 0 4499386326957 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 572924003955 (cons 0 0 (cons 1004431236345 0 (cons 0 0 (cons 0 423945514175 (cons 0 0 (cons 0 315216093488 (cons 0 0 (cons 281133833633 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 402110714307 0 (cons 0 0 (cons 0 573875817674 (cons 0 0 (cons 1091416472315 0 (cons 0 0 (cons 0 580052163521 (cons 0 0 (cons 183481866 0 nil)))))))))) <|
  .cons 1 2 (cons 27022169062 0 (cons 0 0 (cons 22696913152 0 (cons 0 0 (cons 0 19439425792 (cons 0 0 (cons 0 82846555092 (cons 0 0 (cons 72856139940 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 76962943586 0 (cons 0 0 (cons 38735143793 0 (cons 0 0 (cons 0 3956932377 (cons 0 0 (cons 0 1502121043 (cons 0 0 (cons 0 2889009088 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near1_1 : checkFlat 68719476736 169285845248 0 108452118528 0 1785785745408 64 18 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1] near1_a = true := by decide +kernel

noncomputable def near1_b : Form :=
  .cons 0 0 (cons 0 0 (cons 3061732474568 0 (cons 0 0 (cons 1212154608821 0 (cons 0 0 (cons 0 8272879633322 (cons 0 0 (cons 14563068569198 0 (cons 0 0 (cons 0 7115830155396 nil)))))))))) <|
  .cons 0 1 (cons 631251188274 0 (cons 0 0 (cons 1544010186958 0 (cons 0 0 (cons 0 3869127714153 (cons 0 0 (cons 7019938952847 0 (cons 0 0 (cons 0 3580051892031 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 602021308691 (cons 0 0 (cons 1124583138789 0 (cons 0 0 (cons 0 778593340223 (cons 0 0 (cons 15005534188 0 (cons 0 0 (cons 202817902055 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 387324961689 0 (cons 0 0 (cons 0 444108914860 (cons 0 0 (cons 857877953139 0 (cons 0 0 (cons 0 452818497931 (cons 0 0 (cons 132943572 0 nil)))))))))) <|
  .cons 1 2 (cons 28621155130 0 (cons 0 0 (cons 45514409993 0 (cons 0 0 (cons 0 105316040796 (cons 0 0 (cons 2658710571 0 (cons 0 0 (cons 51688275705 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 76838057974 0 (cons 0 0 (cons 36064009598 0 (cons 0 0 (cons 0 3602286722 (cons 0 0 (cons 0 3444752498 (cons 0 0 (cons 0 1588560062 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near1_2 : checkFlat 68719476736 248368283904 0 131134914560 0 1963255136256 64 18 [3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] near1_b = true := by decide +kernel

theorem near1_pos {κ : ℝ} (h₁ : (161/128 : ℝ) ≤ κ) (h₂ : κ ≤ (177/128 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, flatDens (5289 / 256) κ v e y :=
  flat_near (A := 161) (H := 8) (d := 128) (L := 256) (rn := 5289) (rd := 256) near1_1 near1_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near2_a : Form :=
  .cons 0 0 (cons 0 0 (cons 3057719480353 0 (cons 0 0 (cons 1214523590618 0 (cons 0 0 (cons 0 8251092858949 (cons 0 0 (cons 14505939456473 0 (cons 0 0 (cons 0 7082194137013 nil)))))))))) <|
  .cons 0 1 (cons 630790122283 0 (cons 0 0 (cons 1540113920961 0 (cons 0 0 (cons 0 3850992665218 (cons 0 0 (cons 6987227597842 0 (cons 0 0 (cons 0 3562791580256 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 602778321082 (cons 0 0 (cons 1129830608691 0 (cons 0 0 (cons 0 786319683556 (cons 0 0 (cons 18472868302 0 (cons 0 0 (cons 202991221014 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 386532584377 0 (cons 0 0 (cons 0 441390577813 (cons 0 0 (cons 853462803069 0 (cons 0 0 (cons 0 450655647223 (cons 0 0 (cons 139898032 0 nil)))))))))) <|
  .cons 1 2 (cons 28659289742 0 (cons 0 0 (cons 45758390235 0 (cons 0 0 (cons 0 106558845215 (cons 0 0 (cons 3507171472 0 (cons 0 0 (cons 51743438556 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 76513963357 0 (cons 0 0 (cons 36726220539 0 (cons 0 0 (cons 0 3757338008 (cons 0 0 (cons 0 3590141348 (cons 0 0 (cons 0 1620588520 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near2_1 : checkFlat 68719476736 250472259840 0 131336241152 0 1963255136256 64 18 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] near2_a = true := by decide +kernel

noncomputable def near2_b : Form :=
  .cons 0 0 (cons 0 0 (cons 3128742898559 0 (cons 0 0 (cons 984275273895 0 (cons 0 0 (cons 0 7142799980905 (cons 0 0 (cons 12375863328503 0 (cons 0 0 (cons 0 5857112007198 nil)))))))))) <|
  .cons 0 1 (cons 636605816183 0 (cons 0 0 (cons 1456824361072 0 (cons 0 0 (cons 0 3254870145053 (cons 0 0 (cons 5846636862421 0 (cons 0 0 (cons 0 2919693733526 nil))))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 617533955662 (cons 0 0 (cons 1170483617359 0 (cons 0 0 (cons 0 874797229375 (cons 0 0 (cons 117472283523 0 (cons 0 0 (cons 165088017377 0 nil)))))))))) <|
  .cons 1 1 (cons 0 0 (cons 376538500537 0 (cons 0 0 (cons 0 361430788704 (cons 0 0 (cons 702738667483 0 (cons 0 0 (cons 0 366527100089 (cons 0 0 (cons 139799404 0 nil)))))))))) <|
  .cons 1 2 (cons 30061734805 0 (cons 0 0 (cons 46425058521 0 (cons 0 0 (cons 0 122534267820 (cons 0 0 (cons 28055081559 0 (cons 0 0 (cons 41832074598 0 nil))))))))) <|
  .cons 2 2 (cons 0 0 (cons 75292073507 0 (cons 0 0 (cons 39256642951 0 (cons 0 0 (cons 0 5321233685 (cons 0 0 (cons 0 4179935657 (cons 0 0 (cons 0 1247808695 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near2_2 : checkFlat 68719476736 299048698112 0 143482945536 0 2051989831680 64 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near2_b = true := by decide +kernel

theorem near2_pos {κ : ℝ} (h₁ : (177/128 : ℝ) ≤ κ) (h₂ : κ ≤ (185/128 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, flatDens (5289 / 256) κ v e y :=
  flat_near (A := 177) (H := 4) (d := 128) (L := 256) (rn := 5289) (rd := 256) near2_1 near2_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

end ShearStability.Cert.CouData
