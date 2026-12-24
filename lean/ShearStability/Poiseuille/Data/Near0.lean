-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for `a = 0` at `r = 50791 / 1024`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def near0_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2847199948584 0 (cons 0 0 (cons 0 4086236010229 (cons 0 0 (cons 10322967581736 0 (cons 0 0 (cons 0 3640562261088 (cons 0 0 (cons 0 2358835933161 nil)))))))))) <|
  .cons 0 1 (cons 337979338981 0 (cons 0 0 (cons 1777776401109 0 (cons 0 0 (cons 0 1099755409759 (cons 0 0 (cons 2788300806304 0 (cons 0 0 (cons 0 2239405987757 nil))))))))) <|
  .cons 0 2 (cons 0 852002713376 (cons 0 0 (cons 4645889657345 0 (cons 0 0 (cons 0 5077273265448 (cons 0 0 (cons 0 435806673061 (cons 0 0 (cons 1720200544620 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 436145258713 0 (cons 0 0 (cons 0 262548467058 (cons 0 0 (cons 370596742074 0 (cons 0 0 (cons 0 183140935721 (cons 0 0 (cons 0 35372583713 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 205297024854 0 (cons 0 0 (cons 0 172678256274 (cons 0 0 (cons 0 364247791534 (cons 0 0 (cons 279558757492 0 (cons 0 0 (cons 48508729417 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 50369537941 0 (cons 0 0 (cons 11872459157 0 (cons 0 0 (cons 123093584462 0 (cons 0 0 (cons 0 63550275518 (cons 0 0 (cons 2829130771 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near0_1 : checkLine 68719476736 344064000000 0 154350387200 0 5112789467136 32 18 [3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] near0_a = true := by decide +kernel

noncomputable def near0_b : Form :=
  .cons 0 0 (cons 0 0 (cons 2923796808671 0 (cons 0 0 (cons 0 5035302785220 (cons 0 0 (cons 12740827474773 0 (cons 0 0 (cons 0 5054581775887 (cons 0 0 (cons 0 2576392819709 nil)))))))))) <|
  .cons 0 1 (cons 328798543105 0 (cons 0 0 (cons 1444277519013 0 (cons 0 0 (cons 64968836210 0 (cons 0 0 (cons 1993478800643 0 (cons 0 0 (cons 0 2324292653872 nil))))))))) <|
  .cons 0 2 (cons 0 895983079178 (cons 0 0 (cons 4985167434665 0 (cons 0 0 (cons 0 5585933632852 (cons 0 0 (cons 75150835367 0 (cons 0 0 (cons 1413345883683 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 425000763142 0 (cons 0 0 (cons 0 180418958085 (cons 0 0 (cons 322894297846 0 (cons 0 0 (cons 0 215393869535 (cons 0 0 (cons 0 32077670997 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 259790128557 0 (cons 0 0 (cons 0 249075786198 (cons 0 0 (cons 0 324602666066 (cons 0 0 (cons 278091887859 0 (cons 0 0 (cons 28255708754 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 52342879435 0 (cons 0 0 (cons 31293041612 0 (cons 0 0 (cons 91029634612 0 (cons 0 0 (cons 0 64400356996 (cons 0 0 (cons 16378015605 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near0_2 : checkLine 68719476736 475136000000 0 181193932800 0 5538855256064 32 18 [3, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1] near0_b = true := by decide +kernel

theorem near0_pos {κ : ℝ} (h₁ : (3/2 : ℝ) ≤ κ) (h₂ : κ ≤ (13/8 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (50791 / 1024) κ v e y :=
  line_near (A := 24) (H := 1) (d := 16) (L := 1048576) (rn := 50791) (rd := 1024) near0_1 near0_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near1_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2924053463378 0 (cons 0 0 (cons 0 5033863727926 (cons 0 0 (cons 12735399449190 0 (cons 0 0 (cons 0 5050489135688 (cons 0 0 (cons 0 2576386243266 nil)))))))))) <|
  .cons 0 1 (cons 328842153528 0 (cons 0 0 (cons 1444577298592 0 (cons 0 0 (cons 63697652971 0 (cons 0 0 (cons 1994218124270 0 (cons 0 0 (cons 0 2323945791335 nil))))))))) <|
  .cons 0 2 (cons 0 895960043631 (cons 0 0 (cons 4984846287896 0 (cons 0 0 (cons 0 5585239974403 (cons 0 0 (cons 74972671369 0 (cons 0 0 (cons 1413114797308 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 425044647298 0 (cons 0 0 (cons 0 180559383309 (cons 0 0 (cons 322987469690 0 (cons 0 0 (cons 0 215377018696 (cons 0 0 (cons 0 32067314304 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 259774708838 0 (cons 0 0 (cons 0 248996360535 (cons 0 0 (cons 0 324673357907 (cons 0 0 (cons 278114942062 0 (cons 0 0 (cons 28230864703 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 52365254793 0 (cons 0 0 (cons 31282927697 0 (cons 0 0 (cons 91010941132 0 (cons 0 0 (cons 0 64411329321 (cons 0 0 (cons 16398298398 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near1_1 : checkLine 68719476736 474699792384 0 181193932800 0 5538855256064 32 18 [3, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1] near1_a = true := by decide +kernel

noncomputable def near1_b : Form :=
  .cons 0 0 (cons 0 0 (cons 2971170669676 0 (cons 0 0 (cons 0 6161166769937 (cons 0 0 (cons 15577733070712 0 (cons 0 0 (cons 0 6627473456240 (cons 0 0 (cons 0 2743258273811 nil)))))))))) <|
  .cons 0 1 (cons 315660566281 0 (cons 0 0 (cons 1015138283477 0 (cons 0 0 (cons 1497703432154 0 (cons 0 0 (cons 1013750931315 0 (cons 0 0 (cons 0 2353959134935 nil))))))))) <|
  .cons 0 2 (cons 0 938592905593 (cons 0 0 (cons 5356872561639 0 (cons 0 0 (cons 0 6194263266254 (cons 0 0 (cons 749224217174 0 (cons 0 0 (cons 974775556656 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 395935667421 0 (cons 0 0 (cons 0 43102069952 (cons 0 0 (cons 224439743858 0 (cons 0 0 (cons 0 231138128127 (cons 0 0 (cons 0 29574771062 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 314370706525 0 (cons 0 0 (cons 0 341952493971 (cons 0 0 (cons 0 228589914774 (cons 0 0 (cons 222729955787 0 (cons 0 0 (cons 13458442296 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 49529462097 0 (cons 0 0 (cons 53483396434 0 (cons 0 0 (cons 56902372821 0 (cons 0 0 (cons 0 50765324710 (cons 0 0 (cons 18755497971 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near1_2 : checkLine 68719476736 639812763648 0 210184962048 0 5964921044992 32 18 [2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near1_b = true := by decide +kernel

theorem near1_pos {κ : ℝ} (h₁ : (13/8 : ℝ) ≤ κ) (h₂ : κ ≤ (7/4 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (50791 / 1024) κ v e y :=
  line_near (A := 26) (H := 1) (d := 16) (L := 1048576) (rn := 50791) (rd := 1024) near1_1 near1_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

noncomputable def near2_a : Form :=
  .cons 0 0 (cons 0 0 (cons 2971442667767 0 (cons 0 0 (cons 0 6159936746298 (cons 0 0 (cons 15572964407747 0 (cons 0 0 (cons 0 6623818800473 (cons 0 0 (cons 0 2743090723500 nil)))))))))) <|
  .cons 0 1 (cons 315706092714 0 (cons 0 0 (cons 1015535673349 0 (cons 0 0 (cons 1496252955635 0 (cons 0 0 (cons 1014637935907 0 (cons 0 0 (cons 0 2353617275475 nil))))))))) <|
  .cons 0 2 (cons 0 938569840840 (cons 0 0 (cons 5356636530943 0 (cons 0 0 (cons 0 6193599522376 (cons 0 0 (cons 748790098415 0 (cons 0 0 (cons 974680305985 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 395994780124 0 (cons 0 0 (cons 0 43273428530 (cons 0 0 (cons 224547241208 0 (cons 0 0 (cons 0 231112755031 (cons 0 0 (cons 0 29567255853 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 314351157440 0 (cons 0 0 (cons 0 341849228452 (cons 0 0 (cons 0 228711771253 (cons 0 0 (cons 222760352898 0 (cons 0 0 (cons 13441661714 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 49545522534 0 (cons 0 0 (cons 53467755998 0 (cons 0 0 (cons 56905850027 0 (cons 0 0 (cons 0 50783433817 (cons 0 0 (cons 18772833705 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near2_1 : checkLine 68719476736 639343001600 0 210184962048 0 5964921044992 32 18 [2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near2_a = true := by decide +kernel

noncomputable def near2_b : Form :=
  .cons 0 0 (cons 0 0 (cons 2986057451407 0 (cons 0 0 (cons 0 7189765552011 (cons 0 0 (cons 18130204794239 0 (cons 0 0 (cons 0 7911537152619 (cons 0 0 (cons 0 2955527355210 nil)))))))))) <|
  .cons 0 1 (cons 298354864715 0 (cons 0 0 (cons 556721269654 0 (cons 0 0 (cons 2952076095202 0 (cons 0 0 (cons 45796377370 0 (cons 0 0 (cons 0 2369181955449 nil))))))))) <|
  .cons 0 2 (cons 0 979802082461 (cons 0 0 (cons 5710540888805 0 (cons 0 0 (cons 0 6839034135142 (cons 0 0 (cons 1528765701762 0 (cons 0 0 (cons 483701463199 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 353497313826 0 (cons 0 0 (cons 122224691440 0 (cons 0 0 (cons 102045907632 0 (cons 0 0 (cons 0 235814158720 (cons 0 0 (cons 0 27793869376 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 364352821784 0 (cons 0 0 (cons 0 444993610443 (cons 0 0 (cons 0 89779345881 (cons 0 0 (cons 132829584219 0 (cons 0 0 (cons 4685262877 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 44901284681 0 (cons 0 0 (cons 77674397355 0 (cons 0 0 (cons 19680679185 0 (cons 0 0 (cons 0 25886936324 (cons 0 0 (cons 11323299710 0 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near2_2 : checkLine 68719476736 843932762112 0 241323474944 0 6390986833920 64 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near2_b = true := by decide +kernel

theorem near2_pos {κ : ℝ} (h₁ : (7/4 : ℝ) ≤ κ) (h₂ : κ ≤ (15/8 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (50791 / 1024) κ v e y :=
  line_near (A := 28) (H := 1) (d := 16) (L := 1048576) (rn := 50791) (rd := 1024) near2_1 near2_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) hv he

end ShearStability.Cert.PoiData
