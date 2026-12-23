-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Cert

/-!
# Plane Poiseuille flow: kernel checks for `a = 0` at `r = 99 / 2`
-/

@[expose] public section

namespace ShearStability.Cert.PoiData

open Row MeasureTheory
open scoped Interval

noncomputable def near12 : Form :=
  .cons 0 0 (cons 0 0 (cons 184746907782 0 (cons 0 0 (cons 0 2973653401 (cons 0 0 (cons 0 718524614853 (cons 0 0 (cons 2031620336290 0 (cons 0 0 (cons 0 1300287233098 nil)))))))))) <|
  .cons 0 1 (cons 16792943974 0 (cons 0 0 (cons 243090916799 0 (cons 0 0 (cons 0 736211740506 (cons 0 0 (cons 1224812646555 0 (cons 0 0 (cons 0 647557385575 nil))))))))) <|
  .cons 0 2 (cons 0 64378380658 (cons 0 0 (cons 309773270459 0 (cons 0 0 (cons 0 162530227062 (cons 0 0 (cons 0 449503435202 (cons 0 0 (cons 373950248555 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 32338361078 0 (cons 0 0 (cons 0 70285399892 (cons 0 0 (cons 119894234809 0 (cons 0 0 (cons 0 57640931793 (cons 0 0 (cons 0 3175028892 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 1353523906 0 (cons 0 0 (cons 31021852236 0 (cons 0 0 (cons 0 88749493709 (cons 0 0 (cons 44250488944 0 (cons 0 0 (cons 11824203345 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 3766359855 0 (cons 0 0 (cons 0 10783510611 (cons 0 0 (cons 26848413024 0 (cons 0 0 (cons 0 8379027928 (cons 0 0 (cons 0 5027857824 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near12_1 : checkLine 4294967296 73109637072 0 17720672256 0 431845539840 256 18 [4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 6, 6, 6, 6, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2] near12 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near12_2 : checkLine 4294967296 75385423440 0 17994350592 0 435167428608 128 18 [6, 6, 4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near12 = true := by decide +kernel

theorem near12_pos {κ : ℝ} (h₁ : (65/32 : ℝ) ≤ κ) (h₂ : κ ≤ (131/64 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 260) (H := 1) (d := 128) (L := 16) near12_1 near12_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near13 : Form :=
  .cons 0 0 (cons 0 0 (cons 184238208367 0 (cons 0 0 (cons 5284501479 0 (cons 0 0 (cons 0 1088990047362 (cons 0 0 (cons 3042801334530 0 (cons 0 0 (cons 0 1963932303607 nil)))))))))) <|
  .cons 0 1 (cons 16588647975 0 (cons 0 0 (cons 254706832065 0 (cons 0 0 (cons 0 915364822760 (cons 0 0 (cons 1674636023803 0 (cons 0 0 (cons 0 936688934202 nil))))))))) <|
  .cons 0 2 (cons 0 64667156782 (cons 0 0 (cons 312904681287 0 (cons 0 0 (cons 0 111541358908 (cons 0 0 (cons 0 599344270533 (cons 0 0 (cons 471008827369 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 33469782860 0 (cons 0 0 (cons 0 88667173156 (cons 0 0 (cons 166361381027 0 (cons 0 0 (cons 0 87439227304 (cons 0 0 (cons 0 3391391565 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 649666012 0 (cons 0 0 (cons 43703041818 0 (cons 0 0 (cons 0 119531566273 (cons 0 0 (cons 61955861948 0 (cons 0 0 (cons 13248194082 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 3534094228 0 (cons 0 0 (cons 0 12990255080 (cons 0 0 (cons 33152383144 0 (cons 0 0 (cons 0 12439937958 (cons 0 0 (cons 0 4772407129 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near13_1 : checkLine 4294967296 75385356368 0 17994350592 0 435167428608 256 18 [4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] near13 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near13_2 : checkLine 4294967296 77713861584 0 18270126080 0 438489317376 256 18 [13, 10, 11, 9, 9, 6, 6, 6, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] near13 = true := by decide +kernel

theorem near13_pos {κ : ℝ} (h₁ : (131/64 : ℝ) ≤ κ) (h₂ : κ ≤ (33/16 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 262) (H := 1) (d := 128) (L := 16) near13_1 near13_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near14 : Form :=
  .cons 0 0 (cons 0 0 (cons 183724311039 0 (cons 0 0 (cons 20101712931 0 (cons 0 0 (cons 0 1323137296695 (cons 0 0 (cons 3632501642043 0 (cons 0 0 (cons 0 2342790279388 nil)))))))))) <|
  .cons 0 1 (cons 16382906374 0 (cons 0 0 (cons 263742020800 0 (cons 0 0 (cons 0 1021050490357 (cons 0 0 (cons 1930540631960 0 (cons 0 0 (cons 0 1099992825330 nil))))))))) <|
  .cons 0 2 (cons 0 64958186868 (cons 0 0 (cons 313277953393 0 (cons 0 0 (cons 0 78961595481 (cons 0 0 (cons 0 685056557672 (cons 0 0 (cons 524529480836 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 34140487046 0 (cons 0 0 (cons 0 98946125335 (cons 0 0 (cons 192420158275 0 (cons 0 0 (cons 0 104374742262 (cons 0 0 (cons 0 3397606338 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 543932 0 (cons 0 0 (cons 51090186659 0 (cons 0 0 (cons 0 136219789755 (cons 0 0 (cons 71025666243 0 (cons 0 0 (cons 14290629747 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 3507044537 0 (cons 0 0 (cons 0 14516895742 (cons 0 0 (cons 36893193159 0 (cons 0 0 (cons 0 14944751408 (cons 0 0 (cons 0 4412894393 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near14_1 : checkLine 4294967296 77713794000 0 18270126080 0 438489317376 256 18 [4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] near14 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near14_2 : checkLine 4294967296 80095826000 0 18547998720 0 441811206144 256 18 [13, 10, 11, 9, 9, 6, 6, 6, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] near14 = true := by decide +kernel

theorem near14_pos {κ : ℝ} (h₁ : (33/16 : ℝ) ≤ κ) (h₂ : κ ≤ (133/64 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 264) (H := 1) (d := 128) (L := 16) near14_1 near14_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near15 : Form :=
  .cons 0 0 (cons 0 0 (cons 183174530343 0 (cons 0 0 (cons 44147147193 0 (cons 0 0 (cons 0 1568271974200 (cons 0 0 (cons 4199042977927 0 (cons 0 0 (cons 0 2696028089856 nil)))))))))) <|
  .cons 0 1 (cons 16173467632 0 (cons 0 0 (cons 274169662324 0 (cons 0 0 (cons 0 1123987628322 (cons 0 0 (cons 2169547323344 0 (cons 0 0 (cons 0 1250247707015 nil))))))))) <|
  .cons 0 2 (cons 0 65247915841 (cons 0 0 (cons 311517701561 0 (cons 0 0 (cons 0 44444017041 (cons 0 0 (cons 0 765108855708 (cons 0 0 (cons 572489456147 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 34843121762 0 (cons 0 0 (cons 0 108665460395 (cons 0 0 (cons 216597740019 0 (cons 0 0 (cons 0 120050184438 (cons 0 0 (cons 0 3345459336 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 818724616 (cons 0 0 (cons 58254596538 0 (cons 0 0 (cons 0 151453117731 (cons 0 0 (cons 79235050440 0 (cons 0 0 (cons 15105671150 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 3600752739 0 (cons 0 0 (cons 0 16087753860 (cons 0 0 (cons 40216035996 0 (cons 0 0 (cons 0 17044941991 (cons 0 0 (cons 0 4118786659 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near15_1 : checkLine 4294967296 80095757904 0 18547998720 0 441811206144 256 18 [4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near15 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near15_2 : checkLine 4294967296 82532130768 0 18827968512 0 445133094912 256 18 [13, 10, 11, 9, 9, 6, 6, 6, 6, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near15 = true := by decide +kernel

theorem near15_pos {κ : ℝ} (h₁ : (133/64 : ℝ) ≤ κ) (h₂ : κ ≤ (67/32 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 266) (H := 1) (d := 128) (L := 16) near15_1 near15_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

end ShearStability.Cert.PoiData
