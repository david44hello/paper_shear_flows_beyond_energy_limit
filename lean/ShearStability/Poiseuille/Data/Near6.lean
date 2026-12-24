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

noncomputable def near24 : Form :=
  .cons 0 0 (cons 0 0 (cons 139911124686 0 (cons 0 0 (cons 302821701324 0 (cons 0 0 (cons 0 1533552393256 (cons 0 0 (cons 2886075740184 0 (cons 0 0 (cons 0 1613664715544 nil)))))))))) <|
  .cons 0 1 (cons 6589735685 0 (cons 0 0 (cons 356241408734 0 (cons 0 0 (cons 0 1037247784323 (cons 0 0 (cons 1553769031948 0 (cons 0 0 (cons 0 785478284671 nil))))))))) <|
  .cons 0 2 (cons 0 74656661367 (cons 0 0 (cons 323886437942 0 (cons 0 0 (cons 0 61892464008 (cons 0 0 (cons 0 584282858437 (cons 0 0 (cons 400225381242 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 26888250766 0 (cons 0 0 (cons 0 46876390586 (cons 0 0 (cons 90234426545 0 (cons 0 0 (cons 0 43624906415 (cons 0 0 (cons 0 7002401146 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 9823654442 (cons 0 0 (cons 47816274101 0 (cons 0 0 (cons 0 48993287773 (cons 0 0 (cons 0 29234125840 (cons 0 0 (cons 39287748094 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 4449963391 0 (cons 0 0 (cons 0 25080555232 (cons 0 0 (cons 44511451937 0 (cons 0 0 (cons 0 8775657748 (cons 0 0 (cons 0 8966312130 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near24_1 : checkLine 4294967296 203212259328 0 29578231808 0 558077313024 32 18 [3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near24 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near24_2 : checkLine 4294967296 244896825344 0 32463912960 0 584652423168 32 18 [4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near24 = true := by decide +kernel

theorem near24_pos {κ : ℝ} (h₁ : (21/8 : ℝ) ≤ κ) (h₂ : κ ≤ (11/4 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 336) (H := 8) (d := 128) (L := 16) near24_1 near24_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

end ShearStability.Cert.PoiData
