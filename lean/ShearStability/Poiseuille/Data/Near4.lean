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

noncomputable def near16 : Form :=
  .cons 0 0 (cons 0 0 (cons 182594833009 0 (cons 0 0 (cons 68375765535 0 (cons 0 0 (cons 0 1774912291158 (cons 0 0 (cons 4652606868072 0 (cons 0 0 (cons 0 2973138070504 nil)))))))))) <|
  .cons 0 1 (cons 15960400916 0 (cons 0 0 (cons 283743775346 0 (cons 0 0 (cons 0 1208381400789 (cons 0 0 (cons 2358536938544 0 (cons 0 0 (cons 0 1367319299116 nil))))))))) <|
  .cons 0 2 (cons 0 65536919671 (cons 0 0 (cons 309400096387 0 (cons 0 0 (cons 0 15138002477 (cons 0 0 (cons 0 829445186231 (cons 0 0 (cons 610208748204 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 35470766340 0 (cons 0 0 (cons 0 116507325338 (cons 0 0 (cons 235572439442 0 (cons 0 0 (cons 0 132212245104 (cons 0 0 (cons 0 3308856955 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 1576768737 (cons 0 0 (cons 64185167398 0 (cons 0 0 (cons 0 163605852964 (cons 0 0 (cons 85759141916 0 (cons 0 0 (cons 15665907930 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 3727435866 0 (cons 0 0 (cons 0 17419464579 (cons 0 0 (cons 42826222444 0 (cons 0 0 (cons 0 18589610065 (cons 0 0 (cons 0 3949118936 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near16_1 : checkLine 4294967296 82532062160 0 18827968512 0 445133094912 256 18 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] near16 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near16_2 : checkLine 4294967296 85023596112 0 19110035456 0 448454983680 256 18 [13, 10, 11, 9, 9, 6, 6, 6, 6, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near16 = true := by decide +kernel

theorem near16_pos {κ : ℝ} (h₁ : (67/32 : ℝ) ≤ κ) (h₂ : κ ≤ (135/64 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 268) (H := 1) (d := 128) (L := 16) near16_1 near16_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near17 : Form :=
  .cons 0 0 (cons 0 0 (cons 181992746644 0 (cons 0 0 (cons 76314245247 0 (cons 0 0 (cons 0 1849823351713 (cons 0 0 (cons 4828122684127 0 (cons 0 0 (cons 0 3084018850489 nil)))))))))) <|
  .cons 0 1 (cons 15743898220 0 (cons 0 0 (cons 286990359391 0 (cons 0 0 (cons 0 1239208519217 (cons 0 0 (cons 2431918493465 0 (cons 0 0 (cons 0 1414326143843 nil))))))))) <|
  .cons 0 2 (cons 0 65826218041 (cons 0 0 (cons 309814869887 0 (cons 0 0 (cons 0 4924928863 (cons 0 0 (cons 0 855332755003 (cons 0 0 (cons 625835684052 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 35559573184 0 (cons 0 0 (cons 0 119113094783 (cons 0 0 (cons 242712983385 0 (cons 0 0 (cons 0 137026098400 (cons 0 0 (cons 0 3290195405 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 1801970089 (cons 0 0 (cons 66304026733 0 (cons 0 0 (cons 0 168161562743 (cons 0 0 (cons 88070636057 0 (cons 0 0 (cons 16053766970 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 3759039383 0 (cons 0 0 (cons 0 18010214256 (cons 0 0 (cons 44016407830 0 (cons 0 0 (cons 0 19352321204 (cons 0 0 (cons 0 3804109328 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near17_1 : checkLine 4294967296 85023526992 0 19110035456 0 448454983680 256 18 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near17 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near17_2 : checkLine 4294967296 87571048400 0 19394199552 0 451776872448 256 18 [13, 10, 11, 9, 9, 9, 6, 6, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near17 = true := by decide +kernel

theorem near17_pos {κ : ℝ} (h₁ : (135/64 : ℝ) ≤ κ) (h₂ : κ ≤ (17/8 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 270) (H := 1) (d := 128) (L := 16) near17_1 near17_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near18 : Form :=
  .cons 0 0 (cons 0 0 (cons 182150621846 0 (cons 0 0 (cons 167496829211 0 (cons 0 0 (cons 0 2328210777865 (cons 0 0 (cons 5631486616789 0 (cons 0 0 (cons 0 3506600976597 nil)))))))))) <|
  .cons 0 1 (cons 15505962173 0 (cons 0 0 (cons 325308900438 0 (cons 0 0 (cons 0 1430016153630 (cons 0 0 (cons 2754381989220 0 (cons 0 0 (cons 0 1587475164513 nil))))))))) <|
  .cons 0 2 (cons 0 66253929347 (cons 0 0 (cons 296410547879 0 (cons 0 0 (cons 75880394459 0 (cons 0 0 (cons 0 983424125842 (cons 0 0 (cons 686445399075 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 38261515797 0 (cons 0 0 (cons 0 136013526866 (cons 0 0 (cons 275429309145 0 (cons 0 0 (cons 0 157538768063 (cons 0 0 (cons 0 1719658904 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 5367972454 (cons 0 0 (cons 80040504622 0 (cons 0 0 (cons 0 185055461610 (cons 0 0 (cons 90044521214 0 (cons 0 0 (cons 20777492824 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 4281909797 0 (cons 0 0 (cons 0 22179956842 (cons 0 0 (cons 51071865630 0 (cons 0 0 (cons 0 25475975284 (cons 0 0 (cons 0 982905806 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near18_1 : checkLine 4294967296 87549426944 0 19393413120 0 451776872448 512 18 [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 9, 9, 13, 14, 15, 16, 18, 15, 16, 18, 15, 16, 13, 14, 8, 9, 6, 6, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] near18 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near18_2 : checkLine 4294967296 92815557888 0 19968032768 0 458420649984 512 18 [27, 30, 24, 20, 22, 18, 15, 12, 9, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 9, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] near18 = true := by decide +kernel

theorem near18_pos {κ : ℝ} (h₁ : (17/8 : ℝ) ≤ κ) (h₂ : κ ≤ (69/32 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 272) (H := 2) (d := 128) (L := 16) near18_1 near18_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

noncomputable def near19 : Form :=
  .cons 0 0 (cons 0 0 (cons 180735993765 0 (cons 0 0 (cons 167897955379 0 (cons 0 0 (cons 0 2347167392443 (cons 0 0 (cons 5703907240074 0 (cons 0 0 (cons 0 3561255673224 nil)))))))))) <|
  .cons 0 1 (cons 15050221387 0 (cons 0 0 (cons 324539565691 0 (cons 0 0 (cons 0 1433160081287 (cons 0 0 (cons 2779920023253 0 (cons 0 0 (cons 0 1609845303545 nil))))))))) <|
  .cons 0 2 (cons 0 66822000743 (cons 0 0 (cons 299378413187 0 (cons 0 0 (cons 77087615608 0 (cons 0 0 (cons 0 992059682083 (cons 0 0 (cons 691230016334 0 nil))))))))) <|
  .cons 1 1 (cons 0 0 (cons 37865629994 0 (cons 0 0 (cons 0 135573116846 (cons 0 0 (cons 277506659901 0 (cons 0 0 (cons 0 159987046473 (cons 0 0 (cons 0 1562846031 nil)))))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 5173523243 (cons 0 0 (cons 80152839844 0 (cons 0 0 (cons 0 185944746503 (cons 0 0 (cons 89937191364 0 (cons 0 0 (cons 21435037448 0 nil)))))))))) <|
  .cons 2 2 (cons 0 0 (cons 4292369913 0 (cons 0 0 (cons 0 22638605403 (cons 0 0 (cons 52093826483 0 (cons 0 0 (cons 0 26990138306 (cons 0 0 (cons 0 28851203 nil)))))))))) <|
  .nil

set_option maxHeartbeats 0 in
theorem near19_1 : checkLine 4294967296 92814992640 0 19968032768 0 458420649984 256 18 [6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] near19 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem near19_2 : checkLine 4294967296 98315140352 0 20551041024 0 465064427520 256 18 [18, 15, 12, 9, 9, 9, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] near19 = true := by decide +kernel

theorem near19_pos {κ : ℝ} (h₁ : (69/32 : ℝ) ≤ κ) (h₂ : κ ≤ (35/16 : ℝ)) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y :=
  line_near (A := 276) (H := 2) (d := 128) (L := 16) near19_1 near19_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv he

end ShearStability.Cert.PoiData
