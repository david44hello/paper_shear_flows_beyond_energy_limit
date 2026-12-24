-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.BoxB.Shift
public import ShearStability.Numbers.Box.Roll
public import ShearStability.Numbers.Cert.Modes

/-!
# Certificates for single modes, part 4
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxB

open Row

noncomputable def certD21 : Form :=
  .cons 0 0 (cons 0 0 (cons 1684656315 0 (cons 0 0 (cons 1180332803 0 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 7544781742 (cons 0 0 (cons 8236445622 0 nil)))) <|
  .cons 0 3 (cons 1128073925 0 (cons 0 0 (cons 8965466230 0 (cons 0 0 (cons 0 1544325380 nil))))) <|
  .cons 0 4 (cons 0 401184639 (cons 0 0 (cons 10575782848 0 (cons 0 0 (cons 0 2171185649 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 3368088502 (cons 0 0 (cons 4001247243 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 1684656315 0 (cons 0 0 (cons 1180332803 0 nil)))) <|
  .cons 1 2 (cons 0 1128073925 (cons 0 0 (cons 0 8965466230 (cons 0 0 (cons 1544325380 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 7544781742 (cons 0 0 (cons 8236445622 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 3368088502 0 (cons 0 0 (cons 0 4001247243 nil)))) <|
  .cons 1 5 (cons 0 401184639 (cons 0 0 (cons 10575782848 0 (cons 0 0 (cons 0 2171185649 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 7658878076 0 (cons 0 0 (cons 3236853274 0 nil)))) <|
  .cons 2 4 (cons 0 6996842756 (cons 0 0 (cons 10424441360 0 (cons 0 0 (cons 0 804558410 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 15523890402 (cons 0 0 (cons 2154673271 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 7658878076 0 (cons 0 0 (cons 3236853274 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 15523890402 0 (cons 0 0 (cons 0 2154673271 nil)))) <|
  .cons 3 5 (cons 0 6996842756 (cons 0 0 (cons 10424441360 0 (cons 0 0 (cons 0 804558410 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 8366136847 0 (cons 0 0 (cons 2415527753 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 8366136847 0 (cons 0 0 (cons 2415527753 0 nil)))) <|
  .nil

theorem checkD21 : check6 64 14 16200000000 1 6 5 [13, 7, 7, 7, 7, 10, 6, 7]
    (cons 2007539828 0 (cons 0 0 (cons 0 12716863187 (cons 0 0 (cons 36003669177 0 (cons 0 0 (cons 0 58336745369 (cons 0 0 (cons 57383659466 0 (cons 0 0 (cons 0 33572586537 (cons 0 0 (cons 10571230593 0 (cons 0 0 (cons 0 1339903971 nil))))))))))))))) (cons 43645212900 0 (cons 0 0 (cons 0 87290425800 (cons 0 0 (cons 43645212900 0 nil))))) (cons 29317858452 0 (cons 0 0 (cons 0 100816051779 (cons 0 0 (cons 160583060583 0 (cons 0 0 (cons 0 148048535376 (cons 0 0 (cons 71022803859 0 (cons 0 0 (cons 0 12059135739 nil))))))))))) (cons 27000000000 0 (cons 0 0 (cons 0 54000000000 (cons 0 0 (cons 27000000000 0 nil))))) (cons 31914000000 0 (cons 0 0 (cons 0 95742000000 (cons 0 0 (cons 95742000000 0 (cons 0 0 (cons 0 31914000000 nil)))))))
    certD21 = true := by decide +kernel

theorem modeD21 {u v o : ℝ → ℂ} (h : IsMode (1 * 2) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (1 / 20000) (fun _ => 1) (fun y => 2 * (371 / 4000) * Roll.σ y) (1 * 2) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkD21 (N := 95742000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD22 : Form :=
  .cons 0 0 (cons 0 0 (cons 833760221 0 (cons 0 0 (cons 0 229999296 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 1363960246 (cons 0 0 (cons 1432456456 0 nil)))) <|
  .cons 0 3 (cons 1183052548 0 (cons 0 0 (cons 2171917265 0 (cons 0 0 (cons 0 1116494150 nil))))) <|
  .cons 0 4 (cons 1617942652 0 (cons 0 0 (cons 4660472760 0 (cons 0 0 (cons 0 2533402308 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 347632432 (cons 0 0 (cons 388725307 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 833760221 0 (cons 0 0 (cons 0 229999296 nil)))) <|
  .cons 1 2 (cons 0 1183052548 (cons 0 0 (cons 0 2171917265 (cons 0 0 (cons 1116494150 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 1363960246 (cons 0 0 (cons 1432456456 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 347632432 0 (cons 0 0 (cons 0 388725307 nil)))) <|
  .cons 1 5 (cons 1617942652 0 (cons 0 0 (cons 4660472760 0 (cons 0 0 (cons 0 2533402308 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 2534794689 0 (cons 0 0 (cons 3206958498 0 nil)))) <|
  .cons 2 4 (cons 2906330950 0 (cons 0 0 (cons 0 4998461189 (cons 0 0 (cons 2402625642 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 8594732635 (cons 0 0 (cons 1643502880 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 2534794689 0 (cons 0 0 (cons 3206958498 0 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 8594732635 0 (cons 0 0 (cons 0 1643502880 nil)))) <|
  .cons 3 5 (cons 2906330950 0 (cons 0 0 (cons 0 4998461189 (cons 0 0 (cons 2402625642 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 8206489481 0 (cons 0 0 (cons 1274842441 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 8206489481 0 (cons 0 0 (cons 1274842441 0 nil)))) <|
  .nil

theorem checkD22 : check6 64 14 16200000000 1 6 10 [18, 11, 12, 9, 10, 4]
    (cons 5757539828 0 (cons 0 0 (cons 0 27716863187 (cons 0 0 (cons 58503669177 0 (cons 0 0 (cons 0 73336745369 (cons 0 0 (cons 61133659466 0 (cons 0 0 (cons 0 33572586537 (cons 0 0 (cons 10571230593 0 (cons 0 0 (cons 0 1339903971 nil))))))))))))))) (cons 77395212900 0 (cons 0 0 (cons 0 154790425800 (cons 0 0 (cons 77395212900 0 nil))))) (cons 96817858452 0 (cons 0 0 (cons 0 235816051779 (cons 0 0 (cons 228083060583 0 (cons 0 0 (cons 0 148048535376 (cons 0 0 (cons 71022803859 0 (cons 0 0 (cons 0 12059135739 nil))))))))))) (cons 54000000000 0 (cons 0 0 (cons 0 108000000000 (cons 0 0 (cons 54000000000 0 nil))))) (cons 31914000000 0 (cons 0 0 (cons 0 95742000000 (cons 0 0 (cons 95742000000 0 (cons 0 0 (cons 0 31914000000 nil)))))))
    certD22 = true := by decide +kernel

theorem modeD22 {u v o : ℝ → ℂ} (h : IsMode (1 * 2) (5 / 3 * 2) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (1 / 20000) (fun _ => 1) (fun y => 2 * (371 / 4000) * Roll.σ y) (1 * 2) (5 / 3 * 2) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkD22 (N := 95742000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD30 : Form :=
  .cons 0 0 (cons 0 0 (cons 73419652 0 (cons 0 0 (cons 0 36630428 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 35015037 (cons 0 0 (cons 35015641 0 nil)))) <|
  .cons 0 3 (cons 96032851 0 (cons 0 0 (cons 380150750 0 (cons 0 0 (cons 0 269218638 nil))))) <|
  .cons 1 1 (cons 0 0 (cons 73419652 0 (cons 0 0 (cons 0 36630428 nil)))) <|
  .cons 1 2 (cons 0 96032851 (cons 0 0 (cons 0 380150750 (cons 0 0 (cons 269218638 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 35015037 (cons 0 0 (cons 35015641 0 nil)))) <|
  .cons 2 2 (cons 0 0 (cons 687111601 0 (cons 0 0 (cons 0 252848650 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 687111601 0 (cons 0 0 (cons 0 252848650 nil)))) <|
  .cons 4 4 (cons 0 0 (cons 47582550 0 (cons 0 0 (cons 106173219 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 47582550 0 (cons 0 0 (cons 106173219 0 nil)))) <|
  .nil

theorem checkD30 : check6 64 14 600000000 1 9 0 [18, 11, 12, 9, 10, 4]
    (cons 111390364 0 (cons 0 0 (cons 0 619143081 (cons 0 0 (cons 1555691451 0 (cons 0 0 (cons 0 2308768347 (cons 0 0 (cons 2162357758 0 (cons 0 0 (cons 0 1243429131 (cons 0 0 (cons 391527059 0 (cons 0 0 (cons 0 49626073 nil))))))))))))))) (cons 2699822700 0 (cons 0 0 (cons 0 5399645400 (cons 0 0 (cons 2699822700 0 nil))))) (cons 1002513276 0 (cons 0 0 (cons 0 3567261177 (cons 0 0 (cons 5864187429 0 (cons 0 0 (cons 0 5483279088 (cons 0 0 (cons 2630474217 0 (cons 0 0 (cons 0 446634657 nil))))))))))) nil (cons 1182000000 0 (cons 0 0 (cons 0 3546000000 (cons 0 0 (cons 3546000000 0 (cons 0 0 (cons 0 1182000000 nil)))))))
    certD30 = true := by decide +kernel

theorem modeD30 {u v o : ℝ → ℂ} (h : IsMode (1 * 3) (5 / 3 * 0) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (1 / 20000) (fun _ => 1) (fun y => 2 * (371 / 4000) * Roll.σ y) (1 * 3) (5 / 3 * 0) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkD30 (N := 3546000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

noncomputable def certD31 : Form :=
  .cons 0 0 (cons 0 0 (cons 1263555050 0 (cons 0 0 (cons 0 562688772 nil)))) <|
  .cons 0 2 (cons 0 0 (cons 0 1136845904 (cons 0 0 (cons 1167749390 0 nil)))) <|
  .cons 0 3 (cons 1884160220 0 (cons 0 0 (cons 5963283971 0 (cons 0 0 (cons 0 3933286107 nil))))) <|
  .cons 0 4 (cons 757171475 0 (cons 0 0 (cons 4098884742 0 (cons 0 0 (cons 0 2668344273 nil))))) <|
  .cons 0 5 (cons 0 0 (cons 0 493361208 (cons 0 0 (cons 548970259 0 nil)))) <|
  .cons 1 1 (cons 0 0 (cons 1263555050 0 (cons 0 0 (cons 0 562688772 nil)))) <|
  .cons 1 2 (cons 0 1884160220 (cons 0 0 (cons 0 5963283971 (cons 0 0 (cons 3933286107 0 nil))))) <|
  .cons 1 3 (cons 0 0 (cons 0 1136845904 (cons 0 0 (cons 1167749390 0 nil)))) <|
  .cons 1 4 (cons 0 0 (cons 493361208 0 (cons 0 0 (cons 0 548970259 nil)))) <|
  .cons 1 5 (cons 757171475 0 (cons 0 0 (cons 4098884742 0 (cons 0 0 (cons 0 2668344273 nil))))) <|
  .cons 2 2 (cons 0 0 (cons 9783108443 0 (cons 0 0 (cons 0 803987396 nil)))) <|
  .cons 2 4 (cons 1601618682 0 (cons 0 0 (cons 0 2733783059 (cons 0 0 (cons 1350495363 0 nil))))) <|
  .cons 2 5 (cons 0 0 (cons 0 11714978340 (cons 0 0 (cons 5709756228 0 nil)))) <|
  .cons 3 3 (cons 0 0 (cons 9783108443 0 (cons 0 0 (cons 0 803987396 nil)))) <|
  .cons 3 4 (cons 0 0 (cons 11714978340 0 (cons 0 0 (cons 0 5709756228 nil)))) <|
  .cons 3 5 (cons 1601618682 0 (cons 0 0 (cons 0 2733783059 (cons 0 0 (cons 1350495363 0 nil))))) <|
  .cons 4 4 (cons 0 0 (cons 4028613586 0 (cons 0 0 (cons 1260527547 0 nil)))) <|
  .cons 5 5 (cons 0 0 (cons 4028613586 0 (cons 0 0 (cons 1260527547 0 nil)))) <|
  .nil

theorem checkD31 : check6 64 14 16200000000 1 9 5 [18, 11, 12, 9, 10, 4]
    (cons 4257539828 0 (cons 0 0 (cons 0 21716863187 (cons 0 0 (cons 49503669177 0 (cons 0 0 (cons 0 67336745369 (cons 0 0 (cons 59633659466 0 (cons 0 0 (cons 0 33572586537 (cons 0 0 (cons 10571230593 0 (cons 0 0 (cons 0 1339903971 nil))))))))))))))) (cons 84145212900 0 (cons 0 0 (cons 0 168290425800 (cons 0 0 (cons 84145212900 0 nil))))) (cons 49567858452 0 (cons 0 0 (cons 0 141316051779 (cons 0 0 (cons 180833060583 0 (cons 0 0 (cons 0 148048535376 (cons 0 0 (cons 71022803859 0 (cons 0 0 (cons 0 12059135739 nil))))))))))) (cons 40500000000 0 (cons 0 0 (cons 0 81000000000 (cons 0 0 (cons 40500000000 0 nil))))) (cons 31914000000 0 (cons 0 0 (cons 0 95742000000 (cons 0 0 (cons 95742000000 0 (cons 0 0 (cons 0 31914000000 nil)))))))
    certD31 = true := by decide +kernel

theorem modeD31 {u v o : ℝ → ℂ} (h : IsMode (1 * 3) (5 / 3 * 1) u v o) :
    0 ≤ ∫ y in (-1 : ℝ)..1, dens (25 / 591) (1 / 20000) (fun _ => 1) (fun y => 2 * (371 / 4000) * Roll.σ y) (1 * 3) (5 / 3 * 1) u v o y :=
  h.energy_nonneg (d := 3) (by norm_num) checkD31 (N := 95742000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring, by intro y; simp only [ev_cons, ev_nil, Roll.σ]; push_cast; ring⟩

end ShearStability.Cert.BoxB
