-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.Near.N0
public import ShearStability.Pipe.Data.Near.N1
public import ShearStability.Pipe.Data.Near.N2
public import ShearStability.Pipe.Data.Near.N3
public import ShearStability.Pipe.Data.Near.N4
public import ShearStability.Pipe.Data.Near.N5
public import ShearStability.Pipe.Data.Near.N6
public import ShearStability.Pipe.Data.Near.N7
public import ShearStability.Pipe.Data.Near.N8
public import ShearStability.Pipe.Data.Near.N9
public import ShearStability.Pipe.Data.Near.N10
public import ShearStability.Pipe.Data.Near.N11
public import ShearStability.Pipe.Data.Near.N12
public import ShearStability.Pipe.Data.Near.N13
public import ShearStability.Pipe.Data.Near.N14
public import ShearStability.Pipe.Data.Near.N15
public import ShearStability.Pipe.Data.Near.N16
public import ShearStability.Pipe.Data.Near.N17
public import ShearStability.Pipe.Data.Near.N18
public import ShearStability.Pipe.Data.Near.N19
public import ShearStability.Pipe.Data.Near.N20
public import ShearStability.Pipe.Data.Near.N21
public import ShearStability.Pipe.Data.Near.N22

/-!
# The pipe at `R = 81.41` for `m = 1` and `0 ≤ a ≤ 5/2`
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

theorem part0 {a : ℝ} (h0 : (0 : ℝ) ≤ a) (h1 : a ≤ (65 / 64 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rcases le_total a (1 / 8 : ℝ) with h | g0
  · exact n0_pos h0 h
  rcases le_total a (1 / 4 : ℝ) with h | g1
  · exact n1_pos g0 h
  rcases le_total a (3 / 8 : ℝ) with h | g2
  · exact n2_pos g1 h
  rcases le_total a (1 / 2 : ℝ) with h | g3
  · exact n3_pos g2 h
  rcases le_total a (5 / 8 : ℝ) with h | g4
  · exact n4_pos g3 h
  rcases le_total a (11 / 16 : ℝ) with h | g5
  · exact n5_pos g4 h
  rcases le_total a (3 / 4 : ℝ) with h | g6
  · exact n6_pos g5 h
  rcases le_total a (25 / 32 : ℝ) with h | g7
  · exact n7_pos g6 h
  rcases le_total a (13 / 16 : ℝ) with h | g8
  · exact n8_pos g7 h
  rcases le_total a (27 / 32 : ℝ) with h | g9
  · exact n9_pos g8 h
  rcases le_total a (7 / 8 : ℝ) with h | g10
  · exact n10_pos g9 h
  rcases le_total a (57 / 64 : ℝ) with h | g11
  · exact n11_pos g10 h
  rcases le_total a (29 / 32 : ℝ) with h | g12
  · exact n12_pos g11 h
  rcases le_total a (59 / 64 : ℝ) with h | g13
  · exact n13_pos g12 h
  rcases le_total a (15 / 16 : ℝ) with h | g14
  · exact n14_pos g13 h
  rcases le_total a (61 / 64 : ℝ) with h | g15
  · exact n15_pos g14 h
  rcases le_total a (31 / 32 : ℝ) with h | g16
  · exact n16_pos g15 h
  rcases le_total a (125 / 128 : ℝ) with h | g17
  · exact n17_pos g16 h
  rcases le_total a (63 / 64 : ℝ) with h | g18
  · exact n18_pos g17 h
  rcases le_total a (127 / 128 : ℝ) with h | g19
  · exact n19_pos g18 h
  rcases le_total a (1 : ℝ) with h | g20
  · exact n20_pos g19 h
  rcases le_total a (129 / 128 : ℝ) with h | g21
  · exact n21_pos g20 h
  exact n22_pos g21 h1

theorem part1 {a : ℝ} (h0 : (65 / 64 : ℝ) ≤ a) (h1 : a ≤ (153 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rcases le_total a (131 / 128 : ℝ) with h | g23
  · exact n23_pos h0 h
  rcases le_total a (33 / 32 : ℝ) with h | g24
  · exact n24_pos g23 h
  rcases le_total a (133 / 128 : ℝ) with h | g25
  · exact n25_pos g24 h
  rcases le_total a (67 / 64 : ℝ) with h | g26
  · exact n26_pos g25 h
  rcases le_total a (135 / 128 : ℝ) with h | g27
  · exact n27_pos g26 h
  rcases le_total a (17 / 16 : ℝ) with h | g28
  · exact n28_pos g27 h
  rcases le_total a (137 / 128 : ℝ) with h | g29
  · exact n29_pos g28 h
  rcases le_total a (69 / 64 : ℝ) with h | g30
  · exact n30_pos g29 h
  rcases le_total a (139 / 128 : ℝ) with h | g31
  · exact n31_pos g30 h
  rcases le_total a (35 / 32 : ℝ) with h | g32
  · exact n32_pos g31 h
  rcases le_total a (141 / 128 : ℝ) with h | g33
  · exact n33_pos g32 h
  rcases le_total a (71 / 64 : ℝ) with h | g34
  · exact n34_pos g33 h
  rcases le_total a (143 / 128 : ℝ) with h | g35
  · exact n35_pos g34 h
  rcases le_total a (9 / 8 : ℝ) with h | g36
  · exact n36_pos g35 h
  rcases le_total a (145 / 128 : ℝ) with h | g37
  · exact n37_pos g36 h
  rcases le_total a (73 / 64 : ℝ) with h | g38
  · exact n38_pos g37 h
  rcases le_total a (147 / 128 : ℝ) with h | g39
  · exact n39_pos g38 h
  rcases le_total a (37 / 32 : ℝ) with h | g40
  · exact n40_pos g39 h
  rcases le_total a (149 / 128 : ℝ) with h | g41
  · exact n41_pos g40 h
  rcases le_total a (75 / 64 : ℝ) with h | g42
  · exact n42_pos g41 h
  rcases le_total a (151 / 128 : ℝ) with h | g43
  · exact n43_pos g42 h
  rcases le_total a (19 / 16 : ℝ) with h | g44
  · exact n44_pos g43 h
  exact n45_pos g44 h1

theorem part2 {a : ℝ} (h0 : (153 / 128 : ℝ) ≤ a) (h1 : a ≤ (5 / 2 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rcases le_total a (77 / 64 : ℝ) with h | g46
  · exact n46_pos h0 h
  rcases le_total a (155 / 128 : ℝ) with h | g47
  · exact n47_pos g46 h
  rcases le_total a (39 / 32 : ℝ) with h | g48
  · exact n48_pos g47 h
  rcases le_total a (79 / 64 : ℝ) with h | g49
  · exact n49_pos g48 h
  rcases le_total a (5 / 4 : ℝ) with h | g50
  · exact n50_pos g49 h
  rcases le_total a (81 / 64 : ℝ) with h | g51
  · exact n51_pos g50 h
  rcases le_total a (41 / 32 : ℝ) with h | g52
  · exact n52_pos g51 h
  rcases le_total a (83 / 64 : ℝ) with h | g53
  · exact n53_pos g52 h
  rcases le_total a (21 / 16 : ℝ) with h | g54
  · exact n54_pos g53 h
  rcases le_total a (43 / 32 : ℝ) with h | g55
  · exact n55_pos g54 h
  rcases le_total a (11 / 8 : ℝ) with h | g56
  · exact n56_pos g55 h
  rcases le_total a (45 / 32 : ℝ) with h | g57
  · exact n57_pos g56 h
  rcases le_total a (23 / 16 : ℝ) with h | g58
  · exact n58_pos g57 h
  rcases le_total a (3 / 2 : ℝ) with h | g59
  · exact n59_pos g58 h
  rcases le_total a (25 / 16 : ℝ) with h | g60
  · exact n60_pos g59 h
  rcases le_total a (13 / 8 : ℝ) with h | g61
  · exact n61_pos g60 h
  rcases le_total a (7 / 4 : ℝ) with h | g62
  · exact n62_pos g61 h
  rcases le_total a (15 / 8 : ℝ) with h | g63
  · exact n63_pos g62 h
  rcases le_total a (2 : ℝ) with h | g64
  · exact n64_pos g63 h
  rcases le_total a (17 / 8 : ℝ) with h | g65
  · exact n65_pos g64 h
  rcases le_total a (9 / 4 : ℝ) with h | g66
  · exact n66_pos g65 h
  rcases le_total a (19 / 8 : ℝ) with h | g67
  · exact n67_pos g66 h
  exact n68_pos g67 h1

theorem all {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ (5 / 2 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rcases le_total a (65 / 64 : ℝ) with h | g0
  · exact part0 h0 h
  rcases le_total a (153 / 128 : ℝ) with h | g1
  · exact part1 g0 h
  exact part2 g1 h1

end ShearStability.Cert.PipeData.Near
