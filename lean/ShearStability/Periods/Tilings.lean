-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Periodize

/-!
# The boxes of periods of the four domains fill the flow region
-/

@[expose] public section

namespace ShearStability.LocalEq

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

theorem finite_int_mul {c : ℝ} (hc : 0 < c) (R : ℝ) : {m : ℤ | |(m : ℝ) * c| ≤ R}.Finite := by
  refine (Set.finite_Icc ⌈-(R / c)⌉ ⌊R / c⌋).subset fun m hm => ?_
  obtain ⟨h₁, h₂⟩ := abs_le.1 (show |(m : ℝ) * c| ≤ R from hm)
  refine ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ((le_div_iff₀ hc).2 h₂)⟩
  rw [neg_le, le_div_iff₀ hc]
  linarith

theorem ae_ne_int_mul (c : ℝ) : ∀ᵐ x : ℝ, ∀ m : ℤ, x ≠ m * c :=
  ((countable_range fun m : ℤ => (m : ℝ) * c).ae_notMem volume).mono fun _ hx m h => hx ⟨m, h.symm⟩

theorem sub_floor_mem {c x : ℝ} (hc : 0 < c) (hx : ∀ m : ℤ, x ≠ m * c) : x - ⌊x / c⌋ * c ∈ Ioo 0 c := by
  have h₁ : (⌊x / c⌋ : ℝ) * c ≤ x := (le_div_iff₀ hc).1 (Int.floor_le _)
  have h₂ : x < (⌊x / c⌋ + 1) * c := (div_lt_iff₀ hc).1 (Int.lt_floor_add_one _)
  exact ⟨sub_pos.2 (lt_of_le_of_ne h₁ (hx _).symm), by linarith⟩

theorem fract_add_int_mul {c x : ℝ} (hx : x ∈ Ioo 0 c) (m : ℤ) : Int.fract ((x + m * c) / c) * c = x := by
  have hc : 0 < c := hx.1.trans hx.2
  have h : (x + m * c) / c = x / c + m := by field_simp
  rw [h, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨(div_pos hx.1 hc).le, (div_lt_one hc).2 hx.2⟩, div_mul_cancel₀ _ hc.ne']

/-- If the box is bounded, the translates that meet a compact set are finitely many. -/
theorem finite_cell_of_finite {D : Domain} (hper : D.IsPeriodic) {ι : Type} {v : ι → Point}
    (h : ∀ K : Set Point, IsCompact K → {n | v n ∈ K}.Finite) (K : Set Point) (hK : IsCompact K) :
    {n | ∃ p ∈ D.cell, p + v n ∈ K}.Finite := by
  obtain ⟨K₁, hK₁, hsub⟩ := D.exists_isCompact_cell_subset hper
  refine (h _ ((hK.prod hK₁).image (f := fun q : Point × Point => q.1 - q.2) (by fun_prop))).subset ?_
  rintro n ⟨p, hp, hn⟩
  exact ⟨(p + v n, p), ⟨hn, hsub hp⟩, by simp⟩

theorem abs_fst_le (p : Point) : |p.1| ≤ ‖p‖ := norm_fst_le p

theorem abs_snd_snd_le (p : Point) : |p.2.2| ≤ ‖p‖ := (norm_snd_le p.2).trans (norm_snd_le p)

theorem tiling_channel {Lx Lz : ℝ} (hx : 0 < Lx) (hz : 0 < Lz) :
    Tiling (.channel Lx Lz) fun n : ℤ × ℤ => ((n.1 * Lx, 0, n.2 * Lz) : Point) := by
  have hfin : ∀ K : Set Point, IsCompact K → {n : ℤ × ℤ | ((n.1 * Lx, 0, n.2 * Lz) : Point) ∈ K}.Finite := fun K hK => by
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine ((finite_int_mul hx R).prod (finite_int_mul hz R)).subset fun n hn => ?_
    exact ⟨(abs_fst_le _).trans (hR _ hn), (abs_snd_snd_le _).trans (hR _ hn)⟩
  refine ⟨?_, ?_, ?_, ?_, hfin, finite_cell_of_finite (D := .channel Lx Lz) trivial hfin, ?_⟩
  · rintro ⟨m, n⟩ ⟨m', n'⟩ h
    simp only [Prod.mk.injEq, mul_eq_mul_right_iff, Int.cast_inj, hx.ne', hz.ne', or_false, true_and] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨x, y, z⟩ ⟨h₁, -, h₂⟩ ⟨m, n⟩
    simp only [Domain.wrap, Prod.mk_add_mk, add_zero]
    rw [fract_add_int_mul h₁, fract_add_int_mul h₂]
  · intro p n
    simp [Domain.height]
  · have h₁ : ∀ᵐ q : Point, ∀ m : ℤ, q.1 ≠ m * Lx := Measure.quasiMeasurePreserving_fst.ae (ae_ne_int_mul Lx)
    have h₂ : ∀ᵐ q : Point, ∀ m : ℤ, q.2.2 ≠ m * Lz :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (ae_ne_int_mul Lz))
    filter_upwards [h₁, h₂] with q hq₁ hq₂ hq
    refine ⟨(⌊q.1 / Lx⌋, ⌊q.2.2 / Lz⌋), sub_floor_mem hx hq₁, ?_, sub_floor_mem hz hq₂⟩
    have hq' : |q.2.1| < 1 := hq
    simpa using hq'
  · intro ψ _
    refine ⟨fun p => ?_, fun p => ?_⟩
    · refine Eq.trans ?_ ((Equiv.addRight ((1, 0) : ℤ × ℤ)).tsum_eq fun n => ψ (p + (n.1 * Lx, 0, n.2 * Lz)))
      refine tsum_congr fun n => congrArg ψ ?_
      ext <;> simp <;> ring
    · refine Eq.trans ?_ ((Equiv.addRight ((0, 1) : ℤ × ℤ)).tsum_eq fun n => ψ (p + (n.1 * Lx, 0, n.2 * Lz)))
      refine tsum_congr fun n => congrArg ψ ?_
      ext <;> simp <;> ring

theorem tiling_pipe {Lx : ℝ} (hx : 0 < Lx) : Tiling (.pipe Lx) fun n : ℤ => ((n * Lx, 0, 0) : Point) := by
  have hfin : ∀ K : Set Point, IsCompact K → {n : ℤ | ((n * Lx, 0, 0) : Point) ∈ K}.Finite := fun K hK => by
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    exact (finite_int_mul hx R).subset fun n hn => (abs_fst_le _).trans (hR _ hn)
  refine ⟨?_, ?_, ?_, ?_, hfin, finite_cell_of_finite (D := .pipe Lx) trivial hfin, ?_⟩
  · intro m n h
    simpa only [Prod.mk.injEq, mul_eq_mul_right_iff, Int.cast_inj, hx.ne', or_false, and_true] using h
  · rintro ⟨x, y, z⟩ ⟨h₁, -⟩ n
    simp only [Domain.wrap, Prod.mk_add_mk, add_zero]
    rw [fract_add_int_mul h₁]
  · intro p n
    simp [Domain.height]
  · have h₁ : ∀ᵐ q : Point, ∀ m : ℤ, q.1 ≠ m * Lx := Measure.quasiMeasurePreserving_fst.ae (ae_ne_int_mul Lx)
    filter_upwards [h₁] with q hq₁ hq
    refine ⟨⌊q.1 / Lx⌋, sub_floor_mem hx hq₁, ?_⟩
    have hq' : q.2.1 ^ 2 + q.2.2 ^ 2 < 1 := sqrt_lt_one_iff.1 hq
    simpa using hq'
  · intro ψ _ p
    refine Eq.trans ?_ ((Equiv.addRight (1 : ℤ)).tsum_eq fun n => ψ (p + (n * Lx, 0, 0)))
    refine tsum_congr fun n => congrArg ψ ?_
    ext <;> simp <;> ring

theorem tiling_infinite {D : Domain} (hwrap : ∀ p, D.wrap p = p) (hcell : D.region ⊆ D.cell)
    (hrep : ∀ ψ : Point → Vec, HasCompactSupport ψ → D.Repeats ψ) : Tiling D fun _ : Unit => (0 : Point) where
  inj := fun _ _ _ => rfl
  wrap_add := fun p _ _ => by rw [add_zero, hwrap]
  height_add := fun p _ => by rw [add_zero]
  cover := Eventually.of_forall fun q hq => ⟨(), by rw [sub_zero]; exact hcell hq⟩
  finite := fun _ _ => Set.toFinite _
  finite_cell := fun _ _ => Set.toFinite _
  repeats := fun ψ hψ => by simpa using hrep ψ hψ

/-- The box of periods of every domain has translates that fill the flow region. -/
theorem exists_tiling {D : Domain} (hD : D.PosPeriods) : ∃ (ι : Type) (v : ι → Point), Tiling D v := by
  cases D with
  | channel Lx Lz => exact ⟨_, _, tiling_channel hD.1 hD.2⟩
  | pipe Lx => exact ⟨_, _, tiling_pipe hD⟩
  | infiniteChannel => exact ⟨_, _, tiling_infinite (fun _ => rfl) (fun _ hp => hp) fun _ h => h⟩
  | infinitePipe => exact ⟨_, _, tiling_infinite (fun _ => rfl) (fun _ hp => sqrt_lt_one_iff.1 hp) fun _ h => h⟩

end ShearStability.LocalEq
