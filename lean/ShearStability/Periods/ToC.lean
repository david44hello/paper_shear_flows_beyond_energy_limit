-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.TestPairs
public import ShearStability.Periods.Place
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Real fields as complex fields
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

theorem norm_toC (f : Vec) : ‖toC f‖ = ‖f‖ := by
  simp only [EuclideanSpace.norm_eq, toC, Complex.norm_real]

theorem norm_toCMat (G : Mat) : ‖toCMat G‖ = ‖G‖ := by
  simp only [EuclideanSpace.norm_eq, toCMat, Complex.norm_real]

theorem contDiff_toC {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ fun p => toC (φ p) :=
  (contDiff_piLp 2).2 fun i => Complex.ofRealCLM.contDiff.comp ((contDiff_piLp 2).1 hφ i)

theorem gradientC_toC {φ : Point → Vec} (hφ : ContDiff ℝ ∞ φ) (p : Point) : gradientC (fun p => toC (φ p)) p = toCMat (gradient φ p) := by
  ext ⟨j, i⟩
  have h := (Complex.ofRealCLM.hasFDerivAt (x := φ p i)).comp p (differentiableAt_component hφ i p).hasFDerivAt
  simp only [gradientC, partialDC, toCMat, gradient, partialD]
  exact congrArg (fun T : Point →L[ℝ] ℂ => T (axis j)) h.fderiv

end ShearStability
