-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.System
public import ShearStability.Concrete.Channel.Box

/-!
# Averaging along the stream and retaining the first component
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

abbrev D (X Z : ℝ) := Domain.channel X Z

abbrev Vel (X Z : ℝ) := spaceH (D X Z)
abbrev Grad (X Z : ℝ) := spaceV (D X Z)

def meanX (X : ℝ) (f : Point → ℝ) (p : Point) : ℝ :=
  X⁻¹ * ∫ x in Ioo (0 : ℝ) X, f (x, p.2)

def avg (X : ℝ) (f : Point → Vec) (p : Point) : Vec :=
  WithLp.toLp 2 fun i => meanX X (fun r => f r i) p

def first (f : Point → Vec) (p : Point) : Vec :=
  WithLp.toLp 2 fun i => if i = 0 then f p 0 else 0

def Rep {X Z : ℝ} (v : Grad X Z) (f : Point → Vec) : Prop :=
  IsTestField (D X Z) f ∧ (v : Pair (D X Z)).fst =ᵐ[(D X Z).boxMeasure] f ∧
    (v : Pair (D X Z)).snd =ᵐ[(D X Z).boxMeasure] gradient f

/-- On smooth fields the two maps are the streamwise mean and its first component. -/
structure Average (X Z : ℝ) where
  P : Grad X Z →L[ℝ] Grad X Z
  J : Grad X Z →L[ℝ] Grad X Z
  mean : ∀ {v f}, Rep v f → Rep (P v) (avg X f)
  component : ∀ {v f}, Rep v f → Rep (J v) (first (avg X f))

end ShearStability.Near

end
