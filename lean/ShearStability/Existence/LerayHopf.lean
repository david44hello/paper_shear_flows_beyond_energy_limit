-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Existence.Main
public import ShearStability.Existence.Frame
public import ShearStability.Concrete.Solutions

/-!
# Leray-Hopf solutions exist
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

instance instCompleteSpaceH (D : Domain) : CompleteSpace (spaceH D) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
instance instCompleteSpaceV (D : Domain) : CompleteSpace (spaceV D) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
instance instSeparableH (D : Domain) : TopologicalSpace.SeparableSpace (spaceH D) :=
  have : SecondCountableTopology (L2Vec D) := UniformSpace.secondCountable_of_separable _
  inferInstance
instance instSeparableV (D : Domain) : TopologicalSpace.SeparableSpace (spaceV D) :=
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (L2Vec D) := UniformSpace.secondCountable_of_separable _
  have : SecondCountableTopology (L2Mat D) := Lp.SecondCountableTopology
  have : SecondCountableTopology (Pair D) := (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Vec D) (L2Mat D)).toHomeomorph.isInducing.secondCountableTopology
  inferInstance

/-- **Every initial state in `H` has a Leray-Hopf solution**, at every viscosity `ν > 0`, for every flow of Section 2
in a periodic channel or pipe. -/
theorem ShearFlow.lerayHopfExistence (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) {ν : ℝ} (hν : 0 < ν) : F.LerayHopfExistence ν := by
  intro u₀ hu₀
  obtain ⟨G⟩ := exists_frame F hF hper
  obtain ⟨u, w, h, h0⟩ := Existence.exists_solution G hν ⟨u₀, hu₀⟩
  exact ⟨_, _, ShearFlow.isLerayHopf_of_isSolution hF hper h, congrArg Subtype.val h0⟩

end ShearStability
