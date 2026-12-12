import Mathlib.MeasureTheory.Measure.Haar.Basic

namespace MeasureTheory.Measure

/-- A continuous linear equivalence carries the Haar measure normalized on
one positive compact set to the Haar measure normalized on its image. -/
theorem map_addHaarMeasure_of_image_eq
    {K V : Type*} [Semiring K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (C D : TopologicalSpace.PositiveCompacts V) (e : V ≃L[K] V)
    (himage : e '' (C : Set V) = D) :
    Measure.map e (addHaarMeasure C) = addHaarMeasure D := by
  letI : SigmaFinite (Measure.map e (addHaarMeasure C)) :=
    e.toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  symm
  apply (addHaarMeasure_eq_iff D _).2
  have hpre : e ⁻¹' (e '' (C : Set V)) = (C : Set V) := e.toEquiv.preimage_image _
  rw [map_apply e.continuous.measurable D.isCompact.measurableSet, ← himage,
    hpre, addHaarMeasure_self]

end MeasureTheory.Measure
