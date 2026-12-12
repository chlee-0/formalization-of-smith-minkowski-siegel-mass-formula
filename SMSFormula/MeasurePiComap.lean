import Mathlib.MeasureTheory.Constructions.Pi

/-! # Pullbacks of finite product measures -/

open MeasureTheory

namespace MeasureTheory.Measure

/-- A componentwise measurable embedding pulls a finite product measure
back to the product of the coordinate pullbacks. -/
theorem comap_piMap
    {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, α i → β i} (hf : ∀ i, MeasurableEmbedding (f i))
    (hpi : MeasurableEmbedding (Pi.map f))
    (μ : ∀ i, Measure (β i)) (ν : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (hν : ∀ i, (μ i).comap (f i) = ν i) :
    (Measure.pi μ).comap (Pi.map f) = Measure.pi ν := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [hpi.comap_apply, Set.piMap_image_univ_pi, Measure.pi_pi]
  congr 1
  funext i
  rw [← hν i, (hf i).comap_apply]

end MeasureTheory.Measure
