import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Measure properties on an open cover

Local finiteness and positivity on nonempty open sets follow from the pullback
measures on open subtypes that cover the space.
-/

open MeasureTheory Topology

namespace PositiveDefiniteIntegralLattice

/-- Recover a measure on a measurable subtype from its ambient pushforward. -/
theorem comap_subtype_eq_of_restrict_eq_map
    {X : Type*} [MeasurableSpace X] {s : Set X} (hs : MeasurableSet s)
    {μ : Measure X} {ν : Measure s} (h : μ.restrict s = Measure.map Subtype.val ν) :
    Measure.comap Subtype.val μ = ν :=
  (MeasurableEmbedding.subtype_coe hs).map_injective
    ((map_comap_subtype_coe hs μ).trans h)

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Local finiteness of the pullbacks to the members of an open cover
implies local finiteness of the ambient measure. -/
theorem isLocallyFiniteMeasure_of_comap_indexed_open_cover
    {ι : Type*} (μ : Measure X) (s : ι → Set X) (hs : ∀ i, IsOpen (s i))
    (hcover : ∀ x, ∃ i, x ∈ s i)
    (hfinite : ∀ i, IsLocallyFiniteMeasure (Measure.comap (Subtype.val : s i → X) μ)) :
    IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ?_⟩
  obtain ⟨i, hxi⟩ := hcover x
  let x' : s i := ⟨x, hxi⟩
  letI := hfinite i
  obtain ⟨U, hxU, hU, hμU⟩ :=
    (Measure.comap (Subtype.val : s i → X) μ).exists_isOpen_measure_lt_top x'
  refine ⟨Subtype.val '' U, ((hs i).isOpenEmbedding_subtypeVal.isOpenMap U hU).mem_nhds
    ⟨x', hxU, rfl⟩, ?_⟩
  rwa [← (MeasurableEmbedding.subtype_coe (hs i).measurableSet).comap_apply]

/-- Positivity on nonempty open sets follows from open positivity of the
pullbacks to the members of an open cover. -/
theorem isOpenPosMeasure_of_comap_indexed_open_cover
    {ι : Type*} (μ : Measure X) (s : ι → Set X) (hs : ∀ i, IsOpen (s i))
    (hcover : ∀ x, ∃ i, x ∈ s i)
    (hpos : ∀ i, Measure.IsOpenPosMeasure (Measure.comap (Subtype.val : s i → X) μ)) :
    Measure.IsOpenPosMeasure μ := by
  refine ⟨fun U hU hUne => ?_⟩
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨i, hxi⟩ := hcover x
  letI := hpos i
  let V : Set (s i) := Subtype.val ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_subtype_val
  have hVne : V.Nonempty := ⟨⟨x, hxi⟩, hxU⟩
  have h := hV.measure_pos (Measure.comap (Subtype.val : s i → X) μ) hVne
  rw [(MeasurableEmbedding.subtype_coe (hs i).measurableSet).comap_apply] at h
  exact ne_of_gt (h.trans_le (measure_mono (Set.image_preimage_subset _ _)))

/-- A measure is locally finite if its pullback to an open neighborhood of
each point is locally finite. -/
theorem isLocallyFiniteMeasure_of_comap_open_cover
    (μ : Measure X) (s : X → Set X) (hs : ∀ x, IsOpen (s x))
    (hmem : ∀ x, x ∈ s x)
    (hfinite : ∀ x, IsLocallyFiniteMeasure (Measure.comap (Subtype.val : s x → X) μ)) :
    IsLocallyFiniteMeasure μ :=
  isLocallyFiniteMeasure_of_comap_indexed_open_cover μ s hs (fun x => ⟨x, hmem x⟩) hfinite

/-- A measure is positive on nonempty open sets if its pullback to an open
neighborhood of each point has that property. -/
theorem isOpenPosMeasure_of_comap_open_cover
    (μ : Measure X) (s : X → Set X) (hs : ∀ x, IsOpen (s x))
    (hmem : ∀ x, x ∈ s x)
    (hpos : ∀ x, Measure.IsOpenPosMeasure (Measure.comap (Subtype.val : s x → X) μ)) :
    Measure.IsOpenPosMeasure μ :=
  isOpenPosMeasure_of_comap_indexed_open_cover μ s hs (fun x => ⟨x, hmem x⟩) hpos

end PositiveDefiniteIntegralLattice
