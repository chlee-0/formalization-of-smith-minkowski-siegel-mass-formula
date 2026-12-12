import Mathlib.MeasureTheory.Measure.Prod

/-! # Pullbacks of product measures along measurable embeddings -/

open MeasureTheory

namespace MeasureTheory.Measure

variable {α β γ δ : Type*}
  [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ]

/-- Comapping a product measure along the product of two measurable embeddings
is the product of the two comapped measures. -/
theorem comap_prodMap
    {f : α → β} {g : γ → δ}
    (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    (μ : Measure β) (ν : Measure δ)
    [SigmaFinite μ] [SigmaFinite ν]
    [SigmaFinite (μ.comap f)] [SigmaFinite (ν.comap g)] :
    (μ.prod ν).comap (Prod.map f g) =
      (μ.comap f).prod (ν.comap g) := by
  symm
  apply prod_eq
  intro s t hs ht
  rw [(hf.prodMap hg).comap_apply, Set.prodMap_image_prod,
    prod_prod, hf.comap_apply, hg.comap_apply]

/-- Nested specialization of `comap_prodMap`: the old and common-tail
coordinates are unchanged, and only the middle coordinate is embedded. -/
theorem comap_id_prodMap_id
    {ε ζ : Type*} [MeasurableSpace ε] [MeasurableSpace ζ]
    {f : γ → δ} (hf : MeasurableEmbedding f)
    (μ : Measure ε) (ν : Measure δ) (κ : Measure ζ)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite κ]
    [SigmaFinite (ν.comap f)] :
    (μ.prod (ν.prod κ)).comap
        (Prod.map (fun x => x) (Prod.map f (fun x => x))) =
      μ.prod ((ν.comap f).prod κ) := by
  have hμ : MeasurableEmbedding (fun x : ε => x) :=
    MeasurableEmbedding.id
  have hκ : MeasurableEmbedding (fun x : ζ => x) :=
    MeasurableEmbedding.id
  letI : SigmaFinite (κ.comap (fun x => x)) := by
    rw [comap_id]
    infer_instance
  letI : SigmaFinite (μ.comap (fun x => x)) := by
    rw [comap_id]
    infer_instance
  letI : SigmaFinite
      ((ν.prod κ).comap (Prod.map f (fun x => x))) := by
    rw [comap_prodMap hf hκ, comap_id]
    infer_instance
  rw [comap_prodMap hμ (hf.prodMap hκ)]
  rw [comap_id, comap_prodMap hf hκ, comap_id]

end MeasureTheory.Measure
