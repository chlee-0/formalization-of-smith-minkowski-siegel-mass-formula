import Mathlib.Probability.ProductMeasure
import SMSFormula.StandardAxiomsGuard

/-!
# Splitting and mapping infinite products of probability measures

`MeasurableEquiv.piEquivPiSubtypeProd X p` sends the infinite product `Measure.infinitePi μ` to
the product of the infinite products over `{i // p i}` and `{i // ¬ p i}`.  The proof uses the
finite-cylinder uniqueness `Measure.eq_infinitePi`.  The statement is about an arbitrary index
type, family and probability measures; the special-orthogonal, Spin, horizontal GSpin and idele
tail transitions use this declaration. Coordinatewise pushforwards also
assemble the prescribed local measures into their infinite product.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MeasureTheory.Measure

variable {ι : Type*} {X : ι → Type*}
  [∀ i, MeasurableSpace (X i)]

/-- Splitting the coordinates of an infinite product of probability measures
by a decidable predicate is measure preserving. -/
theorem measurePreserving_infinitePiEquivPiSubtypeProd
    (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd X p)
      (Measure.infinitePi μ)
      ((Measure.infinitePi fun i : Subtype p => μ i).prod
        (Measure.infinitePi fun i : {i // ¬ p i} => μ i)) := by
  set e := (MeasurableEquiv.piEquivPiSubtypeProd X p).symm
  refine MeasurePreserving.symm e ?_
  refine ⟨e.measurable, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  rw [e.map_apply]
  have hpre :
      e ⁻¹' Set.pi (s : Set ι) t =
        Set.pi (s.subtype p : Set (Subtype p)) (fun i => t i) ×ˢ
          Set.pi (s.subtype (fun i => ¬ p i) : Set {i // ¬ p i})
            (fun i => t i) := by
    ext ⟨f, g⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe,
      Finset.mem_subtype, e]
    constructor
    · intro h
      constructor
      · intro i hi
        simpa [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.2] using h i hi
      · intro i hi
        simpa [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.2] using h i hi
    · rintro ⟨hf, hg⟩ i hi
      by_cases hpi : p i
      · simpa [e, Equiv.piEquivPiSubtypeProd_symm_apply, hpi] using
          hf ⟨i, hpi⟩ hi
      · simpa [e, Equiv.piEquivPiSubtypeProd_symm_apply, hpi] using
          hg ⟨i, hpi⟩ hi
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi, Measure.infinitePi_pi]
  · have hp :
        (∏ i ∈ s.subtype p, μ i (t i)) =
          ∏ i ∈ (s.filter p).attach, μ i.1 (t i.1) := by
        unfold Finset.subtype
        rw [Finset.prod_map]
        rfl
    have hnp :
        (∏ i ∈ s.subtype (fun i => ¬ p i), μ i (t i)) =
          ∏ i ∈ (s.filter (fun i => ¬ p i)).attach,
            μ i.1 (t i.1) := by
        unfold Finset.subtype
        rw [Finset.prod_map]
        rfl
    rw [hp, hnp,
      Finset.prod_attach (s.filter p) (fun i => μ i (t i)),
      Finset.prod_attach (s.filter (fun i => ¬ p i))
        (fun i => μ i (t i))]
    exact Finset.prod_filter_mul_prod_filter_not s p (fun i => μ i (t i))
  · intro i hi
    exact ht i
  · intro i hi
    exact ht i

/-- If each coordinate map pushes its source measure to the prescribed target
measure, the product map pushes the infinite product to the target product. -/
theorem infinitePi_map_pi_eq {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : ∀ i, Measure (Y i)) {f : ∀ i, X i → Y i}
    (hf : ∀ i, Measurable (f i)) (hmap : ∀ i, (μ i).map (f i) = ν i) :
    (infinitePi μ).map (fun x i ↦ f i (x i)) = infinitePi ν := by
  rw [infinitePi_map_pi μ hf, funext hmap]

#assert_standard_axioms measurePreserving_infinitePiEquivPiSubtypeProd
#assert_standard_axioms infinitePi_map_pi_eq

end MeasureTheory.Measure
