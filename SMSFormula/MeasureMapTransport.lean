import Mathlib.MeasureTheory.Measure.WithDensity
import SMSFormula.StandardAxiomsGuard

/-!
# Generic pushforward identities for the real congruence stacks

Ten measure facts that do not mention a quadratic form: a pushforward commutes with a
pulled-back density, a density cocycle transports a weighted pushforward, a coordinate change
through a common carrier compares two induced measures, three forms of native chart recovery,
countable additivity over a disjoint cover, local finiteness of a homeomorphic pushforward,
density restriction to a measurable subtype, and restriction transport across a commuting square.
The rational `SpecialOrthogonalRealCongruence*` stack, the explicit-form
`SpecialOrthogonalRealFormCongruence*` stack, the real chart gluing and
the p-adic Cayley chart modules use them, so they live in this light module.  Modules that need
only these identities import it instead of the rational `…OverlapWeightedMeasure`, `…HaarScalar`
or the real chart stack.  The modules that declared them (`SpecialOrthogonalRealChartGluing` and
four rational congruence modules) import it, so their importers see the same names.
-/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace PositiveDefiniteIntegralLattice

/-- Mapping a measure with a pulled-back measurable density commutes with
adding that density after the map. -/
theorem map_withDensity_comp_of_measurable
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (μ : Measure α) (g : β → ENNReal)
    (hf : Measurable f) (hg : Measurable g) :
    Measure.map f (μ.withDensity (g ∘ f)) =
      (Measure.map f μ).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs),
    withDensity_apply _ hs,
    setLIntegral_map hs hg hf]
  rfl

/-- A baseline Jacobian pushforward and an almost-everywhere density cocycle
give the corresponding weighted pushforward. -/
theorem map_withDensity_of_ae_density_cocycle
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (μ : Measure α) (ν : Measure β)
    (J source : α → ENNReal) (target : β → ENNReal)
    (hf : Measurable f) (hJ : AEMeasurable J μ)
    (htarget : Measurable target)
    (hmap : Measure.map f (μ.withDensity J) = ν)
    (hcocycle : source =ᵐ[μ] (target ∘ f) * J) :
    Measure.map f (μ.withDensity source) =
      ν.withDensity target := by
  have htargetf : AEMeasurable (target ∘ f) μ :=
    (htarget.comp hf).aemeasurable
  calc
    Measure.map f (μ.withDensity source) =
        Measure.map f (μ.withDensity ((target ∘ f) * J)) := by
      exact congrArg (Measure.map f) (withDensity_congr_ae hcocycle)
    _ = Measure.map f (μ.withDensity (J * (target ∘ f))) := by
      apply congrArg (Measure.map f)
      apply withDensity_congr_ae
      filter_upwards [] with x
      exact mul_comm _ _
    _ = Measure.map f ((μ.withDensity J).withDensity (target ∘ f)) := by
      rw [withDensity_mul₀ hJ htargetf]
    _ = (Measure.map f (μ.withDensity J)).withDensity target :=
      map_withDensity_comp_of_measurable
        f (μ.withDensity J) target hf htarget
    _ = ν.withDensity target := by rw [hmap]

/-- If a coordinate change is the composite of two identifications with a
common carrier, its measure transport immediately compares the two induced
measures on that carrier. -/
theorem map_left_eq_smul_map_right_of_map_trans_symm
    {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (S : α ≃ᵐ β) (R : γ ≃ᵐ β)
    (μ : Measure α) (ν : Measure γ) (c : ℝ≥0)
    (hmap : Measure.map (S.trans R.symm) μ = c • ν) :
    Measure.map S μ = c • Measure.map R ν := by
  calc
    Measure.map S μ =
        Measure.map R (Measure.map (S.trans R.symm) μ) := by
      rw [Measure.map_map R.measurable (S.trans R.symm).measurable]
      apply Measure.map_congr
      filter_upwards [] with x
      exact (R.apply_symm_apply (S x)).symm
    _ = Measure.map R (c • ν) := by rw [hmap]
    _ = c • Measure.map R ν := by rw [Measure.map_smul]

/-- A measure known on a native source restriction recovers the corresponding
ambient restriction after composing the two measurable inclusions. -/
theorem map_eq_restrict_of_map_eq_native_restrict
    {O S G : Type*}
    [MeasurableSpace O] [MeasurableSpace S] [MeasurableSpace G]
    (j : O → S) (i : S → G) (k : O → G)
    (μ : Measure O) (σ : Measure S) (ν : Measure G)
    (P : Set S) (A Q : Set G)
    (hj : Measurable j) (hi : Measurable i) (hQ : MeasurableSet Q)
    (hcomp : ∀ x, i (j x) = k x)
    (hmap : Measure.map j μ = σ.restrict P)
    (hchart : ν.restrict A = Measure.map i σ)
    (hpre : i ⁻¹' Q = P) (hsub : Q ⊆ A) :
    Measure.map k μ = ν.restrict Q := by
  calc
    Measure.map k μ = Measure.map (i ∘ j) μ := by
      apply Measure.map_congr
      filter_upwards [] with x
      exact (hcomp x).symm
    _ = Measure.map i (Measure.map j μ) :=
      (Measure.map_map hi hj).symm
    _ = Measure.map i (σ.restrict P) := by rw [hmap]
    _ = (Measure.map i σ).restrict Q := by
      symm
      rw [Measure.restrict_map hi hQ, hpre]
    _ = (ν.restrict A).restrict Q := by rw [hchart]
    _ = ν.restrict Q := by
      rw [Measure.restrict_restrict hQ]
      congr 1
      exact Set.inter_eq_left.mpr hsub

/-- Scalar-valued version of native chart recovery.  It avoids constructing
the ambient measure equality when only the mass of the common set is needed. -/
theorem measure_univ_eq_measure_of_map_eq_native_restrict
    {O S G : Type*}
    [MeasurableSpace O] [MeasurableSpace S] [MeasurableSpace G]
    (j : O → S) (i : S → G)
    (μ : Measure O) (σ : Measure S) (ν : Measure G)
    (P : Set S) (A Q : Set G)
    (hj : Measurable j) (hi : Measurable i) (hQ : MeasurableSet Q)
    (hmap : Measure.map j μ = σ.restrict P)
    (hchart : ν.restrict A = Measure.map i σ)
    (hpre : i ⁻¹' Q = P) (hsub : Q ⊆ A) :
    μ Set.univ = ν Q := by
  have hnative := congrArg (fun m : Measure S => m Set.univ) hmap
  have hnative' : μ Set.univ = σ P := by
    change Measure.map j μ Set.univ = (σ.restrict P) Set.univ at hnative
    rw [Measure.map_apply hj MeasurableSet.univ,
      Measure.restrict_apply MeasurableSet.univ] at hnative
    simpa using hnative
  have hglobal := congrArg (fun m : Measure G => m Q) hchart
  have hglobal' : ν Q = σ P := by
    change (ν.restrict A) Q = Measure.map i σ Q at hglobal
    rw [Measure.restrict_apply hQ, Measure.map_apply hi hQ, hpre] at hglobal
    rw [Set.inter_eq_left.mpr hsub] at hglobal
    exact hglobal
  exact hnative'.trans hglobal'.symm

/-- Subset-valued consequence of native chart recovery, without retaining the
specialized ambient measure equality. -/
theorem measure_preimage_eq_measure_of_map_eq_native_restrict
    {O S G : Type*}
    [MeasurableSpace O] [MeasurableSpace S] [MeasurableSpace G]
    (j : O → S) (i : S → G) (k : O → G)
    (μ : Measure O) (σ : Measure S) (ν : Measure G)
    (P : Set S) (A Q B : Set G)
    (hj : Measurable j) (hi : Measurable i) (hk : Measurable k)
    (hQ : MeasurableSet Q) (hB : MeasurableSet B)
    (hcomp : ∀ x, i (j x) = k x)
    (hmap : Measure.map j μ = σ.restrict P)
    (hchart : ν.restrict A = Measure.map i σ)
    (hpre : i ⁻¹' Q = P) (hsub : Q ⊆ A) (hBQ : B ⊆ Q) :
    μ (k ⁻¹' B) = ν B := by
  have h := congrArg (fun m : Measure G => m B)
    (map_eq_restrict_of_map_eq_native_restrict
      j i k μ σ ν P A Q hj hi hQ hcomp hmap hchart hpre hsub)
  change Measure.map k μ B = (ν.restrict Q) B at h
  rw [Measure.map_apply hk hB, Measure.restrict_apply hB,
    Set.inter_eq_left.mpr hBQ] at h
  exact h

/-- Countable additivity in the exact form used by chart gluing: a measure is
the sum of its restrictions to any measurable disjoint countable cover. -/
theorem measure_eq_sum_restrict_of_disjoint_iUnion_eq_univ
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : ℕ → Set α) (hs : ∀ k, MeasurableSet (s k))
    (hdisj : Pairwise (Function.onFun Disjoint s))
    (hcover : (⋃ k, s k) = Set.univ) :
    μ = Measure.sum (fun k => μ.restrict (s k)) := by
  calc
    μ = μ.restrict Set.univ := Measure.restrict_univ.symm
    _ = μ.restrict (⋃ k, s k) := by rw [hcover]
    _ = Measure.sum (fun k => μ.restrict (s k)) :=
      Measure.restrict_iUnion hdisj hs

/-- A homeomorphism pushes a locally finite Borel measure to a locally finite
measure.  The real, p-adic and Spin chart stacks use this one statement. -/
theorem isLocallyFiniteMeasure_map_homeomorph
    {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ₜ Y) (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (Measure.map e μ) := by
  refine ⟨fun y ↦ ?_⟩
  rcases μ.exists_isOpen_measure_lt_top (e.symm y) with
    ⟨U, hyU, hU, hμU⟩
  refine ⟨e.symm ⁻¹' U,
    (hU.preimage e.symm.continuous).mem_nhds hyU, ?_⟩
  rw [Measure.map_apply e.measurable
    (hU.preimage e.symm.continuous).measurableSet]
  have hpreimage : e ⁻¹' (e.symm ⁻¹' U) = U := by
    ext x
    simp
  rw [hpreimage]
  exact hμU

/-- Restricting a density measure to a measurable subtype restricts the
density. -/
theorem comap_subtype_withDensity
    {α : Type*} [MeasurableSpace α] {s : Set α} (hs : MeasurableSet s)
    (μ : Measure α) (f : α → ENNReal) :
    Measure.comap Subtype.val (μ.withDensity f) =
      (Measure.comap Subtype.val μ).withDensity
        (f ∘ Subtype.val : s → ENNReal) := by
  ext t ht
  rw [comap_subtype_coe_apply hs, withDensity_apply _
      ((MeasurableEmbedding.subtype_coe hs).measurableSet_image.2 ht),
    withDensity_apply _ ht]
  change (∫⁻ a in Subtype.val '' t, f a ∂μ) =
    ∫⁻ x : s in t, f x ∂Measure.comap Subtype.val μ
  rw [setLIntegral_subtype hs t f]

/-- A commuting square of measurable equivalences and measurable embeddings
transports the pullback of a measure to the pullback of its pushforward. -/
theorem map_comap_eq_comap_map_of_measurableEquiv
    {A B X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
    (e : A ≃ᵐ B) (f : X ≃ᵐ Y) {i : A → X} {j : B → Y}
    (hi : MeasurableEmbedding i) (hj : MeasurableEmbedding j)
    (hcomm : ∀ a, f (i a) = j (e a)) (μ : Measure X) :
    Measure.map e (Measure.comap i μ) = Measure.comap j (Measure.map f μ) := by
  ext s hs
  rw [e.map_apply, hi.comap_apply, hj.comap_apply, f.map_apply]
  congr 1
  apply Set.image_injective.mpr f.injective
  have hcomp : (fun a => f (i a)) = (fun a => j (e a)) := funext hcomm
  rw [Set.image_image, hcomp, ← Set.image_image,
    Set.image_preimage_eq _ e.surjective, Set.image_preimage_eq _ f.surjective]

#assert_standard_axioms map_withDensity_comp_of_measurable
#assert_standard_axioms map_withDensity_of_ae_density_cocycle
#assert_standard_axioms map_left_eq_smul_map_right_of_map_trans_symm
#assert_standard_axioms map_eq_restrict_of_map_eq_native_restrict
#assert_standard_axioms measure_univ_eq_measure_of_map_eq_native_restrict
#assert_standard_axioms measure_preimage_eq_measure_of_map_eq_native_restrict
#assert_standard_axioms measure_eq_sum_restrict_of_disjoint_iUnion_eq_univ
#assert_standard_axioms isLocallyFiniteMeasure_map_homeomorph
#assert_standard_axioms comap_subtype_withDensity
#assert_standard_axioms map_comap_eq_comap_map_of_measurableEquiv

end PositiveDefiniteIntegralLattice

end
