import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Defs

/-!
# Directed suprema of measures

This module constructs a measure from a monotone directed family by taking the
pointwise supremum on measurable sets.  The only nonformal input is the
commutation of a directed monotone supremum in `ℝ≥0∞` with a countable sum.
It also records how such a measure restricts to a block on which the family
eventually recovers a fixed measure, and when it is left invariant.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace ENNReal

/-- A directed monotone supremum of nonnegative extended-real sequences
commutes with their countable sum. -/
theorem iSup_tsum_of_monotone
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    (f : ι → ℕ → ℝ≥0∞)
    (hf : ∀ n, Monotone fun i => f i n) :
    (⨆ i, ∑' n, f i n) = ∑' n, ⨆ i, f i n := by
  apply le_antisymm
  · exact iSup_le fun i =>
      ENNReal.tsum_le_tsum fun n => le_iSup (fun j => f j n) i
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    have hfinite :
        (∑ n ∈ s, ⨆ i, f i n) = ⨆ i, ∑ n ∈ s, f i n := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert n s hn ih =>
          simp only [Finset.sum_insert hn]
          rw [ih, ENNReal.iSup_add_iSup_of_monotone]
          · exact hf n
          · intro i j hij
            exact Finset.sum_le_sum fun m _ => hf m hij
    rw [hfinite]
    exact iSup_le fun i =>
      le_iSup_of_le i (ENNReal.sum_le_tsum s)

end ENNReal

namespace MeasureTheory.Measure

variable {α ι : Type*} [MeasurableSpace α]
  [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

/-- The measure whose value on every measurable set is the pointwise supremum
of a monotone directed family of measures. -/
def directedSup
    (μ : ι → Measure α)
    (hμ : Monotone μ) :
    Measure α :=
  Measure.ofMeasurable
    (fun s _ => ⨆ i, μ i s)
    (by simp)
    (by
      intro f hf hdisj
      simp_rw [measure_iUnion hdisj hf]
      exact ENNReal.iSup_tsum_of_monotone
        (fun i n => μ i (f n))
        (fun n _ _ hij => hμ hij (f n)))

/-- The directed-sup measure is the literal pointwise supremum on measurable
sets. -/
theorem directedSup_apply
    (μ : ι → Measure α)
    (hμ : Monotone μ)
    {s : Set α}
    (hs : MeasurableSet s) :
    directedSup μ hμ s = ⨆ i, μ i s :=
  Measure.ofMeasurable_apply s hs

/-- If the ambient inclusions agree with the transition and the smaller measure
is the comap of the larger measure, the ambient pushforwards are ordered.
The larger ambient pushforward pulls back to the smaller measure. -/
theorem map_le_and_comap_eq_of_transition
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {i : X → Z} {k : Y → Z} {j : X → Y}
    (hk : MeasurableEmbedding k) (hj : MeasurableEmbedding j)
    (hcomp : k ∘ j = i) {μ : Measure X} {ν : Measure Y}
    (hν : ν.comap j = μ) :
    Measure.map i μ ≤ Measure.map k ν ∧ (Measure.map k ν).comap i = μ := by
  rw [← hcomp, ← Measure.comap_comap
    hj.measurableSet_image' hk.injective hk.measurableSet_image', hk.comap_map]
  refine ⟨?_, hν⟩
  rw [← Measure.map_map hk.measurable hj.measurable, ← hν, hj.map_comap]
  exact Measure.map_mono Measure.restrict_le_self hk.measurable

/-- A measurable transition transfers domination through compatible maps
when the map on the larger piece preserves its measure. -/
theorem map_map_le_of_transition
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {j : X → Y} {i : X → Z} {k : Y → Z} {f : Z → Z} {g : Y → Y}
    {μ : Measure X} {ν : Measure Y}
    (hj : Measurable j) (hi : Measurable i) (hk : Measurable k)
    (hf : Measurable f) (hg : Measurable g)
    (hcomm : f ∘ i = (k ∘ g) ∘ j)
    (hle : Measure.map j μ ≤ ν) (hpres : Measure.map g ν = ν) :
    Measure.map f (Measure.map i μ) ≤ Measure.map k ν := by
  rw [Measure.map_map hf hi, hcomm, ← Measure.map_map (hk.comp hg) hj]
  calc
    Measure.map (k ∘ g) (Measure.map j μ) ≤ Measure.map (k ∘ g) ν :=
      Measure.map_mono hle (hk.comp hg)
    _ = Measure.map k ν := by rw [← Measure.map_map hk hg, hpres]

/-- If every member of the family from `i₀` on gives each image `e '' s` the
mass `ν s`, then the directed-sup measure pulls back along the measurable
embedding `e` to `ν`. -/
theorem comap_directedSup_eq_of_apply_image
    {β : Type*} [MeasurableSpace β]
    (μ : ι → Measure α) (hμ : Monotone μ)
    {e : β → α} (he : MeasurableEmbedding e) (i₀ : ι) (ν : Measure β)
    (hrec : ∀ i, i₀ ≤ i → ∀ s, μ i (e '' s) = ν s) :
    (directedSup μ hμ).comap e = ν := by
  ext s hs
  rw [Measure.comap_apply e he.injective (fun t ht => he.measurableSet_image' ht) _ hs,
    directedSup_apply _ _ (he.measurableSet_image' hs)]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    obtain ⟨k, hik, hi₀k⟩ := directed_of (· ≤ ·) i i₀
    exact (hμ hik (e '' s)).trans (hrec k hi₀k s).le
  · exact le_iSup_of_le i₀ (hrec i₀ le_rfl s).ge

/-- If every left translate of a member of the family lies below some member,
the directed-sup measure lies above its own left translate. -/
theorem map_mul_left_directedSup_le
    {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : ι → Measure G) (hμ : Monotone μ) (g : G)
    (hle : ∀ i, ∃ j, Measure.map (g * ·) (μ i) ≤ μ j) :
    Measure.map (g * ·) (directedSup μ hμ) ≤ directedSup μ hμ := by
  refine Measure.le_iff.2 fun A hA => ?_
  have hleft : Measurable (g * · : G → G) := measurable_const_mul g
  rw [Measure.map_apply hleft hA, directedSup_apply _ _ (hleft hA), directedSup_apply _ _ hA]
  refine iSup_le fun i => ?_
  obtain ⟨j, hj⟩ := hle i
  rw [← Measure.map_apply hleft hA]
  exact (hj A).trans (le_iSup (fun k => μ k A) j)

/-- A directed-sup measure is left invariant when every left translate of a
member of the family lies below some member. -/
theorem directedSup_isMulLeftInvariant
    {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : ι → Measure G) (hμ : Monotone μ)
    (hle : ∀ g i, ∃ j, Measure.map (g * ·) (μ i) ≤ μ j) :
    IsMulLeftInvariant (directedSup μ hμ) := by
  refine ⟨fun g => le_antisymm (map_mul_left_directedSup_le μ hμ g (hle g)) ?_⟩
  calc directedSup μ hμ
      = Measure.map (g * ·) (Measure.map (g⁻¹ * ·) (directedSup μ hμ)) := by
        rw [Measure.map_map (measurable_const_mul g) (measurable_const_mul g⁻¹)]
        simp [Function.comp_def]
    _ ≤ Measure.map (g * ·) (directedSup μ hμ) :=
        Measure.map_mono (map_mul_left_directedSup_le μ hμ g⁻¹ (hle g⁻¹))
          (measurable_const_mul g)

end MeasureTheory.Measure
