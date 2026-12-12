import SMSFormula.RationalIdeleDifferentialFiniteIdeleMeasure

/-!
# Global invariance of the differential finite-idele measure

The transported exceptional/tail group law on every genuine principal block
is the literal ambient finite-idele multiplication.  Every finite idele lies
in one such block.  Exact block coherence therefore promotes the directed
finite-exceptional measure to a globally left-invariant ambient measure.
-/

noncomputable section

open PositiveDefiniteIntegralLattice MeasureTheory

namespace RationalQuadraticSpaceMatrix

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2400000

local instance rationalIdeleFiniteHaarDecidableEq :
    DecidableEq (IsDedekindDomain.HeightOneSpectrum ℤ) :=
  Classical.decEq _

local instance rationalIdeleFiniteHaarPrimeFact
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v).1) :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩

local instance rationalIdeleFiniteHaarAmbientMeasurableSpace :
    MeasurableSpace RationalFiniteAdeleˣ :=
  borel _

local instance rationalIdeleFiniteHaarAmbientBorelSpace :
    BorelSpace RationalFiniteAdeleˣ :=
  ⟨rfl⟩

local instance rationalIdeleFiniteHaarBlockBorelSpace
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace (RationalIdeleDifferentialGenuinePrincipalBlock S) :=
  Subtype.borelSpace _

local instance rationalIdeleFiniteHaarLocalMeasurableSpace
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    MeasurableSpace ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1]ˣ :=
  borel _

local instance rationalIdeleFiniteHaarLocalBorelSpace
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    BorelSpace ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1]ˣ :=
  ⟨rfl⟩

local instance rationalIdeleFiniteHaarLocalSecondCountable
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    SecondCountableTopology
      ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1]ˣ := by
  letI : SecondCountableTopology
      ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1]ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology
      (ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1] ×
        ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1]ᵐᵒᵖ) :=
    inferInstance
  exact Units.isEmbedding_embedProduct.secondCountableTopology

local instance rationalIdeleFiniteHaarIntegralBorelSpace
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    BorelSpace
      (padicIntegralUnitsSubgroup
        (Rat.HeightOneSpectrum.primesEquiv v).1) :=
  Subtype.borelSpace _

local instance rationalIdeleFiniteHaarIntegralSecondCountable
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    SecondCountableTopology
      (padicIntegralUnitsSubgroup
        (Rat.HeightOneSpectrum.primesEquiv v).1) :=
  TopologicalSpace.Subtype.secondCountableTopology _

local instance rationalIdeleFiniteHaarExceptionalBorelSpace
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace (RationalIdeleDifferentialExceptionalProduct S) :=
  Pi.borelSpace

local instance rationalIdeleFiniteHaarTailBorelSpace
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace (RationalIdeleDifferentialIntegralTail S) :=
  Pi.borelSpace

/-- A genuine block carries the group law transported from its direct
exceptional/tail coordinates. -/
noncomputable instance rationalIdeleDifferentialGenuinePrincipalBlockGroup
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Group (RationalIdeleDifferentialGenuinePrincipalBlock S) :=
  Equiv.group
    (rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockEquiv S).symm

/-- Direct exceptional/tail coordinates are multiplicative for the
transported genuine-block law. -/
def rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockMulEquiv
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    (RationalIdeleDifferentialExceptionalProduct S ×
        RationalIdeleDifferentialIntegralTail S) ≃*
      RationalIdeleDifferentialGenuinePrincipalBlock S :=
  { toEquiv :=
      rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockEquiv S
    map_mul' := by
      intro x y
      change
        (rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockEquiv S)
            (x * y) =
          (rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockEquiv S)
            ((rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockEquiv S).symm
                ((rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockEquiv S) x) *
              (rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockEquiv S).symm
                ((rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockEquiv S) y))
      rw [(rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockEquiv S)
          |>.symm_apply_apply,
        (rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockEquiv S)
          |>.symm_apply_apply] }

/-- The fixed-block homeomorphism is simultaneously multiplicative. -/
def rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockContinuousMulEquiv
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    (RationalIdeleDifferentialExceptionalProduct S ×
        RationalIdeleDifferentialIntegralTail S) ≃ₜ*
      RationalIdeleDifferentialGenuinePrincipalBlock S :=
  ContinuousMulEquiv.mk'
    (rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockHomeomorph S)
    (rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockMulEquiv S).map_mul

noncomputable instance rationalIdeleDifferentialGenuinePrincipalBlockContinuousMul
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    ContinuousMul (RationalIdeleDifferentialGenuinePrincipalBlock S) := by
  let e :=
    rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockContinuousMulEquiv S
  constructor
  change Continuous (fun p :
      RationalIdeleDifferentialGenuinePrincipalBlock S ×
        RationalIdeleDifferentialGenuinePrincipalBlock S ↦
    e (e.symm p.1 * e.symm p.2))
  exact e.continuous.comp
    ((e.symm.continuous.comp continuous_fst).mul
      (e.symm.continuous.comp continuous_snd))

/-- The genuine block measure is left invariant for its transported group
law. -/
instance rationalIdeleDifferentialGenuinePrincipalBlockMeasure_isMulLeftInvariant
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Measure.IsMulLeftInvariant
      (rationalIdeleDifferentialGenuinePrincipalBlockMeasure S) := by
  let e :=
    rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockContinuousMulEquiv S
  unfold rationalIdeleDifferentialGenuinePrincipalBlockMeasure
  exact isMulLeftInvariant_map e.toMulHom e.continuous.measurable e.surjective

private theorem rationalIdeleDifferentialExceptionalTailLocalUnit_mul
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (x y : RationalIdeleDifferentialExceptionalProduct S ×
      RationalIdeleDifferentialIntegralTail S)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    rationalIdeleDifferentialExceptionalTailLocalUnit S (x * y) v =
      rationalIdeleDifferentialExceptionalTailLocalUnit S x v *
        rationalIdeleDifferentialExceptionalTailLocalUnit S y v := by
  by_cases hv : v ∈ S
  · simp [rationalIdeleDifferentialExceptionalTailLocalUnit, hv]
  · simp [rationalIdeleDifferentialExceptionalTailLocalUnit, hv]

/-- The transported genuine-block multiplication is literal ambient
finite-idele multiplication on underlying points. -/
@[simp]
theorem rationalIdeleDifferentialGenuinePrincipalBlock_mul_val
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (x y : RationalIdeleDifferentialGenuinePrincipalBlock S) :
    (x * y).1 = x.1 * y.1 := by
  let e :=
    rationalIdeleDifferentialExceptionalTailGenuinePrincipalBlockContinuousMulEquiv S
  have hxy : x * y = e (e.symm x * e.symm y) := by
    simpa using (e.map_mul (e.symm x) (e.symm y)).symm
  rw [hxy]
  apply Units.ext
  ext v
  apply (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).injective
  change
    ((finiteAdelicUnitHeightOneComponentHom v
        (e (e.symm x * e.symm y)).1 :
      ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1]ˣ) :
        ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1]) =
      ((finiteAdelicUnitHeightOneComponentHom v (x.1 * y.1) :
        ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1]ˣ) :
          ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1])
  rw [show finiteAdelicUnitHeightOneComponentHom v
      (e (e.symm x * e.symm y)).1 =
        rationalIdeleDifferentialExceptionalTailLocalUnit S
          (e.symm x * e.symm y) v by
      exact exceptionalTailToGenuinePrincipalBlock_component S _ v]
  rw [rationalIdeleDifferentialExceptionalTailLocalUnit_mul]
  rw [← exceptionalTailToGenuinePrincipalBlock_component S (e.symm x) v,
    ← exceptionalTailToGenuinePrincipalBlock_component S (e.symm y) v]
  rw [show rationalIdeleDifferentialExceptionalTailToGenuinePrincipalBlock S
        (e.symm x) = x by exact e.apply_symm_apply x,
    show rationalIdeleDifferentialExceptionalTailToGenuinePrincipalBlock S
        (e.symm y) = y by exact e.apply_symm_apply y]
  exact congrArg Units.val
    ((finiteAdelicUnitHeightOneComponentHom v).map_mul x.1 y.1).symm

/-- Every rational finite idele belongs to its literal finite-support
principal block. -/
theorem exists_mem_rationalIdeleDifferentialGenuinePrincipalBlock
    (a : RationalFiniteAdeleˣ) :
    ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ),
      IsRationalIdeleDifferentialGenuinePrincipalBlock S a := by
  classical
  have hfinite := Filter.eventually_cofinite.mp
    (eventually_finiteAdelicUnitHeightOneComponent_mem_padicIntegralUnitsSubgroup a)
  refine ⟨hfinite.toFinset, fun v hv ↦ ?_⟩
  simpa using hv

/-- Left translation of an ambient block cylinder is dominated by the block
cylinder whose exceptional set also contains the translator. -/
private theorem
    rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure_map_mul_left_le
    (g : RationalFiniteAdeleˣ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hg : IsRationalIdeleDifferentialGenuinePrincipalBlock S g)
    (T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Measure.map (fun a ↦ g * a)
        (rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure T) ≤
      rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure (S ∪ T) := by
  let U := S ∪ T
  let i := rationalIdeleDifferentialGenuinePrincipalBlockTransition
    T U Finset.subset_union_right
  let gS : RationalIdeleDifferentialGenuinePrincipalBlock S := ⟨g, hg⟩
  let gU : RationalIdeleDifferentialGenuinePrincipalBlock U :=
    rationalIdeleDifferentialGenuinePrincipalBlockInclusion
      S U Finset.subset_union_left gS
  have hmapi : Measure.map i (rationalIdeleDifferentialGenuinePrincipalBlockMeasure T) ≤
      rationalIdeleDifferentialGenuinePrincipalBlockMeasure U := by
    rw [map_rationalIdeleDifferentialGenuinePrincipalBlockMeasure_transition T U Finset.subset_union_right]
    exact Measure.restrict_le_self
  unfold rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure
  apply Measure.map_map_le_of_transition
    (rationalIdeleDifferentialGenuinePrincipalBlockTransition_measurableEmbedding T U Finset.subset_union_right).measurable
    (continuous_rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion T).measurable
    (continuous_rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion U).measurable
    (measurable_const_mul g) (measurable_const_mul gU) ?_ hmapi
    (Measure.IsMulLeftInvariant.map_mul_left_eq_self gU)
  funext a
  change g * a.1 = (gU * i a).1
  rw [rationalIdeleDifferentialGenuinePrincipalBlock_mul_val]
  change g * a.1 = g * (i a).1
  rw [rationalIdeleDifferentialGenuinePrincipalBlockTransition_val]

/-- The directed differential finite-idele measure is globally left
invariant. -/
instance rationalFiniteIdeleDifferentialDirectedMeasure_isMulLeftInvariant :
    Measure.IsMulLeftInvariant rationalFiniteIdeleDifferentialDirectedMeasure := by
  unfold rationalFiniteIdeleDifferentialDirectedMeasure
  refine Measure.directedSup_isMulLeftInvariant _ _ fun g T => ?_
  obtain ⟨S, hg⟩ := exists_mem_rationalIdeleDifferentialGenuinePrincipalBlock g
  exact ⟨S ∪ T, rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure_map_mul_left_le g S hg T⟩

end RationalQuadraticSpaceMatrix
