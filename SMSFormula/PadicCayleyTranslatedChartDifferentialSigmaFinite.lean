import SMSFormula.PadicCayleyTranslatedChartDifferentialRegularity
import SMSFormula.PadicCayleyTranslatedChartRecovery
import SMSFormula.MeasureOpenCover

/-!
# Local finiteness and sigma-finiteness of the corrected p-adic differential

At every point of the p-adic special-orthogonal group, use the translated
Cayley chart centered at that same point.  A finite-measure open neighborhood
in the exact target subtype maps through its open embedding to an open group
neighborhood.  Arbitrary chart recovery identifies the glued differential
measure there with the corrected target differential measure.

This proves local finiteness of the glued measure without extending one chart
measure by zero across its boundary.  Second countability of the topology
then yields sigma-finiteness.
-/

noncomputable section

open MeasureTheory
open TopologicalSpace
open Topology
open scoped Matrix Matrix.Norms.Operator Topology NNReal ENNReal

namespace PositiveDefiniteIntegralLattice

open Matrix

variable (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ)

local instance padicCayleyDifferentialSigmaFiniteGroupMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℚ_[p]))) :=
  borel _

local instance padicCayleyDifferentialSigmaFiniteGroupBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℚ_[p]))) :=
  ⟨rfl⟩

/-- The corrected p-adic differential measure glued from translated Cayley
charts is locally finite. -/
theorem padicCayleySpecialOrthogonalDifferentialMeasure_isLocallyFinite
    (F : Matrix (Fin n) (Fin n) ℚ) (hFsymm : F.IsSymm)
    (hF : F.det ≠ 0) :
    IsLocallyFiniteMeasure
      (padicCayleySpecialOrthogonalDifferentialMeasure p n F hF) := by
  refine isLocallyFiniteMeasure_of_comap_open_cover _
    (padicCayleySpecialOrthogonalTranslatedTarget F p)
    (isOpen_padicCayleySpecialOrthogonalTranslatedTarget F p)
    (self_mem_padicCayleySpecialOrthogonalTranslatedTarget F p) ?_
  intro x
  rw [comap_padicCayleySpecialOrthogonalDifferentialMeasure_translatedTarget p n F hFsymm hF x]
  exact padicCayleySpecialOrthogonalTranslatedTargetDifferentialMeasure_isLocallyFinite
    p n F hF x

/-- The corrected p-adic differential measure glued from translated Cayley
charts is sigma-finite. -/
theorem padicCayleySpecialOrthogonalDifferentialMeasure_sigmaFinite
    (F : Matrix (Fin n) (Fin n) ℚ) (hFsymm : F.IsSymm)
    (hF : F.det ≠ 0) :
    SigmaFinite
      (padicCayleySpecialOrthogonalDifferentialMeasure p n F hF) := by
  letI : SecondCountableTopology
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℚ_[p]))) :=
    padicCayleySpecialOrthogonalGroup_secondCountable F p
  letI : IsLocallyFiniteMeasure
      (padicCayleySpecialOrthogonalDifferentialMeasure p n F hF) :=
    padicCayleySpecialOrthogonalDifferentialMeasure_isLocallyFinite
      p n F hFsymm hF
  infer_instance

end PositiveDefiniteIntegralLattice
