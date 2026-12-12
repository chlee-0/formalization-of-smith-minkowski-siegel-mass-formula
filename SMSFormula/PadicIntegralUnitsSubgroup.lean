import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! # The compact-open subgroup of p-adic integral units -/

noncomputable section

open Set

namespace RationalQuadraticSpaceMatrix

/-- P-adic units whose value and inverse value both lie in the p-adic
integer ring. -/
def padicIntegralUnitsSubgroup (p : ℕ) [Fact p.Prime] : Subgroup ℚ_[p]ˣ :=
  (PadicInt.subring p).toSubmonoid.units

@[simp]
theorem mem_padicIntegralUnitsSubgroup_iff
    (p : ℕ) [Fact p.Prime] (u : ℚ_[p]ˣ) :
    u ∈ padicIntegralUnitsSubgroup p ↔
      (u : ℚ_[p]) ∈ PadicInt.subring p ∧
        ((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ∈ PadicInt.subring p :=
  Iff.rfl

theorem isOpen_padicIntegralUnitsSubgroup
    (p : ℕ) [Fact p.Prime] :
    IsOpen (padicIntegralUnitsSubgroup p : Set ℚ_[p]ˣ) := by
  have hopen : IsOpen (PadicInt.subring p : Set ℚ_[p]) := by
    change IsOpen {x : ℚ_[p] | ‖x‖ ≤ 1}
    simpa [Metric.closedBall, dist_zero_right] using
      (IsUltrametricDist.isOpen_closedBall (x := (0 : ℚ_[p]))
        (r := 1) one_ne_zero)
  exact (hopen.preimage Units.continuous_val).inter
    (hopen.preimage Units.continuous_coe_inv)

theorem isCompact_padicIntegralUnitsSubgroup
    (p : ℕ) [Fact p.Prime] :
    IsCompact (padicIntegralUnitsSubgroup p : Set ℚ_[p]ˣ) := by
  have hp : IsCompact (PadicInt.subring p : Set ℚ_[p]) := by
    simpa only [isCompact_iff_compactSpace] using PadicInt.compactSpace p
  exact Submonoid.units_isCompact hp

end RationalQuadraticSpaceMatrix
