import SMSFormula.RationalAdeleDilatedFactorTubeLimit

/-!
# The tube limit of the dilated lattice indicator

* `tendsto_finiteTubeMass_dilatedIntegral_of_int`: for `k ≠ 0` and an integer `m ≠ 0`, the `j!`-tube
  masses of `x ↦ 1_Ẑ(x/k)` at `k² m` converge to `k²/kⁿ⁺¹ · ∏'_p δ_p(m)` (dilation law along the cofinal
  widths `k² j!` plus width independence);
* `tendsto_finiteTubeMass_dilatedIntegral_of_not_int`: if `k² b` is an integer but `b` is not, they
  converge to `0` (a fiber point of the class would give an integral vector of norm `b`).
Nothing is chosen.
-/

noncomputable section

open MeasureTheory Filter Topology RationalQuadraticSpaceMatrix
open scoped ENNReal Matrix

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

/-- The dilated lattice indicator `x ↦ 1_Ẑ(x/k)`. -/
def dilatedIntegralIndicator (n k : ℕ) (x : Fin n → RationalFiniteAdele) : ℂ :=
  rationalFiniteAdeleVectorIntegralIndicator (rationalFiniteAdeleCoordinateScale ((k : ℚ))⁻¹ x)

theorem isStandardCarried_integralIndicator_one :
    IsStandardCarried 1 (rationalFiniteAdeleVectorIntegralIndicator (n := n)) := by
  have h := isStandardCarried_residueRestrictedIndicator (n := n) 1 Set.univ
  rwa [residueRestrictedIndicator_univ] at h

theorem isStandardPeriodic_integralIndicator_one :
    IsStandardPeriodic 1 (rationalFiniteAdeleVectorIntegralIndicator (n := n)) := by
  have h := isStandardPeriodic_residueRestrictedIndicator (n := n) 1 Set.univ
  rwa [residueRestrictedIndicator_univ] at h

/-- The dilated lattice tube at an integer: `T_{j!}(1_Ẑ(·/k))(k² m) → k²/kⁿ⁺¹ · ∏'_p δ_p(m)`. -/
theorem tendsto_finiteTubeMass_dilatedIntegral_of_int (L : PositiveDefiniteIntegralLattice (n + 1)) (hn : 3 ≤ n)
    {k : ℕ} (hk : k ≠ 0) {m : ℤ} (hm : m ≠ 0) :
    Tendsto (fun j ↦ L.finiteTubeMass (dilatedIntegralIndicator (n + 1) k) (Nat.factorial j)
        ((k : ℤ) ^ 2 * m)) atTop
      (𝓝 ((k : ℂ) ^ 2 / (k : ℂ) ^ (n + 1) * ((∏' p : Nat.Primes, L.localResidueDensity m p : ℝ) : ℂ))) := by
  exact L.tendsto_finiteTubeMass_comp_scale_of_tendsto hn one_ne_zero
    isStandardCarried_integralIndicator_one isStandardPeriodic_integralIndicator_one hk hm
    (L.tendsto_factorial_mul_congruenceIntegral_tprod_localResidueDensity hn hm)

/-- The dilated lattice tube at a non-integral shell vanishes: if `k² b = M` is an integer but `b`
is not, the `j!`-tube masses of `1_Ẑ(·/k)` at `M` converge to `0`. -/
theorem tendsto_finiteTubeMass_dilatedIntegral_of_not_int (L : PositiveDefiniteIntegralLattice (n + 1))
    (hn : 3 ≤ n) {k : ℕ} (hk : k ≠ 0) {M : ℤ} (hM : M ≠ 0) {b : ℚ}
    (hb : ((k : ℚ)) ^ 2 * b = M) (hbint : b ∉ (algebraMap ℤ ℚ).range) :
    Tendsto (fun j ↦ L.finiteTubeMass (dilatedIntegralIndicator (n + 1) k) (Nat.factorial j) M)
      atTop (𝓝 0) := by
  exact L.tendsto_finiteTubeMass_comp_scale_of_not_int hn one_ne_zero
    isStandardCarried_integralIndicator_one isStandardPeriodic_integralIndicator_one hk hM hb hbint

end PositiveDefiniteIntegralLattice
