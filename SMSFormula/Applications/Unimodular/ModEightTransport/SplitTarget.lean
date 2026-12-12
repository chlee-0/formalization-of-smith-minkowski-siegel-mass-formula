import SMSFormula.Applications.Unimodular.ModEightTransport.SplitTargetMatrix
import SMSFormula.Applications.Unimodular.ModEightTransport.NativeTransport
import SMSFormula.Applications.Unimodular.E8PowerSeedMass

/-!
# Split hyperbolic targets for the Type II mod-eight transport route

The concrete common split target of the normal-form route and the seed
certificate to it are in `ModEightTransport.SplitTargetMatrix`.  This module does
not classify arbitrary Type II forms; it proves that once a lattice has a packaged
mod-eight certificate to this target, the existing native-count adapter compares it
with the repository seed in the same rank.
-/

noncomputable section
open Matrix PositiveDefiniteIntegralLattice

namespace TypeIIModEightNativeTransport

/-- A certificate from a rank-`8*k` lattice to the split target compares its
native dyadic count with the checked Type II seed in the same rank. -/
theorem native_count_eq_typeIISeed_of_split_certificate (k : ℕ)
    (L : PositiveDefiniteIntegralLattice (8 * k)) (hL : L.IsUnimodular)
    (C : TypeIIModEightCertificates.GramCongruenceCertificate
      (L.pairingMatrix.map (Int.cast : ℤ → ZMod 8))
      (TypeIIModEightCertificates.hyperbolicSplitTarget k)) :
    associatedBilinearDualQuotientCount L 2 3 =
      associatedBilinearDualQuotientCount (PositiveDefiniteIntegralLattice.typeIISeed k) 2 3 :=
  native_count_eq_of_common_target_certificate L (PositiveDefiniteIntegralLattice.typeIISeed k) hL
    (PositiveDefiniteIntegralLattice.typeIISeed_isUnimodular k) C
    (TypeIIModEightCertificates.typeIISeedSplitCertificate k)

/-- The same split certificate compares dyadic local factors with the checked Type II seed. -/
theorem localFactor_eq_typeIISeed_of_split_certificate (k : ℕ)
    (L : PositiveDefiniteIntegralLattice (8 * k)) (hL : L.IsUnimodular)
    (C : TypeIIModEightCertificates.GramCongruenceCertificate
      (L.pairingMatrix.map (Int.cast : ℤ → ZMod 8))
      (TypeIIModEightCertificates.hyperbolicSplitTarget k)) :
    L.massLocalFactor 2 =
      (PositiveDefiniteIntegralLattice.typeIISeed k).massLocalFactor 2 :=
  localFactor_eq_of_common_target_certificate L (PositiveDefiniteIntegralLattice.typeIISeed k) hL
    (PositiveDefiniteIntegralLattice.typeIISeed_isUnimodular k) C
    (TypeIIModEightCertificates.typeIISeedSplitCertificate k)

/-- A split-target certificate in positive rank transports the ordinary genus
mass to the checked E8-power seed in the same rank. -/
theorem ordinaryGenusMass_eq_typeIISeed_of_split_certificate (k : ℕ) (hk : 0 < k)
    (L : PositiveDefiniteIntegralLattice (8 * k)) (hL : L.IsUnimodular)
    (C : TypeIIModEightCertificates.GramCongruenceCertificate
      (L.pairingMatrix.map (Int.cast : ℤ → ZMod 8))
      (TypeIIModEightCertificates.hyperbolicSplitTarget k)) :
    L.ordinaryGenusMass = (PositiveDefiniteIntegralLattice.typeIISeed k).ordinaryGenusMass := by
  have hm : 1 < 4 * k := by nlinarith
  have heven : Even (4 * k) := ⟨2 * k, by omega⟩
  exact mass_eq_of_common_target_certificate_evenHalf_of_rank_eq
    (n := 8 * k) (m := 4 * k) (by omega) hm heven L (PositiveDefiniteIntegralLattice.typeIISeed k) hL
    (PositiveDefiniteIntegralLattice.typeIISeed_isUnimodular k) C
    (TypeIIModEightCertificates.typeIISeedSplitCertificate k)

/-- A split-target certificate in positive rank gives the Type II Bernoulli
ordinary genus mass formula by comparison with the E8-power seed. -/
theorem ordinaryGenusMass_eq_typeIIConstant_of_split_certificate (k : ℕ) (hk : 0 < k)
    (L : PositiveDefiniteIntegralLattice (8 * k)) (hL : L.IsUnimodular)
    (C : TypeIIModEightCertificates.GramCongruenceCertificate
      (L.pairingMatrix.map (Int.cast : ℤ → ZMod 8))
      (TypeIIModEightCertificates.hyperbolicSplitTarget k)) :
    L.ordinaryGenusMass = UnimodularMass.typeIIConstant (8 * k) := by
  rw [ordinaryGenusMass_eq_typeIISeed_of_split_certificate k hk L hL C,
    PositiveDefiniteIntegralLattice.typeIISeed_ordinaryGenusMass_eq_typeIIConstant_of_pos k hk]

end TypeIIModEightNativeTransport

#assert_standard_axioms TypeIIModEightNativeTransport.native_count_eq_typeIISeed_of_split_certificate
#assert_standard_axioms TypeIIModEightNativeTransport.localFactor_eq_typeIISeed_of_split_certificate
#assert_standard_axioms TypeIIModEightNativeTransport.ordinaryGenusMass_eq_typeIISeed_of_split_certificate
#assert_standard_axioms TypeIIModEightNativeTransport.ordinaryGenusMass_eq_typeIIConstant_of_split_certificate
