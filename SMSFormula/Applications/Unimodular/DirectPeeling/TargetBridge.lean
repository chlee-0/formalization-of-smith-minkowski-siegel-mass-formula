import SMSFormula.Applications.Unimodular.DirectPeeling.TargetCertificate
import SMSFormula.Applications.Unimodular.ModEightTransport.SplitTarget

/-!
# Direct Type II hyperbolic peeling: mass endpoints

The finite certificates to `hyperbolicSplitTarget k` are built in
`DirectPeeling.TargetCertificate`, which does not import the mass formula.  This
module applies them to the dyadic local-factor and ordinary-genus-mass comparisons
with the checked Type II seed.
-/

noncomputable section

namespace TypeIIDirectPeeling
open TypeIIModEightCertificates

/-- A certificate to the canonical reindexed flat target is enough for the dyadic
local-factor comparison with the checked Type II seed. -/
theorem localFactor_eq_typeIISeed_of_flatAllHTarget_certificate (k : ℕ)
    (L : PositiveDefiniteIntegralLattice (8 * k)) (hL : L.IsUnimodular)
    (C : GramCongruenceCertificate (L.pairingMatrix.map (Int.cast : ℤ → ZMod 8))
      (Matrix.reindex (finCongr (by omega : 2 * (4 * k) = 8 * k))
        (finCongr (by omega : 2 * (4 * k) = 8 * k)) (flatAllHTarget (4 * k)))) :
    L.massLocalFactor 2 =
      (PositiveDefiniteIntegralLattice.typeIISeed k).massLocalFactor 2 :=
  TypeIIModEightNativeTransport.localFactor_eq_typeIISeed_of_split_certificate k L hL
    (splitCertificate_of_flatAllHTarget_certificate k C)

/-- A positive-rank certificate to the canonical reindexed flat target gives the
Type II Bernoulli ordinary genus mass formula via the split-target bridge. -/
theorem ordinaryGenusMass_eq_typeIIConstant_of_flatAllHTarget_certificate (k : ℕ) (hk : 0 < k)
    (L : PositiveDefiniteIntegralLattice (8 * k)) (hL : L.IsUnimodular)
    (C : GramCongruenceCertificate (L.pairingMatrix.map (Int.cast : ℤ → ZMod 8))
      (Matrix.reindex (finCongr (by omega : 2 * (4 * k) = 8 * k))
        (finCongr (by omega : 2 * (4 * k) = 8 * k)) (flatAllHTarget (4 * k)))) :
    L.ordinaryGenusMass = UnimodularMass.typeIIConstant (8 * k) :=
  TypeIIModEightNativeTransport.ordinaryGenusMass_eq_typeIIConstant_of_split_certificate
    k hk L hL (splitCertificate_of_flatAllHTarget_certificate k C)

/-- The direct-H finite normal form compares the dyadic local factor of every
Type II classically unimodular lattice in rank `8*k` with the checked seed. -/
theorem localFactor_eq_typeIISeed_of_typeIIUnimodular_directH (k : ℕ) (hk : 0 < k)
    (L : PositiveDefiniteIntegralLattice (8 * k)) (hL : L.IsUnimodular) (hII : L.HasEvenNorms) :
    L.massLocalFactor 2 =
      (PositiveDefiniteIntegralLattice.typeIISeed k).massLocalFactor 2 :=
  TypeIIModEightNativeTransport.localFactor_eq_typeIISeed_of_split_certificate k L hL
    (typeIIUnimodularRecursiveSplitCertificate k hk L hL hII)

/-- The direct-H finite normal form gives the Type II Bernoulli ordinary-mass
endpoint for every Type II classically unimodular lattice in positive rank `8*k`. -/
theorem ordinaryGenusMass_eq_typeIIConstant_of_typeIIUnimodular_directH
    (k : ℕ) (hk : 0 < k) (L : PositiveDefiniteIntegralLattice (8 * k))
    (hL : L.IsUnimodular) (hII : L.HasEvenNorms) :
    L.ordinaryGenusMass = UnimodularMass.typeIIConstant (8 * k) :=
  TypeIIModEightNativeTransport.ordinaryGenusMass_eq_typeIIConstant_of_split_certificate k hk L hL
    (typeIIUnimodularRecursiveSplitCertificate k hk L hL hII)

/-- The recursive direct-H split certificate feeds directly into the dyadic local-factor
comparison with the checked Type II seed. -/
theorem localFactor_eq_typeIISeed_of_recursiveAllHSplitCertificate (k : ℕ) (hk : 0 < k)
    (L : PositiveDefiniteIntegralLattice (8 * k)) (hL : L.IsUnimodular)
    (hsymm : (L.pairingMatrix.map (Int.cast : ℤ → ZMod 8)).IsSymm)
    (hdiag : ∀ i, Even8 ((L.pairingMatrix.map (Int.cast : ℤ → ZMod 8)) i i))
    (hdet : (L.pairingMatrix.map (Int.cast : ℤ → ZMod 8)).det = (-1 : R) ^ (4 * k)) :
    L.massLocalFactor 2 =
      (PositiveDefiniteIntegralLattice.typeIISeed k).massLocalFactor 2 :=
  TypeIIModEightNativeTransport.localFactor_eq_typeIISeed_of_split_certificate k L hL
    (recursiveAllHSplitCertificate k hk (L.pairingMatrix.map (Int.cast : ℤ → ZMod 8)) hsymm hdiag hdet)

/-- The recursive direct-H split certificate gives the Type II Bernoulli ordinary
mass endpoint whenever the finite matrix hypotheses have been supplied. -/
theorem ordinaryGenusMass_eq_typeIIConstant_of_recursiveAllHSplitCertificate (k : ℕ) (hk : 0 < k)
    (L : PositiveDefiniteIntegralLattice (8 * k)) (hL : L.IsUnimodular)
    (hsymm : (L.pairingMatrix.map (Int.cast : ℤ → ZMod 8)).IsSymm)
    (hdiag : ∀ i, Even8 ((L.pairingMatrix.map (Int.cast : ℤ → ZMod 8)) i i))
    (hdet : (L.pairingMatrix.map (Int.cast : ℤ → ZMod 8)).det = (-1 : R) ^ (4 * k)) :
    L.ordinaryGenusMass = UnimodularMass.typeIIConstant (8 * k) :=
  TypeIIModEightNativeTransport.ordinaryGenusMass_eq_typeIIConstant_of_split_certificate k hk L hL
    (recursiveAllHSplitCertificate k hk (L.pairingMatrix.map (Int.cast : ℤ → ZMod 8)) hsymm hdiag hdet)


#assert_standard_axioms localFactor_eq_typeIISeed_of_typeIIUnimodular_directH
#assert_standard_axioms ordinaryGenusMass_eq_typeIIConstant_of_typeIIUnimodular_directH
#assert_standard_axioms localFactor_eq_typeIISeed_of_recursiveAllHSplitCertificate
#assert_standard_axioms ordinaryGenusMass_eq_typeIIConstant_of_recursiveAllHSplitCertificate
#assert_standard_axioms localFactor_eq_typeIISeed_of_flatAllHTarget_certificate
#assert_standard_axioms ordinaryGenusMass_eq_typeIIConstant_of_flatAllHTarget_certificate

end TypeIIDirectPeeling
