import SMSFormula.RationalCliffordSpinCandidateLatticeRawOnoTamagawaData

/-! # Rank-three and rank-four Spin Tamagawa propositions -/

noncomputable section

namespace PositiveDefiniteIntegralLattice

/-- The rank-three Spin base case: `τ(Spin) = 1` for the exact raw datum of every rank-three
lattice. -/
def RankThreeSpinTamagawaOne : Prop :=
  ∀ (L : PositiveDefiniteIntegralLattice 3) (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    (P : ℝ) (hP : 0 < P) (hconv : massLocalInverseProductTendsTo L P),
    (cliffordSpinCandidateRawOnoTamagawaDataOfLattice L le_rfl inst hP hconv).spinTamagawaNumberENNReal
      = 1

/-- The rank-four Spin base case: `τ(Spin) = 1` for the exact raw datum of every rank-four lattice. -/
def RankFourSpinTamagawaOne : Prop :=
  ∀ (L : PositiveDefiniteIntegralLattice 4) (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    (P : ℝ) (hP : 0 < P) (hconv : massLocalInverseProductTendsTo L P),
    (cliffordSpinCandidateRawOnoTamagawaDataOfLattice L (by omega) inst hP hconv).spinTamagawaNumberENNReal
      = 1

end PositiveDefiniteIntegralLattice

end
