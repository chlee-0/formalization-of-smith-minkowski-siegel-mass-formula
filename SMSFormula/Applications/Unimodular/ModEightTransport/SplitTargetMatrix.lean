import SMSFormula.Applications.Unimodular.ModEightTransport.FiniteCertificates

/-!
# Split hyperbolic target matrix for the Type II mod-eight route

This module holds the finite part of the split-target layer: the concrete split
hyperbolic target `hyperbolicSplitTarget k` over `ZMod 8` and the certificate from
the stored E8-power seed to it.  It does not import the mass formula; the native
count and mass comparisons stay in `ModEightTransport.SplitTarget`.
-/

noncomputable section
open Matrix PositiveDefiniteIntegralLattice

namespace TypeIIModEightCertificates

/-- Reflexive finite Gram-congruence certificate. -/
def reflCertificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) : GramCongruenceCertificate A A where
  changeMatrix := 1
  inverseMatrix := 1
  congruence := by simp
  mul_inverse := by simp
  inverse_mul := by simp

/-- The repository block-sum matrix over `ZMod 8` is the generic finite-certificate
block sum reindexed to the stored `Fin (m+n)` coordinates. -/
theorem blockSumMatrix_eq_reindex_sumBlock {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    PositiveDefiniteIntegralLattice.blockSumMatrix A B =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (sumBlockMatrix A B) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [PositiveDefiniteIntegralLattice.blockSumMatrix, sumBlockMatrix]

/-- The split hyperbolic target in rank `8*k`, grouped as one `H^4` block per E8 block. -/
def hyperbolicSplitTarget : (k : ℕ) → Matrix (Fin (8 * k)) (Fin (8 * k)) R
  | 0 => 1
  | k + 1 =>
      Matrix.reindex (finCongr (by omega : 8 * k + 8 = 8 * (k + 1)))
        (finCongr (by omega : 8 * k + 8 = 8 * (k + 1)))
        (PositiveDefiniteIntegralLattice.blockSumMatrix (hyperbolicSplitTarget k) H4)

/-- The stored E8-power Type II seed has the split hyperbolic mod-eight normal form. -/
def typeIISeedSplitCertificate : (k : ℕ) →
    GramCongruenceCertificate
      ((PositiveDefiniteIntegralLattice.typeIISeed k).pairingMatrix.map (Int.cast : ℤ → R))
      (hyperbolicSplitTarget k)
  | 0 => by
      simpa [PositiveDefiniteIntegralLattice.typeIISeed, hyperbolicSplitTarget] using
        (reflCertificate (1 : Matrix (Fin 0) (Fin 0) R))
  | k + 1 => by
      let h : 8 * k + 8 = 8 * (k + 1) := by omega
      let Cfin : GramCongruenceCertificate
          (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (sumBlockMatrix (((PositiveDefiniteIntegralLattice.typeIISeed k).pairingMatrix).map (Int.cast : ℤ → R))
              (PositiveDefiniteIntegralLattice.e8CartanMatrix.map (Int.cast : ℤ → R))))
          (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (sumBlockMatrix (hyperbolicSplitTarget k) H4)) :=
        finBlockCertificate (typeIISeedSplitCertificate k) e8ToH4Certificate
      have hs :
          (PositiveDefiniteIntegralLattice.blockSumMatrix (PositiveDefiniteIntegralLattice.typeIISeed k).pairingMatrix
              PositiveDefiniteIntegralLattice.e8CartanMatrix).map (Int.cast : ℤ → R) =
            Matrix.reindex finSumFinEquiv finSumFinEquiv
              (sumBlockMatrix (((PositiveDefiniteIntegralLattice.typeIISeed k).pairingMatrix).map (Int.cast : ℤ → R))
                (PositiveDefiniteIntegralLattice.e8CartanMatrix.map (Int.cast : ℤ → R))) :=
        blockSumMatrix_map_zmodEight (PositiveDefiniteIntegralLattice.typeIISeed k).pairingMatrix
          PositiveDefiniteIntegralLattice.e8CartanMatrix
      have ht :
          PositiveDefiniteIntegralLattice.blockSumMatrix (hyperbolicSplitTarget k) H4 =
            Matrix.reindex finSumFinEquiv finSumFinEquiv
              (sumBlockMatrix (hyperbolicSplitTarget k) H4) :=
        blockSumMatrix_eq_reindex_sumBlock (hyperbolicSplitTarget k) H4
      let C0 : GramCongruenceCertificate
          ((PositiveDefiniteIntegralLattice.blockSumMatrix (PositiveDefiniteIntegralLattice.typeIISeed k).pairingMatrix
              PositiveDefiniteIntegralLattice.e8CartanMatrix).map (Int.cast : ℤ → R))
          (PositiveDefiniteIntegralLattice.blockSumMatrix (hyperbolicSplitTarget k) H4) := by
        rw [hs, ht]
        exact Cfin
      let C := reindexCertificate (finCongr h) C0
      simpa [PositiveDefiniteIntegralLattice.typeIISeed, hyperbolicSplitTarget, PositiveDefiniteIntegralLattice.blockSumLattice_pairingMatrix,
        PositiveDefiniteIntegralLattice.reindexLattice_pairingMatrix, PositiveDefiniteIntegralLattice.e8Lattice_pairingMatrix] using C

end TypeIIModEightCertificates

#assert_standard_axioms TypeIIModEightCertificates.reflCertificate
#assert_standard_axioms TypeIIModEightCertificates.blockSumMatrix_eq_reindex_sumBlock
#assert_standard_axioms TypeIIModEightCertificates.hyperbolicSplitTarget
#assert_standard_axioms TypeIIModEightCertificates.typeIISeedSplitCertificate
