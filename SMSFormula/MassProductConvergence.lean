import SMSFormula.FiniteOrthogonalGroupGoodPrimeEvenPositivity

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

/-- In every rank at least three, the odd/even Euler products
supply a strictly positive real Schulze--Pillot inverse-product limit. -/
theorem exists_pos_massLocalInverseProductTendsTo
    (L : PositiveDefiniteIntegralLattice n) (hn3 : 3 ≤ n) :
    ∃ P : ℝ, 0 < P ∧ massLocalInverseProductTendsTo L P := by
  classical
  let N := (massBadPrimeSet L).sup fun p => p.1
  have hB : massBadPrimeSet L ⊆ rationalPrimesUpTo N := by
    intro p hp
    rw [mem_rationalPrimesUpTo_iff]
    change p.1 ≤ (massBadPrimeSet L).sup (fun q => q.1)
    exact Finset.le_sup hp
  obtain ⟨r, hr | hr⟩ := Nat.even_or_odd' n
  · have hr1 : 1 < r := by omega
    let P := massPartialPrimeInverseProduct L N *
      ((Finset.Icc 1 (r - 1)).prod
          (fun j => goodPrimeEulerCoreZetaTailFactor N j) *
        goodPrimeEvenDirichletTailFactorOfCharacter L N r)
    refine ⟨P, ?_, ?_⟩
    · exact evenRankOrdinaryMassProductExpression_pos L N r hr1 hr
    · exact
        massLocalInverseProductTendsTo_of_goodPrimeEvenDirichletEulerProduct_one_lt
          L hB hr1 hr
  · have hr1 : 0 < r + 1 := by omega
    have hnOdd : n = 2 * (r + 1) - 1 := by omega
    let P := massPartialPrimeInverseProduct L N *
      (Finset.Icc 1 ((r + 1) - 1)).prod
        (fun j => goodPrimeEulerCoreZetaTailFactor N j)
    refine ⟨P, ?_, ?_⟩
    · exact oddRankOrdinaryMassProductExpression_pos L N (r + 1)
    · exact
        massLocalInverseProductTendsTo_of_goodPrimeOddZetaEulerProduct
          L hB hr1 hnOdd

end PositiveDefiniteIntegralLattice
