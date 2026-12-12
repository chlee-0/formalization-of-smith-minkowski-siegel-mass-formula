import SMSFormula.FiniteOrthogonalGroupIdentityOrderNonsquare

/-!
# Arbitrary-rank identity-form orthogonal-group orders

The square and nonsquare `-1` inductions are packaged here into clean
arbitrary-rank corollaries.  In odd dimension the order is independent of the
square class of `-1`.  In even dimension the square case is always split,
while the nonsquare case alternates with the parity of the half-rank.
-/

noncomputable section

namespace PositiveDefiniteIntegralLattice

/-- Every positive odd-dimensional identity orthogonal group has the standard
odd order expression, independently of whether `-1` is square. -/
theorem natCard_oddIdentityOrthogonalGroup_eq_closedExpression
    {K : Type*} [Field K] [Fintype K]
    (hchar : ringChar K ≠ 2) (hq : 2 ≤ Nat.card K)
    (s : ℕ) (hs : 0 < s) :
    Nat.card (finiteGramOrthogonalGroup
        (1 : Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) K)) =
      oddIdentityOrthogonalOrderExpression (Nat.card K) s := by
  by_cases hsq : ∃ t : K, t ^ 2 = -1
  · obtain ⟨t, ht⟩ := hsq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hs
    exact (natCard_identityOrthogonalGroups_eq_closedExpressions_of_neg_one_square
      hchar hq t ht m).2
  · have hneg : ∀ x : K, x ^ 2 ≠ -1 := by
      intro x hx
      exact hsq ⟨x, hx⟩
    obtain ⟨r, hr | hr⟩ := Nat.even_or_odd' s
    · subst s
      have hrpos : 0 < r := by omega
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_one.mpr hrpos
      simpa only [show 2 * (u + 1) = 2 * u + 2 by omega] using
        (natCard_identityOrthogonalGroups_eq_closedExpressions_of_neg_one_nonsquare
          hchar hq hneg u).2.2.2
    · subst s
      simpa only using
        (natCard_identityOrthogonalGroups_eq_closedExpressions_of_neg_one_nonsquare
          hchar hq hneg r).2.1

end PositiveDefiniteIntegralLattice
