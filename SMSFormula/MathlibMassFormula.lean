import SMSFormula.MathlibMassFormulaGeneral
import SMSFormula.Applications.Unimodular.GenusClassification
import SMSFormula.Applications.Unimodular.TypeITotalMass
import SMSFormula.Applications.Unimodular.TypeIITotalMass
import SMSFormula.StandardAxiomsGuard

/-!
# The main theorems for Mathlib quadratic forms

`SMSFormula.MathlibMassFormulaGeneral` restates the general mass theorems for
`Q : QuadraticForm ℤ (Fin n → ℤ)` with `Q.PosDef`; this module re-exports it and adds the genus
classification of unimodular forms and the total Type I and Type II masses, with the isometry
groups counted as `Q.IsometryEquiv Q`.  Importing this module gives the same declarations as
before the split.
-/

noncomputable section

open UnimodularMass

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

/-- An integral quadratic form all of whose values are even is classically integral. -/
theorem isClassicallyIntegral_of_forall_even {Q : QuadraticForm ℤ (Fin n → ℤ)}
    (h : ∀ x, Even (Q x)) : IsClassicallyIntegral Q := by
  intro i j
  have hp : QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1) =
      Q (Pi.single i 1 + Pi.single j 1) - Q (Pi.single i 1) - Q (Pi.single j 1) := rfl
  rw [hp]
  exact ((h _).sub (h _)).sub (h _)

theorem quadForm_ofQuadraticForm (Q : QuadraticForm ℤ (Fin n → ℤ)) (hQ : Q.PosDef)
    (hev : IsClassicallyIntegral Q) (x : Fin n → ℤ) :
    (ofQuadraticForm Q hQ hev).quadForm x = Q x := by
  rw [quadForm, quadraticForm_ofQuadraticForm]

/-- **Type I unimodular forms** (`det F = 1` and some odd value) are in the genus of the identity
form. -/
theorem isSameGenus_identity_of_quadraticForm (Q : QuadraticForm ℤ (Fin n → ℤ)) (hQ : Q.PosDef)
    (hev : IsClassicallyIntegral Q) (hdet : (halfPolarMatrix Q).det = 1)
    (hodd : ∃ x, Odd (Q x)) :
    (ofQuadraticForm Q hQ hev).IsSameGenus (identityLattice n) :=
  isSameGenus_identity_of_typeIUnimodular _ hdet
    (by obtain ⟨x, hx⟩ := hodd; exact ⟨x, by rw [quadForm_ofQuadraticForm]; exact hx⟩)

/-- **Type II unimodular forms** of rank `8k` (`det F = 1` and all values even) are in the genus of
the seed form `E₈ ⊕ ⋯ ⊕ E₈`. -/
theorem isSameGenus_typeIISeed_of_quadraticForm (k : ℕ) (hk : 0 < k)
    (Q : QuadraticForm ℤ (Fin (8 * k) → ℤ)) (hQ : Q.PosDef) (heven : ∀ x, Even (Q x))
    (hdet : (halfPolarMatrix Q).det = 1) :
    (ofQuadraticForm Q hQ (isClassicallyIntegral_of_forall_even heven)).IsSameGenus
      (typeIISeed k) :=
  isSameGenus_typeIISeed_of_typeIIUnimodular k hk _ hdet
    (fun x => by rw [quadForm_ofQuadraticForm]; exact heven x)

/-- The total Type I class mass with the isometry groups counted as Mathlib self-isometries. -/
theorem totalTypeIClassMass_eq_sum_isometryEquiv (n : ℕ) :
    totalTypeIClassMass n =
      ∑ C : UnimodularTypeIIsometryClass n,
        ((Nat.card ((typeIClassRepresentative C).quadraticForm.IsometryEquiv
          (typeIClassRepresentative C).quadraticForm) : ℚ)⁻¹) := by
  unfold totalTypeIClassMass
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← natCard_isometryGroup, Nat.card_eq_fintype_card]

/-- The total Type II class mass with the isometry groups counted as Mathlib self-isometries. -/
theorem totalTypeIIClassMass_eq_sum_isometryEquiv (n : ℕ) :
    totalTypeIIClassMass n =
      ∑ C : UnimodularTypeIIIsometryClass n,
        ((Nat.card ((typeIIClassRepresentative C).quadraticForm.IsometryEquiv
          (typeIIClassRepresentative C).quadraticForm) : ℚ)⁻¹) := by
  unfold totalTypeIIClassMass
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← natCard_isometryGroup, Nat.card_eq_fintype_card]

/-- **Total Type I mass** in every rank, as a sum over Mathlib isometry groups. -/
theorem sum_isometryEquiv_typeI_eq_typeIConstant (n : ℕ) :
    ∑ C : UnimodularTypeIIsometryClass n,
        ((Nat.card ((typeIClassRepresentative C).quadraticForm.IsometryEquiv
          (typeIClassRepresentative C).quadraticForm) : ℚ)⁻¹) = typeIConstant n := by
  rw [← totalTypeIClassMass_eq_sum_isometryEquiv]
  exact totalTypeIClassMass_eq_typeIConstant

/-- **Total Type II mass** in every rank, as a sum over Mathlib isometry groups. -/
theorem sum_isometryEquiv_typeII_eq_typeIIConstant (n : ℕ) :
    ∑ C : UnimodularTypeIIIsometryClass n,
        ((Nat.card ((typeIIClassRepresentative C).quadraticForm.IsometryEquiv
          (typeIIClassRepresentative C).quadraticForm) : ℚ)⁻¹) = typeIIConstant n := by
  rw [← totalTypeIIClassMass_eq_sum_isometryEquiv]
  exact totalTypeIIClassMass_eq_typeIIConstant n

end PositiveDefiniteIntegralLattice

#assert_standard_axioms PositiveDefiniteIntegralLattice.isSameGenus_identity_of_quadraticForm
#assert_standard_axioms PositiveDefiniteIntegralLattice.isSameGenus_typeIISeed_of_quadraticForm
#assert_standard_axioms PositiveDefiniteIntegralLattice.sum_isometryEquiv_typeI_eq_typeIConstant
#assert_standard_axioms PositiveDefiniteIntegralLattice.sum_isometryEquiv_typeII_eq_typeIIConstant
