import Mathlib.Data.ENNReal.Inv

/-!
# Clearing finite positive denominators in `ENNReal`

These identities express the denominator cancellation shared by the
odd-prime and dyadic local-density calculations.
-/

open scoped ENNReal

namespace ENNReal

/-- Clearing a finite positive product of denominators leaves one factor on the right. -/
theorem mul_inv_prod_mul_eq_inv_mul_iff
    {a b c p v : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (hv0 : v ≠ 0) (hvtop : v ≠ ⊤) :
    (a * (p * v)⁻¹) * b = p⁻¹ * c ↔ a * b = v * c := by
  calc
    _ ↔ ((a * (p * v)⁻¹) * b) * (p * v) = (p⁻¹ * c) * (p * v) :=
      (ENNReal.mul_left_inj (mul_ne_zero hp0 hv0) (ENNReal.mul_ne_top hptop hvtop)).symm
    _ ↔ _ := by
      rw [show (a * (p * v)⁻¹ * b) * (p * v) = a * b * ((p * v)⁻¹ * (p * v)) by ac_rfl,
        show (p⁻¹ * c) * (p * v) = (p⁻¹ * p) * (v * c) by ac_rfl,
        ENNReal.inv_mul_cancel (mul_ne_zero hp0 hv0) (ENNReal.mul_ne_top hptop hvtop),
        ENNReal.inv_mul_cancel hp0 hptop, mul_one, one_mul]

/-- Clearing two finite positive denominators multiplies the right side by their product. -/
theorem mul_inv_mul_inv_eq_iff
    {a b c d x : ℝ≥0∞}
    (hb0 : b ≠ 0) (hbtop : b ≠ ⊤) (hd0 : d ≠ 0) (hdtop : d ≠ ⊤) :
    a * b⁻¹ * c * d⁻¹ = x ↔ a * c = x * (b * d) := by
  calc
    _ ↔ (a * b⁻¹ * c * d⁻¹) * (b * d) = x * (b * d) :=
      (ENNReal.mul_left_inj (mul_ne_zero hb0 hd0) (ENNReal.mul_ne_top hbtop hdtop)).symm
    _ ↔ _ := by
      rw [show (a * b⁻¹ * c * d⁻¹) * (b * d) = (a * c) * (b⁻¹ * b) * (d⁻¹ * d) by ac_rfl,
        ENNReal.inv_mul_cancel hb0 hbtop, ENNReal.inv_mul_cancel hd0 hdtop, mul_one, mul_one]

open scoped NNReal in
/-- Clear the positive powers of two in the dyadic residue identity.
The exponent increment accounts for the factor on the right. -/
theorem dyadic_residue_cardinality_iff (k v d s N O Q : ℕ) :
    ((↑(((2 : ℝ≥0)⁻¹) ^ d) : ℝ≥0∞) *
      ((N : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ ((k + v) * d))⁻¹)) * (O : ℝ≥0∞) =
        (2 : ℝ≥0∞) ^ (s * d) * ((2 : ℝ≥0∞) ^ (k * d))⁻¹ * (Q : ℝ≥0∞) ↔
      N * O = 2 ^ ((v + 1 + s) * d) * Q := by
  let P : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (k * d)
  let V : ℝ≥0∞ := (2 : ℝ≥0∞) ^ ((v + 1) * d)
  have hpow (a : ℕ) : (2 : ℝ≥0∞) ^ a ≠ 0 :=
    pow_ne_zero _ (by simp)
  have hfinite (a : ℕ) : (2 : ℝ≥0∞) ^ a ≠ ⊤ :=
    ENNReal.pow_ne_top (by simp)
  have hcoe : (↑(((2 : ℝ≥0)⁻¹) ^ d) : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ d)⁻¹ := by
    rw [inv_pow, ENNReal.coe_inv (pow_ne_zero _ (by simp)), ENNReal.coe_pow, ENNReal.coe_two]
  have hcombine : (2 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ ((k + v) * d) = P * V := by
    dsimp [P, V]
    rw [← pow_add, ← pow_add, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    congr 1
    omega
  have hleft :
      ((↑(((2 : ℝ≥0)⁻¹) ^ d) : ℝ≥0∞) *
        ((N : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ ((k + v) * d))⁻¹)) * (O : ℝ≥0∞) =
        ((N : ℝ≥0∞) * (P * V)⁻¹) * (O : ℝ≥0∞) := by
    rw [hcoe, ← hcombine,
      ENNReal.mul_inv (Or.inl (hpow d)) (Or.inl (hfinite d))]
    ac_rfl
  change _ = (2 : ℝ≥0∞) ^ (s * d) * P⁻¹ * (Q : ℝ≥0∞) ↔ _
  rw [hleft, show (2 : ℝ≥0∞) ^ (s * d) * P⁻¹ * (Q : ℝ≥0∞) =
    P⁻¹ * ((2 : ℝ≥0∞) ^ (s * d) * (Q : ℝ≥0∞)) by ac_rfl,
    mul_inv_prod_mul_eq_inv_mul_iff (hpow (k * d)) (hfinite (k * d))
      (hpow ((v + 1) * d)) (hfinite ((v + 1) * d)),
    ← mul_assoc]
  rw [← pow_add, ← Nat.add_mul]
  norm_cast

/-- A finite nonzero factor that both sides contain, up to reassociation,
cancels from an equality. -/
theorem eq_iff_of_eq_mul_of_eq_mul
    {c x y x' y' : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (hx : x = c * x') (hy : y = c * y') :
    x = y ↔ x' = y' := by
  rw [hx, hy, ENNReal.mul_right_inj hc0 hctop]

end ENNReal
