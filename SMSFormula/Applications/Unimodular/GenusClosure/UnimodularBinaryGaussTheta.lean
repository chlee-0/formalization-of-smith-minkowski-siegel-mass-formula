-- Keeps the moved statements' elaborated types: the sum over `ℂ` in
-- `binaryMatrixGauss_integral` takes its `AddCommMonoid ℂ` through `CommCStarAlgebra ℂ`,
-- as in its former owner `UnimodularBinaryGauss`.
import Mathlib.Analysis.CStarAlgebra.Classes
import SMSFormula.Applications.Unimodular.GenusClosure.BinaryGauss
import SMSFormula.Applications.Unimodular.Seeds
import SMSFormula.Applications.Unimodular.TypeIIObstruction
import SMSFormula.RationalAdeleVectorPeriodicGaussianAbel

/-!
# The unimodular binary Gauss sum by complex Gaussian theta inversion

For a positive-definite integral lattice with Gram matrix `A` of determinant `1`, write
`Q(x) = xᵀ A x` and `G(A) = ∑_{y mod 2} i^{Q(y)}`.  This file proves
`G(A) = (1 + i)^n` without the adelic Gauss reciprocity route.

* Completing the square modulo `4` gives, for every integer vector `x`,
  `∑_y i^{Q(y)} (-1)^{xᵀ A y} = G(A) i^{-Q(x)}`.
* Shifted Poisson summation for each residue `y`, the reindexing `z = A w`
  (determinant `1`) and the residue decomposition modulo `2` give
  `G(A) Θ_A(b + i/2) = N_n(b) Θ_A(1/(4b) - i/2)` for `Re b > 0`.
* At `b = 1 - i/2` the right scale is `(1 - 2i)/5`.  One more inversion and
  `Θ_A(1 + 2i) = Θ_A(1) ≠ 0` give `G(A) = N_n(1 - i/2) N_n((1 - 2i)/5)`,
  which depends only on `n`.  The identity lattice gives `(1 + i)^n`.

Only the complex Gaussian theta identities, the residue decomposition and the
finite binary sums are used.
-/

noncomputable section

namespace UnimodularGenusClosure

open PositiveDefiniteIntegralLattice Matrix
open scoped BigOperators

namespace BinaryGaussTheta

/-- The quarter phase `exp(π i k / 2) = i^k` of an integer `k`. -/
def quarterPhase (k : ℤ) : ℂ := Complex.exp (Real.pi * Complex.I * (k : ℂ) / 2)

theorem quarterPhase_add (a b : ℤ) :
    quarterPhase (a + b) = quarterPhase a * quarterPhase b := by
  rw [quarterPhase, quarterPhase, quarterPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem quarterPhase_zero : quarterPhase 0 = 1 := by
  simp [quarterPhase]

theorem quarterPhase_four_mul (k : ℤ) : quarterPhase (4 * k) = 1 := by
  rw [quarterPhase]
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

theorem quarterPhase_mul_neg (a : ℤ) : quarterPhase a * quarterPhase (-a) = 1 := by
  rw [← quarterPhase_add, add_neg_cancel, quarterPhase_zero]

theorem quarterPhase_neg_two_mul (k : ℤ) :
    quarterPhase (-(2 * k)) = quarterPhase (2 * k) := by
  rw [show -(2 * k) = 2 * k + 4 * (-k) by ring, quarterPhase_add, quarterPhase_four_mul,
    mul_one]

theorem quarterPhase_natCast (m : ℕ) : quarterPhase m = Complex.I ^ m := by
  rw [quarterPhase]
  conv_rhs => rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem quarterPhase_emod (k : ℤ) : quarterPhase (k % 4) = quarterPhase k := by
  conv_rhs => rw [← Int.emod_add_mul_ediv k 4, quarterPhase_add, quarterPhase_four_mul, mul_one]

theorem quarticPhase_intCast (k : ℤ) : quarticPhase (k : R4) = quarterPhase k := by
  have hval : (((k : R4).val : ℕ) : ℤ) = k % 4 := ZMod.val_intCast k
  rw [quarticPhase, ← quarterPhase_natCast, hval, quarterPhase_emod]

theorem quarterPhase_sum {ι : Type*} [Fintype ι] (f : ι → ℤ) :
    quarterPhase (∑ i, f i) = ∏ i, quarterPhase (f i) := by
  simp only [quarterPhase]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]

variable {n : ℕ} (L : PositiveDefiniteIntegralLattice n)

theorem dotProduct_pairingMatrix_mulVec_comm (u v : Fin n → ℤ) :
    v ⬝ᵥ L.pairingMatrix.mulVec u = u ⬝ᵥ L.pairingMatrix.mulVec v := by
  have hsymm : L.pairingMatrix.transpose = L.pairingMatrix := L.form_symm
  rw [Matrix.dotProduct_mulVec, ← hsymm, Matrix.vecMul_transpose, hsymm, dotProduct_comm]

theorem quadForm_add (u v : Fin n → ℤ) :
    L.quadForm (u + v) =
      L.quadForm u + L.quadForm v + 2 * (u ⬝ᵥ L.pairingMatrix.mulVec v) := by
  rw [L.quadForm_eq_dotProduct, L.quadForm_eq_dotProduct, L.quadForm_eq_dotProduct]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [dotProduct_pairingMatrix_mulVec_comm L u v]
  ring

theorem quarterPhase_quadForm_add_two_smul (v w : Fin n → ℤ) :
    quarterPhase (L.quadForm (v + 2 • w)) = quarterPhase (L.quadForm v) := by
  have hquad : L.quadForm (v + 2 • w) =
      L.quadForm v + 4 * (L.quadForm w + v ⬝ᵥ L.pairingMatrix.mulVec w) := by
    rw [quadForm_add, L.quadForm_eq_dotProduct (2 • w), L.quadForm_eq_dotProduct w]
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
    ring
  rw [hquad, quarterPhase_add, quarterPhase_four_mul, mul_one]

theorem quarterPhase_quadForm_eq_of_cast_eq (u v : Fin n → ℤ)
    (h : ∀ i, (u i : ZMod 2) = (v i : ZMod 2)) :
    quarterPhase (L.quadForm u) = quarterPhase (L.quadForm v) := by
  have hdvd : ∀ i, (2 : ℤ) ∣ u i - v i := fun i => by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub (v i) (u i) 2).mp (h i).symm
  have hu : u = v + 2 • (fun i => (u i - v i) / 2) := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Int.mul_ediv_cancel' (hdvd i)]
    ring
  rw [hu, quarterPhase_quadForm_add_two_smul]

/-- The integer lift `{0, 1}` of a vector modulo `2`. -/
def residueLift (ρ : Fin n → ZMod 2) : Fin n → ℤ := fun i => ((ρ i).val : ℤ)

theorem residueLift_cast (ρ : Fin n → ZMod 2) (i : Fin n) :
    ((residueLift ρ i : ℤ) : ZMod 2) = ρ i := by
  simp [residueLift]

/-- The binary Gauss sum `∑_{y mod 2} i^{Q(y)}` in quarter-phase form. -/
def binaryPhaseSum : ℂ :=
  ∑ ρ : Fin n → ZMod 2, quarterPhase (L.quadForm (residueLift ρ))

theorem sum_quarterPhase_quadForm_add_residueLift (x : Fin n → ℤ) :
    ∑ ρ : Fin n → ZMod 2, quarterPhase (L.quadForm (x + residueLift ρ)) =
      binaryPhaseSum L := by
  let xbar : Fin n → ZMod 2 := fun i => (x i : ZMod 2)
  calc
    ∑ ρ : Fin n → ZMod 2, quarterPhase (L.quadForm (x + residueLift ρ)) =
        ∑ ρ : Fin n → ZMod 2, quarterPhase (L.quadForm (residueLift (xbar + ρ))) := by
      apply Finset.sum_congr rfl
      intro ρ _
      apply quarterPhase_quadForm_eq_of_cast_eq
      intro i
      simp [residueLift_cast, xbar]
    _ = binaryPhaseSum L :=
      Equiv.sum_comp (Equiv.addLeft xbar)
        (fun ρ => quarterPhase (L.quadForm (residueLift ρ)))

/-- Completing the square modulo `4`:
`∑_y i^{Q(y)} (-1)^{xᵀ A y} = G(A) i^{-Q(x)}`. -/
theorem sum_quarterPhase_twist (x : Fin n → ℤ) :
    ∑ ρ : Fin n → ZMod 2, quarterPhase (L.quadForm (residueLift ρ)) *
        quarterPhase (-(2 * (x ⬝ᵥ L.pairingMatrix.mulVec (residueLift ρ)))) =
      binaryPhaseSum L * quarterPhase (-(L.quadForm x)) := by
  rw [← sum_quarterPhase_quadForm_add_residueLift L x, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ρ _
  set c := x ⬝ᵥ L.pairingMatrix.mulVec (residueLift ρ)
  have h0 := quarterPhase_mul_neg (L.quadForm x)
  rw [quarterPhase_neg_two_mul, quadForm_add, quarterPhase_add, quarterPhase_add]
  linear_combination
    (-(quarterPhase (L.quadForm (residueLift ρ)) * quarterPhase (2 * c))) * h0

/-- The real Gram matrix of the lattice. -/
abbrev realGram : Matrix (Fin n) (Fin n) ℝ := L.pairingMatrix.map (Int.cast : ℤ → ℝ)

theorem realGram_quadratic (z : Fin n → ℤ) :
    integerVectorReal z ⬝ᵥ (realGram L).mulVec (integerVectorReal z) = (L.quadForm z : ℝ) := by
  simp [L.quadForm_eq_dotProduct, integerVectorReal, Matrix.mulVec, dotProduct]

theorem realGram_det (hU : L.IsUnimodular) : (realGram L).det = 1 := by
  have hdetZ : L.pairingMatrix.det = 1 := hU
  calc
    (realGram L).det = ((Int.castRingHom ℝ).mapMatrix L.pairingMatrix).det := rfl
    _ = ((L.pairingMatrix.det : ℤ) : ℝ) := by rw [← RingHom.map_det]; simp
    _ = 1 := by simp [hdetZ]

theorem normalization_eq (hU : L.IsUnimodular) (c : ℂ) :
    complexShiftedMatrixThetaNormalization (realGram L) c = 1 / (c ^ (1 / 2 : ℂ)) ^ n := by
  rw [complexShiftedMatrixThetaNormalization, realGram_det L hU, Real.sqrt_one,
    Fintype.card_fin]
  simp

theorem shifted_zero_eq (c : ℂ) (z : Fin n → ℤ) :
    shiftedMatrixGaussianSummand (realGram L) c 0 z =
      Complex.exp (-Real.pi * c * (L.quadForm z : ℂ)) := by
  rw [shiftedMatrixGaussianSummand, realGram_quadratic]
  simp

/-- The real half-shift `-(A y)/2` attached to a residue `y` modulo `2`. -/
def twistShift (ρ : Fin n → ZMod 2) : Fin n → ℝ :=
  fun i => -((L.pairingMatrix.mulVec (residueLift ρ) i : ℤ) : ℝ) / 2

theorem shifted_twistShift (b : ℂ) (ρ : Fin n → ZMod 2) (x : Fin n → ℤ) :
    shiftedMatrixGaussianSummand (realGram L) b (pureImaginaryLinear (twistShift L ρ)) x =
      Complex.exp (-Real.pi * b * (L.quadForm x : ℂ)) *
        quarterPhase (-(2 * (x ⬝ᵥ L.pairingMatrix.mulVec (residueLift ρ)))) := by
  rw [shiftedMatrixGaussianSummand, realGram_quadratic, quarterPhase, ← Complex.exp_add]
  congr 1
  have hsum : ∑ i, pureImaginaryLinear (twistShift L ρ) i * (x i : ℂ) =
      -(Complex.I / 2) *
        ((x ⬝ᵥ L.pairingMatrix.mulVec (residueLift ρ) : ℤ) : ℂ) := by
    simp only [pureImaginaryLinear, twistShift, dotProduct]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  push_cast
  ring

theorem summable_shifted_twistShift {b : ℂ} (hb : 0 < b.re) (ρ : Fin n → ZMod 2) :
    Summable (shiftedMatrixGaussianSummand (realGram L) b
      (pureImaginaryLinear (twistShift L ρ))) :=
  summable_shiftedMatrixGaussianSummand_complex_pureImaginaryLinear
    (realGram L) L.form_posDef hb _

theorem summable_shifted_zero {c : ℂ} (hc : 0 < c.re) :
    Summable (shiftedMatrixGaussianSummand (realGram L) c 0) := by
  have h := summable_shiftedMatrixGaussianSummand_complex_pureImaginaryLinear
    (realGram L) L.form_posDef hc (0 : Fin n → ℝ)
  have hzero : pureImaginaryLinear (0 : Fin n → ℝ) = 0 := by
    funext i
    simp [pureImaginaryLinear]
  rwa [hzero] at h

/-- The centered inverse summand after the determinant-one reindexing `y = A w`. -/
theorem quarterPhase_mul_centered_mulVec (hU : L.IsUnimodular) (b : ℂ)
    (ρ : Fin n → ZMod 2) (w : Fin n → ℤ) :
    quarterPhase (L.quadForm (residueLift ρ)) *
        complexCenteredMatrixGaussianSummand (realGram L)⁻¹ b⁻¹ (twistShift L ρ)
          (L.pairingMatrix.mulVec w) =
      shiftedMatrixGaussianSummand (realGram L) ((4 * b)⁻¹ - Complex.I / 2) 0
        ((integerVectorDivModEquiv n 2).symm (ρ, w)) := by
  set z : Fin n → ℤ := (integerVectorDivModEquiv n 2).symm (ρ, w) with hz
  have hzi : ∀ i, z i = w i * 2 + residueLift ρ i := fun i => by
    simp [hz, residueLift]
  have hx : (fun i => ((L.pairingMatrix.mulVec w i : ℤ) : ℝ) - twistShift L ρ i) =
      (realGram L).mulVec ((1 / 2 : ℝ) • integerVectorReal z) := by
    funext i
    simp only [twistShift, Matrix.mulVec, dotProduct, realGram, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul, integerVectorReal, hzi]
    push_cast
    rw [neg_div, sub_neg_eq_add, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hphase : quarterPhase (L.quadForm (residueLift ρ)) = quarterPhase (L.quadForm z) := by
    apply quarterPhase_quadForm_eq_of_cast_eq
    intro i
    rw [hzi]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl]
    simp
  have hquad := dotProduct_mulVec_inv_mulVec_mulVec_eq (real_pairingMatrix_mul_inv_of_isUnimodular L hU)
    (real_pairingMatrix_isSymm L) ((1 / 2 : ℝ) • integerVectorReal z)
  simp only [complexCenteredMatrixGaussianSummand]
  rw [hx, hquad, hphase, shifted_zero_eq, quarterPhase, ← Complex.exp_add]
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [realGram_quadratic]
  congr 1
  push_cast
  ring

/-- Shifted Poisson summation over the residues modulo `2`:
`G(A) Θ_A(b + i/2) = N(b) Θ_A(1/(4b) - i/2)`. -/
theorem binaryPhaseSum_mul_theta (hU : L.IsUnimodular) {b : ℂ} (hb : 0 < b.re) :
    binaryPhaseSum L *
        ∑' x, shiftedMatrixGaussianSummand (realGram L) (b + Complex.I / 2) 0 x =
      complexShiftedMatrixThetaNormalization (realGram L) b *
        ∑' z, shiftedMatrixGaussianSummand (realGram L) ((4 * b)⁻¹ - Complex.I / 2) 0 z := by
  have hdet : L.pairingMatrix.det = 1 := hU
  have hc : 0 < ((4 * b)⁻¹ - Complex.I / 2).re := by
    have h4 : 0 < (4 * b).re := by simp; linarith
    simpa using inv_re_pos h4
  calc
    binaryPhaseSum L *
          ∑' x, shiftedMatrixGaussianSummand (realGram L) (b + Complex.I / 2) 0 x =
        ∑' x, ∑ ρ : Fin n → ZMod 2, quarterPhase (L.quadForm (residueLift ρ)) *
          shiftedMatrixGaussianSummand (realGram L) b
            (pureImaginaryLinear (twistShift L ρ)) x := by
      rw [← tsum_mul_left]
      refine tsum_congr fun x => ?_
      simp only [shifted_twistShift, shifted_zero_eq]
      have htwist := sum_quarterPhase_twist L x
      have hexp : Complex.exp (-Real.pi * (b + Complex.I / 2) * (L.quadForm x : ℂ)) =
          Complex.exp (-Real.pi * b * (L.quadForm x : ℂ)) * quarterPhase (-(L.quadForm x)) := by
        rw [quarterPhase, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      calc
        binaryPhaseSum L * (Complex.exp (-Real.pi * b * (L.quadForm x : ℂ)) *
            quarterPhase (-(L.quadForm x))) =
            Complex.exp (-Real.pi * b * (L.quadForm x : ℂ)) *
              (binaryPhaseSum L * quarterPhase (-(L.quadForm x))) := by ring
        _ = _ := by
          rw [← htwist, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          ring
    _ = ∑ ρ : Fin n → ZMod 2, ∑' x, quarterPhase (L.quadForm (residueLift ρ)) *
          shiftedMatrixGaussianSummand (realGram L) b
            (pureImaginaryLinear (twistShift L ρ)) x :=
      Summable.tsum_finsetSum fun ρ _ => (summable_shifted_twistShift L hb ρ).mul_left _
    _ = ∑ ρ : Fin n → ZMod 2, complexShiftedMatrixThetaNormalization (realGram L) b *
          ∑' w, shiftedMatrixGaussianSummand (realGram L) ((4 * b)⁻¹ - Complex.I / 2) 0
            ((integerVectorDivModEquiv n 2).symm (ρ, w)) := by
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [tsum_mul_left,
        tsum_shiftedMatrixGaussianSummand_complex_pureImaginaryLinear_eq_centered_inv
          n (realGram L) L.form_posDef hb,
        ← tsum_comp_integerMatrix_mulVec_of_det_eq_one L.pairingMatrix hdet, ← tsum_mul_left]
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun w => ?_
      rw [mul_left_comm, quarterPhase_mul_centered_mulVec L hU]
    _ = complexShiftedMatrixThetaNormalization (realGram L) b *
          ∑' z, shiftedMatrixGaussianSummand (realGram L) ((4 * b)⁻¹ - Complex.I / 2) 0 z := by
      rw [← Finset.mul_sum,
        ← tsum_integerVector_eq_sum_residue_tsum_div _ (summable_shifted_zero L hc)]

theorem theta_one_add_two_I :
    ∑' z, shiftedMatrixGaussianSummand (realGram L) (1 + 2 * Complex.I) 0 z =
      ∑' z, shiftedMatrixGaussianSummand (realGram L) 1 0 z := by
  refine tsum_congr fun z => ?_
  rw [shifted_zero_eq, shifted_zero_eq,
    show -Real.pi * (1 + 2 * Complex.I) * (L.quadForm z : ℂ) =
      -Real.pi * 1 * (L.quadForm z : ℂ) +
        ((-L.quadForm z : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The binary Gauss sum of a unimodular lattice depends only on its rank. -/
theorem binaryPhaseSum_eq_of_isUnimodular (hU : L.IsUnimodular) :
    binaryPhaseSum L =
      1 / ((1 - Complex.I / 2) ^ (1 / 2 : ℂ)) ^ n *
        (1 / (((1 - 2 * Complex.I) / 5) ^ (1 / 2 : ℂ)) ^ n) := by
  have hb : 0 < (1 - Complex.I / 2).re := by simp
  have hw : 0 < ((1 - 2 * Complex.I) / 5).re := by simp
  have h4 : (4 * (1 - Complex.I / 2))⁻¹ - Complex.I / 2 = (1 - 2 * Complex.I) / 5 := by
    have hmul : (4 * (1 - Complex.I / 2)) * ((1 - 2 * Complex.I) / 5 + Complex.I / 2) = 1 := by
      linear_combination (-1 / 5 : ℂ) * Complex.I_sq
    rw [inv_eq_of_mul_eq_one_right hmul]
    ring
  have hwinv : ((1 - 2 * Complex.I) / 5)⁻¹ = 1 + 2 * Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination (-4 / 5 : ℂ) * Complex.I_sq
  have h1 := binaryPhaseSum_mul_theta L hU hb
  rw [h4, show (1 - Complex.I / 2 + Complex.I / 2 : ℂ) = 1 by ring,
    tsum_shiftedMatrixGaussianSummand_complex_zero_eq_inv n (realGram L) L.form_posDef hw,
    tsum_shiftedMatrixGaussianSummand_pairingMatrix_inv_eq_self L hU, hwinv,
    theta_one_add_two_I, ← mul_assoc] at h1
  rw [← normalization_eq L hU, ← normalization_eq L hU]
  exact mul_right_cancel₀ (theta_one_ne_zero L) h1

theorem binaryPhaseSum_identityLattice (n : ℕ) :
    binaryPhaseSum (identityLattice n) = (1 + Complex.I) ^ n := by
  have hquad : ∀ ρ : Fin n → ZMod 2, (identityLattice n).quadForm (residueLift ρ) =
      ∑ i, residueLift ρ i * residueLift ρ i := fun ρ => by
    rw [(identityLattice n).quadForm_eq_dotProduct, identityLattice_pairingMatrix,
      Matrix.one_mulVec, dotProduct]
  have hfactor : ∑ t : ZMod 2, quarterPhase (((t.val : ℤ)) * (t.val : ℤ)) = 1 + Complex.I := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have h0 : ((0 : ZMod 2).val : ℤ) = 0 := by decide
    have h1 : ((1 : ZMod 2).val : ℤ) = 1 := by decide
    rw [huniv, Finset.sum_pair (by decide), h0, h1, mul_zero, mul_one, quarterPhase_zero,
      show quarterPhase 1 = Complex.I by simpa using quarterPhase_natCast 1]
  simp only [binaryPhaseSum, hquad, quarterPhase_sum, residueLift]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (t : ZMod 2) =>
    quarterPhase (((t.val : ℤ)) * (t.val : ℤ)))]
  simp only [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end BinaryGaussTheta

open BinaryGaussTheta

theorem matrixNorm_integral {n : ℕ} (lattice : PositiveDefiniteIntegralLattice n) (vector : Fin n → ℤ) :
    matrixNorm ((lattice.pairingMatrix.map (Int.cast : ℤ → R8)).map modFour)
      (fun index => (vector index : R4)) = (lattice.quadForm vector : R4) := by
  rw [lattice.quadForm_eq_dotProduct]
  simp [matrixNorm, Matrix.mulVec, dotProduct]

theorem binaryMatrixGauss_integral {n : ℕ} (lattice : PositiveDefiniteIntegralLattice n) :
    binaryMatrixGauss (lattice.pairingMatrix.map (Int.cast : ℤ → R8)) =
      ∑ vector : Fin n → R2,
        quarticPhase (lattice.quadForm (fun index => (vector index).val) : R4) := by
  unfold binaryMatrixGauss
  apply Finset.sum_congr rfl
  intro vector _
  have hlift : (fun index => bitLift (vector index)) =
      fun index => (((vector index).val : ℤ) : R4) := by
    funext index
    simp [bitLift]
  rw [hlift, matrixNorm_integral]

theorem unimodular_binaryGauss {n : ℕ} (lattice : PositiveDefiniteIntegralLattice n)
    (hunimodular : lattice.IsUnimodular) :
    binaryMatrixGauss (lattice.pairingMatrix.map (Int.cast : ℤ → R8)) =
      (1 + Complex.I) ^ n := by
  have hphase : ∀ L : PositiveDefiniteIntegralLattice n,
      binaryMatrixGauss (L.pairingMatrix.map (Int.cast : ℤ → R8)) = binaryPhaseSum L := by
    intro L
    rw [binaryMatrixGauss_integral, binaryPhaseSum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [quarticPhase_intCast]
    rfl
  rw [hphase, binaryPhaseSum_eq_of_isUnimodular lattice hunimodular,
    ← binaryPhaseSum_eq_of_isUnimodular (identityLattice n) (identityLattice_isUnimodular n),
    binaryPhaseSum_identityLattice]

#assert_standard_axioms unimodular_binaryGauss

end UnimodularGenusClosure
