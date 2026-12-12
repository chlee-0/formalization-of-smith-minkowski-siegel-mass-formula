import SMSFormula.AdelicPeriodization

/-!
# Crossed periodization along an exact rational extension

Let `Gamma` be a subgroup of a group `G`, and let `K` be a subgroup of
`Gamma`.  A sum over `Gamma` splits as a sum over the coset space
`Gamma ⧸ K` followed by a sum over `K`, with the literal representative
`Quotient.out xi * k`.

When `K` is the image of a subgroup `GammaN` of a second group `N` under a
homomorphism `iota : N →* G`, the left `Gamma` periodization along
`iota N * x` is the sum over `Gamma ⧸ K` of left `GammaN` periodizations.
After an inner Weil identity on `N`, the representative is moved past
`iota N` by a measure-preserving conjugation.  If `Gamma ⧸ K` is identified
with a subgroup `GammaH` of a quotient group `H` by a homomorphism `pi`, the
remaining coset sum is the left `GammaH` periodization on `H`.

These are the common algebraic and measure-transport steps of the horizontal
and vertical `GSpin` Weil identities.  No measure ratio, normalization or
measurable section is assumed here.
-/

noncomputable section

open MeasureTheory PositiveDefiniteIntegralLattice
open scoped ENNReal

universe u v w x

namespace Subgroup

variable {Gamma : Type u} [Group Gamma] (K : Subgroup Gamma)

/-- The coset decomposition whose inverse is literally
`(xi, k) ↦ Quotient.out xi * k`. -/
def equivQuotientOutMul : Gamma ≃ (Gamma ⧸ K) × K where
  toFun gamma :=
    let xi := (QuotientGroup.mk gamma : Gamma ⧸ K)
    (xi, ⟨(Quotient.out xi)⁻¹ * gamma, by
      apply QuotientGroup.eq.mp
      change QuotientGroup.mk (Quotient.out xi) = QuotientGroup.mk gamma
      rw [QuotientGroup.out_eq']⟩)
  invFun p := Quotient.out p.1 * p.2
  left_inv gamma := by
    simp
  right_inv p := by
    rcases p with ⟨xi, k⟩
    have hfirst : (QuotientGroup.mk (Quotient.out xi * (k : Gamma)) : Gamma ⧸ K) = xi := by
      change QuotientGroup.mk (Quotient.out xi * (k : Gamma)) = xi
      rw [QuotientGroup.mk_mul_of_mem _ k.2, QuotientGroup.out_eq']
    apply Prod.ext
    · exact hfirst
    · apply Subtype.ext
      change (Quotient.out
          ((QuotientGroup.mk (Quotient.out xi * (k : Gamma)) : Gamma ⧸ K)))⁻¹ *
          (Quotient.out xi * k) = k
      rw [hfirst]
      simp

@[simp] theorem equivQuotientOutMul_symm_apply (p : (Gamma ⧸ K) × K) :
    K.equivQuotientOutMul.symm p = Quotient.out p.1 * p.2 := rfl

/-- Reindex a nonnegative sum over `Gamma` by cosets of `K` and then by `K`. -/
theorem tsum_eq_tsum_quotient_out_mul (F : Gamma → ℝ≥0∞) :
    (∑' gamma, F gamma) =
      ∑' xi : Gamma ⧸ K, ∑' k : K,
        F (Quotient.out (s := QuotientGroup.leftRel K) xi * k) := by
  calc
    (∑' gamma, F gamma) = ∑' p, F (K.equivQuotientOutMul.symm p) :=
      (K.equivQuotientOutMul.symm.tsum_eq F).symm
    _ = _ := ENNReal.tsum_prod'

end Subgroup

section Crossed

variable {G : Type u} [Group G] (Gamma : Subgroup G) (K : Subgroup Gamma)

/-- Coset form of the ambient left `Gamma` preperiodization. -/
theorem leftPreperiodize_eq_tsum_quotient_out_mul
    (f : G → ℝ≥0∞) (y : G) :
    leftPreperiodize Gamma f y =
      ∑' xi : Gamma ⧸ K, ∑' k : K,
        f (((Quotient.out (s := QuotientGroup.leftRel K) xi : Gamma) : G) *
          (((k : Gamma) : G) * y)) := by
  unfold leftPreperiodize
  rw [K.tsum_eq_tsum_quotient_out_mul]
  simp only [Subgroup.coe_mul, mul_assoc]

/-- Crossed periodization: if `K` is the image of `GammaN` under `iota`, the
left `Gamma` preperiodization along `iota n * x` is the coset sum of the
left `GammaN` preperiodizations of the translated functions. -/
theorem leftPreperiodize_map_mul_eq_tsum_quotient
    {N : Type v} [Group N] (iota : N →* G) (GammaN : Subgroup N)
    (e : GammaN ≃ K) (he : ∀ nu, (((e nu : K) : Gamma) : G) = iota nu)
    (f : G → ℝ≥0∞) (n : N) (y : G) :
    leftPreperiodize Gamma f (iota n * y) =
      ∑' xi : Gamma ⧸ K,
        leftPreperiodize GammaN
          (fun m =>
            f (((Quotient.out (s := QuotientGroup.leftRel K) xi : Gamma) : G) *
              (iota m * y))) n := by
  rw [leftPreperiodize_eq_tsum_quotient_out_mul Gamma K]
  apply tsum_congr
  intro xi
  unfold leftPreperiodize
  rw [← e.tsum_eq]
  apply tsum_congr
  intro nu
  rw [he]
  simp only [map_mul, mul_assoc]

/-- The coset representatives descend to the quotient lattice `GammaH`. -/
theorem tsum_quotient_out_comp_eq_leftPreperiodize
    {H : Type w} [Group H] (pi : G →* H) (GammaH : Subgroup H)
    (E : Gamma ⧸ K ≃ GammaH)
    (hE : ∀ xi, ((E xi : GammaH) : H) =
      pi ((Quotient.out (s := QuotientGroup.leftRel K) xi : Gamma) : G))
    (k : H → ℝ≥0∞) (y : G) :
    ∑' xi : Gamma ⧸ K,
        k (pi (((Quotient.out (s := QuotientGroup.leftRel K) xi : Gamma) : G) * y)) =
      leftPreperiodize GammaH k (pi y) := by
  unfold leftPreperiodize
  rw [← E.tsum_eq]
  apply tsum_congr
  intro xi
  rw [hE, map_mul]

end Crossed

section Conjugation

variable {G : Type u} [Group G] {N : Type v} [Group N] [MeasurableSpace N]

/-- Move a fixed left factor past `iota N` by a measure-preserving
self-map `c` of `N` that satisfies `g * iota (c n) = iota n * g`.  For a
central `iota`, `c` is the identity; for a normal `iota`, `c` is a
conjugation. -/
theorem lintegral_mul_map_eq_of_map_eq
    (iota : N →* G) (mu : Measure N) (c : N → N) (hc : Measurable c)
    (hmap : mu.map c = mu) (g : G) (hcomm : ∀ n, g * iota (c n) = iota n * g)
    {F : G → ℝ≥0∞} (hF : Measurable fun n => F (g * iota n)) :
    ∫⁻ n, F (g * iota n) ∂mu = ∫⁻ n, F (iota n * g) ∂mu := by
  conv_lhs => rw [← hmap]
  rw [lintegral_map hF hc]
  simp only [hcomm]

end Conjugation
