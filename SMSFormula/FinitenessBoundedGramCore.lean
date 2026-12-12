import SMSFormula.Genus
import SMSFormula.IntegralLatticeCoordinates
import SMSFormula.GenusDeterminantInvariants
import SMSFormula.RealMatrixSchurComplement
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Round
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Data.Real.StarOrdered

/-!
# Bounded Gram reduction and class-number finiteness (core)

This file is the lower owner of the finiteness results that `SMSFormula.Mass`
needs.  It contains:

* finiteness of the integral isometry groups `O(L)` and `SO(L)`;
* the Hermite short-vector bound in every rank;
* the bounded Gram reduction: for a fixed rank and a fixed positive
  `pairingDeterminant`, every positive-definite integral lattice is globally
  isometric to one whose Gram entries have a uniform bound (its Schur complement
  induction bounds the minimum without the Hermite estimate);
* finiteness of the global isometry classes of fixed rank and fixed
  `pairingDeterminant`, and finiteness of the genus.

`SMSFormula.FinitenessBoundedGramCoordinates` holds the rational coordinate and
dual-submodule data used by the adelic files. `SMSFormula.FinitenessBoundedGram`
imports both files. `SMSFormula.Mass` imports only this file.
`SMSFormula.Finiteness` keeps the older orthogonal-complement reconstruction.

## References

* Schulze-Pillot, *Lecture Notes on Quadratic Forms and their Arithmetic*,
  Theorem [finiteness_classnumber] and its corollary (around lines 5280–5318),
  and the compact-definite finiteness remark (lines 7103–7106).
-/

open Matrix

noncomputable section

set_option linter.unusedSimpArgs false

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

lemma ext_pairingMatrix {L L' : PositiveDefiniteIntegralLattice n}
    (h : L.pairingMatrix = L'.pairingMatrix) : L = L' := by
  cases L
  cases L'
  simp at h
  subst h
  rfl

/-! ## Auxiliary finiteness lemmas -/

/-- Integer vectors whose real positive-definite matrix value is bounded
above form a finite set.

The Hermite normal-form setup uses this bound to choose an integral minimum
vector before the rank-induction step. -/
lemma _root_.Matrix.finite_int_vectors_bounded_dotProduct_mulVec
    (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (M : ℝ) :
    Set.Finite { v : Fin n → ℤ |
      (let vℝ : Fin n → ℝ := fun i => (v i : ℝ)
       vℝ ⬝ᵥ S.mulVec vℝ) ≤ M } := by
  obtain ⟨c, hc_pos, hc⟩ :
      ∃ c > 0, ∀ v : Fin n → ℝ,
        (v ⬝ᵥ S.mulVec v) ≥ c * (Finset.sum Finset.univ fun i => v i ^ 2) := by
    by_cases hn : n = 0
    · subst hn
      use 1
      norm_num
    · have h_cont_pos_def :
          ∃ c > 0, ∀ v : Fin n → ℝ, (∑ i, v i ^ 2) = 1 →
            (v ⬝ᵥ S.mulVec v) ≥ c := by
        have h_compact : IsCompact {v : Fin n → ℝ | (∑ i, v i ^ 2) = 1} := by
          refine' (Metric.isCompact_iff_isClosed_bounded.mpr _)
          exact ⟨isClosed_eq
              (continuous_finset_sum _ fun _ _ => Continuous.pow (continuous_apply _) _)
              continuous_const,
            isBounded_iff_forall_norm_le.mpr ⟨1, by
              rintro v (hv : ∑ i, v i ^ 2 = 1)
              exact pi_norm_le_iff_of_nonneg (by norm_num) |>.2 fun i => by
                simpa [hv] using
                  Real.abs_le_sqrt
                    (Finset.single_le_sum (fun i _ => sq_nonneg (v i))
                      (Finset.mem_univ i))⟩⟩
        have h_min :
            ∃ c ∈
                (Set.image (fun v : Fin n → ℝ => v ⬝ᵥ S.mulVec v)
                  {v : Fin n → ℝ | (∑ i, v i ^ 2) = 1}),
              ∀ y ∈
                (Set.image (fun v : Fin n → ℝ => v ⬝ᵥ S.mulVec v)
                  {v : Fin n → ℝ | (∑ i, v i ^ 2) = 1}),
                c ≤ y := by
          apply_rules [IsCompact.exists_isLeast, h_compact]
          · exact h_compact.image <|
              Continuous.dotProduct continuous_id' <|
                Continuous.matrix_mulVec continuous_const continuous_id'
          · exact ⟨_,
              ⟨fun i => if i = ⟨0, Nat.pos_of_ne_zero hn⟩ then 1 else 0,
                by norm_num, rfl⟩⟩
        obtain ⟨c, hc_mem, hc_min⟩ := h_min
        refine ⟨c, ?_, ?_⟩
        · rcases hc_mem with ⟨x, hx_norm, rfl⟩
          have hx_ne : x ≠ 0 := by
            intro hx
            simp [hx] at hx_norm
          exact hS.dotProduct_mulVec_pos hx_ne
        · intro v hv
          exact hc_min _ ⟨v, hv, rfl⟩
      obtain ⟨c, hc₀, hc⟩ := h_cont_pos_def
      use c
      refine' ⟨hc₀, fun v => _⟩
      by_cases hv : v = 0
      · simp [hv, Matrix.mulVec, dotProduct, hc₀.le]
      · let N : ℝ := ∑ i, v i ^ 2
        have hN_nonneg : 0 ≤ N := by
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hN_pos : 0 < N := by
          exact lt_of_le_of_ne hN_nonneg <| Ne.symm <| by
            contrapose! hv
            ext i
            simp_all +decide [N, Finset.sum_eq_zero_iff_of_nonneg, sq_nonneg]
        have hunit :
            (∑ i, (fun i => v i / Real.sqrt N) i ^ 2) = 1 := by
          norm_num [div_pow, Real.sq_sqrt hN_nonneg]
          rw [← Finset.sum_div, div_self (ne_of_gt hN_pos)]
        have hscale :
            (((fun i => v i / Real.sqrt N) ⬝ᵥ
                S.mulVec (fun i => v i / Real.sqrt N)) * N) =
              v ⬝ᵥ S.mulVec v := by
          have hsqrt_ne : Real.sqrt N ≠ 0 := by
            exact ne_of_gt (Real.sqrt_pos.mpr hN_pos)
          have hsqrt_sq : Real.sqrt N * Real.sqrt N = N := by
            rw [← pow_two, Real.sq_sqrt hN_nonneg]
          have hinvN : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * N = 1 := by
            calc
              (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * N =
                  (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ *
                    (Real.sqrt N * Real.sqrt N) := by rw [hsqrt_sq]
              _ =
                  ((Real.sqrt N)⁻¹ * Real.sqrt N) *
                    ((Real.sqrt N)⁻¹ * Real.sqrt N) := by ring
              _ = 1 := by
                rw [inv_mul_cancel₀ hsqrt_ne]
                ring
          have hscale_q :
              ((fun i => v i / Real.sqrt N) ⬝ᵥ
                  S.mulVec (fun i => v i / Real.sqrt N)) =
                (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ *
                  (v ⬝ᵥ S.mulVec v) := by
            simp +decide [div_eq_inv_mul, Matrix.mulVec, dotProduct,
              Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm]
          calc
            ((fun i => v i / Real.sqrt N) ⬝ᵥ
                S.mulVec (fun i => v i / Real.sqrt N)) * N =
                ((Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * N) *
                  (v ⬝ᵥ S.mulVec v) := by
              rw [hscale_q]
              ring
            _ = v ⬝ᵥ S.mulVec v := by
              rw [hinvN]
              ring
        calc
          c * N ≤
              ((fun i => v i / Real.sqrt N) ⬝ᵥ
                S.mulVec (fun i => v i / Real.sqrt N)) * N :=
            mul_le_mul_of_nonneg_right
              (hc (fun i => v i / Real.sqrt N) hunit) hN_nonneg
          _ = v ⬝ᵥ S.mulVec v := hscale
  have h_bound : ∀ v : Fin n → ℤ,
      (let vℝ : Fin n → ℝ := fun i => (v i : ℝ)
       vℝ ⬝ᵥ S.mulVec vℝ) ≤ M →
      ∀ i, (v i : ℝ) ^ 2 ≤ M / c := by
    intro v hv i
    rw [le_div_iff₀' hc_pos]
    exact le_trans
      (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ => sq_nonneg (v i : ℝ)) (Finset.mem_univ i))
        hc_pos.le)
      (le_trans (hc (fun i => (v i : ℝ))) hv)
  have h_abs_bound : ∀ v : Fin n → ℤ,
      (let vℝ : Fin n → ℝ := fun i => (v i : ℝ)
       vℝ ⬝ᵥ S.mulVec vℝ) ≤ M →
      ∀ i, |v i| ≤ Nat.ceil (Real.sqrt (M / c)) := by
    intro v hv i
    specialize h_bound v hv i
    exact_mod_cast
      (show |(v i : ℝ)| ≤ ⌈Real.sqrt (M / c)⌉₊ from
        le_trans (Real.abs_le_sqrt <| by simpa using h_bound) <| Nat.le_ceil _)
  exact Set.Finite.subset (Set.finite_Icc _ _) fun v hv =>
    ⟨fun i => neg_le_of_abs_le (h_abs_bound v hv i),
      fun i => le_of_abs_le (h_abs_bound v hv i)⟩

/-- Integer vectors whose positive-definite integral matrix value is bounded above
form a finite set. -/
lemma finite_int_vectors_bounded_quadForm
    (F : Matrix (Fin n) (Fin n) ℤ)
    (hF : (F.map (Int.cast : ℤ → ℝ)).PosDef)
    (M : ℤ) :
    Set.Finite { v : Fin n → ℤ | dotProduct v (F.mulVec v) ≤ M } := by
  refine (Matrix.finite_int_vectors_bounded_dotProduct_mulVec
    (F.map (Int.cast : ℤ → ℝ)) hF (M : ℝ)).subset ?_
  intro v hv
  change (fun i => (v i : ℝ)) ⬝ᵥ (F.map (Int.cast : ℤ → ℝ)).mulVec
    (fun i => (v i : ℝ)) ≤ (M : ℝ)
  change v ⬝ᵥ F.mulVec v ≤ M at hv
  simpa only [dotProduct, Matrix.mulVec, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
    using (Int.cast_le.mpr hv : ((v ⬝ᵥ F.mulVec v : ℤ) : ℝ) ≤ (M : ℝ))

/-- A positive-rank real positive-definite matrix has an integral nonzero
vector attaining the minimum of `xᵀ S x` among nonzero integral vectors. -/
lemma _root_.Matrix.exists_dotProduct_mulVec_int_minimum_value
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) (hn : 0 < n) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ x : Fin n → ℤ, x ≠ 0 ∧
      (let xℝ : Fin n → ℝ := fun i => (x i : ℝ)
       xℝ ⬝ᵥ S.mulVec xℝ) = μ ∧
      ∀ y : Fin n → ℤ, y ≠ 0 → μ ≤
        (let yℝ : Fin n → ℝ := fun i => (y i : ℝ)
         yℝ ⬝ᵥ S.mulVec yℝ) := by
  classical
  let x₀ : Fin n → ℤ := fun i => if i = ⟨0, hn⟩ then 1 else 0
  have hx₀ : x₀ ≠ 0 := by
    intro h
    have := congr_fun h ⟨0, hn⟩
    simp [x₀] at this
  let q : (Fin n → ℤ) → ℝ := fun x =>
    let xℝ : Fin n → ℝ := fun i => (x i : ℝ)
    xℝ ⬝ᵥ S.mulVec xℝ
  let M : ℝ := q x₀
  let T : Set (Fin n → ℤ) := {x | x ≠ 0 ∧ q x ≤ M}
  have hT_finite : T.Finite := by
    exact (Matrix.finite_int_vectors_bounded_dotProduct_mulVec S hS M).subset (by
      intro x hx
      exact hx.2)
  have hT_nonempty : T.Nonempty := ⟨x₀, hx₀, le_rfl⟩
  obtain ⟨x, hxT, hx_min⟩ := Set.exists_min_image T q hT_finite hT_nonempty
  have hxℝ_ne : (fun i : Fin n => (x i : ℝ)) ≠ 0 := by
    intro hx
    apply hxT.1
    ext i
    exact Int.cast_eq_zero.mp (congr_fun hx i)
  have hq_pos : 0 < q x := by
    simpa [q] using hS.dotProduct_mulVec_pos hxℝ_ne
  refine ⟨q x, hq_pos, x, hxT.1, rfl, ?_⟩
  intro y hy
  by_cases hy_bound : q y ≤ M
  · exact hx_min y ⟨hy, hy_bound⟩
  · exact le_trans hxT.2 (le_of_lt (lt_of_not_ge hy_bound))

/-- For a positive-definite integral form, there are finitely many integer
matrices whose pullback of the form equals any fixed target matrix. -/
lemma finite_matrices_preserving_form_to_fixed_target
    (L : PositiveDefiniteIntegralLattice n) (T : Matrix (Fin n) (Fin n) ℤ) :
    Set.Finite {U : Matrix (Fin n) (Fin n) ℤ |
      U.transpose * L.pairingMatrix * U = T} := by
  have hfiniteColumns : ∀ j : Fin n, Set.Finite
      {v : Fin n → ℤ |
        dotProduct v (L.pairingMatrix.mulVec v) = T j j} := by
    intro j
    exact (finite_int_vectors_bounded_quadForm L.pairingMatrix L.form_posDef (T j j)).subset
      fun _ hv ↦ hv.le
  have hfiniteMatrices : Set.Finite
      {U : Matrix (Fin n) (Fin n) ℤ |
        ∀ j : Fin n,
          dotProduct (fun i ↦ U i j)
            (L.pairingMatrix.mulVec (fun i ↦ U i j)) = T j j} := by
    have hpi : Set.Finite (Set.pi Set.univ fun j : Fin n ↦
        {v : Fin n → ℤ |
          dotProduct v (L.pairingMatrix.mulVec v) = T j j}) :=
      Set.Finite.pi fun j ↦ hfiniteColumns j
    refine' Set.Finite.subset (hpi.preimage _) _
    use fun U j i ↦ U i j
    · exact fun U _ V _ hUV ↦ by
        ext i j
        simpa using congrFun (congrFun hUV j) i
    · exact fun U hU j _ ↦ hU j
  refine hfiniteMatrices.subset ?_
  intro U hU j
  simpa [Matrix.mul_assoc] using congrFun (congrFun hU j) j

/-
The set of integer matrices preserving a positive-definite form is finite.

**Proof**: Apply the fixed-target theorem with the original form matrix as the
target.
-/
lemma finite_form_preserving_matrices (L : PositiveDefiniteIntegralLattice n) :
    Set.Finite { U : Matrix (Fin n) (Fin n) ℤ | Uᵀ * L.pairingMatrix * U = L.pairingMatrix } :=
  finite_matrices_preserving_form_to_fixed_target L L.pairingMatrix

/-! ## Isometry group finiteness -/

/-
The integral isometry group of a positive-definite lattice is finite.

This is the content of the compact-definite argument in Schulze-Pillot
(lines 7103–7106): the real orthogonal group `O(F_ℝ)` is compact and the
arithmetic stabilizer `O(F) = O(F_ℝ) ∩ GLₙ(ℤ)` is a discrete subgroup
of a compact group, hence finite.
-/
theorem isometryGroup_finite (L : PositiveDefiniteIntegralLattice n) : Finite L.IsometryGroup := by
  exact Set.Finite.subset ( finite_form_preserving_matrices L ) fun U hU => hU.2

/-
The proper integral isometry group is finite (immediate from
`isometryGroup_finite` since `ProperIsometryGroup` is a subtype of
`IsometryGroup`).
-/
theorem properIsometryGroup_finite (L : PositiveDefiniteIntegralLattice n) :
    Finite L.ProperIsometryGroup := by
  refine' Set.Finite.subset ( Set.finite_coe_iff.mpr ( finite_form_preserving_matrices L ) ) _;
  exact fun U hU => hU.1.2

/-- The ordinary integral isometry group can be used as a `Fintype`, as needed
for finite sums in the mass formula. -/
noncomputable instance isometryGroup_fintype (L : PositiveDefiniteIntegralLattice n) :
    Fintype L.IsometryGroup := by
  letI : Finite L.IsometryGroup := isometryGroup_finite L
  exact Fintype.ofFinite L.IsometryGroup

/-- The proper integral isometry group can be used as a `Fintype`, as needed
for the proper mass formula. -/
noncomputable instance properIsometryGroup_fintype (L : PositiveDefiniteIntegralLattice n) :
    Fintype L.ProperIsometryGroup := by
  letI : Finite L.ProperIsometryGroup := properIsometryGroup_finite L
  exact Fintype.ofFinite L.ProperIsometryGroup

/-- The ordinary integral isometry group is nonempty: it contains the identity
isometry. -/
lemma isometryGroup_card_pos (L : PositiveDefiniteIntegralLattice n) :
    0 < Fintype.card L.IsometryGroup := by
  exact Fintype.card_pos_iff.mpr ⟨⟨1, by simp [IsIsometry]⟩⟩

/-- The proper integral isometry group is nonempty: it contains the identity
isometry. -/
lemma properIsometryGroup_card_pos (L : PositiveDefiniteIntegralLattice n) :
    0 < Fintype.card L.ProperIsometryGroup := by
  exact Fintype.card_pos_iff.mpr ⟨⟨1, by simp [IsProperIsometry, IsIsometry]⟩⟩

/-- A finite set of lattice representatives meeting every global isometry class
in a set of classes gives finiteness of that class set. -/
lemma global_isometry_classes_finite_of_finite_representatives
    {S : Set (Set (PositiveDefiniteIntegralLattice n))}
    {representatives : Set (PositiveDefiniteIntegralLattice n)}
    (hrepresentatives_finite : representatives.Finite)
    (hrepresentatives :
      ∀ C ∈ S, ∃ L ∈ representatives, C = L.globalIsometryClass) :
    S.Finite := by
  refine Set.Finite.subset (hrepresentatives_finite.image globalIsometryClass) ?_
  intro C hC
  obtain ⟨L, hL_mem, hC⟩ := hrepresentatives C hC
  exact ⟨L, hL_mem, hC.symm⟩

/-- The set of integral vectors with bounded value under the lattice
quadratic form is finite. -/
lemma finite_vectors_bounded_quadForm (L : PositiveDefiniteIntegralLattice n) (M : ℤ) :
    Set.Finite { x : Fin n → ℤ | L.quadForm x ≤ M } := by
  simpa [quadForm_eq_dotProduct]
    using finite_int_vectors_bounded_quadForm L.pairingMatrix L.form_posDef M

/-- In positive rank there exists a nonzero integral vector. -/
lemma exists_nonzero_vector_of_pos_rank (hn : 0 < n) :
    ∃ x : Fin n → ℤ, x ≠ 0 := by
  refine ⟨fun i => if i = ⟨0, hn⟩ then 1 else 0, ?_⟩
  intro h
  have := congr_fun h ⟨0, hn⟩
  simp at this

/-- In positive rank the positive-definite integral quadratic form has a
minimal nonzero vector.  This is the formal starting point for the
Schulze--Pillot/Hermite minimum bound used in class-number finiteness. -/
lemma exists_quadForm_minimizer (L : PositiveDefiniteIntegralLattice n) (hn : 0 < n) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧
      ∀ y : Fin n → ℤ, y ≠ 0 → L.quadForm x ≤ L.quadForm y := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_nonzero_vector_of_pos_rank (n := n) hn
  let M : ℤ := L.quadForm x₀
  let S : Set (Fin n → ℤ) := { x | x ≠ 0 ∧ L.quadForm x ≤ M }
  have hS_finite : S.Finite := by
    exact (finite_vectors_bounded_quadForm L M).subset (by
      intro x hx
      exact hx.2)
  have hS_nonempty : S.Nonempty := ⟨x₀, hx₀, le_rfl⟩
  obtain ⟨x, hxS, hx_min⟩ := Set.exists_min_image S L.quadForm hS_finite hS_nonempty
  refine ⟨x, hxS.1, ?_⟩
  intro y hy
  by_cases hy_bound : L.quadForm y ≤ M
  · exact hx_min y ⟨hy, hy_bound⟩
  · exact le_trans hxS.2 (le_of_lt (lt_of_not_ge hy_bound))

/-- In positive rank the positive-definite integral quadratic form has a
positive minimum value on nonzero integral vectors. -/
lemma exists_quadForm_minimum_value (L : PositiveDefiniteIntegralLattice n) (hn : 0 < n) :
    ∃ μ : ℤ, 0 < μ ∧ ∃ x : Fin n → ℤ, x ≠ 0 ∧ L.quadForm x = μ ∧
      ∀ y : Fin n → ℤ, y ≠ 0 → μ ≤ L.quadForm y := by
  obtain ⟨x, hx, hx_min⟩ := exists_quadForm_minimizer L hn
  exact ⟨L.quadForm x, L.quadForm_pos hx, x, hx, rfl, hx_min⟩

/-- The explicit Hermite real bound used by Schulze--Pillot for a positive
rank `n` positive definite form of Schulze--Pillot determinant `d = det(F)`.

This is `(4 / 3)^((n - 1) / 2) * d^(1 / n)`, with real powers.  It is a
separate definition so that the theorem below records the mathematical
constant, while later finiteness arguments can round it up to an integer. -/
def hermiteShortVectorRealBound (n : ℕ) (d : ℤ) : ℝ :=
  Real.rpow (4 / 3 : ℝ) (((n : ℝ) - 1) / 2) *
    Real.rpow (d : ℝ) ((n : ℝ)⁻¹)

/-- The explicit Hermite real bound is positive for positive determinant. -/
lemma hermiteShortVectorRealBound_pos (n : ℕ) (d : ℤ) (hd : 0 < d) :
    0 < hermiteShortVectorRealBound n d := by
  dsimp [hermiteShortVectorRealBound]
  positivity

/-- Integer rounding to the interval `[-1 / 2, 1 / 2]`, in the form used by
Siegel's inductive proof of Hermite's estimate when choosing the first
coordinate after fixing the remaining coordinates. -/
lemma exists_int_add_mem_Icc_neg_half_half (r : ℝ) :
    ∃ z : ℤ, -(1 / 2 : ℝ) ≤ (z : ℝ) + r ∧ (z : ℝ) + r ≤ (1 / 2 : ℝ) := by
  refine ⟨round (-r), ?_⟩
  have hround : |(-r) - (round (-r) : ℝ)| ≤ (1 / 2 : ℝ) :=
    abs_sub_round (-r)
  have hrewrite : |(round (-r) : ℝ) + r| = |(-r) - (round (-r) : ℝ)| := by
    rw [abs_sub_comm]
    ring_nf
  exact abs_le.mp (by simpa [hrewrite] using hround)

/-- After the nearest-integer choice in Siegel's induction proof, the
completed-square identity gives the elementary bound
`S[x] ≤ s₁ / 4 + W[y]`.

This isolates the real inequality step used in the formal Hermite induction:
the only inputs are the completed-square identity, positivity of the
distinguished diagonal entry, and the rounded coordinate lying in
`[-1 / 2, 1 / 2]`. -/
lemma _root_.Matrix.dotProduct_mulVec_sum_schurComplement_inr_le_of_half_bound {m : Type*}
    [Fintype m] (S : Matrix (Unit ⊕ m) (Unit ⊕ m) ℝ)
    (hS_symm : S.IsSymm) (hs_pos : 0 < S (Sum.inl ()) (Sum.inl ()))
    (x₁ : ℝ) (y : m → ℝ)
    (hround :
      -(1 / 2 : ℝ) ≤
          x₁ + (S (Sum.inl ()) (Sum.inl ()))⁻¹ *
            (∑ j, S (Sum.inl ()) (Sum.inr j) * y j) ∧
        x₁ + (S (Sum.inl ()) (Sum.inl ()))⁻¹ *
            (∑ j, S (Sum.inl ()) (Sum.inr j) * y j) ≤ (1 / 2 : ℝ)) :
    let A : Matrix Unit Unit ℝ := S.submatrix Sum.inl Sum.inl
    let B : Matrix Unit m ℝ := S.submatrix Sum.inl Sum.inr
    let C : Matrix m Unit ℝ := S.submatrix Sum.inr Sum.inl
    let D : Matrix m m ℝ := S.submatrix Sum.inr Sum.inr
    let W : Matrix m m ℝ := D - C * A⁻¹ * B
    let x : Unit ⊕ m → ℝ := Sum.elim (fun _ : Unit => x₁) y
    x ⬝ᵥ S.mulVec x ≤
      S (Sum.inl ()) (Sum.inl ()) / 4 + y ⬝ᵥ W.mulVec y := by
  dsimp only
  let A : Matrix Unit Unit ℝ := S.submatrix Sum.inl Sum.inl
  let B : Matrix Unit m ℝ := S.submatrix Sum.inl Sum.inr
  let C : Matrix m Unit ℝ := S.submatrix Sum.inr Sum.inl
  let D : Matrix m m ℝ := S.submatrix Sum.inr Sum.inr
  let W : Matrix m m ℝ := D - C * A⁻¹ * B
  let x : Unit ⊕ m → ℝ := Sum.elim (fun _ : Unit => x₁) y
  let t : ℝ :=
    x₁ + (S (Sum.inl ()) (Sum.inl ()))⁻¹ *
      (∑ j, S (Sum.inl ()) (Sum.inr j) * y j)
  have ht_sq : t ^ 2 ≤ (1 / 4 : ℝ) := by
    have ht_low : -(1 / 2 : ℝ) ≤ t := by
      simpa [t] using hround.1
    have ht_high : t ≤ (1 / 2 : ℝ) := by
      simpa [t] using hround.2
    nlinarith [sq_nonneg (t - (1 / 2 : ℝ)), sq_nonneg (t + (1 / 2 : ℝ))]
  have hmul :
      S (Sum.inl ()) (Sum.inl ()) * t ^ 2 ≤
        S (Sum.inl ()) (Sum.inl ()) * (1 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_left ht_sq hs_pos.le
  have hs_ne : S (Sum.inl ()) (Sum.inl ()) ≠ 0 := ne_of_gt hs_pos
  have hidentity :=
    Matrix.dotProduct_mulVec_sum_schurComplement_inr S hS_symm hs_ne x₁ y
  calc
    x ⬝ᵥ S.mulVec x =
        S (Sum.inl ()) (Sum.inl ()) * t ^ 2 + y ⬝ᵥ W.mulVec y := by
      simpa [A, B, C, D, W, x, t] using hidentity
    _ ≤ S (Sum.inl ()) (Sum.inl ()) * (1 / 4 : ℝ) + y ⬝ᵥ W.mulVec y :=
      by linarith
    _ = S (Sum.inl ()) (Sum.inl ()) / 4 + y ⬝ᵥ W.mulVec y := by
      ring

/-- Siegel's one-step Hermite comparison after choosing a lower-block short
vector.

Assume the first diagonal entry is the matrix minimum `μ`, and assume `y` is
a nonzero integral vector in the Schur-complement lower block with value at
most `R`.  Rounding the distinguished coordinate and applying the completed
square estimate gives
`μ ≤ μ / 4 + R`.

This is the formal bridge between the lower-rank Hermite witness for `W` and
the displayed inequality on p. 33 of Siegel's lectures. -/
lemma _root_.Matrix.hermite_one_step_bound_of_lower_short_vector {m : Type*}
    [Fintype m] (S : Matrix (Unit ⊕ m) (Unit ⊕ m) ℝ)
    (hS_symm : S.IsSymm) (hs_pos : 0 < S (Sum.inl ()) (Sum.inl ()))
    (μ R : ℝ) (hdiag : S (Sum.inl ()) (Sum.inl ()) = μ)
    (hmin :
      ∀ x : Unit ⊕ m → ℤ, x ≠ 0 →
        μ ≤
          (let xℝ : Unit ⊕ m → ℝ := fun i => (x i : ℝ)
           xℝ ⬝ᵥ S.mulVec xℝ))
    (y : m → ℤ) (hy_ne : y ≠ 0)
    (hy_bound :
      (let A : Matrix Unit Unit ℝ := S.submatrix Sum.inl Sum.inl
       let B : Matrix Unit m ℝ := S.submatrix Sum.inl Sum.inr
       let C : Matrix m Unit ℝ := S.submatrix Sum.inr Sum.inl
       let D : Matrix m m ℝ := S.submatrix Sum.inr Sum.inr
       let W : Matrix m m ℝ := D - C * A⁻¹ * B
       let yℝ : m → ℝ := fun i => (y i : ℝ)
       yℝ ⬝ᵥ W.mulVec yℝ) ≤ R) :
    μ ≤ μ / 4 + R := by
  classical
  let yℝ : m → ℝ := fun i => (y i : ℝ)
  obtain ⟨z, hz⟩ :=
    PositiveDefiniteIntegralLattice.exists_int_add_mem_Icc_neg_half_half
      ((S (Sum.inl ()) (Sum.inl ()))⁻¹ *
        (∑ j, S (Sum.inl ()) (Sum.inr j) * yℝ j))
  let xℤ : Unit ⊕ m → ℤ := Sum.elim (fun _ : Unit => z) y
  have hx_ne : xℤ ≠ 0 := by
    intro hx
    apply hy_ne
    ext i
    exact congr_fun hx (Sum.inr i)
  have hμ_le :
      μ ≤
        (let xℝ : Unit ⊕ m → ℝ := fun i => (xℤ i : ℝ)
         xℝ ⬝ᵥ S.mulVec xℝ) :=
    hmin xℤ hx_ne
  have hround :
      -(1 / 2 : ℝ) ≤
          (z : ℝ) + (S (Sum.inl ()) (Sum.inl ()))⁻¹ *
            (∑ j, S (Sum.inl ()) (Sum.inr j) * yℝ j) ∧
        (z : ℝ) + (S (Sum.inl ()) (Sum.inl ()))⁻¹ *
            (∑ j, S (Sum.inl ()) (Sum.inr j) * yℝ j) ≤ (1 / 2 : ℝ) := by
    simpa [add_comm, add_left_comm, add_assoc] using hz
  have hhalf :=
    Matrix.dotProduct_mulVec_sum_schurComplement_inr_le_of_half_bound
      S hS_symm hs_pos (z : ℝ) yℝ hround
  have hxℝ_eq :
      (fun i : Unit ⊕ m => (xℤ i : ℝ)) =
        Sum.elim (fun _ : Unit => (z : ℝ)) yℝ := by
    ext i
    cases i <;> rfl
  calc
    μ ≤
        (let xℝ : Unit ⊕ m → ℝ := fun i => (xℤ i : ℝ)
         xℝ ⬝ᵥ S.mulVec xℝ) := hμ_le
    _ ≤
        S (Sum.inl ()) (Sum.inl ()) / 4 +
          (let A : Matrix Unit Unit ℝ := S.submatrix Sum.inl Sum.inl
           let B : Matrix Unit m ℝ := S.submatrix Sum.inl Sum.inr
           let C : Matrix m Unit ℝ := S.submatrix Sum.inr Sum.inl
           let D : Matrix m m ℝ := S.submatrix Sum.inr Sum.inr
           let W : Matrix m m ℝ := D - C * A⁻¹ * B
           let yℝ : m → ℝ := fun i => (y i : ℝ)
           yℝ ⬝ᵥ W.mulVec yℝ) := by
      dsimp only
      rw [hxℝ_eq]
      simpa [yℝ] using hhalf
    _ = μ / 4 +
          (let A : Matrix Unit Unit ℝ := S.submatrix Sum.inl Sum.inl
           let B : Matrix Unit m ℝ := S.submatrix Sum.inl Sum.inr
           let C : Matrix m Unit ℝ := S.submatrix Sum.inr Sum.inl
           let D : Matrix m m ℝ := S.submatrix Sum.inr Sum.inr
           let W : Matrix m m ℝ := D - C * A⁻¹ * B
           let yℝ : m → ℝ := fun i => (y i : ℝ)
           yℝ ⬝ᵥ W.mulVec yℝ) := by
      rw [hdiag]
    _ ≤ μ / 4 + R := by
      simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_left hy_bound (μ / 4)

/-- The rank-one Hermite short-vector inequality is elementary.

For rank one, the vector with coordinate `1` has quadratic value equal to the
single matrix entry, hence to `pairingDeterminant`.  The explicit Hermite constant is
also exactly `d` in rank one. -/
theorem fixed_rank_one_positive_pairingDeterminant_hermite_real_bound
    (d : ℤ) (_hd : 0 < d) :
    ∀ L : PositiveDefiniteIntegralLattice 1, L.pairingDeterminant = d →
      ∃ x : Fin 1 → ℤ, x ≠ 0 ∧
        (L.quadForm x : ℝ) ≤ hermiteShortVectorRealBound 1 d := by
  intro L hdet
  let x : Fin 1 → ℤ := fun _ => 1
  refine ⟨x, ?_, ?_⟩
  · intro hx
    have h : x 0 = (0 : ℤ) := congr_fun hx 0
    norm_num [x] at h
  · have hquad : L.quadForm x = d := by
      calc
        L.quadForm x = dotProduct x (L.pairingMatrix.mulVec x) :=
          L.quadForm_eq_dotProduct x
        _ = L.pairingMatrix 0 0 := by
          simp [x, dotProduct, Matrix.mulVec]
        _ = L.pairingDeterminant := by
          simp [pairingDeterminant, Matrix.det_fin_one]
        _ = d := hdet
    have hbound : hermiteShortVectorRealBound 1 d = (d : ℝ) := by
      norm_num [hermiteShortVectorRealBound, Real.rpow_zero, Real.rpow_one]
    rw [hquad, hbound]

/-- The rank-one Hermite matrix inequality is elementary. -/
theorem hermite_positive_definite_matrix_short_vector_bound_rank_one
    (S : Matrix (Fin 1) (Fin 1) ℝ)
    (_hS_symm : S.IsSymm) (_hS_pos : S.PosDef) :
    ∃ x : Fin 1 → ℤ, x ≠ 0 ∧
      (let xℝ : Fin 1 → ℝ := fun i => (x i : ℝ)
       xℝ ⬝ᵥ S.mulVec xℝ) ≤
        Real.rpow (4 / 3 : ℝ) (((1 : ℝ) - 1) / 2) *
          Real.rpow S.det ((1 : ℝ)⁻¹) := by
  let x : Fin 1 → ℤ := fun _ => 1
  refine ⟨x, ?_, ?_⟩
  · intro hx
    have h : x 0 = (0 : ℤ) := congr_fun hx 0
    norm_num [x] at h
  · have hquad :
        (let xℝ : Fin 1 → ℝ := fun i => (x i : ℝ)
         xℝ ⬝ᵥ S.mulVec xℝ) = S 0 0 := by
      simp [x, dotProduct, Matrix.mulVec]
    have hbound :
        Real.rpow (4 / 3 : ℝ) (((1 : ℝ) - 1) / 2) *
            Real.rpow S.det ((1 : ℝ)⁻¹) = S 0 0 := by
      norm_num [Matrix.det_fin_one, Real.rpow_one]
    rw [hquad, hbound]

/-- Feed an explicitly supplied lower-rank Hermite witness theorem for the
Schur complement into Siegel's one-step comparison.

After block-decomposing a positive definite matrix as `Unit ⊕ Fin k`, the
Schur complement `W = D - C * A⁻¹ * B` is positive definite.  Applying the
given rank-`k` Hermite theorem to `W` and then using
`Matrix.hermite_one_step_bound_of_lower_short_vector` gives the displayed
one-step inequality
`μ ≤ μ / 4 + c_k * det(W)^(1/k)`.

This is the induction-hypothesis form of the Schur-complement step. -/
lemma _root_.Matrix.hermite_one_step_bound_of_schurComplement_of_lower_rank_bound
    {k : ℕ} (_hk : 0 < k)
    (hlower :
      ∀ W : Matrix (Fin k) (Fin k) ℝ, W.IsSymm → W.PosDef →
        ∃ y : Fin k → ℤ, y ≠ 0 ∧
          (let yℝ : Fin k → ℝ := fun i => (y i : ℝ)
           yℝ ⬝ᵥ W.mulVec yℝ) ≤
            Real.rpow (4 / 3 : ℝ) (((k : ℝ) - 1) / 2) *
              Real.rpow W.det ((k : ℝ)⁻¹))
    (S : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ)
    (hS_symm : S.IsSymm) (hS_pos : S.PosDef)
    (μ : ℝ) (hdiag : S (Sum.inl ()) (Sum.inl ()) = μ)
    (hmin :
      ∀ x : Unit ⊕ Fin k → ℤ, x ≠ 0 →
        μ ≤
          (let xℝ : Unit ⊕ Fin k → ℝ := fun i => (x i : ℝ)
           xℝ ⬝ᵥ S.mulVec xℝ)) :
    let A : Matrix Unit Unit ℝ := S.submatrix Sum.inl Sum.inl
    let B : Matrix Unit (Fin k) ℝ := S.submatrix Sum.inl Sum.inr
    let C : Matrix (Fin k) Unit ℝ := S.submatrix Sum.inr Sum.inl
    let D : Matrix (Fin k) (Fin k) ℝ := S.submatrix Sum.inr Sum.inr
    let W : Matrix (Fin k) (Fin k) ℝ := D - C * A⁻¹ * B
    μ ≤ μ / 4 +
      Real.rpow (4 / 3 : ℝ) (((k : ℝ) - 1) / 2) *
        Real.rpow W.det ((k : ℝ)⁻¹) := by
  classical
  dsimp only
  let A : Matrix Unit Unit ℝ := S.submatrix Sum.inl Sum.inl
  let B : Matrix Unit (Fin k) ℝ := S.submatrix Sum.inl Sum.inr
  let C : Matrix (Fin k) Unit ℝ := S.submatrix Sum.inr Sum.inl
  let D : Matrix (Fin k) (Fin k) ℝ := S.submatrix Sum.inr Sum.inr
  let W : Matrix (Fin k) (Fin k) ℝ := D - C * A⁻¹ * B
  have hs_pos : 0 < S (Sum.inl ()) (Sum.inl ()) := by
    let e : Unit ⊕ Fin k → ℝ := Sum.elim (fun _ : Unit => 1) (fun _ : Fin k => 0)
    have he : e ≠ 0 := by
      intro he
      have h : e (Sum.inl ()) = 0 := congr_fun he (Sum.inl ())
      norm_num [e] at h
    have hpos := hS_pos.dotProduct_mulVec_pos (x := e) he
    simpa [e, dotProduct, Matrix.mulVec, Fintype.sum_sum_type] using hpos
  have hW_pos : W.PosDef := by
    simpa [A, B, C, D, W] using
      Matrix.PosDef.schurComplement_sum_inr S hS_pos
  have hW_symm : W.IsSymm := by
    refine Matrix.IsSymm.ext ?_
    intro i j
    simpa using hW_pos.isHermitian.apply i j
  let R : ℝ :=
    Real.rpow (4 / 3 : ℝ) (((k : ℝ) - 1) / 2) *
      Real.rpow W.det ((k : ℝ)⁻¹)
  obtain ⟨y, hy_ne, hy_bound⟩ := hlower W hW_symm hW_pos
  exact Matrix.hermite_one_step_bound_of_lower_short_vector
    S hS_symm hs_pos μ R hdiag hmin y hy_ne
      (by simpa [A, B, C, D, W, R] using hy_bound)

/-- The elementary real recurrence algebra in Siegel's Hermite induction.

From the one-step inequality
`μ ≤ μ / 4 + (4 / 3)^((k - 1) / 2) * δ^(1 / k)`, Lean derives
`μ ≤ (4 / 3)^((k + 1) / 2) * δ^(1 / k)`.  This is the formal
`3 / 4` rearrangement and Hermite-constant exponent shift; the next
formal Hermite-induction step is the determinant substitution from
`det(S) = μ * δ` to the rank-`k + 1` bound. -/
lemma _root_.Matrix.hermite_recurrence_bound_of_one_step {k : ℕ} {μ δ : ℝ}
    (hstep :
      μ ≤ μ / 4 +
        Real.rpow (4 / 3 : ℝ) (((k : ℝ) - 1) / 2) *
          Real.rpow δ ((k : ℝ)⁻¹)) :
    μ ≤
      Real.rpow (4 / 3 : ℝ) (((k : ℝ) + 1) / 2) *
        Real.rpow δ ((k : ℝ)⁻¹) := by
  let T : ℝ :=
    Real.rpow (4 / 3 : ℝ) (((k : ℝ) - 1) / 2) *
      Real.rpow δ ((k : ℝ)⁻¹)
  have hT : (3 / 4 : ℝ) * μ ≤ T := by
    nlinarith [hstep]
  have hμ_le : μ ≤ (4 / 3 : ℝ) * T := by
    nlinarith [hT]
  have hbase_pos : 0 < (4 / 3 : ℝ) := by norm_num
  have hpow :
      Real.rpow (4 / 3 : ℝ) (1 + (((k : ℝ) - 1) / 2)) =
        (4 / 3 : ℝ) * Real.rpow (4 / 3 : ℝ) (((k : ℝ) - 1) / 2) := by
    change (4 / 3 : ℝ) ^ (1 + (((k : ℝ) - 1) / 2)) =
      (4 / 3 : ℝ) * (4 / 3 : ℝ) ^ (((k : ℝ) - 1) / 2)
    rw [Real.rpow_add hbase_pos]
    simp [Real.rpow_one]
  calc
    μ ≤ (4 / 3 : ℝ) * T := hμ_le
    _ = Real.rpow (4 / 3 : ℝ) (1 + (((k : ℝ) - 1) / 2)) *
          Real.rpow δ ((k : ℝ)⁻¹) := by
      simp only [T]
      rw [hpow]
      ring
    _ = Real.rpow (4 / 3 : ℝ) (((k : ℝ) + 1) / 2) *
          Real.rpow δ ((k : ℝ)⁻¹) := by
      congr 1
      ring_nf

/-- The determinant/rpow substitution at the end of Siegel's Hermite
induction step.

After the recurrence gives
`μ ≤ (4 / 3)^((k + 1) / 2) * δ^(1 / k)` and the block determinant identity
gives `Δ = μ * δ`, this proves the rank-`k + 1` Hermite bound
`μ ≤ (4 / 3)^(k / 2) * Δ^(1 / (k + 1))`. -/
lemma _root_.Matrix.hermite_rank_succ_bound_of_recurrence_and_det
    {k : ℕ} {μ δ Δ : ℝ} (hk : 0 < k) (hμ : 0 < μ) (hδ : 0 < δ)
    (hΔ : Δ = μ * δ)
    (hrec :
      μ ≤ Real.rpow (4 / 3 : ℝ) (((k : ℝ) + 1) / 2) *
        Real.rpow δ ((k : ℝ)⁻¹)) :
    μ ≤ Real.rpow (4 / 3 : ℝ) ((k : ℝ) / 2) *
      Real.rpow Δ (((k : ℝ) + 1)⁻¹) := by
  let c : ℝ := 4 / 3
  let α : ℝ := (k : ℝ) / ((k : ℝ) + 1)
  let β : ℝ := ((k : ℝ) + 1)⁻¹
  have hc_pos : 0 < c := by norm_num [c]
  have hα_nonneg : 0 ≤ α := by positivity
  have hμ_nonneg : 0 ≤ μ := hμ.le
  have hδ_nonneg : 0 ≤ δ := hδ.le
  have hA_nonneg : 0 ≤ c ^ (((k : ℝ) + 1) / 2) :=
    (Real.rpow_pos_of_pos hc_pos _).le
  have hδpow_nonneg : 0 ≤ δ ^ ((k : ℝ)⁻¹) :=
    Real.rpow_nonneg hδ_nonneg _
  have hpow := Real.rpow_le_rpow hμ_nonneg hrec hα_nonneg
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hμ_nonneg β)
  have hleft : μ ^ α * μ ^ β = μ := by
    rw [← Real.rpow_add hμ α β]
    have hαβ : α + β = 1 := by
      dsimp [α, β]
      field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
    rw [hαβ, Real.rpow_one]
  have hright :
      (c ^ (((k : ℝ) + 1) / 2) * δ ^ ((k : ℝ)⁻¹)) ^ α * μ ^ β =
        c ^ ((k : ℝ) / 2) * Δ ^ β := by
    rw [Real.mul_rpow hA_nonneg hδpow_nonneg]
    rw [← Real.rpow_mul hc_pos.le]
    rw [← Real.rpow_mul hδ_nonneg]
    have hAexp : (((k : ℝ) + 1) / 2) * α = (k : ℝ) / 2 := by
      dsimp [α]
      field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
    have hDexp : (k : ℝ)⁻¹ * α = β := by
      dsimp [α, β]
      field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast (ne_of_gt hk),
        show (k : ℝ) + 1 ≠ 0 by positivity]
    rw [hAexp, hDexp]
    rw [hΔ]
    rw [Real.mul_rpow hμ_nonneg hδ_nonneg]
    ring
  calc
    μ = μ ^ α * μ ^ β := hleft.symm
    _ ≤ (Real.rpow (4 / 3 : ℝ) (((k : ℝ) + 1) / 2) *
            Real.rpow δ ((k : ℝ)⁻¹)) ^ α * μ ^ β := hmul
    _ = Real.rpow c ((k : ℝ) / 2) * Real.rpow Δ β := by
      simpa [c] using hright
    _ = Real.rpow (4 / 3 : ℝ) ((k : ℝ) / 2) *
          Real.rpow Δ (((k : ℝ) + 1)⁻¹) := by
      rfl

/-- The assembled matrix induction step in Siegel's Hermite proof with an
explicit lower-rank Hermite hypothesis.

For a positive definite matrix in `Unit ⊕ Fin k` block form, if the
distinguished diagonal entry is the matrix minimum `μ`, then the already
formal Schur-complement witness from the supplied rank-`k` theorem, recurrence rearrangement,
Schur-complement determinant formula, and final rpow substitution give the
rank-`k + 1` Hermite bound for `μ`.

This is the induction-hypothesis form of the block step. -/
lemma _root_.Matrix.hermite_rank_succ_bound_of_schurComplement_of_lower_rank_bound
    {k : ℕ} (hk : 0 < k)
    (hlower :
      ∀ W : Matrix (Fin k) (Fin k) ℝ, W.IsSymm → W.PosDef →
        ∃ y : Fin k → ℤ, y ≠ 0 ∧
          (let yℝ : Fin k → ℝ := fun i => (y i : ℝ)
           yℝ ⬝ᵥ W.mulVec yℝ) ≤
            Real.rpow (4 / 3 : ℝ) (((k : ℝ) - 1) / 2) *
              Real.rpow W.det ((k : ℝ)⁻¹))
    (S : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ)
    (hS_symm : S.IsSymm) (hS_pos : S.PosDef)
    (μ : ℝ) (hdiag : S (Sum.inl ()) (Sum.inl ()) = μ)
    (hmin :
      ∀ x : Unit ⊕ Fin k → ℤ, x ≠ 0 →
        μ ≤
          (let xℝ : Unit ⊕ Fin k → ℝ := fun i => (x i : ℝ)
           xℝ ⬝ᵥ S.mulVec xℝ)) :
    μ ≤ Real.rpow (4 / 3 : ℝ) ((k : ℝ) / 2) *
      Real.rpow S.det (((k : ℝ) + 1)⁻¹) := by
  classical
  let A : Matrix Unit Unit ℝ := S.submatrix Sum.inl Sum.inl
  let B : Matrix Unit (Fin k) ℝ := S.submatrix Sum.inl Sum.inr
  let C : Matrix (Fin k) Unit ℝ := S.submatrix Sum.inr Sum.inl
  let D : Matrix (Fin k) (Fin k) ℝ := S.submatrix Sum.inr Sum.inr
  let W : Matrix (Fin k) (Fin k) ℝ := D - C * A⁻¹ * B
  have hs_pos : 0 < S (Sum.inl ()) (Sum.inl ()) := by
    let e : Unit ⊕ Fin k → ℝ := Sum.elim (fun _ : Unit => 1) (fun _ : Fin k => 0)
    have he : e ≠ 0 := by
      intro he
      have h : e (Sum.inl ()) = 0 := congr_fun he (Sum.inl ())
      norm_num [e] at h
    have hpos := hS_pos.dotProduct_mulVec_pos (x := e) he
    simpa [e, dotProduct, Matrix.mulVec, Fintype.sum_sum_type] using hpos
  have hμ_pos : 0 < μ := by
    simpa [hdiag] using hs_pos
  have hW_pos : W.PosDef := by
    simpa [A, B, C, D, W] using
      Matrix.PosDef.schurComplement_sum_inr S hS_pos
  have hW_det_pos : 0 < W.det := hW_pos.det_pos
  have hstep :
      μ ≤ μ / 4 +
        Real.rpow (4 / 3 : ℝ) (((k : ℝ) - 1) / 2) *
          Real.rpow W.det ((k : ℝ)⁻¹) := by
    simpa [A, B, C, D, W] using
      Matrix.hermite_one_step_bound_of_schurComplement_of_lower_rank_bound
        hk hlower S hS_symm hS_pos μ hdiag hmin
  have hrec :
      μ ≤ Real.rpow (4 / 3 : ℝ) (((k : ℝ) + 1) / 2) *
        Real.rpow W.det ((k : ℝ)⁻¹) :=
    Matrix.hermite_recurrence_bound_of_one_step hstep
  have hdet : S.det = μ * W.det := by
    have hs_ne : S (Sum.inl ()) (Sum.inl ()) ≠ 0 := ne_of_gt hs_pos
    simpa [A, B, C, D, W, hdiag] using
      Matrix.det_sum_schurComplement_inr S hs_ne
  exact Matrix.hermite_rank_succ_bound_of_recurrence_and_det
    hk hμ_pos hW_det_pos hdet hrec

/-- Symmetry is preserved by an integral basis-change congruence after casting
the basis matrix to `ℝ`.

This is one of the matrix-normal-form transport facts needed to apply the
`Unit ⊕ Fin k` Hermite block lemma after moving an arbitrary minimum vector to
a distinguished coordinate. -/
lemma _root_.Matrix.IsSymm.basis_change_intCast
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm)
    (P : Matrix (Fin n) (Fin n) ℤ) :
    ((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
        (P.map (Int.cast : ℤ → ℝ))).IsSymm := by
  rw [Matrix.IsSymm]
  simp [Matrix.transpose_mul, Matrix.mul_assoc, hS.eq]

/-- Positive definiteness is preserved by an integral unimodular
basis-change congruence after casting the basis matrix to `ℝ`. -/
lemma _root_.Matrix.PosDef.basis_change_intCast_of_isUnit
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (P : Matrix (Fin n) (Fin n) ℤ) (hP : IsUnit P) :
    ((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
        (P.map (Int.cast : ℤ → ℝ))).PosDef := by
  have hP_real : IsUnit (P.map (Int.cast : ℤ → ℝ)) := by
    exact hP.map (RingHom.mapMatrix (Int.castRingHom ℝ))
  have hpos :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff
      (x := S) hP_real).2 hS
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose, Matrix.mul_assoc]
    using hpos

/-- A unimodular integral basis-change congruence preserves the real
determinant after casting the basis matrix to `ℝ`. -/
lemma _root_.Matrix.det_basis_change_intCast_of_isUnit
    (S : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℤ) (hP : IsUnit P) :
    ((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
        (P.map (Int.cast : ℤ → ℝ))).det = S.det := by
  let Pℝ : Matrix (Fin n) (Fin n) ℝ := P.map (Int.cast : ℤ → ℝ)
  have hdetP_unit : IsUnit P.det := by
    rwa [Matrix.isUnit_iff_isUnit_det] at hP
  have hdetP_sq : Pℝ.det * Pℝ.det = (1 : ℝ) := by
    rcases Int.isUnit_iff.mp hdetP_unit with hdet | hdet
    · simp [Pℝ, ← Int.cast_det, hdet]
    · simp [Pℝ, ← Int.cast_det, hdet]
  calc
    ((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
        (P.map (Int.cast : ℤ → ℝ))).det =
        Pℝ.det * S.det * Pℝ.det := by
      simp [Pℝ, Matrix.det_mul, Matrix.det_transpose, Matrix.mul_assoc]
      ring
    _ = S.det := by
      calc
        Pℝ.det * S.det * Pℝ.det = (Pℝ.det * Pℝ.det) * S.det := by ring
        _ = S.det := by simp [hdetP_sq]

/-- Quadratic values are transported by an integral basis-change congruence
after casting the basis matrix to `ℝ`. -/
lemma _root_.Matrix.dotProduct_mulVec_basis_change_intCast
    (S : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) :
    (let zℝ : Fin n → ℝ := fun i => (z i : ℝ)
     zℝ ⬝ᵥ
       (((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
          (P.map (Int.cast : ℤ → ℝ))).mulVec zℝ)) =
      (let Pzℝ : Fin n → ℝ := fun i => (P.mulVec z i : ℝ)
       Pzℝ ⬝ᵥ S.mulVec Pzℝ) := by
  let Pℝ : Matrix (Fin n) (Fin n) ℝ := P.map (Int.cast : ℤ → ℝ)
  let zℝ : Fin n → ℝ := fun i => (z i : ℝ)
  let Pzℝ : Fin n → ℝ := fun i => (P.mulVec z i : ℝ)
  have hPz : Pℝ.mulVec zℝ = Pzℝ := by
    ext i
    simp [Pℝ, zℝ, Pzℝ, Matrix.mulVec, dotProduct]
  calc
    zℝ ⬝ᵥ ((Pℝᵀ * S * Pℝ).mulVec zℝ)
        = (zℝ ᵥ* (Pℝᵀ * S * Pℝ)) ⬝ᵥ zℝ := by
          rw [dotProduct_mulVec]
    _ = (((zℝ ᵥ* Pℝᵀ) ᵥ* S) ᵥ* Pℝ) ⬝ᵥ zℝ := by
          simp [Matrix.mul_assoc]
    _ = ((Pℝ *ᵥ zℝ) ᵥ* S) ⬝ᵥ (Pℝ *ᵥ zℝ) := by
          rw [← dotProduct_mulVec]
          rw [vecMul_transpose]
    _ = Pzℝ ⬝ᵥ S.mulVec Pzℝ := by
          rw [hPz]
          exact (dotProduct_mulVec Pzℝ S Pzℝ).symm

/-- A matrix minimum inequality transports through an integral unimodular
basis-change congruence. -/
lemma _root_.Matrix.minimum_le_basis_change_intCast_of_isUnit
    (S : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℤ) (hP : IsUnit P) (μ : ℝ)
    (hmin :
      ∀ x : Fin n → ℤ, x ≠ 0 →
        μ ≤
          (let xℝ : Fin n → ℝ := fun i => (x i : ℝ)
           xℝ ⬝ᵥ S.mulVec xℝ)) :
    ∀ z : Fin n → ℤ, z ≠ 0 →
      μ ≤
        (let zℝ : Fin n → ℝ := fun i => (z i : ℝ)
         zℝ ⬝ᵥ
           (((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
              (P.map (Int.cast : ℤ → ℝ))).mulVec zℝ)) := by
  intro z hz
  have hPz_ne : P.mulVec z ≠ 0 := by
    have hinj : Function.Injective P.mulVec :=
      Matrix.mulVec_injective_of_isUnit hP
    intro hPz
    apply hz
    exact hinj (by simpa using hPz)
  calc
    μ ≤
        (let Pzℝ : Fin n → ℝ := fun i => (P.mulVec z i : ℝ)
         Pzℝ ⬝ᵥ S.mulVec Pzℝ) :=
      hmin (P.mulVec z) hPz_ne
    _ =
        (let zℝ : Fin n → ℝ := fun i => (z i : ℝ)
         zℝ ⬝ᵥ
           (((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
              (P.map (Int.cast : ℤ → ℝ))).mulVec zℝ)) :=
      (Matrix.dotProduct_mulVec_basis_change_intCast S P z).symm

/-- The distinguished diagonal entry after a basis change is the original
quadratic value of the corresponding basis vector. -/
lemma _root_.Matrix.basis_change_intCast_apply_self_eq_quadratic_of_mulVec
    (S : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (x : Fin n → ℤ)
    (hx : P.mulVec ((Pi.basisFun ℤ (Fin n)) j) = x) :
    ((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
        (P.map (Int.cast : ℤ → ℝ))) j j =
      (let xℝ : Fin n → ℝ := fun i => (x i : ℝ)
       xℝ ⬝ᵥ S.mulVec xℝ) := by
  let e : Fin n → ℤ := (Pi.basisFun ℤ (Fin n)) j
  have htransport := Matrix.dotProduct_mulVec_basis_change_intCast S P e
  have he_left :
      (let eℝ : Fin n → ℝ := fun i => (e i : ℝ)
       eℝ ⬝ᵥ
         (((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
            (P.map (Int.cast : ℤ → ℝ))).mulVec eℝ)) =
        ((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
          (P.map (Int.cast : ℤ → ℝ))) j j := by
    let A : Matrix (Fin n) (Fin n) ℝ :=
      (P.map (Int.cast : ℤ → ℝ))ᵀ * S * (P.map (Int.cast : ℤ → ℝ))
    change (∑ a, (e a : ℝ) * (∑ b, A a b * (e b : ℝ))) = A j j
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp [e]
      · intro b _ hb
        simp [e, Pi.single_eq_of_ne hb]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    · intro a _ ha
      simp [e, Pi.single_eq_of_ne ha]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have he_right :
      (let Peℝ : Fin n → ℝ := fun i => (P.mulVec e i : ℝ)
       Peℝ ⬝ᵥ S.mulVec Peℝ) =
        (let xℝ : Fin n → ℝ := fun i => (x i : ℝ)
         xℝ ⬝ᵥ S.mulVec xℝ) := by
    subst x
    rfl
  calc
    ((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
        (P.map (Int.cast : ℤ → ℝ))) j j =
        (let eℝ : Fin n → ℝ := fun i => (e i : ℝ)
         eℝ ⬝ᵥ
           (((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
              (P.map (Int.cast : ℤ → ℝ))).mulVec eℝ)) := he_left.symm
    _ =
        (let Peℝ : Fin n → ℝ := fun i => (P.mulVec e i : ℝ)
         Peℝ ⬝ᵥ S.mulVec Peℝ) := htransport
    _ =
        (let xℝ : Fin n → ℝ := fun i => (x i : ℝ)
         xℝ ⬝ᵥ S.mulVec xℝ) := he_right

/-- Symmetry is preserved when a square matrix is reindexed by an equivalence. -/
lemma _root_.Matrix.IsSymm.submatrix_equiv
    {α β : Type*} (S : Matrix α α ℝ) (e : β ≃ α) (hS : S.IsSymm) :
    (S.submatrix e e).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  simpa [Matrix.submatrix] using congr_fun (congr_fun hS.eq (e i)) (e j)

/-- Integral quadratic values are unchanged by reindexing both rows and columns
by an equivalence. -/
lemma _root_.Matrix.dotProduct_mulVec_submatrix_equiv_int
    {α β : Type*} [Fintype α] [Fintype β]
    (S : Matrix α α ℝ) (e : β ≃ α) (x : β → ℤ) :
    (let xℝ : β → ℝ := fun i => (x i : ℝ)
     xℝ ⬝ᵥ (S.submatrix e e).mulVec xℝ) =
      (let yℝ : α → ℝ := fun i => (x (e.symm i) : ℝ)
       yℝ ⬝ᵥ S.mulVec yℝ) := by
  exact Matrix.dotProduct_mulVec_submatrix_equiv S e (fun i : β => (x i : ℝ))

/-- In rank one, the quadratic matrix is determined by its determinant. -/
lemma rank_one_pairingMatrix_eq_of_pairingDeterminant_eq {L L' : PositiveDefiniteIntegralLattice 1}
    (hdet : L.pairingDeterminant = L'.pairingDeterminant) :
    L.pairingMatrix = L'.pairingMatrix := by
  ext i j
  fin_cases i
  fin_cases j
  simpa [pairingDeterminant, Matrix.det_fin_one] using hdet

/-- In rank one, a positive-definite integral lattice is determined by
`pairingDeterminant`. -/
lemma rank_one_eq_of_pairingDeterminant_eq {L L' : PositiveDefiniteIntegralLattice 1}
    (hdet : L.pairingDeterminant = L'.pairingDeterminant) : L = L' := by
  obtain ⟨F, hsym, hpos⟩ := L
  obtain ⟨F', hsym', hpos'⟩ := L'
  have hF : F = F' := rank_one_pairingMatrix_eq_of_pairingDeterminant_eq hdet
  cases hF
  congr

/-- The fixed-determinant isometry-class set is finite in rank one.  Indeed,
the single entry of a `1 × 1` quadratic matrix is its determinant, so a fixed
`pairingDeterminant` determines the based lattice itself. -/
theorem fixed_rank_one_pairingDeterminant_isometry_classes_finite (d : ℤ) :
    Set.Finite { C : Set (PositiveDefiniteIntegralLattice 1) |
      ∃ L : PositiveDefiniteIntegralLattice 1, L.pairingDeterminant = d ∧ C = L.globalIsometryClass } := by
  classical
  by_cases hnonempty : ∃ L : PositiveDefiniteIntegralLattice 1, L.pairingDeterminant = d
  · obtain ⟨L0, hL0⟩ := hnonempty
    refine Set.Finite.subset (Set.finite_singleton L0.globalIsometryClass) ?_
    intro C hC
    obtain ⟨L, hdet, rfl⟩ := hC
    have hL : L = L0 := rank_one_eq_of_pairingDeterminant_eq (hdet.trans hL0.symm)
    simp [hL]
  · have h_empty :
        { C : Set (PositiveDefiniteIntegralLattice 1) |
          ∃ L : PositiveDefiniteIntegralLattice 1, L.pairingDeterminant = d ∧ C = L.globalIsometryClass } = ∅ := by
      ext C
      constructor
      · rintro ⟨L, hdet, hC⟩
        exact (hnonempty ⟨L, hdet⟩).elim
      · intro hC
        simp at hC
    simp [h_empty]

/-- An integral vector is primitive when its coordinates generate the unit
ideal in `ℤ`. -/
def IsPrimitiveVector (x : Fin n → ℤ) : Prop :=
  Ideal.span (Set.range x) = ⊤

/-- A primitive coordinate vector has a Bezout dual row.

This is the algebraic first step in normalizing the varying primitive minimum
vector in the fixed-index reconstruction: the coordinates of `x` admit an
integral linear combination equal to `1`. -/
lemma exists_int_linear_combination_eq_one_of_isPrimitiveVector
    (x : Fin n → ℤ) (hx : IsPrimitiveVector x) :
    ∃ c : Fin n → ℤ, (∑ i, c i * x i) = 1 := by
  classical
  have htop : (1 : ℤ) ∈ Submodule.span ℤ (Set.range x) := by
    change (1 : ℤ) ∈ Ideal.span (Set.range x)
    rw [hx]
    simp
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at htop
  rcases htop with ⟨c, hc⟩
  refine ⟨fun i => c i, ?_⟩
  simpa [Finsupp.sum_fintype, smul_eq_mul, mul_comm] using hc

/-- A primitive coordinate vector admits an integral linear functional taking
value `1` on it. -/
lemma exists_linearForm_apply_eq_one_of_isPrimitiveVector
    (x : Fin n → ℤ) (hx : IsPrimitiveVector x) :
    ∃ f : (Fin n → ℤ) →ₗ[ℤ] ℤ, f x = 1 := by
  classical
  rcases exists_int_linear_combination_eq_one_of_isPrimitiveVector x hx with
    ⟨c, hc⟩
  refine ⟨
    { toFun := fun y => ∑ i, c i * y i
      map_add' := by
        intro y z
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r y
        calc
          ∑ i, c i * (r * y i) = ∑ i, r * (c i * y i) := by
            apply Finset.sum_congr rfl
            intro i _hi
            ring
          _ = r * ∑ i, c i * y i := by
            rw [Finset.mul_sum] },
    hc⟩

/-- A linear functional taking value `1` on `x` makes the line `ℤx`
disjoint from its kernel. -/
lemma disjoint_span_singleton_ker_linearForm_of_apply_eq_one
    (x : Fin n → ℤ) (f : (Fin n → ℤ) →ₗ[ℤ] ℤ) (hf : f x = 1) :
    Disjoint (Submodule.span ℤ ({x} : Set (Fin n → ℤ))) (LinearMap.ker f) := by
  rw [Submodule.disjoint_def]
  intro y hyspan hyker
  rw [Submodule.mem_span_singleton] at hyspan
  rcases hyspan with ⟨r, rfl⟩
  rw [LinearMap.mem_ker] at hyker
  change f (r • x) = 0 at hyker
  have hfr : f (r • x) = r := by
    calc
      f (r • x) = r • f x := f.map_smul r x
      _ = r := by simp [hf]
  have hr : r = 0 := by
    rw [← hfr]
    exact hyker
  simp [hr]

/-- A linear functional taking value `1` on `x` splits the ambient coordinate
lattice as the line `ℤx` plus the kernel of the functional. -/
lemma span_singleton_sup_ker_linearForm_eq_top_of_apply_eq_one
    (x : Fin n → ℤ) (f : (Fin n → ℤ) →ₗ[ℤ] ℤ) (hf : f x = 1) :
    Submodule.span ℤ ({x} : Set (Fin n → ℤ)) ⊔ LinearMap.ker f = ⊤ := by
  rw [eq_top_iff]
  intro y _hy
  refine Submodule.mem_sup.2
    ⟨(f y) • x, ?_, y - (f y) • x, ?_, ?_⟩
  · rw [Submodule.mem_span_singleton]
    exact ⟨f y, rfl⟩
  · rw [LinearMap.mem_ker]
    change f (y - (f y) • x) = 0
    rw [map_sub]
    have hline : f ((f y) • x) = f y := by
      calc
        f ((f y) • x) = (f y) • f x := f.map_smul (f y) x
        _ = f y := by simp [hf]
    rw [hline]
    simp
  · simp

/-- A Bezout dual row lets one choose finite coordinates on its kernel and
extend the primitive line to an ambient coordinate basis.

This is the finite-coordinate input for the fixed-index normal-form step:
after the split `ℤx ⊕ ker(f) = ℤ^n`, Mathlib's PID basis theorem gives a
`Fin m`-indexed basis of `ker(f)`, and the product basis sends the distinguished
left index to the original primitive vector `x`. -/
lemma exists_basis_sum_ker_linearForm_of_apply_eq_one
    (x : Fin n → ℤ) (f : (Fin n → ℤ) →ₗ[ℤ] ℤ) (hf : f x = 1) :
    ∃ m : ℕ, ∃ b : Module.Basis (Unit ⊕ Fin m) ℤ (Fin n → ℤ),
      b (Sum.inl ()) = x ∧
        ∀ j : Fin m, b (Sum.inr j) ∈ LinearMap.ker f := by
  classical
  let p : Submodule ℤ (Fin n → ℤ) :=
    Submodule.span ℤ ({x} : Set (Fin n → ℤ))
  let q : Submodule ℤ (Fin n → ℤ) := LinearMap.ker f
  have hx_ne : x ≠ 0 := by
    intro hx
    rw [hx, map_zero] at hf
    norm_num at hf
  have hpq : IsCompl p q := by
    refine ⟨?_, ?_⟩
    · exact disjoint_span_singleton_ker_linearForm_of_apply_eq_one x f hf
    · rw [codisjoint_iff]
      exact span_singleton_sup_ker_linearForm_eq_top_of_apply_eq_one x f hf
  let bp : Module.Basis Unit ℤ p :=
    (Module.Basis.singleton Unit ℤ).map
      (LinearEquiv.coord ℤ (Fin n → ℤ) x hx_ne).symm
  have hx_mem : x ∈ p := Submodule.mem_span_singleton_self x
  have hbp : bp () = (⟨x, hx_mem⟩ : p) := by
    simp [bp, p, LinearEquiv.toSpanNonzeroSingleton_one ℤ (Fin n → ℤ) x hx_ne]
  rcases Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) q with ⟨m, bq⟩
  let b : Module.Basis (Unit ⊕ Fin m) ℤ (Fin n → ℤ) :=
    (bp.prod bq).map (Submodule.prodEquivOfIsCompl p q hpq)
  refine ⟨m, b, ?_, ?_⟩
  · change Submodule.prodEquivOfIsCompl p q hpq ((bp.prod bq) (Sum.inl ())) = x
    simp [hbp]
  · intro j
    change Submodule.prodEquivOfIsCompl p q hpq ((bp.prod bq) (Sum.inr j)) ∈ q
    simp

/-- Reindex a primitive-line/kernel basis by `Fin n` and extract its square
unimodular coordinate matrix.

This is the algebraic reindexing step in the fixed-index normal-form argument:
given a basis indexed by `Unit ⊕ Fin m`, whose left vector is the primitive
vector and whose right vectors lie in the Bezout kernel, Lean identifies
`m + 1 = n`, reindexes the basis by `Fin n`, and builds the corresponding
unimodular integer matrix in the standard coordinate basis. -/
lemma exists_fin_basis_unimodular_matrix_of_basis_sum_ker_linearForm
    {m : ℕ} (x : Fin n → ℤ) (f : (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (b : Module.Basis (Unit ⊕ Fin m) ℤ (Fin n → ℤ))
    (hb_line : b (Sum.inl ()) = x)
    (hb_ker : ∀ j : Fin m, b (Sum.inr j) ∈ LinearMap.ker f) :
    ∃ _hmn : m + 1 = n, ∃ e : Unit ⊕ Fin m ≃ Fin n,
      ∃ bFin : Module.Basis (Fin n) ℤ (Fin n → ℤ),
        bFin (e (Sum.inl ())) = x ∧
          (∀ j : Fin m, bFin (e (Sum.inr j)) ∈ LinearMap.ker f) ∧
            ∃ P : Matrix (Fin n) (Fin n) ℤ,
              IsUnit P ∧ ∀ i j, P i j = bFin j i := by
  classical
  have hmn : m + 1 = n := by
    have h := Module.finrank_eq_card_basis b
    simp at h
    omega
  have hmn' : 1 + m = n := by omega
  let e : Unit ⊕ Fin m ≃ Fin n :=
    ((Equiv.sumCongr (finOneEquiv.symm) (Equiv.refl (Fin m))).trans
      finSumFinEquiv).trans (finCongr hmn')
  let bFin : Module.Basis (Fin n) ℤ (Fin n → ℤ) := b.reindex e
  let P : Matrix (Fin n) (Fin n) ℤ := (Pi.basisFun ℤ (Fin n)).toMatrix bFin
  refine ⟨hmn, e, bFin, ?_, ?_, P, ?_, ?_⟩
  · simp [bFin, hb_line]
  · intro j
    simpa [bFin] using hb_ker j
  · haveI : Invertible P := (Pi.basisFun ℤ (Fin n)).invertibleToMatrix bFin
    exact isUnit_of_invertible P
  · intro i j
    change (Pi.basisFun ℤ (Fin n)).toMatrix bFin i j = bFin j i
    rw [Module.Basis.toMatrix_apply]
    rfl

/-- A primitive coordinate vector admits a Bezout row whose kernel has finite
coordinates extending the primitive line to an ambient basis. -/
lemma exists_linearForm_basis_sum_ker_of_isPrimitiveVector
    (x : Fin n → ℤ) (hx : IsPrimitiveVector x) :
    ∃ f : (Fin n → ℤ) →ₗ[ℤ] ℤ, ∃ m : ℕ,
      ∃ b : Module.Basis (Unit ⊕ Fin m) ℤ (Fin n → ℤ),
        f x = 1 ∧ b (Sum.inl ()) = x ∧
          ∀ j : Fin m, b (Sum.inr j) ∈ LinearMap.ker f := by
  rcases exists_linearForm_apply_eq_one_of_isPrimitiveVector x hx with ⟨f, hf⟩
  rcases exists_basis_sum_ker_linearForm_of_apply_eq_one x f hf with
    ⟨m, b, hb_line, hb_ker⟩
  exact ⟨f, m, b, hf, hb_line, hb_ker⟩

/-- A primitive coordinate vector admits a `Fin n`-indexed ambient basis with
an explicit unimodular coordinate matrix.

This packages the Bezout dual row, the finite kernel basis, and the
`Unit ⊕ Fin m` to `Fin n` reindexing.  It is the square-matrix normalization
input for the remaining fixed-index source reconstruction: the primitive
vector is one distinguished column of a unimodular coordinate matrix, and the
other columns lie in the kernel of the chosen dual functional. -/
lemma exists_linearForm_fin_basis_unimodular_matrix_of_isPrimitiveVector
    (x : Fin n → ℤ) (hx : IsPrimitiveVector x) :
    ∃ f : (Fin n → ℤ) →ₗ[ℤ] ℤ, ∃ m : ℕ, ∃ _hmn : m + 1 = n,
      ∃ e : Unit ⊕ Fin m ≃ Fin n,
        ∃ bFin : Module.Basis (Fin n) ℤ (Fin n → ℤ),
          f x = 1 ∧ bFin (e (Sum.inl ())) = x ∧
            (∀ j : Fin m, bFin (e (Sum.inr j)) ∈ LinearMap.ker f) ∧
              ∃ P : Matrix (Fin n) (Fin n) ℤ,
                IsUnit P ∧ ∀ i j, P i j = bFin j i := by
  rcases exists_linearForm_basis_sum_ker_of_isPrimitiveVector x hx with
    ⟨f, m, b, hf, hb_line, hb_ker⟩
  rcases exists_fin_basis_unimodular_matrix_of_basis_sum_ker_linearForm
      x f b hb_line hb_ker with
    ⟨hmn, e, bFin, hbFin_line, hbFin_ker, P, hP_unit, hP⟩
  exact ⟨f, m, hmn, e, bFin, hf, hbFin_line, hbFin_ker, P, hP_unit, hP⟩

/-- The primitive-line basis normalization can be read as a matrix-vector
identity: the coordinate unit vector attached to the distinguished line is
sent to the primitive vector by the unimodular basis matrix. -/
lemma exists_linearForm_fin_basis_unimodular_matrix_mulVec_single_of_isPrimitiveVector
    (x : Fin n → ℤ) (hx : IsPrimitiveVector x) :
    ∃ f : (Fin n → ℤ) →ₗ[ℤ] ℤ, ∃ m : ℕ, ∃ _hmn : m + 1 = n,
      ∃ e : Unit ⊕ Fin m ≃ Fin n,
        ∃ bFin : Module.Basis (Fin n) ℤ (Fin n → ℤ),
          f x = 1 ∧ bFin (e (Sum.inl ())) = x ∧
            (∀ j : Fin m, bFin (e (Sum.inr j)) ∈ LinearMap.ker f) ∧
              ∃ P : Matrix (Fin n) (Fin n) ℤ,
                IsUnit P ∧ (∀ i j, P i j = bFin j i) ∧
                  P.mulVec ((Pi.basisFun ℤ (Fin n)) (e (Sum.inl ()))) = x := by
  rcases exists_linearForm_fin_basis_unimodular_matrix_of_isPrimitiveVector
      x hx with
    ⟨f, m, hmn, e, bFin, hf, hbFin_line, hbFin_ker, P, hP_unit, hP⟩
  refine ⟨f, m, hmn, e, bFin, hf, hbFin_line, hbFin_ker, P, hP_unit, hP, ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, hP]
  rw [← hbFin_line]
  change (∑ j : Fin n,
      bFin j i * ((Pi.basisFun ℤ (Fin n)) (e (Sum.inl ()))) j) =
    bFin (e (Sum.inl ())) i
  calc
    (∑ j : Fin n,
        bFin j i * ((Pi.basisFun ℤ (Fin n)) (e (Sum.inl ()))) j) =
        bFin (e (Sum.inl ())) i *
          ((Pi.basisFun ℤ (Fin n)) (e (Sum.inl ()))) (e (Sum.inl ())) := by
          refine Finset.sum_eq_single
            (s := (Finset.univ : Finset (Fin n)))
            (f := fun j : Fin n =>
              bFin j i * ((Pi.basisFun ℤ (Fin n)) (e (Sum.inl ()))) j)
            (e (Sum.inl ())) ?_ ?_
          · intro j _hj hne
            simp [Pi.single_eq_of_ne hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))
    _ = bFin (e (Sum.inl ())) i := by
      simp

/-- The ideal generated by a finite family of integers is generated by their
`Finset.gcd`.

This is the coordinate-content bridge used to relate the project definition of
primitive vectors to the standard gcd normalization of an integral vector. -/
lemma span_finset_image_eq_span_gcd {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℤ) :
    Ideal.span (Set.image f (s : Set α)) = Ideal.span ({s.gcd f} : Set ℤ) := by
  classical
  refine s.induction_on ?empty ?insert
  · simp
  · intro a s _ha ih
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, ih]
    rw [Finset.gcd_insert]
    rw [span_gcd]
    simp [Ideal.span_insert]

/-- If the gcd of the coordinates is one, then the vector is primitive in the
coordinate-ideal sense. -/
lemma isPrimitiveVector_of_finset_gcd_eq_one (x : Fin n → ℤ)
    (hgcd : (Finset.univ.gcd x) = 1) : IsPrimitiveVector x := by
  simpa [IsPrimitiveVector, hgcd]
    using span_finset_image_eq_span_gcd
      (s := (Finset.univ : Finset (Fin n))) (f := x)

/-- Every nonzero integral coordinate vector is a nonzero integer multiple of
a vector whose coordinate gcd is one.

This is the formal version of dividing a vector by the gcd of its coordinates,
which is the first algebraic step behind choosing a primitive minimum vector
in Schulze--Pillot's fixed-determinant class-number proof. -/
lemma exists_gcd_one_multiple_of_nonzero (x : Fin n → ℤ) (hx : x ≠ 0) :
    ∃ c : ℤ, ∃ z : Fin n → ℤ,
      c ≠ 0 ∧ (Finset.univ.gcd z) = 1 ∧ x = c • z := by
  classical
  obtain ⟨i, hxi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (funext h)
  let c : ℤ := Finset.univ.gcd x
  let z : Fin n → ℤ := fun i => x i / c
  have hc_ne : c ≠ 0 :=
    Finset.gcd_ne_zero_iff.mpr ⟨i, Finset.mem_univ i, hxi⟩
  have hz_gcd : (Finset.univ.gcd z) = 1 :=
    Finset.gcd_div_eq_one (s := (Finset.univ : Finset (Fin n)))
      (f := x) (i := i) (Finset.mem_univ i) hxi
  refine ⟨c, z, hc_ne, hz_gcd, ?_⟩
  ext j
  change x j = c * (x j / c)
  rw [Int.mul_ediv_cancel']
  exact Finset.gcd_dvd (s := (Finset.univ : Finset (Fin n))) (f := x)
    (Finset.mem_univ j)

/-- A vector attaining the positive minimum of the quadratic form is primitive.

If a minimum vector were a nonunit multiple of another integral vector, the
quadratic homogeneity would divide its positive value by a square and produce
a smaller nonzero value, contradicting minimality. -/
lemma isPrimitiveVector_of_quadForm_minimum (L : PositiveDefiniteIntegralLattice n) {μ : ℤ}
    (hμ : 0 < μ) {x : Fin n → ℤ} (hx_ne : x ≠ 0)
    (hx_value : L.quadForm x = μ)
    (hx_minimum : ∀ y : Fin n → ℤ, y ≠ 0 → μ ≤ L.quadForm y) :
    IsPrimitiveVector x := by
  classical
  rcases exists_gcd_one_multiple_of_nonzero x hx_ne with
    ⟨c, z, hc_ne, hz_gcd, hx_eq⟩
  have hz_ne : z ≠ 0 := by
    intro hz
    apply hx_ne
    rw [hx_eq, hz]
    simp
  have hquad_z_pos : 0 < L.quadForm z := L.quadForm_pos hz_ne
  have hμ_eq : μ = c ^ 2 * L.quadForm z := by
    rw [← hx_value, hx_eq, L.quadForm_smul]
  have hmul_le : c ^ 2 * L.quadForm z ≤ L.quadForm z := by
    rw [← hμ_eq]
    exact hx_minimum z hz_ne
  have hc_sq_one : c ^ 2 = 1 := by
    have hc_sq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
    nlinarith
  rcases sq_eq_one_iff.mp hc_sq_one with hc | hc
  · simpa [hx_eq, hc] using isPrimitiveVector_of_finset_gcd_eq_one z hz_gcd
  · apply isPrimitiveVector_of_finset_gcd_eq_one
    have hx_gcd : Finset.univ.gcd x = 1 := by
      rw [hx_eq, hc]
      simpa [hz_gcd] using
        (Finset.gcd_mul_left (s := (Finset.univ : Finset (Fin n)))
          (f := z) (a := (-1 : ℤ)))
    exact hx_gcd

/-- A nonzero integral vector attaining a positive real matrix minimum is
primitive.

This is the matrix-form analogue of
`isPrimitiveVector_of_quadForm_minimum`, needed in the Hermite normal-form
setup before extending a minimum vector to a unimodular integral basis. -/
lemma _root_.Matrix.isPrimitiveVector_of_dotProduct_mulVec_minimum
    (S : Matrix (Fin n) (Fin n) ℝ) {μ : ℝ} {x : Fin n → ℤ}
    (hμ : 0 < μ) (hx_ne : x ≠ 0)
    (hx_value :
      (let xℝ : Fin n → ℝ := fun i => (x i : ℝ)
       xℝ ⬝ᵥ S.mulVec xℝ) = μ)
    (hx_minimum :
      ∀ y : Fin n → ℤ, y ≠ 0 →
        μ ≤
          (let yℝ : Fin n → ℝ := fun i => (y i : ℝ)
           yℝ ⬝ᵥ S.mulVec yℝ)) :
    IsPrimitiveVector x := by
  classical
  rcases exists_gcd_one_multiple_of_nonzero x hx_ne with
    ⟨c, z, hc_ne, hz_gcd, hx_eq⟩
  have hz_ne : z ≠ 0 := by
    intro hz
    apply hx_ne
    rw [hx_eq, hz]
    simp
  let zℝ : Fin n → ℝ := fun i => (z i : ℝ)
  let qz : ℝ := zℝ ⬝ᵥ S.mulVec zℝ
  have hx_value_scaled : μ = (c : ℝ) ^ 2 * qz := by
    rw [← hx_value]
    dsimp only
    subst x
    simp [zℝ, qz, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm, pow_two]
  have hqz_pos : 0 < qz := by
    have hc_sq_pos : 0 < (c : ℝ) ^ 2 := by
      exact sq_pos_of_ne_zero (by exact_mod_cast hc_ne)
    nlinarith [hμ, hx_value_scaled]
  have hmul_le : (c : ℝ) ^ 2 * qz ≤ qz := by
    rw [← hx_value_scaled]
    exact hx_minimum z hz_ne
  have hc_sq_le_one : (c : ℝ) ^ 2 ≤ 1 := by
    nlinarith [hqz_pos, hmul_le]
  have hc_sq_one : c ^ 2 = 1 := by
    have hc_sq_pos : (0 : ℤ) < c ^ 2 := sq_pos_of_ne_zero hc_ne
    have hc_sq_le_one_int : c ^ 2 ≤ 1 := by
      exact_mod_cast hc_sq_le_one
    omega
  rcases sq_eq_one_iff.mp hc_sq_one with hc | hc
  · simpa [hx_eq, hc] using isPrimitiveVector_of_finset_gcd_eq_one z hz_gcd
  · apply isPrimitiveVector_of_finset_gcd_eq_one
    have hx_gcd : Finset.univ.gcd x = 1 := by
      rw [hx_eq, hc]
      simpa [hz_gcd] using
        (Finset.gcd_mul_left (s := (Finset.univ : Finset (Fin n)))
          (f := z) (a := (-1 : ℤ)))
    exact hx_gcd

/-- Rank-at-least-two Hermite normal-form data up to the final reindexing.

For an arbitrary positive definite real matrix, Lean now chooses an integral
minimum vector, proves it primitive, extends it to a unimodular integral
basis, and transports the matrix-minimum hypotheses through the corresponding
basis-change congruence.  The remaining normal-form work is to reindex the
resulting `Fin n` matrix along `e : Unit ⊕ Fin m ≃ Fin n` and apply
`Matrix.hermite_rank_succ_bound_of_schurComplement`. -/
lemma _root_.Matrix.exists_rankAtLeastTwo_minimum_basis_change_to_distinguished
    (S : Matrix (Fin n) (Fin n) ℝ) (hS_symm : S.IsSymm) (hS_pos : S.PosDef)
    (hn : 2 ≤ n) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ x : Fin n → ℤ, x ≠ 0 ∧
      IsPrimitiveVector x ∧
      (let xℝ : Fin n → ℝ := fun i => (x i : ℝ)
       xℝ ⬝ᵥ S.mulVec xℝ) = μ ∧
      (∀ y : Fin n → ℤ, y ≠ 0 → μ ≤
        (let yℝ : Fin n → ℝ := fun i => (y i : ℝ)
         yℝ ⬝ᵥ S.mulVec yℝ)) ∧
      ∃ m : ℕ, 0 < m ∧ ∃ _hmn : m + 1 = n,
        ∃ e : Unit ⊕ Fin m ≃ Fin n,
          ∃ P : Matrix (Fin n) (Fin n) ℤ,
            IsUnit P ∧
              P.mulVec ((Pi.basisFun ℤ (Fin n)) (e (Sum.inl ()))) = x ∧
              ((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
                  (P.map (Int.cast : ℤ → ℝ))).IsSymm ∧
              ((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
                  (P.map (Int.cast : ℤ → ℝ))).PosDef ∧
              ((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
                  (P.map (Int.cast : ℤ → ℝ))).det = S.det ∧
              ((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
                  (P.map (Int.cast : ℤ → ℝ)))
                    (e (Sum.inl ())) (e (Sum.inl ())) = μ ∧
              ∀ z : Fin n → ℤ, z ≠ 0 →
                μ ≤
                  (let zℝ : Fin n → ℝ := fun i => (z i : ℝ)
                   zℝ ⬝ᵥ
                    (((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
                      (P.map (Int.cast : ℤ → ℝ))).mulVec zℝ)) := by
  classical
  rcases Matrix.exists_dotProduct_mulVec_int_minimum_value S hS_pos (by omega) with
    ⟨μ, hμ_pos, x, hx_ne, hx_value, hx_minimum⟩
  have hx_primitive : IsPrimitiveVector x :=
    Matrix.isPrimitiveVector_of_dotProduct_mulVec_minimum
      S hμ_pos hx_ne hx_value hx_minimum
  rcases exists_linearForm_fin_basis_unimodular_matrix_mulVec_single_of_isPrimitiveVector
      x hx_primitive with
    ⟨_f, m, hmn, e, _bFin, _hf, _hbFin_line, _hbFin_ker,
      P, hP_unit, _hP, hP_mul⟩
  have hm_pos : 0 < m := by omega
  have hT_symm :
      ((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
          (P.map (Int.cast : ℤ → ℝ))).IsSymm :=
    Matrix.IsSymm.basis_change_intCast hS_symm P
  have hT_pos :
      ((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
          (P.map (Int.cast : ℤ → ℝ))).PosDef :=
    Matrix.PosDef.basis_change_intCast_of_isUnit hS_pos P hP_unit
  have hT_det :
      ((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
          (P.map (Int.cast : ℤ → ℝ))).det = S.det :=
    Matrix.det_basis_change_intCast_of_isUnit S P hP_unit
  have hT_diag :
      ((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
          (P.map (Int.cast : ℤ → ℝ)))
            (e (Sum.inl ())) (e (Sum.inl ())) = μ := by
    have hdiag :=
      Matrix.basis_change_intCast_apply_self_eq_quadratic_of_mulVec
        S P (e (Sum.inl ())) x hP_mul
    simpa [hx_value] using hdiag
  have hT_min :
      ∀ z : Fin n → ℤ, z ≠ 0 →
        μ ≤
          (let zℝ : Fin n → ℝ := fun i => (z i : ℝ)
           zℝ ⬝ᵥ
            (((P.map (Int.cast : ℤ → ℝ))ᵀ * S *
              (P.map (Int.cast : ℤ → ℝ))).mulVec zℝ)) :=
    Matrix.minimum_le_basis_change_intCast_of_isUnit S P hP_unit μ hx_minimum
  exact
    ⟨μ, hμ_pos, x, hx_ne, hx_primitive, hx_value, hx_minimum,
      m, hm_pos, hmn, e, P, hP_unit, hP_mul, hT_symm, hT_pos,
      hT_det, hT_diag, hT_min⟩

/-- Apply the `Unit ⊕ Fin m` Hermite induction step, with an explicit
lower-rank Hermite hypothesis, after reindexing a transported `Fin n` matrix
along the equivalence supplied by the normal-form construction.

This is the induction-hypothesis form of the final reindexing bridge: the
block theorem sees the reindexed matrix `T.submatrix e e`, while downstream
statements use the original `Fin n`-indexed transported matrix `T`. -/
lemma _root_.Matrix.hermite_bound_of_reindexed_distinguished_minimum_of_lower_rank_bound
    {n m : ℕ} (hm : 0 < m) (hmn : m + 1 = n)
    (hlower :
      ∀ W : Matrix (Fin m) (Fin m) ℝ, W.IsSymm → W.PosDef →
        ∃ y : Fin m → ℤ, y ≠ 0 ∧
          (let yℝ : Fin m → ℝ := fun i => (y i : ℝ)
           yℝ ⬝ᵥ W.mulVec yℝ) ≤
            Real.rpow (4 / 3 : ℝ) (((m : ℝ) - 1) / 2) *
              Real.rpow W.det ((m : ℝ)⁻¹))
    (T : Matrix (Fin n) (Fin n) ℝ) (e : Unit ⊕ Fin m ≃ Fin n)
    (hT_symm : T.IsSymm) (hT_pos : T.PosDef)
    (μ : ℝ) (hdiag : T (e (Sum.inl ())) (e (Sum.inl ())) = μ)
    (hmin :
      ∀ z : Fin n → ℤ, z ≠ 0 →
        μ ≤
          (let zℝ : Fin n → ℝ := fun i => (z i : ℝ)
           zℝ ⬝ᵥ T.mulVec zℝ)) :
    μ ≤ Real.rpow (4 / 3 : ℝ) (((n : ℝ) - 1) / 2) *
      Real.rpow T.det ((n : ℝ)⁻¹) := by
  classical
  let U : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ := T.submatrix e e
  have hU_symm : U.IsSymm := Matrix.IsSymm.submatrix_equiv T e hT_symm
  have hU_pos : U.PosDef := Matrix.PosDef.submatrix_equiv T e hT_pos
  have hU_diag : U (Sum.inl ()) (Sum.inl ()) = μ := by
    simpa [U, Matrix.submatrix] using hdiag
  have hU_min :
      ∀ z : Unit ⊕ Fin m → ℤ, z ≠ 0 →
        μ ≤
          (let zℝ : Unit ⊕ Fin m → ℝ := fun i => (z i : ℝ)
           zℝ ⬝ᵥ U.mulVec zℝ) := by
    intro z hz
    let zFin : Fin n → ℤ := fun i => z (e.symm i)
    have hzFin_ne : zFin ≠ 0 := by
      intro hzFin
      apply hz
      ext i
      have hi := congr_fun hzFin (e i)
      simpa [zFin] using hi
    have hz_bound := hmin zFin hzFin_ne
    have hz_reindex :=
      Matrix.dotProduct_mulVec_submatrix_equiv_int T e z
    simpa [U, zFin] using hz_reindex.symm ▸ hz_bound
  have hblock :
      μ ≤ Real.rpow (4 / 3 : ℝ) ((m : ℝ) / 2) *
        Real.rpow U.det (((m : ℝ) + 1)⁻¹) :=
    Matrix.hermite_rank_succ_bound_of_schurComplement_of_lower_rank_bound
      hm hlower U hU_symm hU_pos μ hU_diag hU_min
  have hn_real : (n : ℝ) = (m : ℝ) + 1 := by
    exact_mod_cast hmn.symm
  have hconst_exp : (m : ℝ) / 2 = (((n : ℝ) - 1) / 2) := by
    rw [hn_real]
    ring
  have hdet_exp : (((m : ℝ) + 1)⁻¹) = ((n : ℝ)⁻¹) := by
    rw [hn_real]
  simpa [U, Matrix.det_submatrix_equiv_self, hconst_exp, hdet_exp] using hblock

/-- Combine the rank-at-least-two normal-form package with the reindexed block
Hermite bridge, using an explicit lower-rank Hermite hypothesis, to recover
the original `Fin n` short-vector statement.

This is the induction-hypothesis form of the normal-form assembly.  The
minimum vector chosen for the original matrix is moved to a distinguished
coordinate, the transported matrix is reindexed as `Unit ⊕ Fin m`, the block
lemma gives the Hermite bound for the transported minimum, and the determinant
is transported back to the original matrix. -/
lemma _root_.Matrix.hermite_positive_definite_matrix_short_vector_bound_rankAtLeastTwo_of_lower_rank_bound
    (n : ℕ) (hn : 2 ≤ n)
    (hlower :
      ∀ ⦃m : ℕ⦄, 0 < m → m + 1 = n →
        ∀ W : Matrix (Fin m) (Fin m) ℝ, W.IsSymm → W.PosDef →
          ∃ y : Fin m → ℤ, y ≠ 0 ∧
            (let yℝ : Fin m → ℝ := fun i => (y i : ℝ)
             yℝ ⬝ᵥ W.mulVec yℝ) ≤
              Real.rpow (4 / 3 : ℝ) (((m : ℝ) - 1) / 2) *
                Real.rpow W.det ((m : ℝ)⁻¹))
    (S : Matrix (Fin n) (Fin n) ℝ)
    (hS_symm : S.IsSymm) (hS_pos : S.PosDef) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧
      (let xℝ : Fin n → ℝ := fun i => (x i : ℝ)
       xℝ ⬝ᵥ S.mulVec xℝ) ≤
        Real.rpow (4 / 3 : ℝ) (((n : ℝ) - 1) / 2) *
          Real.rpow S.det ((n : ℝ)⁻¹) := by
  classical
  rcases Matrix.exists_rankAtLeastTwo_minimum_basis_change_to_distinguished
      S hS_symm hS_pos hn with
    ⟨μ, _hμ_pos, x, hx_ne, _hx_primitive, hx_value, _hx_minimum,
      m, hm_pos, hmn, e, P, _hP_unit, _hP_mul, hT_symm, hT_pos,
      hT_det, hT_diag, hT_min⟩
  let T : Matrix (Fin n) (Fin n) ℝ :=
    (P.map (Int.cast : ℤ → ℝ))ᵀ * S * (P.map (Int.cast : ℤ → ℝ))
  have hT_det' : T.det = S.det := by
    simpa [T] using hT_det
  have hμ_bound_T :
      μ ≤ Real.rpow (4 / 3 : ℝ) (((n : ℝ) - 1) / 2) *
        Real.rpow T.det ((n : ℝ)⁻¹) := by
    exact
      Matrix.hermite_bound_of_reindexed_distinguished_minimum_of_lower_rank_bound
        hm_pos hmn (hlower hm_pos hmn) T e (by simpa [T] using hT_symm)
        (by simpa [T] using hT_pos) μ (by simpa [T] using hT_diag)
        (by simpa [T] using hT_min)
  have hμ_bound_S :
      μ ≤ Real.rpow (4 / 3 : ℝ) (((n : ℝ) - 1) / 2) *
        Real.rpow S.det ((n : ℝ)⁻¹) := by
    simpa [hT_det'] using hμ_bound_T
  refine ⟨x, hx_ne, ?_⟩
  simpa [hx_value] using hμ_bound_S

/-- Rank-at-least-two Hermite matrix bound by genuine induction on the rank.

This consumes the explicit lower-rank normal-form lemma
`Matrix.hermite_positive_definite_matrix_short_vector_bound_rankAtLeastTwo_of_lower_rank_bound`.
The base lower-rank case is the formal rank-one theorem, and the successor
lower-rank cases are supplied by the strong induction hypothesis. -/
theorem hermite_positive_definite_matrix_short_vector_bound_rankAtLeastTwo_induction
    (n : ℕ) (hn : 2 ≤ n)
    (S : Matrix (Fin n) (Fin n) ℝ)
    (hS_symm : S.IsSymm) (hS_pos : S.PosDef) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧
      (let xℝ : Fin n → ℝ := fun i => (x i : ℝ)
       xℝ ⬝ᵥ S.mulVec xℝ) ≤
        Real.rpow (4 / 3 : ℝ) (((n : ℝ) - 1) / 2) *
          Real.rpow S.det ((n : ℝ)⁻¹) := by
  revert hn S hS_symm hS_pos
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn S hS_symm hS_pos
      exact
        Matrix.hermite_positive_definite_matrix_short_vector_bound_rankAtLeastTwo_of_lower_rank_bound
          n hn
          (fun {m} hm hmn W hW_symm hW_pos => by
            by_cases hm_one : m = 1
            · subst m
              simpa using
                hermite_positive_definite_matrix_short_vector_bound_rank_one
                  W hW_symm hW_pos
            · have hm_two : 2 ≤ m := by omega
              have hm_lt : m < n := by omega
              exact ih m hm_lt hm_two W hW_symm hW_pos)
          S hS_symm hS_pos

/-- Hermite's matrix short-vector theorem for positive rank, using the formal
rank-one theorem and the rank-at-least-two induction theorem. -/
theorem hermite_positive_definite_matrix_short_vector_bound
    (n : ℕ) (hn : 0 < n)
    (S : Matrix (Fin n) (Fin n) ℝ)
    (hS_symm : S.IsSymm) (hS_pos : S.PosDef) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧
      (let xℝ : Fin n → ℝ := fun i => (x i : ℝ)
       xℝ ⬝ᵥ S.mulVec xℝ) ≤
        Real.rpow (4 / 3 : ℝ) (((n : ℝ) - 1) / 2) *
          Real.rpow S.det ((n : ℝ)⁻¹) := by
  cases n with
  | zero => omega
  | succ n =>
      cases n with
      | zero =>
          simpa using
            hermite_positive_definite_matrix_short_vector_bound_rank_one
              S hS_symm hS_pos
      | succ n =>
          exact
            hermite_positive_definite_matrix_short_vector_bound_rankAtLeastTwo_induction
              (n + 2) (by omega) S hS_symm hS_pos

/-- Hermite bound for a symmetric positive definite matrix indexed by
`Unit ⊕ Fin k` whose distinguished diagonal entry `μ` is its minimum.
The block algebra is in
`Matrix.hermite_rank_succ_bound_of_schurComplement_of_lower_rank_bound`, and
the lower-rank bound comes from the positive-rank Hermite theorem. -/
lemma _root_.Matrix.hermite_rank_succ_bound_of_schurComplement
    {k : ℕ} (hk : 0 < k)
    (S : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ)
    (hS_symm : S.IsSymm) (hS_pos : S.PosDef)
    (μ : ℝ) (hdiag : S (Sum.inl ()) (Sum.inl ()) = μ)
    (hmin :
      ∀ x : Unit ⊕ Fin k → ℤ, x ≠ 0 →
        μ ≤
          (let xℝ : Unit ⊕ Fin k → ℝ := fun i => (x i : ℝ)
           xℝ ⬝ᵥ S.mulVec xℝ)) :
    μ ≤ Real.rpow (4 / 3 : ℝ) ((k : ℝ) / 2) *
      Real.rpow S.det (((k : ℝ) + 1)⁻¹) := by
  exact
    Matrix.hermite_rank_succ_bound_of_schurComplement_of_lower_rank_bound
      hk
      (fun W hW_symm hW_pos =>
        PositiveDefiniteIntegralLattice.hermite_positive_definite_matrix_short_vector_bound
          k hk W hW_symm hW_pos)
      S hS_symm hS_pos μ hdiag hmin

/-- The fixed-`pairingDeterminant` Hermite minimum bound in ranks at least two, now using
the formal matrix induction theorem rather than the early source axiom. -/
theorem fixed_rank_atLeastTwo_positive_pairingDeterminant_hermite_minimum_real_bound
    (hn : 2 ≤ n) (d : ℤ) (_hd : 0 < d) :
    ∀ L : PositiveDefiniteIntegralLattice n, L.pairingDeterminant = d →
      ∀ μ : ℤ, 0 < μ →
        (∃ x : Fin n → ℤ, x ≠ 0 ∧ L.quadForm x = μ ∧
          ∀ y : Fin n → ℤ, y ≠ 0 → μ ≤ L.quadForm y) →
          (μ : ℝ) ≤ hermiteShortVectorRealBound n d := by
  intro L hdet μ _hμ hminimum
  obtain ⟨_xμ, _hxμ_ne, _hxμ_value, hμ_min⟩ := hminimum
  let S : Matrix (Fin n) (Fin n) ℝ := L.pairingMatrix.map (Int.cast : ℤ → ℝ)
  have hn_pos : 0 < n := by omega
  have hS_symm : S.IsSymm := by
    ext i j
    simp [S, Matrix.transpose_apply, L.form_symm.apply]
  obtain ⟨z, hz_ne, hz_bound⟩ :=
    hermite_positive_definite_matrix_short_vector_bound
      n hn_pos S hS_symm L.form_posDef
  have hμ_le_z : (μ : ℝ) ≤ (L.quadForm z : ℝ) := by
    exact_mod_cast hμ_min z hz_ne
  have hz_quad :
      (L.quadForm z : ℝ) =
        (let zℝ : Fin n → ℝ := fun i => (z i : ℝ)
         zℝ ⬝ᵥ S.mulVec zℝ) := by
    simp [S, L.quadForm_eq_dotProduct, Matrix.mulVec, dotProduct]
  have hdet_real : S.det = (d : ℝ) := by
    change (L.pairingMatrix.map (Int.cast : ℤ → ℝ)).det = (d : ℝ)
    rw [← Int.cast_det]
    simpa [pairingDeterminant] using congrArg (fun z : ℤ => (z : ℝ)) hdet
  calc
    (μ : ℝ) ≤ (L.quadForm z : ℝ) := hμ_le_z
    _ = (let zℝ : Fin n → ℝ := fun i => (z i : ℝ)
         zℝ ⬝ᵥ S.mulVec zℝ) := hz_quad
    _ ≤ hermiteShortVectorRealBound n d := by
      simpa [hermiteShortVectorRealBound, hdet_real] using hz_bound

/-- The fixed-`pairingDeterminant` Hermite short-vector bound in ranks at least two,
deduced from the formal minimum-value bound. -/
theorem fixed_rank_atLeastTwo_positive_pairingDeterminant_hermite_real_bound
    (hn : 2 ≤ n) (d : ℤ) (hd : 0 < d) :
    ∀ L : PositiveDefiniteIntegralLattice n, L.pairingDeterminant = d →
      ∃ x : Fin n → ℤ, x ≠ 0 ∧
        (L.quadForm x : ℝ) ≤ hermiteShortVectorRealBound n d := by
  intro L hdet
  have hn_pos : 0 < n := by omega
  obtain ⟨μ, hμ_pos, x, hx_ne, hx_value, hx_minimum⟩ :=
    exists_quadForm_minimum_value L hn_pos
  refine ⟨x, hx_ne, ?_⟩
  rw [hx_value]
  exact fixed_rank_atLeastTwo_positive_pairingDeterminant_hermite_minimum_real_bound
    hn d hd L hdet μ hμ_pos ⟨x, hx_ne, hx_value, hx_minimum⟩

/-- The fixed-`pairingDeterminant` Hermite short-vector bound in positive rank, using
only formal matrix Hermite results. -/
theorem fixed_rank_positive_pairingDeterminant_hermite_real_bound
    (hn : 0 < n) (d : ℤ) (hd : 0 < d) :
    ∀ L : PositiveDefiniteIntegralLattice n, L.pairingDeterminant = d →
      ∃ x : Fin n → ℤ, x ≠ 0 ∧
        (L.quadForm x : ℝ) ≤ hermiteShortVectorRealBound n d := by
  cases n with
  | zero =>
      cases hn
  | succ n =>
      cases n with
      | zero =>
          exact fixed_rank_one_positive_pairingDeterminant_hermite_real_bound d hd
      | succ n =>
          exact fixed_rank_atLeastTwo_positive_pairingDeterminant_hermite_real_bound
            (by omega) d hd

/-- The integer-rounded fixed-`pairingDeterminant` Hermite short-vector bound, using the
formal positive-rank Hermite real bound. -/
theorem fixed_rank_positive_pairingDeterminant_positive_short_vector_bound
    (hn : 0 < n) (d : ℤ) (hd : 0 < d) :
    ∃ B : ℕ, 0 < B ∧ ∀ L : PositiveDefiniteIntegralLattice n, L.pairingDeterminant = d →
      ∃ x : Fin n → ℤ, x ≠ 0 ∧ L.quadForm x ≤ (B : ℤ) := by
  refine ⟨Nat.ceil (hermiteShortVectorRealBound n d), ?_⟩
  refine ⟨Nat.ceil_pos.mpr (hermiteShortVectorRealBound_pos n d hd), ?_⟩
  intro L hdet
  obtain ⟨x, hx, hx_bound⟩ :=
    fixed_rank_positive_pairingDeterminant_hermite_real_bound hn d hd L hdet
  refine ⟨x, hx, ?_⟩
  have hx_bound_int :
      (L.quadForm x : ℝ) ≤
        ((Nat.ceil (hermiteShortVectorRealBound n d) : ℕ) : ℝ) :=
    le_trans hx_bound (Nat.le_ceil _)
  exact Int.cast_le.mp (by
    exact_mod_cast hx_bound_int)

/-- Hermite's fixed-`pairingDeterminant` short-vector bound, using the formal
positive-rank Hermite real bound. -/
theorem fixed_rank_positive_pairingDeterminant_short_vector_bound
    (hn : 0 < n) (d : ℤ) (hd : 0 < d) :
    ∃ B : ℕ, ∀ L : PositiveDefiniteIntegralLattice n, L.pairingDeterminant = d →
      ∃ x : Fin n → ℤ, x ≠ 0 ∧ L.quadForm x ≤ (B : ℤ) := by
  obtain ⟨B, _hB_pos, hB⟩ :=
    fixed_rank_positive_pairingDeterminant_positive_short_vector_bound hn d hd
  exact ⟨B, hB⟩

/-- Hermite's fixed-`pairingDeterminant` short-vector bound applied to the actual
minimum value, with no dependence on the early Hermite source axiom. -/
theorem fixed_rank_positive_pairingDeterminant_hermite_minimum_bound_of_matrix_induction
    (hn : 0 < n) (d : ℤ) (hd : 0 < d) :
    ∃ B : ℕ, ∀ L : PositiveDefiniteIntegralLattice n, L.pairingDeterminant = d →
      ∃ μ : ℤ, 0 < μ ∧ μ ≤ (B : ℤ) ∧
        ∃ x : Fin n → ℤ, x ≠ 0 ∧ L.quadForm x = μ ∧
          ∀ y : Fin n → ℤ, y ≠ 0 → μ ≤ L.quadForm y := by
  obtain ⟨B, hB⟩ :=
    fixed_rank_positive_pairingDeterminant_short_vector_bound hn d hd
  refine ⟨B, ?_⟩
  intro L hdet
  obtain ⟨μ, hμ_pos, x, hx, hx_eq, hμ_min⟩ := exists_quadForm_minimum_value L hn
  obtain ⟨z, hz, hz_bound⟩ := hB L hdet
  refine ⟨μ, hμ_pos, ?_, x, hx, hx_eq, hμ_min⟩
  exact le_trans (hμ_min z hz) hz_bound

/-- There is at most one rank-zero positive-definite integral lattice. -/
lemma subsingleton_rank_zero : Subsingleton (PositiveDefiniteIntegralLattice 0) := by
  constructor
  intro L L'
  obtain ⟨F, hsym, hpos⟩ := L
  obtain ⟨F', hsym', hpos'⟩ := L'
  have hF : F = F' := Subsingleton.elim F F'
  cases hF
  congr

/-- `S` has an integral unimodular congruent `UᵀSU` whose entries are bounded
by `B` in absolute value. -/
def _root_.Matrix.HasBoundedUnimodularCongruent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (B : ℝ) : Prop :=
  ∃ U : Matrix ι ι ℤ, IsUnit U ∧
    ∀ i j, |((U.map (Int.cast : ℤ → ℝ))ᵀ * S * U.map (Int.cast : ℤ → ℝ)) i j| ≤ B

lemma _root_.Matrix.HasBoundedUnimodularCongruent.mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {B B' : ℝ} (h : S.HasBoundedUnimodularCongruent B) (hB : B ≤ B') :
    S.HasBoundedUnimodularCongruent B' := by
  obtain ⟨U, hU, hb⟩ := h
  exact ⟨U, hU, fun i j => (hb i j).trans hB⟩

/-- A bounded unimodular congruent of a unimodular congruent of `S` is one of `S`. -/
lemma _root_.Matrix.HasBoundedUnimodularCongruent.of_congr {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} {B : ℝ} (P : Matrix ι ι ℤ) (hP : IsUnit P)
    (h : ((P.map (Int.cast : ℤ → ℝ))ᵀ * S * P.map (Int.cast : ℤ → ℝ)).HasBoundedUnimodularCongruent
      B) :
    S.HasBoundedUnimodularCongruent B := by
  obtain ⟨U, hU, hb⟩ := h
  refine ⟨P * U, hP.mul hU, fun i j => ?_⟩
  have hmap : (P * U).map (Int.cast : ℤ → ℝ) =
      P.map (Int.cast : ℤ → ℝ) * U.map (Int.cast : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have heq : ((P * U).map (Int.cast : ℤ → ℝ))ᵀ * S * (P * U).map (Int.cast : ℤ → ℝ) =
      (U.map (Int.cast : ℤ → ℝ))ᵀ *
          ((P.map (Int.cast : ℤ → ℝ))ᵀ * S * P.map (Int.cast : ℤ → ℝ)) *
        U.map (Int.cast : ℤ → ℝ) := by
    rw [hmap, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [heq]
  exact hb i j

/-- Reindexing rows and columns by one equivalence preserves bounded unimodular
congruents. -/
lemma _root_.Matrix.HasBoundedUnimodularCongruent.of_submatrix_equiv {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℝ} {B : ℝ}
    (e : ι ≃ κ) (h : (S.submatrix e e).HasBoundedUnimodularCongruent B) :
    S.HasBoundedUnimodularCongruent B := by
  obtain ⟨U, hU, hb⟩ := h
  refine ⟨U.submatrix e.symm e.symm, ?_, fun k l => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_iff_isUnit_det U).mp hU
  · have hS : S = (S.submatrix e e).submatrix e.symm e.symm := by
      simp [Matrix.submatrix_submatrix]
    have heq : ((U.submatrix e.symm e.symm).map (Int.cast : ℤ → ℝ))ᵀ * S *
          (U.submatrix e.symm e.symm).map (Int.cast : ℤ → ℝ) =
        ((U.map (Int.cast : ℤ → ℝ))ᵀ * S.submatrix e e * U.map (Int.cast : ℤ → ℝ)).submatrix
          e.symm e.symm := by
      conv_lhs => rw [hS]
      rw [← Matrix.submatrix_map, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv]
    rw [heq]
    exact hb _ _

/-- The block step of the bounded Gram reduction.  If the distinguished diagonal
entry `s` of a symmetric `Unit ⊕ m` block matrix is positive and the rank-one
Schur complement has a bounded unimodular congruent, then so has the whole
matrix, with bound `s + B`: conjugate by `diag(1, V)` and shear the first basis
vector by rounded integers. -/
lemma _root_.Matrix.HasBoundedUnimodularCongruent.of_schurComplement_sum_inr {m : Type*}
    [Fintype m] [DecidableEq m] (S : Matrix (Unit ⊕ m) (Unit ⊕ m) ℝ) (hS : S.IsSymm)
    (hs : 0 < S (Sum.inl ()) (Sum.inl ())) {B : ℝ} (hB : 0 ≤ B)
    (hW : (S.submatrix Sum.inr Sum.inr - S.submatrix Sum.inr Sum.inl *
        (S.submatrix Sum.inl Sum.inl)⁻¹ * S.submatrix Sum.inl Sum.inr).HasBoundedUnimodularCongruent
          B) :
    S.HasBoundedUnimodularCongruent (S (Sum.inl ()) (Sum.inl ()) + B) := by
  classical
  obtain ⟨V, hV, hVb⟩ := hW
  set s := S (Sum.inl ()) (Sum.inl ()) with hs_def
  set A : Matrix Unit Unit ℝ := S.submatrix Sum.inl Sum.inl with hA_def
  set Bm : Matrix Unit m ℝ := S.submatrix Sum.inl Sum.inr with hBm_def
  set C : Matrix m Unit ℝ := S.submatrix Sum.inr Sum.inl with hC_def
  set D : Matrix m m ℝ := S.submatrix Sum.inr Sum.inr with hD_def
  set V' : Matrix m m ℝ := V.map (Int.cast : ℤ → ℝ) with hV'_def
  have hA_apply : A () () = s := rfl
  have hdetA : IsUnit A.det := by
    rw [Matrix.det_unique, isUnit_iff_ne_zero]
    exact ne_of_gt hs
  letI : Invertible A := Matrix.invertibleOfIsUnitDet A hdetA
  have hAinv : ∀ i j, A⁻¹ i j = s⁻¹ := by
    intro i j
    cases i
    cases j
    have h1 : (A * A⁻¹) () () = 1 := by
      rw [Matrix.mul_nonsing_inv A hdetA]
      rfl
    rw [Matrix.mul_apply, Fintype.sum_unique, hA_apply] at h1
    field_simp
    linarith [h1]
  have hround : ∀ j : m, ∃ z : ℤ, -(1 / 2 : ℝ) ≤ (z : ℝ) + (A⁻¹ * Bm * V') () j ∧
      (z : ℝ) + (A⁻¹ * Bm * V') () j ≤ 1 / 2 :=
    fun j => exists_int_add_mem_Icc_neg_half_half _
  choose c hc using hround
  set K : Matrix Unit m ℤ := Matrix.of fun _ j => c j with hK_def
  set U : Matrix (Unit ⊕ m) (Unit ⊕ m) ℤ := Matrix.fromBlocks 1 K 0 V with hU_def
  refine ⟨U, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, hU_def, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      one_mul]
    exact (Matrix.isUnit_iff_isUnit_det V).mp hV
  · set τ : Matrix Unit m ℝ := K.map (Int.cast : ℤ → ℝ) + A⁻¹ * Bm * V' with hτ_def
    have hτ : ∀ j, -(1 / 2 : ℝ) ≤ τ () j ∧ τ () j ≤ 1 / 2 := by
      intro j
      simpa [hτ_def, hK_def] using hc j
    have hS_blocks : S = Matrix.fromBlocks A Bm C D := by
      ext i j
      cases i <;> cases j <;> rfl
    have hC : C = Bmᵀ := by
      ext i j
      cases j
      exact hS.apply (Sum.inl ()) (Sum.inr i)
    have hAinvT : (A⁻¹)ᵀ = A⁻¹ := by
      ext i j
      cases i
      cases j
      rfl
    have hUmap : U.map (Int.cast : ℤ → ℝ) =
        Matrix.fromBlocks 1 (K.map (Int.cast : ℤ → ℝ)) 0 V' := by
      rw [hU_def, Matrix.fromBlocks_map, Matrix.map_one _ Int.cast_zero Int.cast_one,
        Matrix.map_zero _ Int.cast_zero]
    have hfactor : S = (Matrix.fromBlocks 1 (A⁻¹ * Bm) 0 1)ᵀ *
        Matrix.fromBlocks A 0 0 (D - C * A⁻¹ * Bm) * Matrix.fromBlocks 1 (A⁻¹ * Bm) 0 1 := by
      have h := Matrix.fromBlocks_eq_of_invertible₁₁ A Bm C D
      rw [Matrix.invOf_eq_nonsing_inv] at h
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.transpose_mul, hAinvT, ← hC, Matrix.transpose_one]
      rw [hS_blocks]
      exact h
    have hgram : (U.map (Int.cast : ℤ → ℝ))ᵀ * S * U.map (Int.cast : ℤ → ℝ) =
        Matrix.fromBlocks A (A * τ) (τᵀ * A) (τᵀ * A * τ + V'ᵀ * (D - C * A⁻¹ * Bm) * V') := by
      rw [hfactor, hUmap]
      simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_one,
        Matrix.transpose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
        add_zero, zero_add, Matrix.transpose_add, Matrix.transpose_mul, hτ_def,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc]
    have hτabs : ∀ j, |τ () j| ≤ 1 / 2 := fun j => abs_le.mpr (hτ j)
    have hmulA : ∀ j, (A * τ) () j = s * τ () j := by
      intro j
      rw [Matrix.mul_apply, Fintype.sum_unique]
      rfl
    have hmulA' : ∀ i, (τᵀ * A) i () = τ () i * s := by
      intro i
      rw [Matrix.mul_apply, Fintype.sum_unique]
      rfl
    have hquad : ∀ i j, (τᵀ * A * τ) i j = τ () i * s * τ () j := by
      intro i j
      rw [Matrix.mul_apply, Fintype.sum_unique, hmulA']
    have hhalf : ∀ j, |s * τ () j| ≤ s / 2 := by
      intro j
      rw [abs_mul, abs_of_pos hs]
      nlinarith [hτabs j]
    intro i j
    rw [hgram]
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · rw [Matrix.fromBlocks_apply₁₁, hA_apply, abs_of_pos hs]
      linarith
    · rw [Matrix.fromBlocks_apply₁₂, hmulA]
      linarith [hhalf j]
    · rw [Matrix.fromBlocks_apply₂₁, hmulA', mul_comm]
      linarith [hhalf i]
    · rw [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, hquad]
      have h1 : |τ () i * s * τ () j| ≤ s / 4 := by
        rw [abs_mul, abs_mul, abs_of_pos hs]
        have hi := hτabs i
        have hj := hτabs j
        have hi0 := abs_nonneg (τ () i)
        have hj0 := abs_nonneg (τ () j)
        nlinarith [mul_le_mul hi hj hj0 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc |τ () i * s * τ () j + (V'ᵀ * (D - C * A⁻¹ * Bm) * V') i j|
          ≤ |τ () i * s * τ () j| + |(V'ᵀ * (D - C * A⁻¹ * Bm) * V') i j| := abs_add_le _ _
        _ ≤ s / 4 + B := add_le_add h1 (hVb i j)
        _ ≤ s + B := by linarith

/-- **Bounded Gram reduction in every rank.**  For a minimum `m₀ > 0` and a
determinant bound `D`, there is `B` such that every real symmetric positive
definite `S` of rank `n` with `det S ≤ D` and `m₀ ≤ xᵀ S x` for all nonzero
integral `x` has an integral unimodular congruent with entries bounded by `B`.

The proof is the Schur complement and rounding induction: move a minimum
vector `μ ≥ m₀` to the first basis vector, reduce the Schur complement
(determinant `det S / μ`, minimum at least `3μ / 4 ≥ 3m₀ / 4`) in rank
`n - 1`, and shear the first coordinate.  The induction witness `V` for the
Schur complement also bounds `μ`: a diagonal entry of `VᵀWV` is a value of `W`
at a nonzero integral vector, so `3μ / 4 ≤ B'`.  No global Hermite estimate is
used; the bound for `n ≥ 2` is `4B' / 3 + B'`. -/
theorem _root_.Matrix.exists_bound_hasBoundedUnimodularCongruent (n : ℕ) :
    ∀ m₀ : ℝ, 0 < m₀ → ∀ D : ℝ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ S : Matrix (Fin n) (Fin n) ℝ, S.IsSymm → S.PosDef → S.det ≤ D →
        (∀ x : Fin n → ℤ, x ≠ 0 → m₀ ≤
          (let xℝ : Fin n → ℝ := fun i => (x i : ℝ)
           xℝ ⬝ᵥ S.mulVec xℝ)) →
        S.HasBoundedUnimodularCongruent B := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro m₀ hm₀ D
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨0, le_rfl, fun S _ _ _ _ => ⟨1, isUnit_one, fun i => i.elim0⟩⟩
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨|D|, abs_nonneg D, fun S _ hS_pos hdet _ => ⟨1, isUnit_one, fun i j => ?_⟩⟩
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    have hpos : 0 < S 0 0 := by
      have h := hS_pos.det_pos
      rwa [Matrix.det_fin_one] at h
    have hdet' : S 0 0 ≤ D := by rwa [Matrix.det_fin_one] at hdet
    simp only [Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one]
    rw [abs_of_pos hpos]
    exact hdet'.trans (le_abs_self D)
  have hn2 : 2 ≤ n := by omega
  obtain ⟨B', hB', hB'S⟩ := ih (n - 1) (by omega) (3 * m₀ / 4) (by positivity) (D / m₀)
  refine ⟨4 * B' / 3 + B', by positivity, fun S hS_symm hS_pos hdet hmin => ?_⟩
  obtain ⟨μ, hμ_pos, x, hx_ne, -, hx_val, -, m', -, hm'n, e, P, hP, -, hT_symm, hT_pos,
    hT_det, hT_diag, hT_min⟩ :=
    Matrix.exists_rankAtLeastTwo_minimum_basis_change_to_distinguished S hS_symm hS_pos hn2
  obtain rfl : m' = n - 1 := by omega
  set T : Matrix (Fin n) (Fin n) ℝ :=
    (P.map (Int.cast : ℤ → ℝ))ᵀ * S * P.map (Int.cast : ℤ → ℝ) with hT_def
  set S' : Matrix (Unit ⊕ Fin (n - 1)) (Unit ⊕ Fin (n - 1)) ℝ := T.submatrix e e with hS'_def
  have hdet_pos : 0 < S.det := hS_pos.det_pos
  -- the minimum `μ` is at least `m₀`
  have hm₀μ : m₀ ≤ μ := by
    have h := hmin x hx_ne
    rwa [hx_val] at h
  -- the reindexed block matrix
  have hS'_symm : S'.IsSymm := hT_symm.submatrix e
  have hS'_pos : S'.PosDef := Matrix.PosDef.submatrix_equiv T e hT_pos
  have hS'_diag : S' (Sum.inl ()) (Sum.inl ()) = μ := hT_diag
  have hs_pos : 0 < S' (Sum.inl ()) (Sum.inl ()) := hS'_diag ▸ hμ_pos
  have hS'_min : ∀ z : Unit ⊕ Fin (n - 1) → ℤ, z ≠ 0 →
      μ ≤ (let zℝ : Unit ⊕ Fin (n - 1) → ℝ := fun i => (z i : ℝ)
           zℝ ⬝ᵥ S'.mulVec zℝ) := by
    intro z hz
    have hz' : (fun a : Fin n => z (e.symm a)) ≠ 0 := by
      intro h
      apply hz
      ext b
      simpa using congr_fun h (e b)
    have h := hT_min _ hz'
    simp only at h ⊢
    rw [hS'_def, Matrix.dotProduct_mulVec_submatrix_equiv T e]
    exact h
  -- the Schur complement
  set W : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
    S'.submatrix Sum.inr Sum.inr - S'.submatrix Sum.inr Sum.inl *
      (S'.submatrix Sum.inl Sum.inl)⁻¹ * S'.submatrix Sum.inl Sum.inr with hW_def
  have hW_pos : W.PosDef := Matrix.PosDef.schurComplement_sum_inr S' hS'_pos
  have hW_symm : W.IsSymm :=
    Matrix.IsSymm.ext fun i j => by simpa using hW_pos.isHermitian.apply i j
  have hW_det : W.det ≤ D / m₀ := by
    have h := Matrix.det_sum_schurComplement_inr S' (ne_of_gt hs_pos)
    have hS'det : S'.det = S.det := by
      rw [hS'_def, Matrix.det_submatrix_equiv_self, hT_det]
    simp only at h
    rw [hS'det, hS'_diag] at h
    have hWdet : W.det = S.det / μ := by
      rw [h]
      field_simp
      rfl
    rw [hWdet, div_le_div_iff₀ hμ_pos hm₀]
    nlinarith
  have hW_minμ : ∀ y : Fin (n - 1) → ℤ, y ≠ 0 → 3 * μ / 4 ≤
      (let yℝ : Fin (n - 1) → ℝ := fun i => (y i : ℝ)
       yℝ ⬝ᵥ W.mulVec yℝ) := by
    intro y hy
    have h := Matrix.hermite_one_step_bound_of_lower_short_vector S' hS'_symm hs_pos μ
      (let yℝ : Fin (n - 1) → ℝ := fun i => (y i : ℝ)
       yℝ ⬝ᵥ W.mulVec yℝ) hS'_diag hS'_min y hy le_rfl
    simp only at h ⊢
    linarith
  have hW_min : ∀ y : Fin (n - 1) → ℤ, y ≠ 0 → 3 * m₀ / 4 ≤
      (let yℝ : Fin (n - 1) → ℝ := fun i => (y i : ℝ)
       yℝ ⬝ᵥ W.mulVec yℝ) := fun y hy => le_trans (by linarith) (hW_minμ y hy)
  have hWb := hB'S W hW_symm hW_pos hW_det hW_min
  -- the witness for `W` also bounds `μ`
  have hμB : μ ≤ 4 * B' / 3 := by
    obtain ⟨V, hV, hVb⟩ := hWb
    let j : Fin (n - 1) := ⟨0, by omega⟩
    have hVj : V.mulVec ((Pi.basisFun ℤ (Fin (n - 1))) j) ≠ 0 := by
      intro h0
      have hinj : Function.Injective V.mulVec := Matrix.mulVec_injective_of_isUnit hV
      have hej : (Pi.basisFun ℤ (Fin (n - 1))) j = 0 := hinj (by rw [h0, Matrix.mulVec_zero])
      have h1 := congr_fun hej j
      simp at h1
    have hdiag := Matrix.basis_change_intCast_apply_self_eq_quadratic_of_mulVec W V j _ rfl
    have hle := hW_minμ _ hVj
    rw [← hdiag] at hle
    have hb := (le_abs_self _).trans (hVb j j)
    linarith
  have hS'b := Matrix.HasBoundedUnimodularCongruent.of_schurComplement_sum_inr S' hS'_symm
    hs_pos hB' hWb
  rw [hS'_diag] at hS'b
  exact Matrix.HasBoundedUnimodularCongruent.of_congr P hP
    (Matrix.HasBoundedUnimodularCongruent.of_submatrix_equiv e (hS'b.mono (by linarith)))

variable {n : ℕ}

/-- For fixed rank and fixed `pairingDeterminant`, every positive-definite
integral lattice is globally isometric to one whose pairing matrix has entries
bounded by one uniform `N`. -/
theorem exists_bound_isGlobalIsometry_bounded_pairingMatrix (n : ℕ) (d : ℤ) :
    ∃ N : ℕ, ∀ L : PositiveDefiniteIntegralLattice n, L.pairingDeterminant = d →
      ∃ L₀ : PositiveDefiniteIntegralLattice n, L₀.IsGlobalIsometry L ∧
        ∀ i j, |L₀.pairingMatrix i j| ≤ (N : ℤ) := by
  obtain ⟨B, -, hBS⟩ := Matrix.exists_bound_hasBoundedUnimodularCongruent n 1 one_pos d
  refine ⟨⌈B⌉₊, fun L hL => ?_⟩
  set F := L.pairingMatrix with hF_def
  have hS_symm : (F.map (Int.cast : ℤ → ℝ)).IsSymm := L.form_symm.map _
  have hdet : (F.map (Int.cast : ℤ → ℝ)).det ≤ d := by
    rw [← Int.cast_det]
    exact_mod_cast hL.le
  have hmin : ∀ x : Fin n → ℤ, x ≠ 0 → (1 : ℝ) ≤
      (let xℝ : Fin n → ℝ := fun i => (x i : ℝ)
       xℝ ⬝ᵥ (F.map (Int.cast : ℤ → ℝ)).mulVec xℝ) := by
    intro x hx
    have hcast : (let xℝ : Fin n → ℝ := fun i => (x i : ℝ)
        xℝ ⬝ᵥ (F.map (Int.cast : ℤ → ℝ)).mulVec xℝ) = ((x ⬝ᵥ F.mulVec x : ℤ) : ℝ) := by
      simp [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul]
    have hne : (fun i => (x i : ℝ)) ≠ 0 := by
      intro h
      apply hx
      ext i
      have hi := congr_fun h i
      simp only [Pi.zero_apply, Int.cast_eq_zero] at hi
      exact hi
    have hpos := L.form_posDef.dotProduct_mulVec_pos hne
    simp only [star_trivial] at hpos
    have hpos' : (0 : ℝ) < ((x ⬝ᵥ F.mulVec x : ℤ) : ℝ) := by
      rw [← hcast]
      exact hpos
    rw [hcast]
    have hz : 0 < x ⬝ᵥ F.mulVec x := by exact_mod_cast hpos'
    exact_mod_cast (show (1 : ℤ) ≤ x ⬝ᵥ F.mulVec x by omega)
  obtain ⟨U, hU, hUb⟩ := hBS _ hS_symm L.form_posDef hdet hmin
  have hmapeq : (Uᵀ * F * U).map (Int.cast : ℤ → ℝ) =
      (U.map (Int.cast : ℤ → ℝ))ᵀ * F.map (Int.cast : ℤ → ℝ) * U.map (Int.cast : ℤ → ℝ) := by
    rw [show (Uᵀ * F * U).map (Int.cast : ℤ → ℝ) =
          (Uᵀ * F).map (Int.cast : ℤ → ℝ) * U.map (Int.cast : ℤ → ℝ) from
        Matrix.map_mul (f := Int.castRingHom ℝ),
      show (Uᵀ * F).map (Int.cast : ℤ → ℝ) =
          Uᵀ.map (Int.cast : ℤ → ℝ) * F.map (Int.cast : ℤ → ℝ) from
        Matrix.map_mul (f := Int.castRingHom ℝ),
      Matrix.transpose_map]
  have hsymm : (Uᵀ * F * U).IsSymm := by
    show (Uᵀ * F * U)ᵀ = Uᵀ * F * U
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, L.form_symm.eq,
      Matrix.mul_assoc]
  have hposdef : ((Uᵀ * F * U).map (Int.cast : ℤ → ℝ)).PosDef := by
    rw [hmapeq]
    exact Matrix.PosDef.basis_change_intCast_of_isUnit L.form_posDef U hU
  refine ⟨⟨Uᵀ * F * U, hsymm, hposdef⟩, ⟨U, hU, rfl⟩, fun i j => ?_⟩
  have h := hUb i j
  rw [← hmapeq, Matrix.map_apply, ← Int.cast_abs] at h
  have h' : ((|(Uᵀ * F * U) i j| : ℤ) : ℝ) ≤ ((⌈B⌉₊ : ℕ) : ℝ) := h.trans (Nat.le_ceil B)
  exact_mod_cast h'

/-- Fixed-rank fixed-`pairingDeterminant` finiteness.  Every lattice in the
set is globally isometric to one whose Gram entries have a bound that depends
only on the rank and `d`, and there are only finitely many such Gram matrices.
The nonpositive determinant case is empty. -/
theorem fixed_rank_pairingDeterminant_isometry_classes_finite (d : ℤ) :
    Set.Finite { C : Set (PositiveDefiniteIntegralLattice n) |
      ∃ L : PositiveDefiniteIntegralLattice n, L.pairingDeterminant = d ∧ C = L.globalIsometryClass } := by
  obtain ⟨N, hN⟩ := exists_bound_isGlobalIsometry_bounded_pairingMatrix n d
  have hbox : Set.Finite
      { L : PositiveDefiniteIntegralLattice n | ∀ i j, |L.pairingMatrix i j| ≤ (N : ℤ) } := by
    have hM : Set.Finite (Set.pi Set.univ fun _ : Fin n =>
        Set.pi Set.univ fun _ : Fin n => Set.Icc (-(N : ℤ)) N) :=
      Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
    refine Set.Finite.of_finite_image (f := fun L : PositiveDefiniteIntegralLattice n =>
      (L.pairingMatrix : Fin n → Fin n → ℤ)) (hM.subset ?_) ?_
    · rintro _ ⟨L, hL, rfl⟩ i - j -
      exact abs_le.mp (hL i j)
    · intro L _ L' _ h
      exact ext_pairingMatrix h
  refine global_isometry_classes_finite_of_finite_representatives hbox ?_
  rintro C ⟨L, hL, rfl⟩
  obtain ⟨L₀, hL₀, hb⟩ := hN L hL
  exact ⟨L₀, hb, (globalIsometryClass_eq_of_isGlobalIsometry hL₀).symm⟩

set_option linter.unusedVariables false in
/-- Fixed-rank fixed-`pairingDeterminant` finiteness in the positive determinant case. -/
theorem fixed_rank_positive_pairingDeterminant_isometry_classes_finite (d : ℤ)
    (hd : 0 < d) :
    Set.Finite { C : Set (PositiveDefiniteIntegralLattice n) |
      ∃ L : PositiveDefiniteIntegralLattice n, L.pairingDeterminant = d ∧ C = L.globalIsometryClass } := by
  exact fixed_rank_pairingDeterminant_isometry_classes_finite d

set_option linter.unusedVariables false in
/-- Fixed-rank fixed-`pairingDeterminant` finiteness in the positive-rank, positive
determinant case. -/
theorem fixed_positiveRank_positive_pairingDeterminant_isometry_classes_finite
    (hn : 0 < n) (d : ℤ) (hd : 0 < d) :
    Set.Finite { C : Set (PositiveDefiniteIntegralLattice n) |
      ∃ L : PositiveDefiniteIntegralLattice n, L.pairingDeterminant = d ∧ C = L.globalIsometryClass } := by
  exact fixed_rank_pairingDeterminant_isometry_classes_finite d

set_option linter.unusedVariables false in
/-- Rank-at-least-two fixed-`pairingDeterminant` class-number finiteness.  The
proof uses the bounded Gram reduction, which is itself proved by strong
induction on the rank from the Hermite minimum bound. -/
theorem fixed_rank_atLeastTwo_positive_pairingDeterminant_isometry_classes_finite_by_rank_induction
    (hn : 2 ≤ n) (d : ℤ) (hd : 0 < d) :
    Set.Finite { C : Set (PositiveDefiniteIntegralLattice n) |
      ∃ L : PositiveDefiniteIntegralLattice n, L.pairingDeterminant = d ∧ C = L.globalIsometryClass } := by
  exact fixed_rank_pairingDeterminant_isometry_classes_finite d

/-- **Schulze-Pillot, Theorem [finiteness_classnumber], fixed `det_B` form**:
for rank at least two and fixed positive Schulze--Pillot determinant
`det_B = pairingDeterminant = det(F)`, there are only finitely many global isometry
classes of integral quadratic `ℤ`-lattices.

This is the isometry-class projection of the fixed-rank fixed-determinant
representative source theorem.  It is stated in the determinant convention
used by Schulze--Pillot: fixed `pairingDeterminant`, not fixed bilinear discriminant
`polarDeterminant`. -/
theorem fixed_rank_atLeastTwo_positive_pairingDeterminant_isometry_classes_finite
    (hn : 2 ≤ n) (d : ℤ) (hd : 0 < d) :
    Set.Finite { C : Set (PositiveDefiniteIntegralLattice n) |
      ∃ L : PositiveDefiniteIntegralLattice n, L.pairingDeterminant = d ∧ C = L.globalIsometryClass } := by
  exact fixed_rank_atLeastTwo_positive_pairingDeterminant_isometry_classes_finite_by_rank_induction
    hn d hd

/-- The fixed-determinant isometry-class set is finite in rank zero.  In this
rank the empty matrix has determinant `1`, so the set is either empty or the
single global isometry class. -/
theorem fixed_rank_zero_pairingDeterminant_isometry_classes_finite (d : ℤ) :
    Set.Finite { C : Set (PositiveDefiniteIntegralLattice 0) |
      ∃ L : PositiveDefiniteIntegralLattice 0, L.pairingDeterminant = d ∧ C = L.globalIsometryClass } := by
  classical
  haveI : Subsingleton (PositiveDefiniteIntegralLattice 0) := subsingleton_rank_zero
  refine Set.Finite.subset
    (Set.finite_singleton (Set.univ : Set (PositiveDefiniteIntegralLattice 0))) ?_
  intro C hC
  obtain ⟨L, hdet, rfl⟩ := hC
  ext L'
  constructor
  · intro h
    trivial
  · intro h
    refine ⟨1, isUnit_one, ?_⟩
    exact Subsingleton.elim _ _

/-- **Schulze-Pillot, Corollary to Theorem [finiteness_classnumber]**:
The number of isometry classes in a fixed genus of `ℤ`-lattices is finite.

**Proof**: The genus of `L` is a subset of isometry classes with `det_B` equal
to `L.pairingDeterminant` (by `pairingDeterminant_eq_of_isSameGenus`).  By
`fixed_rank_pairingDeterminant_isometry_classes_finite`, this superset is finite. -/
theorem genus_finite (L : PositiveDefiniteIntegralLattice n) : L.genus.Finite := by
  apply Set.Finite.subset (fixed_rank_pairingDeterminant_isometry_classes_finite L.pairingDeterminant)
  intro C hC
  obtain ⟨L', hL'_genus, hC_eq⟩ := hC
  exact ⟨L', (pairingDeterminant_eq_of_isSameGenus L L' hL'_genus).symm, hC_eq⟩

/-- The genus can be used as a finite index type for the mass sum. -/
noncomputable instance genus_fintype (L : PositiveDefiniteIntegralLattice n) :
    Fintype L.genus := by
  exact L.genus_finite.fintype

end PositiveDefiniteIntegralLattice

end
