import SMSFormula.Product

/-!
# The principal-prefix route for the all-character endpoint passage (optional)

The all-character endpoint-prefix growth estimate: the principal absolute Euler prefix
`∏_{p ≤ M} (1 - p⁻¹)⁻¹` is `o(M)` (Chebyshev bounds, dyadic prime-harmonic blocks and Abel
summation), so `(‖∏_{p ≤ M} (1 - χ(p) p⁻¹)⁻¹‖ + 1) · 2/(M + 1) → 0` for every Dirichlet
character `χ`, and the four all-character endpoint tail theorems that follow from it.

The production endpoint passage concerns nontrivial quadratic characters. For those,
`SMSFormula.Product` derives the same growth estimate from the bounded Euler prefix
(`dirichlet_L_nontrivial_character_endpoint_prefix_mul_two_div_nat_succ_tendsto_zero`) and
uses the `_of_prefix_growth` forms of the tail theorems, so it does not need this module.
The root module `SMSFormula` imports this module. The declarations were moved here unchanged,
with the namespace, sections and `variable`s of `SMSFormula.Product`.
-/

noncomputable section

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

/-! ## Good-prime finite orthogonal group -/

section GoodPrimeFiniteOrthogonalGroup

open Matrix

/-! ### Weighted-identity transitivity by Gram reflections -/

/-! ### The rank-six identity recurrence -/

end GoodPrimeFiniteOrthogonalGroup

/-- One Euler factor in the endpoint Dirichlet-character prefix is bounded in
norm by the corresponding principal absolute Euler factor. -/
lemma dirichlet_L_character_endpoint_eulerFactor_norm_le_principal
    {m : ℕ} (χ : DirichletCharacter ℂ m) (p : ℕ) (hp : p.Prime) :
    ‖(1 - χ p * (p : ℂ) ^ (-((1 : ℕ) : ℂ)))⁻¹‖ ≤
      (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹ := by
  let z : ℂ := χ p * (p : ℂ) ^ (-((1 : ℕ) : ℂ))
  let a : ℝ := (p : ℝ)⁻¹
  have ha_rpow : (p : ℝ) ^ (-1 : ℝ) = a := by
    rw [Real.rpow_neg (Nat.cast_nonneg p)]
    simp [a]
  have hpow : ‖(p : ℂ) ^ (-((1 : ℕ) : ℂ))‖ = a := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    simp only [Complex.neg_re, Nat.cast_one]
    rw [Real.rpow_neg (Nat.cast_nonneg p)]
    simp [a]
  have hz_le : ‖z‖ ≤ a := by
    have hχ : ‖χ p‖ ≤ 1 := χ.norm_le_one p
    calc
      ‖z‖ = ‖χ p‖ * ‖(p : ℂ) ^ (-((1 : ℕ) : ℂ))‖ := by simp [z]
      _ ≤ 1 * ‖(p : ℂ) ^ (-((1 : ℕ) : ℂ))‖ := by
        exact mul_le_mul hχ le_rfl (norm_nonneg _) zero_le_one
      _ = a := by simpa using hpow
  have ha_lt_one : a < 1 := by
    have hp_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    dsimp [a]
    exact inv_lt_one_of_one_lt₀ hp_real
  have hz_lt_one : ‖z‖ < 1 := lt_of_le_of_lt hz_le ha_lt_one
  have hden_lower : 1 - ‖z‖ ≤ ‖1 - z‖ := by
    simpa [sub_eq_add_neg] using norm_sub_norm_le (1 : ℂ) z
  have hden_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt_one
  have hnorm_pos : 0 < ‖1 - z‖ := lt_of_lt_of_le hden_pos hden_lower
  have hfirst : ‖1 - z‖⁻¹ ≤ (1 - ‖z‖)⁻¹ :=
    (inv_le_inv₀ hnorm_pos hden_pos).mpr hden_lower
  have hsecond : (1 - ‖z‖)⁻¹ ≤ (1 - a)⁻¹ := by
    have ha_pos : 0 < 1 - a := sub_pos.mpr ha_lt_one
    have hle : 1 - a ≤ 1 - ‖z‖ := by linarith
    exact (inv_le_inv₀ hden_pos ha_pos).mpr hle
  calc
    ‖(1 - χ p * (p : ℂ) ^ (-((1 : ℕ) : ℂ)))⁻¹‖ = ‖1 - z‖⁻¹ := by
      simp [z, norm_inv]
    _ ≤ (1 - ‖z‖)⁻¹ := hfirst
    _ ≤ (1 - a)⁻¹ := hsecond
    _ = (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹ := by simp [ha_rpow]

/-- The endpoint Dirichlet-character Euler prefix is bounded by the principal
absolute Euler prefix. -/
lemma dirichlet_L_character_endpoint_prefix_norm_le_principal_abs_prefix
    {m : ℕ} (χ : DirichletCharacter ℂ m) (M : ℕ) :
    ‖((M + 1).primesBelow.prod fun p =>
      (1 - χ p * (p : ℂ) ^ (-((1 : ℕ) : ℂ)))⁻¹)‖ ≤
      ((M + 1).primesBelow.prod fun p =>
        (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹) := by
  let S : Finset ℕ := (M + 1).primesBelow
  let f : ℕ → ℂ := fun p => (1 - χ p * (p : ℂ) ^ (-((1 : ℕ) : ℂ)))⁻¹
  let g : ℕ → ℝ := fun p => (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹
  calc
    ‖S.prod f‖ ≤ S.prod fun p => ‖f p‖ := by
      exact Finset.norm_prod_le S f
    _ ≤ S.prod g := by
      refine Finset.prod_le_prod (fun p _hp => norm_nonneg (f p)) ?_
      intro p hp
      exact dirichlet_L_character_endpoint_eulerFactor_norm_le_principal χ p
        (Nat.prime_of_mem_primesBelow hp)

/-- Positivity of one principal endpoint Euler factor. -/
lemma dirichlet_L_character_endpoint_principal_abs_eulerFactor_pos
    (p : ℕ) (hp : p.Prime) :
    0 < (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹ := by
  have hp_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlt : (p : ℝ) ^ (-1 : ℝ) < 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg p)]
    simpa using inv_lt_one_of_one_lt₀ hp_real
  exact inv_pos.mpr (sub_pos.mpr hlt)

/-- The logarithm of the principal absolute endpoint Euler prefix is the
corresponding additive Mertens sum. -/
lemma dirichlet_L_character_endpoint_principal_abs_prefix_log_eq_sum (M : ℕ) :
    Real.log ((M + 1).primesBelow.prod fun p =>
        (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹) =
      ((M + 1).primesBelow.sum fun p =>
        -Real.log (1 - (p : ℝ) ^ (-1 : ℝ))) := by
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl ?_
    intro p hp
    simp [Real.log_inv]
  · intro p hp
    exact ne_of_gt
      (dirichlet_L_character_endpoint_principal_abs_eulerFactor_pos p
        (Nat.prime_of_mem_primesBelow hp))

/-- Monotonicity of the repository's prime cutoff sets in successor notation. -/
lemma primesBelow_succ_mono {a b : ℕ} (h : a ≤ b) :
    (a + 1).primesBelow ⊆ (b + 1).primesBelow := by
  intro p hp
  rw [Nat.mem_primesBelow] at hp ⊢
  exact ⟨lt_of_lt_of_le hp.1 (Nat.succ_le_succ h), hp.2⟩

/-- Split a finite interval difference through an intermediate finite set. -/
lemma finset_sdiff_split_of_subset {α : Type*} [DecidableEq α]
    {A B C : Finset α} (hBA : B ⊆ A) (hAC : A ⊆ C) :
    C \ B = (A \ B) ∪ (C \ A) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · intro hx
    by_cases hxA : x ∈ A
    · exact Or.inl ⟨hxA, hx.2⟩
    · exact Or.inr ⟨hx.1, hxA⟩
  · intro hx
    rcases hx with hx | hx
    · exact ⟨hAC hx.1, hx.2⟩
    · exact ⟨hx.1, fun hxB => hx.2 (hBA hxB)⟩

/-- Chebyshev's upper bound for the prime-counting function in the repository's
`Nat.primesBelow (M + 1)` cutoff notation.  This is the unweighted cutoff
input needed by the Abel route from Chebyshev bounds to sublinear principal
Euler-prefix growth. -/
lemma dirichlet_L_character_endpoint_primeCounting_primesBelow_le_log4_add
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in Filter.atTop,
      ((M + 1).primesBelow.card : ℝ) ≤
        (Real.log 4 + ε) * (M : ℝ) / Real.log (M : ℝ) := by
  have harg : Filter.Tendsto (fun M : ℕ => (M : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hcheb := harg.eventually (Chebyshev.eventually_primeCounting_le hε)
  filter_upwards [hcheb] with M hM
  simpa [Nat.floor_natCast, Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting] using hM

/-- A one-block Abel/Chebyshev estimate for the reciprocal-prime sum.  On the
dyadic block `M < p ≤ 2M`, each reciprocal is at most `(M + 1)⁻¹`, so
Chebyshev's prime-counting bound controls the whole block. -/
lemma dirichlet_L_character_endpoint_prime_harmonic_dyadic_block_le_primeCounting_bound
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in Filter.atTop,
      (((2 * M + 1).primesBelow \ (M + 1).primesBelow).sum fun p =>
          (p : ℝ) ^ (-1 : ℝ)) ≤
        ((Real.log 4 + ε) * (2 * M : ℝ) / Real.log (2 * M : ℝ)) *
          ((M + 1 : ℝ)⁻¹) := by
  have hcount :=
    dirichlet_L_character_endpoint_primeCounting_primesBelow_le_log4_add hε
  rw [Filter.eventually_atTop] at hcount ⊢
  rcases hcount with ⟨N₀, hN₀⟩
  refine ⟨N₀, ?_⟩
  intro M hM
  let S : Finset ℕ := (2 * M + 1).primesBelow \ (M + 1).primesBelow
  have hterm : ∀ p ∈ S, (p : ℝ) ^ (-1 : ℝ) ≤ ((M + 1 : ℝ)⁻¹) := by
    intro p hpS
    have hp_big : p ∈ (2 * M + 1).primesBelow := (Finset.mem_sdiff.mp hpS).1
    have hp_not_small : p ∉ (M + 1).primesBelow := (Finset.mem_sdiff.mp hpS).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp_big
    have hM_le_p : M + 1 ≤ p := by
      by_contra hlt
      have hp_lt : p < M + 1 := Nat.lt_of_not_ge hlt
      exact hp_not_small (Nat.mem_primesBelow.mpr ⟨hp_lt, hp_prime⟩)
    have hM_pos : 0 < (M + 1 : ℝ) := by positivity
    have hp_pos : 0 < (p : ℝ) := by
      exact_mod_cast hp_prime.pos
    have hM_le_p_real : (M + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hM_le_p
    have hinv : (p : ℝ)⁻¹ ≤ (M + 1 : ℝ)⁻¹ :=
      (inv_le_inv₀ hp_pos hM_pos).mpr hM_le_p_real
    simpa [Real.rpow_neg (Nat.cast_nonneg p)] using hinv
  have hsum_const :
      (S.sum fun p => (p : ℝ) ^ (-1 : ℝ)) ≤ S.card * ((M + 1 : ℝ)⁻¹) := by
    calc
      (S.sum fun p => (p : ℝ) ^ (-1 : ℝ))
          ≤ S.sum fun _p => ((M + 1 : ℝ)⁻¹) := by
        exact Finset.sum_le_sum hterm
      _ = S.card * ((M + 1 : ℝ)⁻¹) := by
        simp
  have hcardS : (S.card : ℝ) ≤ ((2 * M + 1).primesBelow.card : ℝ) := by
    have hsubset : S ⊆ (2 * M + 1).primesBelow := by
      intro p hp
      exact (Finset.mem_sdiff.mp hp).1
    exact_mod_cast Finset.card_le_card hsubset
  have hcountM :
      ((2 * M + 1).primesBelow.card : ℝ) ≤
        (Real.log 4 + ε) * (2 * M : ℝ) / Real.log (2 * M : ℝ) := by
    simpa [Nat.cast_mul] using hN₀ (2 * M) (le_trans hM (Nat.le_mul_of_pos_left M zero_lt_two))
  have hfactor_nonneg : 0 ≤ ((M + 1 : ℝ)⁻¹) := by positivity
  have hcard_bound :
      S.card * ((M + 1 : ℝ)⁻¹) ≤
        ((Real.log 4 + ε) * (2 * M : ℝ) / Real.log (2 * M : ℝ)) *
          ((M + 1 : ℝ)⁻¹) := by
    exact mul_le_mul_of_nonneg_right (le_trans hcardS hcountM) hfactor_nonneg
  exact le_trans hsum_const hcard_bound

/-- A cleaner asymptotic form of the dyadic reciprocal-prime block estimate.
For large `M`, the block `M < p ≤ 2M` contributes at most a constant multiple
of `1 / log (M + 1)`.  This is the local input needed for the later dyadic
summation route to the principal endpoint-prefix growth estimate. -/
lemma dirichlet_L_character_endpoint_prime_harmonic_dyadic_block_le_inv_log
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in Filter.atTop,
      (((2 * M + 1).primesBelow \ (M + 1).primesBelow).sum fun p =>
          (p : ℝ) ^ (-1 : ℝ)) ≤
        (2 * (Real.log 4 + ε)) / Real.log (M + 1 : ℝ) := by
  have hblock :=
    dirichlet_L_character_endpoint_prime_harmonic_dyadic_block_le_primeCounting_bound
      hε
  have hlarge : ∀ᶠ M : ℕ in Filter.atTop, 2 ≤ M := by
    rw [Filter.eventually_atTop]
    exact ⟨2, fun M hM => hM⟩
  filter_upwards [hblock, hlarge] with M hblockM hM_large
  have hcoef_nonneg : 0 ≤ Real.log 4 + ε := by
    exact add_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt hε)
  have hM_succ_pos : 0 < (M + 1 : ℝ) := by positivity
  have hM_succ_one_lt : 1 < (M + 1 : ℝ) := by
    have hnat : 1 < M + 1 := by omega
    exact_mod_cast hnat
  have hlog_succ_pos : 0 < Real.log (M + 1 : ℝ) :=
    Real.log_pos hM_succ_one_lt
  have htwoM_one_lt : 1 < (2 * M : ℝ) := by
    have hnat : 1 < 2 * M := by nlinarith
    exact_mod_cast hnat
  have hlog_twoM_pos : 0 < Real.log (2 * M : ℝ) :=
    Real.log_pos htwoM_one_lt
  have hsucc_le_twoM : (M + 1 : ℝ) ≤ (2 * M : ℝ) := by
    have hnat : M + 1 ≤ 2 * M := by nlinarith
    exact_mod_cast hnat
  have hlog_inv_le :
      (Real.log (2 * M : ℝ))⁻¹ ≤ (Real.log (M + 1 : ℝ))⁻¹ := by
    have hlog_le : Real.log (M + 1 : ℝ) ≤ Real.log (2 * M : ℝ) :=
      Real.log_le_log hM_succ_pos hsucc_le_twoM
    exact (inv_le_inv₀ hlog_twoM_pos hlog_succ_pos).mpr hlog_le
  have hratio_le_two : (2 * M : ℝ) / (M + 1 : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hM_succ_pos]
    ring_nf
    linarith
  have hfactor :
      ((2 * M : ℝ) / Real.log (2 * M : ℝ)) * ((M + 1 : ℝ)⁻¹) ≤
        2 / Real.log (M + 1 : ℝ) := by
    calc
      ((2 * M : ℝ) / Real.log (2 * M : ℝ)) * ((M + 1 : ℝ)⁻¹)
          = ((2 * M : ℝ) / (M + 1 : ℝ)) * (Real.log (2 * M : ℝ))⁻¹ := by
        ring
      _ ≤ 2 * (Real.log (M + 1 : ℝ))⁻¹ := by
        exact mul_le_mul hratio_le_two hlog_inv_le
          (le_of_lt (inv_pos.mpr hlog_twoM_pos))
          (by positivity)
      _ = 2 / Real.log (M + 1 : ℝ) := by
        rw [div_eq_mul_inv]
  have hrhs :
      ((Real.log 4 + ε) * (2 * M : ℝ) / Real.log (2 * M : ℝ)) *
          ((M + 1 : ℝ)⁻¹) ≤
        (2 * (Real.log 4 + ε)) / Real.log (M + 1 : ℝ) := by
    calc
      ((Real.log 4 + ε) * (2 * M : ℝ) / Real.log (2 * M : ℝ)) *
          ((M + 1 : ℝ)⁻¹)
          = (Real.log 4 + ε) *
              (((2 * M : ℝ) / Real.log (2 * M : ℝ)) *
                ((M + 1 : ℝ)⁻¹)) := by
        ring
      _ ≤ (Real.log 4 + ε) * (2 / Real.log (M + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hfactor hcoef_nonneg
      _ = (2 * (Real.log 4 + ε)) / Real.log (M + 1 : ℝ) := by
        ring
  exact le_trans hblockM hrhs

/-- The first `r` dyadic reciprocal-prime blocks telescope to the reciprocal
prime sum over the interval `M < p ≤ 2^r M`.  This is the finite-cover
bookkeeping needed before allowing the number of dyadic blocks to vary with
the upper cutoff. -/
lemma dirichlet_L_character_endpoint_prime_harmonic_dyadic_initial_blocks_sum
    (r M : ℕ) :
    (Finset.range r).sum (fun j =>
      ((((2 * ((2 ^ j) * M) + 1).primesBelow \
          (((2 ^ j) * M) + 1).primesBelow).sum fun p =>
          (p : ℝ) ^ (-1 : ℝ)))) =
      (((2 ^ r * M + 1).primesBelow \ (M + 1).primesBelow).sum fun p =>
        (p : ℝ) ^ (-1 : ℝ)) := by
  induction r with
  | zero =>
      simp
  | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      let B : Finset ℕ := (M + 1).primesBelow
      let A : Finset ℕ := (2 ^ r * M + 1).primesBelow
      let C : Finset ℕ := (2 ^ (r + 1) * M + 1).primesBelow
      have hBA : B ⊆ A := by
        exact primesBelow_succ_mono
          (Nat.le_mul_of_pos_left M (pow_pos (by norm_num : (0 : ℕ) < 2) r))
      have hAC : A ⊆ C := by
        exact primesBelow_succ_mono (by
          have hpow : 2 ^ r ≤ 2 ^ (r + 1) :=
            Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ r)
          exact Nat.mul_le_mul_right M hpow)
      have hsplit : C \ B = (A \ B) ∪ (C \ A) :=
        finset_sdiff_split_of_subset hBA hAC
      have hdisj : Disjoint (A \ B) (C \ A) := by
        rw [Finset.disjoint_left]
        intro x hxAB hxCA
        rw [Finset.mem_sdiff] at hxAB hxCA
        exact hxCA.2 hxAB.1
      have hC_eq :
          C \ A =
            (2 * ((2 ^ r) * M) + 1).primesBelow \
              (((2 ^ r) * M) + 1).primesBelow := by
        simp [C, A, pow_succ, Nat.mul_left_comm, Nat.mul_comm]
      calc
        (∑ x ∈ A \ B, (x : ℝ) ^ (-1 : ℝ)) +
            ∑ x ∈ (2 * (2 ^ r * M) + 1).primesBelow \
                (2 ^ r * M + 1).primesBelow,
              (x : ℝ) ^ (-1 : ℝ)
            = (∑ x ∈ A \ B, (x : ℝ) ^ (-1 : ℝ)) +
                ∑ x ∈ C \ A, (x : ℝ) ^ (-1 : ℝ) := by
              rw [hC_eq]
        _ = ∑ x ∈ (A \ B) ∪ (C \ A), (x : ℝ) ^ (-1 : ℝ) := by
              rw [Finset.sum_union hdisj]
        _ = ∑ x ∈ C \ B, (x : ℝ) ^ (-1 : ℝ) := by
              rw [hsplit]
        _ = ∑ x ∈ (2 ^ (r + 1) * M + 1).primesBelow \
              (M + 1).primesBelow,
              (x : ℝ) ^ (-1 : ℝ) := rfl

/-- The scaled dyadic block estimate is uniform in the dyadic scale.  This is
the version needed when the number of dyadic blocks is allowed to depend on
the cutoff. -/
lemma dirichlet_L_character_endpoint_prime_harmonic_dyadic_scaled_block_le_inv_log_uniform
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in Filter.atTop,
      ∀ j : ℕ,
        (((2 * ((2 ^ j) * M) + 1).primesBelow \
            (((2 ^ j) * M) + 1).primesBelow).sum fun p =>
            (p : ℝ) ^ (-1 : ℝ)) ≤
          (2 * (Real.log 4 + ε)) / Real.log (((2 ^ j) * M : ℕ) + 1 : ℝ) := by
  have hblock :=
    dirichlet_L_character_endpoint_prime_harmonic_dyadic_block_le_inv_log
      hε
  rw [Filter.eventually_atTop] at hblock ⊢
  rcases hblock with ⟨N₀, hN₀⟩
  refine ⟨N₀, ?_⟩
  intro M hM j
  have hpow_pos : 0 < 2 ^ j := pow_pos (by norm_num : (0 : ℕ) < 2) j
  exact hN₀ ((2 ^ j) * M) (le_trans hM (Nat.le_mul_of_pos_left M hpow_pos))

/-- A cutoff-uniform version of the finite dyadic block summation estimate:
for all sufficiently large base cutoffs `M`, every initial family of `r`
dyadic blocks is bounded by `r` times the common logarithmic block bound. -/
lemma dirichlet_L_character_endpoint_prime_harmonic_dyadic_scaled_blocks_range_sum_le_card_inv_log_uniform
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in Filter.atTop,
      ∀ r : ℕ,
        ((Finset.range r).sum fun j =>
          (((2 * ((2 ^ j) * M) + 1).primesBelow \
              (((2 ^ j) * M) + 1).primesBelow).sum fun p =>
              (p : ℝ) ^ (-1 : ℝ))) ≤
          (r : ℝ) *
            ((2 * (Real.log 4 + ε)) / Real.log (M + 1 : ℝ)) := by
  classical
  have hblocks :=
    dirichlet_L_character_endpoint_prime_harmonic_dyadic_scaled_block_le_inv_log_uniform
      hε
  have hlarge : ∀ᶠ M : ℕ in Filter.atTop, 2 ≤ M := by
    rw [Filter.eventually_atTop]
    exact ⟨2, fun M hM => hM⟩
  filter_upwards [hblocks, hlarge] with M hblocksM hM_large r
  let C : ℝ := 2 * (Real.log 4 + ε)
  have hC_nonneg : 0 ≤ C := by
    exact mul_nonneg zero_le_two
      (add_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt hε))
  have hM_succ_pos : 0 < (M + 1 : ℝ) := by positivity
  have hM_succ_one_lt : 1 < (M + 1 : ℝ) := by
    have hnat : 1 < M + 1 := by omega
    exact_mod_cast hnat
  have hlog_succ_pos : 0 < Real.log (M + 1 : ℝ) :=
    Real.log_pos hM_succ_one_lt
  have hterm :
      ∀ j ∈ Finset.range r,
        (((2 * ((2 ^ j) * M) + 1).primesBelow \
            (((2 ^ j) * M) + 1).primesBelow).sum fun p =>
            (p : ℝ) ^ (-1 : ℝ)) ≤
          C / Real.log (M + 1 : ℝ) := by
    intro j _hj
    have hpow_pos : 0 < 2 ^ j := pow_pos (by norm_num : (0 : ℕ) < 2) j
    have hbase_le_nat : M + 1 ≤ ((2 ^ j) * M) + 1 := by
      exact Nat.succ_le_succ (Nat.le_mul_of_pos_left M hpow_pos)
    have hbase_le_real :
        (M + 1 : ℝ) ≤ (((2 ^ j) * M : ℕ) + 1 : ℝ) := by
      exact_mod_cast hbase_le_nat
    have hlog_le :
        Real.log (M + 1 : ℝ) ≤
          Real.log (((2 ^ j) * M : ℕ) + 1 : ℝ) :=
      Real.log_le_log hM_succ_pos hbase_le_real
    have hlog_scaled_pos :
        0 < Real.log (((2 ^ j) * M : ℕ) + 1 : ℝ) :=
      lt_of_lt_of_le hlog_succ_pos hlog_le
    have hinv :
        (Real.log (((2 ^ j) * M : ℕ) + 1 : ℝ))⁻¹ ≤
          (Real.log (M + 1 : ℝ))⁻¹ :=
      (inv_le_inv₀ hlog_scaled_pos hlog_succ_pos).mpr hlog_le
    have hfactor :
        C / Real.log (((2 ^ j) * M : ℕ) + 1 : ℝ) ≤
          C / Real.log (M + 1 : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv hC_nonneg
    exact le_trans (by simpa [C] using hblocksM j) hfactor
  calc
    ((Finset.range r).sum fun j =>
        (((2 * ((2 ^ j) * M) + 1).primesBelow \
            (((2 ^ j) * M) + 1).primesBelow).sum fun p =>
            (p : ℝ) ^ (-1 : ℝ)))
        ≤ (Finset.range r).sum fun _j => C / Real.log (M + 1 : ℝ) := by
          exact Finset.sum_le_sum hterm
    _ = (r : ℝ) * (C / Real.log (M + 1 : ℝ)) := by
          simp
    _ = (r : ℝ) *
          ((2 * (Real.log 4 + ε)) / Real.log (M + 1 : ℝ)) := by
          rfl

/-- Cutoff-uniform dyadic initial-segment estimate.  Unlike the preceding
fixed-`r` version, the eventual lower cutoff is independent of the number of
dyadic blocks, so a later Abel summation may choose `r` from the endpoint
cutoff. -/
lemma dirichlet_L_character_endpoint_prime_harmonic_dyadic_initial_segment_le_card_inv_log_uniform
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in Filter.atTop,
      ∀ r : ℕ,
        (((2 ^ r * M + 1).primesBelow \ (M + 1).primesBelow).sum fun p =>
            (p : ℝ) ^ (-1 : ℝ)) ≤
          (r : ℝ) *
            ((2 * (Real.log 4 + ε)) / Real.log (M + 1 : ℝ)) := by
  have hblocks :=
    dirichlet_L_character_endpoint_prime_harmonic_dyadic_scaled_blocks_range_sum_le_card_inv_log_uniform
      hε
  filter_upwards [hblocks] with M hM r
  calc
    (((2 ^ r * M + 1).primesBelow \ (M + 1).primesBelow).sum fun p =>
        (p : ℝ) ^ (-1 : ℝ))
        = (Finset.range r).sum (fun j =>
            ((((2 * ((2 ^ j) * M) + 1).primesBelow \
                (((2 ^ j) * M) + 1).primesBelow).sum fun p =>
                (p : ℝ) ^ (-1 : ℝ)))) := by
              rw [dirichlet_L_character_endpoint_prime_harmonic_dyadic_initial_blocks_sum]
    _ ≤ (r : ℝ) *
          ((2 * (Real.log 4 + ε)) / Real.log (M + 1 : ℝ)) := hM r

/-- A cutoff-dependent dyadic cover for reciprocal-prime tails.  The uniform
initial-segment estimate can be applied with `r = Nat.clog 2 (K + 1)`, so any
tail from a large base cutoff `M` to a later cutoff `K` is bounded by the
number of dyadic blocks needed to dominate `K`. -/
lemma dirichlet_L_character_endpoint_prime_harmonic_tail_le_clog_inv_log_uniform
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in Filter.atTop,
      ∀ K : ℕ, M ≤ K →
        (((K + 1).primesBelow \ (M + 1).primesBelow).sum fun p =>
            (p : ℝ) ^ (-1 : ℝ)) ≤
          (Nat.clog 2 (K + 1) : ℝ) *
            ((2 * (Real.log 4 + ε)) / Real.log (M + 1 : ℝ)) := by
  have hdyadic :=
    dirichlet_L_character_endpoint_prime_harmonic_dyadic_initial_segment_le_card_inv_log_uniform
      hε
  have hlarge : ∀ᶠ M : ℕ in Filter.atTop, 1 ≤ M := by
    rw [Filter.eventually_atTop]
    exact ⟨1, fun M hM => hM⟩
  filter_upwards [hdyadic, hlarge] with M hdyadicM hM_pos K _hMK
  let r : ℕ := Nat.clog 2 (K + 1)
  have hK_le_pow : K + 1 ≤ 2 ^ r := by
    exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp le_rfl
  have hK_le_mul : K ≤ 2 ^ r * M := by
    exact le_trans (Nat.le_succ K)
      (le_trans hK_le_pow (Nat.le_mul_of_pos_right (2 ^ r) hM_pos))
  have hupper :
      (K + 1).primesBelow ⊆ (2 ^ r * M + 1).primesBelow :=
    primesBelow_succ_mono hK_le_mul
  have hsubset :
      (K + 1).primesBelow \ (M + 1).primesBelow ⊆
        (2 ^ r * M + 1).primesBelow \ (M + 1).primesBelow := by
    intro p hp
    rw [Finset.mem_sdiff] at hp ⊢
    exact ⟨hupper hp.1, hp.2⟩
  have hsum_subset :
      (((K + 1).primesBelow \ (M + 1).primesBelow).sum fun p =>
          (p : ℝ) ^ (-1 : ℝ)) ≤
        (((2 ^ r * M + 1).primesBelow \ (M + 1).primesBelow).sum fun p =>
          (p : ℝ) ^ (-1 : ℝ)) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (by
        intro p _hp_upper _hp_tail
        exact Real.rpow_nonneg (Nat.cast_nonneg p) _)
  exact le_trans hsum_subset (by simpa [r] using hdyadicM r)

/-- The dyadic ceiling used in the Chebyshev tail bound is controlled by the
ordinary real logarithm. -/
lemma nat_clog_two_succ_cast_le_log_div_log_two_add_one (K : ℕ) :
    (Nat.clog 2 (K + 1) : ℝ) ≤
      Real.log (K + 1 : ℝ) / Real.log 2 + 1 := by
  have hsucc_one : (1 : ℝ) ≤ (K + 1 : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le K) : 1 ≤ K + 1)
  have hlog_nonneg : 0 ≤ Real.logb 2 (K + 1 : ℝ) := by
    exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hsucc_one
  have hceil : (⌈Real.logb 2 (K + 1 : ℝ)⌉₊ : ℝ) <
      Real.logb 2 (K + 1 : ℝ) + 1 :=
    Nat.ceil_lt_add_one hlog_nonneg
  have hceil_eq :
      ⌈Real.logb 2 (K + 1 : ℝ)⌉₊ = Nat.clog 2 (K + 1) := by
    simpa using (Real.natCeil_logb_natCast 2 (K + 1))
  have hle :
      (Nat.clog 2 (K + 1) : ℝ) ≤
        Real.logb 2 (K + 1 : ℝ) + 1 :=
    le_of_lt (by simpa [hceil_eq] using hceil)
  simpa [Real.logb] using hle

/-- The cutoff-uniform reciprocal-prime tail bound with the dyadic ceiling
converted to an ordinary real-logarithmic upper bound.  This is the analytic
bookkeeping needed before proving a principal Euler-prefix growth estimate
from the Chebyshev/Abel route. -/
lemma dirichlet_L_character_endpoint_prime_harmonic_tail_le_log_inv_log_uniform
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in Filter.atTop,
      ∀ K : ℕ, M ≤ K →
        (((K + 1).primesBelow \ (M + 1).primesBelow).sum fun p =>
            (p : ℝ) ^ (-1 : ℝ)) ≤
          (Real.log (K + 1 : ℝ) / Real.log 2 + 1) *
            ((2 * (Real.log 4 + ε)) / Real.log (M + 1 : ℝ)) := by
  have htail :=
    dirichlet_L_character_endpoint_prime_harmonic_tail_le_clog_inv_log_uniform hε
  have hlarge : ∀ᶠ M : ℕ in Filter.atTop, 2 ≤ M := by
    rw [Filter.eventually_atTop]
    exact ⟨2, fun M hM => hM⟩
  filter_upwards [htail, hlarge] with M htailM hM_large K hMK
  let C : ℝ := (2 * (Real.log 4 + ε)) / Real.log (M + 1 : ℝ)
  have hM_succ_one_lt : 1 < (M + 1 : ℝ) := by
    have hnat : 1 < M + 1 := by omega
    exact_mod_cast hnat
  have hlog_pos : 0 < Real.log (M + 1 : ℝ) :=
    Real.log_pos hM_succ_one_lt
  have hcoef_nonneg : 0 ≤ 2 * (Real.log 4 + ε) := by
    exact mul_nonneg zero_le_two
      (add_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt hε))
  have hC_nonneg : 0 ≤ C := by
    exact div_nonneg hcoef_nonneg (le_of_lt hlog_pos)
  have hclog_le := nat_clog_two_succ_cast_le_log_div_log_two_add_one K
  have hmul :
      (Nat.clog 2 (K + 1) : ℝ) * C ≤
        (Real.log (K + 1 : ℝ) / Real.log 2 + 1) * C := by
    exact mul_le_mul_of_nonneg_right hclog_le hC_nonneg
  exact le_trans (by simpa [C] using htailM K hMK) hmul

/-- The Chebyshev/Abel dyadic tail estimate implies that the reciprocal-prime
prefix is eventually smaller than any fixed positive multiple of
`log (K + 1)`.  This is the first growth statement needed for the
principal Euler-prefix `o(M)` route. -/
lemma dirichlet_L_character_endpoint_prime_harmonic_prefix_le_log_mul
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in Filter.atTop,
      ((K + 1).primesBelow.sum fun p => (p : ℝ) ^ (-1 : ℝ)) ≤
        ε * Real.log (K + 1 : ℝ) := by
  classical
  have hlog_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let A : ℝ := 2 * (Real.log 4 + 1)
  have harg :
      Filter.Tendsto (fun M : ℕ => (M + 1 : ℝ)) Filter.atTop Filter.atTop := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hlog_atTop :
      Filter.Tendsto (fun M : ℕ => Real.log (M + 1 : ℝ))
        Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp harg
  have hcoef_tendsto :
      Filter.Tendsto (fun M : ℕ => A * (Real.log (M + 1 : ℝ))⁻¹)
        Filter.atTop (nhds 0) := by
    simpa using (Filter.Tendsto.inv_tendsto_atTop hlog_atTop).const_mul A
  have hcoef_small :
      ∀ᶠ M : ℕ in Filter.atTop,
        A / Real.log (M + 1 : ℝ) ≤ ε * Real.log 2 / 4 := by
    have htarget_pos : 0 < ε * Real.log 2 / 4 := by positivity
    have hsmall :
        ∀ᶠ M : ℕ in Filter.atTop,
          A * (Real.log (M + 1 : ℝ))⁻¹ < ε * Real.log 2 / 4 :=
      (tendsto_order.1 hcoef_tendsto).2 (ε * Real.log 2 / 4) htarget_pos
    filter_upwards [hsmall] with M hM
    simpa [div_eq_mul_inv] using le_of_lt hM
  have htail :=
    dirichlet_L_character_endpoint_prime_harmonic_tail_le_log_inv_log_uniform
      (by norm_num : (0 : ℝ) < 1)
  rw [Filter.eventually_atTop] at htail hcoef_small
  rcases htail with ⟨M₁, hM₁⟩
  rcases hcoef_small with ⟨M₂, hM₂⟩
  let M₀ : ℕ := max M₁ M₂
  let C : ℝ := A / Real.log (M₀ + 1 : ℝ)
  let B : ℝ :=
    ((M₀ + 1).primesBelow.sum fun p => (p : ℝ) ^ (-1 : ℝ)) + C
  have htail_M₀ :
      ∀ K : ℕ, M₀ ≤ K →
        (((K + 1).primesBelow \ (M₀ + 1).primesBelow).sum fun p =>
            (p : ℝ) ^ (-1 : ℝ)) ≤
          (Real.log (K + 1 : ℝ) / Real.log 2 + 1) * C := by
    intro K hMK
    simpa [A, C] using hM₁ M₀ (le_max_left M₁ M₂) K hMK
  have hC_small : C ≤ ε * Real.log 2 / 4 := by
    simpa [A, C, M₀] using hM₂ M₀ (le_max_right M₁ M₂)
  have hcoeff_small : C / Real.log 2 ≤ ε / 4 := by
    rw [div_le_iff₀ hlog_two_pos]
    linarith
  have hlog_scaled_atTop :
      Filter.Tendsto (fun K : ℕ => (3 * ε / 4) * Real.log (K + 1 : ℝ))
        Filter.atTop Filter.atTop := by
    exact Filter.Tendsto.const_mul_atTop (by positivity : 0 < 3 * ε / 4)
      hlog_atTop
  have hB_log :
      ∀ᶠ K : ℕ in Filter.atTop,
        B ≤ (3 * ε / 4) * Real.log (K + 1 : ℝ) :=
    hlog_scaled_atTop.eventually_ge_atTop B
  filter_upwards [Filter.eventually_ge_atTop M₀, hB_log] with K hMK hB_le
  have hsubset : (M₀ + 1).primesBelow ⊆ (K + 1).primesBelow :=
    primesBelow_succ_mono hMK
  have hsum_split :
      ((K + 1).primesBelow.sum fun p => (p : ℝ) ^ (-1 : ℝ)) =
        (((K + 1).primesBelow \ (M₀ + 1).primesBelow).sum fun p =>
            (p : ℝ) ^ (-1 : ℝ)) +
          ((M₀ + 1).primesBelow.sum fun p => (p : ℝ) ^ (-1 : ℝ)) := by
    simpa using
      (Finset.sum_sdiff
        (s₁ := (M₀ + 1).primesBelow) (s₂ := (K + 1).primesBelow)
        (f := fun p => (p : ℝ) ^ (-1 : ℝ)) hsubset).symm
  have hlog_nonneg : 0 ≤ Real.log (K + 1 : ℝ) := by
    exact Real.log_nonneg
      (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le K) : 1 ≤ K + 1))
  have htail_le :
      (((K + 1).primesBelow \ (M₀ + 1).primesBelow).sum fun p =>
          (p : ℝ) ^ (-1 : ℝ)) ≤
        (ε / 4) * Real.log (K + 1 : ℝ) + C := by
    have hcoeff_mul :
        (C / Real.log 2) * Real.log (K + 1 : ℝ) ≤
          (ε / 4) * Real.log (K + 1 : ℝ) :=
      mul_le_mul_of_nonneg_right hcoeff_small hlog_nonneg
    calc
      (((K + 1).primesBelow \ (M₀ + 1).primesBelow).sum fun p =>
          (p : ℝ) ^ (-1 : ℝ))
          ≤ (Real.log (K + 1 : ℝ) / Real.log 2 + 1) * C := htail_M₀ K hMK
      _ = (C / Real.log 2) * Real.log (K + 1 : ℝ) + C := by ring
      _ ≤ (ε / 4) * Real.log (K + 1 : ℝ) + C := by
        linarith
  calc
    ((K + 1).primesBelow.sum fun p => (p : ℝ) ^ (-1 : ℝ))
        =
          (((K + 1).primesBelow \ (M₀ + 1).primesBelow).sum fun p =>
              (p : ℝ) ^ (-1 : ℝ)) +
            ((M₀ + 1).primesBelow.sum fun p => (p : ℝ) ^ (-1 : ℝ)) := hsum_split
    _ ≤ (ε / 4) * Real.log (K + 1 : ℝ) + B := by
      dsimp [B]
      linarith
    _ ≤ ε * Real.log (K + 1 : ℝ) := by
      linarith

/-- Chebyshev/Abel consequence: the reciprocal-prime prefix is
`o(log M)`.  This is stronger than what is needed for sublinear principal
Euler-prefix growth. -/
lemma dirichlet_L_character_endpoint_prime_harmonic_prefix_isLittleO_log :
    (fun M : ℕ =>
      ((M + 1).primesBelow.sum fun p => (p : ℝ) ^ (-1 : ℝ))) =o[Filter.atTop]
      (fun M : ℕ => Real.log (M + 1 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hprefix :=
    dirichlet_L_character_endpoint_prime_harmonic_prefix_le_log_mul hc
  filter_upwards [hprefix] with M hM
  have hsum_nonneg :
      0 ≤ ((M + 1).primesBelow.sum fun p => (p : ℝ) ^ (-1 : ℝ)) := by
    exact Finset.sum_nonneg fun p _hp =>
      Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hlog_nonneg : 0 ≤ Real.log (M + 1 : ℝ) := by
    exact Real.log_nonneg
      (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le M) : 1 ≤ M + 1))
  simpa [Real.norm_eq_abs, abs_of_nonneg hsum_nonneg, abs_of_nonneg hlog_nonneg]
    using hM

/-- One logarithmic principal Euler factor differs from the reciprocal-prime
term by at most a summable square term. -/
lemma dirichlet_L_character_endpoint_principal_abs_log_factor_le_harmonic_sq
    (p : ℕ) (hp : p.Prime) :
    -Real.log (1 - (p : ℝ) ^ (-1 : ℝ)) ≤
      (p : ℝ) ^ (-1 : ℝ) + 2 * (p : ℝ) ^ (-2 : ℝ) := by
  let x : ℝ := (p : ℝ) ^ (-1 : ℝ)
  have hp_real_two : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx_nonneg : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hx_le_half : x ≤ (1 / 2 : ℝ) := by
    have h_inv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      (inv_le_inv₀
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hp_real_two)
        (by norm_num : (0 : ℝ) < 2)).mpr hp_real_two
    simpa [x, Real.rpow_neg (Nat.cast_nonneg p)] using h_inv
  have hx_lt_one : x < 1 := lt_of_le_of_lt hx_le_half (by norm_num)
  have hden_pos : 0 < 1 - x := sub_pos.mpr hx_lt_one
  have hlog_le :
      -Real.log (1 - x) ≤ (1 - x)⁻¹ - 1 := by
    calc
      -Real.log (1 - x) = Real.log ((1 - x)⁻¹) := by rw [Real.log_inv]
      _ ≤ (1 - x)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hden_pos)
  have hfrac_le : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
    have hfrac_eq : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      field_simp [ne_of_gt hden_pos]
      ring
    rw [hfrac_eq]
    rw [div_le_iff₀ hden_pos]
    nlinarith [sq_nonneg x, hx_nonneg, hx_le_half]
  have hx_sq : x ^ 2 = (p : ℝ) ^ (-2 : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    norm_num
  have hx_one : x = (p : ℝ) ^ (-1 : ℝ) := rfl
  calc
    -Real.log (1 - (p : ℝ) ^ (-1 : ℝ)) = -Real.log (1 - x) := rfl
    _ ≤ (1 - x)⁻¹ - 1 := hlog_le
    _ ≤ x + 2 * x ^ 2 := hfrac_le
    _ = (p : ℝ) ^ (-1 : ℝ) + 2 * (p : ℝ) ^ (-2 : ℝ) := by
      rw [hx_one, hx_sq]

/-- Chebyshev/Abel consequence for the logarithm of the principal
absolute endpoint Euler prefix: the additive logarithmic prefix is still
`o(log M)`.  This combines the reciprocal-prime `o(log M)` estimate with the
already formal summable `p^{-2}` correction term. -/
lemma dirichlet_L_character_endpoint_principal_abs_prefix_log_isLittleO_log :
    (fun M : ℕ =>
      ((M + 1).primesBelow.sum fun p =>
        -Real.log (1 - (p : ℝ) ^ (-1 : ℝ)))) =o[Filter.atTop]
      (fun M : ℕ => Real.log (M + 1 : ℝ)) := by
  classical
  let sqTail : ℕ → ℝ := fun M =>
    ((M + 1).primesBelow.sum fun p => 2 * (p : ℝ) ^ (-2 : ℝ))
  let C : ℝ := ∑' n : ℕ, 2 * (n : ℝ) ^ (-2 : ℝ)
  have hsummable_sq : Summable (fun n : ℕ => 2 * (n : ℝ) ^ (-2 : ℝ)) := by
    exact (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).mul_left 2
  have hsquare_bound : ∀ M : ℕ, sqTail M ≤ C := by
    intro M
    simpa [sqTail, C] using
      (Summable.sum_le_tsum (s := (M + 1).primesBelow)
        (f := fun n : ℕ => 2 * (n : ℝ) ^ (-2 : ℝ))
        (fun n _hn => mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg n) _))
        hsummable_sq)
  have hsqLittle :
      sqTail =o[Filter.atTop] (fun M : ℕ => Real.log (M + 1 : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have harg :
        Filter.Tendsto (fun M : ℕ => (M + 1 : ℝ)) Filter.atTop Filter.atTop := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hlog_atTop :
        Filter.Tendsto (fun M : ℕ => Real.log (M + 1 : ℝ))
          Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp harg
    have hscaled_atTop :
        Filter.Tendsto (fun M : ℕ => c * Real.log (M + 1 : ℝ))
          Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc hlog_atTop
    have hC_eventually :
        ∀ᶠ M : ℕ in Filter.atTop, C ≤ c * Real.log (M + 1 : ℝ) :=
      hscaled_atTop.eventually_ge_atTop C
    filter_upwards [hC_eventually] with M hC_le
    have hsq_nonneg : 0 ≤ sqTail M := by
      exact Finset.sum_nonneg fun p _hp =>
        mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    have hlog_nonneg : 0 ≤ Real.log (M + 1 : ℝ) := by
      exact Real.log_nonneg
        (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le M) : 1 ≤ M + 1))
    have hsq_le : sqTail M ≤ c * Real.log (M + 1 : ℝ) :=
      le_trans (hsquare_bound M) hC_le
    simpa [Real.norm_eq_abs, abs_of_nonneg hsq_nonneg, abs_of_nonneg hlog_nonneg]
      using hsq_le
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hhalf_pos : 0 < c / 2 := by positivity
  have hharmonic :=
    (Asymptotics.isLittleO_iff.mp
      dirichlet_L_character_endpoint_prime_harmonic_prefix_isLittleO_log) hhalf_pos
  have hsquare := (Asymptotics.isLittleO_iff.mp hsqLittle) hhalf_pos
  filter_upwards [hharmonic, hsquare] with M hharm hsquareM
  let H : ℝ := ((M + 1).primesBelow.sum fun p => (p : ℝ) ^ (-1 : ℝ))
  let Q : ℝ := sqTail M
  let Lg : ℝ := ((M + 1).primesBelow.sum fun p =>
    -Real.log (1 - (p : ℝ) ^ (-1 : ℝ)))
  have hH_nonneg : 0 ≤ H := by
    exact Finset.sum_nonneg fun p _hp =>
      Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hQ_nonneg : 0 ≤ Q := by
    dsimp [Q, sqTail]
    exact Finset.sum_nonneg fun p _hp =>
      mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have hLg_nonneg : 0 ≤ Lg := by
    dsimp [Lg]
    refine Finset.sum_nonneg ?_
    intro p hp
    let x : ℝ := (p : ℝ) ^ (-1 : ℝ)
    have hp_real : (1 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
    have hx_lt_one : x < 1 := by
      dsimp [x]
      rw [Real.rpow_neg (Nat.cast_nonneg p)]
      simpa using inv_lt_one_of_one_lt₀ hp_real
    have hx_nonneg : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hx_pos : 0 < 1 - x := sub_pos.mpr hx_lt_one
    have hone_le_inv : (1 : ℝ) ≤ (1 - x)⁻¹ := by
      have hden_le_one : 1 - x ≤ 1 := by linarith
      exact (one_le_inv₀ hx_pos).2 hden_le_one
    have hlog_nonneg : 0 ≤ Real.log ((1 - x)⁻¹) :=
      Real.log_nonneg hone_le_inv
    have hlog_inv : Real.log ((1 - x)⁻¹) = -Real.log (1 - x) := by
      rw [Real.log_inv]
    have hneg_nonneg : 0 ≤ -Real.log (1 - x) := by
      rw [← hlog_inv]
      exact hlog_nonneg
    simpa [x] using hneg_nonneg
  have hlog_nonneg : 0 ≤ Real.log (M + 1 : ℝ) := by
    exact Real.log_nonneg
      (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le M) : 1 ≤ M + 1))
  have hLg_le : Lg ≤ H + Q := by
    dsimp [Lg, H, Q, sqTail]
    calc
      ((M + 1).primesBelow.sum fun p =>
          -Real.log (1 - (p : ℝ) ^ (-1 : ℝ)))
          ≤ (M + 1).primesBelow.sum fun p =>
              ((p : ℝ) ^ (-1 : ℝ) + 2 * (p : ℝ) ^ (-2 : ℝ)) := by
        refine Finset.sum_le_sum ?_
        intro p hp
        exact
          dirichlet_L_character_endpoint_principal_abs_log_factor_le_harmonic_sq p
            (Nat.prime_of_mem_primesBelow hp)
      _ = ((M + 1).primesBelow.sum fun p => (p : ℝ) ^ (-1 : ℝ)) +
          ((M + 1).primesBelow.sum fun p => 2 * (p : ℝ) ^ (-2 : ℝ)) := by
        rw [Finset.sum_add_distrib]
  have hH_small : H ≤ (c / 2) * Real.log (M + 1 : ℝ) := by
    simpa [H, Real.norm_eq_abs, abs_of_nonneg hH_nonneg, abs_of_nonneg hlog_nonneg]
      using hharm
  have hQ_small : Q ≤ (c / 2) * Real.log (M + 1 : ℝ) := by
    simpa [Q, Real.norm_eq_abs, abs_of_nonneg hQ_nonneg, abs_of_nonneg hlog_nonneg]
      using hsquareM
  have hLg_small : Lg ≤ c * Real.log (M + 1 : ℝ) := by
    linarith
  have hLg_norm : ‖Lg‖ = Lg := by
    simp [Real.norm_eq_abs, abs_of_nonneg hLg_nonneg]
  have hlog_norm : ‖Real.log (M + 1 : ℝ)‖ = Real.log (M + 1 : ℝ) := by
    simp [Real.norm_eq_abs, abs_of_nonneg hlog_nonneg]
  have hgoal : ‖Lg‖ ≤ c * ‖Real.log (M + 1 : ℝ)‖ := by
    rw [hLg_norm, hlog_norm]
    exact hLg_small
  simpa [Lg] using hgoal

/-- The logarithmic-prefix `o(log M)` bound obtained from the
Chebyshev/Abel reciprocal-prime estimates implies the sublinear principal
absolute endpoint-prefix estimate. -/
lemma dirichlet_L_character_endpoint_principal_abs_prefix_isLittleO :
    (fun M : ℕ => (M + 1).primesBelow.prod fun p =>
        (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹) =o[Filter.atTop]
      (fun M : ℕ => (M + 1 : ℝ)) := by
  classical
  have hlogLittle :=
    dirichlet_L_character_endpoint_principal_abs_prefix_log_isLittleO_log
  have harg :
      Filter.Tendsto (fun M : ℕ => (M + 1 : ℝ)) Filter.atTop Filter.atTop := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hlog_small :=
    (Asymptotics.isLittleO_iff.mp hlogLittle) hhalf_pos
  have hsqrt_atTop :
      Filter.Tendsto (fun M : ℕ => Real.sqrt (M + 1 : ℝ))
        Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp harg
  have hsqrt_large :
      ∀ᶠ M : ℕ in Filter.atTop, 1 ≤ c * Real.sqrt (M + 1 : ℝ) :=
    (Filter.Tendsto.const_mul_atTop hc hsqrt_atTop).eventually_ge_atTop 1
  filter_upwards [hlog_small, hsqrt_large] with M hlog_smallM hsqrt_largeM
  let P : ℝ := (M + 1).primesBelow.prod fun p =>
    (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹
  let S : ℝ := (M + 1).primesBelow.sum fun p =>
    -Real.log (1 - (p : ℝ) ^ (-1 : ℝ))
  let N : ℝ := M + 1
  have hP_nonneg : 0 ≤ P := by
    exact Finset.prod_nonneg fun p hp =>
      le_of_lt <|
        dirichlet_L_character_endpoint_principal_abs_eulerFactor_pos p
          (Nat.prime_of_mem_primesBelow hp)
  have hP_pos : 0 < P := by
    exact Finset.prod_pos fun p hp =>
      dirichlet_L_character_endpoint_principal_abs_eulerFactor_pos p
        (Nat.prime_of_mem_primesBelow hp)
  have hN_pos : 0 < N := by
    dsimp [N]
    positivity
  have hlogN_nonneg : 0 ≤ Real.log N := by
    dsimp [N]
    exact Real.log_nonneg
      (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le M) : 1 ≤ M + 1))
  have hS_small_norm :
      ‖S‖ ≤ (1 / 2 : ℝ) * ‖Real.log N‖ := by
    simpa [S, N] using hlog_smallM
  have hS_le : S ≤ (1 / 2 : ℝ) * Real.log N := by
    have hS_le_norm : S ≤ ‖S‖ := by
      simpa [Real.norm_eq_abs] using le_abs_self S
    calc
      S ≤ ‖S‖ := hS_le_norm
      _ ≤ (1 / 2 : ℝ) * ‖Real.log N‖ := hS_small_norm
      _ = (1 / 2 : ℝ) * Real.log N := by
        simp [Real.norm_eq_abs, abs_of_nonneg hlogN_nonneg]
  have hlogP_eq : Real.log P = S := by
    simpa [P, S] using
      dirichlet_L_character_endpoint_principal_abs_prefix_log_eq_sum M
  have hP_le_sqrt : P ≤ Real.sqrt N := by
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    have hlog_sqrt : Real.log (Real.sqrt N) = (1 / 2 : ℝ) * Real.log N := by
      rw [Real.log_sqrt (le_of_lt hN_pos)]
      ring
    have hlogP_le_sqrt : Real.log P ≤ Real.log (Real.sqrt N) := by
      rw [hlogP_eq, hlog_sqrt]
      exact hS_le
    exact (Real.log_le_log_iff hP_pos hsqrt_pos).mp hlogP_le_sqrt
  have hsqrt_le_cN : Real.sqrt N ≤ c * N := by
    calc
      Real.sqrt N = 1 * Real.sqrt N := by ring
      _ ≤ (c * Real.sqrt N) * Real.sqrt N := by
        exact mul_le_mul_of_nonneg_right hsqrt_largeM (Real.sqrt_nonneg N)
      _ = c * N := by
        have hsq : Real.sqrt N * Real.sqrt N = N := by
          rw [← pow_two, Real.sq_sqrt (le_of_lt hN_pos)]
        calc
          (c * Real.sqrt N) * Real.sqrt N = c * (Real.sqrt N * Real.sqrt N) := by
            ring
          _ = c * N := by rw [hsq]
  have hP_norm : ‖P‖ = P := by
    simp [Real.norm_eq_abs, abs_of_nonneg hP_nonneg]
  have hcalc :
      ‖P‖ ≤ c * ‖(M + 1 : ℝ)‖ := by
    calc
      ‖P‖ = P := hP_norm
      _ ≤ Real.sqrt N := hP_le_sqrt
      _ ≤ c * N := hsqrt_le_cN
      _ = c * ‖(M + 1 : ℝ)‖ := by
        simp [N, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (M + 1 : ℝ))]
  simpa [P] using hcalc

/-- A direct Chebyshev/Abel route to the principal endpoint-prefix estimate:
it is enough to show that the principal absolute Euler prefix is `o(M)`.  This
is the exact analytic shape needed to bypass the reciprocal-prime Mertens
source in the quadratic-remainder branch. -/
lemma dirichlet_L_character_endpoint_principal_abs_prefix_mul_two_div_nat_succ_tendsto_zero_of_isLittleO
    (hprefix :
      (fun M : ℕ => (M + 1).primesBelow.prod fun p =>
          (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹) =o[Filter.atTop]
        (fun M : ℕ => (M + 1 : ℝ))) :
    ∀ ε : ℝ, ε > 0 → ∃ M₀ : ℕ,
      ∀ M : ℕ, M ≥ M₀ →
        (((M + 1).primesBelow.prod fun p =>
          (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹) + 1) *
        (2 / (M + 1 : ℝ)) < ε := by
  intro ε hε
  have hprefix_bound :
      ∀ᶠ M : ℕ in Filter.atTop,
        ‖((M + 1).primesBelow.prod fun p =>
          (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹)‖ ≤
          (ε / 4) * ‖(M + 1 : ℝ)‖ :=
    hprefix.def (by positivity)
  have hden_tendsto :
      Filter.Tendsto (fun M : ℕ => 2 / (M + 1 : ℝ)) Filter.atTop (nhds 0) := by
    have harg :
        Filter.Tendsto (fun M : ℕ => (M + 1 : ℝ)) Filter.atTop Filter.atTop := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hinv :
        Filter.Tendsto (fun M : ℕ => ((M + 1 : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp harg
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul hinv
  have hden_small :
      ∀ᶠ M : ℕ in Filter.atTop, 2 / (M + 1 : ℝ) < ε / 2 :=
    (tendsto_order.1 hden_tendsto).2 (ε / 2) (by positivity)
  rw [Filter.eventually_atTop] at hprefix_bound hden_small
  rcases hprefix_bound with ⟨M₁, hM₁⟩
  rcases hden_small with ⟨M₂, hM₂⟩
  refine ⟨max M₁ M₂, ?_⟩
  intro M hM
  have hM₁_le : M₁ ≤ M := le_trans (le_max_left M₁ M₂) hM
  have hM₂_le : M₂ ≤ M := le_trans (le_max_right M₁ M₂) hM
  let P : ℝ := (M + 1).primesBelow.prod fun p =>
    (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹
  have hP_nonneg : 0 ≤ P := by
    exact Finset.prod_nonneg fun p hp =>
      le_of_lt <|
        dirichlet_L_character_endpoint_principal_abs_eulerFactor_pos p
          (Nat.prime_of_mem_primesBelow hp)
  have hden_pos : 0 < (M + 1 : ℝ) := by positivity
  have htwo_div_nonneg : 0 ≤ 2 / (M + 1 : ℝ) := by positivity
  have hP_bound : P ≤ (ε / 4) * (M + 1 : ℝ) := by
    have h := hM₁ M hM₁_le
    change ‖P‖ ≤ (ε / 4) * ‖(M + 1 : ℝ)‖ at h
    have hP_le_norm : P ≤ ‖P‖ := by
      simpa [Real.norm_eq_abs] using le_abs_self P
    have hden_norm : ‖(M + 1 : ℝ)‖ = (M + 1 : ℝ) := by
      simp [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (M + 1 : ℝ))]
    exact le_trans hP_le_norm (by simpa [hden_norm] using h)
  have hP_scaled : P * (2 / (M + 1 : ℝ)) ≤ ε / 2 := by
    calc
      P * (2 / (M + 1 : ℝ)) ≤
          ((ε / 4) * (M + 1 : ℝ)) * (2 / (M + 1 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hP_bound htwo_div_nonneg
      _ = ε / 2 := by
        field_simp [ne_of_gt hden_pos]
        ring
  calc
    (P + 1) * (2 / (M + 1 : ℝ)) =
        P * (2 / (M + 1 : ℝ)) + 2 / (M + 1 : ℝ) := by ring
    _ < ε := by
      linarith [hP_scaled, hM₂ M hM₂_le]

/-- Principal absolute endpoint-prefix growth for the quadratic
logarithm-remainder part of the endpoint Abel passage.  This now follows from
the Chebyshev/Abel `o(M)` prefix estimate. -/
theorem dirichlet_L_character_endpoint_principal_abs_prefix_mul_two_div_nat_succ_tendsto_zero :
    ∀ ε : ℝ, ε > 0 → ∃ M₀ : ℕ,
      ∀ M : ℕ, M ≥ M₀ →
        (((M + 1).primesBelow.prod fun p =>
          (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹) + 1) *
        (2 / (M + 1 : ℝ)) < ε := by
  exact
    dirichlet_L_character_endpoint_principal_abs_prefix_mul_two_div_nat_succ_tendsto_zero_of_isLittleO
      dirichlet_L_character_endpoint_principal_abs_prefix_isLittleO

/-- Narrow endpoint-prefix growth theorem for the quadratic
logarithm-remainder part of the endpoint Abel passage.  The character-dependent
prefix is formally reduced to the principal absolute prefix. -/
theorem dirichlet_L_character_endpoint_prefix_mul_two_div_nat_succ_tendsto_zero
    {m : ℕ} (χ : DirichletCharacter ℂ m) :
    ∀ ε : ℝ, ε > 0 → ∃ M₀ : ℕ,
      ∀ M : ℕ, M ≥ M₀ →
        (‖((M + 1).primesBelow.prod fun p =>
          (1 - χ p * (p : ℂ) ^ (-((1 : ℕ) : ℂ)))⁻¹)‖ + 1) *
        (2 / (M + 1 : ℝ)) < ε := by
  intro ε hε
  rcases
      dirichlet_L_character_endpoint_principal_abs_prefix_mul_two_div_nat_succ_tendsto_zero
        ε hε with
    ⟨M₀, hM₀⟩
  refine ⟨M₀, ?_⟩
  intro M hM
  have hprefix :=
    dirichlet_L_character_endpoint_prefix_norm_le_principal_abs_prefix χ M
  have hsum :
      ‖((M + 1).primesBelow.prod fun p =>
        (1 - χ p * (p : ℂ) ^ (-((1 : ℕ) : ℂ)))⁻¹)‖ + 1 ≤
        ((M + 1).primesBelow.prod fun p =>
          (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹) + 1 := by
    linarith
  have htail_nonneg : 0 ≤ 2 / (M + 1 : ℝ) := by positivity
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsum htail_nonneg) (hM₀ M hM)

/-- The previous prefix-scaled canonical natural-tail source is formal from
the narrower endpoint-prefix growth source and the explicit complementary
natural `n^{-2}` tail bound. -/
theorem dirichlet_L_character_endpoint_prefix_scaled_nat_inv_sq_tail
    {m : ℕ} (χ : DirichletCharacter ℂ m) :
    ∀ ε : ℝ, ε > 0 → ∃ M₀ : ℕ,
      ∀ M : ℕ, M ≥ M₀ →
        (‖((M + 1).primesBelow.prod fun p =>
          (1 - χ p * (p : ℂ) ^ (-((1 : ℕ) : ℂ)))⁻¹)‖ + 1) *
        (∑' n : {n : ℕ // n ∉ Finset.range (M + 1)}, (n.1 : ℝ) ^ (-2 : ℝ)) < ε :=
  dirichlet_L_character_endpoint_prefix_scaled_nat_inv_sq_tail_of_prefix_growth χ
    (dirichlet_L_character_endpoint_prefix_mul_two_div_nat_succ_tendsto_zero χ)

/-- Prefix-scaled scalar `p^{-2}` tail estimate for finite prime cutoffs,
derived from the narrower canonical natural-complement-tail source. -/
theorem dirichlet_L_character_endpoint_prefix_scaled_prime_inv_sq_tail
    {m : ℕ} (χ : DirichletCharacter ℂ m) :
    ∀ ε : ℝ, ε > 0 → ∃ M₀ : ℕ,
      ∀ M : ℕ, M ≥ M₀ →
        ∀ K : ℕ, K ≥ M →
        (‖((M + 1).primesBelow.prod fun p =>
          (1 - χ p * (p : ℂ) ^ (-((1 : ℕ) : ℂ)))⁻¹)‖ + 1) *
        (((K + 1).primesBelow \ (M + 1).primesBelow).sum fun p =>
          (p : ℝ) ^ (-2 : ℝ)) < ε :=
  dirichlet_L_character_endpoint_prefix_scaled_prime_inv_sq_tail_of_prefix_growth χ
    (dirichlet_L_character_endpoint_prefix_mul_two_div_nat_succ_tendsto_zero χ)

/-- The previous scalar `p^{-2}` tail interface is formal cutoff
bookkeeping from the prefix-scaled tail estimate. -/
theorem dirichlet_L_character_endpoint_prime_inv_sq_tail
    {m : ℕ} (χ : DirichletCharacter ℂ m) :
    ∀ ε : ℝ, ε > 0 → ∃ M₀ : ℕ,
      ∀ M : ℕ, M ≥ M₀ →
        ∀ K : ℕ, K ≥ M →
        (((K + 1).primesBelow \ (M + 1).primesBelow).sum fun p =>
          (p : ℝ) ^ (-2 : ℝ)) <
          (min 1
            ((ε /
              (‖((M + 1).primesBelow.prod fun p =>
                (1 - χ p * (p : ℂ) ^ (-((1 : ℕ) : ℂ)))⁻¹)‖ + 1)) / 2)) / 2 :=
  dirichlet_L_character_endpoint_prime_inv_sq_tail_of_prefix_growth χ
    (dirichlet_L_character_endpoint_prefix_mul_two_div_nat_succ_tendsto_zero χ)

/-- Quadratic-remainder endpoint source, now reduced to the scalar `p^{-2}`
prime-tail estimate by the endpoint-region logarithm-remainder
majorant.  Near `s = 1+`, after subtracting the first-order term from each
finite logarithmic Euler factor, the remaining finite tail is locally uniformly
small. -/
theorem dirichlet_L_character_endpoint_halfplane_eulerLog_quadratic_tail
    {m : ℕ} (χ : DirichletCharacter ℂ m) :
    ∀ ε : ℝ, ε > 0 → ∃ M₀ : ℕ,
      ∀ M : ℕ, M ≥ M₀ →
        ∀ᶠ (x : ℝ) in nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ)),
        ∀ K : ℕ, K ≥ M →
        dist
          (((K + 1).primesBelow \ (M + 1).primesBelow).sum fun p =>
            -Complex.log (1 - χ p * (p : ℂ) ^ (-(x : ℂ))) -
              χ p * (p : ℂ) ^ (-(x : ℂ)))
          0 <
          (min 1
            ((ε /
              (‖((M + 1).primesBelow.prod fun p =>
                (1 - χ p * (p : ℂ) ^ (-((1 : ℕ) : ℂ)))⁻¹)‖ + 1)) / 2)) / 2 :=
  dirichlet_L_character_endpoint_halfplane_eulerLog_quadratic_tail_of_prefix_growth χ
    (dirichlet_L_character_endpoint_prefix_mul_two_div_nat_succ_tendsto_zero χ)

/-! ## First adelic bridge interface -/

end PositiveDefiniteIntegralLattice

end
