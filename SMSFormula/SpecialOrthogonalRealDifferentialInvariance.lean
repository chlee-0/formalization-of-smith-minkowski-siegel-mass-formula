import SMSFormula.SpecialOrthogonalRealChartIndependence

/-!
# Left invariance of the real differential measure

This module proves that changing the center of a full real chart transports
its differential measure by the corresponding left translation. It then uses
the countable-atlas uniqueness theorem to prove left invariance of the glued
measure.
-/

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Operator ContDiff ENNReal

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

local instance realInvarianceGroupMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :=
  borel _

local instance realInvarianceGroupBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :=
  ⟨rfl⟩

local instance realInvarianceModelMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℝ))).toSubmodule :=
  borel _

local instance realInvarianceModelBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℝ))).toSubmodule :=
  ⟨rfl⟩

/-- The exact target-coordinate identification between two centered charts.
It is the identity on the underlying skew-adjoint coordinate matrix. -/
def specialFormPreservingSmoothRealChartTargetCenterHomeomorph
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (g h : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :
    (specialFormPreservingSmoothRealChart F hF hdet g).target ≃ₜ
      (specialFormPreservingSmoothRealChart F hF hdet h).target :=
  (specialFormPreservingSmoothRealChartTargetHomeomorph F hF hdet g).trans
    (specialFormPreservingSmoothRealChartTargetHomeomorph F hF hdet h).symm

@[simp]
theorem coe_specialFormPreservingSmoothRealChartTargetCenterHomeomorph_apply
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (g h : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ)))
    (y : (specialFormPreservingSmoothRealChart F hF hdet g).target) :
    ((specialFormPreservingSmoothRealChartTargetCenterHomeomorph
      F hF hdet g h y).1 :
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ ℝ))).toSubmodule) = y.1 := by
  let Tg :=
    specialFormPreservingSmoothRealChartTargetHomeomorph F hF hdet g
  let Th :=
    specialFormPreservingSmoothRealChartTargetHomeomorph F hF hdet h
  change ((Th.symm (Tg y)).1 :
    (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℝ))).toSubmodule) = y.1
  calc
    ((Th.symm (Tg y)).1 :
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ ℝ))).toSubmodule) =
        (Th (Th.symm (Tg y))).1 := by
      symm
      exact coe_specialFormPreservingSmoothRealChartTargetHomeomorph_apply
        F hF hdet h (Th.symm (Tg y))
    _ = (Tg y).1 := congrArg Subtype.val (Th.apply_symm_apply (Tg y))
    _ = y.1 :=
      coe_specialFormPreservingSmoothRealChartTargetHomeomorph_apply
        F hF hdet g y

/-- The invariant differential density is unchanged by the identity
identification of two centered target-coordinate subtypes. -/
theorem specialFormPreservingSmoothRealChartCoordinateDensityENNReal_center
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (g h : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ)))
    (y : (specialFormPreservingSmoothRealChart F hF hdet g).target) :
    specialFormPreservingSmoothRealChartCoordinateDensityENNReal F hF hdet h
        (specialFormPreservingSmoothRealChartTargetCenterHomeomorph
          F hF hdet g h y) =
      specialFormPreservingSmoothRealChartCoordinateDensityENNReal
        F hF hdet g y := by
  let e :=
    specialFormPreservingSmoothRealChartTargetCenterHomeomorph
      F hF hdet g h
  let D :=
    specialFormPreservingSmoothRealDiagonalPartialJacobian F hF hdet
  calc
    specialFormPreservingSmoothRealChartCoordinateDensityENNReal
        F hF hdet h (e y) =
        ENNReal.ofReal (D (e y).1) :=
      congrArg ENNReal.ofReal
        (specialFormPreservingSmoothRealChartCoordinateDensity_eq_diagonalPartialJacobian
          F hF hdet h (e y))
    _ = ENNReal.ofReal (D y.1) := by
      exact congrArg (fun z => ENNReal.ofReal (D z))
        (coe_specialFormPreservingSmoothRealChartTargetCenterHomeomorph_apply
          F hF hdet g h y)
    _ = specialFormPreservingSmoothRealChartCoordinateDensityENNReal
        F hF hdet g y :=
      congrArg ENNReal.ofReal
        (specialFormPreservingSmoothRealChartCoordinateDensity_eq_diagonalPartialJacobian
          F hF hdet g y).symm

/-- The identity target-coordinate identification transports the restricted
additive coordinate measure between any two centered target subtypes. -/
theorem map_specialFormPreservingSmoothRealChartTargetCoordinateMeasure_center
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (g h : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :
    Measure.map
        (specialFormPreservingSmoothRealChartTargetCenterHomeomorph
          F hF hdet g h)
        (Measure.comap Subtype.val
          (Matrix.skewAdjointRealCoordinateDetMeasure F 0)) =
      Measure.comap Subtype.val
        (Matrix.skewAdjointRealCoordinateDetMeasure F 0) := by
  let e :=
    specialFormPreservingSmoothRealChartTargetCenterHomeomorph
      F hF hdet g h
  let iG :
      (specialFormPreservingSmoothRealChart F hF hdet g).target →
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ ℝ))).toSubmodule :=
    Subtype.val
  let iH :
      (specialFormPreservingSmoothRealChart F hF hdet h).target →
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ ℝ))).toSubmodule :=
    Subtype.val
  let X := (skewAdjointMatricesLieSubalgebra
    (F.map (algebraMap ℚ ℝ))).toSubmodule
  simpa only [show ((MeasurableEquiv.refl X : X ≃ᵐ X) : X → X) = id from rfl,
    Measure.map_id] using
    map_comap_eq_comap_map_of_measurableEquiv e.toMeasurableEquiv
      (MeasurableEquiv.refl X) (i := iG) (j := iH)
      (MeasurableEmbedding.subtype_coe
        (specialFormPreservingSmoothRealChart F hF hdet g).open_target.measurableSet)
      (MeasurableEmbedding.subtype_coe
        (specialFormPreservingSmoothRealChart F hF hdet h).open_target.measurableSet)
      (fun y =>
        (coe_specialFormPreservingSmoothRealChartTargetCenterHomeomorph_apply
          F hF hdet g h y).symm)
      (Matrix.skewAdjointRealCoordinateDetMeasure F 0)

/-- The identity target-coordinate identification transports the differential
density measure between any two centered target subtypes. -/
theorem map_specialFormPreservingSmoothRealChartTargetDensityMeasure_center
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (g h : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :
    Measure.map
        (specialFormPreservingSmoothRealChartTargetCenterHomeomorph
          F hF hdet g h)
        (specialFormPreservingSmoothRealChartTargetDensityMeasure
          F hF hdet g) =
      specialFormPreservingSmoothRealChartTargetDensityMeasure
        F hF hdet h := by
  let e :=
    specialFormPreservingSmoothRealChartTargetCenterHomeomorph
      F hF hdet g h
  let μG :=
    Measure.comap
      (Subtype.val :
        (specialFormPreservingSmoothRealChart F hF hdet g).target →
          (skewAdjointMatricesLieSubalgebra
            (F.map (algebraMap ℚ ℝ))).toSubmodule)
      (Matrix.skewAdjointRealCoordinateDetMeasure F 0)
  let μH :=
    Measure.comap
      (Subtype.val :
        (specialFormPreservingSmoothRealChart F hF hdet h).target →
          (skewAdjointMatricesLieSubalgebra
            (F.map (algebraMap ℚ ℝ))).toSubmodule)
      (Matrix.skewAdjointRealCoordinateDetMeasure F 0)
  let JG :=
    specialFormPreservingSmoothRealChartCoordinateDensityENNReal
      F hF hdet g
  let JH :=
    specialFormPreservingSmoothRealChartCoordinateDensityENNReal
      F hF hdet h
  change Measure.map e (μG.withDensity JG) = μH.withDensity JH
  have hJ : JG = JH ∘ e :=
    funext fun y =>
      (specialFormPreservingSmoothRealChartCoordinateDensityENNReal_center
        F hF hdet g h y).symm
  rw [hJ, map_withDensity_comp_of_measurable e μG JH e.continuous.measurable
    (measurable_specialFormPreservingSmoothRealChartCoordinateDensityENNReal F hF hdet h),
    show Measure.map e μG = μH from
      map_specialFormPreservingSmoothRealChartTargetCoordinateMeasure_center F hF hdet g h]

/-- Changing chart centers commutes pointwise with the target
coordinates. It is stated pointwise to avoid dependent function equality. -/
theorem specialFormPreservingSmoothRealChartSourceHomeomorph_target
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (g h : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ)))
    (x : (specialFormPreservingSmoothRealChart F hF hdet g).source) :
    (specialFormPreservingSmoothRealChart F hF hdet h).toHomeomorphSourceTarget
        (specialFormPreservingSmoothRealChartSourceHomeomorph
          F hF hdet g h x) =
      specialFormPreservingSmoothRealChartTargetCenterHomeomorph
        F hF hdet g h
        ((specialFormPreservingSmoothRealChart
          F hF hdet g).toHomeomorphSourceTarget x) := by
  let Th :=
    specialFormPreservingSmoothRealChartTargetHomeomorph F hF hdet h
  apply Th.injective
  simp [specialFormPreservingSmoothRealChartTargetCenterHomeomorph,
    specialFormPreservingSmoothRealChartSourceHomeomorph,
    specialFormPreservingSmoothRealLeftMulChartSourceHomeomorph,
    specialFormPreservingSmoothRealChartSourceTargetHomeomorph,
    Th]

/-- The same center-change square, solved pointwise for the inverse native
chart coordinate. -/
theorem specialFormPreservingSmoothRealChartSourceHomeomorph_symm_target
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (g h : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ)))
    (y : (specialFormPreservingSmoothRealChart F hF hdet g).target) :
    specialFormPreservingSmoothRealChartSourceHomeomorph
        F hF hdet g h
        ((specialFormPreservingSmoothRealChart
          F hF hdet g).toHomeomorphSourceTarget.symm y) =
      (specialFormPreservingSmoothRealChart
        F hF hdet h).toHomeomorphSourceTarget.symm
        (specialFormPreservingSmoothRealChartTargetCenterHomeomorph
          F hF hdet g h y) := by
  let A :=
    (specialFormPreservingSmoothRealChart
      F hF hdet g).toHomeomorphSourceTarget
  let B :=
    (specialFormPreservingSmoothRealChart
      F hF hdet h).toHomeomorphSourceTarget
  let E :=
    specialFormPreservingSmoothRealChartSourceHomeomorph
      F hF hdet g h
  let e :=
    specialFormPreservingSmoothRealChartTargetCenterHomeomorph
      F hF hdet g h
  apply B.injective
  change B (E (A.symm y)) = B (B.symm (e y))
  rw [B.apply_symm_apply]
  have hy :=
    specialFormPreservingSmoothRealChartSourceHomeomorph_target
      F hF hdet g h (A.symm y)
  change B (E (A.symm y)) = e (A (A.symm y)) at hy
  rwa [A.apply_symm_apply] at hy

private theorem map_map_of_commutes
    {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    (L : β ≃ᵐ δ) (i : α → β) (E : α ≃ᵐ γ) (j : γ → δ)
    (hi : Measurable i) (hj : Measurable j)
    (μ : Measure α) (ν : Measure γ)
    (hcomm : ∀ x, L (i x) = j (E x))
    (hmap : Measure.map E μ = ν) :
    Measure.map L (Measure.map i μ) = Measure.map j ν := by
  calc
    Measure.map L (Measure.map i μ) =
        Measure.map (L ∘ i) μ := by
      rw [Measure.map_map L.measurable hi]
    _ = Measure.map (j ∘ E) μ := by
      apply Measure.map_congr
      filter_upwards [] with x
      exact hcomm x
    _ = Measure.map j (Measure.map E μ) := by
      symm
      rw [Measure.map_map hj E.measurable]
    _ = Measure.map j ν := congrArg (Measure.map j) hmap

/-- The full source-coordinate center change transports the differential
measure. Its underlying map is left multiplication by `h * g⁻¹`. -/
theorem map_specialFormPreservingSmoothRealChartSourceDensityMeasure_center
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (g h : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :
    Measure.map
        (specialFormPreservingSmoothRealChartSourceHomeomorph
          F hF hdet g h)
        (specialFormPreservingSmoothRealChartSourceDensityMeasure
          F hF hdet g) =
      specialFormPreservingSmoothRealChartSourceDensityMeasure
        F hF hdet h := by
  rw [specialFormPreservingSmoothRealChartSourceDensityMeasure,
    specialFormPreservingSmoothRealChartSourceDensityMeasure]
  let A :=
    (specialFormPreservingSmoothRealChart
      F hF hdet g).toHomeomorphSourceTarget.toMeasurableEquiv
  let B :=
    (specialFormPreservingSmoothRealChart
      F hF hdet h).toHomeomorphSourceTarget.toMeasurableEquiv
  exact map_map_of_commutes
    (specialFormPreservingSmoothRealChartSourceHomeomorph F hF hdet g h).toMeasurableEquiv
    A.symm
    (specialFormPreservingSmoothRealChartTargetCenterHomeomorph F hF hdet g h).toMeasurableEquiv
    B.symm A.symm.measurable B.symm.measurable
    (specialFormPreservingSmoothRealChartTargetDensityMeasure F hF hdet g)
    (specialFormPreservingSmoothRealChartTargetDensityMeasure F hF hdet h)
    (specialFormPreservingSmoothRealChartSourceHomeomorph_symm_target F hF hdet g h)
    (map_specialFormPreservingSmoothRealChartTargetDensityMeasure_center F hF hdet g h)

/-- On an exact chart source, the center change from `g` to `a * g` is
pointwise left multiplication by `a`. -/
theorem mul_left_eq_specialFormPreservingSmoothRealChartSourceHomeomorph
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (a g : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ)))
    (x : (specialFormPreservingSmoothRealChart F hF hdet g).source) :
    (Homeomorph.mulLeft a) x.1 =
      (specialFormPreservingSmoothRealChartSourceHomeomorph
        F hF hdet g (a * g) x).1 := by
  rw [coe_specialFormPreservingSmoothRealChartSourceHomeomorph_apply]
  simp [mul_assoc]

/-- Left multiplication transports one ambient centered chart measure to the
chart measure centered at the translated center. -/
theorem map_specialFormPreservingSmoothRealChartAmbientDensityMeasure_mul_left
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (a g : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :
    Measure.map (Homeomorph.mulLeft a)
        (specialFormPreservingSmoothRealChartAmbientDensityMeasure
          F hF hdet g) =
      specialFormPreservingSmoothRealChartAmbientDensityMeasure
        F hF hdet (a * g) := by
  rw [specialFormPreservingSmoothRealChartAmbientDensityMeasure,
    specialFormPreservingSmoothRealChartAmbientDensityMeasure]
  exact map_map_of_commutes
    (Homeomorph.mulLeft a).toMeasurableEquiv
    (Subtype.val :
      (specialFormPreservingSmoothRealChart F hF hdet g).source →
        specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ)))
    (specialFormPreservingSmoothRealChartSourceHomeomorph
      F hF hdet g (a * g)).toMeasurableEquiv
    (Subtype.val :
      (specialFormPreservingSmoothRealChart
        F hF hdet (a * g)).source →
          specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ)))
    continuous_subtype_val.measurable
    continuous_subtype_val.measurable
    (specialFormPreservingSmoothRealChartSourceDensityMeasure
      F hF hdet g)
    (specialFormPreservingSmoothRealChartSourceDensityMeasure
      F hF hdet (a * g))
    (mul_left_eq_specialFormPreservingSmoothRealChartSourceHomeomorph
      F hF hdet a g)
    (map_specialFormPreservingSmoothRealChartSourceDensityMeasure_center
      F hF hdet g (a * g))

/-- The inverse image of the chart centered at `a * g` under left
multiplication by `a` is exactly the chart centered at `g`. -/
theorem preimage_mul_left_specialFormPreservingSmoothRealChart_source
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (a g : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :
    (Homeomorph.mulLeft a) ⁻¹'
        (specialFormPreservingSmoothRealChart
          F hF hdet (a * g)).source =
      (specialFormPreservingSmoothRealChart F hF hdet g).source := by
  ext x
  constructor
  · intro hx
    let y :
        (specialFormPreservingSmoothRealChart
          F hF hdet (a * g)).source :=
      ⟨(Homeomorph.mulLeft a) x, hx⟩
    let z :=
      specialFormPreservingSmoothRealChartSourceHomeomorph
        F hF hdet (a * g) g y
    have hz : z.1 = x := by
      rw [coe_specialFormPreservingSmoothRealChartSourceHomeomorph_apply]
      change (g * (a * g)⁻¹) * (a * x) = x
      simp
    exact hz ▸ z.2
  · intro hx
    let y :
        (specialFormPreservingSmoothRealChart F hF hdet g).source :=
      ⟨x, hx⟩
    let z :=
      specialFormPreservingSmoothRealChartSourceHomeomorph
        F hF hdet g (a * g) y
    have hz : (Homeomorph.mulLeft a) x = z.1 :=
      mul_left_eq_specialFormPreservingSmoothRealChartSourceHomeomorph
        F hF hdet a g y
    change (Homeomorph.mulLeft a) x ∈
      (specialFormPreservingSmoothRealChart F hF hdet (a * g)).source
    rw [hz]
    exact z.2

/-- The preimage formula expressed with an arbitrary target center. -/
theorem preimage_mul_left_specialFormPreservingSmoothRealChart_source'
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (a h : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :
    (Homeomorph.mulLeft a) ⁻¹'
        (specialFormPreservingSmoothRealChart F hF hdet h).source =
      (specialFormPreservingSmoothRealChart
        F hF hdet (a⁻¹ * h)).source := by
  simpa using
    preimage_mul_left_specialFormPreservingSmoothRealChart_source
      F hF hdet a (a⁻¹ * h)

/-- Every centered-chart restriction of the left-translated global measure is
the local differential measure for that center. -/
theorem restrict_map_specialFormPreservingSmoothRealDifferentialMeasure_mul_left
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (a h : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :
    (Measure.map (Homeomorph.mulLeft a)
      (specialFormPreservingSmoothRealDifferentialMeasure F hF hdet)).restrict
        (specialFormPreservingSmoothRealChart F hF hdet h).source =
      specialFormPreservingSmoothRealChartAmbientDensityMeasure
        F hF hdet h := by
  let L := Homeomorph.mulLeft a
  let g := a⁻¹ * h
  let U :=
    (specialFormPreservingSmoothRealChart F hF hdet h).source
  let V :=
    (specialFormPreservingSmoothRealChart F hF hdet g).source
  let μ :=
    specialFormPreservingSmoothRealDifferentialMeasure F hF hdet
  let ν :=
    specialFormPreservingSmoothRealChartAmbientDensityMeasure F hF hdet g
  change (Measure.map L μ).restrict U =
    specialFormPreservingSmoothRealChartAmbientDensityMeasure F hF hdet h
  calc
    (Measure.map L μ).restrict U =
        Measure.map L (μ.restrict (L ⁻¹' U)) := by
      exact Measure.restrict_map L.continuous.measurable
        (specialFormPreservingSmoothRealChart
          F hF hdet h).open_source.measurableSet
    _ = Measure.map L (μ.restrict V) := by
      rw [show L ⁻¹' U = V from
        preimage_mul_left_specialFormPreservingSmoothRealChart_source'
          F hF hdet a h]
    _ = Measure.map L ν := by
      rw [show μ.restrict V = ν from
        restrict_specialFormPreservingSmoothRealDifferentialMeasure_source
          F hF hdet g]
    _ = specialFormPreservingSmoothRealChartAmbientDensityMeasure
        F hF hdet (a * g) :=
      map_specialFormPreservingSmoothRealChartAmbientDensityMeasure_mul_left
        F hF hdet a g
    _ = specialFormPreservingSmoothRealChartAmbientDensityMeasure
        F hF hdet h := by
      congr 1
      simp [g]

/-- The explicitly glued real differential measure is invariant under every
left translation of the real special-orthogonal group. -/
theorem map_specialFormPreservingSmoothRealDifferentialMeasure_mul_left
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (a : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :
    Measure.map (Homeomorph.mulLeft a)
        (specialFormPreservingSmoothRealDifferentialMeasure F hF hdet) =
      specialFormPreservingSmoothRealDifferentialMeasure F hF hdet := by
  apply
    measure_eq_specialFormPreservingSmoothRealDifferentialMeasure_of_selected_restrict
      F hF hdet
  intro m
  exact
    restrict_map_specialFormPreservingSmoothRealDifferentialMeasure_mul_left
      F hF hdet a
        (specialFormPreservingSmoothRealChartCoverCenter F hF hdet m)

/-- The real differential measure supplies the canonical left-invariant
measure instance required for Haar comparison. -/
instance specialFormPreservingSmoothRealDifferentialMeasure_isMulLeftInvariant
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0) :
    Measure.IsMulLeftInvariant
      (specialFormPreservingSmoothRealDifferentialMeasure F hF hdet) where
  map_mul_left_eq_self a := by
    simpa only [Homeomorph.coe_mulLeft] using
      map_specialFormPreservingSmoothRealDifferentialMeasure_mul_left
        F hF hdet a

end PositiveDefiniteIntegralLattice
