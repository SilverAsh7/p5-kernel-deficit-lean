/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonHullRadialSpokeScratch
import MathLab.Geometry.PolygonCrosscutCyclicAdjacencyScratch

/-!
# Radial angular cut pairs on the model square

The unit circle and the sup-norm model square carry the same radial
directions.  This module maps Mathlib's explicit counterclockwise circle
paths to the model square and packages the two complementary path images as
an exact `Schoenflies.IsCutPair`.  The construction is independent of any
polygon or hull-order theorem.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.ModelCurveRadialCutPairScratch

open PolygonHullRadialSpokeScratch
open PolygonCrosscutCyclicAdjacencyScratch

/-- The fixed orientation-preserving coordinate isometry used by the radial
angle definitions elsewhere in the project. -/
def planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Regard a point of the complex unit circle as a real planar unit vector. -/
def circleVector (z : Circle) : E :=
  planeComplex.symm z

/-- Radially carry the Euclidean unit circle to the sup-norm unit square. -/
def circleToModel (z : Circle) : E :=
  squareRadialPoint (circleVector z)

theorem norm_circleVector (z : Circle) : ‖circleVector z‖ = 1 := by
  rw [circleVector, LinearIsometryEquiv.norm_map]
  exact Circle.norm_coe z

theorem circleVector_ne_zero (z : Circle) : circleVector z ≠ 0 := by
  exact norm_ne_zero_iff.mp (by rw [norm_circleVector]; norm_num)

theorem continuous_circleVector : Continuous circleVector := by
  exact planeComplex.symm.continuous.comp continuous_subtype_val

theorem continuous_circleToModel : Continuous circleToModel := by
  have hsupBase : Continuous Schoenflies.Plane.supNorm := by
    exact
      (continuous_abs.comp (Schoenflies.Plane.continuous_coord 0)).max
        (continuous_abs.comp (Schoenflies.Plane.continuous_coord 1))
  have hsup : Continuous (fun z : Circle =>
      Schoenflies.Plane.supNorm (circleVector z)) :=
    hsupBase.comp continuous_circleVector
  have hsup_ne : ∀ z : Circle,
      Schoenflies.Plane.supNorm (circleVector z) ≠ 0 := fun z =>
    ne_of_gt (supNorm_pos_of_ne_zero (circleVector_ne_zero z))
  exact (hsup.inv₀ hsup_ne).smul continuous_circleVector

theorem circleToModel_mem_modelCurve (z : Circle) :
    circleToModel z ∈ Schoenflies.modelCurve := by
  exact squareRadialPoint_mem_modelCurve (circleVector_ne_zero z)

/-- Positive rescaling does not change the radial model-square point. -/
theorem squareRadialPoint_pos_smul (v : E) {c : ℝ} (hc : 0 < c) :
    squareRadialPoint (c • v) = squareRadialPoint v := by
  simp only [squareRadialPoint, Schoenflies.Plane.supNorm_smul,
    abs_of_pos hc, mul_inv_rev, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), mul_one]

/-- The unit-circle direction determined by a nonzero planar vector. -/
def vectorDirection (v : E) (hv : v ≠ 0) : Circle :=
  ⟨planeComplex (NormedSpace.normalize v), by
    exact mem_sphere_zero_iff_norm.mpr (by
      rw [LinearIsometryEquiv.norm_map, NormedSpace.norm_normalize hv])⟩

@[simp] theorem circleVector_vectorDirection (v : E) (hv : v ≠ 0) :
    circleVector (vectorDirection v hv) = NormedSpace.normalize v := by
  simp only [circleVector, vectorDirection, LinearIsometryEquiv.symm_apply_apply]

/-- The model endpoint associated to a vector is exactly the square radial
projection used by the polygonal crosscut construction. -/
theorem circleToModel_vectorDirection (v : E) (hv : v ≠ 0) :
    circleToModel (vectorDirection v hv) = squareRadialPoint v := by
  rw [circleToModel, circleVector_vectorDirection]
  rw [NormedSpace.normalize]
  exact squareRadialPoint_pos_smul v (inv_pos.mpr (norm_pos_iff.mpr hv))

/-- Sup-norm radial projection is injective on the Euclidean unit circle. -/
theorem circleToModel_injective : Function.Injective circleToModel := by
  intro z w hzw
  let a : ℝ := Schoenflies.Plane.supNorm (circleVector z)
  let b : ℝ := Schoenflies.Plane.supNorm (circleVector w)
  have ha : 0 < a := supNorm_pos_of_ne_zero (circleVector_ne_zero z)
  have hb : 0 < b := supNorm_pos_of_ne_zero (circleVector_ne_zero w)
  have hnorm := congrArg norm hzw
  have habInv : a⁻¹ = b⁻¹ := by
    change ‖a⁻¹ • circleVector z‖ =
      ‖b⁻¹ • circleVector w‖ at hnorm
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha), abs_of_pos (inv_pos.mpr hb),
      norm_circleVector, norm_circleVector, mul_one, mul_one] at hnorm
    exact hnorm
  have hab : a = b := inv_injective habInv
  have hvec : circleVector z = circleVector w := by
    have hsameInv : a⁻¹ • circleVector z = a⁻¹ • circleVector w := by
      change a⁻¹ • circleVector z = b⁻¹ • circleVector w at hzw
      simpa only [hab] using hzw
    have hscaled := congrArg (fun v : E => a • v) hsameInv
    simpa only [smul_smul, mul_inv_cancel₀ (ne_of_gt ha), one_smul] using hscaled
  apply Subtype.ext
  apply planeComplex.symm.injective
  exact hvec

/-- Every point of the model square boundary is the radial image of a unique
unit-circle direction. -/
theorem range_circleToModel :
    Set.range circleToModel = Schoenflies.modelCurve := by
  apply Set.Subset.antisymm
  · rintro x ⟨z, rfl⟩
    exact circleToModel_mem_modelCurve z
  · intro x hx
    have hxSup : Schoenflies.Plane.supNorm x = 1 := hx
    have hx0 : x ≠ 0 := by
      intro hzero
      subst x
      norm_num [Schoenflies.Plane.supNorm] at hxSup
    let u : E := NormedSpace.normalize x
    have huNorm : ‖u‖ = 1 := NormedSpace.norm_normalize hx0
    let z : Circle :=
      ⟨planeComplex u, by
        exact mem_sphere_zero_iff_norm.mpr (by
          rw [LinearIsometryEquiv.norm_map, huNorm])⟩
    refine ⟨z, ?_⟩
    have hnormPos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have huSup : Schoenflies.Plane.supNorm u = ‖x‖⁻¹ := by
      simp only [u, NormedSpace.normalize,
        Schoenflies.Plane.supNorm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnormPos), hxSup,
        mul_one]
    change squareRadialPoint (planeComplex.symm (planeComplex u)) = x
    rw [LinearIsometryEquiv.symm_apply_apply]
    change squareRadialPoint u = x
    rw [squareRadialPoint, huSup, inv_inv]
    dsimp only [u, NormedSpace.normalize]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnormPos), one_smul]

/-- The model-square image of the counterclockwise circle path from `z` to
`w`. -/
def modelArc (z w : Circle) : Set E :=
  circleToModel '' Set.range (Circle.path z w)

/-- When the principal arguments do not cross the branch cut, membership in
the closed argument interval places a direction on the corresponding
counterclockwise model arc. -/
theorem circleToModel_mem_modelArc_of_arg_mem {z w u : Circle}
    (hzw : Complex.arg z ≤ Complex.arg w)
    (hu : Complex.arg u ∈ Set.Icc (Complex.arg z) (Complex.arg w)) :
    circleToModel u ∈ modelArc z w := by
  refine ⟨u, ?_, rfl⟩
  rw [Circle.range_path]
  have hangle : Circle.angleDiff z w + Complex.arg z = Complex.arg w := by
    rw [Circle.angleDiff, if_pos hzw]
    ring
  rw [hangle]
  exact ⟨Complex.arg u, hu, Circle.exp_arg u⟩

/-- A branch-cut-free formulation of strict counterclockwise betweenness on
the circle. -/
def CircleStrictlyBetween (z w u : Circle) : Prop :=
  0 < Circle.angleDiff z u ∧
    Circle.angleDiff z u < Circle.angleDiff z w

/-- The usual principal-argument description of circular betweenness agrees
with `Circle.angleDiff`.  This is the explicit order bridge between the
finite increasing-argument enumeration and the model-curve cut pair. -/
theorem circleStrictlyBetween_of_principalArg_cyclic
    {z w u : Circle} (hzw : z ≠ w)
    (hbetween :
      if Complex.arg z < Complex.arg w then
        Complex.arg z < Complex.arg u ∧
          Complex.arg u < Complex.arg w
      else
        Complex.arg z < Complex.arg u ∨
          Complex.arg u < Complex.arg w) :
    CircleStrictlyBetween z w u := by
  have hargNe : Complex.arg z ≠ Complex.arg w := by
    intro h
    exact hzw (Circle.injective_arg h)
  change 0 < Circle.angleDiff z u ∧
    Circle.angleDiff z u < Circle.angleDiff z w
  by_cases hnonwrap : Complex.arg z < Complex.arg w
  · rw [if_pos hnonwrap] at hbetween
    have hzu : Circle.angleDiff z u =
        Complex.arg u - Complex.arg z := by
      rw [Circle.angleDiff, if_pos (le_of_lt hbetween.1)]
    have hzwAngle : Circle.angleDiff z w =
        Complex.arg w - Complex.arg z := by
      rw [Circle.angleDiff, if_pos (le_of_lt hnonwrap)]
    rw [hzu, hzwAngle]
    constructor <;> linarith
  · rw [if_neg hnonwrap] at hbetween
    have hwrap : Complex.arg w < Complex.arg z :=
      lt_of_le_of_ne (le_of_not_gt hnonwrap) hargNe.symm
    have hzwAngle : Circle.angleDiff z w =
        2 * Real.pi + Complex.arg w - Complex.arg z := by
      rw [Circle.angleDiff, if_neg (not_le.mpr hwrap)]
    rw [hzwAngle]
    rcases hbetween with htail | hhead
    · have hzu : Circle.angleDiff z u =
          Complex.arg u - Complex.arg z := by
        rw [Circle.angleDiff, if_pos (le_of_lt htail)]
      rw [hzu]
      constructor
      · linarith

      · have huPi := Complex.arg_le_pi (u : ℂ)
        have hwNegPi := Complex.neg_pi_lt_arg (w : ℂ)
        have hpi := Real.pi_pos
        linarith
    · have huzu : Complex.arg u < Complex.arg z :=
        lt_trans hhead hwrap
      have hzu : Circle.angleDiff z u =
          2 * Real.pi + Complex.arg u - Complex.arg z := by
        rw [Circle.angleDiff, if_neg (not_le.mpr huzu)]
      rw [hzu]
      constructor
      · have huNegPi := Complex.neg_pi_lt_arg (u : ℂ)
        have hzPi := Complex.arg_le_pi (z : ℂ)
        linarith
      · linarith

/-- A strict enumeration by principal argument transports literal cyclic
rank betweenness to geometric counterclockwise betweenness on the circle. -/
theorem circleStrictlyBetween_of_finCyclicBetween {m : ℕ}
    (direction : Fin m → Circle) (enum : Fin m ≃ Fin m)
    (hEnum : StrictMono (fun r : Fin m =>
      Complex.arg (direction (enum.symm r))))
    {i j k : Fin m} (hij : direction i ≠ direction j)
    (hbetween : finCyclicBetween (enum i) (enum j) (enum k)) :
    CircleStrictlyBetween (direction i) (direction j) (direction k) := by
  have harg_of_rank {a b : Fin m} (hab : enum a < enum b) :
      Complex.arg (direction a) < Complex.arg (direction b) := by
    have h := hEnum hab
    simpa only [Equiv.symm_apply_apply] using h
  apply circleStrictlyBetween_of_principalArg_cyclic hij
  rcases hbetween with hlinear | hwrap
  · have hijArg := harg_of_rank hlinear.1
    rw [if_pos hijArg]
    exact ⟨harg_of_rank hlinear.2.1, harg_of_rank hlinear.2.2⟩
  · have hjiArg := harg_of_rank hwrap.1
    rw [if_neg (not_lt_of_ge hjiArg.le)]
    rcases hwrap.2 with h | h
    · exact Or.inl (harg_of_rank h)
    · exact Or.inr (harg_of_rank h)

/-- Angular betweenness, expressed by `Circle.angleDiff`, puts a direction
on the corresponding counterclockwise model arc without any principal-arg
case split. -/
theorem circleToModel_mem_modelArc_of_angleDiff_le {z w u : Circle}
    (h : Circle.angleDiff z u ≤ Circle.angleDiff z w) :
    circleToModel u ∈ modelArc z w := by
  refine ⟨u, ?_, rfl⟩
  rw [Circle.range_path]
  refine ⟨Circle.angleDiff z u + Complex.arg z, ?_, ?_⟩
  · constructor
    · linarith [Circle.angleDiff_nonneg z u]
    · linarith
  · rw [Circle.exp_add, Circle.exp_arg, Circle.exp_angleDiff_mul]

/-- A nontrivial circle path maps to a simple arc between the corresponding
model-square endpoints. -/
theorem isArcBetween_modelArc {z w : Circle} (hzw : z ≠ w) :
    Schoenflies.IsArcBetween (modelArc z w)
      (circleToModel z) (circleToModel w) := by
  let gamma : Path z w := Circle.path z w
  let f : ℝ → E := fun t => circleToModel (gamma.extend t)
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_circleToModel.comp gamma.continuous_extend).continuousOn
  · intro s hs t ht hst
    have hCircle : gamma.extend s = gamma.extend t :=
      circleToModel_injective hst
    have hPath : gamma ⟨s, hs⟩ = gamma ⟨t, ht⟩ := by
      simpa only [Path.extend_apply gamma hs, Path.extend_apply gamma ht] using hCircle
    have hSubtype : (⟨s, hs⟩ : Set.Icc (0 : ℝ) 1) = ⟨t, ht⟩ :=
      Circle.path_injective_of_ne hzw hPath
    exact congrArg Subtype.val hSubtype
  · change f '' Set.Icc (0 : ℝ) 1 =
      circleToModel '' Set.range gamma
    change (circleToModel ∘ gamma.extend) '' Set.Icc (0 : ℝ) 1 =
      circleToModel '' Set.range gamma
    rw [Set.image_comp]
    rw [gamma.image_extend_of_subset (Set.Subset.rfl)]
  · simp only [f, gamma, Path.extend_zero, Path.source]
  · simp only [f, gamma, Path.extend_one, Path.target]

/-- The two counterclockwise model arcs between distinct radial directions
form the exact cut pair required by the crosscut theorem. -/
theorem isCutPair_modelArc {z w : Circle} (hzw : z ≠ w) :
    Schoenflies.IsCutPair Schoenflies.modelCurve
      (circleToModel z) (circleToModel w)
      (modelArc z w) (modelArc w z) := by
  refine {
    fst := isArcBetween_modelArc hzw
    snd := (isArcBetween_modelArc hzw.symm).reverse
    union_eq := ?_
    inter_eq := ?_
  }
  · rw [modelArc, modelArc, ← Set.image_union,
      Circle.range_path_union_range_path hzw,
      Set.image_univ, range_circleToModel]
  · rw [modelArc, modelArc, ← Set.image_inter circleToModel_injective,
      Circle.range_path_inter_range_path hzw]
    simp only [Set.image_insert_eq, Set.image_singleton]

/-- A direction strictly between `z` and `w` lies on the first complementary
model arc and not on the reverse one. -/
theorem circleToModel_mem_diff_modelArc_of_strictlyBetween
    {z w u : Circle} (hzw : z ≠ w)
    (hu : CircleStrictlyBetween z w u) :
    circleToModel u ∈ modelArc z w \ modelArc w z := by
  have hmem : circleToModel u ∈ modelArc z w :=
    circleToModel_mem_modelArc_of_angleDiff_le hu.2.le
  refine ⟨hmem, ?_⟩
  intro hrev
  have hinter : circleToModel u ∈
      modelArc z w ∩ modelArc w z := ⟨hmem, hrev⟩
  rw [(isCutPair_modelArc hzw).inter_eq] at hinter
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hinter
  rcases hinter with hEq | hEq
  · have huz : u = z := circleToModel_injective hEq
    subst u
    simpa [CircleStrictlyBetween, Circle.angleDiff] using hu.1
  · have huw : u = w := circleToModel_injective hEq
    subst u
    exact (lt_irrefl (Circle.angleDiff z w)) hu.2

#print axioms circleToModel_injective
#print axioms range_circleToModel
#print axioms isArcBetween_modelArc
#print axioms isCutPair_modelArc
#print axioms circleToModel_mem_diff_modelArc_of_strictlyBetween

end MathLab.PolygonRearrangement.ModelCurveRadialCutPairScratch
