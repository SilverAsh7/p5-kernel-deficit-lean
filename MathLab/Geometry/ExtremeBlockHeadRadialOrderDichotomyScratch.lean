/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.ExtremeBlockHeadRadialAdjacencyProofScratch
import MathLab.Geometry.PolygonExtremeSuccessorArcPackagingScratch
import MathLab.Geometry.ExtremeRadialArgInjectiveScratch
import MathLab.Geometry.FiniteStrictKeyEnumerationScratch
import MathLab.Geometry.ExtremeBlockHeadCyclicOrderProofScratch

/-!
# The two possible radial orders of the extreme block heads

For a simple source polygon, its extreme block heads and their radial angular
order agree up to global reversal.  Unlike a four-point interleaving argument,
the proof also handles exactly three extreme points: local adjacency is then
automatic and the finite rigidity theorem still gives the same dichotomy.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.ExtremeBlockHeadRadialOrderDichotomyScratch

open HullBoundaryBlockCertificateScratch
open ExtremeBlockHeadCyclicOrderProofScratch
open ExtremeBlockHeadRadialAdjacencyProofScratch
open PolygonExtremeSuccessorArcPackagingScratch
open ModelCurveRadialCutPairScratch
open PolygonHullRadialSpokeScratch
open FiniteCyclicAdjacencyRigidityScratch

/-- The source order of the extracted extreme heads is either the strictly
increasing principal-argument order or its global reverse. -/
theorem exists_radial_enum_orientation_dichotomy {m : ℕ}
    (F : Polygon E (m + 3)) (hF : IsSimplePositiveCycle F)
    (start : Fin (m + 3))
    (hstart : F start ∈ extremePoints ℝ
      (convexHull ℝ (Set.range F.vertices)))
    (o : E) (ho : o ∈ interior
      (convexHull ℝ (Set.range F.vertices))) :
    let H := extremeBlockHeadPolygon F start
    let key : Fin (extremeBlocks F start).length → ℝ := fun i =>
      Complex.arg
        (Complex.orthonormalBasisOneI.repr.symm
          (NormedSpace.normalize (H i - o)))
    ∃ enum : Fin (extremeBlocks F start).length ≃
        Fin (extremeBlocks F start).length,
      StrictMono (fun t => key (enum.symm t)) ∧
      ((∀ i, finRotate (extremeBlocks F start).length i =
          conjugateFinRotate enum i) ∨
        (∀ i, finRotate (extremeBlocks F start).length i =
          (conjugateFinRotate enum).symm i)) := by
  dsimp only
  let H := extremeBlockHeadPolygon F start
  let K : Set E := convexHull ℝ (Set.range F.vertices)
  let r := (extremeBlocks F start).length
  let key : Fin r → ℝ := fun i =>
    Complex.arg
      (Complex.orthonormalBasisOneI.repr.symm
        (NormedSpace.normalize (H i - o)))
  have hHRange : Set.range H.vertices = extremePoints ℝ K := by
    simpa only [H, K] using
      ExtremeBlockHeadCyclicOrderProofScratch.range_extremeBlockHeadPolygon
        F start hstart
  have hExtreme (i : Fin r) : H i ∈ extremePoints ℝ K := by
    rw [← hHRange]
    exact ⟨i, rfl⟩
  have hHInjective : Function.Injective H.vertices := by
    simpa only [H] using
      ExtremeBlockHeadCyclicOrderProofScratch.extremeBlockHeadPolygon_injective
        F start hF.2.1
  have hHull : convexHull ℝ (Set.range H.vertices) = K := by
    simpa only [H, K] using
      ExtremeBlockHeadCyclicOrderProofScratch.convexHull_extremeBlockHeadPolygon
        F start hstart
  have hoHInterior : o ∈ interior
      (convexHull ℝ (Set.range H.vertices)) := by
    rw [hHull]
    exact ho
  have hr : 3 ≤ r := by
    apply B99PackagingScratch.three_le_of_interior_convexHull_range_nonempty H
    exact ⟨o, hoHInterior⟩
  have hoK : o ∈ K := interior_subset ho
  have hoH (i : Fin r) : o ≠ H i := by
    intro hoi
    exact Set.disjoint_left.mp (disjoint_interior_extremePoints K)
      ho (by simpa only [hoi] using hExtreme i)
  have hKeyInjective : Function.Injective key := by
    simpa only [key, H, K,
      ExtremeRadialArgInjectiveScratch.planeComplex] using
      ExtremeRadialArgInjectiveScratch.radialArg_injective_of_extreme
        H o hoK hExtreme hoH hHInjective
  obtain ⟨enum, hEnum⟩ :=
    FiniteStrictKeyEnumerationScratch.exists_equiv_strictMono_key
      key hKeyInjective
  let direction : Fin r → Circle := fun i =>
    vectorDirection (H i - o)
      (sub_ne_zero.mpr (Ne.symm (hoH i)))
  have hDirectionArg (i : Fin r) :
      Complex.arg (direction i) = key i := by
    rfl
  have hDirectionInjective : Function.Injective direction := by
    intro i j hij
    apply hKeyInjective
    rw [← hDirectionArg, ← hDirectionArg]
    exact congrArg (fun z : Circle => Complex.arg (z : ℂ)) hij
  have hDirectionModel (i : Fin r) :
      circleToModel (direction i) = squareRadialPoint (H i - o) := by
    exact circleToModel_vectorDirection (H i - o)
      (sub_ne_zero.mpr (Ne.symm (hoH i)))
  have hEnumDirection : StrictMono (fun t : Fin r =>
      Complex.arg (direction (enum.symm t))) := by
    simpa only [hDirectionArg] using hEnum
  have hAdjacent : ∀ i : Fin r,
      finRotate r i = conjugateFinRotate enum i ∨
        finRotate r i = (conjugateFinRotate enum).symm i := by
    apply local_adjacency_of_disjoint_successor_source_arcs
      hr F hF.2.1 hF.2.2.2.1 H hHInjective K rfl hExtreme o ho
      direction hDirectionInjective hDirectionModel enum hEnumDirection
    intro i j hji hjnext hnextji hnextjnexti
    exact exists_disjoint_extremeBlock_successorArcs
      F hF.2.1 hF.2.2.2.1 start i j
      hji hjnext hnextji hnextjnexti
  refine ⟨enum, hEnum, ?_⟩
  exact conjugateFinRotate_orientation_uniform hr enum hAdjacent

#print axioms exists_radial_enum_orientation_dichotomy

end MathLab.PolygonRearrangement.ExtremeBlockHeadRadialOrderDichotomyScratch
