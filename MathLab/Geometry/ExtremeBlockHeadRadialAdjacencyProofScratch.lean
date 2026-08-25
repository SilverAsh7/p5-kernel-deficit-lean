/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonRadialCrosscutNoAlternationScratch

/-!
# Radial adjacency from disjoint source-successor arcs

This module combines the geometric no-alternation theorem with the finite
cyclic obstruction.  The only polygon-specific input left abstract here is
the finite source-split packaging which realizes two nonincident successor
pairs of `H` as disjoint proper arcs of the original source polygon.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.ExtremeBlockHeadRadialAdjacencyProofScratch

open PolygonHullRadialSpokeScratch
open PolygonJordanBridgeScratch
open ModelCurveRadialCutPairScratch
open PolygonCrosscutCyclicAdjacencyScratch
open PolygonRadialCrosscutNoAlternationScratch
open FiniteCyclicAdjacencyRigidityScratch

/-- Disjoint proper source arcs for every pair of nonincident successor pairs
force local adjacency between the source order of `H` and any strictly
argument-sorted radial enumeration. -/
theorem local_adjacency_of_disjoint_successor_source_arcs
    {n r : ℕ} (hr : 3 ≤ r)
    (F : Polygon E (n + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (n + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j)
    (H : Polygon E r)
    (hHInjective : Function.Injective H.vertices)
    (K : Set E) (hK : K = convexHull ℝ (Set.range F.vertices))
    (hExtreme : ∀ i : Fin r, H i ∈ extremePoints ℝ K)
    (o : E) (ho : o ∈ interior K)
    (direction : Fin r → Circle)
    (hDirectionInjective : Function.Injective direction)
    (hDirectionModel : ∀ i : Fin r,
      circleToModel (direction i) = squareRadialPoint (H i - o))
    (enum : Fin r ≃ Fin r)
    (hEnum : StrictMono (fun t : Fin r =>
      Complex.arg (direction (enum.symm t))))
    (hArcPackage : ∀ i j : Fin r,
      j ≠ i → j ≠ finRotate r i →
      finRotate r j ≠ i →
      finRotate r j ≠ finRotate r i →
      ∃ (a b : ZMod (n + 3)) (k l : ℕ),
        1 ≤ k ∧ k ≤ n + 2 ∧ 1 ≤ l ∧ l ≤ n + 2 ∧
        (toPrePolygon F hInjective hEdges).vertex a = H i ∧
        (toPrePolygon F hInjective hEdges).vertex (a + k) =
          H (finRotate r i) ∧
        (toPrePolygon F hInjective hEdges).vertex b = H j ∧
        (toPrePolygon F hInjective hEdges).vertex (b + l) =
          H (finRotate r j) ∧
        Disjoint ((toPrePolygon F hInjective hEdges).arc a k)
          ((toPrePolygon F hInjective hEdges).arc b l)) :
    ∀ i : Fin r,
      finRotate r i = conjugateFinRotate enum i ∨
        finRotate r i = (conjugateFinRotate enum).symm i := by
  subst K
  let P := toPrePolygon F hInjective hEdges
  let R := hullShrinkScale F o
  have hoK : o ∈ convexHull ℝ (Set.range F.vertices) :=
    interior_subset ho
  have hoH (i : Fin r) : o ≠ H i := by
    intro hoi
    exact Set.disjoint_left.mp
      (disjoint_interior_extremePoints
        (convexHull ℝ (Set.range F.vertices)))
      ho (by simpa only [hoi] using hExtreme i)
  have hScale (i : Fin r) :
      Schoenflies.Plane.supNorm (H i - o) < R := by
    have hOpen := shrinkFrom_convexHull_subset_openSquare F o (hExtreme i).1
    rw [Schoenflies.mem_openSquare_zero_one] at hOpen
    change Schoenflies.Plane.supNorm (R⁻¹ • (H i - o)) < 1 at hOpen
    rw [Schoenflies.Plane.supNorm_smul,
      abs_of_pos (inv_pos.mpr (hullShrinkScale_pos F o))] at hOpen
    exact (inv_mul_lt_one₀ (hullShrinkScale_pos F o)).mp hOpen
  apply local_adjacency_of_no_finCyclicAlternates hr enum
  intro i j hji hjnext hnextji hnextjnexti
  obtain ⟨a, b, k, l, hk1, hk2, hl1, hl2,
      ha, haq, hb, hbs, hAB⟩ :=
    hArcPackage i j hji hjnext hnextji hnextjnexti
  let A : Set E := P.arc a k
  let B : Set E := P.arc b l
  have hA : Schoenflies.IsArcBetween A (H i) (H (finRotate r i)) := by
    have h := P.isArcBetween_arc a hk1 hk2
    simpa only [A, P, ha, haq] using h
  have hB : Schoenflies.IsArcBetween B (H j) (H (finRotate r j)) := by
    have h := P.isArcBetween_arc b hl1 hl2
    simpa only [B, P, hb, hbs] using h
  have hAK : A ⊆ convexHull ℝ (Set.range F.vertices) := by
    intro x hx
    apply boundary_subset_convexHull_range F
    rw [← toPrePolygon_carrier_eq_boundary F hInjective hEdges]
    exact P.arc_subset_carrier a k hx
  have hBK : B ⊆ convexHull ℝ (Set.range F.vertices) := by
    intro x hx
    apply boundary_subset_convexHull_range F
    rw [← toPrePolygon_carrier_eq_boundary F hInjective hEdges]
    exact P.arc_subset_carrier b l hx
  have hi_ne_j : H i ≠ H j := fun hij => hji (hHInjective hij).symm
  have hi_ne_s : H i ≠ H (finRotate r j) := fun hij =>
    hnextji (hHInjective hij).symm
  have hq_ne_j : H (finRotate r i) ≠ H j := fun hij =>
    hjnext (hHInjective hij).symm
  have hq_ne_s : H (finRotate r i) ≠ H (finRotate r j) := fun hij =>
    hnextjnexti (hHInjective hij).symm
  have hCrossA : Schoenflies.IsCrosscut Schoenflies.modelCurve
      (radialCrosscutSet A o R (H i) (H (finRotate r i)))
      (circleToModel (direction i))
      (circleToModel (direction (finRotate r i))) := by
    have h := toPrePolygon_arc_radialCrosscut_isCrosscut
      F hInjective hEdges o ho a hk1 hk2
      (by simpa only [ha] using hExtreme i)
      (by simpa only [haq] using hExtreme (finRotate r i))
    simpa only [A, P, R, ha, haq, hDirectionModel] using h
  have hCrossB : Schoenflies.IsCrosscut Schoenflies.modelCurve
      (radialCrosscutSet B o R (H j) (H (finRotate r j)))
      (circleToModel (direction j))
      (circleToModel (direction (finRotate r j))) := by
    have h := toPrePolygon_arc_radialCrosscut_isCrosscut
      F hInjective hEdges o ho b hl1 hl2
      (by simpa only [hb] using hExtreme j)
      (by simpa only [hbs] using hExtreme (finRotate r j))
    simpa only [B, P, R, hb, hbs, hDirectionModel] using h
  have hRadialDisjoint :
      Disjoint (radialCrosscutSet A o R (H i) (H (finRotate r i)))
        (radialCrosscutSet B o R (H j) (H (finRotate r j))) := by
    apply disjoint_radialCrosscutSet_of_disjoint_arcs
      hoK (hExtreme i) (hExtreme (finRotate r i))
      (hExtreme j) (hExtreme (finRotate r j))
      (hoH i) (hoH (finRotate r i)) (hoH j) (hoH (finRotate r j))
      hi_ne_j hi_ne_s hq_ne_j hq_ne_s hA hB hAK hBK
    · simpa only [A, B, P] using hAB
    · exact hScale i
    · exact hScale (finRotate r i)
    · exact hScale j
    · exact hScale (finRotate r j)
  have hnext_ne : finRotate r i ≠ i := by
    intro h
    have hr0 : 0 < r := by omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr0)
    by_cases hilast : i = Fin.last t
    · subst i
      have hval := congrArg Fin.val h
      simp only [finRotate_last, Fin.val_zero, Fin.val_last] at hval
      omega
    · have hval := congrArg Fin.val h
      rw [coe_finRotate_of_ne_last hilast] at hval
      omega
  have hdirection_ne : direction i ≠ direction (finRotate r i) := by
    intro h
    exact hnext_ne (hDirectionInjective h).symm
  apply not_finCyclicAlternates_of_disjoint_crosscuts
    direction enum hEnum hdirection_ne hCrossA hCrossB hRadialDisjoint

#print axioms local_adjacency_of_disjoint_successor_source_arcs

end MathLab.PolygonRearrangement.ExtremeBlockHeadRadialAdjacencyProofScratch
