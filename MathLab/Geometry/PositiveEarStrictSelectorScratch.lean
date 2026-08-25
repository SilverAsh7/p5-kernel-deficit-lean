/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonLocalLeftTransportScratch
import MathLab.Geometry.PolygonStrictConvexCornerScratch

/-!
# Strict positive-ear selector packaging

The finite deepest-vertex selector already returns a genuine diagonal.  This
module retains the selected vertex's corner-triangle membership and combines
it with local-left orientation to prove that the open diagonal lies in the
bounded Jordan component.  No induction or child-orientation theorem is used.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PositiveEarStrictSelectorScratch

open PolygonDiagonalSplitScratch
open PolygonEarSelectorGeometryScratch
open PolygonFinZModBridgeScratch
open PolygonJordanBridgeScratch
open PolygonLocalLeftTransportScratch
open PolygonOrientationTopologyScratch

/-- At a strict convex corner, either the corner is already an empty ear or
the deepest contained vertex supplies a genuine internal diagonal together
with the membership fact used to construct it. -/
theorem ear_or_internalDiagonal_at {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i : ZMod (m + 3))
    (hconv : 0 < cornerDet P i)
    (hLeft : BoundaryInsideLocallyLeft P) :
    IsEarVertex P i ∨
      ∃ w : ZMod (m + 3),
        IsDiagonal P i w ∧
          inTriangle (P.vertex (i - 1)) (P.vertex i)
            (P.vertex (i + 1)) (P.vertex w) ∧
          openSegment ℝ (P.vertex i) (P.vertex w) ⊆
            Schoenflies.inside P.carrier := by
  rcases ear_or_deepest_at P i hconv with hear |
      ⟨w, ⟨hw₁, hw₂, hw₃, hwT⟩, hwmax⟩
  · exact Or.inl hear
  · let hdiag : IsDiagonal P i w :=
      deepest_contained_isDiagonal P i w hconv hw₁ hw₂ hw₃ hwT hwmax
    exact Or.inr ⟨w, hdiag, hwT,
      openDiagonal_subset_inside_of_localLeft
        P i w hdiag hconv hwT hLeft⟩

/-- Production-index form.  The direct-ear branch returns the exact public
`Fin` predicate; the split branch remains in `PrePolygon`, which is the
representation used by the strong-induction driver. -/
theorem finEar_or_internalDiagonal_at {m : ℕ}
    (F : Polygon E (m + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j)
    (hLeft : BoundaryInteriorLocallyLeft F)
    (i : Fin (m + 3))
    (hconv : 0 < triangleFaceDet F (earTriple i)) :
    IsFinEarVertex F i ∨
      ∃ w : ZMod (m + 3),
        IsDiagonal (toPrePolygon F hInjective hEdges) (finToZMod i) w ∧
          inTriangle
            ((toPrePolygon F hInjective hEdges).vertex (finToZMod i - 1))
            ((toPrePolygon F hInjective hEdges).vertex (finToZMod i))
            ((toPrePolygon F hInjective hEdges).vertex (finToZMod i + 1))
            ((toPrePolygon F hInjective hEdges).vertex w) ∧
          openSegment ℝ
              ((toPrePolygon F hInjective hEdges).vertex (finToZMod i))
              ((toPrePolygon F hInjective hEdges).vertex w) ⊆
            Schoenflies.inside
              (toPrePolygon F hInjective hEdges).carrier := by
  let P := toPrePolygon F hInjective hEdges
  have hPconv : 0 < cornerDet P (finToZMod i) := by
    simpa only [P, cornerDet_toPrePolygon_finToZMod] using hconv
  have hPLeft : BoundaryInsideLocallyLeft P :=
    boundaryInsideLocallyLeft_toPrePolygon F hInjective hEdges hLeft
  rcases ear_or_internalDiagonal_at P (finToZMod i) hPconv hPLeft with
      hear | hdiag
  · exact Or.inl ((isEarVertex_toPrePolygon_iff
      F hInjective hEdges i).mp hear)
  · exact Or.inr hdiag

#print axioms ear_or_internalDiagonal_at
#print axioms finEar_or_internalDiagonal_at

end MathLab.PolygonRearrangement.PositiveEarStrictSelectorScratch
