/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonOrientationTopologyScratch
import MathLab.Geometry.PolygonDiagonalSplitScratch
import MathLab.Geometry.PolygonFinZModBridgeScratch

/-!
# Local-left transport to the Jordan polygon representation

This module transports the production polygon local-left predicate to the
vendored `PrePolygon` representation.  It contains no orientation theorem:
the local-left hypothesis is unchanged, modulo the public `Fin`/`ZMod`
reindexing and the exact identification of the two boundary carriers.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonLocalLeftBridgeScratch

open PolygonOrientationTopologyScratch
open PolygonDiagonalSplitScratch
open PolygonJordanBridgeScratch
open PolygonFinZModBridgeScratch

/-- Production local-left geometry is exactly the local-left interface used
by the diagonal proof after transport to the vendored Jordan polygon. -/
theorem boundaryInsideLocallyLeft_toPrePolygon {m : ℕ}
    (F : Polygon E (m + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j)
    (hLeft : BoundaryInteriorLocallyLeft F) :
    BoundaryInsideLocallyLeft (toPrePolygon F hInjective hEdges) := by
  intro i x hx
  have hxFin :
      x ∈ openSegment ℝ (F (zmodToFin i))
        (F (finRotate (m + 3) (zmodToFin i))) := by
    simpa only [toPrePolygon_vertex_zmod, zmodToFin_add_one] using hx
  obtain ⟨ε, hε, hlocal⟩ := hLeft (zmodToFin i) x hxFin
  refine ⟨ε, hε, ?_⟩
  intro y hy
  rw [toPrePolygon_carrier_eq_boundary F hInjective hEdges,
    ← enclosedRegion_diff_boundary_eq_inside F]
  simpa only [toPrePolygon_vertex_zmod, zmodToFin_add_one, edgeVec] using
    hlocal y hy

#print axioms boundaryInsideLocallyLeft_toPrePolygon

end MathLab.PolygonRearrangement.PolygonLocalLeftBridgeScratch
