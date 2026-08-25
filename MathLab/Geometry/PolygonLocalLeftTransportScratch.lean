/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonDiagonalSplitScratch
import MathLab.Geometry.PolygonFinZModBridgeScratch
import MathLab.Geometry.PolygonOrientationTopologyScratch

/-!
# Local-left orientation transport to `PrePolygon`

The production orientation predicate uses
`enclosedRegion F \ F.boundary ℝ`; the vendored diagonal-splitting API uses
`Schoenflies.inside P.carrier`.  The Jordan bridge already proves these sets
equal, and the public `Fin`/`ZMod` bridge transports the directed edges.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonLocalLeftTransportScratch

open PolygonDiagonalSplitScratch
open PolygonFinZModBridgeScratch
open PolygonJordanBridgeScratch
open PolygonOrientationTopologyScratch

/-- Literal transport of production local-left orientation to the
redundant-vertex-tolerant `PrePolygon` used by the crosscut library. -/
theorem boundaryInsideLocallyLeft_toPrePolygon {m : ℕ}
    (F : Polygon E (m + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j)
    (hLeft : BoundaryInteriorLocallyLeft F) :
    BoundaryInsideLocallyLeft (toPrePolygon F hInjective hEdges) := by
  intro z x hx
  let i : Fin (m + 3) := zmodToFin z
  have hxFin : x ∈ openSegment ℝ (F i) (F (finRotate (m + 3) i)) := by
    simpa only [toPrePolygon_vertex_zmod, zmodToFin_add_one, i] using hx
  obtain ⟨ε, hε, hlocal⟩ := hLeft i x hxFin
  refine ⟨ε, hε, ?_⟩
  intro y hy
  have h := hlocal y hy
  rw [toPrePolygon_carrier_eq_boundary F hInjective hEdges,
    ← enclosedRegion_diff_boundary_eq_inside F]
  simpa only [toPrePolygon_vertex_zmod, zmodToFin_add_one, i,
    edgeVec] using h

/-- Trap-2 witness: the transport domain is inhabited by the standard
triangle with its directly proved local-left orientation. -/
example :
    ∃ (m : ℕ) (F : Polygon E (m + 3))
      (hInjective : Function.Injective F.vertices)
      (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
        F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
          edgeEndpoints F i ∩ edgeEndpoints F j),
      BoundaryInsideLocallyLeft (toPrePolygon F hInjective hEdges) := by
  let hInjective : Function.Injective triangle.vertices :=
    triangle_isSimplePositiveCycle.2.1
  let hEdges : ∀ i j : Fin 3, i ≠ j →
      triangle.edgeSet ℝ i ∩ triangle.edgeSet ℝ j =
        edgeEndpoints triangle i ∩ edgeEndpoints triangle j :=
    triangle_isSimplePositiveCycle.2.2.2.1
  exact ⟨0, triangle, hInjective, hEdges,
    boundaryInsideLocallyLeft_toPrePolygon triangle hInjective hEdges
      triangle_boundaryInteriorLocallyLeft⟩

#print axioms boundaryInsideLocallyLeft_toPrePolygon

end MathLab.PolygonRearrangement.PolygonLocalLeftTransportScratch
