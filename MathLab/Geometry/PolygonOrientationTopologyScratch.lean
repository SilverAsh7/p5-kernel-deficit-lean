/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonRearrangement
import MathLab.Geometry.PolygonOrientationTriangleWitnessDev

/-!
# Shared polygon-orientation topology boundary

This off-aggregate, admission-free module records the orientation interface
that organized the B91 hull-order and B95 positive-ear proof campaigns.  The
completed route proves the needed forward bridge downstream in
`PolygonDirectionalLocalLeftScratch` and handles the B95 converse inside its
specialized split/area chain.  The interface deliberately uses the production
`enclosedRegion` definition and separates unoriented finite segment-simplicity
from the sign of shoelace area.

No standalone proof of the combined
`SignedAreaDetectsBoundaryOrientationStatement` is claimed in this interface
module.  Its forward content is the polygonal Jordan/Green orientation bridge:
positive shoelace area selects the traversal for which the bounded side lies
locally to the left of every directed open edge.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonOrientationTopologyScratch

/-- The exact structural part of `IsSimplePositiveCycle`, with orientation
and shoelace sign removed. -/
def IsUnorientedSimpleCycle {n : ℕ} (F : Polygon E n) : Prop :=
  3 ≤ n ∧
    Function.Injective F.vertices ∧
    F.HasNondegenerateEdges ∧
    ∀ i j : Fin n, i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j

/-- At every relative-interior point of every directed edge, a sufficiently
small ball sees the open bounded polygonal side exactly in the strict left
half-ball.  Points on the edge line are excluded on both sides of the iff by
the literal boundary subtraction. -/
def BoundaryInteriorLocallyLeft {n : ℕ} (F : Polygon E n) : Prop :=
  ∀ (i : Fin n) (x : E),
    x ∈ openSegment ℝ (F i) (F (finRotate n i)) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Metric.ball x ε,
        (y ∈ enclosedRegion F \ F.boundary ℝ ↔
          0 < PlanarArea.det2 (edgeVec F i) (y - x))

/-- The one-way orientation statement actually consumed by B91: positive
shoelace area selects the traversal whose bounded side is locally left. -/
def PositiveSignedAreaImpliesBoundaryInteriorLocallyLeftStatement : Prop :=
  ∀ {n : ℕ} (F : Polygon E n),
    IsUnorientedSimpleCycle F →
      0 < signedArea F → BoundaryInteriorLocallyLeft F

/-- The converse needed only by B95: after deletion, structural simplicity
and inherited local-left geometry recover strict positive shoelace area. -/
def BoundaryInteriorLocallyLeftImpliesPositiveSignedAreaStatement : Prop :=
  ∀ {n : ℕ} (F : Polygon E n),
    IsUnorientedSimpleCycle F →
      BoundaryInteriorLocallyLeft F → 0 < signedArea F

/-- Shared packaging of the two separately audited consumer statements. -/
def SignedAreaDetectsBoundaryOrientationStatement : Prop :=
  PositiveSignedAreaImpliesBoundaryInteriorLocallyLeftStatement ∧
    BoundaryInteriorLocallyLeftImpliesPositiveSignedAreaStatement

theorem signedArea_pos_iff_boundaryInteriorLocallyLeft
    (hOrientation : SignedAreaDetectsBoundaryOrientationStatement)
    {n : ℕ} (F : Polygon E n) (hSimple : IsUnorientedSimpleCycle F) :
    0 < signedArea F ↔ BoundaryInteriorLocallyLeft F := by
  exact ⟨hOrientation.1 F hSimple, hOrientation.2 F hSimple⟩

theorem isSimplePositiveCycle_iff {n : ℕ} (F : Polygon E n) :
    IsSimplePositiveCycle F ↔
      IsUnorientedSimpleCycle F ∧ 0 < signedArea F := by
  unfold IsSimplePositiveCycle IsUnorientedSimpleCycle
  tauto

/-- Forward integration term used by B91 and by the original-cycle half of
B95. -/
theorem boundaryInteriorLocallyLeft_of_isSimplePositiveCycle
    (hOrientation :
      PositiveSignedAreaImpliesBoundaryInteriorLocallyLeftStatement)
    {n : ℕ} (F : Polygon E n) (hF : IsSimplePositiveCycle F) :
    BoundaryInteriorLocallyLeft F := by
  rw [isSimplePositiveCycle_iff] at hF
  exact hOrientation F hF.1 hF.2

/-- Reverse integration term used when B95 has proved structural simplicity
and local-left inheritance for the erased polygon. -/
theorem isSimplePositiveCycle_of_boundaryInteriorLocallyLeft
    (hOrientation :
      BoundaryInteriorLocallyLeftImpliesPositiveSignedAreaStatement)
    {n : ℕ} (F : Polygon E n) (hSimple : IsUnorientedSimpleCycle F)
    (hLeft : BoundaryInteriorLocallyLeft F) :
    IsSimplePositiveCycle F := by
  rw [isSimplePositiveCycle_iff]
  exact ⟨hSimple, hOrientation F hSimple hLeft⟩

/-- Trap-2 witness: the structural hypotheses and the positive-sign side of
the orientation equivalence are simultaneously inhabited by the standard
nondegenerate triangle. -/
theorem orientation_hypotheses_nonempty :
    ∃ (n : ℕ) (F : Polygon E n),
      IsUnorientedSimpleCycle F ∧ 0 < signedArea F := by
  exact ⟨3, triangle,
    (isSimplePositiveCycle_iff triangle).mp triangle_isSimplePositiveCycle⟩

/-- The standard triangle has the literal local-left boundary orientation,
proved directly from its three half-space inequalities. -/
theorem triangle_boundaryInteriorLocallyLeft :
    BoundaryInteriorLocallyLeft triangle :=
  triangle_boundaryInteriorLocallyLeft_raw

/-- Trap-2 witness for the converse orientation statement: its structural and
local-left hypotheses are simultaneously inhabited, so the implication is not
vacuous at the boundary predicate. -/
theorem orientation_reverse_hypotheses_nonempty :
    ∃ (n : ℕ) (F : Polygon E n),
      IsUnorientedSimpleCycle F ∧ BoundaryInteriorLocallyLeft F := by
  refine ⟨3, triangle, ?_, triangle_boundaryInteriorLocallyLeft⟩
  exact (isSimplePositiveCycle_iff triangle).mp triangle_isSimplePositiveCycle |>.1

#print axioms isSimplePositiveCycle_iff
#print axioms signedArea_pos_iff_boundaryInteriorLocallyLeft
#print axioms boundaryInteriorLocallyLeft_of_isSimplePositiveCycle
#print axioms isSimplePositiveCycle_of_boundaryInteriorLocallyLeft
#print axioms orientation_hypotheses_nonempty
#print axioms triangle_boundaryInteriorLocallyLeft
#print axioms orientation_reverse_hypotheses_nonempty

end MathLab.PolygonRearrangement.PolygonOrientationTopologyScratch
