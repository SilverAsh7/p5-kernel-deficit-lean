/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonRearrangementResearch
import MathLab.P5.CapUnion

/-!
# P5 cap unions: separately packaged general polygon-area bridge

The production cap-union proof uses the axiom-clean radial-fan signed-area
identity.  This unused general-area convenience theorem is kept here because
it depends on the separately packaged, kernel-checked general shoelace bridge.
-/

open scoped InnerProductSpace

noncomputable section

namespace MathLab.P5.CapUnion

/-- **KERNEL-SUPPORT.** The general simple-polygon area conversion recovers
the ordinary-area form of the signed support estimate. -/
theorem edgeSupportSum_le_two_polygonArea
    (K : Set Point) (hKcv : Convex ℝ K) (hKcp : IsCompact K) (hKne : K.Nonempty)
    {n : ℕ} (F : Polygon Point n)
    (hF : MathLab.PolygonRearrangement.IsSimplePositiveCycle F)
    (hside : ∀ i : Fin n, ∀ y ∈ K,
      ⟪y, outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)⟫_ℝ ≤
        ⟪F i, outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)⟫_ℝ) :
    edgeSupportSum K (MathLab.PolygonRearrangement.closedWalkOfPolygon F) ≤
      2 * MathLab.PolygonRearrangement.polygonArea F := by
  calc
    edgeSupportSum K (MathLab.PolygonRearrangement.closedWalkOfPolygon F) ≤
        2 * MathLab.PolygonRearrangement.signedArea F :=
      edgeSupportSum_le_two_signedArea K hKcp hKne F hside
    _ = 2 * MathLab.PolygonRearrangement.polygonArea F := by
      rw [MathLab.PolygonRearrangement.signedArea_eq_polygonArea F hF]

end MathLab.P5.CapUnion

#print axioms MathLab.P5.CapUnion.edgeSupportSum_le_two_polygonArea
