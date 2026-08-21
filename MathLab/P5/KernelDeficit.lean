/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.P5.C1

/-!
# Kernel deficit inequality

This is the reader-facing entry point for the Lean formalization accompanying
the P5 preprint.  It imports the complete proof and exposes the headline result
in two equivalent forms:

* `MathLab.P5.c1` is the subtraction-free polynomial statement used by the
  audited formal development;
* `MathLab.P5.kernelDeficit_dominates_twice_hullDeficit` is the deficit form
  used in the paper.

The visibility kernel and all areas in both statements are the geometric
objects defined by the formal development; no nonemptiness or positive-area
hypothesis is imposed on the kernel.
-/

open MeasureTheory Set

noncomputable section

namespace MathLab.P5

open MathLab.PolygonRearrangement
open CapUnion

/-- **Kernel-deficit form of C1.**  For a simple positively oriented polygonal
cycle, the polygon-area-weighted kernel deficit
`area(F) * (area(F) - area(K))` dominates twice the kernel-area-weighted hull
deficit `area(K) * (area(conv(F)) - area(F))`. -/
theorem kernelDeficit_dominates_twice_hullDeficit {n : ℕ}
    (F : Polygon E n) (hF : IsSimplePositiveCycle F) :
    let K_F := visibilityKernel (enclosedRegion F)
    2 * areaReal K_F * (hullArea F - polygonArea F) ≤
      polygonArea F * (polygonArea F - areaReal K_F) := by
  dsimp only
  have h := c1 F hF
  dsimp only at h
  nlinarith

end MathLab.P5

#print axioms MathLab.P5.c1
#print axioms MathLab.P5.kernelDeficit_dominates_twice_hullDeficit
