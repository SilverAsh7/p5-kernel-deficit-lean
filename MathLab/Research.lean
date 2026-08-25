/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab
import MathLab.Geometry.PolygonRearrangementResearch
import MathLab.P5.CapUnionResearch

/-!
# Explicit research aggregate

This one-way extension imports the admission-free production aggregate and
then the separately packaged general-polygon research modules. Production
`MathLab.lean` does not import this file.

The audit prints below expose both proof routes in one compile. Production
B98/B90/B88/B99/B12/S-zero/C1 and the exact general-polygon B95/B94/B91/B87
wrappers all use only the approved classical axioms. The latter route is kept
out of the production aggregate because the headline proof does not depend on
it, not because it contains an admission.
-/

#print axioms MathLab.PolygonRearrangement.sortedSignedArea_max
#print axioms MathLab.PolygonRearrangement.signedArea_sortedCompanion_eq_companionArea
#print axioms MathLab.PolygonRearrangement.edgeSortMax
#print axioms MathLab.PolygonRearrangement.strictRadialFan_hullBoundaryBlockCertificate
#print axioms MathLab.PolygonRearrangement.exists_virtualHullBlockReversal_of_strictRadialFan
#print axioms MathLab.P5.CapUnion.polygonal_b12
#print axioms MathLab.P5.S_zero
#print axioms MathLab.P5.c1

#print axioms MathLab.PolygonRearrangement.exists_positiveEarRemoval
#print axioms MathLab.PolygonRearrangement.exists_positiveTriangulation
#print axioms MathLab.PolygonRearrangement.signedArea_eq_polygonArea
#print axioms MathLab.PolygonRearrangement.exists_virtualHullBlockReversal
#print axioms MathLab.PolygonRearrangement.cvx
#print axioms MathLab.P5.CapUnion.edgeSupportSum_le_two_polygonArea
