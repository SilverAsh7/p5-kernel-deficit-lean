/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonRearrangement
import MathLab.Geometry.PolygonEarRemovalPackagingScratch
import MathLab.Geometry.ExtremeBlockHeadSourcePositiveScratch

/-!
# Directed-edge rearrangements: fully checked general-polygon extension

This module preserves the exact audited general simple-polygon signatures.
Positive ear removal is supplied by a kernel-checked polygonal-crosscut
induction, and the oriented hull-boundary block certificate is supplied by
the kernel-checked extreme-block radial-order proof.  Every public downstream
declaration is therefore a real proof through the axiom-clean engines in
`MathLab.Geometry.PolygonRearrangement`.

This module is deliberately absent from the production `MathLab.lean`
aggregate.  Import `MathLab.Research` to inspect the full research boundary.
-/

noncomputable section

namespace MathLab.PolygonRearrangement

/-- Every genuine simple positive cycle with at least four vertices admits
one positive ear-removal step using the explicit `Fin.succAbove` deletion. -/
theorem exists_positiveEarRemoval {n : ℕ} (F : Polygon E (n + 1))
    (hcard : 4 ≤ n + 1) (hF : IsSimplePositiveCycle F) :
    Nonempty (PositiveEarRemoval F) := by
  exact PolygonEarRemovalPackagingScratch.exists_positiveEarRemoval
    F hcard hF

/-- Every genuine simple positive polygonal cycle admits a positive
triangulation certificate.  The proof is the production conditional engine
instantiated with the kernel-checked ear-removal provider above. -/
theorem exists_positiveTriangulation {n : ℕ} (F : Polygon E n)
    (hF : IsSimplePositiveCycle F) : Nonempty (PositiveTriangulation F) := by
  exact exists_positiveTriangulation_of_positiveEarRemoval
    (fun G hcard hG => exists_positiveEarRemoval G hcard hG) F hF

/-- Shoelace signed area agrees with ordinary Lebesgue area for a genuine
simple positively oriented polygonal cycle. -/
theorem signedArea_eq_polygonArea {n : ℕ} (F : Polygon E n)
    (hF : IsSimplePositiveCycle F) :
    signedArea F = polygonArea F := by
  let T : PositiveTriangulation F := (exists_positiveTriangulation F hF).some
  exact signedArea_eq_polygonArea_of_positiveTriangulation F T

/-- The geometric common-boundary-order input for four or more vertices.
Extreme hull vertices cut the source boundary into consecutive chains whose
resultant chords form the counterclockwise hull walk. -/
private theorem exists_hullBoundaryBlockCertificate {n : ℕ}
    (F : Polygon E n) (hF : IsSimplePositiveCycle F) (hcard : 4 ≤ n) :
    Nonempty (HullBoundaryBlockCertificate F) := by
  exact
    ExtremeBlockHeadSourcePositiveScratch.exists_hullBoundaryBlockCertificate_proof
      F hF hcard

/-- **VIRTUAL-HULL-CERTIFICATE.** This theorem exposes only the downstream
certificate extracted from the full hull-block-reversal construction:
existence of an edge permutation with the required signed-area identity. Its
type does not assert that the witness permutation is assembled from hull-chain
block reversals, and the permuted walk is not asserted to be simple. -/
theorem exists_virtualHullBlockReversal {n : ℕ} (F : Polygon E n)
    (hF : IsSimplePositiveCycle F) :
    ∃ τ : Equiv.Perm (Fin n),
      ((closedWalkOfPolygon F).permute τ).signedArea =
        2 * hullArea F - signedArea F := by
  exact exists_virtualHullBlockReversal_of_hullBoundaryBlockCertificate
    F hF (fun hcard => exists_hullBoundaryBlockCertificate F hF hcard)

/-- **CVX (sorted-edge companion inequality).** For every genuine
positive-area, positively oriented simple polygonal region, the convex
companion obtained by cyclically sorting exactly the same directed boundary
edges satisfies `area(Sor(F)) + area(F) ≥ 2 area(conv(F))`.

Collinear consecutive vertices and repeated edge directions are admitted by
`IsSimplePositiveCycle`; zero edges are removed only at the representation
boundary by its nondegeneracy condition. -/
theorem cvx {n : ℕ} (F : Polygon E n) (hF : IsSimplePositiveCycle F)
    (σ : Equiv.Perm (Fin n))
    (hσ : (closedWalkOfPolygon F).IsCyclicCCWEdgeSort σ) :
    2 * hullArea F ≤ polygonArea F + (closedWalkOfPolygon F).companionArea σ := by
  let Q := closedWalkOfPolygon F
  obtain ⟨τ, hτ⟩ := exists_virtualHullBlockReversal F hF
  let ρ : Equiv.Perm (Fin n) := σ.trans τ.symm
  have hρ : (Q.permute τ).IsCyclicCCWEdgeSort ρ := by
    rcases hσ with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    intro p hp
    simpa only [Q, ρ, ClosedWalk.edge_permute, Equiv.trans_apply,
      Equiv.apply_symm_apply] using hk p hp
  have hwalk : (Q.permute τ).sortedCompanion ρ = Q.sortedCompanion σ := by
    cases Q
    simp [ClosedWalk.sortedCompanion, ClosedWalk.permute, ρ]
  have hcomp : (Q.permute τ).companionArea ρ = Q.companionArea σ := by
    simp only [ClosedWalk.companionArea, hwalk]
  have hbound : 2 * hullArea F - signedArea F ≤ Q.companionArea σ := by
    rw [← hτ]
    exact (edgeSortMax (Q.permute τ) ρ hρ).trans_eq hcomp
  rw [signedArea_eq_polygonArea F hF] at hbound
  linarith

end MathLab.PolygonRearrangement

#print axioms MathLab.PolygonRearrangement.exists_positiveEarRemoval
#print axioms MathLab.PolygonRearrangement.exists_positiveTriangulation
#print axioms MathLab.PolygonRearrangement.signedArea_eq_polygonArea
#print axioms MathLab.PolygonRearrangement.exists_virtualHullBlockReversal
#print axioms MathLab.PolygonRearrangement.cvx
