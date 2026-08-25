/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonFinZModBridgeScratch
import MathLab.Geometry.PolygonOrientationTopologyScratch

/-!
# Strict convex-corner selection for a simple polygon

This module separates the finite selection argument from its one semantic
orientation input.  A direction avoiding every edge height is supplied by
the polygonal-Jordan parity library.  A global height minimizer then has both
neighbours strictly above it.  The only non-finite statement left as an
explicit parameter says that, when the bounded side is locally left, such a
strict support minimum has nonnegative corner determinant.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonStrictConvexCornerScratch

open PolygonOrientationTopologyScratch

/-- A vertex is a strict support minimum in direction `u` when it minimizes
the determinant height globally and each of its cyclic neighbours is
strictly higher.  Global minimality is retained explicitly: it is the fact
which places the entire boundary on one side of the supporting line. -/
def IsStrictSupportMinimum {n : ℕ} (F : Polygon E n) (u : E)
    (i : Fin n) : Prop :=
  (∀ j : Fin n, Schoenflies.hgt u (F i) ≤ Schoenflies.hgt u (F j)) ∧
    Schoenflies.hgt u (F i) <
      Schoenflies.hgt u (F ((finRotate n).symm i)) ∧
    Schoenflies.hgt u (F i) <
      Schoenflies.hgt u (F (finRotate n i))

/-- Exact semantic orientation input needed by the strict-ear selector.
It is deliberately weaker than strict positivity: the strict branch already
knows that no corner determinant is zero. -/
def SupportMinimumCornerNonnegativeStatement : Prop :=
  ∀ {n : ℕ} (F : Polygon E n),
    IsUnorientedSimpleCycle F →
      BoundaryInteriorLocallyLeft F →
        ∀ (u : E), Schoenflies.Plane.IsDirection u →
          ∀ (i : Fin n), IsStrictSupportMinimum F u i →
            0 ≤ triangleFaceDet F (earTriple i)

/-- A finite polygon with nondegenerate cyclic edges admits a unit direction
whose determinant height changes along every edge. -/
theorem exists_direction_edgeHeight_ne {n : ℕ} (F : Polygon E n)
    (hEdges : F.HasNondegenerateEdges) :
    ∃ u : E, Schoenflies.Plane.IsDirection u ∧
      ∀ i : Fin n,
        Schoenflies.hgt u (F i) ≠
          Schoenflies.hgt u (F (finRotate n i)) := by
  let L : List Schoenflies.Piece :=
    List.ofFn fun i : Fin n => (F i, F (finRotate n i))
  have hnd : ∀ P ∈ L, P.Nondeg := by
    intro P hP
    rcases List.mem_ofFn.mp hP with ⟨i, rfl⟩
    exact hEdges i
  obtain ⟨u, hu, hL⟩ := Schoenflies.exists_direction_hgt_ne L hnd
  refine ⟨u, hu, ?_⟩
  intro i
  exact hL (F i, F (finRotate n i))
    (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- Choosing a minimum height after avoiding horizontal edges produces a
global support minimum whose two neighbours are strictly higher. -/
theorem exists_strictSupportMinimum {n : ℕ} (F : Polygon E n)
    (hn : 1 ≤ n) (hEdges : F.HasNondegenerateEdges) :
    ∃ (u : E) (i : Fin n),
      Schoenflies.Plane.IsDirection u ∧ IsStrictSupportMinimum F u i := by
  obtain ⟨u, hu, hedge⟩ := exists_direction_edgeHeight_ne F hEdges
  let i₀ : Fin n := ⟨0, by omega⟩
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨i, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin n => Schoenflies.hgt u (F j)) huniv
  refine ⟨u, i, hu, ?_⟩
  refine ⟨fun j => hmin j (Finset.mem_univ j), ?_, ?_⟩
  · apply lt_of_le_of_ne
      (hmin ((finRotate n).symm i) (Finset.mem_univ _))
    simpa only [Equiv.apply_symm_apply] using
      (hedge ((finRotate n).symm i)).symm
  · exact lt_of_le_of_ne
      (hmin (finRotate n i) (Finset.mem_univ _)) (hedge i)

/-- Pure finite completion of convex-corner existence from the exact
supporting-line sign input. -/
theorem exists_strictConvexCorner_of_boundaryInteriorLocallyLeft
    (hSupport : SupportMinimumCornerNonnegativeStatement)
    {n : ℕ} (F : Polygon E n)
    (hSimple : IsUnorientedSimpleCycle F)
    (hLeft : BoundaryInteriorLocallyLeft F)
    (hStrict : ∀ i : Fin n,
      triangleFaceDet F (earTriple i) ≠ 0) :
    ∃ i : Fin n, 0 < triangleFaceDet F (earTriple i) := by
  obtain ⟨u, i, hu, hmin⟩ :=
    exists_strictSupportMinimum F (le_trans (by norm_num) hSimple.1)
      hSimple.2.2.1
  refine ⟨i, ?_⟩
  have hnonneg : 0 ≤ triangleFaceDet F (earTriple i) :=
    hSupport F hSimple hLeft u hu i hmin
  exact lt_of_le_of_ne hnonneg (hStrict i).symm

/-- Integration form: positive shoelace orientation supplies local-left
geometry, while the support-minimum lemma supplies the corner sign. -/
theorem exists_strictConvexCorner_of_isSimplePositiveCycle
    (hOrientation :
      PositiveSignedAreaImpliesBoundaryInteriorLocallyLeftStatement)
    (hSupport : SupportMinimumCornerNonnegativeStatement)
    {n : ℕ} (F : Polygon E n) (hF : IsSimplePositiveCycle F)
    (hStrict : ∀ i : Fin n,
      triangleFaceDet F (earTriple i) ≠ 0) :
    ∃ i : Fin n, 0 < triangleFaceDet F (earTriple i) := by
  have hSimple : IsUnorientedSimpleCycle F :=
    (isSimplePositiveCycle_iff F).mp hF |>.1
  have hLeft : BoundaryInteriorLocallyLeft F :=
    boundaryInteriorLocallyLeft_of_isSimplePositiveCycle
      hOrientation F hF
  exact exists_strictConvexCorner_of_boundaryInteriorLocallyLeft
    hSupport F hSimple hLeft hStrict

/-! ## Trap-2 witnesses and axiom report -/

/-- The finite support-minimum hypotheses are inhabited by the standard
nondegenerate triangle, independently of the unproved semantic sign input. -/
example :
    ∃ (n : ℕ) (F : Polygon E n) (u : E) (i : Fin n),
      IsUnorientedSimpleCycle F ∧
        BoundaryInteriorLocallyLeft F ∧
        Schoenflies.Plane.IsDirection u ∧
        IsStrictSupportMinimum F u i := by
  have hSimple : IsUnorientedSimpleCycle triangle :=
    (isSimplePositiveCycle_iff triangle).mp
      triangle_isSimplePositiveCycle |>.1
  obtain ⟨u, i, hu, hmin⟩ := exists_strictSupportMinimum triangle
    (by norm_num) hSimple.2.2.1
  exact ⟨3, triangle, u, i, hSimple,
    triangle_boundaryInteriorLocallyLeft, hu, hmin⟩

#print axioms exists_direction_edgeHeight_ne
#print axioms exists_strictSupportMinimum
#print axioms exists_strictConvexCorner_of_boundaryInteriorLocallyLeft
#print axioms exists_strictConvexCorner_of_isSimplePositiveCycle

end MathLab.PolygonRearrangement.PolygonStrictConvexCornerScratch
