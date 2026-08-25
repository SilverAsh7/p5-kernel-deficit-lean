/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonRearrangement
import Schoenflies.PrePolygonSep

/-!
# Bridge from MathLab polygons to the vendored Jordan development

This scratch module transports the structural half of
`IsSimplePositiveCycle` to `Schoenflies.PrePolygon`.  It contains no
orientation or shoelace theorem: its job is only to identify the two concrete
cyclic presentations and their carriers, then expose Jordan separation for
the literal MathLab boundary.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonJordanBridgeScratch

private def zmodFin {N : ℕ} [NeZero N] (i : ZMod N) : Fin N :=
  ⟨i.val, ZMod.val_lt i⟩

@[simp] private theorem zmodFin_natCast {N : ℕ} [NeZero N] (i : Fin N) :
    zmodFin ((i.val : ℕ) : ZMod N) = i := by
  apply Fin.ext
  exact ZMod.val_cast_of_lt i.isLt

@[simp] private theorem zmodFin_add_one {m : ℕ} (i : ZMod (m + 3)) :
    zmodFin (i + 1) = finRotate (m + 3) (zmodFin i) := by
  letI : Fact (1 < m + 3) := ⟨by omega⟩
  apply Fin.ext
  simp only [zmodFin, ZMod.val_add, ZMod.val_one, finRotate_apply,
    Fin.val_add, Fin.val_one]

/-- The same cyclic vertex list, indexed by `ZMod`, as expected by the
vendored polygonal Jordan theorem. -/
def toPrePolygon {m : ℕ} (F : Polygon E (m + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j) :
    Schoenflies.PrePolygon m where
  vertex i := F (zmodFin i)
  vertex_inj := by
    intro i j hij
    apply ZMod.val_injective (m + 3)
    apply congrArg Fin.val
    exact hInjective hij
  edges_meet := by
    intro i j hij x hx
    let fi : Fin (m + 3) := zmodFin i
    let fj : Fin (m + 3) := zmodFin j
    have hfij : fi ≠ fj := by
      intro h
      apply hij
      apply ZMod.val_injective (m + 3)
      exact congrArg Fin.val h
    have hx' : x ∈ F.edgeSet ℝ fi ∩ F.edgeSet ℝ fj := by
      simpa only [Polygon.edgeSet, affineSegment_eq_segment, fi, fj,
        zmodFin_add_one] using hx
    rw [hEdges fi fj hfij] at hx'
    rcases hx'.1 with hx0 | hx1
    · exact Or.inl hx0
    · exact Or.inr (by simpa only [fi, zmodFin_add_one] using hx1)

@[simp] theorem toPrePolygon_vertex {m : ℕ} (F : Polygon E (m + 3))
    (hInjective hEdges) (i : ZMod (m + 3)) :
    (toPrePolygon F hInjective hEdges).vertex i = F (zmodFin i) := rfl

/-- The two finite unions of closed segments are definitionally the same
carrier after the `Fin`/`ZMod` reindexing. -/
theorem toPrePolygon_carrier_eq_boundary {m : ℕ}
    (F : Polygon E (m + 3)) (hInjective hEdges) :
    (toPrePolygon F hInjective hEdges).carrier = F.boundary ℝ := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    apply Set.mem_iUnion_of_mem (zmodFin i)
    simpa only [Schoenflies.PrePolygon.edge, Polygon.edgeSet,
      affineSegment_eq_segment,
      toPrePolygon_vertex, zmodFin_add_one] using hi
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    apply Set.mem_iUnion_of_mem ((i.val : ℕ) : ZMod (m + 3))
    simpa only [Schoenflies.PrePolygon.edge, Polygon.edgeSet,
      affineSegment_eq_segment,
      toPrePolygon_vertex, zmodFin_natCast, zmodFin_add_one] using hi

/-- The structural simple-cycle hypotheses supply a Jordan curve on the
literal MathLab boundary. -/
theorem isJordanCurve_boundary {m : ℕ} (F : Polygon E (m + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j) :
    Schoenflies.IsJordanCurve (F.boundary ℝ) := by
  rw [← toPrePolygon_carrier_eq_boundary F hInjective hEdges]
  exact (toPrePolygon F hInjective hEdges).isJordanCurve_carrier

/-- The literal MathLab boundary has exactly one bounded and one unbounded
complementary region, in the vendored development's bundled form. -/
theorem isSeparating_boundary {m : ℕ} (F : Polygon E (m + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j) :
    Schoenflies.IsSeparating (F.boundary ℝ) := by
  rw [← toPrePolygon_carrier_eq_boundary F hInjective hEdges]
  exact (toPrePolygon F hInjective hEdges).isSeparating_carrier

/-- Arbitrary-cardinality wrapper for consumers carrying the concrete
simple-cycle hypotheses. -/
theorem isSeparating_boundary_of_three_le {n : ℕ} (F : Polygon E n)
    (hCard : 3 ≤ n) (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin n, i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j) :
    Schoenflies.IsSeparating (F.boundary ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := by
    exact ⟨n - 3, by omega⟩
  exact isSeparating_boundary F hInjective hEdges

/-- MathLab's closed-region definition is literally the boundary together
with the vendored development's bounded complementary component. -/
theorem enclosedRegion_eq_boundary_union_inside {n : ℕ} (F : Polygon E n) :
    enclosedRegion F = F.boundary ℝ ∪ Schoenflies.inside (F.boundary ℝ) := by
  rfl

/-- Removing the literal boundary from the closed region leaves exactly the
open bounded Jordan side.  No simplicity hypothesis is needed because both
sets use the same component-boundedness predicate by definition. -/
theorem enclosedRegion_diff_boundary_eq_inside {n : ℕ} (F : Polygon E n) :
    enclosedRegion F \ F.boundary ℝ =
      Schoenflies.inside (F.boundary ℝ) := by
  rw [enclosedRegion_eq_boundary_union_inside]
  ext x
  simp only [Set.mem_diff, Set.mem_union, Schoenflies.mem_inside_iff,
    Set.mem_compl_iff]
  tauto

/-- Once separation is known, the MathLab closed region is the closure of
the unique bounded open Jordan side. -/
theorem enclosedRegion_eq_closure_inside {n : ℕ} (F : Polygon E n)
    (hSep : Schoenflies.IsSeparating (F.boundary ℝ)) :
    enclosedRegion F = closure (Schoenflies.inside (F.boundary ℝ)) := by
  rw [enclosedRegion_eq_boundary_union_inside]
  rw [(Schoenflies.IsRegionOf.inside (F.boundary ℝ)).closure_eq hSep]
  exact Set.union_comm _ _

#print axioms isJordanCurve_boundary
#print axioms isSeparating_boundary
#print axioms isSeparating_boundary_of_three_le
#print axioms enclosedRegion_diff_boundary_eq_inside
#print axioms enclosedRegion_eq_closure_inside

end MathLab.PolygonRearrangement.PolygonJordanBridgeScratch
