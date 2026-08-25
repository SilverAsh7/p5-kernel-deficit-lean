/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.CoordinatePairBridgeScratch
import MathLab.Geometry.PolygonWindingOrientationScratch

/-!
# Project polygon bridge to the arbitrary-real winding core

This module identifies a production `Polygon E (m+3)` with the `ZMod`-indexed
ordinary-pair cycle used by the generic winding/Green development.  Both the
literal finite union of segments and the signed shoelace value are preserved
exactly.
-/

open Set
open scoped BigOperators

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonWindingProjectBridgeScratch

open CoordinatePairBridgeScratch
open PolygonWindingOrientationScratch
open PolygonWindingOrientationScratch.RealCycle

private def zmodFin {N : ℕ} [NeZero N] (i : ZMod N) : Fin N :=
  ⟨i.val, ZMod.val_lt i⟩

private def zmodFinEquiv {N : ℕ} [NeZero N] : ZMod N ≃ Fin N where
  toFun := zmodFin
  invFun := fun i => ((i.val : ℕ) : ZMod N)
  left_inv i := by
    apply ZMod.val_injective N
    simp [zmodFin]
  right_inv i := by
    apply Fin.ext
    exact ZMod.val_cast_of_lt i.isLt

@[simp] private theorem zmodFin_natCast {N : ℕ} [NeZero N] (i : Fin N) :
    zmodFin ((i.val : ℕ) : ZMod N) = i := by
  exact zmodFinEquiv.apply_symm_apply i

@[simp] private theorem zmodFin_add_one {m : ℕ} (i : ZMod (m + 3)) :
    zmodFin (i + 1) = finRotate (m + 3) (zmodFin i) := by
  letI : Fact (1 < m + 3) := ⟨by omega⟩
  apply Fin.ext
  simp only [zmodFin, ZMod.val_add, ZMod.val_one, finRotate_apply,
    Fin.val_add, Fin.val_one]

/-- A production polygon read as an arbitrary-real pair-coordinate cycle. -/
def ofPolygon {m : ℕ} (F : Polygon E (m + 3)) : RealCycle where
  n := m + 3
  pos := by omega
  vert i := coords (F (zmodFin i))

@[simp] theorem ofPolygon_n {m : ℕ} (F : Polygon E (m + 3)) :
    (ofPolygon F).n = m + 3 := rfl

@[simp] theorem ofPolygon_vert {m : ℕ} (F : Polygon E (m + 3))
    (i : ZMod (m + 3)) :
    (ofPolygon F).vert i = coords (F (zmodFin i)) := rfl

/-- The pair-coordinate winding boundary is exactly the coordinate image of
the production polygon boundary. -/
theorem ofPolygon_boundary_eq_image {m : ℕ} (F : Polygon E (m + 3)) :
    (ofPolygon F).boundary = coords '' F.boundary ℝ := by
  change (⋃ i : ZMod (m + 3),
      segment ℝ (coords (F (zmodFin i)))
        (coords (F (zmodFin (i + 1))))) = coords '' F.boundary ℝ
  apply Set.Subset.antisymm
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    have hi' : x ∈ coords '' segment ℝ (F (zmodFin i))
        (F (finRotate (m + 3) (zmodFin i))) := by
      rw [image_coords_segment]
      simpa only [zmodFin_add_one] using hi
    rcases hi' with ⟨y, hy, rfl⟩
    refine ⟨y, ?_, rfl⟩
    apply Set.mem_iUnion_of_mem (zmodFin i)
    simpa only [Polygon.edgeSet, affineSegment_eq_segment] using hy
  · rintro x ⟨y, hy, rfl⟩
    rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
    apply Set.mem_iUnion_of_mem ((i.val : ℕ) : ZMod (m + 3))
    have hi' : coords y ∈ coords '' segment ℝ (F i)
        (F (finRotate (m + 3) i)) := ⟨y, by
          simpa only [Polygon.edgeSet, affineSegment_eq_segment] using hi, rfl⟩
    rw [image_coords_segment] at hi'
    simpa only [zmodFin_natCast, zmodFin_add_one] using hi'

/-- The generic pair-coordinate shoelace is exactly the production signed
area, with no reversal or normalization factor. -/
theorem ofPolygon_shoelace_eq_signedArea {m : ℕ}
    (F : Polygon E (m + 3)) :
    (ofPolygon F).shoelace = signedArea F := by
  have hreindex :
      (∑ i : ZMod (m + 3),
        PlanarArea.det2 (F (zmodFin i))
          (F (finRotate (m + 3) (zmodFin i)))) =
      ∑ j : Fin (m + 3),
        PlanarArea.det2 (F j) (F (finRotate (m + 3) j)) := by
    exact Equiv.sum_comp zmodFinEquiv
      (fun j : Fin (m + 3) =>
        PlanarArea.det2 (F j) (F (finRotate (m + 3) j)))
  change ((∑ i : ZMod (m + 3),
      RealCycle.cross (coords (F (zmodFin i)))
        (coords (F (zmodFin (i + 1))))) / 2) =
      (1 / 2 : ℝ) * ∑ i : Fin (m + 3),
        PlanarArea.det2 (F i) (F (finRotate (m + 3) i))
  rw [show (∑ i : ZMod (m + 3),
      RealCycle.cross (coords (F (zmodFin i)))
        (coords (F (zmodFin (i + 1))))) =
      ∑ i : ZMod (m + 3),
        PlanarArea.det2 (F (zmodFin i))
          (F (finRotate (m + 3) (zmodFin i))) by
    apply Finset.sum_congr rfl
    intro i _
    simp only [zmodFin_add_one, RealCycle.cross]
    exact pairCross_eq_det2 _ _]
  rw [hreindex]
  ring

#print axioms ofPolygon_boundary_eq_image
#print axioms ofPolygon_shoelace_eq_signedArea

end MathLab.PolygonRearrangement.PolygonWindingProjectBridgeScratch
