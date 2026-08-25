/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonWindingOrientationScratch
import MathLab.Geometry.PolygonJordanBridgeScratch
import Schoenflies.PrePolygonSep

/-!
# An oriented coordinate frame adapted to a polygon

For a unit direction `u`, the coordinates
`x ↦ (⟪u, x⟫, det u x)` form an orientation-preserving orthonormal frame.
The second coordinate is exactly Schoenflies' `hgt u x`.  Thus a direction
chosen by `PrePolygon.exists_direction_pieces` makes every polygon edge
nonhorizontal in this frame while preserving determinants and distances.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonDirectionCoordinateScratch

open PolygonWindingOrientationScratch
open PolygonWindingOrientationScratch.RealCycle

/-- Coordinates in the positively oriented orthonormal frame `(u, perp u)`. -/
def directionCoords (u x : E) : ℝ × ℝ :=
  (inner ℝ u x, Schoenflies.Plane.det u x)

/-- Reconstruction from coordinates in the frame `(u, perp u)`. -/
def directionOfCoords (u : E) (p : ℝ × ℝ) : E :=
  p.1 • u + p.2 • Schoenflies.Plane.perp u

@[simp] theorem directionCoords_fst (u x : E) :
    (directionCoords u x).1 = inner ℝ u x := rfl

@[simp] theorem directionCoords_snd (u x : E) :
    (directionCoords u x).2 = Schoenflies.hgt u x := rfl

@[simp] theorem directionOfCoords_directionCoords (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (x : E) :
    directionOfCoords u (directionCoords u x) = x := by
  simpa [directionOfCoords, directionCoords, Schoenflies.Plane.coordAlong,
    Schoenflies.Plane.coordAcross] using
      (Schoenflies.Plane.frame_decomp hu (0 : E) x).symm

@[simp] theorem directionCoords_directionOfCoords (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (p : ℝ × ℝ) :
    directionCoords u (directionOfCoords u p) = p := by
  ext
  · simp [directionCoords, directionOfCoords, inner_add_right,
      real_inner_smul_right, hu.norm]
  · simp [directionCoords, directionOfCoords,
      Schoenflies.Plane.det_add_right, hu.norm]

/-- The oriented frame as a linear equivalence. -/
def directionLinearEquiv (u : E) (hu : Schoenflies.Plane.IsDirection u) :
    E ≃ₗ[ℝ] ℝ × ℝ where
  toFun := directionCoords u
  invFun := directionOfCoords u
  left_inv := directionOfCoords_directionCoords u hu
  right_inv := directionCoords_directionOfCoords u hu
  map_add' := by
    intro x y
    ext
    · simp [directionCoords, inner_add_right]
    · simp [directionCoords, Schoenflies.Plane.det_add_right]
  map_smul' := by
    intro t x
    ext
    · simp [directionCoords, real_inner_smul_right]
    · simp [directionCoords]

/-- The oriented frame as a homeomorphism. -/
def directionHomeomorph (u : E) (hu : Schoenflies.Plane.IsDirection u) :
    E ≃ₜ ℝ × ℝ :=
  (directionLinearEquiv u hu).toContinuousLinearEquiv.toHomeomorph

/-- The same frame as an affine equivalence, for segment transport. -/
def directionAffineEquiv (u : E) (hu : Schoenflies.Plane.IsDirection u) :
    E ≃ᵃ[ℝ] ℝ × ℝ :=
  (directionLinearEquiv u hu).toAffineEquiv

@[simp] theorem directionCoords_zero (u : E) :
    directionCoords u 0 = 0 := by
  ext <;> simp [directionCoords, Schoenflies.Plane.det]

@[simp] theorem directionCoords_add (u x y : E) :
    directionCoords u (x + y) = directionCoords u x + directionCoords u y := by
  ext
  · simp [directionCoords, inner_add_right]
  · simp [directionCoords, Schoenflies.Plane.det_add_right]

@[simp] theorem directionCoords_sub (u x y : E) :
    directionCoords u (x - y) = directionCoords u x - directionCoords u y := by
  ext
  · simp [directionCoords, inner_sub_right]
  · simp [directionCoords, Schoenflies.Plane.det, sub_eq_add_neg]
    ring

@[simp] theorem directionCoords_smul (u : E) (t : ℝ) (x : E) :
    directionCoords u (t • x) = t • directionCoords u x := by
  ext
  · simp [directionCoords, real_inner_smul_right]
  · simp [directionCoords, Schoenflies.Plane.det]
    ring

/-- The adapted frame preserves the positive orientation form. -/
theorem directionCoords_cross (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (x y : E) :
    PolygonWindingOrientationScratch.RealCycle.cross
        (directionCoords u x) (directionCoords u y) =
      PlanarArea.det2 x y := by
  have hnorm : u 0 * u 0 + u 1 * u 1 = 1 := by
    have h := hu.norm
    rw [EuclideanSpace.norm_eq] at h
    have h2 : Real.sqrt (∑ i, ‖u i‖ ^ 2) ^ 2 = (1 : ℝ) ^ 2 := by
      rw [h]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)] at h2
    simpa [Fin.sum_univ_two, sq_abs, pow_two] using h2
  simp only [PolygonWindingOrientationScratch.RealCycle.cross,
    directionCoords, Schoenflies.Plane.det, PlanarArea.det2,
    Schoenflies.Plane.inner_eq]
  linear_combination (x 0 * y 1 - x 1 * y 0) * hnorm

/-- The image of a closed segment is the corresponding pair-coordinate
segment. -/
theorem image_directionCoords_segment (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (a b : E) :
    directionCoords u '' segment ℝ a b =
      segment ℝ (directionCoords u a) (directionCoords u b) := by
  simpa [directionAffineEquiv, directionLinearEquiv] using
    (image_segment ℝ (directionAffineEquiv u hu).toAffineMap a b)

/-- The image of an open segment is the corresponding pair-coordinate open
segment. -/
theorem image_directionCoords_openSegment (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (a b : E) :
    directionCoords u '' openSegment ℝ a b =
      openSegment ℝ (directionCoords u a) (directionCoords u b) := by
  simpa [directionAffineEquiv, directionLinearEquiv] using
    (image_openSegment ℝ (directionAffineEquiv u hu).toAffineMap a b)

/-- The inverse frame maps pair-coordinate segments back to the original
segments. -/
theorem image_directionOfCoords_segment (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (p q : ℝ × ℝ) :
    directionOfCoords u '' segment ℝ p q =
      segment ℝ (directionOfCoords u p) (directionOfCoords u q) := by
  change ((directionAffineEquiv u hu).symm : ℝ × ℝ → E) ''
      segment ℝ p q =
    segment ℝ ((directionAffineEquiv u hu).symm p)
      ((directionAffineEquiv u hu).symm q)
  exact image_segment ℝ (directionAffineEquiv u hu).symm.toAffineMap p q

/-! ## Direction-adapted winding cycles -/

/-- A pre-polygon read in a positively oriented frame whose vertical axis is
Schoenflies' chosen crossing-height direction. -/
def ofPrePolygonDirection {m : ℕ} (P : Schoenflies.PrePolygon m)
    (u : E) : RealCycle where
  n := m + 3
  pos := by omega
  vert i := directionCoords u (P.vertex i)

@[simp] theorem ofPrePolygonDirection_n {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E) :
    (ofPrePolygonDirection P u).n = m + 3 := rfl

@[simp] theorem ofPrePolygonDirection_vert {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E) (i : ZMod (m + 3)) :
    (ofPrePolygonDirection P u).vert i = directionCoords u (P.vertex i) := rfl

/-- The direction-adapted winding boundary is exactly the frame image of the
pre-polygon carrier. -/
theorem ofPrePolygonDirection_boundary_eq_image {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (hu : Schoenflies.Plane.IsDirection u) :
    (ofPrePolygonDirection P u).boundary =
      directionCoords u '' P.carrier := by
  change (⋃ i : ZMod (m + 3),
      segment ℝ (directionCoords u (P.vertex i))
        (directionCoords u (P.vertex (i + 1)))) =
    directionCoords u '' P.carrier
  apply Set.Subset.antisymm
  · intro q hq
    rcases Set.mem_iUnion.mp hq with ⟨i, hi⟩
    have hi' : q ∈ directionCoords u ''
        segment ℝ (P.vertex i) (P.vertex (i + 1)) := by
      rw [image_directionCoords_segment u hu]
      exact hi
    rcases hi' with ⟨x, hx, rfl⟩
    exact ⟨x, Set.mem_iUnion_of_mem i hx, rfl⟩
  · rintro q ⟨x, hx, rfl⟩
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    apply Set.mem_iUnion_of_mem i
    rw [← image_directionCoords_segment u hu]
    exact ⟨x, hi, rfl⟩

/-- The pre-polygon's shoelace sum before choosing coordinates. -/
def prePolygonShoelace {m : ℕ} (P : Schoenflies.PrePolygon m) : ℝ :=
  (∑ i : ZMod (m + 3),
    PlanarArea.det2 (P.vertex i) (P.vertex (i + 1))) / 2

/-- An oriented unit-frame change preserves the pre-polygon shoelace. -/
theorem ofPrePolygonDirection_shoelace {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (hu : Schoenflies.Plane.IsDirection u) :
    (ofPrePolygonDirection P u).shoelace = prePolygonShoelace P := by
  unfold RealCycle.shoelace prePolygonShoelace
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact directionCoords_cross u hu _ _

/-- The chosen height direction makes every edge of the adapted real cycle
nonhorizontal. -/
theorem ofPrePolygonDirection_snd_ne {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (hL : ∀ Q ∈ P.pieces, Schoenflies.hgt u Q.1 ≠ Schoenflies.hgt u Q.2) :
    ∀ i : ZMod (m + 3),
      ((ofPrePolygonDirection P u).vert i).2 ≠
        ((ofPrePolygonDirection P u).vert
          ((i + 1 : ZMod (m + 3)))).2 := by
  intro i
  simpa only [ofPrePolygonDirection_vert, directionCoords_snd] using
    hL (P.vertex i, P.vertex (i + 1)) (P.mem_pieces i)

/-- Every pre-polygon admits one positive unit frame in which all of its
edges are nonhorizontal. -/
theorem exists_direction_nonhorizontal {m : ℕ}
    (P : Schoenflies.PrePolygon m) :
    ∃ u : E, Schoenflies.Plane.IsDirection u ∧
      ∀ i : ZMod (m + 3),
        ((ofPrePolygonDirection P u).vert i).2 ≠
          ((ofPrePolygonDirection P u).vert
            ((i + 1 : ZMod (m + 3)))).2 := by
  obtain ⟨u, hu, hL⟩ := P.exists_direction_pieces
  exact ⟨u, hu, ofPrePolygonDirection_snd_ne P u hL⟩

/-! ## Production-polygon specialization -/

private def directionZmodFin {N : ℕ} [NeZero N] (i : ZMod N) : Fin N :=
  ⟨i.val, ZMod.val_lt i⟩

private def directionZmodFinEquiv {N : ℕ} [NeZero N] : ZMod N ≃ Fin N where
  toFun := directionZmodFin
  invFun := fun i => ((i.val : ℕ) : ZMod N)
  left_inv i := by
    apply ZMod.val_injective N
    simp [directionZmodFin]
  right_inv i := by
    apply Fin.ext
    exact ZMod.val_cast_of_lt i.isLt

@[simp] private theorem directionZmodFin_add_one {m : ℕ}
    (i : ZMod (m + 3)) :
    directionZmodFin (i + 1) =
      finRotate (m + 3) (directionZmodFin i) := by
  letI : Fact (1 < m + 3) := ⟨by omega⟩
  apply Fin.ext
  simp only [directionZmodFin, ZMod.val_add, ZMod.val_one,
    finRotate_apply, Fin.val_add, Fin.val_one]

@[simp] private theorem toPrePolygon_vertex_directionZmodFin {m : ℕ}
    (F : Polygon E (m + 3)) (hInjective hEdges)
    (i : ZMod (m + 3)) :
    (PolygonJordanBridgeScratch.toPrePolygon F hInjective hEdges).vertex i =
      F (directionZmodFin i) := by
  rfl

/-- The abstract pre-polygon shoelace is exactly the production signed area
for the canonical `Fin`/`ZMod` presentation. -/
theorem prePolygonShoelace_toPrePolygon {m : ℕ}
    (F : Polygon E (m + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j) :
    prePolygonShoelace
        (PolygonJordanBridgeScratch.toPrePolygon F hInjective hEdges) =
      signedArea F := by
  have hreindex :
      (∑ i : ZMod (m + 3),
        PlanarArea.det2 (F (directionZmodFin i))
          (F (finRotate (m + 3) (directionZmodFin i)))) =
      ∑ j : Fin (m + 3),
        PlanarArea.det2 (F j) (F (finRotate (m + 3) j)) := by
    exact Equiv.sum_comp directionZmodFinEquiv
      (fun j : Fin (m + 3) =>
        PlanarArea.det2 (F j) (F (finRotate (m + 3) j)))
  unfold prePolygonShoelace signedArea
  rw [show (∑ i : ZMod (m + 3),
      PlanarArea.det2
        ((PolygonJordanBridgeScratch.toPrePolygon F hInjective hEdges).vertex i)
        ((PolygonJordanBridgeScratch.toPrePolygon F hInjective hEdges).vertex (i + 1))) =
      ∑ i : ZMod (m + 3),
        PlanarArea.det2 (F (directionZmodFin i))
          (F (finRotate (m + 3) (directionZmodFin i))) by
    apply Finset.sum_congr rfl
    intro i _
    rw [toPrePolygon_vertex_directionZmodFin F hInjective hEdges i,
      toPrePolygon_vertex_directionZmodFin F hInjective hEdges (i + 1),
      directionZmodFin_add_one]]
  rw [hreindex]
  ring

/-- In every adapted positive frame, the project polygon's real-cycle
shoelace remains its literal production signed area. -/
theorem ofToPrePolygonDirection_shoelace {m : ℕ}
    (F : Polygon E (m + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j)
    (u : E) (hu : Schoenflies.Plane.IsDirection u) :
    (ofPrePolygonDirection
      (PolygonJordanBridgeScratch.toPrePolygon F hInjective hEdges) u).shoelace =
      signedArea F := by
  rw [ofPrePolygonDirection_shoelace _ u hu,
    prePolygonShoelace_toPrePolygon F hInjective hEdges]

#print axioms directionHomeomorph
#print axioms directionCoords_cross
#print axioms image_directionCoords_segment
#print axioms image_directionCoords_openSegment
#print axioms ofPrePolygonDirection_boundary_eq_image
#print axioms ofPrePolygonDirection_shoelace
#print axioms exists_direction_nonhorizontal
#print axioms prePolygonShoelace_toPrePolygon
#print axioms ofToPrePolygonDirection_shoelace

end MathLab.PolygonRearrangement.PolygonDirectionCoordinateScratch
