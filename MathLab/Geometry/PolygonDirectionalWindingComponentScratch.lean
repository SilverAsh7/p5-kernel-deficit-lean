/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonDirectionCoordinateScratch
import MathLab.Geometry.PolygonWindingComponentSelectionScratch

/-!
# Jordan components in a direction-adapted winding frame

This module transports the bounded and unbounded complementary components
through `directionHomeomorph` and packages them for the coordinate-independent
Green/sign selector.
-/

open Bornology Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonDirectionalWindingComponentScratch

open PolygonDirectionCoordinateScratch
open PolygonWindingOrientationScratch
open PolygonWindingComponentSelectionScratch

/-- The bounded Jordan component in a direction-adapted pair frame. -/
def directionInside (u : E) (C : Set E) : Set (ℝ × ℝ) :=
  directionCoords u '' Schoenflies.inside C

/-- The unbounded Jordan component in a direction-adapted pair frame. -/
def directionOutside (u : E) (C : Set E) : Set (ℝ × ℝ) :=
  directionCoords u '' Schoenflies.outside C

theorem directionInside_union_directionOutside (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (C : Set E) :
    directionInside u C ∪ directionOutside u C =
      (directionCoords u '' C)ᶜ := by
  rw [directionInside, directionOutside, ← Set.image_union,
    Schoenflies.inside_union_outside]
  apply Set.image_compl_eq
  exact (directionHomeomorph u hu).bijective

theorem disjoint_directionInside_directionOutside (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (C : Set E) :
    Disjoint (directionInside u C) (directionOutside u C) := by
  exact Set.disjoint_image_of_injective
    (directionHomeomorph u hu).injective
    Schoenflies.disjoint_inside_outside

theorem isConnected_directionInside {u : E} {C : Set E}
    (hu : Schoenflies.Plane.IsDirection u)
    (hSep : Schoenflies.IsSeparating C) :
    IsConnected (directionInside u C) := by
  exact hSep.isConnected_inside.image (directionCoords u)
    (directionHomeomorph u hu).continuous.continuousOn

theorem isConnected_directionOutside {u : E} {C : Set E}
    (hu : Schoenflies.Plane.IsDirection u)
    (hSep : Schoenflies.IsSeparating C) :
    IsConnected (directionOutside u C) := by
  exact hSep.isConnected_outside.image (directionCoords u)
    (directionHomeomorph u hu).continuous.continuousOn

theorem isOpen_directionInside {u : E} {C : Set E}
    (hu : Schoenflies.Plane.IsDirection u)
    (hSep : Schoenflies.IsSeparating C) :
    IsOpen (directionInside u C) := by
  exact (directionHomeomorph u hu).isOpenMap _ hSep.isOpen_inside

theorem isBounded_directionInside {u : E} {C : Set E}
    (hu : Schoenflies.Plane.IsDirection u)
    (hSep : Schoenflies.IsSeparating C) :
    IsBounded (directionInside u C) := by
  exact (directionLinearEquiv u hu).toContinuousLinearEquiv.lipschitz.isBounded_image
    hSep.isBounded_inside

theorem not_isBounded_directionOutside {u : E} {C : Set E}
    (hu : Schoenflies.Plane.IsDirection u)
    (hSep : Schoenflies.IsSeparating C) :
    ¬ IsBounded (directionOutside u C) := by
  intro hbounded
  have hinv :=
    (directionLinearEquiv u hu).toContinuousLinearEquiv.symm.lipschitz.isBounded_image
      hbounded
  have hrecover : directionOfCoords u '' directionOutside u C =
      Schoenflies.outside C := by
    ext x
    constructor
    · rintro ⟨p, ⟨y, hy, rfl⟩, rfl⟩
      simpa only [directionOfCoords_directionCoords u hu] using hy
    · intro hx
      exact ⟨directionCoords u x, ⟨x, hx, rfl⟩,
        directionOfCoords_directionCoords u hu x⟩
  exact hSep.not_isBounded_outside (hrecover ▸ hinv)

/-- Directional Jordan components satisfy the exact abstract interface for
the Green/sign selector. -/
theorem directionComponentData (P : RealCycle) (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (C : Set E)
    (hBoundary : P.boundary = directionCoords u '' C)
    (hSep : Schoenflies.IsSeparating C) :
    WindingComponentData P (directionInside u C) (directionOutside u C) where
  union_eq := by
    rw [directionInside_union_directionOutside u hu C, ← hBoundary]
  disjoint := disjoint_directionInside_directionOutside u hu C
  inside_connected := isConnected_directionInside hu hSep
  outside_connected := isConnected_directionOutside hu hSep
  inside_open := isOpen_directionInside hu hSep
  inside_bounded := isBounded_directionInside hu hSep
  outside_unbounded := not_isBounded_directionOutside hu hSep

/-- The canonical direction-adapted cycle of a pre-polygon carries the
directional Jordan component package. -/
theorem ofPrePolygonDirection_componentData {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (hu : Schoenflies.Plane.IsDirection u) :
    WindingComponentData (ofPrePolygonDirection P u)
      (directionInside u P.carrier) (directionOutside u P.carrier) := by
  exact directionComponentData (ofPrePolygonDirection P u) u hu P.carrier
    (ofPrePolygonDirection_boundary_eq_image P u hu)
    P.isSeparating_carrier

#print axioms directionInside_union_directionOutside
#print axioms isBounded_directionInside
#print axioms not_isBounded_directionOutside
#print axioms directionComponentData
#print axioms ofPrePolygonDirection_componentData

end MathLab.PolygonRearrangement.PolygonDirectionalWindingComponentScratch
