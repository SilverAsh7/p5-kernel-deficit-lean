/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.CoordinatePairBridgeScratch
import Schoenflies.PrePolygonSep
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Coordinate transport of the two polygon-complement components

The vendored Jordan theorem names the bounded and unbounded components in
`E = EuclideanSpace ℝ (Fin 2)`, while the generic winding calculation uses
ordinary pairs `ℝ × ℝ`.  This module transports exactly the component facts
needed by the Green/sign argument through the coordinate homeomorphism.
-/

open Bornology Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonOrientationComponentBridgeScratch

open CoordinatePairBridgeScratch

/-- The bounded Jordan component in ordinary pair coordinates. -/
def pairInside (C : Set E) : Set (ℝ × ℝ) :=
  coords '' Schoenflies.inside C

/-- The unbounded Jordan component in ordinary pair coordinates. -/
def pairOutside (C : Set E) : Set (ℝ × ℝ) :=
  coords '' Schoenflies.outside C

theorem pairInside_union_pairOutside (C : Set E) :
    pairInside C ∪ pairOutside C = (coords '' C)ᶜ := by
  rw [pairInside, pairOutside, ← Set.image_union,
    Schoenflies.inside_union_outside]
  apply Set.image_compl_eq
  constructor
  · intro x y hxy
    rw [← ofCoords_coords x, hxy, ofCoords_coords]
  · intro p
    exact ⟨ofCoords p, coords_ofCoords p⟩

theorem disjoint_pairInside_pairOutside (C : Set E) :
    Disjoint (pairInside C) (pairOutside C) := by
  exact Set.disjoint_image_of_injective coordsHomeomorph.injective
    Schoenflies.disjoint_inside_outside

theorem isConnected_pairInside {C : Set E}
    (hSep : Schoenflies.IsSeparating C) :
    IsConnected (pairInside C) := by
  exact hSep.isConnected_inside.image coords coordsHomeomorph.continuous.continuousOn

theorem isConnected_pairOutside {C : Set E}
    (hSep : Schoenflies.IsSeparating C) :
    IsConnected (pairOutside C) := by
  exact hSep.isConnected_outside.image coords coordsHomeomorph.continuous.continuousOn

theorem isOpen_pairInside {C : Set E}
    (hSep : Schoenflies.IsSeparating C) :
    IsOpen (pairInside C) := by
  exact coordsHomeomorph.isOpenMap _ hSep.isOpen_inside

theorem isOpen_pairOutside {C : Set E}
    (hSep : Schoenflies.IsSeparating C) :
    IsOpen (pairOutside C) := by
  exact coordsHomeomorph.isOpenMap _ hSep.isOpen_outside

/-- The coordinate linear equivalence and its inverse preserve bounded sets. -/
theorem isBounded_pairInside {C : Set E}
    (hSep : Schoenflies.IsSeparating C) :
    IsBounded (pairInside C) := by
  exact (coordsLinearEquiv.toContinuousLinearEquiv.lipschitz.isBounded_image
    hSep.isBounded_inside)

theorem not_isBounded_pairOutside {C : Set E}
    (hSep : Schoenflies.IsSeparating C) :
    ¬ IsBounded (pairOutside C) := by
  intro hbounded
  have hinv :=
    coordsLinearEquiv.toContinuousLinearEquiv.symm.lipschitz.isBounded_image hbounded
  have hrecover : ofCoords '' pairOutside C = Schoenflies.outside C := by
    ext x
    constructor
    · rintro ⟨p, ⟨y, hy, rfl⟩, rfl⟩
      simpa only [ofCoords_coords] using hy
    · intro hx
      exact ⟨coords x, ⟨x, hx, rfl⟩, ofCoords_coords x⟩
  exact hSep.not_isBounded_outside (hrecover ▸ hinv)

#print axioms pairInside_union_pairOutside
#print axioms disjoint_pairInside_pairOutside
#print axioms isConnected_pairInside
#print axioms isConnected_pairOutside
#print axioms isOpen_pairInside
#print axioms isOpen_pairOutside
#print axioms isBounded_pairInside
#print axioms not_isBounded_pairOutside

end MathLab.PolygonRearrangement.PolygonOrientationComponentBridgeScratch
