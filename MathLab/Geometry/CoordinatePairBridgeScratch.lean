/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonRearrangement
import Mathlib

/-!
# Coordinate bridge between `E` and `ℝ × ℝ`

The winding development uses ordinary pairs while the production polygon
development uses `EuclideanSpace ℝ (Fin 2)`.  This file records the exact
coordinate homeomorphism and the affine/determinant identities needed to move
segments, polygon boundaries, and shoelace sums between the two presentations.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.CoordinatePairBridgeScratch

/-- Read the two coordinates of a production point as an ordinary pair. -/
def coords (x : E) : ℝ × ℝ := (x 0, x 1)

/-- Build a production point from an ordinary coordinate pair. -/
def ofCoords (p : ℝ × ℝ) : E := !₂[p.1, p.2]

@[simp] theorem coords_fst (x : E) : (coords x).1 = x 0 := rfl

@[simp] theorem coords_snd (x : E) : (coords x).2 = x 1 := rfl

@[simp] theorem ofCoords_zero (p : ℝ × ℝ) : ofCoords p 0 = p.1 := by
  simp [ofCoords]

@[simp] theorem ofCoords_one (p : ℝ × ℝ) : ofCoords p 1 = p.2 := by
  simp [ofCoords]

@[simp] theorem coords_ofCoords (p : ℝ × ℝ) : coords (ofCoords p) = p := by
  ext <;> simp [coords]

@[simp] theorem ofCoords_coords (x : E) : ofCoords (coords x) = x := by
  ext i
  fin_cases i <;> simp [coords]

/-- The coordinate identification as a linear equivalence. -/
def coordsLinearEquiv : E ≃ₗ[ℝ] ℝ × ℝ where
  toFun := coords
  invFun := ofCoords
  left_inv := ofCoords_coords
  right_inv := coords_ofCoords
  map_add' := by
    intro x y
    ext <;> rfl
  map_smul' := by
    intro t x
    ext <;> rfl

/-- The same identification as an affine equivalence. -/
def coordsAffineEquiv : E ≃ᵃ[ℝ] ℝ × ℝ := coordsLinearEquiv.toAffineEquiv

/-- The coordinate identification as a genuine homeomorphism. -/
def coordsHomeomorph : E ≃ₜ ℝ × ℝ where
  toFun := coords
  invFun := ofCoords
  left_inv := ofCoords_coords
  right_inv := coords_ofCoords
  continuous_toFun := by
    exact (PiLp.continuous_apply (p := 2)
      (β := fun _ : Fin 2 => ℝ) (0 : Fin 2)).prodMk
      (PiLp.continuous_apply (p := 2)
        (β := fun _ : Fin 2 => ℝ) (1 : Fin 2))
  continuous_invFun := by
    change Continuous (fun p : ℝ × ℝ =>
      WithLp.toLp 2 ![p.1, p.2])
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd)

@[simp] theorem coords_zero : coords (0 : E) = 0 := by
  ext <;> rfl

@[simp] theorem coords_add (x y : E) : coords (x + y) = coords x + coords y := by
  ext <;> rfl

@[simp] theorem coords_sub (x y : E) : coords (x - y) = coords x - coords y := by
  ext <;> rfl

@[simp] theorem coords_smul (t : ℝ) (x : E) : coords (t • x) = t • coords x := by
  ext <;> rfl

@[simp] theorem ofCoords_zero' : ofCoords (0 : ℝ × ℝ) = 0 := by
  ext i
  fin_cases i <;> simp [ofCoords]

@[simp] theorem ofCoords_add (p q : ℝ × ℝ) :
    ofCoords (p + q) = ofCoords p + ofCoords q := by
  ext i
  fin_cases i <;> simp [ofCoords]

@[simp] theorem ofCoords_sub (p q : ℝ × ℝ) :
    ofCoords (p - q) = ofCoords p - ofCoords q := by
  ext i
  fin_cases i <;> simp [ofCoords]

@[simp] theorem ofCoords_smul (t : ℝ) (p : ℝ × ℝ) :
    ofCoords (t • p) = t • ofCoords p := by
  ext i
  fin_cases i <;> simp [ofCoords]

/-- The pair determinant is literally the production determinant in the
coordinate presentation. -/
theorem pairCross_eq_det2 (u v : E) :
    (coords u).1 * (coords v).2 - (coords u).2 * (coords v).1 =
      PlanarArea.det2 u v := by
  rfl

/-- Coordinate transport commutes with affine line parametrisation. -/
theorem coords_lineMap (a b : E) (t : ℝ) :
    coords (AffineMap.lineMap a b t) =
      AffineMap.lineMap (coords a) (coords b) t := by
  ext <;>
    simp [coords, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]

/-- Coordinate transport maps each closed segment exactly to the
corresponding pair-coordinate segment. -/
theorem image_coords_segment (a b : E) :
    coords '' segment ℝ a b = segment ℝ (coords a) (coords b) := by
  simpa [coordsAffineEquiv, coordsLinearEquiv] using
    (image_segment ℝ coordsAffineEquiv.toAffineMap a b)

/-- Inverse coordinate transport maps each closed segment exactly back to
the production segment. -/
theorem image_ofCoords_segment (p q : ℝ × ℝ) :
    ofCoords '' segment ℝ p q = segment ℝ (ofCoords p) (ofCoords q) := by
  change (coordsAffineEquiv.symm : ℝ × ℝ → E) '' segment ℝ p q =
    segment ℝ (coordsAffineEquiv.symm p) (coordsAffineEquiv.symm q)
  exact image_segment ℝ coordsAffineEquiv.symm.toAffineMap p q

#print axioms coordsHomeomorph
#print axioms pairCross_eq_det2
#print axioms image_coords_segment
#print axioms image_ofCoords_segment

end MathLab.PolygonRearrangement.CoordinatePairBridgeScratch
