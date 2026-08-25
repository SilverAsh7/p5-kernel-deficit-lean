/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonDirectionalLocalLeftScratch
import Mathlib.Data.List.OffDiag

/-!
# A support direction separating every listed polygon vertex

A finite injective vertex family admits a determinant-height direction on
which all vertex heights are distinct.  This supplies a unique strict support
vertex and a positive gap for the support-line truncation used in the final
hull-orientation anchor.
-/

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonGenericSupportDirectionScratch

/-- A direction can be chosen so that determinant height is injective on all
listed vertices, not merely nonconstant along polygon edges. -/
theorem exists_direction_vertexHeight_injective {n : ℕ}
    (F : Polygon E n) (hF : Function.Injective F.vertices) :
    ∃ u : E, Schoenflies.Plane.IsDirection u ∧
      Function.Injective (fun i : Fin n => Schoenflies.hgt u (F i)) := by
  let source : List (Fin n) := List.finRange n
  let pairs : List (Fin n × Fin n) := source.offDiag
  let pieces : List Schoenflies.Piece :=
    pairs.map fun ij => (F ij.1, F ij.2)
  have hsource : source.Nodup := by
    simpa only [source] using List.nodup_finRange n
  have hnd : ∀ P ∈ pieces, P.Nondeg := by
    intro P hP
    obtain ⟨ij, hij, rfl⟩ := List.mem_map.mp hP
    have hijne : ij.1 ≠ ij.2 :=
      (hsource.mem_offDiag.mp (by simpa only [pairs] using hij)).2.2
    exact hF.ne hijne
  obtain ⟨u, hu, hlevels⟩ :=
    Schoenflies.exists_direction_hgt_ne pieces hnd
  refine ⟨u, hu, ?_⟩
  intro i j hijHeight
  by_contra hij
  have hi : i ∈ source := by simp [source]
  have hj : j ∈ source := by simp [source]
  have hijPair : (i, j) ∈ pairs := by
    dsimp only [pairs]
    exact hsource.mem_offDiag.mpr ⟨hi, hj, hij⟩
  have hijPiece : (F i, F j) ∈ pieces := by
    exact List.mem_map.mpr ⟨(i, j), hijPair, rfl⟩
  exact hlevels (F i, F j) hijPiece hijHeight

/-- With at least one vertex, the separating direction has a unique strict
global height minimum. -/
theorem exists_direction_strictGlobalMinimum {n : ℕ}
    (F : Polygon E n) (hn : 0 < n)
    (hF : Function.Injective F.vertices) :
    ∃ (u : E) (i : Fin n),
      Schoenflies.Plane.IsDirection u ∧
      (∀ j : Fin n,
        Schoenflies.hgt u (F i) ≤ Schoenflies.hgt u (F j)) ∧
      (∀ j : Fin n, j ≠ i →
        Schoenflies.hgt u (F i) < Schoenflies.hgt u (F j)) := by
  obtain ⟨u, hu, hinj⟩ :=
    exists_direction_vertexHeight_injective F hF
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨i, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin n => Schoenflies.hgt u (F j))
    ⟨i₀, Finset.mem_univ i₀⟩
  refine ⟨u, i, hu, fun j => hmin j (Finset.mem_univ j), ?_⟩
  intro j hji
  exact lt_of_le_of_ne (hmin j (Finset.mem_univ j))
    (fun h => hji (hinj h.symm))

#print axioms exists_direction_vertexHeight_injective
#print axioms exists_direction_strictGlobalMinimum

end MathLab.PolygonRearrangement.PolygonGenericSupportDirectionScratch
