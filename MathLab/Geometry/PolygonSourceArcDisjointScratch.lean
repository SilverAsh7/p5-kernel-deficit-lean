/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonHullRadialSpokeScratch

/-!
# Disjoint separated arcs of a simple polygon

Two forward polygon arcs whose literal edge-index intervals are separated by
at least one vertex are disjoint.  This is the source-side input needed when
two nonincident extreme-to-extreme boundary arcs are extended to radial
crosscuts.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonSourceArcDisjointScratch

/-- Two nonwrapping edge intervals `[0,k)` and `[r,r+l)` of a `PrePolygon`
are disjoint when the first interval ends strictly before the second begins.
The strict final bound ensures that every endpoint index occurring in the
proof is represented below the modulus. -/
theorem disjoint_arc_zero_arc_of_separated {m k r l : ℕ}
    (P : Schoenflies.PrePolygon m) (hsep : k < r)
    (hend : r + l < m + 3) :
    Disjoint (P.arc 0 k) (P.arc (r : ZMod (m + 3)) l) := by
  rw [Set.disjoint_left]
  intro z hzA hzB
  obtain ⟨s, hs, hzs⟩ := Schoenflies.PrePolygon.mem_arc_iff.mp hzA
  obtain ⟨t, ht, hzt⟩ := Schoenflies.PrePolygon.mem_arc_iff.mp hzB
  have hsN : s < m + 3 := by omega
  have hsSuccN : s + 1 < m + 3 := by omega
  have hrtN : r + t < m + 3 := by omega
  have hrtSuccN : r + t + 1 < m + 3 := by omega
  have hzeroS : (0 : ZMod (m + 3)) + (s : ZMod (m + 3)) = s := by
    simp
  rw [hzeroS] at hzs
  have hshiftT : (r : ZMod (m + 3)) + (t : ZMod (m + 3)) =
      ((r + t : ℕ) : ZMod (m + 3)) := by
    push_cast
    ring
  rw [hshiftT] at hzt
  have hij : (s : ZMod (m + 3)) ≠ ((r + t : ℕ) : ZMod (m + 3)) := by
    intro heq
    have := Schoenflies.ClosedPolygon.natCast_inj hsN hrtN heq
    omega
  have hA := P.edges_meet _ _ hij (Set.mem_inter hzs hzt)
  have hB := P.edges_meet _ _ hij.symm (Set.mem_inter hzt hzs)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · have heq := P.vertex_inj (hA.symm.trans hB)
    exact hij heq
  · have hcast : (s : ZMod (m + 3)) =
        ((r + t + 1 : ℕ) : ZMod (m + 3)) := by
      have heq := P.vertex_inj (hA.symm.trans hB)
      simpa only [Nat.cast_add, Nat.cast_one] using heq
    have := Schoenflies.ClosedPolygon.natCast_inj hsN hrtSuccN hcast
    omega
  · have hcast : ((s + 1 : ℕ) : ZMod (m + 3)) =
        ((r + t : ℕ) : ZMod (m + 3)) := by
      have heq := P.vertex_inj (hA.symm.trans hB)
      simpa only [Nat.cast_add, Nat.cast_one] using heq
    have := Schoenflies.ClosedPolygon.natCast_inj hsSuccN hrtN hcast
    omega
  · have hcast : ((s + 1 : ℕ) : ZMod (m + 3)) =
        ((r + t + 1 : ℕ) : ZMod (m + 3)) := by
      have heq := P.vertex_inj (hA.symm.trans hB)
      simpa only [Nat.cast_add, Nat.cast_one] using heq
    have := Schoenflies.ClosedPolygon.natCast_inj hsSuccN hrtSuccN hcast
    omega

#print axioms disjoint_arc_zero_arc_of_separated

end MathLab.PolygonRearrangement.PolygonSourceArcDisjointScratch
