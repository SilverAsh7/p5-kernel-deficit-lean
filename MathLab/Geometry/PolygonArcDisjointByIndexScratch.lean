/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonSourceArcDisjointScratch

/-!
# Disjoint polygon arcs from edge-endpoint index separation

This is the index-invariant form of separated-source-arc disjointness.  It
avoids choosing a numerical cut: if every edge used by one arc has both
endpoint indices distinct from both endpoint indices of every edge used by
the other arc, simplicity makes the two arc carriers disjoint.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonArcDisjointByIndexScratch

/-- Distinct chunks of a nested list with nodup flatten are disjoint.  This
is the convenient indexed form of `List.nodup_flatten`. -/
theorem listDisjoint_get_of_nodup_flatten {α : Type*}
    (blocks : List (List α)) (hflat : blocks.flatten.Nodup)
    {i j : Fin blocks.length} (hij : i ≠ j) :
    (blocks.get i).Disjoint (blocks.get j) := by
  have hp : blocks.Pairwise List.Disjoint :=
    (List.nodup_flatten.mp hflat).2
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · exact hp.rel_get_of_lt hijlt
  · exact (hp.rel_get_of_lt hjilt).symm

/-- Two arcs of a `PrePolygon` are disjoint when all four endpoint-index
comparisons are distinct for every pair of their constituent edges. -/
theorem disjoint_arc_of_endpointIndices_ne {m k l : ℕ}
    (P : Schoenflies.PrePolygon m) (a b : ZMod (m + 3))
    (hsep : ∀ (s : ℕ), s < k → ∀ (t : ℕ), t < l →
      a + (s : ZMod (m + 3)) ≠ b + (t : ZMod (m + 3)) ∧
      a + (s : ZMod (m + 3)) ≠ b + (t : ZMod (m + 3)) + 1 ∧
      a + (s : ZMod (m + 3)) + 1 ≠ b + (t : ZMod (m + 3)) ∧
      a + (s : ZMod (m + 3)) + 1 ≠
        b + (t : ZMod (m + 3)) + 1) :
    Disjoint (P.arc a k) (P.arc b l) := by
  rw [Set.disjoint_left]
  intro z hzA hzB
  obtain ⟨s, hs, hzs⟩ := Schoenflies.PrePolygon.mem_arc_iff.mp hzA
  obtain ⟨t, ht, hzt⟩ := Schoenflies.PrePolygon.mem_arc_iff.mp hzB
  let i : ZMod (m + 3) := a + (s : ZMod (m + 3))
  let j : ZMod (m + 3) := b + (t : ZMod (m + 3))
  have hindices := hsep s hs t ht
  have hij : i ≠ j := by
    simpa only [i, j] using hindices.1
  have hA := P.edges_meet i j hij (Set.mem_inter hzs hzt)
  have hB := P.edges_meet j i hij.symm (Set.mem_inter hzt hzs)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact hij (P.vertex_inj (hA.symm.trans hB))
  · apply hindices.2.1
    exact P.vertex_inj (hA.symm.trans hB)
  · apply hindices.2.2.1
    exact P.vertex_inj (hA.symm.trans hB)
  · apply hindices.2.2.2
    exact P.vertex_inj (hA.symm.trans hB)

#print axioms disjoint_arc_of_endpointIndices_ne
#print axioms listDisjoint_get_of_nodup_flatten

end MathLab.PolygonRearrangement.PolygonArcDisjointByIndexScratch
