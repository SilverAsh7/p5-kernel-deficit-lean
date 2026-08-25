/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import Schoenflies.JordanClosed

/-!
# Alternating arcs through a Jordan crosscut

The vendored polygonal-crosscut corollary is phrased using three explicit
closed polygons.  For hull-order work the first crosscut is more naturally
available through the set-level `IsCrosscut` interface.  This module records
the corresponding set-level alternating-arcs consequence of the general
crosscut theorem.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonAlternatingCrosscutScratch

/-- A second arc in the same Jordan domain, with endpoints in the interiors
of opposite boundary arcs cut out by the first crosscut, must meet the first
crosscut. -/
theorem Schoenflies.IsCrosscut.arc_inter_nonempty_of_alternating
    {C P A₁ A₂ Q : Set Schoenflies.Plane}
    {p q w₁ w₂ : Schoenflies.Plane}
    (h : Schoenflies.IsCrosscut C P p q)
    (hcut : Schoenflies.IsCutPair C p q A₁ A₂)
    (hQ : Schoenflies.IsArcBetween Q w₁ w₂)
    (hside : Q \ {w₁, w₂} ⊆ Schoenflies.inside C)
    (hw₁A₁ : w₁ ∈ A₁) (hw₁A₂ : w₁ ∉ A₂)
    (hw₂A₂ : w₂ ∈ A₂) (hw₂A₁ : w₂ ∉ A₁) :
    (Q ∩ P).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty,
    Set.eq_empty_iff_forall_notMem] at hempty
  let Qint : Set Schoenflies.Plane := Q \ {w₁, w₂}
  have hQintSub : Qint ⊆ Schoenflies.inside C \ P := by
    intro z hz
    refine ⟨hside hz, ?_⟩
    intro hzP
    exact hempty z ⟨hz.1, hzP⟩
  obtain ⟨z, hz⟩ := hQ.nonempty_diff
  have hzSplit : z ∈ Schoenflies.inside (A₁ ∪ P) ∪
      Schoenflies.inside (A₂ ∪ P) := by
    have hsplit := (Schoenflies.crosscut_theorem h hcut).1
    rw [← hsplit]
    exact hQintSub hz
  rcases hzSplit with hz₁ | hz₂
  · have hQint₁ : Qint ⊆ Schoenflies.inside (A₁ ∪ P) := by
      have hcomponent := hQ.isPreconnected_diff.subset_connectedComponentIn
        hz hQintSub
      have hzComponent :=
        (Schoenflies.crosscut_theorem h hcut).2.2.2.2.2.1 z hz₁
      rwa [hzComponent] at hcomponent
    have hw₂Closure : w₂ ∈ closure (Schoenflies.inside (A₁ ∪ P)) :=
      closure_mono hQint₁ hQ.right_mem_closure_diff
    have hw₂Inter : w₂ ∈
        closure (Schoenflies.inside (A₁ ∪ P)) ∩ C :=
      ⟨hw₂Closure, hcut.snd_subset hw₂A₂⟩
    have hclosure := (Schoenflies.crosscut_theorem h hcut).2.2.2.2.2.2.2.2.1
    exact hw₂A₁ (hclosure ▸ hw₂Inter)
  · have hQint₂ : Qint ⊆ Schoenflies.inside (A₂ ∪ P) := by
      have hcomponent := hQ.isPreconnected_diff.subset_connectedComponentIn
        hz hQintSub
      have hzComponent :=
        (Schoenflies.crosscut_theorem h hcut).2.2.2.2.2.2.1 z hz₂
      rwa [hzComponent] at hcomponent
    have hw₁Closure : w₁ ∈ closure (Schoenflies.inside (A₂ ∪ P)) :=
      closure_mono hQint₂ hQ.left_mem_closure_diff
    have hw₁Inter : w₁ ∈
        closure (Schoenflies.inside (A₂ ∪ P)) ∩ C :=
      ⟨hw₁Closure, hcut.fst_subset hw₁A₁⟩
    have hclosure := (Schoenflies.crosscut_theorem h hcut).2.2.2.2.2.2.2.2.2
    exact hw₁A₂ (hclosure ▸ hw₁Inter)

#print axioms Schoenflies.IsCrosscut.arc_inter_nonempty_of_alternating

end MathLab.PolygonRearrangement.PolygonAlternatingCrosscutScratch
