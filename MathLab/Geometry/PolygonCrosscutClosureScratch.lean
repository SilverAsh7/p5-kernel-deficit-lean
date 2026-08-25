/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import Schoenflies.JordanClosed

/-!
# Closed-region consequences of the polygonal crosscut theorem

`Schoenflies.crosscut_theorem` describes the two *open* sides of a
crosscut.  Positive-ear removal consumes the corresponding literal closed
regions.  The lemmas here perform that closure bookkeeping once and for all:
the original closed Jordan domain is the union of the two closed sides, and
their intersection is exactly the crosscut.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonCrosscutClosureScratch

open Schoenflies

private theorem crosscut_subset_inside_union_curve
    {C P : Set Plane} {p q : Plane} (h : IsCrosscut C P p q) :
    P ⊆ inside C ∪ C := by
  intro x hx
  by_cases hxp : x = p
  · exact Or.inr (hxp ▸ h.left_mem)
  by_cases hxq : x = q
  · exact Or.inr (hxq ▸ h.right_mem)
  exact Or.inl (h.sdiff_subset ⟨hx, by simp [hxp, hxq]⟩)

/-- The closure of the original bounded Jordan side is the union of the
closures of the two bounded sides made by a polygonal crosscut. -/
theorem closure_inside_eq_union_closure_sides
    {C P A₁ A₂ : Set Plane} {p q : Plane}
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    closure (inside C) =
      closure (inside (A₁ ∪ P)) ∪ closure (inside (A₂ ∪ P)) := by
  let jordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S :=
    fun _ hS => jordan_curve_theorem hS
  have hsepC : IsSeparating C := jordan C h.curve
  have hclC : closure (inside C) = inside C ∪ C :=
    (IsRegionOf.inside C).closure_eq hsepC
  have hcl₁ : closure (inside (A₁ ∪ P)) =
      inside (A₁ ∪ P) ∪ (A₁ ∪ P) :=
    h.closure_side jordan hcut
  have hcl₂ : closure (inside (A₂ ∪ P)) =
      inside (A₂ ∪ P) ∪ (A₂ ∪ P) :=
    h.closure_side jordan hcut.symm
  obtain ⟨hsplit, -, -, -, -, -, -, -, -, -⟩ := crosscut_theorem h hcut
  rw [hclC, hcl₁, hcl₂]
  apply Set.Subset.antisymm
  · rintro x (hxI | hxC)
    · by_cases hxP : x ∈ P
      · exact Or.inl (Or.inr (Or.inr hxP))
      · have hxsplit : x ∈ inside C \ P := ⟨hxI, hxP⟩
        rw [hsplit] at hxsplit
        rcases hxsplit with hx₁ | hx₂
        · exact Or.inl (Or.inl hx₁)
        · exact Or.inr (Or.inl hx₂)
    · have hxarcs : x ∈ A₁ ∪ A₂ := by
        rw [hcut.union_eq]
        exact hxC
      rcases hxarcs with hx₁ | hx₂
      · exact Or.inl (Or.inr (Or.inl hx₁))
      · exact Or.inr (Or.inr (Or.inl hx₂))
  · rintro x (hx₁ | hx₂)
    · rcases hx₁ with hxside | hxcurve
      · exact Or.inl (h.side_subset jordan hcut hxside).1
      · rcases hxcurve with hxarc | hxP
        · exact Or.inr (hcut.fst_subset hxarc)
        · exact crosscut_subset_inside_union_curve h hxP
    · rcases hx₂ with hxside | hxcurve
      · exact Or.inl (h.side_subset jordan hcut.symm hxside).1
      · rcases hxcurve with hxarc | hxP
        · exact Or.inr (hcut.snd_subset hxarc)
        · exact crosscut_subset_inside_union_curve h hxP

/-- The two closed crosscut sides meet exactly in the crosscut itself. -/
theorem closure_sides_inter_eq_crosscut
    {C P A₁ A₂ : Set Plane} {p q : Plane}
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    closure (inside (A₁ ∪ P)) ∩ closure (inside (A₂ ∪ P)) = P := by
  let jordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S :=
    fun _ hS => jordan_curve_theorem hS
  have hcl₁ : closure (inside (A₁ ∪ P)) =
      inside (A₁ ∪ P) ∪ (A₁ ∪ P) :=
    h.closure_side jordan hcut
  have hcl₂ : closure (inside (A₂ ∪ P)) =
      inside (A₂ ∪ P) ∪ (A₂ ∪ P) :=
    h.closure_side jordan hcut.symm
  have hside₁ := h.side_subset jordan hcut
  have hside₂ := h.side_subset jordan hcut.symm
  have hdisj := h.disjoint_sides jordan hcut
  rw [hcl₁, hcl₂]
  apply Set.Subset.antisymm
  · rintro x ⟨hx₁, hx₂⟩
    rcases hx₁ with hxside₁ | hxcurve₁
    · rcases hx₂ with hxside₂ | hxcurve₂
      · exact False.elim (Set.disjoint_left.mp hdisj hxside₁ hxside₂)
      · rcases hxcurve₂ with hxarc₂ | hxP
        · exact False.elim ((hside₁ hxside₁).1.1
            (hcut.snd_subset hxarc₂))
        · exact False.elim ((hside₁ hxside₁).2 hxP)
    · rcases hxcurve₁ with hxarc₁ | hxP
      · rcases hx₂ with hxside₂ | hxcurve₂
        · exact False.elim ((hside₂ hxside₂).1.1
            (hcut.fst_subset hxarc₁))
        · rcases hxcurve₂ with hxarc₂ | hxP
          · have hxends : x ∈ ({p, q} : Set Plane) := by
              rw [← hcut.inter_eq]
              exact ⟨hxarc₁, hxarc₂⟩
            rcases hxends with (rfl | rfl)
            · exact h.arc.left_mem
            · exact h.arc.right_mem
          · exact hxP
      · exact hxP
  · intro x hxP
    exact ⟨Or.inr (Or.inr hxP), Or.inr (Or.inr hxP)⟩

#print axioms closure_inside_eq_union_closure_sides
#print axioms closure_sides_inter_eq_crosscut

end MathLab.PolygonRearrangement.PolygonCrosscutClosureScratch
