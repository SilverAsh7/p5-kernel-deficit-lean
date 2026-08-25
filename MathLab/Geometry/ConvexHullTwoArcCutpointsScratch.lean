/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonGenericSupportDirectionScratch
import Mathlib.Analysis.Convex.Extreme

/-!
# Extreme cut points of two height-truncated arcs

If two sets have distinct respective unique minima for the same linear
height, at the same minimum value, then those two minima are the endpoints
of the exposed minimum face of the convex hull of their union.  In
particular, both are extreme points of that smaller convex hull.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.ConvexHullTwoArcCutpointsScratch

private theorem hgt_affineCombination (u z w : E) (a b : ℝ) :
    Schoenflies.hgt u (a • z + b • w) =
      a * Schoenflies.hgt u z + b * Schoenflies.hgt u w := by
  simp only [Schoenflies.hgt_eq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

private theorem hgt_eq_of_mem_segment {u x y z : E} {c : ℝ}
    (hx : Schoenflies.hgt u x = c)
    (hy : Schoenflies.hgt u y = c)
    (hz : z ∈ segment ℝ x y) :
    Schoenflies.hgt u z = c := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [hgt_affineCombination, hx, hy]
  calc
    a * c + b * c = (a + b) * c := by ring
    _ = c := by rw [hab, one_mul]

/-- The union of the open upper halfspace with a segment in its boundary is
convex.  This is the elementary exposed-face carrier used below. -/
theorem convex_heightGt_union_segment {u x y : E} {c : ℝ}
    (hx : Schoenflies.hgt u x = c)
    (hy : Schoenflies.hgt u y = c) :
    Convex ℝ ({z : E | c < Schoenflies.hgt u z} ∪ segment ℝ x y) := by
  intro z hz w hw a b ha hb hab
  have hzLower : c ≤ Schoenflies.hgt u z := by
    rcases hz with hz | hz
    · exact hz.le
    · exact (hgt_eq_of_mem_segment hx hy hz).ge
  have hwLower : c ≤ Schoenflies.hgt u w := by
    rcases hw with hw | hw
    · exact hw.le
    · exact (hgt_eq_of_mem_segment hx hy hw).ge
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    subst a
    subst b
    simpa using hw
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    subst a
    subst b
    simpa using hz
  have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbPos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  rcases hz with hzStrict | hzSeg
  · apply Or.inl
    change c < Schoenflies.hgt u (a • z + b • w)
    rw [hgt_affineCombination]
    have hzMul : a * c < a * Schoenflies.hgt u z :=
      mul_lt_mul_of_pos_left hzStrict haPos
    have hwMul : b * c ≤ b * Schoenflies.hgt u w :=
      mul_le_mul_of_nonneg_left hwLower hb
    calc
      c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      _ < a * Schoenflies.hgt u z + b * Schoenflies.hgt u w :=
        add_lt_add_of_lt_of_le hzMul hwMul
  rcases hw with hwStrict | hwSeg
  · apply Or.inl
    change c < Schoenflies.hgt u (a • z + b • w)
    rw [hgt_affineCombination]
    have hzMul : a * c ≤ a * Schoenflies.hgt u z :=
      mul_le_mul_of_nonneg_left hzLower ha
    have hwMul : b * c < b * Schoenflies.hgt u w :=
      mul_lt_mul_of_pos_left hwStrict hbPos
    calc
      c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      _ < a * Schoenflies.hgt u z + b * Schoenflies.hgt u w :=
        add_lt_add_of_le_of_lt hzMul hwMul
  · apply Or.inr
    exact (convex_segment x y) hzSeg hwSeg ha hb hab

/-- Every point of the convex hull at the minimum height lies on the segment
between the two unique generators attaining that height. -/
theorem convexHull_union_minFace_subset_segment
    {A B : Set E} {u x y : E} {c : ℝ}
    (hx : Schoenflies.hgt u x = c)
    (hy : Schoenflies.hgt u y = c)
    (hA : ∀ z ∈ A, z ≠ x → c < Schoenflies.hgt u z)
    (hB : ∀ z ∈ B, z ≠ y → c < Schoenflies.hgt u z) :
    {z ∈ convexHull ℝ (A ∪ B) | Schoenflies.hgt u z = c} ⊆
      segment ℝ x y := by
  let H : Set E := {z : E | c < Schoenflies.hgt u z} ∪ segment ℝ x y
  have hUnion : A ∪ B ⊆ H := by
    rintro z (hzA | hzB)
    · by_cases hzx : z = x
      · subst z
        exact Or.inr (left_mem_segment ℝ x y)
      · exact Or.inl (hA z hzA hzx)
    · by_cases hzy : z = y
      · subst z
        exact Or.inr (right_mem_segment ℝ x y)
      · exact Or.inl (hB z hzB hzy)
  have hHull : convexHull ℝ (A ∪ B) ⊆ H :=
    convexHull_min hUnion (convex_heightGt_union_segment hx hy)
  rintro z ⟨hzHull, hzHeight⟩
  rcases hHull hzHull with hzStrict | hzSegment
  · exact False.elim ((ne_of_lt hzStrict) hzHeight.symm)
  · exact hzSegment

private theorem left_endpoint_extreme_of_minFace
    {K : Set E} {u x y : E} {c : ℝ}
    (hxK : x ∈ K)
    (hxHeight : Schoenflies.hgt u x = c)
    (hLower : ∀ z ∈ K, c ≤ Schoenflies.hgt u z)
    (hFace : {z ∈ K | Schoenflies.hgt u z = c} ⊆ segment ℝ x y) :
    x ∈ extremePoints ℝ K := by
  refine ⟨hxK, ?_⟩
  intro z hzK w hwK hxOpen
  by_cases hzxEq : z = x
  · exact hzxEq
  have hxwNe : x ≠ w := by
    intro hxw
    subst w
    exact hzxEq ((right_mem_openSegment_iff).mp hxOpen)
  have hzxw : Sbtw ℝ z x w := by
    refine ⟨mem_segment_iff_wbtw.mp
      (openSegment_subset_segment ℝ z w hxOpen), Ne.symm hzxEq, hxwNe⟩
  obtain ⟨a, b, ha, hb, hab, hxEq⟩ := hxOpen
  have haPos : 0 < a := ha
  have hbPos : 0 < b := hb
  have hHeightEq :
      Schoenflies.hgt u x =
        a * Schoenflies.hgt u z + b * Schoenflies.hgt u w := by
    rw [← hxEq, hgt_affineCombination]
  have hzHeight : Schoenflies.hgt u z = c := by
    have hzLower := hLower z hzK
    have hwLower := hLower w hwK
    rw [hxHeight] at hHeightEq
    apply le_antisymm (not_lt.mp ?_) hzLower
    intro hzStrict
    have hzMul : a * c < a * Schoenflies.hgt u z :=
      mul_lt_mul_of_pos_left hzStrict haPos
    have hwMul : b * c ≤ b * Schoenflies.hgt u w :=
      mul_le_mul_of_nonneg_left hwLower hbPos.le
    have hlt : c < a * Schoenflies.hgt u z +
        b * Schoenflies.hgt u w := by
      calc
        c = a * c + b * c := by rw [← add_mul, hab, one_mul]
        _ < _ := add_lt_add_of_lt_of_le hzMul hwMul
    linarith
  have hwHeight : Schoenflies.hgt u w = c := by
    have hzLower := hLower z hzK
    have hwLower := hLower w hwK
    rw [hxHeight] at hHeightEq
    apply le_antisymm (not_lt.mp ?_) hwLower
    intro hwStrict
    have hzMul : a * c ≤ a * Schoenflies.hgt u z :=
      mul_le_mul_of_nonneg_left hzLower haPos.le
    have hwMul : b * c < b * Schoenflies.hgt u w :=
      mul_lt_mul_of_pos_left hwStrict hbPos
    have hlt : c < a * Schoenflies.hgt u z +
        b * Schoenflies.hgt u w := by
      calc
        c = a * c + b * c := by rw [← add_mul, hab, one_mul]
        _ < _ := add_lt_add_of_le_of_lt hzMul hwMul
    linarith
  have hzSeg : z ∈ segment ℝ x y := hFace ⟨hzK, hzHeight⟩
  have hwSeg : w ∈ segment ℝ x y := hFace ⟨hwK, hwHeight⟩
  have hzx : Wbtw ℝ x z y := by
    exact mem_segment_iff_wbtw.mp hzSeg
  have hwx : Wbtw ℝ x w y := by
    exact mem_segment_iff_wbtw.mp hwSeg
  have hzy : Wbtw ℝ z x y :=
    hzxw.wbtw.trans_expand_left hwx hzxw.ne_right
  exact (wbtw_swap_left_iff ℝ y).mp ⟨hzy, hzx⟩

/-- The two unique equal-height minima are extreme points of the convex hull
of the union. -/
theorem cutpoints_mem_extremePoints_convexHull_union
    {A B : Set E} {u x y : E} {c : ℝ}
    (hxA : x ∈ A) (hyB : y ∈ B)
    (hx : Schoenflies.hgt u x = c)
    (hy : Schoenflies.hgt u y = c)
    (hA : ∀ z ∈ A, z ≠ x → c < Schoenflies.hgt u z)
    (hB : ∀ z ∈ B, z ≠ y → c < Schoenflies.hgt u z) :
    x ∈ extremePoints ℝ (convexHull ℝ (A ∪ B)) ∧
      y ∈ extremePoints ℝ (convexHull ℝ (A ∪ B)) := by
  let K : Set E := convexHull ℝ (A ∪ B)
  have hxK : x ∈ K := subset_convexHull ℝ _ (Or.inl hxA)
  have hyK : y ∈ K := subset_convexHull ℝ _ (Or.inr hyB)
  have hFace : {z ∈ K | Schoenflies.hgt u z = c} ⊆ segment ℝ x y := by
    simpa only [K] using
      (convexHull_union_minFace_subset_segment hx hy hA hB)
  have hLower : ∀ z ∈ K, c ≤ Schoenflies.hgt u z := by
    intro z hzK
    have hCarrier : A ∪ B ⊆ {z : E | c ≤ Schoenflies.hgt u z} := by
      rintro w (hwA | hwB)
      · by_cases hwx : w = x
        · subst w
          change c ≤ Schoenflies.hgt u x
          rw [hx]
        · exact (hA w hwA hwx).le
      · by_cases hwy : w = y
        · subst w
          change c ≤ Schoenflies.hgt u y
          rw [hy]
        · exact (hB w hwB hwy).le
    have hHalfConvex : Convex ℝ {w : E | c ≤ Schoenflies.hgt u w} := by
      intro p hp q hq a b ha hb hab
      change c ≤ Schoenflies.hgt u (a • p + b • q)
      rw [hgt_affineCombination]
      calc
        c = a * c + b * c := by rw [← add_mul, hab, one_mul]
        _ ≤ a * Schoenflies.hgt u p + b * Schoenflies.hgt u q :=
          add_le_add (mul_le_mul_of_nonneg_left hp ha)
            (mul_le_mul_of_nonneg_left hq hb)
    exact convexHull_min hCarrier hHalfConvex hzK
  refine ⟨left_endpoint_extreme_of_minFace hxK hx hLower hFace, ?_⟩
  have hFace' : {z ∈ K | Schoenflies.hgt u z = c} ⊆ segment ℝ y x := by
    simpa only [segment_symm] using hFace
  exact left_endpoint_extreme_of_minFace hyK hy hLower hFace'

#print axioms cutpoints_mem_extremePoints_convexHull_union

end MathLab.PolygonRearrangement.ConvexHullTwoArcCutpointsScratch
