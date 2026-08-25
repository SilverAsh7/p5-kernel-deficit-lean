/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonRearrangement

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonOrientationTopologyScratch

private def standardTriangleIneq : Set E :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}

private theorem standardTriangleIneq_convex : Convex ℝ standardTriangleIneq := by
  intro x hx y hy a b ha hb hab
  simp only [standardTriangleIneq, Set.mem_setOf_eq] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
  constructor
  · nlinarith [mul_nonneg ha hx.2.1, mul_nonneg hb hy.2.1]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha,
      mul_le_mul_of_nonneg_left hy.2.2 hb]

private theorem triangleFace_standard_eq :
    triangleFace triangle (0, 1, 2) = standardTriangleIneq := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp [standardTriangleIneq, triangle, triA, triB, triC]
    · exact standardTriangleIneq_convex
  · intro p hp
    simp only [standardTriangleIneq, Set.mem_setOf_eq] at hp
    unfold triangleFace
    refine mem_convexHull_of_exists_fintype
      (fun i : Fin 3 => ![1 - p 0 - p 1, p 0, p 1] i)
      (fun i : Fin 3 => ![triA, triB, triC] i) ?_ ?_ ?_ ?_
    · intro i
      fin_cases i <;> simp
      all_goals linarith
    · rw [Fin.sum_univ_three]
      simp
      ring
    · intro i
      fin_cases i <;> simp [triangle]
    · rw [Fin.sum_univ_three]
      ext k
      fin_cases k
      · change
          (1 - p 0 - p 1) * 0 + p 0 * 1 + p 1 * 0 = p 0
        ring
      · change
          (1 - p 0 - p 1) * 0 + p 0 * 0 + p 1 * 1 = p 1
        ring

private theorem mem_triangle_edge0_iff (p : E) :
    p ∈ triangle.edgeSet ℝ 0 ↔ 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ p 1 = 0 := by
  simp only [Polygon.edgeSet, affineSegment_eq_segment]
  change p ∈ segment ℝ triA triB ↔ _
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · change 0 ≤ a * 0 + b * 1
      linarith
    constructor
    · change a * 0 + b * 1 ≤ 1
      linarith
    · change a * 0 + b * 0 = 0
      ring
  · rintro ⟨hp0, hp01, hp1⟩
    refine ⟨1 - p 0, p 0, by linarith, hp0, by ring, ?_⟩
    ext k
    fin_cases k
    · change (1 - p 0) * 0 + p 0 * 1 = p 0
      ring
    · change (1 - p 0) * 0 + p 0 * 0 = p 1
      simpa using hp1.symm

private theorem mem_triangle_edge1_iff (p : E) :
    p ∈ triangle.edgeSet ℝ 1 ↔
      0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 = 1 := by
  simp only [Polygon.edgeSet, affineSegment_eq_segment]
  change p ∈ segment ℝ triB triC ↔ _
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp [triA, triB, triC]
    exact ⟨ha, hb, by linarith⟩
  · rintro ⟨hp0, hp1, hsum⟩
    refine ⟨p 0, p 1, hp0, hp1, hsum, ?_⟩
    ext k
    fin_cases k
    · change p 0 * 1 + p 1 * 0 = p 0
      ring
    · change p 0 * 0 + p 1 * 1 = p 1
      ring

private theorem mem_triangle_edge2_iff (p : E) :
    p ∈ triangle.edgeSet ℝ 2 ↔ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ p 0 = 0 := by
  simp only [Polygon.edgeSet, affineSegment_eq_segment]
  change p ∈ segment ℝ triC triA ↔ _
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · change 0 ≤ a * 1 + b * 0
      linarith
    constructor
    · change a * 1 + b * 0 ≤ 1
      linarith
    · change a * 0 + b * 0 = 0
      ring
  · rintro ⟨hp1, hp11, hp0⟩
    refine ⟨p 1, 1 - p 1, hp1, by linarith, by ring, ?_⟩
    ext k
    fin_cases k
    · change p 1 * 0 + (1 - p 1) * 0 = p 0
      simpa using hp0.symm
    · change p 1 * 1 + (1 - p 1) * 0 = p 1
      ring

private theorem mem_triangle_boundary_iff (p : E) :
    p ∈ triangle.boundary ℝ ↔
      (0 ≤ p 0 ∧ p 0 ≤ 1 ∧ p 1 = 0) ∨
      (0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 = 1) ∨
      (0 ≤ p 1 ∧ p 1 ≤ 1 ∧ p 0 = 0) := by
  simp only [Polygon.boundary, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl ((mem_triangle_edge0_iff p).mp hi)
    · exact Or.inr (Or.inl ((mem_triangle_edge1_iff p).mp hi))
    · exact Or.inr (Or.inr ((mem_triangle_edge2_iff p).mp hi))
  · rintro (h | h | h)
    · exact ⟨0, (mem_triangle_edge0_iff p).mpr h⟩
    · exact ⟨1, (mem_triangle_edge1_iff p).mpr h⟩
    · exact ⟨2, (mem_triangle_edge2_iff p).mpr h⟩

private theorem mem_triangle_open_region_iff (p : E) :
    p ∈ enclosedRegion triangle \ triangle.boundary ℝ ↔
      0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1 := by
  rw [enclosedRegion_eq_triangleFace_of_three triangle triangle_isSimplePositiveCycle,
    triangleFace_standard_eq]
  simp only [Set.mem_sdiff, standardTriangleIneq, Set.mem_setOf_eq,
    mem_triangle_boundary_iff]
  constructor
  · rintro ⟨⟨hp0, hp1, hpsum⟩, hnot⟩
    have hp0' : 0 < p 0 := by
      refine lt_of_le_of_ne hp0 ?_
      intro hp0z
      apply hnot
      right
      right
      exact ⟨hp1, by linarith, hp0z.symm⟩
    have hp1' : 0 < p 1 := by
      refine lt_of_le_of_ne hp1 ?_
      intro hp1z
      apply hnot
      left
      exact ⟨hp0, by linarith, hp1z.symm⟩
    have hpsum' : p 0 + p 1 < 1 := by
      refine lt_of_le_of_ne hpsum ?_
      intro hs
      apply hnot
      right
      left
      exact ⟨hp0, hp1, hs⟩
    exact ⟨hp0', hp1', hpsum'⟩
  · rintro ⟨hp0, hp1, hpsum⟩
    refine ⟨⟨hp0.le, hp1.le, hpsum.le⟩, ?_⟩
    rintro (h0 | h1 | h2)
    · linarith [h0.2.2]
    · linarith [h1.2.2]
    · linarith [h2.2.2]

theorem triangle_boundaryInteriorLocallyLeft_raw :
    ∀ (i : Fin 3) (x : E),
      x ∈ openSegment ℝ (triangle i) (triangle (finRotate 3 i)) →
        ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Metric.ball x ε,
          (y ∈ enclosedRegion triangle \ triangle.boundary ℝ ↔
            0 < PlanarArea.det2 (edgeVec triangle i) (y - x)) := by
  intro i x hx
  fin_cases i
  · change x ∈ openSegment ℝ triA triB at hx
    rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
    let ε : ℝ := min (b / 2) (a / 4)
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    refine ⟨ε, hε, ?_⟩
    intro y hy
    have hydist : dist y (a • triA + b • triB) < ε := by
      simpa only [Metric.mem_ball] using hy
    have hy0dist : |y 0 - (a • triA + b • triB) 0| < ε := by
      have hle := PiLp.dist_apply_le y (a • triA + b • triB) (0 : Fin 2)
      have hlt := hle.trans_lt hydist
      simpa [Real.dist_eq] using hlt
    have hy1dist : |y 1 - (a • triA + b • triB) 1| < ε := by
      have hle := PiLp.dist_apply_le y (a • triA + b • triB) (1 : Fin 2)
      have hlt := hle.trans_lt hydist
      simpa [Real.dist_eq] using hlt
    have hεb : ε ≤ b / 2 := min_le_left _ _
    have hεa : ε ≤ a / 4 := min_le_right _ _
    have hdet :
        PlanarArea.det2 (edgeVec triangle (0 : Fin 3))
          (y - (a • triA + b • triB)) = y 1 := by
      norm_num [edgeVec, triangle, triA, triB, PlanarArea.det2,
        finRotate_apply, Fin.add_def]
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hdet ⊢
    rw [mem_triangle_open_region_iff, hdet]
    constructor
    · exact fun h => h.2.1
    · intro hy1
      rcases abs_lt.mp hy0dist with ⟨hy0lo, hy0hi⟩
      rcases abs_lt.mp hy1dist with ⟨hy1lo, hy1hi⟩
      have hx0 : (a • triA + b • triB) 0 = b := by
        norm_num [triA, triB]
      have hx1 : (a • triA + b • triB) 1 = 0 := by
        norm_num [triA, triB]
      rw [hx0] at hy0lo hy0hi
      rw [hx1] at hy1lo hy1hi
      refine ⟨by linarith, hy1, ?_⟩
      linarith
  · change x ∈ openSegment ℝ triB triC at hx
    rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
    let ε : ℝ := min (a / 2) (b / 2)
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    refine ⟨ε, hε, ?_⟩
    intro y hy
    have hydist : dist y (a • triB + b • triC) < ε := by
      simpa only [Metric.mem_ball] using hy
    have hy0dist : |y 0 - (a • triB + b • triC) 0| < ε := by
      have hle := PiLp.dist_apply_le y (a • triB + b • triC) (0 : Fin 2)
      have hlt := hle.trans_lt hydist
      simpa [Real.dist_eq] using hlt
    have hy1dist : |y 1 - (a • triB + b • triC) 1| < ε := by
      have hle := PiLp.dist_apply_le y (a • triB + b • triC) (1 : Fin 2)
      have hlt := hle.trans_lt hydist
      simpa [Real.dist_eq] using hlt
    have hεa : ε ≤ a / 2 := min_le_left _ _
    have hεb : ε ≤ b / 2 := min_le_right _ _
    have hdet :
        PlanarArea.det2 (edgeVec triangle (1 : Fin 3))
          (y - (a • triB + b • triC)) = 1 - y 0 - y 1 := by
      norm_num [edgeVec, triangle, triB, triC, PlanarArea.det2,
        finRotate_apply, Fin.add_def]
      linarith
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hdet ⊢
    rw [mem_triangle_open_region_iff, hdet]
    constructor
    · intro h
      linarith [h.2.2]
    · intro hdetpos
      rcases abs_lt.mp hy0dist with ⟨hy0lo, hy0hi⟩
      rcases abs_lt.mp hy1dist with ⟨hy1lo, hy1hi⟩
      have hx0 : (a • triB + b • triC) 0 = a := by
        norm_num [triB, triC]
      have hx1 : (a • triB + b • triC) 1 = b := by
        norm_num [triB, triC]
      rw [hx0] at hy0lo hy0hi
      rw [hx1] at hy1lo hy1hi
      exact ⟨by linarith, by linarith, by linarith⟩
  · change x ∈ openSegment ℝ triC triA at hx
    rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
    let ε : ℝ := min (a / 2) (b / 4)
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    refine ⟨ε, hε, ?_⟩
    intro y hy
    have hydist : dist y (a • triC + b • triA) < ε := by
      simpa only [Metric.mem_ball] using hy
    have hy0dist : |y 0 - (a • triC + b • triA) 0| < ε := by
      have hle := PiLp.dist_apply_le y (a • triC + b • triA) (0 : Fin 2)
      have hlt := hle.trans_lt hydist
      simpa [Real.dist_eq] using hlt
    have hy1dist : |y 1 - (a • triC + b • triA) 1| < ε := by
      have hle := PiLp.dist_apply_le y (a • triC + b • triA) (1 : Fin 2)
      have hlt := hle.trans_lt hydist
      simpa [Real.dist_eq] using hlt
    have hεa : ε ≤ a / 2 := min_le_left _ _
    have hεb : ε ≤ b / 4 := min_le_right _ _
    have hdet :
        PlanarArea.det2 (edgeVec triangle (2 : Fin 3))
          (y - (a • triC + b • triA)) = y 0 := by
      change PlanarArea.det2 (triA - triC)
        (y - (a • triC + b • triA)) = y 0
      simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      norm_num [triA, triC]
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hdet ⊢
    rw [mem_triangle_open_region_iff, hdet]
    constructor
    · exact fun h => h.1
    · intro hy0
      rcases abs_lt.mp hy0dist with ⟨hy0lo, hy0hi⟩
      rcases abs_lt.mp hy1dist with ⟨hy1lo, hy1hi⟩
      have hx0 : (a • triC + b • triA) 0 = 0 := by
        norm_num [triC, triA]
      have hx1 : (a • triC + b • triA) 1 = a := by
        norm_num [triC, triA]
      rw [hx0] at hy0lo hy0hi
      rw [hx1] at hy1lo hy1hi
      refine ⟨hy0, by linarith, ?_⟩
      linarith

#print axioms triangleFace_standard_eq
#print axioms mem_triangle_boundary_iff
#print axioms mem_triangle_open_region_iff
#print axioms triangle_boundaryInteriorLocallyLeft_raw

end MathLab.PolygonRearrangement.PolygonOrientationTopologyScratch
