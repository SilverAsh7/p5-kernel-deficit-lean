/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PlanarArea

/-!
# Crossing open segments from strict orientation signs

This file isolates the elementary planar crossing criterion used by the B91
orientation argument.  Each pair of endpoints lies strictly on opposite
sides of the line through the other segment; the two open segments therefore
meet.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.FourPointOpenSegmentCrossingScratch

abbrev E := PlanarArea.E

/-- If `x` and `x - d` have strict opposite signs, then `x / d` is a
strict affine parameter. -/
private theorem div_mem_Ioo_of_mul_sub_neg {x d : ℝ}
    (h : x * (x - d) < 0) : x / d ∈ Ioo (0 : ℝ) 1 := by
  rcases (mul_neg_iff.mp h) with ⟨hx, hxd⟩ | ⟨hx, hxd⟩
  · have hd : 0 < d := by linarith
    exact ⟨div_pos hx hd, (div_lt_one hd).2 (by linarith)⟩
  · have hd : d < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg hx hd,
      (div_lt_iff_of_neg hd).2 (by linarith)⟩

/-- If each segment's endpoints have strictly opposite determinant signs
with respect to the other segment's oriented line, then the two open
segments have a common point. -/
theorem exists_mem_openSegments_of_opposite_det2
    (A B C D : E)
    (hAC :
      PlanarArea.det2 (C - A) (B - A) *
          PlanarArea.det2 (C - A) (D - A) < 0)
    (hBD :
      PlanarArea.det2 (D - B) (A - B) *
          PlanarArea.det2 (D - B) (C - B) < 0) :
    ∃ o : E,
      o ∈ openSegment ℝ A C ∧
        o ∈ openSegment ℝ B D := by
  let u : E := C - A
  let v : E := D - B
  let d : ℝ := PlanarArea.det2 u v
  let tNum : ℝ := PlanarArea.det2 (B - A) v
  let sNum : ℝ := PlanarArea.det2 (B - A) u
  have htProd : tNum * (tNum - d) < 0 := by
    have heq :
        PlanarArea.det2 (D - B) (A - B) *
            PlanarArea.det2 (D - B) (C - B) =
          tNum * (tNum - d) := by
      dsimp only [tNum, d, u, v]
      simp only [PlanarArea.det2, PiLp.sub_apply]
      ring
    rw [← heq]
    exact hBD
  have hsProd : sNum * (sNum - d) < 0 := by
    have heq :
        PlanarArea.det2 (C - A) (B - A) *
            PlanarArea.det2 (C - A) (D - A) =
          sNum * (sNum - d) := by
      dsimp only [sNum, d, u, v]
      simp only [PlanarArea.det2, PiLp.sub_apply]
      ring
    rw [← heq]
    exact hAC
  have ht : tNum / d ∈ Ioo (0 : ℝ) 1 :=
    div_mem_Ioo_of_mul_sub_neg htProd
  have hs : sNum / d ∈ Ioo (0 : ℝ) 1 :=
    div_mem_Ioo_of_mul_sub_neg hsProd
  have hd : d ≠ 0 := by
    intro hd
    rw [hd, sub_zero] at htProd
    nlinarith [sq_nonneg tNum]
  have hline :
      AffineMap.lineMap A C (tNum / d) =
        AffineMap.lineMap B D (sNum / d) := by
    ext i
    fin_cases i
    · change
        (tNum / d) * (C 0 - A 0) + A 0 =
          (sNum / d) * (D 0 - B 0) + B 0
      field_simp [hd]
      dsimp only [tNum, sNum, d, u, v]
      simp only [PlanarArea.det2, PiLp.sub_apply]
      ring
    · change
        (tNum / d) * (C 1 - A 1) + A 1 =
          (sNum / d) * (D 1 - B 1) + B 1
      field_simp [hd]
      dsimp only [tNum, sNum, d, u, v]
      simp only [PlanarArea.det2, PiLp.sub_apply]
      ring
  refine ⟨AffineMap.lineMap A C (tNum / d),
    lineMap_mem_openSegment ℝ A C ht, ?_⟩
  rw [hline]
  exact lineMap_mem_openSegment ℝ B D hs

/-- Set-theoretic form of `exists_mem_openSegments_of_opposite_det2`. -/
theorem openSegment_inter_openSegment_nonempty_of_opposite_det2
    (A B C D : E)
    (hAC :
      PlanarArea.det2 (C - A) (B - A) *
          PlanarArea.det2 (C - A) (D - A) < 0)
    (hBD :
      PlanarArea.det2 (D - B) (A - B) *
          PlanarArea.det2 (D - B) (C - B) < 0) :
    (openSegment ℝ A C ∩ openSegment ℝ B D).Nonempty := by
  obtain ⟨o, hoAC, hoBD⟩ :=
    exists_mem_openSegments_of_opposite_det2 A B C D hAC hBD
  exact ⟨o, hoAC, hoBD⟩

/-! ## Trap-2 witness -/

/-- The two diagonals of the unit square satisfy both strict opposite-sign
hypotheses. -/
example :
    let A : E := !₂[(0 : ℝ), 0]
    let B : E := !₂[(0 : ℝ), 1]
    let C : E := !₂[(1 : ℝ), 1]
    let D : E := !₂[(1 : ℝ), 0]
    PlanarArea.det2 (C - A) (B - A) *
          PlanarArea.det2 (C - A) (D - A) < 0 ∧
      PlanarArea.det2 (D - B) (A - B) *
          PlanarArea.det2 (D - B) (C - B) < 0 := by
  norm_num [PlanarArea.det2]

/-! ## House-trap audit

1. Strong law of small numbers: the proof is symbolic; the square is only a
   nontriviality witness.
2. Vacuity and triviality: the unit-square diagonals satisfy both strict
   hypotheses.
3. Hypothesis drift: both negative-product hypotheses are used, one for each
   affine parameter; no additional geometric hypothesis is introduced.
4. Junk values: division by the line determinant is justified by `hd`, which
   follows from the strict product hypothesis.
5. Degenerate cases: collinearity, endpoint contact, and parallel coincident
   lines make a strict product impossible, so they are correctly excluded.
6. Quantifier order: the four points and both sign certificates precede the
   constructed intersection point.
7. Definition drift: `openSegment` is Mathlib's strict positive-coefficient
   affine segment and `PlanarArea.det2` is the project's coordinate determinant.
8. Induction anchoring: no induction or recursion occurs.
9. WLOG and false symmetry: the proof makes no orientation normalization and
   handles either determinant sign through `mul_neg_iff`.
10. Circular dependency: the file imports only `PlanarArea`; the headline is
    proved from scalar order algebra and Mathlib's line-map segment API.
-/

#print axioms exists_mem_openSegments_of_opposite_det2
#print axioms openSegment_inter_openSegment_nonempty_of_opposite_det2

end MathLab.PolygonRearrangement.FourPointOpenSegmentCrossingScratch
