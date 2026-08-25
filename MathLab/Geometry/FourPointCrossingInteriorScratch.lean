/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.FourPointOpenSegmentCrossingScratch
import MathLab.Geometry.ExtremeBlockHeadCyclicOrderProofScratch

/-!
# A proper diagonal crossing lies in the interior of the four-point hull

This is the finite-convex bridge needed when the crossing point of two
strictly crossing diagonals is chosen as a radial center.  Noncollinearity is
explicit: without it, four collinear points can satisfy both open-segment
membership hypotheses while their ambient planar convex hull has empty
interior.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.FourPointCrossingInteriorScratch

open ExtremeBlockHeadCyclicOrderProofScratch

private theorem endpoint_values_eq_of_openSegment_max
    (f : E →L[ℝ] ℝ) (A C o : E)
    (ho : o ∈ openSegment ℝ A C)
    (hA : f A ≤ f o) (hC : f C ≤ f o) :
    f A = f o ∧ f C = f o := by
  obtain ⟨a, b, ha, hb, hab, hoEq⟩ := ho
  have hfo : f o = a * f A + b * f C := by
    rw [← hoEq]
    simp only [map_add, map_smul, smul_eq_mul]
  have hgapA : 0 ≤ f o - f A := sub_nonneg.mpr hA
  have hgapC : 0 ≤ f o - f C := sub_nonneg.mpr hC
  have hweightedA : 0 ≤ a * (f o - f A) :=
    mul_nonneg ha.le hgapA
  have hweightedC : 0 ≤ b * (f o - f C) :=
    mul_nonneg hb.le hgapC
  have hsum : a * (f o - f A) + b * (f o - f C) = 0 := by
    calc
      a * (f o - f A) + b * (f o - f C) =
          (a + b) * f o - (a * f A + b * f C) := by ring
      _ = f o - f o := by rw [hab, one_mul, ← hfo]
      _ = 0 := sub_self _
  have hzA : a * (f o - f A) = 0 := by linarith
  have hzC : b * (f o - f C) = 0 := by linarith
  have hgapAz : f o - f A = 0 :=
    (mul_eq_zero.mp hzA).resolve_left ha.ne'
  have hgapCz : f o - f C = 0 :=
    (mul_eq_zero.mp hzC).resolve_left hb.ne'
  exact ⟨by linarith, by linarith⟩

private theorem cramer_decomp (v w x : E)
    (hdet : PlanarArea.det2 v w ≠ 0) :
    x = (PlanarArea.det2 x w / PlanarArea.det2 v w) • v +
      (PlanarArea.det2 v x / PlanarArea.det2 v w) • w := by
  ext i
  fin_cases i
  · change x 0 =
      (PlanarArea.det2 x w / PlanarArea.det2 v w) * v 0 +
        (PlanarArea.det2 v x / PlanarArea.det2 v w) * w 0
    rw [show
      (PlanarArea.det2 x w / PlanarArea.det2 v w) * v 0 +
          (PlanarArea.det2 v x / PlanarArea.det2 v w) * w 0 =
        (PlanarArea.det2 x w * v 0 + PlanarArea.det2 v x * w 0) /
          PlanarArea.det2 v w by ring]
    apply (eq_div_iff hdet).2
    simp only [PlanarArea.det2]
    ring
  · change x 1 =
      (PlanarArea.det2 x w / PlanarArea.det2 v w) * v 1 +
        (PlanarArea.det2 v x / PlanarArea.det2 v w) * w 1
    rw [show
      (PlanarArea.det2 x w / PlanarArea.det2 v w) * v 1 +
          (PlanarArea.det2 v x / PlanarArea.det2 v w) * w 1 =
        (PlanarArea.det2 x w * v 1 + PlanarArea.det2 v x * w 1) /
          PlanarArea.det2 v w by ring]
    apply (eq_div_iff hdet).2
    simp only [PlanarArea.det2]
    ring

/-- If two diagonals with the displayed strict orientation meet in both of
their open segments, their meeting point belongs to the ordinary
(two-dimensional) interior of the convex hull of the four endpoints. -/
theorem mem_interior_convexHull_four_of_crossing
    (A B C D o : E)
    (hoAC : o ∈ openSegment ℝ A C)
    (hoBD : o ∈ openSegment ℝ B D)
    (hACB : PlanarArea.det2 (C - A) (B - A) < 0) :
    o ∈ interior (convexHull ℝ ({A, B, C, D} : Set E)) := by
  let T : Polygon E 3 := ⟨![A, B, C]⟩
  have hTArea : 0 < signedArea T := by
    dsimp only [T]
    simp only [signedArea, Fin.sum_univ_three]
    rw [show finRotate 3 (0 : Fin 3) = 1 by decide,
      show finRotate 3 (1 : Fin 3) = 2 by decide,
      show finRotate 3 (2 : Fin 3) = 0 by decide]
    change 0 < (1 / 2 : ℝ) * (PlanarArea.det2 A B +
      PlanarArea.det2 B C + PlanarArea.det2 C A)
    have hrewrite :
        PlanarArea.det2 A B + PlanarArea.det2 B C +
            PlanarArea.det2 C A =
          -PlanarArea.det2 (C - A) (B - A) := by
      simp only [PlanarArea.det2, PiLp.sub_apply]
      ring
    rw [hrewrite]
    linarith
  have hTInterior :
      (interior (convexHull ℝ (Set.range T.vertices))).Nonempty :=
    interior_convexHull_range_nonempty_of_signedArea_pos T (by omega) hTArea
  have hTRange : Set.range T.vertices = ({A, B, C} : Set E) := by
    dsimp only [T]
    change Set.range ![A, B, C] = _
    ext x
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_insert_iff,
      or_false]
  let K : Set E := convexHull ℝ ({A, B, C, D} : Set E)
  have hTripleSubset : ({A, B, C} : Set E) ⊆ ({A, B, C, D} : Set E) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  have hKInterior : (interior K).Nonempty := by
    rw [hTRange] at hTInterior
    exact hTInterior.mono
      (interior_mono (convexHull_mono hTripleSubset))
  have hKConvex : Convex ℝ K := convex_convexHull ℝ _
  have hEndpoint (X : E) (hX : X ∈ ({A, B, C, D} : Set E)) : X ∈ K :=
    subset_convexHull ℝ _ hX
  have hAK : A ∈ K := hEndpoint A (by simp)
  have hBK : B ∈ K := hEndpoint B (by simp)
  have hCK : C ∈ K := hEndpoint C (by simp)
  have hDK : D ∈ K := hEndpoint D (by simp)
  by_contra hoNot
  obtain ⟨f, hfne, hmax⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point
      hKConvex hoNot hKInterior
  have hAmax : f A ≤ f o := hmax A hAK
  have hBmax : f B ≤ f o := hmax B hBK
  have hCmax : f C ≤ f o := hmax C hCK
  have hDmax : f D ≤ f o := hmax D hDK
  obtain ⟨hAf, hCf⟩ :=
    endpoint_values_eq_of_openSegment_max f A C o hoAC hAmax hCmax
  obtain ⟨hBf, hDf⟩ :=
    endpoint_values_eq_of_openSegment_max f B D o hoBD hBmax hDmax
  let v : E := C - A
  let w : E := B - A
  let delta : ℝ := PlanarArea.det2 v w
  have hdelta : delta ≠ 0 := by
    exact ne_of_lt (by simpa only [delta, v, w] using hACB)
  have hfv : f v = 0 := by
    dsimp only [v]
    rw [map_sub, hCf, hAf, sub_self]
  have hfw : f w = 0 := by
    dsimp only [w]
    rw [map_sub, hBf, hAf, sub_self]
  apply hfne
  ext x
  rw [show x = (PlanarArea.det2 x w / delta) • v +
      (PlanarArea.det2 v x / delta) • w by
    simpa only [delta] using cramer_decomp v w x hdelta]
  simp only [map_add, map_smul, hfv, hfw, smul_zero, add_zero,
    zero_apply]

/-! ## House-trap audit

1. **Strong law of small numbers:** the proof is symbolic; the square below is
   only a nonvacuity witness and supplies no inductive evidence.
2. **Vacuity and triviality:** the unit-square diagonals inhabit all three
   hypotheses; an independent `simp?` probe makes no progress on the headline.
3. **Hypothesis drift:** both open-segment hypotheses and the strict determinant
   sign are used. The sign-specialized `det2 < 0` scope, stronger than bare
   noncollinearity, is stated explicitly and is exactly the B91 orientation.
4. **Junk values:** the statement contains no division, inverse, square root,
   logarithm, natural subtraction, predecessor, or empty supremum/infimum;
   vector subtraction in `E` is total.
5. **Degenerate cases:** the strict determinant excludes collinearity and
   coincidences among `A`, `B`, and `C`; together with the two strict
   open-segment memberships it excludes a collapsed second diagonal and
   endpoint contact.
6. **Quantifier order:** `A`, `B`, `C`, `D`, and `o` are fixed before the three
   hypotheses; the theorem is pointwise in a supplied common point and chooses
   no uniform data.
7. **Definition drift:** `E` is ordinary `ℝ²`, `det2` is the coordinate
   determinant, `openSegment` uses strictly positive affine coefficients,
   `convexHull` is the literal four-point hull, and `interior` is ambient
   two-dimensional interior rather than relative interior.
8. **Induction anchoring:** no induction or recursion occurs.
9. **WLOG and false symmetry:** no relabelling or reflection is performed; the
   negative orientation is consumed exactly as stated, while the positive
   labelled case is outside this helper's scope.
10. **Circular dependency:** the proof path ends in finite convex separation
    and coordinate linear algebra; B91, CVX, B12/C1, and every `sorryAx`
    descendant are absent from the axiom closure.
-/

/-- The hypotheses are inhabited by the two diagonals of the unit square. -/
example :
    ∃ (A B C D o : E),
      o ∈ openSegment ℝ A C ∧
      o ∈ openSegment ℝ B D ∧
      PlanarArea.det2 (C - A) (B - A) < 0 := by
  refine ⟨!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(1 : ℝ), 1],
    !₂[(0 : ℝ), 1], !₂[(1 / 2 : ℝ), 1 / 2], ?_, ?_, ?_⟩
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> norm_num
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> norm_num
  · norm_num [PlanarArea.det2]

#print axioms mem_interior_convexHull_four_of_crossing

end MathLab.PolygonRearrangement.FourPointCrossingInteriorScratch
