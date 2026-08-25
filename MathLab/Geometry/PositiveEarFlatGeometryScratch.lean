/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonRearrangement

/-!
# Flat-vertex geometry for positive-ear removal

Admission-free finite geometry for the collinear branch of B95.  The key
point is that determinant zero alone permits backtracking; the production
simple-cycle edge-intersection equality rules it out and forces the listed
middle vertex to lie strictly between its cyclic neighbours.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PositiveEarFlatGeometryScratch

/-- In a cyclic type of cardinality at least four, the predecessor and
successor of an index are distinct. -/
theorem cyclic_predecessor_ne_successor_of_four {n : ℕ}
    (hcard : 4 ≤ n + 1) (i : Fin (n + 1)) :
    (finRotate (n + 1)).symm i ≠ finRotate (n + 1) i := by
  letI : NeZero (n + 1) := ⟨by omega⟩
  intro h
  by_cases hi0 : i = 0
  · subst i
    have hprev : (finRotate (n + 1)).symm (0 : Fin (n + 1)) =
        Fin.last n := by
      apply (finRotate (n + 1)).injective
      simp
    have hzeroLast : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_zero, Fin.val_last] at hv
      omega
    have hnext := coe_finRotate_of_ne_last hzeroLast
    have hv := congrArg Fin.val h
    have hleft :
        ((finRotate (n + 1)).symm (0 : Fin (n + 1))).val = n := by
      rw [hprev]
      rfl
    rw [hleft, hnext] at hv
    simp only [Fin.val_zero] at hv
    omega
  by_cases hilast : i = Fin.last n
  · subst i
    rw [finRotate_last] at h
    have hlast0 : (Fin.last n : Fin (n + 1)) ≠ 0 := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_last, Fin.val_zero] at hv
      omega
    have hprev := coe_finRotate_symm_of_ne_zero hlast0
    have hv := congrArg Fin.val h
    rw [hprev] at hv
    simp only [Fin.val_last, Fin.val_zero] at hv
    omega
  have hprev := coe_finRotate_symm_of_ne_zero hi0
  have hnext := coe_finRotate_of_ne_last hilast
  have hv := congrArg Fin.val h
  rw [hprev, hnext] at hv
  omega

private theorem eq_smul_of_det2_eq_zero (u v : E) (hu : u ≠ 0)
    (hdet : PlanarArea.det2 v u = 0) : ∃ t : ℝ, v = t • u := by
  by_cases hu0 : u 0 = 0
  · have hu1 : u 1 ≠ 0 := by
      intro hu1
      apply hu
      ext c
      fin_cases c
      · exact hu0
      · exact hu1
    refine ⟨v 1 / u 1, ?_⟩
    ext c
    fin_cases c
    · have hv0 : v 0 = 0 := by
        simp only [PlanarArea.det2, hu0, mul_zero, sub_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_right hu1
      simp [hv0, hu0]
    · change v 1 = (v 1 / u 1) * u 1
      field_simp
  · refine ⟨v 0 / u 0, ?_⟩
    ext c
    fin_cases c
    · change v 0 = (v 0 / u 0) * u 0
      field_simp
    · simp only [PlanarArea.det2] at hdet
      change v 1 = (v 0 / u 0) * u 1
      field_simp
      linarith

/-- Two nondegenerate collinear incident segments which have exactly their
listed common endpoints cannot backtrack.  Their shared listed vertex is
therefore strictly between the two outer endpoints. -/
theorem sbtw_of_det2_eq_zero_of_adjacent_segment_intersection
    (p q r : E) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (hinter : segment ℝ p q ∩ segment ℝ q r =
      ({p, q} : Set E) ∩ ({q, r} : Set E))
    (hdet : PlanarArea.det2 (q - p) (r - p) = 0) :
    Sbtw ℝ p q r := by
  have hdet' : PlanarArea.det2 (r - q) (q - p) = 0 := by
    simp only [PlanarArea.det2, PiLp.sub_apply] at hdet ⊢
    linarith
  have hu : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  obtain ⟨t, ht⟩ := eq_smul_of_det2_eq_zero (q - p) (r - q) hu hdet'
  have ht0 : t ≠ 0 := by
    intro ht0
    have : r - q = 0 := by simp [ht, ht0]
    exact hqr (sub_eq_zero.mp this).symm
  have htpos : 0 < t := by
    by_contra hnot
    have htneg : t < 0 := lt_of_le_of_ne (le_of_not_gt hnot) ht0
    by_cases htcase : t ≤ -1
    · let s : ℝ := -1 / t
      have hs0 : 0 ≤ s := by
        dsimp [s]
        exact div_nonneg_of_nonpos (by norm_num) htneg.le
      have hs1 : s ≤ 1 := by
        have hst : s * t = -1 := by
          dsimp [s]
          field_simp
        nlinarith
      have hpseg : p ∈ segment ℝ q r := by
        have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, hs1⟩
        have hm := lineMap_mem_segment ℝ q r hs
        convert hm using 1
        simp only [AffineMap.lineMap_apply, vadd_eq_add, s]
        ext c
        have htc := congrArg (fun x : E => x c) ht
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at htc
        simp only [vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]
        field_simp
        linarith
      have hpinter : p ∈ segment ℝ p q ∩ segment ℝ q r :=
        ⟨left_mem_segment ℝ p q, hpseg⟩
      rw [hinter] at hpinter
      simp only [Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hpinter
      exact hpinter.2.elim hpq hpr
    · have htgt : -1 < t := lt_of_not_ge htcase
      let s : ℝ := 1 + t
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hs1 : s ≤ 1 := by dsimp [s]; linarith
      have hrseg : r ∈ segment ℝ p q := by
        have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, hs1⟩
        have hm := lineMap_mem_segment ℝ p q hs
        convert hm using 1
        simp only [AffineMap.lineMap_apply, vadd_eq_add, s]
        ext c
        have htc := congrArg (fun x : E => x c) ht
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at htc
        simp only [vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]
        linarith
      have hrinter : r ∈ segment ℝ p q ∩ segment ℝ q r :=
        ⟨hrseg, right_mem_segment ℝ q r⟩
      rw [hinter] at hrinter
      simp only [Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hrinter
      exact hrinter.1.elim hpr.symm hqr.symm
  have hspos : 0 < 1 / (1 + t) := by positivity
  have hsone : 1 / (1 + t) < 1 := by
    rw [div_lt_one (by linarith : 0 < 1 + t)]
    linarith
  have hqseg : q ∈ segment ℝ p r := by
    have hs : 1 / (1 + t) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hspos.le, hsone.le⟩
    have hm := lineMap_mem_segment ℝ p r hs
    convert hm using 1
    simp only [AffineMap.lineMap_apply, vadd_eq_add]
    ext c
    have htc := congrArg (fun x : E => x c) ht
    simp only [vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] at htc ⊢
    field_simp
    linarith
  exact ⟨mem_segment_iff_wbtw.mp hqseg, hpq.symm, hqr⟩

/-- A point between two endpoints subdivides their closed segment into the
two incident closed subsegments. -/
theorem segment_union_segment_eq_of_wbtw (p q r : E)
    (hq : Wbtw ℝ p q r) :
    segment ℝ p q ∪ segment ℝ q r = segment ℝ p r := by
  apply Set.Subset.antisymm
  · apply Set.union_subset
    · exact (convex_segment p r).segment_subset
        (left_mem_segment ℝ p r) hq.mem_segment
    · exact (convex_segment p r).segment_subset
        hq.mem_segment (right_mem_segment ℝ p r)
  · intro x hx
    have hxw : Wbtw ℝ p x r := mem_segment_iff_wbtw.mp hx
    rw [Wbtw, affineSegment] at hq hxw
    rcases hq with ⟨t, ht, rfl⟩
    rcases hxw with ⟨s, hs, rfl⟩
    by_cases hst : s ≤ t
    · left
      apply mem_segment_iff_wbtw.mpr
      simpa only [AffineMap.lineMap_apply] using
        (wbtw_smul_vadd_smul_vadd_of_nonneg_of_le p (r -ᵥ p) hs.1 hst)
    · right
      have hts : t ≤ s := le_of_not_ge hst
      have hpqx : Wbtw ℝ p (AffineMap.lineMap p r t)
          (AffineMap.lineMap p r s) := by
        simpa only [AffineMap.lineMap_apply] using
          (wbtw_smul_vadd_smul_vadd_of_nonneg_of_le p (r -ᵥ p) ht.1 hts)
      exact (mem_segment_iff_wbtw.mpr
        ((show Wbtw ℝ p (AffineMap.lineMap p r s) r from by
          rw [Wbtw, affineSegment]
          exact ⟨s, hs, rfl⟩).trans_left_right hpqx))

/-- Adding a point already between the endpoints does not enlarge their
convex hull. -/
theorem convexHull_triple_eq_segment_of_wbtw (p q r : E)
    (hq : Wbtw ℝ p q r) :
    convexHull ℝ ({p, q, r} : Set E) = segment ℝ p r := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨left_mem_segment ℝ p r, hq.mem_segment,
        right_mem_segment ℝ p r⟩
    · exact convex_segment p r
  · exact segment_subset_convexHull (by simp) (by simp)

/-- In a production simple cycle with at least four vertices, a zero
candidate-ear determinant forces a genuine straight boundary subdivision,
not a collinear reversal. -/
theorem flat_ear_sbtw {n : ℕ} (F : Polygon E (n + 1))
    (hcard : 4 ≤ n + 1) (hF : IsSimplePositiveCycle F)
    (i : Fin (n + 1))
    (hdet : triangleFaceDet F (earTriple i) = 0) :
    Sbtw ℝ (F ((finRotate (n + 1)).symm i)) (F i)
      (F (finRotate (n + 1) i)) := by
  let a : Fin (n + 1) := (finRotate (n + 1)).symm i
  let c : Fin (n + 1) := finRotate (n + 1) i
  have hEdges : F.HasNondegenerateEdges := hF.2.2.1
  have hInject : Function.Injective F.vertices := hF.2.1
  have ha_i : a ≠ i := by
    intro hai
    have hne := hEdges a
    apply hne
    rw [show finRotate (n + 1) a = i by
      exact Equiv.apply_symm_apply (finRotate (n + 1)) i]
    exact congrArg F.vertices hai
  have hpq : F a ≠ F i := by
    have hne := hEdges a
    simpa only [a, Equiv.apply_symm_apply] using hne
  have hqr : F i ≠ F c := hEdges i
  have hpr : F a ≠ F c := by
    exact hInject.ne (cyclic_predecessor_ne_successor_of_four hcard i)
  have hinter : segment ℝ (F a) (F i) ∩ segment ℝ (F i) (F c) =
      ({F a, F i} : Set E) ∩ ({F i, F c} : Set E) := by
    have h := hF.2.2.2.1 a i ha_i
    simpa only [Polygon.edgeSet, affineSegment_eq_segment, edgeEndpoints,
      a, c, Equiv.apply_symm_apply] using h
  apply sbtw_of_det2_eq_zero_of_adjacent_segment_intersection
    (F a) (F i) (F c) hpq hqr hpr hinter
  simpa only [triangleFaceDet, earTriple, a, c] using hdet

#print axioms cyclic_predecessor_ne_successor_of_four
#print axioms sbtw_of_det2_eq_zero_of_adjacent_segment_intersection
#print axioms segment_union_segment_eq_of_wbtw
#print axioms convexHull_triple_eq_segment_of_wbtw
#print axioms flat_ear_sbtw

end MathLab.PolygonRearrangement.PositiveEarFlatGeometryScratch
