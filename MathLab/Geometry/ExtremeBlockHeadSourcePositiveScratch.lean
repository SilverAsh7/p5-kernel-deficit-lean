/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.ExtremeBlockHeadRadialOrderDichotomyScratch
import MathLab.Geometry.PolygonGenericSupportDirectionScratch
import MathLab.Geometry.PolygonSupportCornerProofScratch
import MathLab.Geometry.ConvexHullTwoArcCutpointsScratch
import MathLab.Geometry.PolygonHullOrientationAnchorScratch
import MathLab.Geometry.PolygonSupportTruncatedArcsScratch
import MathLab.Geometry.SupportReversedDiagonalOrientationScratch
import MathLab.Geometry.FourPointCrossingInteriorScratch

/-!
# A positive source chord among the extreme block heads

This module attacks the sole orientation-sensitive residue after radial
adjacency: a positively oriented simple source cycle must have at least one
successive extreme-head chord which turns positively about a hull-interior
point.  The first declarations build the strict-support anchor used by the
crosscut proof without presupposing either cyclic orientation.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.ExtremeBlockHeadSourcePositiveScratch

open HullBoundaryBlockCertificateScratch
open ExtremeBlockHeadCyclicOrderProofScratch
open PolygonFinZModBridgeScratch
open PolygonJordanBridgeScratch
open PolygonEarSelectorGeometryScratch
open PolygonDirectionCoordinateScratch
open PolygonDirectionalLocalLeftScratch
open PolygonDiagonalSplitScratch
open PolygonSupportCornerProofScratch
open PolygonGenericSupportDirectionScratch
open ConvexHullTwoArcCutpointsScratch
open PolygonHullRadialSpokeScratch
open ModelCurveRadialCutPairScratch
open PolygonHullOrientationAnchorScratch
open PolygonExtremeSuccessorArcPackagingScratch
open B99PackagingScratch
open PolygonSupportTruncatedArcsScratch
open SupportReversedDiagonalOrientationScratch
open FourPointOpenSegmentCrossingScratch
open FourPointCrossingInteriorScratch
open FiniteCyclicAdjacencyRigidityScratch
open ExtremeBlockHeadRadialOrderDichotomyScratch

private theorem hgt_affineCombination (u z w : E) (a b : ℝ) :
    Schoenflies.hgt u (a • z + b • w) =
      a * Schoenflies.hgt u z + b * Schoenflies.hgt u w := by
  simp only [Schoenflies.hgt_eq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- The lengths of two distinct entries of a list of lists are bounded by
the length of the full flattening. -/
theorem length_get_add_length_get_le_length_flatten {n : ℕ}
    (blocks : List (List (Fin n))) (i j : Fin blocks.length) (hij : i ≠ j) :
    (blocks.get i).length + (blocks.get j).length ≤
      blocks.flatten.length := by
  classical
  have hsum :
      ∑ t ∈ ({i, j} : Finset (Fin blocks.length)),
          (blocks.get t).length ≤
        ∑ t : Fin blocks.length, (blocks.get t).length := by
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hleft :
      ∑ t ∈ ({i, j} : Finset (Fin blocks.length)),
          (blocks.get t).length =
        (blocks.get i).length + (blocks.get j).length := by
    simp [hij]
  have hright :
      ∑ t : Fin blocks.length, (blocks.get t).length =
        blocks.flatten.length := by
    rw [← List.sum_ofFn]
    rw [List.ofFn_comp']
    rw [List.ofFn_get]
    simp
  rwa [hleft, hright] at hsum

/-- Three pairwise distinct entries likewise contribute at most the full
flattened length. -/
theorem length_get_add_length_get_add_length_get_le_length_flatten {n : ℕ}
    (blocks : List (List (Fin n)))
    (i j k : Fin blocks.length)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (blocks.get i).length + (blocks.get j).length +
        (blocks.get k).length ≤ blocks.flatten.length := by
  classical
  have hsum :
      ∑ t ∈ ({i, j, k} : Finset (Fin blocks.length)),
          (blocks.get t).length ≤
        ∑ t : Fin blocks.length, (blocks.get t).length := by
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hleft :
      ∑ t ∈ ({i, j, k} : Finset (Fin blocks.length)),
          (blocks.get t).length =
        (blocks.get i).length + (blocks.get j).length +
          (blocks.get k).length := by
    simp [hij, hik, hjk]
    omega
  have hright :
      ∑ t : Fin blocks.length, (blocks.get t).length =
        blocks.flatten.length := by
    rw [← List.sum_ofFn]
    rw [List.ofFn_comp']
    rw [List.ofFn_get]
    simp
  rwa [hleft, hright] at hsum

/-- The predecessor and successor source blocks at an extreme head give two
adjacent proper arc lengths whose combined run still omits a source edge.
The three endpoint equalities are stated in the `PrePolygon` index model used
by support truncation. -/
theorem exists_adjacent_extremeBlock_arc_indices {m : ℕ}
    (F : Polygon E (m + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j)
    (start : Fin (m + 3))
    (hr : 3 ≤ (extremeBlocks F start).length)
    (i : Fin (extremeBlocks F start).length) :
    ∃ (b : ZMod (m + 3)) (l k : ℕ),
      1 ≤ l ∧ 1 ≤ k ∧ l + k ≤ m + 2 ∧
      (toPrePolygon F hInjective hEdges).vertex b =
        extremeBlockHeadPolygon F start
          ((finRotate (extremeBlocks F start).length).symm i) ∧
      (toPrePolygon F hInjective hEdges).vertex (b + l) =
        extremeBlockHeadPolygon F start i ∧
      (toPrePolygon F hInjective hEdges).vertex (b + l + k) =
        extremeBlockHeadPolygon F start
          (finRotate (extremeBlocks F start).length i) := by
  classical
  let blocks : List (List (Fin (m + 3))) := extremeBlocks F start
  let iPrev : Fin blocks.length := (finRotate blocks.length).symm i
  let iNext : Fin blocks.length := finRotate blocks.length i
  have hnil : [] ∉ blocks := by
    exact List.nil_notMem_splitBy
      (fun _ y => !(extremeMarker F y)) (extremeSource start)
  let blockPrev := blocks.get iPrev
  let blockCur := blocks.get i
  let blockNext := blocks.get iNext
  have hblockPrev : blockPrev ≠ [] := by
    intro h
    exact hnil (h ▸ List.get_mem blocks iPrev)
  have hblockCur : blockCur ≠ [] := by
    intro h
    exact hnil (h ▸ List.get_mem blocks i)
  have hblockNext : blockNext ≠ [] := by
    intro h
    exact hnil (h ▸ List.get_mem blocks iNext)
  letI : NeZero (m + 3) := ⟨by omega⟩
  have hchainPrev : blockPrev.IsChain
      (fun x y => finRotate (m + 3) x = y) := by
    apply isChain_finRotate_of_mem_splitBy_finRange_rotate
      (by omega) start.val (fun _ y => !(extremeMarker F y))
    simpa only [blockPrev, blocks, extremeBlocks, extremeSource] using
      (List.get_mem blocks iPrev)
  have hchainCur : blockCur.IsChain
      (fun x y => finRotate (m + 3) x = y) := by
    apply isChain_finRotate_of_mem_splitBy_finRange_rotate
      (by omega) start.val (fun _ y => !(extremeMarker F y))
    simpa only [blockCur, blocks, extremeBlocks, extremeSource] using
      (List.get_mem blocks i)
  have hboundaryPrev :
      finRotate (m + 3) (blockPrev.getLast hblockPrev) =
        blockCur.head hblockCur := by
    have h := splitBy_finRange_rotate_cyclicBoundary
      (by omega : 0 < m + 3) start.val
      (fun _ y => !(extremeMarker F y)) iPrev
    have hindex :
        finRotate (extremeBlocks F start).length iPrev = i := by
      simpa only [blocks, iPrev] using
        (Equiv.apply_symm_apply (finRotate blocks.length) i)
    have hindex' :
        finRotate
          (List.splitBy (fun _ y => !(extremeMarker F y))
            ((List.finRange (m + 3)).rotate start.val)).length iPrev = i := by
      apply Fin.ext
      exact congrArg Fin.val hindex
    rw [hindex'] at h
    simpa only [blockPrev, blockCur, blocks, extremeBlocks,
      extremeSource] using h
  have hboundaryCur :
      finRotate (m + 3) (blockCur.getLast hblockCur) =
        blockNext.head hblockNext := by
    have h := splitBy_finRange_rotate_cyclicBoundary
      (by omega : 0 < m + 3) start.val
      (fun _ y => !(extremeMarker F y)) i
    dsimp only [blockCur, blockNext, iNext, blocks, extremeBlocks,
      extremeSource] at h ⊢
    exact h
  let b : ZMod (m + 3) := ((blockPrev.head hblockPrev).val : ℕ)
  let l : ℕ := blockPrev.length
  let k : ℕ := blockCur.length
  have hl : 1 ≤ l := by
    dsimp only [l]
    exact List.length_pos_iff.mpr hblockPrev
  have hk : 1 ≤ k := by
    dsimp only [k]
    exact List.length_pos_iff.mpr hblockCur
  have hrotateNe (t : Fin blocks.length) : finRotate blocks.length t ≠ t := by
    intro hfix
    apply FiniteCyclicAdjacencyRigidityScratch.finRotate_sq_ne_of_three_le
      (by simpa only [blocks] using hr) t
    calc
      finRotate blocks.length (finRotate blocks.length t) =
          finRotate blocks.length t := congrArg (finRotate blocks.length) hfix
      _ = t := hfix
  have hPrevCur : iPrev ≠ i := by
    intro h
    apply hrotateNe i
    calc
      finRotate blocks.length i = finRotate blocks.length iPrev :=
        congrArg (finRotate blocks.length) h.symm
      _ = i := Equiv.apply_symm_apply (finRotate blocks.length) i
  have hCurNext : i ≠ iNext := by
    exact Ne.symm (hrotateNe i)
  have hPrevNext : iPrev ≠ iNext := by
    intro h
    apply FiniteCyclicAdjacencyRigidityScratch.finRotate_sq_ne_of_three_le
      (by simpa only [blocks] using hr) i
    calc
      finRotate blocks.length (finRotate blocks.length i) =
          finRotate blocks.length iPrev := congrArg (finRotate blocks.length) h.symm
      _ = i := Equiv.apply_symm_apply (finRotate blocks.length) i
  have hthree :=
    length_get_add_length_get_add_length_get_le_length_flatten
      blocks iPrev i iNext hPrevCur hPrevNext hCurNext
  have hflat : blocks.flatten = extremeSource start := by
    simpa only [blocks, extremeBlocks] using
      (List.flatten_splitBy
        (fun _ y => !(extremeMarker F y)) (extremeSource start))
  have hflatLen : blocks.flatten.length = m + 3 := by
    rw [hflat]
    simp [extremeSource]
  have hnextPos : 1 ≤ (blocks.get iNext).length := by
    exact List.length_pos_iff.mpr (by
      simpa only [blockNext] using hblockNext)
  have hlk : l + k ≤ m + 2 := by
    dsimp only [l, k, blockPrev, blockCur]
    rw [hflatLen] at hthree
    omega
  have hendPrev : b + l =
      (((blockCur.head hblockCur).val : ℕ) : ZMod (m + 3)) := by
    simpa only [b, l] using
      natCast_head_add_length_eq_next_head
        blockPrev blockCur hblockPrev hblockCur hchainPrev hboundaryPrev
  have hendCur :
      (((blockCur.head hblockCur).val : ℕ) : ZMod (m + 3)) + k =
        (((blockNext.head hblockNext).val : ℕ) : ZMod (m + 3)) := by
    simpa only [k] using
      natCast_head_add_length_eq_next_head
        blockCur blockNext hblockCur hblockNext hchainCur hboundaryCur
  refine ⟨b, l, k, hl, hk, hlk, ?_, ?_, ?_⟩
  · have hvertex := toPrePolygon_vertex_natCast
      F hInjective hEdges (blockPrev.head hblockPrev)
    simpa only [b, blockPrev, iPrev, blocks, extremeBlockHeadPolygon,
      blockHeadPolygon, extremeBlocks] using hvertex
  · rw [hendPrev]
    have hvertex := toPrePolygon_vertex_natCast
      F hInjective hEdges (blockCur.head hblockCur)
    simpa only [blockCur, blocks, extremeBlockHeadPolygon,
      blockHeadPolygon, extremeBlocks] using hvertex
  · rw [hendPrev, hendCur]
    have hvertex := toPrePolygon_vertex_natCast
      F hInjective hEdges (blockNext.head hblockNext)
    simpa only [blockNext, iNext, blocks, extremeBlockHeadPolygon,
      blockHeadPolygon, extremeBlocks] using hvertex

/-- A listed vertex which is the unique minimum of a determinant-height
functional is an extreme point of the finite vertex hull. -/
theorem mem_extremePoints_convexHull_range_of_unique_hgt_min {n : ℕ}
    (F : Polygon E n) (u : E) (p : Fin n)
    (hmin : ∀ j : Fin n, j ≠ p →
      Schoenflies.hgt u (F p) < Schoenflies.hgt u (F j)) :
    F p ∈ extremePoints ℝ (convexHull ℝ (Set.range F.vertices)) := by
  let c : ℝ := Schoenflies.hgt u (F p)
  let K : Set E := convexHull ℝ (Set.range F.vertices)
  have hpK : F p ∈ K := subset_convexHull ℝ _ ⟨p, rfl⟩
  have hRangeLower : Set.range F.vertices ⊆
      {z : E | c ≤ Schoenflies.hgt u z} := by
    rintro z ⟨j, rfl⟩
    by_cases hjp : j = p
    · subst j
      change Schoenflies.hgt u (F p) ≤ Schoenflies.hgt u (F p)
      exact le_rfl
    · exact (hmin j hjp).le
  have hLower : ∀ z ∈ K, c ≤ Schoenflies.hgt u z := by
    intro z hz
    exact convexHull_min hRangeLower (convex_halfSpace_ge
      (f := fun x : E => Schoenflies.hgt u x) ⟨by
      intro a b
      simp only [Schoenflies.hgt_eq, PiLp.add_apply]
      ring, by
      intro a b
      simp only [Schoenflies.hgt_eq, PiLp.smul_apply, smul_eq_mul]
      ring⟩ c) hz
  have hFace : {z ∈ K | Schoenflies.hgt u z = c} ⊆ {F p} := by
    have hFace' := convexHull_union_minFace_subset_segment
      (A := Set.range F.vertices) (B := (∅ : Set E))
      (u := u) (x := F p) (y := F p) (c := c)
      (by rfl) (by rfl)
      (by
        intro z hz hzp
        obtain ⟨j, rfl⟩ := hz
        apply hmin j
        intro hjp
        subst j
        exact hzp rfl)
      (by simp)
    simpa only [Set.union_empty, K, segment_same] using hFace'
  rw [mem_extremePoints]
  refine ⟨hpK, ?_⟩
  intro z hzK w hwK hpOpen
  obtain ⟨a, b, ha, hb, hab, hpEq⟩ := hpOpen
  have hHeightEq :
      Schoenflies.hgt u (F p) =
        a * Schoenflies.hgt u z + b * Schoenflies.hgt u w := by
    rw [← hpEq, hgt_affineCombination]
  have hzHeight : Schoenflies.hgt u z = c := by
    have hzLower := hLower z hzK
    have hwLower := hLower w hwK
    dsimp only [c] at hzLower hwLower hHeightEq ⊢
    apply le_antisymm
    · by_contra hnot
      have hzStrict : Schoenflies.hgt u (F p) < Schoenflies.hgt u z :=
        lt_of_not_ge hnot
      have haStrict := mul_lt_mul_of_pos_left hzStrict ha
      have hbWeak := mul_le_mul_of_nonneg_left hwLower hb.le
      have hsum :
          (a + b) * Schoenflies.hgt u (F p) <
            a * Schoenflies.hgt u z + b * Schoenflies.hgt u w := by
        calc
          (a + b) * Schoenflies.hgt u (F p) =
              a * Schoenflies.hgt u (F p) +
                b * Schoenflies.hgt u (F p) := by ring
          _ < a * Schoenflies.hgt u z +
                b * Schoenflies.hgt u w :=
            add_lt_add_of_lt_of_le haStrict hbWeak
      rw [hab, one_mul, ← hHeightEq] at hsum
      exact (lt_irrefl _ hsum)
    · exact hzLower
  have hwHeight : Schoenflies.hgt u w = c := by
    have hzLower := hLower z hzK
    have hwLower := hLower w hwK
    dsimp only [c] at hzLower hwLower hHeightEq hzHeight ⊢
    apply le_antisymm
    · by_contra hnot
      have hwStrict : Schoenflies.hgt u (F p) < Schoenflies.hgt u w :=
        lt_of_not_ge hnot
      have haWeak := mul_le_mul_of_nonneg_left hzLower ha.le
      have hbStrict := mul_lt_mul_of_pos_left hwStrict hb
      have hsum :
          (a + b) * Schoenflies.hgt u (F p) <
            a * Schoenflies.hgt u z + b * Schoenflies.hgt u w := by
        calc
          (a + b) * Schoenflies.hgt u (F p) =
              a * Schoenflies.hgt u (F p) +
                b * Schoenflies.hgt u (F p) := by ring
          _ < a * Schoenflies.hgt u z +
                b * Schoenflies.hgt u w :=
            add_lt_add_of_le_of_lt haWeak hbStrict
      rw [hab, one_mul, ← hHeightEq] at hsum
      exact (lt_irrefl _ hsum)
    · exact hwLower
  have hzSingleton : z ∈ ({F p} : Set E) := hFace ⟨hzK, hzHeight⟩
  have hwSingleton : w ∈ ({F p} : Set E) := hFace ⟨hwK, hwHeight⟩
  exact ⟨Set.mem_singleton_iff.mp hzSingleton,
    Set.mem_singleton_iff.mp hwSingleton⟩

/-- A positive simple cycle has a listed strict support minimum which is an
extreme block head and whose source corner is strictly left-turning.  This is
the exact noncircular geometric anchor before the two incident source arcs
are paired with the two radial hull neighbours. -/
theorem exists_strictSupport_extremeBlockHead_positiveCorner {m : ℕ}
    (F : Polygon E (m + 3)) (hF : IsSimplePositiveCycle F) :
    ∃ (u : E) (p : Fin (m + 3))
      (i : Fin (extremeBlocks F p).length),
      Schoenflies.Plane.IsDirection u ∧
      F p ∈ extremePoints ℝ
        (convexHull ℝ (Set.range F.vertices)) ∧
      extremeBlockHeadPolygon F p i = F p ∧
      (∀ j : Fin (m + 3), j ≠ p →
        Schoenflies.hgt u (F p) < Schoenflies.hgt u (F j)) ∧
      0 < cornerDet
        (toPrePolygon F hF.2.1 hF.2.2.2.1) (finToZMod p) := by
  obtain ⟨u, p, hu, hle, hstrict⟩ :=
    exists_direction_strictGlobalMinimum F (by omega) hF.2.1
  have hpExtreme : F p ∈ extremePoints ℝ
      (convexHull ℝ (Set.range F.vertices)) :=
    mem_extremePoints_convexHull_range_of_unique_hgt_min F u p hstrict
  let H := extremeBlockHeadPolygon F p
  have hHRange : Set.range H.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range F.vertices)) := by
    simpa only [H] using range_extremeBlockHeadPolygon F p hpExtreme
  obtain ⟨i, hi⟩ : ∃ i : Fin (extremeBlocks F p).length, H i = F p := by
    rw [← hHRange] at hpExtreme
    exact hpExtreme
  let P := toPrePolygon F hF.2.1 hF.2.2.2.1
  have hPreArea : 0 < prePolygonShoelace P := by
    dsimp only [P]
    rw [prePolygonShoelace_toPrePolygon]
    exact hF.2.2.2.2
  have hLeft : BoundaryInsideLocallyLeft P :=
    boundaryInsideLocallyLeft_of_shoelace_pos P hPreArea
  letI : Fact (1 < m + 3) := ⟨by omega⟩
  have hStrictZ : IsStrictPreSupportMinimum P u (finToZMod p) := by
    refine ⟨?_, ?_, ?_⟩
    · intro z
      have hz := hle (zmodToFin z)
      simpa only [P, toPrePolygon_vertex_zmod,
        zmodToFin_finToZMod] using hz
    · have hne : zmodToFin (finToZMod p - 1) ≠ p := by
        intro h
        have h' : zmodToFin (finToZMod p - 1) =
            zmodToFin (finToZMod p) := by
          simpa only [zmodToFin_finToZMod] using h
        exact pred_ne_self (finToZMod p)
          ((finZModEquiv m).symm.injective h')
      have h := hstrict (zmodToFin (finToZMod p - 1)) hne
      simpa only [P, toPrePolygon_vertex_zmod,
        zmodToFin_finToZMod] using h
    · have hne : zmodToFin (finToZMod p + 1) ≠ p := by
        intro h
        have h' : zmodToFin (finToZMod p + 1) =
            zmodToFin (finToZMod p) := by
          simpa only [zmodToFin_finToZMod] using h
        exact Schoenflies.ClosedPolygon.succ_ne_self (finToZMod p)
          ((finZModEquiv m).symm.injective h')
      have h := hstrict (zmodToFin (finToZMod p + 1)) hne
      simpa only [P, toPrePolygon_vertex_zmod,
        zmodToFin_finToZMod] using h
  refine ⟨u, p, i, hu, hpExtreme, ?_, hstrict, ?_⟩
  · simpa only [H] using hi
  · exact cornerDet_pos_of_strictPreSupportMinimum P hLeft u
      (finToZMod p) hStrictZ

/-! ## Orientation at the crossing of the reverse-pairing diagonals -/

/-- Moving the base point into the open segment from `A` to `C` turns the
strict right-side sign of `B` into a positive radial determinant from `A` to
`B`. -/
theorem det2_sub_pos_of_mem_openSegment_of_det2_neg
    (A B C o : E) (ho : o ∈ openSegment ℝ A C)
    (hACB : PlanarArea.det2 (C - A) (B - A) < 0) :
    0 < PlanarArea.det2 (A - o) (B - o) := by
  obtain ⟨a, b, ha, hb, hab, hoeq⟩ := ho
  have hdet :
      PlanarArea.det2 (A - o) (B - o) =
        -b * PlanarArea.det2 (C - A) (B - A) := by
    rw [← hoeq]
    have haeq : a = 1 - b := by linarith
    rw [haeq]
    simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdet]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hb) hACB

/-- Positive orientation is unchanged when two nonzero rays are normalized.
The nonzeroness is forced by the strict determinant hypothesis itself. -/
theorem det2_normalize_pos_of_det2_pos (v w : E)
    (hvw : 0 < PlanarArea.det2 v w) :
    0 < PlanarArea.det2
      (NormedSpace.normalize v) (NormedSpace.normalize w) := by
  have hv : v ≠ 0 := by
    intro h
    subst v
    have hz : PlanarArea.det2 (0 : E) w = 0 := by
      simp [PlanarArea.det2]
    rw [hz] at hvw
    exact (lt_irrefl (0 : ℝ)) hvw
  have hw : w ≠ 0 := by
    intro h
    subst w
    have hz : PlanarArea.det2 v (0 : E) = 0 := by
      simp [PlanarArea.det2]
    rw [hz] at hvw
    exact (lt_irrefl (0 : ℝ)) hvw
  have hvNorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hwNorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [NormedSpace.normalize, NormedSpace.normalize]
  have hscale :
      PlanarArea.det2 (‖v‖⁻¹ • v) (‖w‖⁻¹ • w) =
        ‖v‖⁻¹ * ‖w‖⁻¹ * PlanarArea.det2 v w := by
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hscale]
  exact mul_pos (mul_pos (inv_pos.mpr hvNorm) (inv_pos.mpr hwNorm)) hvw

/-- Every point of the finite vertex hull has translated sup norm below the
canonical outer-square shrink scale. -/
theorem supNorm_sub_lt_hullShrinkScale_of_mem_convexHull {n : ℕ}
    (F : Polygon E n) (o x : E)
    (hx : x ∈ convexHull ℝ (Set.range F.vertices)) :
    Schoenflies.Plane.supNorm (x - o) < hullShrinkScale F o := by
  have hOpen := shrinkFrom_convexHull_subset_openSquare F o hx
  rw [Schoenflies.mem_openSquare_zero_one] at hOpen
  change Schoenflies.Plane.supNorm
    ((hullShrinkScale F o)⁻¹ • (x - o)) < 1 at hOpen
  rw [Schoenflies.Plane.supNorm_smul,
    abs_of_pos (inv_pos.mpr (hullShrinkScale_pos F o))] at hOpen
  exact (inv_mul_lt_one₀ (hullShrinkScale_pos F o)).mp hOpen

/-- Reindexing a strict radial enumeration turns the audited one-turn chord
support theorem into support inequalities for the conjugated successor in
the original indexing. -/
theorem conjugateFinRotate_chordSupport_of_strictRadialEnum {r : ℕ}
    (H : Polygon E r) (o : E) (hr : 3 ≤ r)
    (hHInjective : Function.Injective H.vertices)
    (hHExtremeSelf : Set.range H.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range H.vertices)))
    (ho : o ∈ interior (convexHull ℝ (Set.range H.vertices)))
    (key : Fin r → ℝ)
    (hkey : key = fun i =>
      Complex.arg
        (Complex.orthonormalBasisOneI.repr.symm
          (NormedSpace.normalize (H i - o))))
    (enum : Fin r ≃ Fin r)
    (hEnum : StrictMono (fun t => key (enum.symm t))) :
    ∀ i j : Fin r,
      0 ≤ PlanarArea.det2
        (H (conjugateFinRotate enum i) - H i) (H j - H i) := by
  let G : Polygon E r := ⟨fun t => H (enum.symm t)⟩
  have hGInjective : Function.Injective G.vertices := by
    intro a b hab
    exact enum.symm.injective (hHInjective hab)
  have hGRange : Set.range G.vertices = Set.range H.vertices := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨enum.symm t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨enum t, by simp only [G, Equiv.symm_apply_apply]⟩
  have hGExtremeSelf : Set.range G.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range G.vertices)) := by
    rw [hGRange]
    exact hHExtremeSelf
  have hoG : o ∈ interior (convexHull ℝ (Set.range G.vertices)) := by
    rw [hGRange]
    exact ho
  have hGOneTurn : IsOneRadialTurn G o := by
    dsimp only [IsOneRadialTurn]
    refine ⟨0, ?_⟩
    intro a b hab
    simp only [pow_zero, Equiv.Perm.one_apply]
    rw [hkey] at hEnum
    simpa only [G] using hEnum hab
  have hSupport : ∀ a b : Fin r,
      0 ≤ PlanarArea.det2 (edgeVec G a) (G b - G a) :=
    B91Scratch.extremeOneTurn_chordSupport G o hr hGInjective
      hGExtremeSelf hoG hGOneTurn
  intro i j
  simpa only [G, edgeVec, conjugateFinRotate_apply,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
    hSupport (enum i) (enum j)

/-- The same radial-successor chord supports every point of the finite hull,
not only its displayed extreme vertices. -/
theorem conjugateFinRotate_chordSupport_convexHull_of_strictRadialEnum
    {r : ℕ} (H : Polygon E r) (o : E) (hr : 3 ≤ r)
    (hHInjective : Function.Injective H.vertices)
    (hHExtremeSelf : Set.range H.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range H.vertices)))
    (ho : o ∈ interior (convexHull ℝ (Set.range H.vertices)))
    (key : Fin r → ℝ)
    (hkey : key = fun i =>
      Complex.arg
        (Complex.orthonormalBasisOneI.repr.symm
          (NormedSpace.normalize (H i - o))))
    (enum : Fin r ≃ Fin r)
    (hEnum : StrictMono (fun t => key (enum.symm t))) :
    ∀ (i : Fin r) {x : E},
      x ∈ convexHull ℝ (Set.range H.vertices) →
      0 ≤ PlanarArea.det2
        (H (conjugateFinRotate enum i) - H i) (x - H i) := by
  have hVertex := conjugateFinRotate_chordSupport_of_strictRadialEnum
    H o hr hHInjective hHExtremeSelf ho key hkey enum hEnum
  intro i x hx
  let v : E := H (conjugateFinRotate enum i) - H i
  have hRange : Set.range H.vertices ⊆
      {z : E | 0 ≤ PlanarArea.det2 v (z - H i)} := by
    rintro z ⟨j, rfl⟩
    change 0 ≤ PlanarArea.det2 v (H j - H i)
    simpa only [v] using hVertex i j
  have hHalfPlane : Convex ℝ
      {z : E | 0 ≤ PlanarArea.det2 v (z - H i)} := by
    intro a ha b hb s t hs ht hst
    change 0 ≤ PlanarArea.det2 v
      (s • a + t • b - H i)
    have hdet : PlanarArea.det2 v (s • a + t • b - H i) =
        s * PlanarArea.det2 v (a - H i) +
          t * PlanarArea.det2 v (b - H i) := by
      simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      have htEq : t = 1 - s := by linarith
      rw [htEq]
      ring
    rw [hdet]
    exact add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)
  exact convexHull_min hRange hHalfPlane hx

/-- The complete geometric reverse-branch contradiction after support
truncation.  The only branch-specific input is the pair of support
inequalities forced when the source successor is assigned to the radial
predecessor. -/
theorem forward_at_of_reverse_support_truncatedArcs
    {n r : ℕ} (F : Polygon E n)
    (enum : Fin r ≃ Fin r) (i : Fin r)
    {u p xPrev xNext qPrev qNext : E} {c : ℝ}
    {Qin Qout : Set E}
    (hAdjacentAt :
      finRotate r i = conjugateFinRotate enum i ∨
        finRotate r i = (conjugateFinRotate enum).symm i)
    (hu : Schoenflies.Plane.IsDirection u)
    (hpc : Schoenflies.hgt u p < c)
    (hxPrevHeight : Schoenflies.hgt u xPrev = c)
    (hxNextHeight : Schoenflies.hgt u xNext = c)
    (hqPrevHeight : c < Schoenflies.hgt u qPrev)
    (hqNextHeight : c < Schoenflies.hgt u qNext)
    (hcut : PlanarArea.det2 (xPrev - p) (xNext - p) < 0)
    (hReverseSupport :
      finRotate r i = (conjugateFinRotate enum).symm i →
        0 ≤ PlanarArea.det2 (qPrev - p) (xNext - p) ∧
          PlanarArea.det2 (qNext - p) (xPrev - p) ≤ 0)
    (hQin : Schoenflies.IsArcBetween Qin qPrev xPrev)
    (hQout : Schoenflies.IsArcBetween Qout xNext qNext)
    (hQinPoly : Schoenflies.IsPolygonal Qin)
    (hQoutPoly : Schoenflies.IsPolygonal Qout)
    (hArcsDisjoint : Disjoint Qin Qout)
    (hQinGt : Qin \ {xPrev} ⊆
      {z : E | c < Schoenflies.hgt u z})
    (hQoutGt : Qout \ {xNext} ⊆
      {z : E | c < Schoenflies.hgt u z})
    (hUnionF : Qin ∪ Qout ⊆
      convexHull ℝ (Set.range F.vertices))
    (hqPrevExtreme : qPrev ∈ extremePoints ℝ
      (convexHull ℝ (Set.range F.vertices)))
    (hqNextExtreme : qNext ∈ extremePoints ℝ
      (convexHull ℝ (Set.range F.vertices))) :
    finRotate r i = conjugateFinRotate enum i := by
  rcases hAdjacentAt with hForward | hReverse
  · exact hForward
  have hSupport := hReverseSupport hReverse
  obtain ⟨hACB, hACD, hBDA, hBDC⟩ :=
    reversedSupport_diagonal_orientations
      u p xPrev xNext qPrev qNext c hu hpc
      hxPrevHeight hxNextHeight hqPrevHeight hqNextHeight
      hcut hSupport.1 hSupport.2
  have hCrossAC :
      PlanarArea.det2 (qPrev - xPrev) (xNext - xPrev) *
          PlanarArea.det2 (qPrev - xPrev) (qNext - xPrev) < 0 :=
    mul_neg_of_neg_of_pos hACB hACD
  have hCrossBD :
      PlanarArea.det2 (qNext - xNext) (xPrev - xNext) *
          PlanarArea.det2 (qNext - xNext) (qPrev - xNext) < 0 :=
    mul_neg_of_pos_of_neg hBDA hBDC
  obtain ⟨o, hoPrev, hoNext⟩ :=
    exists_mem_openSegments_of_opposite_det2
      xPrev xNext qPrev qNext hCrossAC hCrossBD
  let K₀ : Set E := convexHull ℝ (Qin ∪ Qout)
  have hQinStrict : ∀ z ∈ Qin, z ≠ xPrev →
      c < Schoenflies.hgt u z := by
    intro z hz hzne
    exact hQinGt ⟨hz, by simpa only [Set.mem_singleton_iff] using hzne⟩
  have hQoutStrict : ∀ z ∈ Qout, z ≠ xNext →
      c < Schoenflies.hgt u z := by
    intro z hz hzne
    exact hQoutGt ⟨hz, by simpa only [Set.mem_singleton_iff] using hzne⟩
  have hCutExtreme :
      xPrev ∈ extremePoints ℝ K₀ ∧
        xNext ∈ extremePoints ℝ K₀ := by
    simpa only [K₀] using
      cutpoints_mem_extremePoints_convexHull_union
        hQin.right_mem hQout.left_mem hxPrevHeight hxNextHeight
        hQinStrict hQoutStrict
  have hK₀F : K₀ ⊆ convexHull ℝ (Set.range F.vertices) := by
    exact convexHull_min hUnionF
      (convex_convexHull ℝ (Set.range F.vertices))
  have hqPrevK₀ : qPrev ∈ K₀ := by
    exact subset_convexHull ℝ _ (Or.inl hQin.left_mem)
  have hqNextK₀ : qNext ∈ K₀ := by
    exact subset_convexHull ℝ _ (Or.inr hQout.right_mem)
  have hqPrevExtreme₀ : qPrev ∈ extremePoints ℝ K₀ := by
    exact inter_extremePoints_subset_extremePoints_of_subset hK₀F
      ⟨hqPrevK₀, hqPrevExtreme⟩
  have hqNextExtreme₀ : qNext ∈ extremePoints ℝ K₀ := by
    exact inter_extremePoints_subset_extremePoints_of_subset hK₀F
      ⟨hqNextK₀, hqNextExtreme⟩
  have hFourSubset :
      ({xPrev, xNext, qPrev, qNext} : Set E) ⊆ Qin ∪ Qout := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl hQin.right_mem
    · exact Or.inr hQout.left_mem
    · exact Or.inl hQin.left_mem
    · exact Or.inr hQout.right_mem
  have hoInteriorFour : o ∈ interior
      (convexHull ℝ ({xPrev, xNext, qPrev, qNext} : Set E)) :=
    mem_interior_convexHull_four_of_crossing
      xPrev xNext qPrev qNext o hoPrev hoNext hACB
  have hoK₀ : o ∈ interior K₀ := by
    exact interior_mono (by
      simpa only [K₀] using convexHull_mono hFourSubset) hoInteriorFour
  have hQinK₀ : Qin ⊆ K₀ := by
    intro z hz
    exact subset_convexHull ℝ _ (Or.inl hz)
  have hQoutK₀ : Qout ⊆ K₀ := by
    intro z hz
    exact subset_convexHull ℝ _ (Or.inr hz)
  let R : ℝ := hullShrinkScale F o
  have hRxPrev : Schoenflies.Plane.supNorm (xPrev - o) < R :=
    supNorm_sub_lt_hullShrinkScale_of_mem_convexHull F o xPrev
      (hK₀F (extremePoints_subset hCutExtreme.1))
  have hRqPrev : Schoenflies.Plane.supNorm (qPrev - o) < R :=
    supNorm_sub_lt_hullShrinkScale_of_mem_convexHull F o qPrev
      (hK₀F hqPrevK₀)
  have hRxNext : Schoenflies.Plane.supNorm (xNext - o) < R :=
    supNorm_sub_lt_hullShrinkScale_of_mem_convexHull F o xNext
      (hK₀F (extremePoints_subset hCutExtreme.2))
  have hRqNext : Schoenflies.Plane.supNorm (qNext - o) < R :=
    supNorm_sub_lt_hullShrinkScale_of_mem_convexHull F o qNext
      (hK₀F hqNextK₀)
  have hShrinkK₀ : shrinkFrom o R '' K₀ ⊆
      Schoenflies.Plane.openSquare 0 1 := by
    rintro z ⟨x, hx, rfl⟩
    exact shrinkFrom_convexHull_subset_openSquare F o (hK₀F hx)
  have hoxPrev : o ≠ xPrev := by
    intro h
    exact Set.disjoint_left.mp (disjoint_interior_extremePoints K₀)
      hoK₀ (h ▸ hCutExtreme.1)
  have hoxNext : o ≠ xNext := by
    intro h
    exact Set.disjoint_left.mp (disjoint_interior_extremePoints K₀)
      hoK₀ (h ▸ hCutExtreme.2)
  have hoqPrev : o ≠ qPrev := by
    intro h
    exact Set.disjoint_left.mp (disjoint_interior_extremePoints K₀)
      hoK₀ (h ▸ hqPrevExtreme₀)
  have hoqNext : o ≠ qNext := by
    intro h
    exact Set.disjoint_left.mp (disjoint_interior_extremePoints K₀)
      hoK₀ (h ▸ hqNextExtreme₀)
  let z₁ : Circle := vectorDirection (xPrev - o)
    (sub_ne_zero.mpr (Ne.symm hoxPrev))
  let z₂ : Circle := vectorDirection (qPrev - o)
    (sub_ne_zero.mpr (Ne.symm hoqPrev))
  let w₁ : Circle := vectorDirection (xNext - o)
    (sub_ne_zero.mpr (Ne.symm hoxNext))
  let w₂ : Circle := vectorDirection (qNext - o)
    (sub_ne_zero.mpr (Ne.symm hoqNext))
  have hzAnti : z₂ = -z₁ := by
    exact vectorDirection_sub_eq_neg_of_mem_openSegment hoPrev
      (sub_ne_zero.mpr (Ne.symm hoqPrev))
      (sub_ne_zero.mpr (Ne.symm hoxPrev))
  have hwAnti : w₂ = -w₁ := by
    exact vectorDirection_sub_eq_neg_of_mem_openSegment hoNext
      (sub_ne_zero.mpr (Ne.symm hoqNext))
      (sub_ne_zero.mpr (Ne.symm hoxNext))
  have hRadialRaw :
      0 < PlanarArea.det2 (xPrev - o) (xNext - o) :=
    det2_sub_pos_of_mem_openSegment_of_det2_neg
      xPrev xNext qPrev o hoPrev hACB
  have hRadialNorm : 0 < PlanarArea.det2
      (NormedSpace.normalize (xPrev - o))
      (NormedSpace.normalize (xNext - o)) :=
    det2_normalize_pos_of_det2_pos _ _ hRadialRaw
  have hCircleDet :
      0 < PlanarArea.det2 (circleVector z₁) (circleVector w₁) := by
    simpa only [z₁, w₁, circleVector_vectorDirection] using hRadialNorm
  have hBetween :
      CircleStrictlyBetween z₁ z₂ w₁ ∧
        CircleStrictlyBetween z₂ z₁ w₂ :=
    antipodal_circleStrictlyBetween_of_det2_pos hzAnti hwAnti hCircleDet
  apply conjugateFinRotate_forward_at_of_reverse_radialArc_alternation
    enum i (Or.inr hReverse) hoK₀ hCutExtreme.1 hqPrevExtreme₀
      hCutExtreme.2 hqNextExtreme₀ hQin.reverse hQout
      hQinPoly hQoutPoly hQinK₀ hQoutK₀ hArcsDisjoint
      hRxPrev hRqPrev hRxNext hRqNext hShrinkK₀
  intro _
  simpa only [z₁, z₂, w₁, w₂] using hBetween

/-- The positive source orientation selects the forward branch of the radial
order dichotomy.  This is the complete provider for the audited radial-order
interface used by the extreme-block cyclic-order theorem. -/
theorem extremeBlockHeadRadialOrder_proof :
    ExtremeBlockHeadRadialOrderStatement := by
  classical
  intro n F hF hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨u, p, i, hu, hpExtreme, hi, hmin, hcorner⟩ :=
    exists_strictSupport_extremeBlockHead_positiveCorner F hF
  obtain ⟨o, ho⟩ :=
    interior_convexHull_range_nonempty_of_signedArea_pos
      F hF.1 hF.2.2.2.2
  refine ⟨p, o, hpExtreme, ho, ?_⟩
  let H := extremeBlockHeadPolygon F p
  let r := (extremeBlocks F p).length
  let key : Fin r → ℝ := fun j =>
    Complex.arg
      (Complex.orthonormalBasisOneI.repr.symm
        (NormedSpace.normalize (H j - o)))
  have hHRange : Set.range H.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range F.vertices)) := by
    simpa only [H] using range_extremeBlockHeadPolygon F p hpExtreme
  have hHHull : convexHull ℝ (Set.range H.vertices) =
      convexHull ℝ (Set.range F.vertices) := by
    simpa only [H] using convexHull_extremeBlockHeadPolygon F p hpExtreme
  have hHInjective : Function.Injective H.vertices := by
    simpa only [H] using
      extremeBlockHeadPolygon_injective F p hF.2.1
  have hHExtremeSelf : Set.range H.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range H.vertices)) := by
    rw [hHHull]
    exact hHRange
  have hoH : o ∈ interior (convexHull ℝ (Set.range H.vertices)) := by
    rw [hHHull]
    exact ho
  have hr : 3 ≤ r := by
    apply B99PackagingScratch.three_le_of_interior_convexHull_range_nonempty H
    exact ⟨o, hoH⟩
  obtain ⟨enum, hEnum, hOrientation⟩ :=
    exists_radial_enum_orientation_dichotomy F hF p hpExtreme o ho
  have hRadialHull :=
    conjugateFinRotate_chordSupport_convexHull_of_strictRadialEnum
      H o hr hHInjective hHExtremeSelf hoH key rfl enum hEnum
  have hForward : ∀ j : Fin r,
      finRotate r j = conjugateFinRotate enum j := by
    rcases hOrientation with hAlreadyForward | hReverse
    · exact hAlreadyForward
    · let P := toPrePolygon F hF.2.1 hF.2.2.2.1
      obtain ⟨b, l, k, hl, hk, hlk, hPrev, hMid, hNext⟩ :=
        exists_adjacent_extremeBlock_arc_indices F hF.2.1
          hF.2.2.2.1 p (by simpa only [r] using hr) i
      have hMidEq : P.vertex (b + (l : ZMod (m + 3))) = H i := by
        simpa only [P, H] using hMid
      have hMidIndex : b + (l : ZMod (m + 3)) = finToZMod p := by
        apply P.vertex_inj
        calc
          P.vertex (b + (l : ZMod (m + 3))) = H i := hMidEq
          _ = F p := by simpa only [H] using hi
          _ = P.vertex (finToZMod p) := by
            simp only [P, toPrePolygon_vertex_finToZMod]
      have hminZ : ∀ j : ZMod (m + 3),
          j ≠ b + (l : ZMod (m + 3)) →
          Schoenflies.hgt u (P.vertex (b + (l : ZMod (m + 3)))) <
            Schoenflies.hgt u (P.vertex j) := by
        intro j hj
        have hjp : zmodToFin j ≠ p := by
          intro heq
          apply hj
          apply (finZModEquiv m).symm.injective
          change zmodToFin j = zmodToFin (b + (l : ZMod (m + 3)))
          rw [heq, hMidIndex, zmodToFin_finToZMod]
        calc
          Schoenflies.hgt u
              (P.vertex (b + (l : ZMod (m + 3)))) =
              Schoenflies.hgt u (F p) := by
                rw [hMidIndex]
                simp only [P, toPrePolygon_vertex_finToZMod]
          _ < Schoenflies.hgt u (F (zmodToFin j)) := hmin _ hjp
          _ = Schoenflies.hgt u (P.vertex j) := by
            simp only [P, toPrePolygon_vertex_zmod]
      obtain ⟨c, xPrev, xNext, Qin, Qout, hpc, hc, hxPrevMeet,
          hxNextMeet, hxPrevOpen, hxNextOpen, _hxPrevNext,
          hQin, hQout, hQinPoly, hQoutPoly, _hQinSub, _hQoutSub,
          hArcsDisjoint, hQinGt, hQoutGt, hUnion⟩ :=
        exists_supportLevel_truncatedAdjacentArcs P u b l k
          hl hk hlk hminZ
      have hPrevIndexNe :
          b + (l : ZMod (m + 3)) - 1 ≠
            b + (l : ZMod (m + 3)) := by
        intro heq
        exact Schoenflies.ClosedPolygon.one_ne_zero' (m := m)
          (by linear_combination -heq)
      have hNextIndexNe :
          b + (l : ZMod (m + 3)) + 1 ≠
            b + (l : ZMod (m + 3)) :=
        Schoenflies.ClosedPolygon.succ_ne_self _
      have hxPrevHeight : Schoenflies.hgt u xPrev = c := by
        rw [hxPrevMeet]
        exact Schoenflies.hgt_meet
          (hminZ _ hPrevIndexNe).ne c
      have hxNextHeight : Schoenflies.hgt u xNext = c := by
        rw [hxNextMeet]
        exact Schoenflies.hgt_meet
          (hminZ _ hNextIndexNe).ne c
      have hlCastNe : (l : ZMod (m + 3)) ≠ 0 := by
        intro heq
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_cast_of_lt (by omega), ZMod.val_zero] at hval
        omega
      have hkCastNe : (k : ZMod (m + 3)) ≠ 0 := by
        intro heq
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_cast_of_lt (by omega), ZMod.val_zero] at hval
        omega
      have hbNeMid : b ≠ b + (l : ZMod (m + 3)) := by
        intro heq
        apply hlCastNe
        apply add_left_cancel (a := b)
        simpa only [add_zero] using heq.symm
      have hNextNeMid :
          b + (l : ZMod (m + 3)) + (k : ZMod (m + 3)) ≠
            b + (l : ZMod (m + 3)) := by
        intro heq
        apply hkCastNe
        apply add_left_cancel (a := b + (l : ZMod (m + 3)))
        simpa only [add_zero] using heq
      have hqPrevHeight : c < Schoenflies.hgt u (P.vertex b) :=
        hc b hbNeMid
      have hqNextHeight : c < Schoenflies.hgt u
          (P.vertex (b + (l : ZMod (m + 3)) +
            (k : ZMod (m + 3)))) :=
        hc _ hNextNeMid
      have hcornerMid : 0 < PlanarArea.det2
          (P.vertex (b + (l : ZMod (m + 3))) -
            P.vertex (b + (l : ZMod (m + 3)) - 1))
          (P.vertex (b + (l : ZMod (m + 3)) + 1) -
            P.vertex (b + (l : ZMod (m + 3)))) := by
        have hcorner' := hcorner
        rw [← hMidIndex] at hcorner'
        simpa only [P, cornerDet] using hcorner'
      have hcut : PlanarArea.det2
          (xPrev - P.vertex (b + (l : ZMod (m + 3))))
          (xNext - P.vertex (b + (l : ZMod (m + 3)))) < 0 :=
        cutpointDet_neg_of_positiveCorner
          (P.vertex (b + (l : ZMod (m + 3)) - 1))
          (P.vertex (b + (l : ZMod (m + 3))))
          (P.vertex (b + (l : ZMod (m + 3)) + 1))
          xPrev xNext hxPrevOpen hxNextOpen hcornerMid
      have hRangeP : Set.range P.vertex = Set.range F.vertices := by
        ext x
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨zmodToFin j, by
            simp only [P, toPrePolygon_vertex_zmod]⟩
        · rintro ⟨j, rfl⟩
          exact ⟨finToZMod j, by
            simp only [P, toPrePolygon_vertex_finToZMod]⟩
      have hUnionF : Qin ∪ Qout ⊆
          convexHull ℝ (Set.range F.vertices) := by
        intro x hx
        have hx' := (hUnion hx).1
        rwa [hRangeP] at hx'
      have hxPrevHull : xPrev ∈ convexHull ℝ (Set.range H.vertices) := by
        rw [hHHull]
        exact hUnionF (Or.inl hQin.right_mem)
      have hxNextHull : xNext ∈ convexHull ℝ (Set.range H.vertices) := by
        rw [hHHull]
        exact hUnionF (Or.inr hQout.left_mem)
      have hPrevSourceIndex :
          (finRotate r).symm i = conjugateFinRotate enum i := by
        apply (finRotate r).injective
        rw [Equiv.apply_symm_apply]
        symm
        calc
          finRotate r (conjugateFinRotate enum i) =
              (conjugateFinRotate enum).symm
                (conjugateFinRotate enum i) :=
            hReverse (conjugateFinRotate enum i)
          _ = i := Equiv.symm_apply_apply _ i
      have hqPrevEq : P.vertex b =
          H (conjugateFinRotate enum i) := by
        calc
          P.vertex b = H ((finRotate r).symm i) := by
            simpa only [P, H, r] using hPrev
          _ = H (conjugateFinRotate enum i) :=
            congrArg H hPrevSourceIndex
      have hqNextEq :
          P.vertex (b + (l : ZMod (m + 3)) +
            (k : ZMod (m + 3))) =
            H ((conjugateFinRotate enum).symm i) := by
        calc
          P.vertex (b + (l : ZMod (m + 3)) +
              (k : ZMod (m + 3))) = H (finRotate r i) := by
            simpa only [P, H, r] using hNext
          _ = H ((conjugateFinRotate enum).symm i) :=
            congrArg H (hReverse i)
      have hqPrevExtreme : P.vertex b ∈ extremePoints ℝ
          (convexHull ℝ (Set.range F.vertices)) := by
        rw [hqPrevEq, ← hHRange]
        exact ⟨conjugateFinRotate enum i, rfl⟩
      have hqNextExtreme :
          P.vertex (b + (l : ZMod (m + 3)) +
            (k : ZMod (m + 3))) ∈ extremePoints ℝ
              (convexHull ℝ (Set.range F.vertices)) := by
        rw [hqNextEq, ← hHRange]
        exact ⟨(conjugateFinRotate enum).symm i, rfl⟩
      have hRight : 0 ≤ PlanarArea.det2
          (P.vertex b - P.vertex (b + (l : ZMod (m + 3))))
          (xNext - P.vertex (b + (l : ZMod (m + 3)))) := by
        simpa only [hqPrevEq, hMidEq] using
          hRadialHull i hxNextHull
      have hLeftRaw : 0 ≤ PlanarArea.det2
          (P.vertex (b + (l : ZMod (m + 3))) -
            P.vertex (b + (l : ZMod (m + 3)) +
              (k : ZMod (m + 3))))
          (xPrev - P.vertex (b + (l : ZMod (m + 3)) +
            (k : ZMod (m + 3)))) := by
        simpa only [Equiv.apply_symm_apply, hqNextEq, hMidEq] using
          hRadialHull ((conjugateFinRotate enum).symm i) hxPrevHull
      have hLeft : PlanarArea.det2
          (P.vertex (b + (l : ZMod (m + 3)) +
              (k : ZMod (m + 3))) -
            P.vertex (b + (l : ZMod (m + 3))))
          (xPrev - P.vertex (b + (l : ZMod (m + 3)))) ≤ 0 := by
        have hident : PlanarArea.det2
            (P.vertex (b + (l : ZMod (m + 3))) -
              P.vertex (b + (l : ZMod (m + 3)) +
                (k : ZMod (m + 3))))
            (xPrev - P.vertex (b + (l : ZMod (m + 3)) +
              (k : ZMod (m + 3)))) =
            -PlanarArea.det2
              (P.vertex (b + (l : ZMod (m + 3)) +
                  (k : ZMod (m + 3))) -
                P.vertex (b + (l : ZMod (m + 3))))
              (xPrev - P.vertex (b + (l : ZMod (m + 3)))) := by
          simp only [PlanarArea.det2, PiLp.sub_apply]
          ring
        rw [hident] at hLeftRaw
        linarith
      have hAnchor : finRotate r i = conjugateFinRotate enum i :=
        forward_at_of_reverse_support_truncatedArcs F enum i
          (u := u)
          (p := P.vertex (b + (l : ZMod (m + 3))))
          (xPrev := xPrev) (xNext := xNext)
          (qPrev := P.vertex b)
          (qNext := P.vertex (b + (l : ZMod (m + 3)) +
            (k : ZMod (m + 3))))
          (c := c) (Qin := Qin) (Qout := Qout)
          (Or.inr (hReverse i)) hu hpc hxPrevHeight hxNextHeight
          hqPrevHeight hqNextHeight hcut (fun _ => ⟨hRight, hLeft⟩)
          hQin hQout hQinPoly hQoutPoly hArcsDisjoint hQinGt hQoutGt
          hUnionF hqPrevExtreme hqNextExtreme
      exact conjugateFinRotate_forward_of_anchor hr enum
        (fun j => Or.inr (hReverse j)) ⟨i, hAnchor⟩
  have hOneTurn := exists_oneTurn_of_forward_conjugateFinRotate
    (by omega : 0 < r) key enum hEnum hForward
  simpa only [H, r, key] using hOneTurn

/-- Exact provider for the audited extreme-block cyclic-order statement. -/
theorem extremeBlockHeadCyclicOrder_proof :
    ExtremeBlockHeadCyclicOrderStatement :=
  extremeBlockHeadCyclicOrder_of_radialOrder
    extremeBlockHeadRadialOrder_proof

/-- Exact certificate wrapper consumed by the research rearrangement engine. -/
theorem exists_hullBoundaryBlockCertificate_proof {n : ℕ}
    (F : Polygon E n) (hF : IsSimplePositiveCycle F) (hcard : 4 ≤ n) :
    Nonempty (HullBoundaryBlockCertificate F) :=
  exists_hullBoundaryBlockCertificate_of_extremeBlockHeadCyclicOrder
    extremeBlockHeadCyclicOrder_proof F hF hcard

/-! ## House-trap audit

1. **Strong law of small numbers:** every step is symbolic.  The earlier finite
   experiments are corroboration only and are not used by this module.
2. **Vacuity and triviality:** the counterclockwise unit square with vertices
   `(0,0), (1,0), (1,1), (0,1)` satisfies the public hypotheses; the reverse
   traversal is the orientation-negative control.  The certificate conclusion
   contains a genuine existential permutation and an exact area identity.
3. **Hypothesis drift:** the public wrapper has exactly the audited
   `IsSimplePositiveCycle` and `4 ≤ n` inputs.  The radial and cyclic providers
   have exactly their named audited statement types; no hidden general-position
   or strict-convexity hypothesis is introduced.
4. **Junk values:** all normalization denominators are proved nonzero before
   use, all `Fin`/`ZMod` sizes are proved positive, and every natural-number
   subtraction or cast used in the finite packaging is discharged by explicit
   bounds and `omega`.
5. **Degenerate cases:** `4 ≤ n` excludes empty and sub-triangular source
   cycles, while the extreme-point enumeration may have its minimum size
   `r = 3`; that case goes through the same support-truncation and crossing
   contradiction and is not inferred from a two-order slogan.  Collinear
   non-extreme source vertices and repeated edge directions remain admitted.
6. **Quantifier order:** the support direction, source corner, truncation
   height, cutpoints, and final permutation are all chosen after the input
   polygon.  No polygon-independent witness is claimed.
7. **Definition drift:** the exported conclusion is the repository's exact
   `HullBoundaryBlockCertificate`, hence only the downstream existential
   permutation/area certificate.  It does not claim that the permuted walk is
   simple or expose a structural hull-chain block reversal.
8. **Induction anchoring:** the proof uses finite enumeration and arithmetic,
   not an unstated induction.  The `m + 3` extreme-point base is handled by the
   same theorem, including `m = 0`.
9. **WLOG and false symmetry:** the source/radial orientation dichotomy is
   explicit.  The reverse branch is contradicted by constructed truncated
   arcs; it is not discarded by WLOG or reflection.
10. **Circular dependency:** the proof imports only the statement/reduction and
    lower geometric helpers.  The public research wrapper imports this module;
    no provider here imports or invokes that downstream wrapper.  The import
    closure therefore remains a DAG.
-/

#print axioms mem_extremePoints_convexHull_range_of_unique_hgt_min
#print axioms exists_strictSupport_extremeBlockHead_positiveCorner
#print axioms det2_sub_pos_of_mem_openSegment_of_det2_neg
#print axioms det2_normalize_pos_of_det2_pos
#print axioms conjugateFinRotate_chordSupport_of_strictRadialEnum
#print axioms conjugateFinRotate_chordSupport_convexHull_of_strictRadialEnum
#print axioms forward_at_of_reverse_support_truncatedArcs
#print axioms extremeBlockHeadRadialOrder_proof
#print axioms extremeBlockHeadCyclicOrder_proof
#print axioms exists_hullBoundaryBlockCertificate_proof

end MathLab.PolygonRearrangement.ExtremeBlockHeadSourcePositiveScratch
