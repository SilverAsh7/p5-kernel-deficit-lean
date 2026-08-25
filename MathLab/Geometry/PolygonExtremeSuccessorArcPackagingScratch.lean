/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.HullBoundaryBlockCertificateScratch
import MathLab.Geometry.PolygonArcDisjointByIndexScratch

/-!
# Source arcs between successive extreme blocks

This module packages the literal polygon subarc represented by one block of
the cyclic split at hull-extreme vertices.  Its final theorem selects the two
proper, disjoint source arcs needed by the alternating-crosscut proof.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonExtremeSuccessorArcPackagingScratch

open B99PackagingScratch
open HullBoundaryBlockCertificateScratch
open PolygonJordanBridgeScratch
open PolygonArcDisjointByIndexScratch

/-- Casting a `Fin` source index through the `ZMod` presentation recovers the
same MathLab polygon vertex. -/
@[simp] theorem toPrePolygon_vertex_natCast {m : ℕ}
    (F : Polygon E (m + 3)) (hInjective hEdges) (i : Fin (m + 3)) :
    (toPrePolygon F hInjective hEdges).vertex
        ((i.val : ℕ) : ZMod (m + 3)) = F i := by
  simp [toPrePolygon_vertex]

/-- `finRotate` is addition by one after transporting `Fin` indices to
`ZMod`. -/
theorem natCast_finRotate {n : ℕ} [NeZero n] (i : Fin n) :
    (((finRotate n i).val : ℕ) : ZMod n) =
      ((i.val : ℕ) : ZMod n) + 1 := by
  apply ZMod.val_injective n
  simp [finRotate_apply, Fin.add_def]

/-- Along a literal cyclic-successor chain, the `s`th entry is obtained from
the head by adding `s` in `ZMod`. -/
theorem natCast_get_eq_head_add_of_isChain {n : ℕ} [NeZero n]
    (block : List (Fin n)) (hblock : block ≠ [])
    (hchain : block.IsChain fun i j => finRotate n i = j)
    (s : ℕ) (hs : s < block.length) :
    (((block.get ⟨s, hs⟩).val : ℕ) : ZMod n) =
      (((block.head hblock).val : ℕ) : ZMod n) + s := by
  induction s with
  | zero =>
      rw [List.head_eq_getElem_zero hblock]
      simp
  | succ s ih =>
      have hs0 : s < block.length := by omega
      have hrel :
          finRotate n (block.get ⟨s, hs0⟩) =
            block.get ⟨s + 1, hs⟩ := hchain.getElem s hs
      calc
        (((block.get ⟨s + 1, hs⟩).val : ℕ) : ZMod n) =
            (((finRotate n (block.get ⟨s, hs0⟩)).val : ℕ) :
              ZMod n) := congrArg (fun i : Fin n => ((i.val : ℕ) : ZMod n))
                hrel.symm
        _ = (((block.get ⟨s, hs0⟩).val : ℕ) : ZMod n) + 1 :=
          natCast_finRotate _
        _ = (((block.head hblock).val : ℕ) : ZMod n) +
            (((s + 1 : ℕ) : ℕ) : ZMod n) := by
          rw [ih hs0]
          push_cast
          ring

/-- Advancing by the number of edges in a nonempty source-consecutive block
lands at the head named by its cyclic boundary relation. -/
theorem natCast_head_add_length_eq_next_head {n : ℕ} [NeZero n]
    (block next : List (Fin n)) (hblock : block ≠ []) (hnext : next ≠ [])
    (hchain : block.IsChain fun i j => finRotate n i = j)
    (hboundary : finRotate n (block.getLast hblock) = next.head hnext) :
    (((block.head hblock).val : ℕ) : ZMod n) + block.length =
      (((next.head hnext).val : ℕ) : ZMod n) := by
  have hkpos : 0 < block.length := List.length_pos_iff.mpr hblock
  have hpred : block.length - 1 < block.length := by omega
  have hlastIndex :
      (((block.getLast hblock).val : ℕ) : ZMod n) =
        (((block.head hblock).val : ℕ) : ZMod n) + (block.length - 1) := by
    have h := natCast_get_eq_head_add_of_isChain
      block hblock hchain (block.length - 1) hpred
    rw [List.getLast_eq_getElem hblock]
    convert h using 1
    · congr 3
    · rw [Nat.cast_sub (by omega : 1 ≤ block.length)]
      norm_num
  calc
    (((block.head hblock).val : ℕ) : ZMod n) + block.length =
        (((block.head hblock).val : ℕ) : ZMod n) +
          (block.length - 1) + 1 := by
      rw [show block.length = block.length - 1 + 1 by omega]
      push_cast
      ring
    _ = (((block.getLast hblock).val : ℕ) : ZMod n) + 1 := by
      rw [hlastIndex]
    _ = (((finRotate n (block.getLast hblock)).val : ℕ) : ZMod n) := by
      rw [natCast_finRotate]
    _ = (((next.head hnext).val : ℕ) : ZMod n) :=
      congrArg (fun i : Fin n => ((i.val : ℕ) : ZMod n)) hboundary

/-- The two endpoint indices of every edge in a successor-block arc lie in
the block itself or, for the final endpoint, in the successor block. -/
theorem edgeEndpointIndices_mem_block_or_next {n : ℕ} [NeZero n]
    (block next : List (Fin n)) (hblock : block ≠ []) (hnext : next ≠ [])
    (hchain : block.IsChain fun i j => finRotate n i = j)
    (hboundary : finRotate n (block.getLast hblock) = next.head hnext)
    (s : ℕ) (hs : s < block.length) :
    ∃ x y : Fin n,
      x ∈ block ∧ (y ∈ block ∨ y ∈ next) ∧
      (((block.head hblock).val : ℕ) : ZMod n) + s =
        ((x.val : ℕ) : ZMod n) ∧
      (((block.head hblock).val : ℕ) : ZMod n) + s + 1 =
        ((y.val : ℕ) : ZMod n) := by
  let x : Fin n := block.get ⟨s, hs⟩
  have hxmem : x ∈ block := List.get_mem block ⟨s, hs⟩
  have hxIndex :
      (((block.head hblock).val : ℕ) : ZMod n) + s =
        ((x.val : ℕ) : ZMod n) := by
    exact (natCast_get_eq_head_add_of_isChain
      block hblock hchain s hs).symm
  by_cases hsnext : s + 1 < block.length
  · let y : Fin n := block.get ⟨s + 1, hsnext⟩
    have hymem : y ∈ block := List.get_mem block ⟨s + 1, hsnext⟩
    have hyIndex :
        (((block.head hblock).val : ℕ) : ZMod n) + s + 1 =
          ((y.val : ℕ) : ZMod n) := by
      have h := (natCast_get_eq_head_add_of_isChain
        block hblock hchain (s + 1) hsnext).symm
      calc
        (((block.head hblock).val : ℕ) : ZMod n) + s + 1 =
            (((block.head hblock).val : ℕ) : ZMod n) +
              (((s + 1 : ℕ) : ℕ) : ZMod n) := by
          push_cast
          ring
        _ = ((y.val : ℕ) : ZMod n) := h
    exact ⟨x, y, hxmem, Or.inl hymem, hxIndex, hyIndex⟩
  · have hslast : s + 1 = block.length := by omega
    let y : Fin n := next.head hnext
    have hymem : y ∈ next := List.head_mem hnext
    have hyIndex :
        (((block.head hblock).val : ℕ) : ZMod n) + s + 1 =
          ((y.val : ℕ) : ZMod n) := by
      calc
        (((block.head hblock).val : ℕ) : ZMod n) + s + 1 =
            (((block.head hblock).val : ℕ) : ZMod n) +
              (((s + 1 : ℕ) : ℕ) : ZMod n) := by
          push_cast
          ring
        _ = (((block.head hblock).val : ℕ) : ZMod n) + block.length := by
          rw [hslast]
        _ = ((y.val : ℕ) : ZMod n) :=
          natCast_head_add_length_eq_next_head
            block next hblock hnext hchain hboundary
    exact ⟨x, y, hxmem, Or.inr hymem, hxIndex, hyIndex⟩

/-- Every selected block is no longer than the whole flattened block list. -/
theorem length_get_le_length_flatten {n : ℕ}
    (blocks : List (List (Fin n))) (i : Fin blocks.length) :
    (blocks.get i).length ≤ blocks.flatten.length := by
  induction blocks with
  | nil => exact Fin.elim0 i
  | cons block blocks ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · have hget : (block :: blocks).get j.succ = blocks.get j := rfl
        rw [hget]
        have h := ih j
        simp only [List.flatten_cons, List.length_append]
        omega

/-- If a block list has at least two nonempty blocks, each individual block
omits at least one source index. -/
theorem length_get_lt_length_flatten {n : ℕ}
    (blocks : List (List (Fin n))) (hnil : [] ∉ blocks)
    (hlen : 2 ≤ blocks.length) (i : Fin blocks.length) :
    (blocks.get i).length < blocks.flatten.length := by
  cases blocks with
  | nil => simp at hlen
  | cons block blocks =>
      have hblock : block ≠ [] := by
        intro h
        exact hnil (h ▸ List.mem_cons_self)
      have htail : [] ∉ blocks := by
        intro h
        exact hnil (List.mem_cons_of_mem block h)
      have htailNe : blocks ≠ [] := by
        intro h
        subst blocks
        simp at hlen
      refine Fin.cases ?_ (fun j => ?_) i
      · have hget : (block :: blocks).get (0 : Fin (block :: blocks).length) =
            block := rfl
        rw [hget]
        simp only [List.flatten_cons, List.length_append]
        have : 0 < blocks.flatten.length := by
          obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil htailNe
          have hfirst : first ≠ [] := by
            intro h
            exact htail (h ▸ List.mem_cons_self)
          simp [List.length_pos_iff, hfirst]
        omega
      · have hget : (block :: blocks).get j.succ = blocks.get j := rfl
        rw [hget]
        simp only [List.flatten_cons, List.length_append]
        have hle := length_get_le_length_flatten blocks j
        have hpos : 0 < block.length := List.length_pos_iff.mpr hblock
        omega

/-- A split block supplies a proper polygon arc from its head to the head of
the cyclic successor block. -/
theorem exists_sourceArc_to_extremeBlock_successor {m : ℕ}
    (F : Polygon E (m + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j)
    (start : Fin (m + 3))
    (hlen : 2 ≤ (extremeBlocks F start).length)
    (i : Fin (extremeBlocks F start).length) :
    ∃ (a : ZMod (m + 3)) (k : ℕ),
      1 ≤ k ∧ k ≤ m + 2 ∧
      (toPrePolygon F hInjective hEdges).vertex a =
        extremeBlockHeadPolygon F start i ∧
      (toPrePolygon F hInjective hEdges).vertex (a + k) =
        extremeBlockHeadPolygon F start
          (finRotate (extremeBlocks F start).length i) := by
  classical
  let blocks : List (List (Fin (m + 3))) := extremeBlocks F start
  have hnil : [] ∉ blocks := by
    exact List.nil_notMem_splitBy
      (fun _ y => !(extremeMarker F y)) (extremeSource start)
  let block := blocks.get i
  let next := blocks.get (finRotate blocks.length i)
  have hblock : block ≠ [] := by
    intro h
    exact hnil (h ▸ List.get_mem blocks i)
  have hnext : next ≠ [] := by
    intro h
    exact hnil (h ▸ List.get_mem blocks (finRotate blocks.length i))
  have hnpos : 0 < m + 3 := by omega
  letI : NeZero (m + 3) := ⟨by omega⟩
  have hchain : block.IsChain fun x y => finRotate (m + 3) x = y := by
    apply isChain_finRotate_of_mem_splitBy_finRange_rotate
      hnpos start.val (fun _ y => !(extremeMarker F y))
    simpa only [block, blocks, extremeBlocks, extremeSource] using
      (List.get_mem blocks i)
  have hboundary :
      finRotate (m + 3) (block.getLast hblock) = next.head hnext := by
    have h := splitBy_finRange_rotate_cyclicBoundary
      hnpos start.val (fun _ y => !(extremeMarker F y)) i
    dsimp only [block, next, blocks, extremeBlocks, extremeSource] at h ⊢
    convert h using 1
    congr
  let a : ZMod (m + 3) := ((block.head hblock).val : ℕ)
  let k : ℕ := block.length
  have hk1 : 1 ≤ k := by
    dsimp only [k]
    have := List.length_pos_iff.mpr hblock
    omega
  have hflat : blocks.flatten = extremeSource start := by
    simpa only [blocks, extremeBlocks] using
      (List.flatten_splitBy
        (fun _ y => !(extremeMarker F y)) (extremeSource start))
  have hflatLen : blocks.flatten.length = m + 3 := by
    rw [hflat]
    simp [extremeSource]
  have hklt : k < m + 3 := by
    have hlt := length_get_lt_length_flatten blocks hnil
      (by simpa only [blocks] using hlen) i
    simpa only [k, block, hflatLen] using hlt
  have hendIndex : a + k =
      (((next.head hnext).val : ℕ) : ZMod (m + 3)) := by
    simpa only [a, k] using natCast_head_add_length_eq_next_head
      block next hblock hnext hchain hboundary
  refine ⟨a, k, hk1, by omega, ?_, ?_⟩
  · have hvertex := toPrePolygon_vertex_natCast
      F hInjective hEdges (block.head hblock)
    simpa only [a, block, blocks, extremeBlockHeadPolygon, blockHeadPolygon,
      extremeBlocks] using hvertex
  · rw [hendIndex]
    have hvertex := toPrePolygon_vertex_natCast
      F hInjective hEdges (next.head hnext)
    simpa only [next, blocks, extremeBlockHeadPolygon, blockHeadPolygon,
      extremeBlocks] using hvertex

/-- Nonincident successor pairs in the extreme-block cycle determine two
proper, disjoint source arcs with the literal endpoint identifications used by
the radial-crosscut construction. -/
theorem exists_disjoint_extremeBlock_successorArcs {m : ℕ}
    (F : Polygon E (m + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j)
    (start : Fin (m + 3))
    (i j : Fin (extremeBlocks F start).length)
    (hji : j ≠ i)
    (hjiNext : j ≠ finRotate (extremeBlocks F start).length i)
    (hjNext_i : finRotate (extremeBlocks F start).length j ≠ i)
    (hjNext_iNext : finRotate (extremeBlocks F start).length j ≠
      finRotate (extremeBlocks F start).length i) :
    ∃ (a b : ZMod (m + 3)) (k l : ℕ),
      1 ≤ k ∧ k ≤ m + 2 ∧ 1 ≤ l ∧ l ≤ m + 2 ∧
      (toPrePolygon F hInjective hEdges).vertex a =
        extremeBlockHeadPolygon F start i ∧
      (toPrePolygon F hInjective hEdges).vertex (a + k) =
        extremeBlockHeadPolygon F start
          (finRotate (extremeBlocks F start).length i) ∧
      (toPrePolygon F hInjective hEdges).vertex b =
        extremeBlockHeadPolygon F start j ∧
      (toPrePolygon F hInjective hEdges).vertex (b + l) =
        extremeBlockHeadPolygon F start
          (finRotate (extremeBlocks F start).length j) ∧
      Disjoint
        ((toPrePolygon F hInjective hEdges).arc a k)
        ((toPrePolygon F hInjective hEdges).arc b l) := by
  classical
  let blocks : List (List (Fin (m + 3))) := extremeBlocks F start
  let si : Fin blocks.length := finRotate blocks.length i
  let sj : Fin blocks.length := finRotate blocks.length j
  have hnil : [] ∉ blocks := by
    exact List.nil_notMem_splitBy
      (fun _ y => !(extremeMarker F y)) (extremeSource start)
  let bi := blocks.get i
  let bsi := blocks.get si
  let bj := blocks.get j
  let bsj := blocks.get sj
  have hbi : bi ≠ [] := by
    intro h
    exact hnil (h ▸ List.get_mem blocks i)
  have hbsi : bsi ≠ [] := by
    intro h
    exact hnil (h ▸ List.get_mem blocks si)
  have hbj : bj ≠ [] := by
    intro h
    exact hnil (h ▸ List.get_mem blocks j)
  have hbsj : bsj ≠ [] := by
    intro h
    exact hnil (h ▸ List.get_mem blocks sj)
  have hlen : 2 ≤ blocks.length := by
    have hval : i.val ≠ j.val := by
      intro h
      exact hji (Fin.ext h.symm)
    have hraw : 2 ≤ (extremeBlocks F start).length := by omega
    simpa only [blocks] using hraw
  have hnpos : 0 < m + 3 := by omega
  letI : NeZero (m + 3) := ⟨by omega⟩
  have hchain_i : bi.IsChain fun x y => finRotate (m + 3) x = y := by
    apply isChain_finRotate_of_mem_splitBy_finRange_rotate
      hnpos start.val (fun _ y => !(extremeMarker F y))
    simpa only [bi, blocks, extremeBlocks, extremeSource] using
      (List.get_mem blocks i)
  have hchain_j : bj.IsChain fun x y => finRotate (m + 3) x = y := by
    apply isChain_finRotate_of_mem_splitBy_finRange_rotate
      hnpos start.val (fun _ y => !(extremeMarker F y))
    simpa only [bj, blocks, extremeBlocks, extremeSource] using
      (List.get_mem blocks j)
  have hboundary_i :
      finRotate (m + 3) (bi.getLast hbi) = bsi.head hbsi := by
    have h := splitBy_finRange_rotate_cyclicBoundary
      hnpos start.val (fun _ y => !(extremeMarker F y)) i
    dsimp only [bi, bsi, si, blocks, extremeBlocks, extremeSource] at h ⊢
    convert h using 1
    congr
  have hboundary_j :
      finRotate (m + 3) (bj.getLast hbj) = bsj.head hbsj := by
    have h := splitBy_finRange_rotate_cyclicBoundary
      hnpos start.val (fun _ y => !(extremeMarker F y)) j
    dsimp only [bj, bsj, sj, blocks, extremeBlocks, extremeSource] at h ⊢
    convert h using 1
    congr
  let a : ZMod (m + 3) := ((bi.head hbi).val : ℕ)
  let b : ZMod (m + 3) := ((bj.head hbj).val : ℕ)
  let k : ℕ := bi.length
  let l : ℕ := bj.length
  have hk1 : 1 ≤ k := by
    dsimp only [k]
    have := List.length_pos_iff.mpr hbi
    omega
  have hl1 : 1 ≤ l := by
    dsimp only [l]
    have := List.length_pos_iff.mpr hbj
    omega
  have hflat : blocks.flatten = extremeSource start := by
    simpa only [blocks, extremeBlocks] using
      (List.flatten_splitBy
        (fun _ y => !(extremeMarker F y)) (extremeSource start))
  have hflatLen : blocks.flatten.length = m + 3 := by
    rw [hflat]
    simp [extremeSource]
  have hklt : k < m + 3 := by
    have hlt := length_get_lt_length_flatten blocks hnil hlen i
    simpa only [k, bi, hflatLen] using hlt
  have hllt : l < m + 3 := by
    have hlt := length_get_lt_length_flatten blocks hnil hlen j
    simpa only [l, bj, hflatLen] using hlt
  have hend_i : a + k = (((bsi.head hbsi).val : ℕ) : ZMod (m + 3)) := by
    simpa only [a, k] using natCast_head_add_length_eq_next_head
      bi bsi hbi hbsi hchain_i hboundary_i
  have hend_j : b + l = (((bsj.head hbsj).val : ℕ) : ZMod (m + 3)) := by
    simpa only [b, l] using natCast_head_add_length_eq_next_head
      bj bsj hbj hbsj hchain_j hboundary_j
  have hflatNodup : blocks.flatten.Nodup := by
    simpa only [blocks, extremeBlocks, extremeSource] using
      (flatten_splitBy_finRange_rotate_nodup start.val
        (fun _ y => !(extremeMarker F y)))
  have hDij : bi.Disjoint bj := by
    apply listDisjoint_get_of_nodup_flatten blocks hflatNodup
    exact Ne.symm hji
  have hDiSj : bi.Disjoint bsj := by
    apply listDisjoint_get_of_nodup_flatten blocks hflatNodup
    exact Ne.symm hjNext_i
  have hDSiJ : bsi.Disjoint bj := by
    apply listDisjoint_get_of_nodup_flatten blocks hflatNodup
    exact Ne.symm hjiNext
  have hDSiSj : bsi.Disjoint bsj := by
    apply listDisjoint_get_of_nodup_flatten blocks hflatNodup
    exact Ne.symm hjNext_iNext
  have hSourceNe {x y : Fin (m + 3)}
      (hx : x ∈ bi ∨ x ∈ bsi) (hy : y ∈ bj ∨ y ∈ bsj) : x ≠ y := by
    intro hxy
    subst y
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact List.disjoint_left.mp hDij hx hy
    · exact List.disjoint_left.mp hDiSj hx hy
    · exact List.disjoint_left.mp hDSiJ hx hy
    · exact List.disjoint_left.mp hDSiSj hx hy
  have hCastNe {x y : Fin (m + 3)}
      (hx : x ∈ bi ∨ x ∈ bsi) (hy : y ∈ bj ∨ y ∈ bsj) :
      ((x.val : ℕ) : ZMod (m + 3)) ≠
        ((y.val : ℕ) : ZMod (m + 3)) := by
    intro hcast
    apply hSourceNe hx hy
    apply Fin.ext
    exact Schoenflies.ClosedPolygon.natCast_inj x.isLt y.isLt hcast
  have hArcDisjoint : Disjoint
      ((toPrePolygon F hInjective hEdges).arc a k)
      ((toPrePolygon F hInjective hEdges).arc b l) := by
    apply disjoint_arc_of_endpointIndices_ne
    intro s hs t ht
    obtain ⟨x0, x1, hx0, hx1, hx0Index, hx1Index⟩ :=
      edgeEndpointIndices_mem_block_or_next
        bi bsi hbi hbsi hchain_i hboundary_i s (by simpa only [k] using hs)
    obtain ⟨y0, y1, hy0, hy1, hy0Index, hy1Index⟩ :=
      edgeEndpointIndices_mem_block_or_next
        bj bsj hbj hbsj hchain_j hboundary_j t (by simpa only [l] using ht)
    have hx0' : x0 ∈ bi ∨ x0 ∈ bsi := Or.inl hx0
    have hy0' : y0 ∈ bj ∨ y0 ∈ bsj := Or.inl hy0
    constructor
    · rw [hx0Index, hy0Index]
      exact hCastNe hx0' hy0'
    constructor
    · rw [hx0Index, hy1Index]
      exact hCastNe hx0' hy1
    constructor
    · rw [hx1Index, hy0Index]
      exact hCastNe hx1 hy0'
    · rw [hx1Index, hy1Index]
      exact hCastNe hx1 hy1
  refine ⟨a, b, k, l, hk1, by omega, hl1, by omega, ?_, ?_, ?_, ?_,
    hArcDisjoint⟩
  · have hvertex := toPrePolygon_vertex_natCast
      F hInjective hEdges (bi.head hbi)
    simpa only [a, bi, blocks, extremeBlockHeadPolygon, blockHeadPolygon,
      extremeBlocks] using hvertex
  · rw [hend_i]
    have hvertex := toPrePolygon_vertex_natCast
      F hInjective hEdges (bsi.head hbsi)
    simpa only [bsi, si, blocks, extremeBlockHeadPolygon, blockHeadPolygon,
      extremeBlocks] using hvertex
  · have hvertex := toPrePolygon_vertex_natCast
      F hInjective hEdges (bj.head hbj)
    simpa only [b, bj, blocks, extremeBlockHeadPolygon, blockHeadPolygon,
      extremeBlocks] using hvertex
  · rw [hend_j]
    have hvertex := toPrePolygon_vertex_natCast
      F hInjective hEdges (bsj.head hbsj)
    simpa only [bsj, sj, blocks, extremeBlockHeadPolygon, blockHeadPolygon,
      extremeBlocks] using hvertex

#print axioms toPrePolygon_vertex_natCast
#print axioms natCast_finRotate
#print axioms natCast_get_eq_head_add_of_isChain
#print axioms natCast_head_add_length_eq_next_head
#print axioms edgeEndpointIndices_mem_block_or_next
#print axioms length_get_lt_length_flatten
#print axioms exists_sourceArc_to_extremeBlock_successor
#print axioms exists_disjoint_extremeBlock_successorArcs

end MathLab.PolygonRearrangement.PolygonExtremeSuccessorArcPackagingScratch
