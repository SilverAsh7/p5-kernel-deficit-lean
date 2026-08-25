/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.B99PackagingScratch

/-!
# Conditional finite packaging for the general hull-boundary certificate

This off-aggregate scratch module isolates the topology-free part of B91.
Given one extreme source index and cyclic CCW order of the polygon formed by
the corresponding extreme-block heads, it constructs the exact weaker
`HullBoundaryBlockCertificate` consumed by the production reversal engine.
-/

open MeasureTheory Set

noncomputable section

namespace MathLab.PolygonRearrangement.HullBoundaryBlockCertificateScratch

open B99PackagingScratch

/-! ## Order-preserving head extraction from a split source list -/

/-- The first entry of every nonempty list, skipping empty lists.  This
nondependent presentation is convenient for comparing a split source list
with `List.filter`. -/
def listHeads {α : Type*} : List (List α) → List α
  | [] => []
  | [] :: blocks => listHeads blocks
  | (x :: _) :: blocks => x :: listHeads blocks

@[simp] theorem length_listHeads_of_nil_notMem {α : Type*}
    (blocks : List (List α)) (hnil : [] ∉ blocks) :
    (listHeads blocks).length = blocks.length := by
  induction blocks with
  | nil => rfl
  | cons block blocks ih =>
      have hblock : block ≠ [] := by
        intro h
        exact hnil (h ▸ List.mem_cons_self)
      have htail : [] ∉ blocks := by
        intro h
        exact hnil (List.mem_cons_of_mem block h)
      obtain ⟨x, block, rfl⟩ := List.exists_cons_of_ne_nil hblock
      simp [listHeads, ih htail]

theorem listHeads_sublist_flatten {α : Type*}
    (blocks : List (List α)) :
    List.Sublist (listHeads blocks) blocks.flatten := by
  induction blocks with
  | nil => exact .slnil
  | cons block blocks ih =>
      cases block with
      | nil => simpa [listHeads]
      | cons x block =>
          simp only [listHeads, List.flatten_cons, List.cons_append]
          exact (ih.trans (List.sublist_append_right block blocks.flatten)).cons_cons x

/-- Two sublists of the same nodup source are equal when they have the same
members.  The nodup source fixes the order as well as the underlying set. -/
theorem eq_of_sublist_of_nodup_of_mem_iff {α : Type*}
    {left right source : List α} (hsource : source.Nodup)
    (hleft : left.Sublist source) (hright : right.Sublist source)
    (hmem : ∀ x, x ∈ left ↔ x ∈ right) : left = right := by
  induction hsource generalizing left right with
  | nil =>
      cases hleft
      cases hright
      rfl
  | @cons x source hx hsource ih =>
      cases hleft with
      | cons _ hleft =>
          cases hright with
          | cons _ hright =>
              exact ih hleft hright hmem
          | cons_cons _ hright =>
              exfalso
              exact (hx x
                (hleft.subset ((hmem x).mpr List.mem_cons_self))) rfl
      | cons_cons _ hleft =>
          cases hright with
          | cons _ hright =>
              exfalso
              exact (hx x
                (hright.subset ((hmem x).mp List.mem_cons_self))) rfl
          | cons_cons _ hright =>
              congr 1
              apply ih hleft hright
              intro y
              have hy := hmem y
              simp only [List.mem_cons] at hy
              by_cases hyx : y = x
              · subst y
                exact iff_of_false
                  (fun h => (hx x (hleft.subset h)) rfl)
                  (fun h => (hx x (hright.subset h)) rfl)
              · simpa only [hyx, false_or] using hy

theorem mem_listHeads_iff {α : Type*} {x : α}
    (blocks : List (List α)) (hnil : [] ∉ blocks) :
    x ∈ listHeads blocks ↔
      ∃ block ∈ blocks, ∃ hblock : block ≠ [], block.head hblock = x := by
  induction blocks with
  | nil => simp [listHeads]
  | cons block blocks ih =>
      cases block with
      | nil => exact absurd List.mem_cons_self hnil
      | cons y block =>
          have htail : [] ∉ blocks := by
            intro h
            exact hnil (List.mem_cons_of_mem (y :: block) h)
          simp only [listHeads, List.mem_cons]
          constructor
          · rintro (rfl | hx)
            · exact ⟨x :: block, Or.inl rfl,
                List.cons_ne_nil x block, rfl⟩
            · obtain ⟨b, hb, hbne, hbhead⟩ := (ih htail).mp hx
              exact ⟨b, Or.inr hb, hbne, hbhead⟩
          · rintro ⟨b, hb, hbne, hbhead⟩
            rcases hb with rfl | hb
            · exact Or.inl hbhead.symm
            · exact Or.inr ((ih htail).mpr ⟨b, hb, hbne, hbhead⟩)

/-- Splitting immediately before each marked entry preserves their source
order: the block heads are exactly the filtered marked source. -/
theorem listHeads_splitBy_eq_filter {α : Type*} (p : α → Bool)
    (source : List α) (hsource : source ≠ [])
    (hsourceNodup : source.Nodup)
    (hhead : p (source.head hsource) = true) :
    listHeads (source.splitBy (fun _ y => !p y)) = source.filter p := by
  let blocks := source.splitBy (fun _ y => !p y)
  have hnil : [] ∉ blocks := by
    exact List.nil_notMem_splitBy (fun _ y => !p y) source
  apply eq_of_sublist_of_nodup_of_mem_iff hsourceNodup
  · simpa only [blocks, List.flatten_splitBy] using
      (listHeads_sublist_flatten blocks)
  · exact List.filter_sublist
  · intro x
    rw [mem_listHeads_iff blocks hnil]
    simpa only [blocks, List.mem_filter, Bool.coe_iff_coe] using
      (exists_splitBy_block_head_iff p source hsource hhead x)

#print axioms length_listHeads_of_nil_notMem
#print axioms listHeads_sublist_flatten
#print axioms eq_of_sublist_of_nodup_of_mem_iff
#print axioms mem_listHeads_iff
#print axioms listHeads_splitBy_eq_filter

/-- Boolean marker for the listed vertices that are extreme in the finite
vertex hull. -/
def extremeMarker {n : ℕ} (F : Polygon E n) : Fin n → Bool := fun i =>
  by
    classical
    exact decide (F i ∈
      extremePoints ℝ (convexHull ℝ (Set.range F.vertices)))

/-- One cyclic source cut beginning at the selected extreme index. -/
def extremeSource {n : ℕ} (start : Fin n) : List (Fin n) :=
  (List.finRange n).rotate start.val

/-- Split the cyclic source cut immediately before every extreme vertex. -/
def extremeBlocks {n : ℕ} (F : Polygon E n) (start : Fin n) :
    List (List (Fin n)) :=
  (extremeSource start).splitBy fun _ y => !(extremeMarker F y)

/-- The polygon whose vertices are the heads of the extreme source blocks. -/
def extremeBlockHeadPolygon {n : ℕ} (F : Polygon E n) (start : Fin n) :
    Polygon E (extremeBlocks F start).length :=
  blockHeadPolygon F (extremeBlocks F start)
    (List.nil_notMem_splitBy (fun _ y => !(extremeMarker F y))
      (extremeSource start))

/-- Once the extreme block-head polygon is already known to run in cyclic
CCW order, all remaining list, telescoping, closure, and hull-area packaging
for the exact B91 certificate is topology-free. -/
theorem hullBoundaryBlockCertificate_of_extremeBlockHeadSort {n : ℕ}
    (F : Polygon E n) (start : Fin n)
    (hstart : F start ∈
      extremePoints ℝ (convexHull ℝ (Set.range F.vertices)))
    (hSort :
      (closedWalkOfPolygon (extremeBlockHeadPolygon F start)).IsCyclicCCWEdgeSort
        (Equiv.refl (Fin (extremeBlocks F start).length))) :
    Nonempty (HullBoundaryBlockCertificate F) := by
  classical
  have hnpos : 0 < n := start.pos
  let source : List (Fin n) := (List.finRange n).rotate start.val
  have hsource_ne : source ≠ [] := by
    simp [source, Nat.ne_of_gt hnpos]
  have hsource_head : source.head hsource_ne = start := by
    rw [List.head_eq_getElem_zero hsource_ne]
    apply Fin.ext
    simp only [source, List.getElem_rotate,
      List.length_finRange, List.getElem_finRange, Fin.val_cast, zero_add]
    exact Nat.mod_eq_of_lt start.isLt
  let isExtreme : Fin n → Bool := extremeMarker F
  have hmark (i : Fin n) : isExtreme i = true ↔
      F i ∈ extremePoints ℝ
        (convexHull ℝ (Set.range F.vertices)) := by
    change decide (F i ∈ extremePoints ℝ
      (convexHull ℝ (Set.range F.vertices))) = true ↔ _
    exact Bool.decide_iff _
  have hsource_cover (i : Fin n) : i ∈ source := by
    have hi : i ∈ List.finRange n := List.mem_finRange i
    exact (List.Perm.mem_iff
      (List.rotate_perm (List.finRange n) start.val)).2 hi
  have hsource_marked : isExtreme (source.head hsource_ne) = true := by
    rw [hsource_head]
    exact (hmark start).2 hstart
  let blocks : List (List (Fin n)) :=
    source.splitBy (fun _ y => !isExtreme y)
  have hblocks_nil : [] ∉ blocks := by
    exact List.nil_notMem_splitBy (fun _ y => !isExtreme y) source
  let P : Polygon E blocks.length :=
    blockHeadPolygon F blocks hblocks_nil
  have hPRange : Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range F.vertices)) := by
    simpa only [P, blocks] using
      (range_blockHeadPolygon_splitBy_eq_extremePoints
        F isExtreme source hsource_ne hsource_cover hsource_marked hmark)
  have hPHull : convexHull ℝ (Set.range P.vertices) =
      convexHull ℝ (Set.range F.vertices) :=
    convexHull_eq_of_range_eq_extremePoints F P hPRange
  have hflatten : blocks.flatten = (List.finRange n).rotate start.val := by
    simpa only [blocks, source] using
      (List.flatten_splitBy (fun _ y => !isExtreme y)
        ((List.finRange n).rotate start.val))
  have hwithin : ∀ block ∈ blocks,
      block.IsChain fun i j => finRotate n i = j := by
    intro block hblock
    apply isChain_finRotate_of_mem_splitBy_finRange_rotate
      hnpos start.val (fun _ y => !isExtreme y)
    simpa only [blocks, source] using hblock
  have hcyclic : ∀ i : Fin blocks.length,
      finRotate n ((blocks.get i).getLast
        (by
          intro hnil
          exact hblocks_nil (hnil ▸ List.get_mem blocks i))) =
        (blocks.get (finRotate blocks.length i)).head
          (by
            intro hnil
            exact hblocks_nil
              (hnil ▸ List.get_mem blocks (finRotate blocks.length i))) := by
    simpa only [blocks, source] using
      (splitBy_finRange_rotate_cyclicBoundary
        hnpos start.val (fun _ y => !isExtreme y))
  have hPEdges : List.ofFn (edgeVec P) =
      blocks.map (fun block => (block.map (edgeVec F)).sum) := by
    simpa only [P] using
      (ofFn_edgeVec_blockHeadPolygon_eq_blockSums
        F blocks hblocks_nil hwithin hcyclic)
  have hblocks_ne : blocks ≠ [] := by
    simpa only [blocks] using
      (List.splitBy_ne_nil.2 hsource_ne :
        source.splitBy (fun _ y => !isExtreme y) ≠ [])
  have hblocks_pos : 0 < blocks.length := List.length_pos_iff.mpr hblocks_ne
  have hPArea :
      (closedWalkOfPolygon P).companionArea
          (Equiv.refl (Fin blocks.length)) = hullArea F :=
    companionArea_closedWalkOfPolygon_refl_eq_hullArea
      F P hblocks_pos hPHull
  have hPSort :
      (closedWalkOfPolygon P).IsCyclicCCWEdgeSort
        (Equiv.refl (Fin blocks.length)) := by
    simpa only [P, blocks, extremeBlockHeadPolygon, extremeBlocks, source,
      extremeSource, isExtreme, extremeMarker] using hSort
  exact ⟨{
    blocks := blocks
    cut := start.val
    flatten_eq := hflatten
    hullWalk := closedWalkOfPolygon P
    hullEdges := hPEdges
    hullSort := hPSort
    hullArea_eq := hPArea }⟩

#print axioms hullBoundaryBlockCertificate_of_extremeBlockHeadSort

/-- Exact residual order interface after all certificate packaging has been
removed: a positive simple polygon with at least four listed vertices has a
cyclic cut at an extreme vertex whose successive extreme block heads form a
cyclically CCW-sorted chord walk.  This is the specialized indexed-polygon
translation target for B114 + B116 + B110; it asserts none of B91's
downstream area or reversal conclusions. -/
def ExtremeBlockHeadCyclicOrderStatement : Prop :=
  ∀ {n : ℕ} (F : Polygon E n),
    IsSimplePositiveCycle F → 4 ≤ n →
      ∃ start : Fin n,
        F start ∈ extremePoints ℝ
          (convexHull ℝ (Set.range F.vertices)) ∧
        (closedWalkOfPolygon (extremeBlockHeadPolygon F start)).IsCyclicCCWEdgeSort
          (Equiv.refl (Fin (extremeBlocks F start).length))

/-- The exact audited B91 private certificate follows from only the residual
extreme-block-head cyclic-order statement. -/
theorem exists_hullBoundaryBlockCertificate_of_extremeBlockHeadCyclicOrder
    (hOrder : ExtremeBlockHeadCyclicOrderStatement) {n : ℕ}
    (F : Polygon E n) (hF : IsSimplePositiveCycle F) (hcard : 4 ≤ n) :
    Nonempty (HullBoundaryBlockCertificate F) := by
  obtain ⟨start, hstart, hSort⟩ := hOrder F hF hcard
  exact hullBoundaryBlockCertificate_of_extremeBlockHeadSort
    F start hstart hSort

#print axioms
  exists_hullBoundaryBlockCertificate_of_extremeBlockHeadCyclicOrder

end MathLab.PolygonRearrangement.HullBoundaryBlockCertificateScratch
