/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PlanarArea
import Mathlib.Geometry.Polygon.Basic

/-!
# Directed-edge rearrangements of planar polygonal walks

This file supplies the finite-data statement layer needed by the verified
polygon edge-rearrangement proof for P5/B12.  It deliberately separates:

* arbitrary finite closed polygonal walks, whose area is signed shoelace area;
* genuine simple, positively oriented polygonal cycles, which bound regions;
* a companion constructed from a permutation of the original directed edges.

The off-path helper declaration `exists_positiveEarRemoval` and the
remaining critical core `exists_hullBoundaryBlockCertificate` contain the
current documented statement-first sorries.  The triangle Jordan base case
`enclosedRegion_eq_triangleFace_of_three` and the triangulation packaging
`exists_positiveTriangulation` are proved below; the latter still consumes
the sorried ear-removal step.  The B90 fan cores
`exists_sortedFanCertificate` and
`exists_sortedFanCertificate_of_cyclicSort`, and the Tier-3 finite rearrangement helpers
`listPairDetSum_sorted_merge_le` and
`orderedDetSum_perm_le_of_linearPolarSort` are proved below.  Consequently
the B90 area bridge `signedArea_sortedCompanion_eq_companionArea` and the
headline `edgeSortMax` are axiom-clean.  The declarations
`signedArea_eq_polygonArea`, `exists_virtualHullBlockReversal`, and `cvx`
have no local sorry but still transitively depend on the remaining off-path
or hull-boundary geometric cores.
-/

open MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace MathLab.PolygonRearrangement

/-- The ambient Euclidean plane, with Mathlib's standard Lebesgue area. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The `i`th directed edge of a cyclic finite polygonal walk.  A `Polygon E n`
is used here only as cyclic vertex data; no simplicity is implicit. -/
def edgeVec {n : ℕ} (Q : Polygon E n) (i : Fin n) : E :=
  Q (finRotate n i) - Q i

/-- Signed shoelace area of an arbitrary finite closed polygonal walk. -/
def signedArea {n : ℕ} (Q : Polygon E n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, PlanarArea.det2 (Q i) (Q (finRotate n i))

/-- The two endpoints of the `i`th closed edge. -/
def edgeEndpoints {n : ℕ} (Q : Polygon E n) (i : Fin n) : Set E :=
  {Q i, Q (finRotate n i)}

/-- The upper half of the oriented direction circle, with the positive
horizontal ray included and the negative horizontal ray excluded. -/
def inUpperHalf (v : E) : Prop :=
  0 < v 1 ∨ (v 1 = 0 ∧ 0 ≤ v 0)

/-- Linear polar-angle comparison using the positive horizontal ray as a cut.
For nonzero vectors in the same open/closed half, the determinant tests the
counterclockwise order.  Codirected vectors compare in both directions. -/
def polarLE (u v : E) : Prop :=
  (inUpperHalf u ∧ ¬inUpperHalf v) ∨
    ((inUpperHalf u ↔ inUpperHalf v) ∧ 0 ≤ PlanarArea.det2 u v)

/-- Polar comparison after ignoring zero directed edges.  Zero edges are
boundary repetitions and carry no direction or signed area. -/
def polarLEIgnoringZero (u v : E) : Prop :=
  u = 0 ∨ v = 0 ∨ polarLE u v

/-! ## Finite pair-determinant algebra -/

/-- Sum of `det (e_i) (e_j)` over the ordered pairs `i < j` in a list.
This list form is convenient for cyclic cuts and boundary-block reversal. -/
private def listPairDetSum : List E → ℝ
  | [] => 0
  | u :: l => (l.map (PlanarArea.det2 u)).sum + listPairDetSum l

private theorem det2_add_left (u w v : E) :
    PlanarArea.det2 (u + w) v =
      PlanarArea.det2 u v + PlanarArea.det2 w v := by
  simp only [PlanarArea.det2, PiLp.add_apply]
  ring

private theorem det2_add_right (u v w : E) :
    PlanarArea.det2 u (v + w) =
      PlanarArea.det2 u v + PlanarArea.det2 u w := by
  simp only [PlanarArea.det2, PiLp.add_apply]
  ring

private theorem det2_list_sum_left (l : List E) (v : E) :
    PlanarArea.det2 l.sum v =
      (l.map (fun u => PlanarArea.det2 u v)).sum := by
  induction l with
  | nil => simp [PlanarArea.det2]
  | cons u l ih =>
      rw [List.sum_cons, det2_add_left, ih]
      rfl

private theorem det2_list_sum_right (u : E) (l : List E) :
    PlanarArea.det2 u l.sum = (l.map (PlanarArea.det2 u)).sum := by
  induction l with
  | nil => simp [PlanarArea.det2]
  | cons v l ih =>
      rw [List.sum_cons, det2_add_right, ih]
      rfl

/-- Pair-determinant sum across a concatenation, including the determinant of
the two block resultants. -/
private theorem listPairDetSum_append (l m : List E) :
    listPairDetSum (l ++ m) = listPairDetSum l + listPairDetSum m +
      PlanarArea.det2 l.sum m.sum := by
  induction l with
  | nil => simp [listPairDetSum, PlanarArea.det2]
  | cons u l ih =>
      simp only [List.cons_append, listPairDetSum, List.map_append, List.sum_append,
        List.sum_cons, ih]
      rw [← det2_list_sum_right u m, det2_add_left]
      ring

/-- Moving a prefix of a closed vector list to the end preserves its ordered
pair-determinant sum. -/
private theorem listPairDetSum_append_comm_of_sum_eq_zero (l m : List E)
    (h : (l ++ m).sum = 0) :
    listPairDetSum (l ++ m) = listPairDetSum (m ++ l) := by
  rw [listPairDetSum_append, listPairDetSum_append]
  have hsum : l.sum + m.sum = 0 := by
    simpa only [List.sum_append] using h
  have hm : m.sum = -l.sum := eq_neg_of_add_eq_zero_right hsum
  rw [hm]
  simp only [PlanarArea.det2, PiLp.neg_apply]
  ring

/-- Every cyclic rotation of a closed vector list preserves its ordered
pair-determinant sum. -/
private theorem listPairDetSum_rotate_of_sum_eq_zero (l : List E) (k : ℕ)
    (h : l.sum = 0) :
    listPairDetSum (l.rotate k) = listPairDetSum l := by
  rw [List.rotate_eq_drop_append_take_mod]
  let d := k % l.length
  have hsplit : l.take d ++ l.drop d = l := List.take_append_drop d l
  have hzero : (l.take d ++ l.drop d).sum = 0 := by
    rw [hsplit]
    exact h
  have hcomm := listPairDetSum_append_comm_of_sum_eq_zero
    (l.take d) (l.drop d) hzero
  rw [hsplit] at hcomm
  exact hcomm.symm

/-- Reversing a list (without negating its vectors) negates its ordered
pair-determinant sum. -/
private theorem listPairDetSum_reverse (l : List E) :
    listPairDetSum l.reverse = -listPairDetSum l := by
  induction l with
  | nil => simp [listPairDetSum]
  | cons u l ih =>
      rw [List.reverse_cons, listPairDetSum_append]
      simp only [ih, List.sum_reverse, List.sum_singleton, listPairDetSum,
        List.map_nil, List.sum_nil, add_zero]
      have hanti : PlanarArea.det2 l.sum u = -PlanarArea.det2 u l.sum := by
        simp only [PlanarArea.det2]
        ring
      rw [hanti, det2_list_sum_right]
      ring

private theorem sum_map_sum_eq_sum_flatten (blocks : List (List E)) :
    (blocks.map List.sum).sum = blocks.flatten.sum := by
  induction blocks with
  | nil => rfl
  | cons block blocks ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.sum_append, ih]

private theorem sum_flatMap_reverse (blocks : List (List E)) :
    (blocks.flatMap List.reverse).sum = blocks.flatten.sum := by
  induction blocks with
  | nil => rfl
  | cons block blocks ih =>
      simp only [List.flatMap_cons, List.sum_append, List.sum_reverse,
        List.flatten_cons, ih]

/-- Reversing every boundary block gives the exact pair-determinant identity
used by the virtual all-pocket reversal.  No simplicity or geometry is used. -/
private theorem listPairDetSum_blockReverse (blocks : List (List E)) :
    listPairDetSum blocks.flatten +
        listPairDetSum (blocks.flatMap List.reverse) =
      2 * listPairDetSum (blocks.map List.sum) := by
  induction blocks with
  | nil => simp [listPairDetSum]
  | cons block blocks ih =>
      simp only [List.flatten_cons, List.flatMap_cons, List.map_cons,
        listPairDetSum_append, listPairDetSum_reverse, List.sum_reverse]
      rw [sum_flatMap_reverse]
      change listPairDetSum block + listPairDetSum blocks.flatten +
          PlanarArea.det2 block.sum blocks.flatten.sum +
          (-listPairDetSum block + listPairDetSum (blocks.flatMap List.reverse) +
            PlanarArea.det2 block.sum blocks.flatten.sum) =
        2 * ((List.map (PlanarArea.det2 block.sum) (List.map List.sum blocks)).sum +
          listPairDetSum (List.map List.sum blocks))
      rw [← det2_list_sum_right block.sum (blocks.map List.sum),
        sum_map_sum_eq_sum_flatten]
      linear_combination ih

private theorem flatMap_reverse_perm_flatten {X : Type*}
    (blocks : List (List X)) :
    List.Perm (blocks.flatMap List.reverse) blocks.flatten := by
  induction blocks with
  | nil => simp
  | cons block blocks ih =>
      simp only [List.flatMap_cons, List.flatten_cons]
      exact (List.reverse_perm block).append ih

/-- The permutation which reads a partition of all edge indices block by
block, reversing the order inside every block.  The hypothesis is multiset
rather than literal-list equality so cyclic cuts are admitted. -/
private noncomputable def blockReversePerm {n : ℕ}
    (blocks : List (List (Fin n)))
    (hflat : blocks.flatten.Perm (List.finRange n)) : Equiv.Perm (Fin n) := by
  let l : List (Fin n) := blocks.flatMap List.reverse
  have hp : l.Perm (List.finRange n) :=
    (flatMap_reverse_perm_flatten blocks).trans hflat
  have hlnd : l.Nodup := hp.nodup_iff.mpr (List.nodup_finRange n)
  have hlall : ∀ i : Fin n, i ∈ l := by
    intro i
    rw [hp.mem_iff]
    exact List.mem_finRange i
  have hllen : l.length = n := hp.length_eq.trans List.length_finRange
  let e : Fin n ≃ Fin l.length := finCongr hllen.symm
  exact e.trans (hlnd.getEquivOfForallMemList l hlall)

/-- The index list enumerated by `blockReversePerm` is literally the flattened
list of reversed blocks, not merely a permutation of it. -/
private theorem ofFn_blockReversePerm {n : ℕ}
    (blocks : List (List (Fin n)))
    (hflat : blocks.flatten.Perm (List.finRange n)) :
    List.ofFn (blockReversePerm blocks hflat) =
      blocks.flatMap List.reverse := by
  let l : List (Fin n) := blocks.flatMap List.reverse
  have hp0 : l.Perm blocks.flatten := flatMap_reverse_perm_flatten blocks
  have hp : l.Perm (List.finRange n) := hp0.trans hflat
  have hlnd : l.Nodup := hp.nodup_iff.mpr (List.nodup_finRange n)
  have hlall : ∀ i : Fin n, i ∈ l := by
    intro i
    rw [hp.mem_iff]
    exact List.mem_finRange i
  have hllen : l.length = n := hp.length_eq.trans List.length_finRange
  let e : Fin n ≃ Fin l.length := finCongr hllen.symm
  change List.ofFn (e.trans (hlnd.getEquivOfForallMemList l hlall)) = l
  have he (i : Fin n) :
      e.trans (hlnd.getEquivOfForallMemList l hlall) i = l.get (e i) := rfl
  apply List.ext_get
  · simp [hllen]
  · intro k hk1 hk2
    rw [List.get_ofFn]
    simp only [he, List.Nodup.getEquivOfForallMemList_apply]
    congr

/-- The list pair-determinant sum is the same upper-triangular finite sum used
in the intrinsic closed-walk area definition. -/
private theorem listPairDetSum_ofFn {n : ℕ} (f : Fin n → E) :
    listPairDetSum (List.ofFn f) =
      ∑ j : Fin n, ∑ i ∈ Finset.Iio j, PlanarArea.det2 (f i) (f j) := by
  induction n with
  | zero => simp [listPairDetSum]
  | succ n ih =>
      rw [List.ofFn_succ]
      simp only [listPairDetSum]
      rw [Fin.sum_univ_succ]
      have hzero : (∑ i ∈ Finset.Iio (0 : Fin (n + 1)),
          PlanarArea.det2 (f i) (f 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact (Fin.not_lt_zero i (Finset.mem_Iio.mp hi)).elim
      simp only [hzero, zero_add]
      have hinner (j : Fin n) :
          (∑ i ∈ Finset.Iio j.succ,
              PlanarArea.det2 (f i) (f j.succ)) =
            PlanarArea.det2 (f 0) (f j.succ) +
              ∑ i ∈ Finset.Iio j,
                PlanarArea.det2 (f i.succ) (f j.succ) := by
        have hset : Finset.Iio j.succ =
            insert 0 ((Finset.Iio j).map (Fin.succEmb n)) := by
          ext i
          refine Fin.cases ?_ (fun k => ?_) i
          · simp
          · simp
        rw [hset, Finset.sum_insert (by simp), Finset.sum_map]
        congr 1
      simp_rw [hinner]
      simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
      rw [ih (fun i => f i.succ), Finset.sum_add_distrib]

/-! ## Closed directed-edge walks and their companions -/

/-- A finite closed directed-edge walk, recorded up to translation by its
ordered edge vectors.  The closure equation is data, so self-intersection,
repeated directions, antiparallel directions, and zero edges are all allowed. -/
structure ClosedWalk (n : ℕ) where
  /-- Directed edges in traversal order. -/
  edge : Fin n → E
  /-- The edge vectors sum to zero, exactly the endpoint-closure condition. -/
  sum_edge_eq_zero : ∑ i, edge i = 0

namespace ClosedWalk

/-- Signed area expressed intrinsically in ordered edge coordinates.  This is
the pair-determinant form of the shoelace integral for a closed walk based at
the origin. -/
def signedArea {n : ℕ} (Q : ClosedWalk n) : ℝ :=
  (1 / 2 : ℝ) * ∑ j, ∑ i ∈ Finset.Iio j, PlanarArea.det2 (Q.edge i) (Q.edge j)

/-- The list and closed-walk normalizations of the pair-determinant area agree. -/
private theorem listPairDetSum_edges {n : ℕ} (Q : ClosedWalk n) :
    listPairDetSum (List.ofFn Q.edge) = 2 * Q.signedArea := by
  rw [listPairDetSum_ofFn]
  simp only [ClosedWalk.signedArea]
  ring

/-- Partial-sum vertices of an edge walk, based at the origin. -/
def vertex {n : ℕ} (Q : ClosedWalk n) (i : Fin n) : E :=
  ∑ j ∈ Finset.Iio i, Q.edge j

/-- The cyclic polygonal walk traced by the partial sums of the edge list. -/
def toPolygon {n : ℕ} (Q : ClosedWalk n) : Polygon E n :=
  ⟨Q.vertex⟩

/-- Advancing once around a closed edge walk adds the current directed edge,
including at the final index where closure identifies the result with zero. -/
theorem vertex_finRotate {n : ℕ} (Q : ClosedWalk n) (i : Fin n) :
    Q.vertex (finRotate n i) = Q.vertex i + Q.edge i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      by_cases hi : i = Fin.last n
      · subst i
        have hset : insert (Fin.last n) (Finset.Iio (Fin.last n)) = Finset.univ := by
          ext j
          simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_univ, iff_true]
          exact (lt_or_eq_of_le (Fin.le_last j)).symm
        have hzero : Finset.Iio (0 : Fin (n + 1)) = ∅ := by
          ext j
          simp
        simp only [vertex, finRotate_last, hzero, Finset.sum_empty]
        calc
          0 = ∑ j : Fin (n + 1), Q.edge j := Q.sum_edge_eq_zero.symm
          _ = ∑ j ∈ insert (Fin.last n) (Finset.Iio (Fin.last n)), Q.edge j := by
            rw [hset]
          _ = Q.edge (Fin.last n) + ∑ j ∈ Finset.Iio (Fin.last n), Q.edge j := by
            rw [Finset.sum_insert (by simp)]
          _ = ∑ j ∈ Finset.Iio (Fin.last n), Q.edge j + Q.edge (Fin.last n) :=
            add_comm _ _
      · have hrotate : (finRotate (n + 1) i : ℕ) = i + 1 :=
          coe_finRotate_of_ne_last hi
        have hset : Finset.Iio (finRotate (n + 1) i) =
            insert i (Finset.Iio i) := by
          ext j
          simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def]
          rw [hrotate]
          omega
        simp only [vertex, hset]
        rw [Finset.sum_insert (by simp)]
        exact add_comm _ _

/-- The intrinsic pair-determinant area of a closed edge list agrees with the
literal shoelace area of its partial-sum polygon. -/
theorem polygon_signedArea_toPolygon {n : ℕ} (Q : ClosedWalk n) :
    MathLab.PolygonRearrangement.signedArea Q.toPolygon = Q.signedArea := by
  have hedge (i : Fin n) :
      PlanarArea.det2 (Q.vertex i) (Q.vertex i + Q.edge i) =
        PlanarArea.det2 (Q.vertex i) (Q.edge i) := by
    change Q.vertex i 0 * (Q.vertex i 1 + Q.edge i 1) -
        Q.vertex i 1 * (Q.vertex i 0 + Q.edge i 0) =
      Q.vertex i 0 * Q.edge i 1 - Q.vertex i 1 * Q.edge i 0
    ring
  have hsum (i : Fin n) :
      PlanarArea.det2 (Q.vertex i) (Q.edge i) =
        ∑ j ∈ Finset.Iio i, PlanarArea.det2 (Q.edge j) (Q.edge i) := by
    simp only [vertex, PlanarArea.det2, WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_sub_distrib]
  simp only [MathLab.PolygonRearrangement.signedArea, toPolygon,
    vertex_finRotate, hedge, hsum, ClosedWalk.signedArea]

/-- Reorder the directed edges by a permutation.  Closure is preserved. -/
def permute {n : ℕ} (Q : ClosedWalk n) (σ : Equiv.Perm (Fin n)) : ClosedWalk n where
  edge i := Q.edge (σ i)
  sum_edge_eq_zero := by
    rw [Equiv.sum_comp]
    exact Q.sum_edge_eq_zero

@[simp] theorem edge_permute {n : ℕ} (Q : ClosedWalk n) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : (Q.permute σ).edge i = Q.edge (σ i) := rfl

/-- Cyclically moving the first directed edge to the end does not change the
signed area of a closed edge walk. -/
theorem signedArea_permute_finRotate {n : ℕ} (Q : ClosedWalk n) :
    (Q.permute (finRotate n)).signedArea = Q.signedArea := by
  cases n with
  | zero => simp [ClosedWalk.signedArea]
  | succ n =>
    simp only [ClosedWalk.signedArea, ClosedWalk.edge_permute]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [finRotate_last]
    have hrot (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ := by
      apply Fin.ext
      simp
    simp_rw [hrot]
    have hfirst (j : Fin n) :
        (∑ i ∈ Finset.Iio j.castSucc,
          PlanarArea.det2 (Q.edge (finRotate (n + 1) i)) (Q.edge j.succ)) =
        ∑ i ∈ Finset.Iio j,
          PlanarArea.det2 (Q.edge i.succ) (Q.edge j.succ) := by
      rw [Fin.Iio_castSucc, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Fin.castSuccEmb_apply, hrot]
    simp_rw [hfirst]
    have hlast :
        (∑ i ∈ Finset.Iio (Fin.last n),
          PlanarArea.det2 (Q.edge (finRotate (n + 1) i)) (Q.edge 0)) =
        ∑ i : Fin n, PlanarArea.det2 (Q.edge i.succ) (Q.edge 0) := by
      rw [Fin.Iio_last_eq_map, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Fin.castSuccEmb_apply, hrot]
    rw [hlast]
    have hIio_succ (j : Fin n) :
        Finset.Iio j.succ =
          insert (0 : Fin (n + 1)) ((Finset.Iio j).map (Fin.succEmb n)) := by
      ext x
      simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_map]
      constructor
      · intro hx
        by_cases h0 : x = 0
        · exact Or.inl h0
        · right
          refine ⟨x.pred h0, ?_, ?_⟩
          · change x.val - 1 < j.val
            change x.val < j.val + 1 at hx
            have hpos : 0 < x.val := Fin.pos_iff_ne_zero.mpr h0
            omega
          · simp
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · simp
        · simpa using hi
    have hsucc (j : Fin n) :
        (∑ i ∈ Finset.Iio j.succ,
          PlanarArea.det2 (Q.edge i) (Q.edge j.succ)) =
        PlanarArea.det2 (Q.edge 0) (Q.edge j.succ) +
          ∑ i ∈ Finset.Iio j,
            PlanarArea.det2 (Q.edge i.succ) (Q.edge j.succ) := by
      rw [hIio_succ]
      rw [Finset.sum_insert]
      · rw [Finset.sum_map]
        rfl
      · simp
    simp_rw [hsucc]
    have htail : (∑ i : Fin n, Q.edge i.succ) = -Q.edge 0 := by
      have h := Q.sum_edge_eq_zero
      rw [Fin.sum_univ_succ] at h
      exact eq_neg_of_add_eq_zero_right h
    have hleft :
        (∑ i : Fin n, PlanarArea.det2 (Q.edge i.succ) (Q.edge 0)) = 0 := by
      rw [← show PlanarArea.det2 (∑ i : Fin n, Q.edge i.succ) (Q.edge 0) =
          ∑ i : Fin n, PlanarArea.det2 (Q.edge i.succ) (Q.edge 0) by
        simp [PlanarArea.det2, Finset.sum_apply, Finset.sum_mul,
          Finset.sum_sub_distrib]]
      rw [htail]
      simp only [PlanarArea.det2, PiLp.neg_apply]
      ring
    have hright :
        (∑ i : Fin n, PlanarArea.det2 (Q.edge 0) (Q.edge i.succ)) = 0 := by
      rw [← show PlanarArea.det2 (Q.edge 0) (∑ i : Fin n, Q.edge i.succ) =
          ∑ i : Fin n, PlanarArea.det2 (Q.edge 0) (Q.edge i.succ) by
        simp [PlanarArea.det2, Finset.sum_apply, Finset.mul_sum,
          Finset.sum_sub_distrib]]
      rw [htail]
      simp only [PlanarArea.det2, PiLp.neg_apply]
      ring
    rw [Finset.sum_add_distrib, hleft, hright]
    have hempty :
        (∑ i ∈ Finset.Iio (0 : Fin (n + 1)),
          PlanarArea.det2 (Q.edge i) (Q.edge 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact (Fin.not_lt_zero i (Finset.mem_Iio.mp hi)).elim
    rw [hempty]
    ring

/-- Any finite cyclic cut of a closed edge walk preserves signed area. -/
@[simp] theorem signedArea_permute_finRotate_pow {n : ℕ}
    (Q : ClosedWalk n) (k : ℕ) :
    (Q.permute ((finRotate n) ^ k)).signedArea = Q.signedArea := by
  induction k with
  | zero =>
      simp [ClosedWalk.signedArea]
  | succ k ih =>
      rw [pow_succ]
      calc
        (Q.permute ((finRotate n) ^ k * finRotate n)).signedArea =
            ((Q.permute ((finRotate n) ^ k)).permute (finRotate n)).signedArea := by
              simp only [ClosedWalk.signedArea, ClosedWalk.edge_permute,
                Equiv.Perm.mul_apply]
        _ = (Q.permute ((finRotate n) ^ k)).signedArea :=
          signedArea_permute_finRotate (Q.permute ((finRotate n) ^ k))
        _ = Q.signedArea := ih

/-- A permutation puts a closed walk's nonzero edges in cyclic
counterclockwise order when some cyclic rotation of its output order is
linearly polar-sorted.  Zero edges are ignored and codirected ties are free. -/
def IsCyclicCCWEdgeSort {n : ℕ} (Q : ClosedWalk n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ k : ℕ, ∀ p : Fin n × Fin n, p.1 < p.2 →
    polarLEIgnoringZero
      (Q.edge (σ (((finRotate n) ^ k) p.1)))
      (Q.edge (σ (((finRotate n) ^ k) p.2)))

/-- The sorted companion is constructionally the same directed edge multiset:
it is the edge permutation itself, based at the origin by `toPolygon`. -/
def sortedCompanion {n : ℕ} (Q : ClosedWalk n) (σ : Equiv.Perm (Fin n)) :
    ClosedWalk n :=
  Q.permute σ

@[simp] theorem edge_sortedCompanion {n : ℕ} (Q : ClosedWalk n)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (Q.sortedCompanion σ).edge i = Q.edge (σ i) := rfl

end ClosedWalk

/-- The cyclic edge differences of any polygonal vertex walk sum to zero. -/
theorem sum_edgeVec_eq_zero {n : ℕ} (Q : Polygon E n) :
    ∑ i, edgeVec Q i = 0 := by
  rw [show ∑ i, edgeVec Q i = (∑ i, Q (finRotate n i)) - ∑ i, Q i by
    simp only [edgeVec, Finset.sum_sub_distrib]]
  rw [Equiv.sum_comp]
  exact sub_self _

/-- Forget the base point of a polygonal walk and retain its closed directed
edge list. -/
def closedWalkOfPolygon {n : ℕ} (Q : Polygon E n) : ClosedWalk n where
  edge := edgeVec Q
  sum_edge_eq_zero := sum_edgeVec_eq_zero Q

@[simp] theorem edge_closedWalkOfPolygon {n : ℕ} (Q : Polygon E n) (i : Fin n) :
    (closedWalkOfPolygon Q).edge i = edgeVec Q i := rfl

/-- A cyclic list of at least three distinct vertices whose consecutive rays
about one center turn strictly counterclockwise, and whose displayed edges
weakly support every displayed vertex on their left, is cyclically weakly
polar-sorted.  This is the production form of the independently audited B97
radial/support edge-order bridge. -/
theorem isCyclicCCWEdgeSort_refl_of_injective_strictRadial_support
    {n : ℕ} (F : Polygon E n) (o : E)
    (hn : 3 ≤ n) (hF_injective : Function.Injective F.vertices)
    (hRadial : ∀ i : Fin n,
      0 < MathLab.PlanarArea.det2 (F i - o) (F (finRotate n i) - o))
    (hSupport : ∀ i r : Fin n,
      0 ≤ MathLab.PlanarArea.det2
        (MathLab.PolygonRearrangement.edgeVec F i) (F r - F i)) :
    (MathLab.PolygonRearrangement.closedWalkOfPolygon F).IsCyclicCCWEdgeSort
      (Equiv.refl (Fin n)) := by
  letI : NeZero n := ⟨by omega⟩
  have hNegOneEqLast : (-1 : Fin n) = ⟨n - 1, by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_neg', Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hRotateNe (i : Fin n) : finRotate n i ≠ i := by
    by_cases hi : i = -1
    · subst i
      have hzero : finRotate n (-1) = 0 := by
        rw [finRotate_apply]
        simp
      rw [hzero, hNegOneEqLast]
      intro h
      have hv := congrArg Fin.val h
      change 0 = n - 1 at hv
      omega
    · exact ne_of_gt ((lt_finRotate_iff_ne_neg_one i).2 hi)
  have hEdgeNe (i : Fin n) :
      MathLab.PolygonRearrangement.edgeVec F i ≠ 0 := by
    intro he
    apply hRotateNe i
    apply hF_injective
    change F (finRotate n i) - F i = 0 at he
    exact sub_eq_zero.mp he
  have hRayNe (i : Fin n) : F i - o ≠ 0 := by
    intro hi
    have h := hRadial i
    rw [hi] at h
    simp [MathLab.PlanarArea.det2] at h
  have hCenterStrict (i : Fin n) :
      0 < MathLab.PlanarArea.det2
        (MathLab.PolygonRearrangement.edgeVec F i) (o - F i) := by
    have h := hRadial i
    simp only [MathLab.PolygonRearrangement.edgeVec,
      MathLab.PlanarArea.det2, PiLp.sub_apply] at h ⊢
    linarith
  have hConsecutiveTurn (i : Fin n) :
      0 ≤ MathLab.PlanarArea.det2
        (MathLab.PolygonRearrangement.edgeVec F i)
        (MathLab.PolygonRearrangement.edgeVec F (finRotate n i)) := by
    have h := hSupport i (finRotate n (finRotate n i))
    simp only [MathLab.PolygonRearrangement.edgeVec,
      MathLab.PlanarArea.det2, PiLp.sub_apply] at h ⊢
    linarith
  have hCoordZero {x : E} (hx0 : x 0 = 0) (hx1 : x 1 = 0) : x = 0 := by
    ext c
    fin_cases c
    · exact hx0
    · exact hx1
  have hUpperY {x : E}
      (hx : MathLab.PolygonRearrangement.inUpperHalf x) : 0 ≤ x 1 := by
    rcases hx with hx | ⟨hx, -⟩ <;> linarith
  have hLowerY {x : E}
      (hx : ¬MathLab.PolygonRearrangement.inUpperHalf x) : x 1 ≤ 0 := by
    by_contra h
    exact hx (Or.inl (lt_of_not_ge h))
  have hUpperX {x : E}
      (hx : MathLab.PolygonRearrangement.inUpperHalf x) (hy : x 1 = 0) :
      0 ≤ x 0 := by
    rcases hx with hx | ⟨-, hx⟩
    · linarith
    · exact hx
  have hLowerX {x : E}
      (hx : ¬MathLab.PolygonRearrangement.inUpperHalf x) (hy : x 1 = 0) :
      x 0 < 0 :=
    lt_of_not_ge (fun h => hx (Or.inr ⟨hy, h⟩))
  have hUpperNegIff (x : E) (hx0 : x ≠ 0) :
      MathLab.PolygonRearrangement.inUpperHalf (-x) ↔
        ¬MathLab.PolygonRearrangement.inUpperHalf x := by
    constructor
    · intro hnx hx
      have hxy := hUpperY hx
      have hnxy := hUpperY hnx
      have hx1 : x 1 = 0 := by
        simp only [PiLp.neg_apply] at hnxy
        linarith
      have hxx := hUpperX hx hx1
      have hnxx := hUpperX hnx (by simp [hx1])
      simp only [PiLp.neg_apply] at hnxx
      have hx0' : x 0 = 0 := by linarith
      exact hx0 (hCoordZero hx0' hx1)
    · intro hx
      have hxy := hLowerY hx
      by_cases hy : x 1 = 0
      · have hxx := hLowerX hx hy
        exact Or.inr ⟨by simp [hy], by simp only [PiLp.neg_apply]; linarith⟩
      · exact Or.inl (by
          simp only [PiLp.neg_apply]
          exact neg_pos.mpr (lt_of_le_of_ne hxy hy))
  have hUpperPosSMulIff (t : ℝ) (ht : 0 < t) (x : E) :
      MathLab.PolygonRearrangement.inUpperHalf (t • x) ↔
        MathLab.PolygonRearrangement.inUpperHalf x := by
    simp only [MathLab.PolygonRearrangement.inUpperHalf,
      PiLp.smul_apply, smul_eq_mul]
    constructor
    · rintro (hy | ⟨hy, hx⟩)
      · exact Or.inl (by nlinarith)
      · exact Or.inr ⟨by
          rcases mul_eq_zero.mp hy with h | h
          · exact (ht.ne' h).elim
          · exact h, by nlinarith⟩
    · rintro (hy | ⟨hy, hx⟩)
      · exact Or.inl (mul_pos ht hy)
      · exact Or.inr ⟨by simp [hy], mul_nonneg ht.le hx⟩
  have hScalarOfDetZero (u v : E) (hu : u ≠ 0)
      (hdet : MathLab.PlanarArea.det2 u v = 0) :
      ∃ t : ℝ, v = t • u := by
    by_cases hu0 : u 0 = 0
    · have hu1 : u 1 ≠ 0 := by
        intro hu1
        exact hu (hCoordZero hu0 hu1)
      refine ⟨v 1 / u 1, ?_⟩
      ext c
      fin_cases c
      · have hv0 : v 0 = 0 := by
          simp only [MathLab.PlanarArea.det2, hu0, zero_mul, sub_zero] at hdet
          have huv : u 1 * v 0 = 0 := by linarith
          exact (mul_eq_zero.mp huv).resolve_left hu1
        simp [hv0, hu0]
      · change v 1 = (v 1 / u 1) * u 1
        field_simp
    · refine ⟨v 0 / u 0, ?_⟩
      ext c
      fin_cases c
      · change v 0 = (v 0 / u 0) * u 0
        field_simp
      · simp only [MathLab.PlanarArea.det2] at hdet
        change v 1 = (v 0 / u 0) * u 1
        field_simp
        linarith
  have hNoSameRadialDirection (i r : Fin n) (hir : i ≠ r)
      (hsame : MathLab.PolygonRearrangement.inUpperHalf (F i - o) ↔
        MathLab.PolygonRearrangement.inUpperHalf (F r - o))
      (hdet : MathLab.PlanarArea.det2 (F i - o) (F r - o) = 0) : False := by
    obtain ⟨t, ht⟩ := hScalarOfDetZero (F i - o) (F r - o) (hRayNe i) hdet
    have htpos : 0 < t := by
      have ht0 : t ≠ 0 := by
        intro ht0
        rw [ht0, zero_smul] at ht
        exact hRayNe r ht
      rcases lt_or_gt_of_ne ht0 with htneg | htpos
      · have hrewrite : F r - o = (-t) • (-(F i - o)) := by
          rw [ht]
          module
        have hnegpos : 0 < -t := neg_pos.mpr htneg
        have hrHalf :
            MathLab.PolygonRearrangement.inUpperHalf (F r - o) ↔
              MathLab.PolygonRearrangement.inUpperHalf (-(F i - o)) := by
          rw [hrewrite]
          exact hUpperPosSMulIff (-t) hnegpos (-(F i - o))
        have hcontra :
            MathLab.PolygonRearrangement.inUpperHalf (F i - o) ↔
              ¬MathLab.PolygonRearrangement.inUpperHalf (F i - o) :=
          hsame.trans (hrHalf.trans (hUpperNegIff _ (hRayNe i)))
        by_cases hiHalf : MathLab.PolygonRearrangement.inUpperHalf (F i - o)
        · exfalso
          exact (hcontra.mp hiHalf) hiHalf
        · exfalso
          exact hiHalf (hcontra.mpr hiHalf)
      · exact htpos
    have htne : t ≠ 1 := by
      intro ht1
      apply hir
      apply hF_injective
      have hsub : F r - o = F i - o := by simpa [ht1] using ht
      simpa only [sub_add_cancel] using (congrArg (· + o) hsub).symm
    rcases lt_or_gt_of_ne htne with htlt | htgt
    · have hsupp := hSupport r i
      have hcenter := hCenterStrict r
      have hFr : F r = t • (F i - o) + o := (sub_eq_iff_eq_add).mp ht
      rw [hFr] at hsupp hcenter
      simp only [MathLab.PolygonRearrangement.edgeVec,
        MathLab.PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul] at hsupp hcenter
      nlinarith [mul_pos htpos (sub_pos.mpr htlt)]
    · have hsupp := hSupport i r
      have hcenter := hCenterStrict i
      have hFr : F r = t • (F i - o) + o := (sub_eq_iff_eq_add).mp ht
      rw [hFr] at hsupp
      simp only [MathLab.PolygonRearrangement.edgeVec,
        MathLab.PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul] at hsupp hcenter
      nlinarith [sub_pos.mpr htgt]
  have hConsecutiveCodirected (i : Fin n)
      (hdet : MathLab.PlanarArea.det2
        (MathLab.PolygonRearrangement.edgeVec F i)
        (MathLab.PolygonRearrangement.edgeVec F (finRotate n i)) = 0) :
      ∃ t : ℝ, 0 < t ∧
        MathLab.PolygonRearrangement.edgeVec F (finRotate n i) =
          t • MathLab.PolygonRearrangement.edgeVec F i := by
    obtain ⟨t, ht⟩ := hScalarOfDetZero
      (MathLab.PolygonRearrangement.edgeVec F i)
      (MathLab.PolygonRearrangement.edgeVec F (finRotate n i))
      (hEdgeNe i) hdet
    refine ⟨t, ?_, ht⟩
    have hc := hCenterStrict (finRotate n i)
    rw [ht] at hc
    have hfactor :
        MathLab.PlanarArea.det2
            (t • MathLab.PolygonRearrangement.edgeVec F i)
            (o - F (finRotate n i)) =
          t * MathLab.PlanarArea.det2
            (MathLab.PolygonRearrangement.edgeVec F i) (o - F i) := by
      simp only [MathLab.PolygonRearrangement.edgeVec,
        MathLab.PlanarArea.det2, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [hfactor] at hc
    rcases (mul_pos_iff.mp hc) with h | h
    · exact h.1
    · exact (not_lt_of_ge (hCenterStrict i).le h.2).elim
  have hNoEdgeStrictlyBetweenConsecutive (i j : Fin n) :
      ¬(0 < MathLab.PlanarArea.det2
          (MathLab.PolygonRearrangement.edgeVec F i)
          (MathLab.PolygonRearrangement.edgeVec F j) ∧
        0 < MathLab.PlanarArea.det2
          (MathLab.PolygonRearrangement.edgeVec F j)
          (MathLab.PolygonRearrangement.edgeVec F (finRotate n i))) := by
    rintro ⟨hax, hxb⟩
    have hdpos : 0 < MathLab.PlanarArea.det2
        (MathLab.PolygonRearrangement.edgeVec F i)
        (MathLab.PolygonRearrangement.edgeVec F (finRotate n i)) := by
      have hdnonneg := hConsecutiveTurn i
      refine lt_of_le_of_ne hdnonneg ?_
      intro hd
      obtain ⟨t, htpos, ht⟩ := hConsecutiveCodirected i hd.symm
      rw [ht] at hxb
      simp only [MathLab.PlanarArea.det2, PiLp.smul_apply,
        smul_eq_mul] at hax hxb
      nlinarith [mul_pos htpos hax]
    let a := MathLab.PolygonRearrangement.edgeVec F i
    let b := MathLab.PolygonRearrangement.edgeVec F (finRotate n i)
    let x := MathLab.PolygonRearrangement.edgeVec F j
    let α : ℝ := MathLab.PlanarArea.det2 x b / MathLab.PlanarArea.det2 a b
    let β : ℝ := MathLab.PlanarArea.det2 a x / MathLab.PlanarArea.det2 a b
    have hα : 0 < α := div_pos hxb hdpos
    have hβ : 0 < β := div_pos hax hdpos
    have hxlin : x = α • a + β • b := by
      ext c
      fin_cases c
      · change x 0 = α * a 0 + β * b 0
        simp only [α, β]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        apply (eq_div_iff (ne_of_gt hdpos)).2
        simp only [MathLab.PlanarArea.det2]
        ring
      · change x 1 = α * a 1 + β * b 1
        simp only [α, β]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        apply (eq_div_iff (ne_of_gt hdpos)).2
        simp only [MathLab.PlanarArea.det2]
        ring
    let z := F j - F (finRotate n i)
    have haz : 0 ≤ MathLab.PlanarArea.det2 a z := by
      have h := hSupport i j
      simp only [a, z, MathLab.PolygonRearrangement.edgeVec,
        MathLab.PlanarArea.det2, PiLp.sub_apply] at h ⊢
      linarith
    have hbz : 0 ≤ MathLab.PlanarArea.det2 b z := by
      simpa only [b, z] using hSupport (finRotate n i) j
    have hxz : MathLab.PlanarArea.det2 x z ≤ 0 := by
      have h := hSupport j (finRotate n i)
      simp only [x, z, MathLab.PlanarArea.det2, PiLp.sub_apply] at h ⊢
      linarith
    have hxz_expand : MathLab.PlanarArea.det2 x z =
        α * MathLab.PlanarArea.det2 a z +
          β * MathLab.PlanarArea.det2 b z := by
      rw [hxlin]
      simp only [MathLab.PlanarArea.det2, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hαaz : 0 ≤ α * MathLab.PlanarArea.det2 a z :=
      mul_nonneg hα.le haz
    have hβbz : 0 ≤ β * MathLab.PlanarArea.det2 b z :=
      mul_nonneg hβ.le hbz
    have haz0 : MathLab.PlanarArea.det2 a z = 0 := by
      have : α * MathLab.PlanarArea.det2 a z = 0 := by
        rw [hxz_expand] at hxz
        linarith
      exact (mul_eq_zero.mp this).resolve_left hα.ne'
    have hbz0 : MathLab.PlanarArea.det2 b z = 0 := by
      have : β * MathLab.PlanarArea.det2 b z = 0 := by
        rw [hxz_expand] at hxz
        linarith
      exact (mul_eq_zero.mp this).resolve_left hβ.ne'
    obtain ⟨s, hzs⟩ := hScalarOfDetZero a z (by simpa only [a] using hEdgeNe i) haz0
    have hs : s = 0 := by
      have hprod : s * MathLab.PlanarArea.det2 b a = 0 := by
        calc
          s * MathLab.PlanarArea.det2 b a =
              MathLab.PlanarArea.det2 b (s • a) := by
                simp only [MathLab.PlanarArea.det2, PiLp.smul_apply,
                  smul_eq_mul]
                ring
          _ = 0 := by simpa only [hzs] using hbz0
      exact (mul_eq_zero.mp hprod).resolve_right (by
        simp only [MathLab.PlanarArea.det2] at hdpos ⊢
        nlinarith)
    have hz0 : z = 0 := by simp [hzs, hs]
    have hj : j = finRotate n i := by
      apply hF_injective
      exact sub_eq_zero.mp hz0
    subst j
    simp only [MathLab.PlanarArea.det2] at hxb
    nlinarith
  have hUniqueStrictExit (i j : Fin n) (t : ℝ) (htpos : 0 < t)
      (hcodir : MathLab.PolygonRearrangement.edgeVec F j =
        t • MathLab.PolygonRearrangement.edgeVec F i)
      (hiturn : 0 < MathLab.PlanarArea.det2
        (MathLab.PolygonRearrangement.edgeVec F i)
        (MathLab.PolygonRearrangement.edgeVec F (finRotate n i)))
      (hjturn : 0 < MathLab.PlanarArea.det2
        (MathLab.PolygonRearrangement.edgeVec F j)
        (MathLab.PolygonRearrangement.edgeVec F (finRotate n j))) :
      i = j := by
    let a := MathLab.PolygonRearrangement.edgeVec F i
    let bi := MathLab.PolygonRearrangement.edgeVec F (finRotate n i)
    let bj := MathLab.PolygonRearrangement.edgeVec F (finRotate n j)
    let z := F j - F i
    have haz : 0 ≤ MathLab.PlanarArea.det2 a z := by
      simpa only [a, z] using hSupport i j
    have htaz_nonpos : t * MathLab.PlanarArea.det2 a z ≤ 0 := by
      have h := hSupport j i
      rw [hcodir] at h
      simp only [a, z, MathLab.PlanarArea.det2, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul] at h ⊢
      nlinarith
    have haz_le : MathLab.PlanarArea.det2 a z ≤ 0 := by
      by_contra h
      have hazpos : 0 < MathLab.PlanarArea.det2 a z := lt_of_not_ge h
      exact (not_lt_of_ge htaz_nonpos) (mul_pos htpos hazpos)
    have haz0 : MathLab.PlanarArea.det2 a z = 0 := le_antisymm haz_le haz
    obtain ⟨s, hzs⟩ := hScalarOfDetZero a z
      (by simpa only [a] using hEdgeNe i) haz0
    have hFj : F j = s • a + F i := (sub_eq_iff_eq_add).mp hzs
    have hFnj : F (finRotate n j) = t • a + F j := by
      apply (sub_eq_iff_eq_add).mp
      simpa only [a, MathLab.PolygonRearrangement.edgeVec] using hcodir
    have hFni : F (finRotate n i) = a + F i := by
      apply (sub_eq_iff_eq_add).mp
      rfl
    let δ : ℝ := s + t - 1
    have hdiff : F (finRotate n j) - F (finRotate n i) = δ • a := by
      rw [hFnj, hFj, hFni]
      simp only [δ]
      module
    have hbi_a : MathLab.PlanarArea.det2 bi a < 0 := by
      simp only [bi, a, MathLab.PlanarArea.det2] at hiturn ⊢
      nlinarith
    have hδle : δ ≤ 0 := by
      have h := hSupport (finRotate n i) (finRotate n j)
      rw [hdiff] at h
      have hfactor : MathLab.PlanarArea.det2 bi (δ • a) =
          δ * MathLab.PlanarArea.det2 bi a := by
        simp only [MathLab.PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hfactor] at h
      exact le_of_not_gt (fun hδpos =>
        (not_lt_of_ge h) (mul_neg_of_pos_of_neg hδpos hbi_a))
    have habj : 0 < MathLab.PlanarArea.det2 a bj := by
      rw [hcodir] at hjturn
      have hfactor : MathLab.PlanarArea.det2 (t • a) bj =
          t * MathLab.PlanarArea.det2 a bj := by
        simp only [MathLab.PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hfactor] at hjturn
      rcases (mul_pos_iff.mp hjturn) with h | h
      · exact h.2
      · exact (not_lt_of_ge htpos.le h.1).elim
    have hdiff' : F (finRotate n i) - F (finRotate n j) = (-δ) • a := by
      rw [← neg_sub, hdiff]
      module
    have hδge : 0 ≤ δ := by
      have h := hSupport (finRotate n j) (finRotate n i)
      rw [hdiff'] at h
      have hfactor : MathLab.PlanarArea.det2 bj ((-δ) • a) =
          δ * MathLab.PlanarArea.det2 a bj := by
        simp only [MathLab.PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hfactor] at h
      exact le_of_not_gt (fun hδneg =>
        (not_lt_of_ge h) (mul_neg_of_neg_of_pos hδneg habj))
    have hδ : δ = 0 := le_antisymm hδle hδge
    have hv : F (finRotate n j) = F (finRotate n i) := by
      apply sub_eq_zero.mp
      rw [hdiff, hδ, zero_smul]
    apply (finRotate n).injective
    exact (hF_injective hv).symm
  let e : Fin n → E := fun i => MathLab.PolygonRearrangement.edgeVec F i
  let bad : Fin n → Prop := fun i =>
    ¬MathLab.PolygonRearrangement.inUpperHalf (e i) ∧
      MathLab.PolygonRearrangement.inUpperHalf (e (finRotate n i))
  have hBadTurn (i : Fin n) (hi : bad i) :
      0 < MathLab.PlanarArea.det2 (e i) (e (finRotate n i)) := by
    have hdne : 0 ≠ MathLab.PlanarArea.det2 (e i) (e (finRotate n i)) := by
      intro hd
      obtain ⟨t, htpos, ht⟩ := hConsecutiveCodirected i (by simpa only [e] using hd.symm)
      have hhalf : MathLab.PolygonRearrangement.inUpperHalf (e (finRotate n i)) ↔
          MathLab.PolygonRearrangement.inUpperHalf (e i) := by
        rw [show e (finRotate n i) = t • e i by simpa only [e] using ht]
        exact hUpperPosSMulIff t htpos (e i)
      exact hi.1 (hhalf.mp hi.2)
    exact lt_of_le_of_ne (by simpa only [e] using hConsecutiveTurn i) hdne
  have hLowerSectorTrans (u v w : E)
      (hu : ¬MathLab.PolygonRearrangement.inUpperHalf u)
      (hv : ¬MathLab.PolygonRearrangement.inUpperHalf v)
      (hw : MathLab.PolygonRearrangement.inUpperHalf w) (hw0 : w ≠ 0)
      (huw : 0 < MathLab.PlanarArea.det2 u w)
      (huv : 0 < MathLab.PlanarArea.det2 u v) :
      0 < MathLab.PlanarArea.det2 v w := by
    have huy := hLowerY hu
    have hvy := hLowerY hv
    have hwy := hUpperY hw
    by_cases hwy0 : w 1 = 0
    · have hwx := hUpperX hw hwy0
      have hwxne : w 0 ≠ 0 := by
        intro hwx0
        exact hw0 (hCoordZero hwx0 hwy0)
      have hwxpos : 0 < w 0 := lt_of_le_of_ne hwx (Ne.symm hwxne)
      have hvyneg : v 1 < 0 := by
        refine lt_of_le_of_ne hvy ?_
        intro hvy0
        have hvx := hLowerX hv hvy0
        simp only [MathLab.PlanarArea.det2, hvy0, mul_zero, sub_zero] at huv
        nlinarith [mul_nonneg_of_nonpos_of_nonpos huy hvx.le]
      simp only [MathLab.PlanarArea.det2, hwy0, mul_zero, sub_zero]
      nlinarith [mul_pos (neg_pos.mpr hvyneg) hwxpos]
    · have hwypos : 0 < w 1 := lt_of_le_of_ne hwy (Ne.symm hwy0)
      by_contra h
      have hvwle : MathLab.PlanarArea.det2 v w ≤ 0 := le_of_not_gt h
      have hid : v 1 * MathLab.PlanarArea.det2 u w =
          w 1 * MathLab.PlanarArea.det2 u v +
            u 1 * MathLab.PlanarArea.det2 v w := by
        simp only [MathLab.PlanarArea.det2]
        ring
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hvy huw.le,
        mul_pos hwypos huv,
        mul_nonneg_of_nonpos_of_nonpos huy hvwle]
  have hBadUnique (i j : Fin n) (hi : bad i) (hj : bad j) : i = j := by
    have hiturn := hBadTurn i hi
    have hjturn := hBadTurn j hj
    have hijle : MathLab.PlanarArea.det2 (e i) (e j) ≤ 0 := by
      apply le_of_not_gt
      intro hijpos
      apply hNoEdgeStrictlyBetweenConsecutive i j
      constructor
      · simpa only [e] using hijpos
      · simpa only [e] using (hLowerSectorTrans (e i) (e j)
          (e (finRotate n i)) hi.1 hj.1 hi.2
          (by simpa only [e] using hEdgeNe (finRotate n i)) hiturn hijpos)
    have hjile : MathLab.PlanarArea.det2 (e j) (e i) ≤ 0 := by
      apply le_of_not_gt
      intro hjipos
      apply hNoEdgeStrictlyBetweenConsecutive j i
      constructor
      · simpa only [e] using hjipos
      · simpa only [e] using (hLowerSectorTrans (e j) (e i)
          (e (finRotate n j)) hj.1 hi.1 hj.2
          (by simpa only [e] using hEdgeNe (finRotate n j)) hjturn hjipos)
    have hij0 : MathLab.PlanarArea.det2 (e i) (e j) = 0 := by
      have hanti : MathLab.PlanarArea.det2 (e j) (e i) =
          -MathLab.PlanarArea.det2 (e i) (e j) := by
        simp only [MathLab.PlanarArea.det2]
        ring
      rw [hanti] at hjile
      linarith
    obtain ⟨t, ht⟩ := hScalarOfDetZero (e i) (e j)
      (by simpa only [e] using hEdgeNe i) hij0
    have htpos : 0 < t := by
      have ht0 : t ≠ 0 := by
        intro ht0
        rw [ht0, zero_smul] at ht
        have hej0 : e j ≠ 0 := by simpa only [e] using hEdgeNe j
        exact hej0 ht
      rcases lt_or_gt_of_ne ht0 with htneg | htpos
      · have hrewrite : e j = (-t) • (-(e i)) := by
          rw [ht]
          module
        have hjupper : MathLab.PolygonRearrangement.inUpperHalf (e j) := by
          rw [hrewrite]
          apply (hUpperPosSMulIff (-t) (neg_pos.mpr htneg) (-(e i))).mpr
          exact (hUpperNegIff (e i) (by simpa only [e] using hEdgeNe i)).2 hi.1
        exact (hj.1 hjupper).elim
      · exact htpos
    exact hUniqueStrictExit i j t htpos (by simpa only [e] using ht)
      (by simpa only [e] using hiturn) (by simpa only [e] using hjturn)
  have hPolarTrans (u v w : E) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
      (hw0 : w ≠ 0)
      (huv : MathLab.PolygonRearrangement.polarLE u v)
      (hvw : MathLab.PolygonRearrangement.polarLE v w) :
      MathLab.PolygonRearrangement.polarLE u w := by
    have hdetTransSame
        (huvHalf : MathLab.PolygonRearrangement.inUpperHalf u ↔
          MathLab.PolygonRearrangement.inUpperHalf v)
        (hvwHalf : MathLab.PolygonRearrangement.inUpperHalf v ↔
          MathLab.PolygonRearrangement.inUpperHalf w)
        (hdetuv : 0 ≤ MathLab.PlanarArea.det2 u v)
        (hdetvw : 0 ≤ MathLab.PlanarArea.det2 v w) :
        0 ≤ MathLab.PlanarArea.det2 u w := by
      have hid : v 1 * MathLab.PlanarArea.det2 u w =
          w 1 * MathLab.PlanarArea.det2 u v +
            u 1 * MathLab.PlanarArea.det2 v w := by
        simp only [MathLab.PlanarArea.det2]
        ring
      rcases lt_trichotomy (v 1) 0 with hvneg | hvzero | hvpos
      · have hvHalf : ¬MathLab.PolygonRearrangement.inUpperHalf v := by
          intro hvHalf
          exact (not_lt_of_ge (hUpperY hvHalf)) hvneg
        have huHalf : ¬MathLab.PolygonRearrangement.inUpperHalf u :=
          fun h => hvHalf (huvHalf.mp h)
        have hwHalf : ¬MathLab.PolygonRearrangement.inUpperHalf w :=
          fun h => hvHalf (hvwHalf.mpr h)
        have huy := hLowerY huHalf
        have hwy := hLowerY hwHalf
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hwy hdetuv,
          mul_nonpos_of_nonpos_of_nonneg huy hdetvw]
      · by_cases hvHalf : MathLab.PolygonRearrangement.inUpperHalf v
        · have huHalf : MathLab.PolygonRearrangement.inUpperHalf u :=
            huvHalf.mpr hvHalf
          have hwHalf : MathLab.PolygonRearrangement.inUpperHalf w :=
            hvwHalf.mp hvHalf
          have hvx := hUpperX hvHalf hvzero
          have hvxne : v 0 ≠ 0 := by
            intro h
            exact hv0 (hCoordZero h hvzero)
          have hvxpos : 0 < v 0 := lt_of_le_of_ne hvx (Ne.symm hvxne)
          have huyzero : u 1 = 0 := by
            have huy := hUpperY huHalf
            simp only [MathLab.PlanarArea.det2, hvzero, mul_zero] at hdetuv
            nlinarith
          have hux := hUpperX huHalf huyzero
          have hwy := hUpperY hwHalf
          simp only [MathLab.PlanarArea.det2, huyzero, zero_mul, sub_zero]
          exact mul_nonneg hux hwy
        · have huHalf : ¬MathLab.PolygonRearrangement.inUpperHalf u :=
            fun h => hvHalf (huvHalf.mp h)
          have hwHalf : ¬MathLab.PolygonRearrangement.inUpperHalf w :=
            fun h => hvHalf (hvwHalf.mpr h)
          have hvx := hLowerX hvHalf hvzero
          have huyzero : u 1 = 0 := by
            have huy := hLowerY huHalf
            simp only [MathLab.PlanarArea.det2, hvzero, mul_zero] at hdetuv
            nlinarith
          have hux := (hLowerX huHalf huyzero).le
          have hwy := hLowerY hwHalf
          simp only [MathLab.PlanarArea.det2, huyzero, zero_mul, sub_zero]
          exact mul_nonneg_of_nonpos_of_nonpos hux hwy
      · have hvHalf : MathLab.PolygonRearrangement.inUpperHalf v := Or.inl hvpos
        have huHalf : MathLab.PolygonRearrangement.inUpperHalf u :=
          huvHalf.mpr hvHalf
        have hwHalf : MathLab.PolygonRearrangement.inUpperHalf w :=
          hvwHalf.mp hvHalf
        have huy := hUpperY huHalf
        have hwy := hUpperY hwHalf
        nlinarith [mul_nonneg hwy hdetuv, mul_nonneg huy hdetvw]
    unfold MathLab.PolygonRearrangement.polarLE at huv hvw ⊢
    rcases huv with ⟨hu, hnv⟩ | ⟨huvHalf, hdetuv⟩
    · rcases hvw with ⟨hv, hnw⟩ | ⟨hvwHalf, hdetvw⟩
      · exact (hnv hv).elim
      · exact Or.inl ⟨hu, fun hw => hnv (hvwHalf.mpr hw)⟩
    · rcases hvw with ⟨hv, hnw⟩ | ⟨hvwHalf, hdetvw⟩
      · exact Or.inl ⟨huvHalf.mpr hv, hnw⟩
      · exact Or.inr
          ⟨huvHalf.trans hvwHalf, hdetTransSame huvHalf hvwHalf hdetuv hdetvw⟩
  have hPolarAdjacentOfNotBad (i : Fin n) (hi : ¬bad i) :
      MathLab.PolygonRearrangement.polarLE (e i) (e (finRotate n i)) := by
    unfold MathLab.PolygonRearrangement.polarLE
    by_cases hui : MathLab.PolygonRearrangement.inUpperHalf (e i)
    · by_cases hv : MathLab.PolygonRearrangement.inUpperHalf (e (finRotate n i))
      · exact Or.inr ⟨⟨fun _ => hv, fun _ => hui⟩,
          by simpa only [e] using hConsecutiveTurn i⟩
      · exact Or.inl ⟨hui, hv⟩
    · by_cases hv : MathLab.PolygonRearrangement.inUpperHalf (e (finRotate n i))
      · exact (hi ⟨hui, hv⟩).elim
      · exact Or.inr ⟨⟨fun h => (hui h).elim, fun h => (hv h).elim⟩,
          by simpa only [e] using hConsecutiveTurn i⟩
  let r : Fin n → Fin n → Prop := fun i j =>
    MathLab.PolygonRearrangement.polarLE (e i) (e j)
  letI : IsTrans (Fin n) r := ⟨by
    intro i j k hij hjk
    exact hPolarTrans (e i) (e j) (e k)
      (by simpa only [e] using hEdgeNe i)
      (by simpa only [e] using hEdgeNe j)
      (by simpa only [e] using hEdgeNe k) hij hjk⟩
  have hLinearSortOfMap (f : Fin n → Fin n)
      (hstep : ∀ (q : ℕ) (hq : q + 1 < n),
        f ⟨q + 1, hq⟩ = finRotate n (f ⟨q, by omega⟩))
      (hnobad : ∀ (q : ℕ) (hq : q + 1 < n), ¬bad (f ⟨q, by omega⟩)) :
      ∀ p : Fin n × Fin n, p.1 < p.2 → r (f p.1) (f p.2) := by
    have hchain : (List.ofFn f).IsChain r := by
      rw [List.isChain_ofFn]
      intro q hq
      rw [hstep q hq]
      exact hPolarAdjacentOfNotBad _ (hnobad q hq)
    have hpw : (List.ofFn f).Pairwise r :=
      List.isChain_iff_pairwise.mp hchain
    rw [List.pairwise_ofFn] at hpw
    rintro ⟨p, q⟩ hpq
    exact hpw hpq
  by_cases hcut : ∃ i : Fin n, bad i
  · obtain ⟨i, hi⟩ := hcut
    let s : Fin n := finRotate n i
    let f : Fin n → Fin n := finCycle s
    have hstep : ∀ (q : ℕ) (hq : q + 1 < n),
        f ⟨q + 1, hq⟩ = finRotate n (f ⟨q, by omega⟩) := by
      intro q hq
      change (⟨q + 1, hq⟩ : Fin n) + s =
        finRotate n ((⟨q, by omega⟩ : Fin n) + s)
      rw [finRotate_apply]
      have hsucc : (⟨q + 1, hq⟩ : Fin n) =
          (⟨q, by omega⟩ : Fin n) + 1 := by
        apply Fin.ext
        simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt hq]
      rw [hsucc]
      abel
    have hnobad : ∀ (q : ℕ) (hq : q + 1 < n),
        ¬bad (f ⟨q, by omega⟩) := by
      intro q hq hqbad
      have heq : f ⟨q, by omega⟩ = i := hBadUnique _ _ hqbad hi
      have hs : s = i + 1 := by
        simp only [s, finRotate_apply]
      have hcalc : ((⟨q, by omega⟩ : Fin n) + 1) + i = i := by
        calc
          ((⟨q, by omega⟩ : Fin n) + 1) + i =
              (⟨q, by omega⟩ : Fin n) + (i + 1) := by abel
          _ = (⟨q, by omega⟩ : Fin n) + s := by rw [← hs]
          _ = f ⟨q, by omega⟩ := rfl
          _ = i := heq
      have hzero : (⟨q, by omega⟩ : Fin n) + 1 = 0 := by
        apply add_right_cancel (b := i)
        simpa using hcalc
      have hval := congrArg Fin.val hzero
      simp only [Fin.add_def, Fin.val_mk, Fin.val_one, Fin.val_zero] at hval
      have hone : (1 : Fin n).val = 1 := by
        change 1 % n = 1
        rw [Nat.mod_eq_of_lt (by omega)]
      rw [hone, Nat.mod_eq_of_lt hq] at hval
      omega
    have hlin := hLinearSortOfMap f hstep hnobad
    have hfPow (p : Fin n) : ((finRotate n) ^ s.val) p = f p := by
      change ((finRotate n)^[s.val]) p = f p
      rw [← finCycle_eq_finRotate_iterate]
    refine ⟨s.val, ?_⟩
    intro p hp
    simp only [Equiv.refl_apply]
    unfold MathLab.PolygonRearrangement.polarLEIgnoringZero
    right
    right
    rw [hfPow p.1, hfPow p.2]
    exact hlin p hp
  · have hstep : ∀ (q : ℕ) (hq : q + 1 < n),
        (⟨q + 1, hq⟩ : Fin n) = finRotate n ⟨q, by omega⟩ := by
      intro q hq
      apply Fin.ext
      simp [finRotate_apply, Fin.add_def, Nat.mod_eq_of_lt hq]
    have hnobad : ∀ (q : ℕ) (hq : q + 1 < n),
        ¬bad ((fun x : Fin n => x) ⟨q, by omega⟩) := by
      intro q hq
      exact fun h => hcut ⟨⟨q, by omega⟩, h⟩
    have hlin := hLinearSortOfMap (fun x : Fin n => x) hstep hnobad
    refine ⟨0, ?_⟩
    intro p hp
    simp only [pow_zero, Equiv.Perm.one_apply, Equiv.refl_apply]
    unfold MathLab.PolygonRearrangement.polarLEIgnoringZero
    exact Or.inr (Or.inr (hlin p hp))

/-- The partial-sum trace of a polygon's cyclic edge differences is its vertex
trace translated so that the first vertex is the origin. -/
private theorem vertex_closedWalkOfPolygon {n : ℕ} (F : Polygon E n) (i : Fin n) :
    (closedWalkOfPolygon F).vertex i =
      F i - F ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let p : ℕ → E := fun k => if hk : k < n + 1 then F ⟨k, hk⟩ else 0
    change (∑ j ∈ Finset.Iio i, edgeVec F j) = _
    have hsum :
        (∑ j ∈ Finset.Iio i, edgeVec F j) =
          ∑ k ∈ Finset.Iio i.val, (p (k + 1) - p k) := by
      refine Finset.sum_bij (s := Finset.Iio i) (t := Finset.Iio i.val)
        (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj
        have hji : j < i := Finset.mem_Iio.mp hj
        exact Finset.mem_Iio.mpr hji
      · intro a ha b hb hab
        exact Fin.ext hab
      · intro k hk
        have hki : k < i.val := Finset.mem_Iio.mp hk
        let a : Fin (n + 1) := ⟨k, lt_trans hki i.isLt⟩
        refine ⟨a, ?_, rfl⟩
        exact Finset.mem_Iio.mpr hki
      · intro j hj
        have hjiFin : j < i := Finset.mem_Iio.mp hj
        have hji : j.val < i.val := hjiFin
        have hjn : j.val < n := by omega
        have hj1 : j.val + 1 < n + 1 := Nat.succ_lt_succ hjn
        rw [edgeVec, finRotate_of_lt hjn]
        simp only [p, dif_pos j.isLt, dif_pos hj1]
    rw [hsum]
    rw [show Finset.Iio i.val = Finset.range i.val by ext k; simp]
    rw [Finset.sum_range_sub]
    simp only [p, dif_pos i.isLt, dif_pos (Nat.zero_lt_succ n)]

/-- Passing from cyclic vertices to their closed directed-edge list preserves
signed shoelace area. -/
private theorem signedArea_closedWalkOfPolygon {n : ℕ} (F : Polygon E n) :
    (closedWalkOfPolygon F).signedArea = signedArea F := by
  cases n with
  | zero => simp [ClosedWalk.signedArea, signedArea]
  | succ n =>
    let z : Fin (n + 1) := 0
    have hv (i : Fin (n + 1)) :
        (closedWalkOfPolygon F).vertex i = F i - F z := by
      simpa [z] using vertex_closedWalkOfPolygon F i
    rw [← ClosedWalk.polygon_signedArea_toPolygon]
    simp only [signedArea, ClosedWalk.toPolygon, hv]
    have hterm (i : Fin (n + 1)) :
        PlanarArea.det2 (F i - F z) (F (finRotate (n + 1) i) - F z) =
          PlanarArea.det2 (F i) (F (finRotate (n + 1) i)) +
            PlanarArea.det2 (F z) (F i) -
              PlanarArea.det2 (F z) (F (finRotate (n + 1) i)) := by
      simp only [PlanarArea.det2, PiLp.sub_apply]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hrotate :
        (∑ i : Fin (n + 1),
          PlanarArea.det2 (F z) (F (finRotate (n + 1) i))) =
            ∑ i : Fin (n + 1), PlanarArea.det2 (F z) (F i) := by
      simpa using Equiv.sum_comp (finRotate (n + 1))
        (fun i : Fin (n + 1) => PlanarArea.det2 (F z) (F i))
    rw [hrotate]
    ring

/-! ## Endpoint-preserving reversal of a finite edge block -/

/-- An open finite directed-edge chain, represented by its initial point and
ordered edge list. -/
structure EdgeChain (n : ℕ) where
  /-- Initial endpoint. -/
  start : E
  /-- Directed edges in traversal order. -/
  edge : Fin n → E

namespace EdgeChain

/-- Terminal endpoint of an edge chain. -/
def finish {n : ℕ} (γ : EdgeChain n) : E :=
  γ.start + ∑ i, γ.edge i

/-- The determinant line integral of a chain.  The first term restores the
chosen endpoints after translating the edge partial sums to the origin. -/
def lineIntegral {n : ℕ} (γ : EdgeChain n) : ℝ :=
  (1 / 2 : ℝ) * PlanarArea.det2 γ.start γ.finish +
    (1 / 2 : ℝ) * ∑ j, ∑ i ∈ Finset.Iio j, PlanarArea.det2 (γ.edge i) (γ.edge j)

/-- Reverse the order of an edge block without negating its directed edges.
This is the endpoint-preserving 180-degree block reversal used in the informal
proof, expressed in edge coordinates. -/
def reverse {n : ℕ} (γ : EdgeChain n) : EdgeChain n where
  start := γ.start
  edge i := γ.edge i.rev

@[simp] theorem start_reverse {n : ℕ} (γ : EdgeChain n) :
    γ.reverse.start = γ.start := rfl

@[simp] theorem edge_reverse {n : ℕ} (γ : EdgeChain n) (i : Fin n) :
    γ.reverse.edge i = γ.edge i.rev := rfl

/-- Reversing an edge block preserves its terminal endpoint. -/
@[simp] theorem finish_reverse {n : ℕ} (γ : EdgeChain n) :
    γ.reverse.finish = γ.finish := by
  simp only [finish, start_reverse, edge_reverse]
  change γ.start + ∑ i, γ.edge (Fin.revPerm i) = γ.start + ∑ i, γ.edge i
  rw [Equiv.sum_comp Fin.revPerm]

/-- Endpoint-preserving block reversal changes the determinant integral by
reflection across the endpoint chord. -/
theorem lineIntegral_reverse {n : ℕ} (γ : EdgeChain n) :
    γ.reverse.lineIntegral = PlanarArea.det2 γ.start γ.finish - γ.lineIntegral := by
  have hrev :
      (∑ j : Fin n, ∑ i ∈ Finset.Iio j,
          PlanarArea.det2 (γ.edge (Fin.rev i)) (γ.edge (Fin.rev j))) =
        ∑ j : Fin n, ∑ i ∈ Finset.Ioi j,
          PlanarArea.det2 (γ.edge i) (γ.edge j) := by
    calc
      (∑ j : Fin n, ∑ i ∈ Finset.Iio j,
          PlanarArea.det2 (γ.edge (Fin.rev i)) (γ.edge (Fin.rev j))) =
          ∑ j : Fin n, ∑ i ∈ Finset.Ioi (Fin.rev j),
            PlanarArea.det2 (γ.edge i) (γ.edge (Fin.rev j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_equiv Fin.revPerm
        · intro i
          simp
        · intro i hi
          simp
      _ = ∑ j : Fin n, ∑ i ∈ Finset.Ioi j,
            PlanarArea.det2 (γ.edge i) (γ.edge j) := by
        simpa only [Fin.revPerm_apply] using
          (Equiv.sum_comp Fin.revPerm
            (fun j : Fin n => ∑ i ∈ Finset.Ioi j,
              PlanarArea.det2 (γ.edge i) (γ.edge j)))
  have hneg :
      (∑ j : Fin n, ∑ i ∈ Finset.Ioi j,
          PlanarArea.det2 (γ.edge i) (γ.edge j)) =
        -∑ j : Fin n, ∑ i ∈ Finset.Iio j,
          PlanarArea.det2 (γ.edge i) (γ.edge j) := by
    have hIoi (j : Fin n) :
        Finset.Ioi j = Finset.univ.filter (fun i : Fin n => j < i) := by
      ext
      simp
    have hIio (i : Fin n) :
        Finset.Iio i = Finset.univ.filter (fun j : Fin n => j < i) := by
      ext
      simp
    calc
      (∑ j : Fin n, ∑ i ∈ Finset.Ioi j,
          PlanarArea.det2 (γ.edge i) (γ.edge j)) =
          ∑ i : Fin n, ∑ j ∈ Finset.Iio i,
            PlanarArea.det2 (γ.edge i) (γ.edge j) := by
        simp_rw [hIoi, hIio, Finset.sum_filter]
        rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ j ∈ Finset.Iio i,
            -PlanarArea.det2 (γ.edge j) (γ.edge i) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        simp only [PlanarArea.det2]
        ring
      _ = -∑ j : Fin n, ∑ i ∈ Finset.Iio j,
            PlanarArea.det2 (γ.edge i) (γ.edge j) := by
        simp only [Finset.sum_neg_distrib]
  simp only [lineIntegral, finish_reverse, start_reverse, edge_reverse]
  rw [hrev, hneg]
  ring

end EdgeChain

/-! ## Genuine simple positive polygonal cycles -/

/-- The closed region bounded by a polygonal cycle: its edge boundary together
with those complementary connected components which are bounded.  For a
genuine Jordan polygon this is exactly the bounded Jordan domain plus its
boundary; the definition does not smuggle area into the notion of simplicity. -/
def enclosedRegion {n : ℕ} (F : Polygon E n) : Set E :=
  F.boundary ℝ ∪
    {x | x ∈ (F.boundary ℝ)ᶜ ∧
      Bornology.IsBounded (connectedComponentIn (F.boundary ℝ)ᶜ x)}

/-- A nondegenerate simple, positively oriented polygonal-cycle
representation.  It permits collinear consecutive vertices and repeated edge
directions.  Zero edges have already been contracted: all listed vertices are
distinct.  Distinct closed edges meet exactly in their common listed
endpoints, which is the concrete finite Jordan-simplicity condition. -/
def IsSimplePositiveCycle {n : ℕ} (F : Polygon E n) : Prop :=
  3 ≤ n ∧
    Function.Injective F.vertices ∧
    F.HasNondegenerateEdges ∧
    (∀ i j : Fin n, i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j = edgeEndpoints F i ∩ edgeEndpoints F j) ∧
    0 < signedArea F

/-- Ordinary Lebesgue area of the region bounded by a genuine polygonal
cycle. -/
def polygonArea {n : ℕ} (F : Polygon E n) : ℝ :=
  (volume (enclosedRegion F)).toReal

/-- Ordinary area of the convex hull of a polygon's listed vertices. -/
def hullArea {n : ℕ} (F : Polygon E n) : ℝ :=
  (volume (convexHull ℝ (Set.range F.vertices))).toReal

/-- A finite polygon's convex hull is already generated by the extreme points
of that hull.  This reduces the virtual-hull construction to ordering finitely
many extreme listed vertices; it does not provide that cyclic order. -/
private theorem convexHull_eq_convexHull_extremePoints_range {n : ℕ}
    (F : Polygon E n) :
    convexHull ℝ (Set.range F.vertices) =
      convexHull ℝ (extremePoints ℝ
        (convexHull ℝ (Set.range F.vertices))) := by
  let C : Set E := convexHull ℝ (Set.range F.vertices)
  have hCcompact : IsCompact C :=
    (Set.finite_range F.vertices).isCompact_convexHull ℝ
  have hCconvex : Convex ℝ C := convex_convexHull ℝ _
  have hextfinite : (extremePoints ℝ C).Finite :=
    (Set.finite_range F.vertices).subset extremePoints_convexHull_subset
  have hkm : closure (convexHull ℝ (extremePoints ℝ C)) = C :=
    closure_convexHull_extremePoints hCcompact hCconvex
  have hclosed : IsClosed (convexHull ℝ (extremePoints ℝ C)) :=
    hextfinite.isClosed_convexHull ℝ
  rw [hclosed.closure_eq] at hkm
  exact hkm.symm

/-- Ordinary area of the convex hull traced by a permuted closed edge walk.
For a cyclic angular sort, this hull is the convex sorted companion. -/
def ClosedWalk.companionArea {n : ℕ} (Q : ClosedWalk n)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  hullArea (Q.sortedCompanion σ).toPolygon

/-! ## Statement-first headline infrastructure -/

/-- The closed triangle selected by three indices of a polygonal cycle. -/
def triangleFace {n : ℕ} (F : Polygon E n) (t : Fin n × Fin n × Fin n) : Set E :=
  convexHull ℝ ({F t.1, F t.2.1, F t.2.2} : Set E)

/-- The oriented double area of an indexed triangle face. -/
def triangleFaceDet {n : ℕ} (F : Polygon E n) (t : Fin n × Fin n × Fin n) : ℝ :=
  PlanarArea.det2 (F t.2.1 - F t.1) (F t.2.2 - F t.1)

/-- A positive triangular area certificate for the bounded region of a
polygonal cycle. Faces use listed vertices, cover the literal
`enclosedRegion`, overlap only on area-zero sets, are counterclockwise
(degenerate faces are allowed), and their oriented determinant areas telescope
to the cycle's shoelace area.

This is deliberately not a full simplicial-complex triangulation structure:
it asserts no `n - 2` face count, distinct vertices within every face, or
face-incidence/common-face law. Only the exact measure and shoelace certificate
consumed downstream is part of its formal scope. -/
structure PositiveTriangulation {n : ℕ} (F : Polygon E n) where
  /-- Number of triangle faces in the certificate. -/
  faceCount : ℕ
  /-- The three polygon-vertex indices of each triangle face. -/
  face : Fin faceCount → Fin n × Fin n × Fin n
  /-- Every face is counterclockwise or degenerate. -/
  faceDet_nonneg : ∀ k, 0 ≤ triangleFaceDet F (face k)
  /-- The triangle faces cover exactly the closed bounded polygonal region. -/
  cover : enclosedRegion F = ⋃ k, triangleFace F (face k)
  /-- Distinct closed faces overlap only in a Lebesgue-null set. -/
  aeDisjoint : Pairwise (fun i j => MeasureTheory.AEDisjoint volume
    (triangleFace F (face i)) (triangleFace F (face j)))
  /-- The triangle determinant sum is exactly the polygon shoelace sum. -/
  signedArea_eq_sum :
    signedArea F = ∑ k, triangleFaceDet F (face k) / 2

/-- Delete one listed polygon vertex.  `Fin.succAbove` is the explicit
order-preserving equivalence from the remaining linear indices to all old
indices except `i`; cyclic closure then joins the old predecessor of `i`
directly to its old successor. -/
def eraseVertex {n : ℕ} (F : Polygon E (n + 1)) (i : Fin (n + 1)) : Polygon E n :=
  ⟨fun j => F (i.succAbove j)⟩

@[simp] theorem eraseVertex_apply {n : ℕ} (F : Polygon E (n + 1))
    (i : Fin (n + 1)) (j : Fin n) :
    eraseVertex F i j = F (i.succAbove j) := rfl

/-- The predecessor, selected vertex, and successor in the original cyclic
order, oriented as the candidate ear triangle. -/
def earTriple {n : ℕ} (i : Fin n) : Fin n × Fin n × Fin n :=
  ((finRotate n).symm i, i, finRotate n i)

/-- The exact data supplied by one positive ear-removal step.  This is an
area-induction certificate only: it makes no assertion about a global
triangulation complex, incidence structure, or a prescribed ear count. -/
structure PositiveEarRemoval {n : ℕ} (F : Polygon E (n + 1)) where
  /-- The old vertex removed from the cyclic list. -/
  ear : Fin (n + 1)
  /-- Removing the ear leaves a genuine simple positive cycle. -/
  remaining_isSimplePositiveCycle : IsSimplePositiveCycle (eraseVertex F ear)
  /-- The predecessor-ear-successor triangle is CCW or degenerate. -/
  earDet_nonneg : 0 ≤ triangleFaceDet F (earTriple ear)
  /-- The old closed region is literally the union of the new region and ear. -/
  cover : enclosedRegion F =
    enclosedRegion (eraseVertex F ear) ∪ triangleFace F (earTriple ear)
  /-- The remaining closed region and closed ear overlap only in area zero. -/
  aeDisjoint : MeasureTheory.AEDisjoint volume
    (enclosedRegion (eraseVertex F ear)) (triangleFace F (earTriple ear))
  /-- Removing the ear splits the shoelace sum by its oriented half-area. -/
  signedArea_eq : signedArea F =
    signedArea (eraseVertex F ear) + triangleFaceDet F (earTriple ear) / 2

/-- Shoelace signed area of a three-vertex cycle as a single determinant. -/
private theorem signedArea_three (F : Polygon E 3) :
    signedArea F = PlanarArea.det2 (F 1 - F 0) (F 2 - F 0) / 2 := by
  simp only [signedArea, Fin.sum_univ_three]
  rw [show finRotate 3 (0 : Fin 3) = 1 by decide,
    show finRotate 3 (1 : Fin 3) = 2 by decide,
    show finRotate 3 (2 : Fin 3) = 0 by decide]
  simp only [PlanarArea.det2, PiLp.sub_apply]
  ring

/-- The bounded region of a genuine positive three-vertex cycle is exactly
its one indexed closed triangle.

No Jordan-curve input is used: the boundary of a nondegenerate positive
triangle is the frontier of its convex compact hull, computed through the
barycentric coordinates of the affine basis formed by its three vertices,
and the two complementary pieces are classified directly (interior: convex
and bounded; exterior: contains an unbounded half-plane by Hahn-Banach
point/closed separation). -/
theorem enclosedRegion_eq_triangleFace_of_three (F : Polygon E 3)
    (hF : IsSimplePositiveCycle F) :
    enclosedRegion F = triangleFace F (0, 1, 2) := by
  classical
  have hpos : 0 < signedArea F := hF.2.2.2.2
  have hdet : 0 < PlanarArea.det2 (F 1 - F 0) (F 2 - F 0) := by
    rw [signedArea_three] at hpos
    linarith
  -- Affine independence of the three vertices from the positive determinant.
  have hnotcol : ¬Collinear ℝ ({F 0, F 1, F 2} : Set E) := by
    intro hcol
    rcases (collinear_iff_of_mem
      (by simp : (F 0 : E) ∈ ({F 0, F 1, F 2} : Set E))).mp hcol with ⟨v, hv⟩
    obtain ⟨a, ha⟩ := hv (F 1) (by simp)
    obtain ⟨c, hc⟩ := hv (F 2) (by simp)
    have ha' : F 1 - F 0 = a • v := by rw [ha]; simp [vadd_eq_add]
    have hc' : F 2 - F 0 = c • v := by rw [hc]; simp [vadd_eq_add]
    rw [ha', hc'] at hdet
    have hz : PlanarArea.det2 (a • v) (c • v) = 0 := by
      simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hz] at hdet
    exact lt_irrefl 0 hdet
  have hvert : F.vertices = ![F 0, F 1, F 2] := List.ofFn_inj.mp rfl
  have hAI : AffineIndependent ℝ F.vertices := by
    rw [hvert]
    exact affineIndependent_iff_not_collinear_set.mpr hnotcol
  have htot : affineSpan ℝ (Set.range F.vertices) = ⊤ :=
    hAI.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by
      simp [finrank_euclideanSpace])
  let b : AffineBasis (Fin 3) ℝ E := ⟨F.vertices, hAI, htot⟩
  set K : Set E := convexHull ℝ (Set.range F.vertices) with hKdef
  have hKconvex : Convex ℝ K := convex_convexHull ℝ _
  have hKcompact : IsCompact K := (Set.finite_range F.vertices).isCompact_convexHull ℝ
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hrangeb : Set.range ⇑b = Set.range F.vertices := rfl
  have hKcoord : K = {x : E | ∀ i, 0 ≤ b.coord i x} := by
    rw [hKdef, ← hrangeb, b.convexHull_eq_nonneg_coord]
  have hInt : interior K = {x : E | ∀ i, 0 < b.coord i x} := by
    rw [hKdef, ← hrangeb, b.interior_convexHull]
  -- Vertices are in the hull.
  have hvK (i : Fin 3) : F i ∈ K := subset_convexHull ℝ _ ⟨i, rfl⟩
  -- Barycentric representation of an arbitrary point.
  have hcoordsum (x : E) : b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := by
    have h := b.sum_coord_apply_eq_one x
    rwa [Fin.sum_univ_three] at h
  have hxrepr (x : E) :
      x = b.coord 0 x • F 0 + b.coord 1 x • F 1 + b.coord 2 x • F 2 := by
    have hxsum : ∑ l, b.coord l x = 1 := b.sum_coord_apply_eq_one x
    have hxcomb := b.affineCombination_coord_eq_self x
    rw [Finset.univ.affineCombination_eq_linear_combination ⇑b _ hxsum,
      Fin.sum_univ_three] at hxcomb
    exact hxcomb.symm
  -- A closed edge kills the opposite barycentric coordinate.
  have hcoord_seg (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) :
      ∀ x ∈ segment ℝ (F j) (F k), b.coord i x = 0 := by
    rintro x ⟨s, t, _, _, hst, rfl⟩
    have h1 : b.coord i (F j) = 0 := b.coord_apply_ne hij
    have h2 : b.coord i (F k) = 0 := b.coord_apply_ne hik
    rw [Convex.combo_affine_apply (f := b.coord i) hst, h1, h2]
    simp
  -- Each closed edge lies inside the hull but misses the open interior.
  have hseg_subset (j k : Fin 3) : segment ℝ (F j) (F k) ⊆ K :=
    hKconvex.segment_subset (hvK j) (hvK k)
  have hseg_not_int (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) :
      ∀ x ∈ segment ℝ (F j) (F k), x ∉ interior K := by
    intro x hx hxint
    rw [hInt] at hxint
    have hlt := hxint i
    rw [hcoord_seg i j k hij hik x hx] at hlt
    exact lt_irrefl 0 hlt
  -- A hull point with a vanishing coordinate lies on the opposite edge.
  have hK_nonneg (x : E) (hx : x ∈ K) : ∀ i, 0 ≤ b.coord i x := by
    rw [hKcoord] at hx
    exact hx
  have hmem_seg12 (x : E) (hx : x ∈ K) (h0 : b.coord 0 x = 0) :
      x ∈ segment ℝ (F 1) (F 2) := by
    refine ⟨b.coord 1 x, b.coord 2 x, hK_nonneg x hx 1, hK_nonneg x hx 2, ?_, ?_⟩
    · have h := hcoordsum x
      rw [h0] at h
      linarith
    · have hx' := hxrepr x
      rw [h0, zero_smul, zero_add] at hx'
      exact hx'.symm
  have hmem_seg20 (x : E) (hx : x ∈ K) (h1 : b.coord 1 x = 0) :
      x ∈ segment ℝ (F 2) (F 0) := by
    refine ⟨b.coord 2 x, b.coord 0 x, hK_nonneg x hx 2, hK_nonneg x hx 0, ?_, ?_⟩
    · have h := hcoordsum x
      rw [h1] at h
      linarith
    · have hx' := hxrepr x
      rw [h1, zero_smul, add_zero] at hx'
      exact (add_comm _ _).trans hx'.symm
  have hmem_seg01 (x : E) (hx : x ∈ K) (h2 : b.coord 2 x = 0) :
      x ∈ segment ℝ (F 0) (F 1) := by
    refine ⟨b.coord 0 x, b.coord 1 x, hK_nonneg x hx 0, hK_nonneg x hx 1, ?_, ?_⟩
    · have h := hcoordsum x
      rw [h2] at h
      linarith
    · have hx' := hxrepr x
      rw [h2, zero_smul, add_zero] at hx'
      exact hx'.symm
  -- The three closed edges of the polygon, as segments.
  have hedge0 : F.edgeSet ℝ (0 : Fin 3) = segment ℝ (F 0) (F 1) := by
    simp only [Polygon.edgeSet]
    rw [show finRotate 3 (0 : Fin 3) = 1 by decide, affineSegment_eq_segment]
  have hedge1 : F.edgeSet ℝ (1 : Fin 3) = segment ℝ (F 1) (F 2) := by
    simp only [Polygon.edgeSet]
    rw [show finRotate 3 (1 : Fin 3) = 2 by decide, affineSegment_eq_segment]
  have hedge2 : F.edgeSet ℝ (2 : Fin 3) = segment ℝ (F 2) (F 0) := by
    simp only [Polygon.edgeSet]
    rw [show finRotate 3 (2 : Fin 3) = 0 by decide, affineSegment_eq_segment]
  -- The polygon boundary is the frontier of the hull.
  have hboundary : F.boundary ℝ = K \ interior K := by
    apply Set.Subset.antisymm
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      fin_cases i
      · have hxi' : x ∈ F.edgeSet ℝ (0 : Fin 3) := hxi
        rw [hedge0] at hxi'
        exact ⟨hseg_subset 0 1 hxi',
          hseg_not_int 2 0 1 (by decide) (by decide) x hxi'⟩
      · have hxi' : x ∈ F.edgeSet ℝ (1 : Fin 3) := hxi
        rw [hedge1] at hxi'
        exact ⟨hseg_subset 1 2 hxi',
          hseg_not_int 0 1 2 (by decide) (by decide) x hxi'⟩
      · have hxi' : x ∈ F.edgeSet ℝ (2 : Fin 3) := hxi
        rw [hedge2] at hxi'
        exact ⟨hseg_subset 2 0 hxi',
          hseg_not_int 1 2 0 (by decide) (by decide) x hxi'⟩
    · rintro x ⟨hxK, hxNotInt⟩
      obtain ⟨i, hi⟩ : ∃ i, b.coord i x = 0 := by
        by_contra h
        push Not at h
        apply hxNotInt
        rw [hInt]
        intro l
        exact lt_of_le_of_ne (hK_nonneg x hxK l) (Ne.symm (h l))
      fin_cases i
      · exact Set.mem_iUnion.mpr ⟨1, by
          rw [hedge1]; exact hmem_seg12 x hxK hi⟩
      · exact Set.mem_iUnion.mpr ⟨2, by
          rw [hedge2]; exact hmem_seg20 x hxK hi⟩
      · exact Set.mem_iUnion.mpr ⟨0, by
          rw [hedge0]; exact hmem_seg01 x hxK hi⟩
  have hbdK : F.boundary ℝ ⊆ K := by
    rw [hboundary]
    exact Set.sdiff_subset
  have hcompl : (F.boundary ℝ)ᶜ = interior K ∪ Kᶜ := by
    rw [hboundary, Set.sdiff_eq, Set.compl_inter, compl_compl]
    exact Set.union_comm _ _
  -- Interior points have a bounded complementary component.
  have hIntBounded : ∀ x ∈ interior K,
      Bornology.IsBounded (connectedComponentIn (F.boundary ℝ)ᶜ x) := by
    intro x hx
    have hxV : x ∈ (F.boundary ℝ)ᶜ := by
      rw [hcompl]
      exact Or.inl hx
    have hdisj : Disjoint (interior K) Kᶜ :=
      Set.disjoint_left.mpr fun a ha hc => hc (interior_subset ha)
    have hcover : connectedComponentIn (F.boundary ℝ)ᶜ x ⊆ interior K ∪ Kᶜ := by
      rw [← hcompl]
      exact connectedComponentIn_subset _ _
    rcases isPreconnected_connectedComponentIn.subset_or_subset isOpen_interior
        hKclosed.isOpen_compl hdisj hcover with hsub | hsub
    · exact hKcompact.isBounded.subset (hsub.trans interior_subset)
    · exact absurd (interior_subset hx) (hsub (mem_connectedComponentIn hxV))
  -- Points outside the hull have an unbounded complementary component.
  have hOutUnbounded : ∀ x : E, x ∉ K →
      ¬Bornology.IsBounded (connectedComponentIn (F.boundary ℝ)ᶜ x) := by
    intro x hx hbdd
    obtain ⟨g, u, hgx, hsep⟩ :=
      geometric_hahn_banach_point_closed hKconvex hKclosed hx
    have hgF0 : u < g (F 0) := hsep (F 0) (hvK 0)
    have hgd : g (x - F 0) < 0 := by
      rw [map_sub]
      linarith
    have hdne : x - F 0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hgd
      exact lt_irrefl 0 hgd
    have hdnorm : 0 < ‖x - F 0‖ := norm_pos_iff.mpr hdne
    have hHconv : Convex ℝ {y : E | g y < u} :=
      convex_halfSpace_lt ⟨map_add g, map_smul g⟩ u
    have hHsubV : {y : E | g y < u} ⊆ (F.boundary ℝ)ᶜ := by
      intro y hy hyB
      have hyK : y ∈ K := hbdK hyB
      simp only [Set.mem_ofPred_eq] at hy
      exact absurd (hsep y hyK) (not_lt.mpr hy.le)
    have hHmem : x ∈ {y : E | g y < u} := hgx
    have hHsub : {y : E | g y < u} ⊆ connectedComponentIn (F.boundary ℝ)ᶜ x :=
      hHconv.isPreconnected.subset_connectedComponentIn hHmem hHsubV
    obtain ⟨C, hC⟩ := hbdd.exists_norm_le
    have hray : ∀ s : ℝ, 0 ≤ s → x + s • (x - F 0) ∈ {y : E | g y < u} := by
      intro s hs
      have hmap : g (x + s • (x - F 0)) = g x + s * g (x - F 0) := by
        rw [map_add, map_smul, smul_eq_mul]
      simp only [Set.mem_ofPred_eq, hmap]
      have hns : s * g (x - F 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hs hgd.le
      linarith
    have hxnorm : ‖x‖ ≤ C := hC x (hHsub hHmem)
    set s : ℝ := (C + ‖x‖ + 1) / ‖x - F 0‖ with hs_def
    have hs : 0 ≤ s := by
      apply div_nonneg _ hdnorm.le
      have hnx := norm_nonneg x
      linarith
    have hynorm : ‖x + s • (x - F 0)‖ ≤ C := hC _ (hHsub (hray s hs))
    have h1 : ‖s • (x - F 0)‖ = s * ‖x - F 0‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs]
    have hlow : s * ‖x - F 0‖ - ‖x‖ ≤ ‖x + s • (x - F 0)‖ := by
      have htri := norm_sub_le (x + s • (x - F 0)) x
      rw [add_sub_cancel_left, h1] at htri
      linarith
    have hmul : s * ‖x - F 0‖ = C + ‖x‖ + 1 :=
      div_mul_cancel₀ _ (ne_of_gt hdnorm)
    rw [hmul] at hlow
    linarith
  -- The indexed triangle face is the hull.
  have hrange : Set.range F.vertices = {F 0, F 1, F 2} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hface : triangleFace F (0, 1, 2) = K := by
    rw [hKdef, hrange]
    rfl
  rw [hface]
  ext x
  simp only [enclosedRegion, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff]
  constructor
  · rintro (hxB | ⟨_, hxbdd⟩)
    · exact hbdK hxB
    · by_contra hxK
      exact hOutUnbounded x hxK hxbdd
  · intro hxK
    by_cases hxInt : x ∈ interior K
    · right
      refine ⟨?_, hIntBounded x hxInt⟩
      rw [hboundary]
      exact fun hmem => hmem.2 hxInt
    · left
      rw [hboundary]
      exact ⟨hxK, hxInt⟩

/-- Every genuine simple positive cycle with at least four vertices admits
one positive ear-removal step using the explicit `Fin.succAbove` deletion. -/
theorem exists_positiveEarRemoval {n : ℕ} (F : Polygon E (n + 1))
    (hcard : 4 ≤ n + 1) (hF : IsSimplePositiveCycle F) :
    Nonempty (PositiveEarRemoval F) := by
  /- Statement-first induction-step placeholder: this is the missing
  polygonal two-ears/Jordan-splitting theorem, including collinear-ear
  degeneracies and the literal region decomposition. -/
  sorry

/-- Base triangulation of a genuine positive triangle: one face. -/
private def baseTriangulation (F : Polygon E 3) (hF : IsSimplePositiveCycle F) :
    PositiveTriangulation F where
  faceCount := 1
  face := fun _ => ((0 : Fin 3), (1 : Fin 3), (2 : Fin 3))
  faceDet_nonneg := by
    intro k
    have hpos : 0 < signedArea F := hF.2.2.2.2
    rw [signedArea_three] at hpos
    change 0 ≤ PlanarArea.det2 (F 1 - F 0) (F 2 - F 0)
    linarith
  cover := by
    rw [enclosedRegion_eq_triangleFace_of_three F hF]
    ext x
    simp [Set.mem_iUnion]
  aeDisjoint := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  signedArea_eq_sum := by
    rw [Fin.sum_univ_one, signedArea_three]
    rfl

/-- One positive ear-removal step extends a triangulation certificate of the
remaining polygon to one of the original polygon. -/
private def stepTriangulation {m : ℕ} (F : Polygon E (m + 1))
    (R : PositiveEarRemoval F)
    (T' : PositiveTriangulation (eraseVertex F R.ear)) :
    PositiveTriangulation F where
  faceCount := T'.faceCount + 1
  face := Fin.cons (earTriple R.ear)
    (fun k => (R.ear.succAbove (T'.face k).1, R.ear.succAbove (T'.face k).2.1,
      R.ear.succAbove (T'.face k).2.2))
  faceDet_nonneg := by
    intro k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · simpa only [Fin.cons_zero] using R.earDet_nonneg
    · simp only [Fin.cons_succ]
      exact T'.faceDet_nonneg k'
  cover := by
    have hface : ∀ k : Fin T'.faceCount,
        triangleFace F (R.ear.succAbove (T'.face k).1,
          R.ear.succAbove (T'.face k).2.1, R.ear.succAbove (T'.face k).2.2) =
          triangleFace (eraseVertex F R.ear) (T'.face k) := fun _ => rfl
    rw [R.cover, T'.cover]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ,
      Fin.cons_zero, Fin.cons_succ, hface]
    tauto
  aeDisjoint := by
    have hsubset : ∀ k : Fin T'.faceCount,
        triangleFace (eraseVertex F R.ear) (T'.face k) ⊆
          enclosedRegion (eraseVertex F R.ear) := by
      intro k
      rw [T'.cover]
      exact Set.subset_iUnion
        (fun k => triangleFace (eraseVertex F R.ear) (T'.face k)) k
    intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact absurd rfl hij
    · simp only [Fin.cons_zero, Fin.cons_succ]
      exact R.aeDisjoint.symm.mono (subset_refl _) (hsubset j')
    · simp only [Fin.cons_zero, Fin.cons_succ]
      exact R.aeDisjoint.mono (hsubset i') (subset_refl _)
    · simp only [Fin.cons_succ]
      exact T'.aeDisjoint (fun h => hij (congrArg Fin.succ h))
  signedArea_eq_sum := by
    have hdet : ∀ k : Fin T'.faceCount,
        triangleFaceDet F (R.ear.succAbove (T'.face k).1,
          R.ear.succAbove (T'.face k).2.1, R.ear.succAbove (T'.face k).2.2) =
          triangleFaceDet (eraseVertex F R.ear) (T'.face k) := fun _ => rfl
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hdet]
    rw [← T'.signedArea_eq_sum, R.signedArea_eq]
    ring

/-- Every genuine simple positive polygonal cycle admits a positive
triangulation certificate.

The base case is the proved triangle Jordan identification above; the
induction step consumes one positive ear removal per vertex and therefore
still depends transitively on the sorried `exists_positiveEarRemoval`. -/
theorem exists_positiveTriangulation {n : ℕ} (F : Polygon E n)
    (hF : IsSimplePositiveCycle F) : Nonempty (PositiveTriangulation F) := by
  induction n with
  | zero => exact absurd hF.1 (by omega)
  | succ m ih =>
    by_cases hcard : 4 ≤ m + 1
    · obtain ⟨R⟩ := exists_positiveEarRemoval F hcard hF
      obtain ⟨T'⟩ := ih (eraseVertex F R.ear) R.remaining_isSimplePositiveCycle
      exact ⟨stepTriangulation F R T'⟩
    · have hm : m = 2 := by
        have h3 := hF.1
        omega
      subst hm
      exact ⟨baseTriangulation F hF⟩

/-- Shoelace signed area agrees with ordinary Lebesgue area for a genuine
simple positively oriented polygonal cycle. -/
theorem signedArea_eq_polygonArea {n : ℕ} (F : Polygon E n)
    (hF : IsSimplePositiveCycle F) :
    signedArea F = polygonArea F := by
  let T : PositiveTriangulation F := (exists_positiveTriangulation F hF).some
  have hface (k : Fin T.faceCount) :
      (volume (triangleFace F (T.face k))).toReal =
        triangleFaceDet F (T.face k) / 2 := by
    rw [triangleFace, PlanarArea.volume_convexHull_triangle_toReal]
    change |triangleFaceDet F (T.face k)| / 2 = triangleFaceDet F (T.face k) / 2
    rw [abs_of_nonneg (T.faceDet_nonneg k)]
  have hmeasure :
      volume (enclosedRegion F) =
        ∑ k : Fin T.faceCount, volume (triangleFace F (T.face k)) := by
    calc
      volume (enclosedRegion F) =
          volume (⋃ k : Fin T.faceCount, triangleFace F (T.face k)) :=
        congrArg volume T.cover
      _ = ∑' k : Fin T.faceCount, volume (triangleFace F (T.face k)) := by
        apply measure_iUnion₀ T.aeDisjoint
        intro k
        exact ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet.nullMeasurableSet
      _ = ∑ k : Fin T.faceCount, volume (triangleFace F (T.face k)) := by
        simpa using
          (tsum_fintype (f := fun k : Fin T.faceCount =>
            volume (triangleFace F (T.face k))))
  calc
    signedArea F = ∑ k : Fin T.faceCount, triangleFaceDet F (T.face k) / 2 :=
      T.signedArea_eq_sum
    _ = ∑ k : Fin T.faceCount, (volume (triangleFace F (T.face k))).toReal := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (hface k).symm
    _ = (∑ k : Fin T.faceCount, volume (triangleFace F (T.face k))).toReal := by
      rw [ENNReal.toReal_sum]
      intro k hk
      simpa only [triangleFace] using
        PlanarArea.volume_convexHull_triangle_ne_top
          (F (T.face k).1) (F (T.face k).2.1) (F (T.face k).2.2)
    _ = (volume (enclosedRegion F)).toReal := congrArg ENNReal.toReal hmeasure.symm
    _ = polygonArea F := rfl

/-- Every finite closed edge walk admits a cyclic counterclockwise angular
sorting permutation.  Same-ray ties are unrestricted and zero edges may occur
anywhere because the predicate ignores them. -/
theorem exists_isCyclicCCWEdgeSort {n : ℕ} (Q : ClosedWalk n) :
    ∃ σ : Equiv.Perm (Fin n), Q.IsCyclicCCWEdgeSort σ := by
  have hpolar_total (u v : E) : polarLE u v ∨ polarLE v u := by
    unfold polarLE
    have hanti : PlanarArea.det2 v u = -PlanarArea.det2 u v := by
      simp only [PlanarArea.det2]
      ring
    by_cases hu : inUpperHalf u <;> by_cases hv : inUpperHalf v
    · rcases le_total 0 (PlanarArea.det2 u v) with h | h
      · exact Or.inl (Or.inr ⟨⟨fun _ => hv, fun _ => hu⟩, h⟩)
      · exact Or.inr (Or.inr ⟨⟨fun _ => hu, fun _ => hv⟩, by rw [hanti]; linarith⟩)
    · exact Or.inl (Or.inl ⟨hu, hv⟩)
    · exact Or.inr (Or.inl ⟨hv, hu⟩)
    · rcases le_total 0 (PlanarArea.det2 u v) with h | h
      · exact Or.inl (Or.inr
          ⟨⟨fun huv => False.elim (hu huv), fun hvu => False.elim (hv hvu)⟩, h⟩)
      · exact Or.inr (Or.inr
          ⟨⟨fun hvu => False.elim (hv hvu), fun huv => False.elim (hu huv)⟩,
            by rw [hanti]; linarith⟩)
  have hpolar_trans (u v w : E) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0)
      (huv : polarLE u v) (hvw : polarLE v w) : polarLE u w := by
    have upper_y_nonneg {x : E} (hx : inUpperHalf x) : 0 ≤ x 1 := by
      rcases hx with hx | ⟨hx, -⟩ <;> linarith
    have lower_y_nonpos {x : E} (hx : ¬inUpperHalf x) : x 1 ≤ 0 := by
      by_contra h
      exact hx (Or.inl (lt_of_not_ge h))
    have upper_x_nonneg_of_y_eq_zero {x : E} (hx : inUpperHalf x)
        (hy : x 1 = 0) : 0 ≤ x 0 := by
      rcases hx with hx | ⟨-, hx⟩
      · linarith
      · exact hx
    have lower_x_neg_of_y_eq_zero {x : E} (hx : ¬inUpperHalf x)
        (hy : x 1 = 0) : x 0 < 0 := by
      exact lt_of_not_ge (fun h => hx (Or.inr ⟨hy, h⟩))
    have coord_zero {x : E} (hx0 : x 0 = 0) (hx1 : x 1 = 0) : x = 0 := by
      ext i
      fin_cases i <;> simp [hx0, hx1]
    have det_trans_same (huvHalf : inUpperHalf u ↔ inUpperHalf v)
        (hvwHalf : inUpperHalf v ↔ inUpperHalf w)
        (hdetuv : 0 ≤ PlanarArea.det2 u v)
        (hdetvw : 0 ≤ PlanarArea.det2 v w) :
        0 ≤ PlanarArea.det2 u w := by
      have hid : v 1 * PlanarArea.det2 u w =
          w 1 * PlanarArea.det2 u v + u 1 * PlanarArea.det2 v w := by
        simp only [PlanarArea.det2]
        ring
      rcases lt_trichotomy (v 1) 0 with hvneg | hvzero | hvpos
      · have hvHalf : ¬inUpperHalf v := by
          intro hvHalf
          exact (not_lt_of_ge (upper_y_nonneg hvHalf)) hvneg
        have huHalf : ¬inUpperHalf u := fun h => hvHalf (huvHalf.mp h)
        have hwHalf : ¬inUpperHalf w := fun h => hvHalf (hvwHalf.mpr h)
        have huy := lower_y_nonpos huHalf
        have hwy := lower_y_nonpos hwHalf
        have h1 : w 1 * PlanarArea.det2 u v ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hwy hdetuv
        have h2 : u 1 * PlanarArea.det2 v w ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg huy hdetvw
        nlinarith
      · by_cases hvHalf : inUpperHalf v
        · have huHalf : inUpperHalf u := huvHalf.mpr hvHalf
          have hwHalf : inUpperHalf w := hvwHalf.mp hvHalf
          have hvxnonneg := upper_x_nonneg_of_y_eq_zero hvHalf hvzero
          have hvxne : v 0 ≠ 0 := by
            intro hvx
            exact hv0 (coord_zero hvx hvzero)
          have hvxpos : 0 < v 0 := lt_of_le_of_ne hvxnonneg (Ne.symm hvxne)
          have huy := upper_y_nonneg huHalf
          have hwy := upper_y_nonneg hwHalf
          have huyzero : u 1 = 0 := by
            simp only [PlanarArea.det2, hvzero, mul_zero] at hdetuv
            nlinarith
          have hux := upper_x_nonneg_of_y_eq_zero huHalf huyzero
          simp only [PlanarArea.det2, huyzero, zero_mul, sub_zero]
          exact mul_nonneg hux hwy
        · have huHalf : ¬inUpperHalf u := fun h => hvHalf (huvHalf.mp h)
          have hwHalf : ¬inUpperHalf w := fun h => hvHalf (hvwHalf.mpr h)
          have hvxneg := lower_x_neg_of_y_eq_zero hvHalf hvzero
          have huy := lower_y_nonpos huHalf
          have hwy := lower_y_nonpos hwHalf
          have huyzero : u 1 = 0 := by
            simp only [PlanarArea.det2, hvzero, mul_zero] at hdetuv
            nlinarith
          have huxle : u 0 ≤ 0 :=
            le_of_lt (lower_x_neg_of_y_eq_zero huHalf huyzero)
          simp only [PlanarArea.det2, huyzero, zero_mul, sub_zero]
          exact mul_nonneg_of_nonpos_of_nonpos huxle hwy
      · have hvHalf : inUpperHalf v := Or.inl hvpos
        have huHalf : inUpperHalf u := huvHalf.mpr hvHalf
        have hwHalf : inUpperHalf w := hvwHalf.mp hvHalf
        have huy := upper_y_nonneg huHalf
        have hwy := upper_y_nonneg hwHalf
        have h1 : 0 ≤ w 1 * PlanarArea.det2 u v := mul_nonneg hwy hdetuv
        have h2 : 0 ≤ u 1 * PlanarArea.det2 v w := mul_nonneg huy hdetvw
        nlinarith
    unfold polarLE at huv hvw ⊢
    rcases huv with ⟨hu, hnv⟩ | ⟨huvHalf, hdetuv⟩
    · rcases hvw with ⟨hv, hnw⟩ | ⟨hvwHalf, hdetvw⟩
      · exact False.elim (hnv hv)
      · exact Or.inl ⟨hu, fun hw => hnv (hvwHalf.mpr hw)⟩
    · rcases hvw with ⟨hv, hnw⟩ | ⟨hvwHalf, hdetvw⟩
      · exact Or.inl ⟨huvHalf.mpr hv, hnw⟩
      · exact Or.inr
          ⟨huvHalf.trans hvwHalf, det_trans_same huvHalf hvwHalf hdetuv hdetvw⟩
  let r : Fin n → Fin n → Prop := fun i j =>
    Q.edge i = 0 ∨ (Q.edge j ≠ 0 ∧ polarLE (Q.edge i) (Q.edge j))
  letI : DecidableRel r := Classical.decRel r
  letI : Std.Total r := ⟨by
    intro i j
    by_cases hi : Q.edge i = 0
    · exact Or.inl (Or.inl hi)
    by_cases hj : Q.edge j = 0
    · exact Or.inr (Or.inl hj)
    rcases hpolar_total (Q.edge i) (Q.edge j) with hij | hji
    · exact Or.inl (Or.inr ⟨hj, hij⟩)
    · exact Or.inr (Or.inr ⟨hi, hji⟩)⟩
  letI : IsTrans (Fin n) r := ⟨by
    intro i j k hij hjk
    rcases hij with hi | ⟨hj, hij⟩
    · exact Or.inl hi
    rcases hjk with hj' | ⟨hk, hjk⟩
    · exact False.elim (hj hj')
    by_cases hi : Q.edge i = 0
    · exact Or.inl hi
    · exact Or.inr ⟨hk, hpolar_trans _ _ _ hi hj hk hij hjk⟩⟩
  let l : List (Fin n) := List.insertionSort r (List.finRange n)
  have hlpair : l.Pairwise r := by
    exact List.pairwise_insertionSort r (List.finRange n)
  have hlperm : l.Perm (List.finRange n) := by
    exact List.perm_insertionSort r (List.finRange n)
  have hlnd : l.Nodup := hlperm.nodup_iff.mpr (List.nodup_finRange n)
  have hlall : ∀ i : Fin n, i ∈ l := by
    intro i
    rw [hlperm.mem_iff]
    exact List.mem_finRange i
  have hllen : l.length = n := by
    exact hlperm.length_eq.trans List.length_finRange
  let e : Fin n ≃ Fin l.length := finCongr hllen.symm
  let τ : Fin l.length ≃ Fin n := hlnd.getEquivOfForallMemList l hlall
  let σ : Equiv.Perm (Fin n) := e.trans τ
  refine ⟨σ, 0, ?_⟩
  rintro ⟨i, j⟩ hij
  have heij : e i < e j := by
    simpa [e] using hij
  have hr : r (σ i) (σ j) := by
    have := hlpair.rel_get_of_lt heij
    simpa [σ, τ] using this
  simp only [pow_zero]
  rcases hr with hi | ⟨hj, hij⟩
  · exact Or.inl hi
  · exact Or.inr (Or.inr hij)

/-- A linearly polar-sorted closed trace has nonnegative oriented fan faces
from its base vertex.  This is the determinant part of the sorted-trace fan
certificate; it includes zero edges and flat boundary subdivisions. -/
private theorem det_vertex_finRotate_nonneg_of_linearPolarSort {n : ℕ}
    (R : ClosedWalk n)
    (hsort : ∀ p : Fin n × Fin n, p.1 < p.2 →
      polarLEIgnoringZero (R.edge p.1) (R.edge p.2)) :
    ∀ j : Fin n,
      0 ≤ PlanarArea.det2 (R.vertex j) (R.vertex (finRotate n j)) := by
  intro j
  rw [R.vertex_finRotate]
  have hdet_add : PlanarArea.det2 (R.vertex j) (R.vertex j + R.edge j) =
      PlanarArea.det2 (R.vertex j) (R.edge j) := by
    change R.vertex j 0 * (R.vertex j 1 + R.edge j 1) -
        R.vertex j 1 * (R.vertex j 0 + R.edge j 0) =
      R.vertex j 0 * R.edge j 1 - R.vertex j 1 * R.edge j 0
    ring
  rw [hdet_add]
  by_cases hj : inUpperHalf (R.edge j)
  · simp only [ClosedWalk.vertex, PlanarArea.det2, WithLp.ofLp_sum,
      Finset.sum_apply]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro i hi
    have hij : i < j := Finset.mem_Iio.mp hi
    have h : polarLEIgnoringZero (R.edge i) (R.edge j) := by
      simpa using hsort (i, j) hij
    unfold polarLEIgnoringZero at h
    rcases h with hi | hj0 | hp
    · simp [hi]
    · simp [hj0]
    · unfold polarLE at hp
      rcases hp with ⟨hiu, hjn⟩ | ⟨hsame, hdet⟩
      · exact False.elim (hjn hj)
      · exact hdet
  · have hdisj1 : Disjoint (Finset.Iio j) ({j} : Finset (Fin n)) := by simp
    have hdisj2 : Disjoint (Finset.Iio j ∪ {j}) (Finset.Ioi j) := by
      rw [Finset.disjoint_left]
      intro i hi hji
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton] at hi
      simp only [Finset.mem_Ioi] at hji
      rcases hi with hij | hij
      · omega
      · subst i
        omega
    have hpartition : (Finset.Iio j ∪ {j}) ∪ Finset.Ioi j = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton,
        Finset.mem_Ioi, Finset.mem_univ, iff_true]
      omega
    have hparts :
        (∑ i ∈ Finset.Iio j, R.edge i) + R.edge j +
            ∑ i ∈ Finset.Ioi j, R.edge i = 0 := by
      have hzero := R.sum_edge_eq_zero
      rw [← hpartition, Finset.sum_union hdisj2, Finset.sum_union hdisj1] at hzero
      simpa [add_assoc] using hzero
    have hv : R.vertex j = -R.edge j - ∑ i ∈ Finset.Ioi j, R.edge i := by
      rw [ClosedWalk.vertex]
      calc
        (∑ i ∈ Finset.Iio j, R.edge i) =
            -(R.edge j + ∑ i ∈ Finset.Ioi j, R.edge i) := by
          rw [eq_neg_iff_add_eq_zero]
          simpa [add_assoc] using hparts
        _ = -R.edge j - ∑ i ∈ Finset.Ioi j, R.edge i := by module
    have hdet_suffix :
        PlanarArea.det2 (R.vertex j) (R.edge j) =
          ∑ i ∈ Finset.Ioi j, PlanarArea.det2 (R.edge j) (R.edge i) := by
      have hv0 : R.vertex j 0 =
          -R.edge j 0 - ∑ i ∈ Finset.Ioi j, R.edge i 0 := by rw [hv]; simp
      have hv1 : R.vertex j 1 =
          -R.edge j 1 - ∑ i ∈ Finset.Ioi j, R.edge i 1 := by rw [hv]; simp
      change R.vertex j 0 * R.edge j 1 - R.vertex j 1 * R.edge j 0 =
        ∑ i ∈ Finset.Ioi j,
          (R.edge j 0 * R.edge i 1 - R.edge j 1 * R.edge i 0)
      rw [hv0, hv1, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hdet_suffix]
    apply Finset.sum_nonneg
    intro i hi
    have hji : j < i := Finset.mem_Ioi.mp hi
    have h : polarLEIgnoringZero (R.edge j) (R.edge i) := by
      simpa using hsort (j, i) hji
    unfold polarLEIgnoringZero at h
    rcases h with hj0 | hi0 | hp
    · simp [hj0, PlanarArea.det2]
    · simp [hi0, PlanarArea.det2]
    · unfold polarLE at hp
      rcases hp with ⟨hju, hin⟩ | ⟨hsame, hdet⟩
      · exact False.elim (hj hju)
      · exact hdet

/-- Merging two atoms whose displayed order has nonnegative determinant cannot
make a closed polar-sorted list's pair-determinant sum larger after the merged
family is sorted again.  Both polar orders ignore zero atoms, so the statement
retains zero, codirected, and antiparallel degeneracies and permits independent
cyclic cuts through the closed-sum hypothesis. -/
private theorem listPairDetSum_sorted_merge_le
    (l r s : List E) (u v : E)
    (hlclose : l.sum = 0)
    (hlsort : l.Pairwise polarLEIgnoringZero)
    (hparts : (u :: v :: r).Perm l)
    (huv : 0 ≤ PlanarArea.det2 u v)
    (hssort : s.Pairwise polarLEIgnoringZero)
    (hmerge : s.Perm ((u + v) :: r)) :
    listPairDetSum s + PlanarArea.det2 u v ≤ listPairDetSum l := by
  /- Direct proof of the audited B88 merge boundary.  A symmetric kernel
  records the determinant selected by the linear polar order.  Closedness
  makes its double sum invariant under shifting the branch cut by `π`; after
  that normalization, merging is a pointwise determinant inequality. -/
  classical
  let K : E → E → ℝ := fun a b =>
    if polarLEIgnoringZero a b then PlanarArea.det2 a b
    else PlanarArea.det2 b a
  let eps : E → ℝ := fun a => if inUpperHalf a then 1 else -1

  have hdetAnti (a b : E) :
      PlanarArea.det2 b a = -PlanarArea.det2 a b := by
    simp only [PlanarArea.det2]
    ring
  have hpolarTotal (a b : E) : polarLE a b ∨ polarLE b a := by
    unfold polarLE
    by_cases ha : inUpperHalf a <;> by_cases hb : inUpperHalf b
    · rcases le_total 0 (PlanarArea.det2 a b) with h | h
      · exact Or.inl (Or.inr ⟨⟨fun _ => hb, fun _ => ha⟩, h⟩)
      · exact Or.inr (Or.inr
          ⟨⟨fun _ => ha, fun _ => hb⟩, by rw [hdetAnti]; linarith⟩)
    · exact Or.inl (Or.inl ⟨ha, hb⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)
    · rcases le_total 0 (PlanarArea.det2 a b) with h | h
      · exact Or.inl (Or.inr
          ⟨⟨fun hab => False.elim (ha hab), fun hba => False.elim (hb hba)⟩, h⟩)
      · exact Or.inr (Or.inr
          ⟨⟨fun hba => False.elim (hb hba), fun hab => False.elim (ha hab)⟩,
            by rw [hdetAnti]; linarith⟩)
  have hRTotal (a b : E) :
      polarLEIgnoringZero a b ∨ polarLEIgnoringZero b a := by
    by_cases ha : a = 0
    · exact Or.inl (Or.inl ha)
    by_cases hb : b = 0
    · exact Or.inr (Or.inl hb)
    rcases hpolarTotal a b with hab | hba
    · exact Or.inl (Or.inr (Or.inr hab))
    · exact Or.inr (Or.inr (Or.inr hba))
  have hmutualDetZero (a b : E)
      (hab : polarLEIgnoringZero a b)
      (hba : polarLEIgnoringZero b a) :
      PlanarArea.det2 a b = 0 := by
    rcases hab with ha0 | hb0 | hab
    · simp [ha0, PlanarArea.det2]
    · simp [hb0, PlanarArea.det2]
    rcases hba with hb0 | ha0 | hba
    · simp [hb0, PlanarArea.det2]
    · simp [ha0, PlanarArea.det2]
    unfold polarLE at hab hba
    rcases hab with ⟨ha, hb⟩ | ⟨hsame, hdet⟩
    · rcases hba with ⟨hb', ha'⟩ | ⟨hsame', hdet'⟩
      · exact (ha' ha).elim
      · exact (hb (hsame'.mpr ha)).elim
    · rcases hba with ⟨hb, ha⟩ | ⟨hsame', hdet'⟩
      · exact (ha (hsame.mpr hb)).elim
      · rw [hdetAnti] at hdet'
        linarith
  have hKsymm (a b : E) : K a b = K b a := by
    dsimp only [K]
    by_cases hab : polarLEIgnoringZero a b
    · rw [if_pos hab]
      by_cases hba : polarLEIgnoringZero b a
      · rw [if_pos hba, hmutualDetZero a b hab hba,
          hmutualDetZero b a hba hab]
      · rw [if_neg hba]
    · have hba := (hRTotal a b).resolve_left hab
      rw [if_neg hab, if_pos hba]
  have hKdiag (a : E) : K a a = 0 := by
    dsimp only [K]
    split <;> simp only [PlanarArea.det2] <;> ring
  have hKrel {a b : E} (hab : polarLEIgnoringZero a b) :
      K a b = PlanarArea.det2 a b := by
    simp only [K, if_pos hab]
  have hRpol {a b : E} (hab : polarLE a b) :
      polarLEIgnoringZero a b :=
    Or.inr (Or.inr hab)

  have hpairDouble (t : List E) (ht : t.Pairwise polarLEIgnoringZero) :
      2 * listPairDetSum t =
        (t.map (fun a => (t.map (K a)).sum)).sum := by
    induction t with
    | nil => simp [listPairDetSum]
    | cons a t ih =>
        simp only [List.pairwise_cons] at ht
        rcases ht with ⟨ha, htt⟩
        have hk : (t.map (K a)).sum =
            (t.map (PlanarArea.det2 a)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro x hx
          exact hKrel (ha x hx)
        have hks : (t.map (fun x => K x a)).sum =
            (t.map (K a)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro x hx
          exact hKsymm x a
        simp only [listPairDetSum, List.map_cons, List.sum_cons, hKdiag,
          zero_add]
        rw [List.sum_map_add, hk, hks, hk, ← ih htt]
        ring

  have upperY {a : E} (ha : inUpperHalf a) : 0 ≤ a 1 := by
    rcases ha with ha | ⟨ha, -⟩ <;> linarith
  have lowerY {a : E} (ha : ¬inUpperHalf a) : a 1 ≤ 0 := by
    by_contra h
    exact ha (Or.inl (lt_of_not_ge h))
  have upperX {a : E} (ha : inUpperHalf a) (hay : a 1 = 0) :
      0 ≤ a 0 := by
    rcases ha with ha | ⟨-, ha⟩ <;> linarith
  have lowerX {a : E} (ha : ¬inUpperHalf a) (hay : a 1 = 0) :
      a 0 < 0 := by
    exact lt_of_not_ge (fun h => ha (Or.inr ⟨hay, h⟩))
  have coordZero {a : E} (ha0 : a 0 = 0) (ha1 : a 1 = 0) : a = 0 := by
    ext i
    fin_cases i <;> simp [ha0, ha1]
  have upperAdd {a b : E} (ha : inUpperHalf a) (hb : inUpperHalf b) :
      inUpperHalf (a + b) := by
    have hay := upperY ha
    have hby := upperY hb
    by_cases hy : (a + b) 1 = 0
    · right
      simp only [PiLp.add_apply] at hy
      have ha0 : a 1 = 0 := by linarith
      have hb0 : b 1 = 0 := by linarith
      refine ⟨by simpa, ?_⟩
      simpa using add_nonneg (upperX ha ha0) (upperX hb hb0)
    · left
      simp only [PiLp.add_apply] at hy ⊢
      exact lt_of_le_of_ne (add_nonneg hay hby) (Ne.symm hy)
  have lowerAdd {a b : E} (ha : ¬inUpperHalf a) (hb : ¬inUpperHalf b)
      (_hab : a + b ≠ 0) : ¬inUpperHalf (a + b) := by
    have hay := lowerY ha
    have hby := lowerY hb
    intro hup
    have hypos := upperY hup
    have hy : (a + b) 1 = 0 := by
      simp only [PiLp.add_apply] at hypos ⊢
      linarith
    have ha0 : a 1 = 0 := by
      simp only [PiLp.add_apply] at hy
      linarith
    have hb0 : b 1 = 0 := by
      simp only [PiLp.add_apply] at hy
      linarith
    have hax := lowerX ha ha0
    have hbx := lowerX hb hb0
    have hx := upperX hup hy
    simp only [PiLp.add_apply] at hx
    linarith

  have hpolarTrans (a b c : E) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
      (hc0 : c ≠ 0) (hab : polarLE a b) (hbc : polarLE b c) :
      polarLE a c := by
    have detTransSame (habHalf : inUpperHalf a ↔ inUpperHalf b)
        (hbcHalf : inUpperHalf b ↔ inUpperHalf c)
        (hdetab : 0 ≤ PlanarArea.det2 a b)
        (hdetbc : 0 ≤ PlanarArea.det2 b c) :
        0 ≤ PlanarArea.det2 a c := by
      have hid : b 1 * PlanarArea.det2 a c =
          c 1 * PlanarArea.det2 a b + a 1 * PlanarArea.det2 b c := by
        simp only [PlanarArea.det2]
        ring
      rcases lt_trichotomy (b 1) 0 with hbneg | hbzero | hbpos
      · have hbHalf : ¬inUpperHalf b := by
          intro hbHalf
          exact (not_lt_of_ge (upperY hbHalf)) hbneg
        have haHalf : ¬inUpperHalf a := fun h => hbHalf (habHalf.mp h)
        have hcHalf : ¬inUpperHalf c := fun h => hbHalf (hbcHalf.mpr h)
        have hay := lowerY haHalf
        have hcy := lowerY hcHalf
        have h1 : c 1 * PlanarArea.det2 a b ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hcy hdetab
        have h2 : a 1 * PlanarArea.det2 b c ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hay hdetbc
        nlinarith
      · by_cases hbHalf : inUpperHalf b
        · have haHalf : inUpperHalf a := habHalf.mpr hbHalf
          have hcHalf : inUpperHalf c := hbcHalf.mp hbHalf
          have hbxnonneg := upperX hbHalf hbzero
          have hbxne : b 0 ≠ 0 := by
            intro hbx
            exact hb0 (coordZero hbx hbzero)
          have hbxpos : 0 < b 0 := lt_of_le_of_ne hbxnonneg (Ne.symm hbxne)
          have hay := upperY haHalf
          have hcy := upperY hcHalf
          have hayzero : a 1 = 0 := by
            simp only [PlanarArea.det2, hbzero, mul_zero] at hdetab
            nlinarith
          have hax := upperX haHalf hayzero
          simp only [PlanarArea.det2, hayzero, zero_mul, sub_zero]
          exact mul_nonneg hax hcy
        · have haHalf : ¬inUpperHalf a := fun h => hbHalf (habHalf.mp h)
          have hcHalf : ¬inUpperHalf c := fun h => hbHalf (hbcHalf.mpr h)
          have hbxneg := lowerX hbHalf hbzero
          have hay := lowerY haHalf
          have hcy := lowerY hcHalf
          have hayzero : a 1 = 0 := by
            simp only [PlanarArea.det2, hbzero, mul_zero] at hdetab
            nlinarith
          have haxneg := lowerX haHalf hayzero
          simp only [PlanarArea.det2, hayzero, zero_mul, sub_zero]
          exact mul_nonneg_of_nonpos_of_nonpos haxneg.le hcy
      · have hbHalf : inUpperHalf b := Or.inl hbpos
        have haHalf : inUpperHalf a := habHalf.mpr hbHalf
        have hcHalf : inUpperHalf c := hbcHalf.mp hbHalf
        have hay := upperY haHalf
        have hcy := upperY hcHalf
        have h1 : 0 ≤ c 1 * PlanarArea.det2 a b :=
          mul_nonneg hcy hdetab
        have h2 : 0 ≤ a 1 * PlanarArea.det2 b c :=
          mul_nonneg hay hdetbc
        nlinarith
    unfold polarLE at hab hbc ⊢
    rcases hab with ⟨ha, hb⟩ | ⟨habHalf, hdetab⟩
    · rcases hbc with ⟨hb', hc⟩ | ⟨hbcHalf, hdetbc⟩
      · exact False.elim (hb hb')
      · exact Or.inl ⟨ha, fun h => hb (hbcHalf.mpr h)⟩
    · rcases hbc with ⟨hb, hc⟩ | ⟨hbcHalf, hdetbc⟩
      · exact Or.inl ⟨habHalf.mpr hb, hc⟩
      · exact Or.inr
          ⟨habHalf.trans hbcHalf,
            detTransSame habHalf hbcHalf hdetab hdetbc⟩

  have hpolarBetweenAdd (a b : E) (hw : a + b ≠ 0)
      (hab : polarLE a b) (hd : 0 ≤ PlanarArea.det2 a b) :
      polarLE a (a + b) ∧ polarLE (a + b) b := by
    have hdaw : PlanarArea.det2 a (a + b) = PlanarArea.det2 a b := by
      simp only [PlanarArea.det2, PiLp.add_apply]
      ring
    have hdwb : PlanarArea.det2 (a + b) b = PlanarArea.det2 a b := by
      simp only [PlanarArea.det2, PiLp.add_apply]
      ring
    unfold polarLE at hab ⊢
    rcases hab with ⟨ha, hb⟩ | ⟨hsame, hrel⟩
    · by_cases hwHalf : inUpperHalf (a + b)
      · refine ⟨Or.inr ⟨⟨fun _ => hwHalf, fun _ => ha⟩, ?_⟩,
          Or.inl ⟨hwHalf, hb⟩⟩
        rw [hdaw]
        exact hd
      · refine ⟨Or.inl ⟨ha, hwHalf⟩, Or.inr ⟨⟨?_, ?_⟩, ?_⟩⟩
        · intro h
          exact (hwHalf h).elim
        · intro h
          exact (hb h).elim
        · rw [hdwb]
          exact hd
    · by_cases ha : inUpperHalf a
      · have hb := hsame.mp ha
        have hwHalf := upperAdd ha hb
        refine ⟨Or.inr ⟨⟨fun _ => hwHalf, fun _ => ha⟩, ?_⟩,
          Or.inr ⟨⟨fun _ => hb, fun _ => hwHalf⟩, ?_⟩⟩
        · rw [hdaw]
          exact hd
        · rw [hdwb]
          exact hd
      · have hb : ¬inUpperHalf b := fun h => ha (hsame.mpr h)
        have hwHalf := lowerAdd ha hb hw
        refine ⟨Or.inr ⟨⟨?_, ?_⟩, ?_⟩, Or.inr ⟨⟨?_, ?_⟩, ?_⟩⟩
        · intro h
          exact (ha h).elim
        · intro h
          exact (hwHalf h).elim
        · rw [hdaw]
          exact hd
        · intro h
          exact (hwHalf h).elim
        · intro h
          exact (hb h).elim
        · rw [hdwb]
          exact hd

  have bridgeLeft (a x b : E) (ha : inUpperHalf a)
      (hx : ¬inUpperHalf x) (hb : ¬inUpperHalf b)
      (hxb : 0 ≤ PlanarArea.det2 x b)
      (hab : 0 ≤ PlanarArea.det2 a b) :
      0 ≤ PlanarArea.det2 a x := by
    have hay := upperY ha
    have hxy := lowerY hx
    have hby := lowerY hb
    by_cases hby0 : b 1 = 0
    · have hbx := lowerX hb hby0
      have hxy0 : x 1 = 0 := by
        simp only [PlanarArea.det2, hby0, mul_zero, zero_mul] at hxb
        nlinarith
      have hxx := lowerX hx hxy0
      simp only [PlanarArea.det2, hxy0, mul_zero]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hay hxx.le]
    · have hbyneg : b 1 < 0 := lt_of_le_of_ne hby hby0
      have hid : x 1 * PlanarArea.det2 a b =
          b 1 * PlanarArea.det2 a x + a 1 * PlanarArea.det2 x b := by
        simp only [PlanarArea.det2]
        ring
      nlinarith
  have bridgeRight (a x b : E) (ha : inUpperHalf a)
      (hx : inUpperHalf x) (hb : ¬inUpperHalf b)
      (hax : 0 ≤ PlanarArea.det2 a x)
      (hab : 0 ≤ PlanarArea.det2 a b) (ha0 : a ≠ 0) :
      0 ≤ PlanarArea.det2 x b := by
    have hay := upperY ha
    have hxy := upperY hx
    have hby := lowerY hb
    by_cases hay0 : a 1 = 0
    · have haxpos : 0 < a 0 := lt_of_le_of_ne (upperX ha hay0) (by
          intro hz
          exact ha0 (coordZero hz.symm hay0))
      have hby0 : b 1 = 0 := by
        simp only [PlanarArea.det2, hay0, zero_mul, sub_zero] at hab
        nlinarith
      have hbx := lowerX hb hby0
      simp only [PlanarArea.det2, hby0, mul_zero]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hxy hbx.le]
    · have haypos : 0 < a 1 := lt_of_le_of_ne hay (Ne.symm hay0)
      have hid : x 1 * PlanarArea.det2 a b =
          b 1 * PlanarArea.det2 a x + a 1 * PlanarArea.det2 x b := by
        simp only [PlanarArea.det2]
        ring
      nlinarith
  have betweenDets (a x b : E) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
      (hax : polarLE a x) (hxb : polarLE x b)
      (hab : 0 ≤ PlanarArea.det2 a b) :
      0 ≤ PlanarArea.det2 a x ∧ 0 ≤ PlanarArea.det2 x b := by
    unfold polarLE at hax hxb
    rcases hax with ⟨ha, hx⟩ | ⟨hsameAX, hdax⟩
    · rcases hxb with ⟨hx', hb⟩ | ⟨hsameXB, hdxb⟩
      · exact (hx hx').elim
      · have hb : ¬inUpperHalf b := fun h => hx (hsameXB.mpr h)
        exact ⟨bridgeLeft a x b ha hx hb hdxb hab, hdxb⟩
    · rcases hxb with ⟨hx, hb⟩ | ⟨hsameXB, hdxb⟩
      · have ha : inUpperHalf a := hsameAX.mpr hx
        exact ⟨hdax, bridgeRight a x b ha hx hb hdax hab ha0⟩
      · exact ⟨hdax, hdxb⟩

  have hKmerge (a b x : E) (hab : polarLEIgnoringZero a b)
      (hd : 0 ≤ PlanarArea.det2 a b) :
      K (a + b) x ≤ K a x + K b x := by
    by_cases ha0 : a = 0
    · subst a
      simp only [zero_add]
      have hk0 : K 0 x = 0 := by
        rw [hKrel (Or.inl rfl)]
        simp [PlanarArea.det2]
      rw [hk0, zero_add]
    by_cases hb0 : b = 0
    · subst b
      simp only [add_zero]
      have hk0 : K 0 x = 0 := by
        rw [hKrel (Or.inl rfl)]
        simp [PlanarArea.det2]
      rw [hk0, add_zero]
    by_cases hx0 : x = 0
    · subst x
      have hk (a : E) : K a 0 = 0 := by
        rw [hKrel (Or.inr (Or.inl rfl))]
        simp [PlanarArea.det2]
      simp only [hk, add_zero]
      exact le_rfl
    have habPolar : polarLE a b := by
      rcases hab with h | h | h
      · exact (ha0 h).elim
      · exact (hb0 h).elim
      · exact h
    by_cases hw0 : a + b = 0
    · have hbneg : b = -a := eq_neg_of_add_eq_zero_right hw0
      have hkw : K (a + b) x = 0 := by
        rw [hw0, hKrel (Or.inl rfl)]
        simp [PlanarArea.det2]
      rw [hkw]
      by_cases hbx : polarLE b x
      · have hax := hpolarTrans a b x ha0 hb0 hx0 habPolar hbx
        rw [hKrel (hRpol hax), hKrel (hRpol hbx), hbneg]
        simp only [PlanarArea.det2, PiLp.neg_apply]
        ring_nf
        exact le_rfl
      · have hxb : polarLE x b := (hpolarTotal b x).resolve_left hbx
        by_cases hax : polarLE a x
        · rw [hKrel (hRpol hax), hKsymm b x, hKrel (hRpol hxb)]
          have hda := (betweenDets a x b ha0 hb0 hax hxb hd).1
          rw [hbneg]
          simp only [PlanarArea.det2, PiLp.neg_apply] at *
          nlinarith
        · have hxa : polarLE x a := (hpolarTotal a x).resolve_left hax
          have hxb' := hpolarTrans x a b hx0 ha0 hb0 hxa habPolar
          rw [hKsymm a x, hKrel (hRpol hxa), hKsymm b x,
            hKrel (hRpol hxb'), hbneg]
          simp only [PlanarArea.det2, PiLp.neg_apply]
          ring_nf
          exact le_rfl
    · rcases hpolarBetweenAdd a b hw0 habPolar hd with ⟨haw, hwb⟩
      by_cases hbx : polarLE b x
      · have hwx := hpolarTrans (a + b) b x hw0 hb0 hx0 hwb hbx
        have hax := hpolarTrans a b x ha0 hb0 hx0 habPolar hbx
        rw [hKrel (hRpol hwx), hKrel (hRpol hax), hKrel (hRpol hbx)]
        simp only [PlanarArea.det2, PiLp.add_apply]
        ring_nf
        exact le_rfl
      · have hxb : polarLE x b := (hpolarTotal b x).resolve_left hbx
        by_cases hwx : polarLE (a + b) x
        · have hax := hpolarTrans a (a + b) x ha0 hw0 hx0 haw hwx
          rw [hKrel (hRpol hwx), hKrel (hRpol hax), hKsymm b x,
            hKrel (hRpol hxb)]
          have hdwb : PlanarArea.det2 (a + b) b = PlanarArea.det2 a b := by
            simp only [PlanarArea.det2, PiLp.add_apply]
            ring
          have hdxb :=
            (betweenDets (a + b) x b hw0 hb0 hwx hxb (hdwb.symm ▸ hd)).2
          simp only [PlanarArea.det2, PiLp.add_apply] at *
          nlinarith
        · have hxw : polarLE x (a + b) :=
            (hpolarTotal (a + b) x).resolve_left hwx
          by_cases hax : polarLE a x
          · have hxb' := hpolarTrans x (a + b) b hx0 hw0 hb0 hxw hwb
            rw [hKsymm (a + b) x, hKrel (hRpol hxw), hKrel (hRpol hax),
              hKsymm b x, hKrel (hRpol hxb')]
            have hdaw : PlanarArea.det2 a (a + b) = PlanarArea.det2 a b := by
              simp only [PlanarArea.det2, PiLp.add_apply]
              ring
            have hdax :=
              (betweenDets a x (a + b) ha0 hw0 hax hxw (hdaw.symm ▸ hd)).1
            simp only [PlanarArea.det2, PiLp.add_apply] at *
            nlinarith
          · have hxa : polarLE x a := (hpolarTotal a x).resolve_left hax
            have hxw' := hpolarTrans x a (a + b) hx0 ha0 hw0 hxa haw
            have hxb' := hpolarTrans x a b hx0 ha0 hb0 hxa habPolar
            rw [hKsymm (a + b) x, hKrel (hRpol hxw'), hKsymm a x,
              hKrel (hRpol hxa), hKsymm b x, hKrel (hRpol hxb')]
            simp only [PlanarArea.det2, PiLp.add_apply]
            ring_nf
            exact le_rfl

  have upperNegIff (a : E) (ha0 : a ≠ 0) :
      inUpperHalf (-a) ↔ ¬inUpperHalf a := by
    constructor
    · intro hna ha
      have hay := upperY ha
      have hnay := upperY hna
      have ha1 : a 1 = 0 := by
        simp only [PiLp.neg_apply] at hnay
        linarith
      have hax := upperX ha ha1
      have hnax := upperX hna (by simp [ha1])
      simp only [PiLp.neg_apply] at hnax
      have ha0' : a 0 = 0 := by linarith
      exact ha0 (coordZero ha0' ha1)
    · intro ha
      have hay := lowerY ha
      by_cases hy : a 1 = 0
      · have hax := lowerX ha hy
        right
        constructor
        · simp [hy]
        · simp only [PiLp.neg_apply]
          linarith
      · left
        simp only [PiLp.neg_apply]
        exact neg_pos.mpr (lt_of_le_of_ne hay hy)
  have hKneg (a b : E) :
      K (-a) (-b) = K a b - (eps a - eps b) * PlanarArea.det2 a b := by
    by_cases ha0 : a = 0
    · subst a
      simp [K, eps, polarLEIgnoringZero, PlanarArea.det2]
    by_cases hb0 : b = 0
    · subst b
      simp [K, eps, polarLEIgnoringZero, PlanarArea.det2]
    have hna := upperNegIff a ha0
    have hnb := upperNegIff b hb0
    by_cases ha : inUpperHalf a
    · have hna' : ¬inUpperHalf (-a) := fun h => (hna.mp h) ha
      by_cases hb : inUpperHalf b
      · have hnb' : ¬inUpperHalf (-b) := fun h => (hnb.mp h) hb
        simp [K, eps, polarLEIgnoringZero, polarLE, ha, hb, hna', hnb',
          ha0, hb0, PlanarArea.det2, PiLp.neg_apply]
        <;> ring
      · have hnb' : inUpperHalf (-b) := hnb.mpr hb
        simp [K, eps, polarLEIgnoringZero, polarLE, ha, hb, hna', hnb',
          ha0, hb0, PlanarArea.det2, PiLp.neg_apply]
        <;> ring
    · have hna' : inUpperHalf (-a) := hna.mpr ha
      by_cases hb : inUpperHalf b
      · have hnb' : ¬inUpperHalf (-b) := fun h => (hnb.mp h) hb
        simp [K, eps, polarLEIgnoringZero, polarLE, ha, hb, hna', hnb',
          ha0, hb0, PlanarArea.det2, PiLp.neg_apply]
        <;> ring
      · have hnb' : inUpperHalf (-b) := hnb.mpr hb
        simp [K, eps, polarLEIgnoringZero, polarLE, ha, hb, hna', hnb',
          ha0, hb0, PlanarArea.det2, PiLp.neg_apply]
        <;> ring
  have sumMapSub (t : List E) (f g : E → ℝ) :
      (t.map (fun x => f x - g x)).sum = (t.map f).sum - (t.map g).sum := by
    induction t with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have detSmulRight (a b : E) (c : ℝ) :
      PlanarArea.det2 a (c • b) = c * PlanarArea.det2 a b := by
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring
  have correctionZero (t : List E) (ht : t.sum = 0) :
      (t.map (fun a => (t.map (fun b =>
        (eps a - eps b) * PlanarArea.det2 a b)).sum)).sum = 0 := by
    let c : E := (t.map (fun b => eps b • b)).sum
    have hweighted (a : E) :
        (t.map (fun b => eps b * PlanarArea.det2 a b)).sum =
          PlanarArea.det2 a c := by
      rw [show c = (t.map (fun b => eps b • b)).sum from rfl,
        det2_list_sum_right]
      apply congrArg List.sum
      simp only [List.map_map]
      apply List.map_congr_left
      intro b hb
      change eps b * PlanarArea.det2 a b = PlanarArea.det2 a (eps b • b)
      rw [detSmulRight]
    have hinner (a : E) :
        (t.map (fun b => (eps a - eps b) * PlanarArea.det2 a b)).sum =
          -PlanarArea.det2 a c := by
      calc
        _ = (t.map (fun b => eps a * PlanarArea.det2 a b -
            eps b * PlanarArea.det2 a b)).sum := by
              apply congrArg List.sum
              apply List.map_congr_left
              intro b hb
              ring
        _ = (t.map (fun b => eps a * PlanarArea.det2 a b)).sum -
            (t.map (fun b => eps b * PlanarArea.det2 a b)).sum :=
              sumMapSub t _ _
        _ = eps a * (t.map (PlanarArea.det2 a)).sum -
            PlanarArea.det2 a c := by
              rw [List.sum_map_mul_left, hweighted]
        _ = eps a * PlanarArea.det2 a t.sum - PlanarArea.det2 a c := by
              rw [← det2_list_sum_right]
        _ = -PlanarArea.det2 a c := by
              rw [ht]
              simp [PlanarArea.det2]
    rw [show (t.map (fun a => (t.map (fun b =>
        (eps a - eps b) * PlanarArea.det2 a b)).sum)).sum =
        (t.map (fun a => -PlanarArea.det2 a c)).sum by
          apply congrArg List.sum
          apply List.map_congr_left
          intro a ha
          exact hinner a]
    rw [show (t.map (fun a => -PlanarArea.det2 a c)).sum =
        -(t.map (fun a => PlanarArea.det2 a c)).sum by
          have hneg (xs : List E) :
              (xs.map (fun a => -PlanarArea.det2 a c)).sum =
                -(xs.map (fun a => PlanarArea.det2 a c)).sum := by
            induction xs with
            | nil => simp
            | cons a xs ih =>
                simp only [List.map_cons, List.sum_cons, ih]
                ring
          exact hneg t]
    rw [← det2_list_sum_left, ht]
    simp [PlanarArea.det2]
  have hRneg (a b : E) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
      (hn : ¬polarLEIgnoringZero a b)
      (hd : 0 ≤ PlanarArea.det2 a b) :
      polarLEIgnoringZero (-a) (-b) := by
    have hnpol : ¬polarLE a b := by
      intro h
      exact hn (Or.inr (Or.inr h))
    have haHalf : ¬inUpperHalf a := by
      intro haHalf
      by_cases hbHalf : inUpperHalf b
      · exact hnpol (Or.inr ⟨⟨fun _ => hbHalf, fun _ => haHalf⟩, hd⟩)
      · exact hnpol (Or.inl ⟨haHalf, hbHalf⟩)
    have hbHalf : inUpperHalf b := by
      by_contra hbHalf
      exact hnpol (Or.inr
        ⟨⟨fun h => (haHalf h).elim, fun h => (hbHalf h).elim⟩, hd⟩)
    have hna : inUpperHalf (-a) := (upperNegIff a ha0).mpr haHalf
    have hnb : ¬inUpperHalf (-b) :=
      fun h => (upperNegIff b hb0).mp h hbHalf
    exact Or.inr (Or.inr (Or.inl ⟨hna, hnb⟩))

  let D : (E → E → ℝ) → List E → ℝ :=
    fun J t => (t.map (fun a => (t.map (J a)).sum)).sum
  have hsclose : s.sum = 0 := by
    calc
      s.sum = ((u + v) :: r).sum := hmerge.sum_eq
      _ = (u :: v :: r).sum := by simp only [List.sum_cons]; abel
      _ = l.sum := hparts.sum_eq
      _ = 0 := hlclose
  have hDcons (J : E → E → ℝ) (hsym : ∀ a b, J a b = J b a)
      (hdiag : ∀ a, J a a = 0) (a : E) (t : List E) :
      D J (a :: t) = D J t + 2 * (t.map (J a)).sum := by
    simp only [D, List.map_cons, List.sum_cons, hdiag, zero_add]
    have heq : (t.map (fun x => J x a)).sum = (t.map (J a)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      exact hsym x a
    rw [List.sum_map_add, heq]
    ring
  have hcore (J : E → E → ℝ) (hsym : ∀ a b, J a b = J b a)
      (hdiag : ∀ a, J a a = 0)
      (hJl : 2 * listPairDetSum l = D J l)
      (hJs : 2 * listPairDetSum s = D J s)
      (hJuv : J u v = PlanarArea.det2 u v)
      (hJmerge : ∀ x ∈ r, J (u + v) x ≤ J u x + J v x) :
      listPairDetSum s + PlanarArea.det2 u v ≤ listPairDetSum l := by
    have hL : D J l = D J (u :: v :: r) := by
      have inner (x : E) : (l.map (J x)).sum =
          ((u :: v :: r).map (J x)).sum := by
        exact (hparts.symm.map (J x)).sum_eq
      calc
        _ = (l.map (fun x => ((u :: v :: r).map (J x)).sum)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro x hx
          exact inner x
        _ = _ := (hparts.symm.map
          (fun x => ((u :: v :: r).map (J x)).sum)).sum_eq
    have hS : D J s = D J ((u + v) :: r) := by
      have inner (x : E) : (s.map (J x)).sum =
          (((u + v) :: r).map (J x)).sum := by
        exact (hmerge.map (J x)).sum_eq
      calc
        _ = (s.map (fun x => (((u + v) :: r).map (J x)).sum)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro x hx
          exact inner x
        _ = _ := (hmerge.map
          (fun x => (((u + v) :: r).map (J x)).sum)).sum_eq
    have hUV : D J (u :: v :: r) =
        D J r + 2 * ((r.map (J v)).sum + J u v + (r.map (J u)).sum) := by
      rw [hDcons J hsym hdiag u (v :: r), hDcons J hsym hdiag v r]
      simp only [List.map_cons, List.sum_cons]
      ring
    have hW : D J ((u + v) :: r) =
        D J r + 2 * (r.map (J (u + v))).sum :=
      hDcons J hsym hdiag (u + v) r
    have hsum : (r.map (J (u + v))).sum ≤
        (r.map (fun x => J u x + J v x)).sum :=
      List.sum_le_sum hJmerge
    rw [List.sum_map_add] at hsum
    rw [hL, hUV] at hJl
    rw [hS, hW] at hJs
    linarith
  by_cases hrel : polarLEIgnoringZero u v
  · apply hcore K hKsymm hKdiag
    · rw [hpairDouble l hlsort]
    · rw [hpairDouble s hssort]
    · exact hKrel hrel
    · intro x hx
      exact hKmerge u v x hrel huv
  · by_cases hu0 : u = 0
    · exact (hrel (Or.inl hu0)).elim
    by_cases hv0 : v = 0
    · exact (hrel (Or.inr (Or.inl hv0))).elim
    let J : E → E → ℝ := fun a b => K (-a) (-b)
    have hDneg (t : List E) (ht : t.sum = 0) : D J t = D K t := by
      calc
        _ = (t.map (fun a => (t.map (fun b =>
            K a b - (eps a - eps b) * PlanarArea.det2 a b)).sum)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro a ha
          apply congrArg List.sum
          apply List.map_congr_left
          intro b hb
          exact hKneg a b
        _ = (t.map (fun a => (t.map (K a)).sum -
            (t.map (fun b =>
              (eps a - eps b) * PlanarArea.det2 a b)).sum)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro a ha
          exact sumMapSub t _ _
        _ = D K t - (t.map (fun a => (t.map (fun b =>
            (eps a - eps b) * PlanarArea.det2 a b)).sum)).sum :=
          sumMapSub t _ _
        _ = D K t := by rw [correctionZero t ht]; ring
    apply hcore J
    · intro a b
      exact hKsymm (-a) (-b)
    · intro a
      exact hKdiag (-a)
    · rw [hDneg l hlclose, hpairDouble l hlsort]
    · rw [hDneg s hsclose, hpairDouble s hssort]
    · have hr := hRneg u v hu0 hv0 hrel huv
      simp only [J]
      have hdet : PlanarArea.det2 (-u) (-v) = PlanarArea.det2 u v := by
        simp only [PlanarArea.det2, PiLp.neg_apply]
        ring
      rw [hKrel hr, hdet]
    · intro x hx
      have hr := hRneg u v hu0 hv0 hrel huv
      have hdet : PlanarArea.det2 (-u) (-v) = PlanarArea.det2 u v := by
        simp only [PlanarArea.det2, PiLp.neg_apply]
        ring
      have hm := hKmerge (-u) (-v) (-x) hr (hdet.symm ▸ huv)
      simpa only [J, neg_add] using hm

/-- Trap-2 nonvacuity probe for `listPairDetSum_sorted_merge_le`: the standard
closed right-triangle edge family satisfies every hypothesis, and the merge is
the nonzero antipodal pair `(1,1), (-1,-1)`. -/
example :
    let u : E := !₂[(1 : ℝ), 0]
    let v : E := !₂[(0 : ℝ), 1]
    let w : E := !₂[(-1 : ℝ), -1]
    let l : List E := [u, v, w]
    let r : List E := [w]
    let s : List E := [u + v, w]
    l.sum = 0 ∧
      l.Pairwise polarLEIgnoringZero ∧
      (u :: v :: r).Perm l ∧
      0 ≤ PlanarArea.det2 u v ∧
      s.Pairwise polarLEIgnoringZero ∧
      s.Perm ((u + v) :: r) := by
  dsimp
  constructor
  · ext i
    fin_cases i <;> norm_num
  · norm_num [polarLEIgnoringZero, polarLE, inUpperHalf, PlanarArea.det2]

/-- Trap-3 load-bearing-hypothesis probe: if the source-list polar-order
hypothesis is removed, the merge conclusion fails for this closed square-edge
family.  All the other displayed hypotheses, including sortedness of the
merged list, hold. -/
example :
    let east : E := !₂[(1 : ℝ), 0]
    let north : E := !₂[(0 : ℝ), 1]
    let south : E := !₂[(0 : ℝ), -1]
    let west : E := !₂[(-1 : ℝ), 0]
    let l : List E := [east, north, south, west]
    let r : List E := [west, south]
    let s : List E := [east + north, west, south]
    l.sum = 0 ∧
      (east :: north :: r).Perm l ∧
      0 ≤ PlanarArea.det2 east north ∧
      s.Pairwise polarLEIgnoringZero ∧
      s.Perm ((east + north) :: r) ∧
      ¬(listPairDetSum s + PlanarArea.det2 east north ≤ listPairDetSum l) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> norm_num
  · exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ []))
  · norm_num [PlanarArea.det2]
  · norm_num [polarLEIgnoringZero, polarLE, inUpperHalf, PlanarArea.det2]
  · exact List.Perm.refl _
  · norm_num [listPairDetSum, PlanarArea.det2]

/-- Primitive finite determinant rearrangement core.  A closed vector family
already placed in the audited linear polar order has at least the ordered
pair-determinant sum of any permutation.  No nonzero, strict-direction,
noncollinearity, or positive-cardinality premise is added. -/
private theorem orderedDetSum_perm_le_of_linearPolarSort
    {m : ℕ} (e : Fin m → E)
    (hclose : (∑ i, e i) = 0)
    (hsort : ∀ p : Fin m × Fin m, p.1 < p.2 →
      polarLEIgnoringZero (e p.1) (e p.2))
    (τ : Equiv.Perm (Fin m)) :
    (∑ j, ∑ i ∈ Finset.Iio j,
      PlanarArea.det2 (e (τ i)) (e (τ j))) ≤
      ∑ j, ∑ i ∈ Finset.Iio j,
        PlanarArea.det2 (e i) (e j) := by
  have sortedExists (t : List E) (ht : t.sum = 0) :
      ∃ s : List E, s.Pairwise polarLEIgnoringZero ∧ s.Perm t := by
    let Q : ClosedWalk t.length :=
      { edge := t.get
        sum_edge_eq_zero := by
          rw [← List.sum_ofFn, List.ofFn_get]
          exact ht }
    rcases exists_isCyclicCCWEdgeSort Q with ⟨σ, k, hk⟩
    let ρ : Equiv.Perm (Fin t.length) := (finRotate t.length) ^ k
    let η : Equiv.Perm (Fin t.length) := ρ.trans σ
    let f : Fin t.length → E := fun i => Q.edge (η i)
    refine ⟨List.ofFn f, ?_, ?_⟩
    · rw [List.pairwise_ofFn]
      intro i j hij
      simpa [f, η, ρ] using hk (i, j) hij
    · have hp := Equiv.Perm.ofFn_comp_perm η Q.edge
      simpa [f, η, Q, Function.comp_def] using hp
  have mergeId (u v : E) (r : List E) :
      listPairDetSum (u :: v :: r) =
        listPairDetSum ((u + v) :: r) + PlanarArea.det2 u v := by
    simp only [listPairDetSum, List.map_cons, List.sum_cons]
    rw [← det2_list_sum_right u r, ← det2_list_sum_right v r,
      ← det2_list_sum_right (u + v) r]
    simp only [PlanarArea.det2, PiLp.add_apply]
    ring
  have hmain : ∀ n : ℕ, ∀ q l : List E, q.length = n → l.sum = 0 →
      l.Pairwise polarLEIgnoringZero → q.Perm l →
      listPairDetSum q ≤ listPairDetSum l := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q l hqn hlclose hlsort hperm
      cases q with
      | nil =>
        have hl : l = [] := hperm.symm.eq_nil
        subst l
        exact le_rfl
      | cons u t =>
        cases t with
        | nil =>
          have hlen := hperm.length_eq
          cases l with
          | nil => simp at hlen
          | cons a t =>
            cases t with
            | nil => simp [listPairDetSum]
            | cons b t => simp at hlen
        | cons v r =>
          have hqclose : (u :: v :: r).sum = 0 :=
            hperm.sum_eq.trans hlclose
          have hmclose : ((u + v) :: r).sum = 0 := by
            simpa only [List.sum_cons, add_assoc] using hqclose
          rcases sortedExists ((u + v) :: r) hmclose with
            ⟨s, hssort, hsperm⟩
          have hlt : ((u + v) :: r).length < n := by
            simp only [List.length_cons]
            simp only [List.length_cons] at hqn
            omega
          have hind : listPairDetSum ((u + v) :: r) ≤ listPairDetSum s :=
            ih ((u + v) :: r).length hlt ((u + v) :: r) s rfl
              (by rw [hsperm.sum_eq]; exact hmclose) hssort hsperm.symm
          by_cases hd : 0 ≤ PlanarArea.det2 u v
          · have hh := listPairDetSum_sorted_merge_le l r s u v hlclose
              hlsort hperm hd hssort hsperm
            rw [mergeId u v r]
            linarith
          · have hdrev : 0 ≤ PlanarArea.det2 v u := by
              simp only [PlanarArea.det2] at hd ⊢
              linarith
            have hperm' : (v :: u :: r).Perm l :=
              (List.Perm.swap u v r).trans hperm
            have hsperm' : s.Perm ((v + u) :: r) := by
              simpa [add_comm] using hsperm
            have hh := listPairDetSum_sorted_merge_le l r s v u hlclose
              hlsort hperm' hdrev hssort hsperm'
            rw [mergeId u v r]
            have hanti : PlanarArea.det2 v u = -PlanarArea.det2 u v := by
              simp only [PlanarArea.det2]
              ring
            rw [hanti] at hh
            linarith
  rw [← listPairDetSum_ofFn (fun i => e (τ i)), ← listPairDetSum_ofFn e]
  have hlPair : (List.ofFn e).Pairwise polarLEIgnoringZero := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hsort (i, j) hij
  have hlclose : (List.ofFn e).sum = 0 := by
    rw [List.sum_ofFn]
    exact hclose
  have hp : (List.ofFn (fun i => e (τ i))).Perm (List.ofFn e) := by
    simpa [Function.comp_def] using Equiv.Perm.ofFn_comp_perm τ e
  exact hmain m _ _ (by simp) hlclose hlPair hp

/-- **EDGE-SORT-MAX.** Cyclic angular sorting maximizes signed area among all
orders of the same finite closed directed-edge multiset.  The source walk may
self-intersect and may contain zero, repeated, codirected, or antiparallel
edges. -/
theorem sortedSignedArea_max {n : ℕ} (Q : ClosedWalk n) (σ : Equiv.Perm (Fin n))
    (hσ : Q.IsCyclicCCWEdgeSort σ) :
    Q.signedArea ≤ (Q.sortedCompanion σ).signedArea := by
  rcases hσ with ⟨k, hk⟩
  let ρ : Equiv.Perm (Fin n) := (finRotate n) ^ k
  let η : Equiv.Perm (Fin n) := ρ.trans σ
  let R : ClosedWalk n := Q.permute η
  have hRsort : ∀ p : Fin n × Fin n, p.1 < p.2 →
      polarLEIgnoringZero (R.edge p.1) (R.edge p.2) := by
    intro p hp
    simpa [R, η, ρ] using hk p hp
  have hcore := orderedDetSum_perm_le_of_linearPolarSort
    R.edge R.sum_edge_eq_zero hRsort η.symm
  have hmax : (R.permute η.symm).signedArea ≤ R.signedArea := by
    simp only [ClosedWalk.signedArea, ClosedWalk.edge_permute]
    exact mul_le_mul_of_nonneg_left hcore (by norm_num)
  have hback : (R.permute η.symm).signedArea = Q.signedArea := by
    simp only [ClosedWalk.signedArea, ClosedWalk.permute, R]
    simp_rw [Equiv.apply_symm_apply]
  have hrot : R.signedArea = (Q.sortedCompanion σ).signedArea := by
    have hr := ClosedWalk.signedArea_permute_finRotate_pow (Q.permute σ) k
    simpa [R, η, ρ, ClosedWalk.sortedCompanion, ClosedWalk.signedArea,
      ClosedWalk.permute] using hr
  rw [hback] at hmax
  exact hmax.trans_eq hrot

/-- Every increasing triple of vertices of a cyclically angular-sorted closed
edge walk has nonnegative orientation.  The weak inequality deliberately
retains zero edges, repeated vertices, flat subdivisions, and collinear
traces. -/
private theorem det_vertex_sub_vertex_nonneg_of_cyclicCCWEdgeSort {n : ℕ}
    (R : ClosedWalk n)
    (hR : R.IsCyclicCCWEdgeSort (Equiv.refl (Fin n)))
    (i j k : Fin n) (hij : i ≤ j) (hjk : j ≤ k) :
    0 ≤ PlanarArea.det2 (R.vertex j - R.vertex i)
      (R.vertex k - R.vertex i) := by
  classical
  let idx : List (Fin n) := List.finRange n
  let pI : List (Fin n) := idx.take i.val
  let aI : List (Fin n) := (idx.drop i.val).take (j.val - i.val)
  let bI : List (Fin n) := (idx.drop j.val).take (k.val - j.val)
  let sI : List (Fin n) := idx.drop k.val
  have hijv : i.val ≤ j.val := hij
  have hjkv : j.val ≤ k.val := hjk
  have hja : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hijv
  have hkb : j.val + (k.val - j.val) = k.val := Nat.add_sub_of_le hjkv
  have hBS : bI ++ sI = idx.drop j.val := by
    simpa only [bI, sI, idx, hkb] using
      List.drop_take_append_drop (List.finRange n) j.val (k.val - j.val)
  have hAS : aI ++ idx.drop j.val = idx.drop i.val := by
    simpa only [aI, idx, hja] using
      List.drop_take_append_drop (List.finRange n) i.val (j.val - i.val)
  have hsplit : pI ++ aI ++ bI ++ sI = idx := by
    rw [List.append_assoc, hBS, List.append_assoc, hAS]
    exact List.take_append_drop i.val idx
  let swappedI : List (Fin n) := pI ++ bI ++ aI ++ sI
  have hswapPerm : swappedI.Perm idx := by
    have hab : (bI ++ aI).Perm (aI ++ bI) := List.perm_append_comm
    have hp := hab.append_left pI
    have hps := hp.append_right sI
    have : swappedI.Perm (pI ++ aI ++ bI ++ sI) := by
      simpa only [swappedI, List.append_assoc] using hps
    exact this.trans (hsplit ▸ List.Perm.refl idx)
  let blocks : List (List (Fin n)) := swappedI.map (fun x => [x])
  have hblocksFlatten : blocks.flatten = swappedI := by
    dsimp only [blocks]
    induction swappedI with
    | nil => rfl
    | cons x l ih =>
        simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]
  have hflat : blocks.flatten.Perm (List.finRange n) := by
    rw [hblocksFlatten]
    simpa only [idx] using hswapPerm
  let τ : Equiv.Perm (Fin n) := blockReversePerm blocks hflat
  have hblocksReverse : blocks.flatMap List.reverse = swappedI := by
    dsimp only [blocks]
    induction swappedI with
    | nil => rfl
    | cons x l ih =>
        simp only [List.map_cons, List.flatMap_cons, List.reverse_singleton,
          List.singleton_append, ih]
  have hτlist : List.ofFn τ = swappedI := by
    rw [show τ = blockReversePerm blocks hflat from rfl,
      ofFn_blockReversePerm blocks hflat, hblocksReverse]
  let T : ClosedWalk n := R.permute τ
  have hTsort : T.IsCyclicCCWEdgeSort τ.symm := by
    rcases hR with ⟨cut, hcut⟩
    refine ⟨cut, ?_⟩
    intro p hp
    simpa [T, ClosedWalk.edge_permute] using hcut p hp
  have harea : T.signedArea ≤ R.signedArea := by
    have h := sortedSignedArea_max T τ.symm hTsort
    simpa [T, ClosedWalk.sortedCompanion, ClosedWalk.signedArea,
      ClosedWalk.permute] using h
  let edges : List E := List.ofFn R.edge
  let P : List E := edges.take i.val
  let A : List E := (edges.drop i.val).take (j.val - i.val)
  let B : List E := (edges.drop j.val).take (k.val - j.val)
  let S : List E := edges.drop k.val
  have hRlist : List.ofFn R.edge = P ++ A ++ B ++ S := by
    calc
      List.ofFn R.edge = idx.map R.edge := by
        simp only [idx, List.ofFn_eq_map]
      _ = (pI ++ aI ++ bI ++ sI).map R.edge := by rw [hsplit]
      _ = P ++ A ++ B ++ S := by
        simp only [List.map_append, P, A, B, S, edges, pI, aI, bI, sI,
          idx, List.map_take, List.map_drop, ← List.ofFn_eq_map]
  have hTlist : List.ofFn T.edge = P ++ B ++ A ++ S := by
    calc
      List.ofFn T.edge = (List.ofFn τ).map R.edge := by
        rw [List.map_ofFn]
        rfl
      _ = swappedI.map R.edge := by rw [hτlist]
      _ = P ++ B ++ A ++ S := by
        simp only [swappedI, List.map_append, P, A, B, S, edges, pI, aI, bI,
          sI, idx, List.map_take, List.map_drop, ← List.ofFn_eq_map]
  have hpairSwap (P' A' B' S' : List E) :
      listPairDetSum (P' ++ A' ++ B' ++ S') -
          listPairDetSum (P' ++ B' ++ A' ++ S') =
        2 * PlanarArea.det2 A'.sum B'.sum := by
    simp only [listPairDetSum_append, List.sum_append]
    simp only [PlanarArea.det2, PiLp.add_apply]
    ring
  have hpairLe : listPairDetSum (P ++ B ++ A ++ S) ≤
      listPairDetSum (P ++ A ++ B ++ S) := by
    have hTpair := ClosedWalk.listPairDetSum_edges T
    have hRpair := ClosedWalk.listPairDetSum_edges R
    rw [hTlist] at hTpair
    rw [hRlist] at hRpair
    linarith
  have hdetAB : 0 ≤ PlanarArea.det2 A.sum B.sum := by
    linarith [hpairSwap P A B S]
  have hvertex (q : Fin n) : (edges.take q.val).sum = R.vertex q := by
    dsimp only [edges]
    rw [List.sum_take_ofFn]
    change (∑ t with t.val < q.val, R.edge t) =
      ∑ t ∈ Finset.Iio q, R.edge t
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    rfl
  have hPA : P ++ A = edges.take j.val := by
    simp only [P, A]
    rw [← List.take_add, hja]
  have hAB : edges.take j.val ++ B = edges.take k.val := by
    simp only [B]
    rw [← List.take_add, hkb]
  have hAsum : A.sum = R.vertex j - R.vertex i := by
    have hsum := congrArg List.sum hPA
    simp only [List.sum_append, hvertex] at hsum
    have hP : P.sum = R.vertex i := by
      simpa only [P] using hvertex i
    rw [hP] at hsum
    apply (eq_sub_iff_add_eq).2
    simpa only [add_comm] using hsum
  have hBsum : B.sum = R.vertex k - R.vertex j := by
    have hsum := congrArg List.sum hAB
    simp only [List.sum_append, hvertex] at hsum
    apply (eq_sub_iff_add_eq).2
    simpa only [add_comm] using hsum
  rw [hAsum, hBsum] at hdetAB
  have hchord : R.vertex k - R.vertex i =
      (R.vertex j - R.vertex i) + (R.vertex k - R.vertex j) := by
    module
  rw [hchord, det2_add_right]
  have hself : PlanarArea.det2 (R.vertex j - R.vertex i)
      (R.vertex j - R.vertex i) = 0 := by
    simp only [PlanarArea.det2]
    ring
  rw [hself, zero_add]
  exact hdetAB

/-- One radial triangle of the partial-sum trace, based at its initial
vertex. -/
private def fanTriangle {n : ℕ} (R : ClosedWalk n) (i : Fin n) : Set E :=
  convexHull ℝ ({0, R.vertex i, R.vertex (finRotate n i)} : Set E)

/-- Exact geometric certificate saying that a closed trace is the positively
oriented, a.e.-disjoint radial fan of the convex hull of its vertices.  It is
deliberately valid as a proposition for every cardinality, including empty,
point, segment, zero-edge, and flat-subdivision cases. -/
private structure SortedFanCertificate {n : ℕ} (R : ClosedWalk n) : Prop where
  det_nonneg : ∀ i : Fin n,
    0 ≤ PlanarArea.det2 (R.vertex i) (R.vertex (finRotate n i))
  cover : convexHull ℝ (Set.range R.toPolygon.vertices) =
    ⋃ i : Fin n, fanTriangle R i
  aeDisjoint : Pairwise (fun i j : Fin n =>
    MeasureTheory.AEDisjoint volume (fanTriangle R i) (fanTriangle R j))

/-- A one-turn cyclically sorted finite closed trace with at least four
displayed vertices has the literal radial-fan certificate used by B90.  The
cyclic-sort premise is load-bearing: weak supporting-side inequalities alone
permit a positive-area boundary to be traversed more than once.  Zero edges,
repeated vertices, collinear subdivisions, and wholly flat traces remain in
scope. -/
private theorem exists_sortedFanCertificate_of_cyclicSort {n : ℕ}
    (R : ClosedWalk n) (hcard : 4 ≤ n)
    (hR : R.IsCyclicCCWEdgeSort (Equiv.refl (Fin n))) :
    Nonempty (SortedFanCertificate R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hv0 : R.vertex (0 : Fin (m + 1)) = 0 := by
    change (∑ j ∈ Finset.Iio (0 : Fin (m + 1)), R.edge j) = 0
    have hz : Finset.Iio (0 : Fin (m + 1)) = ∅ := by
      ext j
      simp
    rw [hz]
    simp
  have hchord : ∀ i j k : Fin (m + 1), i ≤ j → j ≤ k →
      0 ≤ PlanarArea.det2 (R.vertex j - R.vertex i)
        (R.vertex k - R.vertex i) :=
    det_vertex_sub_vertex_nonneg_of_cyclicCCWEdgeSort R hR
  have hradial (i j : Fin (m + 1)) (hij : i ≤ j) :
      0 ≤ PlanarArea.det2 (R.vertex i) (R.vertex j) := by
    have h := hchord 0 i j (Fin.zero_le i) hij
    rw [hv0] at h
    simpa using h
  have hsupport (i r : Fin (m + 1)) :
      0 ≤ PlanarArea.det2
        (R.vertex (finRotate (m + 1) i) - R.vertex i)
        (R.vertex r - R.vertex i) := by
    by_cases hi : i = Fin.last m
    · subst i
      have h := hchord (0 : Fin (m + 1)) r (Fin.last m)
        (Fin.zero_le r) (Fin.le_last r)
      rw [hv0] at h
      rw [finRotate_last, hv0]
      simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.zero_apply] at h ⊢
      nlinarith
    · have hrot : (finRotate (m + 1) i).val = i.val + 1 :=
        coe_finRotate_of_ne_last hi
      by_cases hri : r ≤ i
      · have h := hchord r i (finRotate (m + 1) i) hri (by
          change i.val ≤ (finRotate (m + 1) i).val
          omega)
        simp only [PlanarArea.det2, PiLp.sub_apply] at h ⊢
        nlinarith
      · have hir : finRotate (m + 1) i ≤ r := by
          change (finRotate (m + 1) i).val ≤ r.val
          change ¬r.val ≤ i.val at hri
          omega
        exact hchord i (finRotate (m + 1) i) r (by
          change i.val ≤ (finRotate (m + 1) i).val
          omega) hir
  have hsupportHull (i : Fin (m + 1)) (x : E)
      (hx : x ∈ convexHull ℝ (Set.range R.toPolygon.vertices)) :
      0 ≤ PlanarArea.det2
        (R.vertex (finRotate (m + 1) i) - R.vertex i)
        (x - R.vertex i) := by
    let e : E := R.vertex (finRotate (m + 1) i) - R.vertex i
    let a : E := R.vertex i
    have hhalf : ∀ y ∈ convexHull ℝ (Set.range R.toPolygon.vertices),
        e 0 * a 1 - e 1 * a 0 ≤ (-e 1) * y 0 + e 0 * y 1 := by
      apply convexHull_min
      · rintro y ⟨r, rfl⟩
        have h := hsupport i r
        change e 0 * a 1 - e 1 * a 0 ≤
          (-e 1) * (R.vertex r) 0 + e 0 * (R.vertex r) 1
        simp only [e, a, PlanarArea.det2, PiLp.sub_apply] at h ⊢
        ring_nf at h ⊢
        linarith
      · exact PlanarArea.convex_halfplane_ge (-e 1) (e 0)
          (e 0 * a 1 - e 1 * a 0)
    have h := hhalf x hx
    simp only [e, a, PlanarArea.det2, PiLp.sub_apply] at h ⊢
    ring_nf at h ⊢
    linarith
  have hfaceDet (i : Fin (m + 1)) :
      0 ≤ PlanarArea.det2 (R.vertex i)
        (R.vertex (finRotate (m + 1) i)) := by
    by_cases hi : i = Fin.last m
    · subst i
      rw [finRotate_last, hv0]
      simp [PlanarArea.det2]
    · exact hradial i (finRotate (m + 1) i) (by
        change i.val ≤ (finRotate (m + 1) i).val
        rw [coe_finRotate_of_ne_last hi]
        omega)
  have hscalar (u v : E) (hu : u ≠ 0)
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
  have hcover : convexHull ℝ (Set.range R.toPolygon.vertices) =
      ⋃ i : Fin (m + 1), fanTriangle R i := by
    apply Set.Subset.antisymm
    · intro x hx
      by_cases hcol : Collinear ℝ (Set.range R.toPolygon.vertices)
      · have hv0mem : (0 : E) ∈ Set.range R.toPolygon.vertices := by
          exact ⟨0, by simpa [ClosedWalk.toPolygon] using hv0⟩
        rcases (collinear_iff_of_mem hv0mem).mp hcol with ⟨u, hu⟩
        let S : Set E := ⋃ i : Fin (m + 1), segment ℝ 0 (R.vertex i)
        have hscalarSegment (p : E) (i : Fin (m + 1))
            (hp : p ∈ segment ℝ 0 (R.vertex i)) : ∃ t : ℝ, p = t • u := by
          rcases hp with ⟨a, b, ha, hb, hab, hp⟩
          rcases hu (R.vertex i) ⟨i, rfl⟩ with ⟨t, ht⟩
          refine ⟨b * t, ?_⟩
          simp only [vadd_eq_add, add_zero] at ht
          rw [ht] at hp
          simpa only [smul_zero, zero_add, smul_smul] using hp.symm
        have hSconvex : Convex ℝ S := by
          rw [convex_iff_segment_subset]
          intro p hp q hq
          rcases Set.mem_iUnion.mp hp with ⟨i, hpi⟩
          rcases Set.mem_iUnion.mp hq with ⟨j, hqj⟩
          by_cases hpq : p = q
          · subst q
            simpa using hp
          · have hpScalar := hscalarSegment p i hpi
            have hqScalar := hscalarSegment q j hqj
            have hpqcol : Collinear ℝ ({0, p, q} : Set E) := by
              rw [collinear_iff_of_mem (by simp : (0 : E) ∈ ({0, p, q} : Set E))]
              refine ⟨u, ?_⟩
              intro z hz
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl | rfl
              · exact ⟨0, by simp⟩
              · rcases hpScalar with ⟨t, ht⟩
                exact ⟨t, by simpa [vadd_eq_add] using ht⟩
              · rcases hqScalar with ⟨t, ht⟩
                exact ⟨t, by simpa [vadd_eq_add] using ht⟩
            have h0aff : (0 : E) ∈ affineSpan ℝ ({p, q} : Set E) :=
              hpqcol.mem_affineSpan_of_mem_of_ne
                (p₁ := p) (p₂ := q) (p₃ := 0) (by simp) (by simp) (by simp) hpq
            rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp h0aff with ⟨t, ht⟩
            have h0line : (0 : E) ∈ Set.range (AffineMap.lineMap p q) := ⟨t, ht⟩
            intro z hz
            rw [← insert_endpoints_openSegment ℝ p q] at hz
            rcases hz with rfl | rfl | hz
            · exact Set.mem_iUnion_of_mem i hpi
            · exact Set.mem_iUnion_of_mem j hqj
            · have hz' := openSegment_subset_union p q h0line hz
              rcases hz' with rfl | hz' | hz'
              · exact Set.mem_iUnion_of_mem i (left_mem_segment ℝ 0 (R.vertex i))
              · exact Set.mem_iUnion_of_mem i
                  ((convex_segment 0 (R.vertex i)).segment_subset hpi
                    (left_mem_segment ℝ 0 (R.vertex i))
                    (openSegment_subset_segment ℝ p 0 hz'))
              · exact Set.mem_iUnion_of_mem j
                  ((convex_segment 0 (R.vertex j)).segment_subset
                    (left_mem_segment ℝ 0 (R.vertex j)) hqj
                    (openSegment_subset_segment ℝ 0 q hz'))
        have hxS : x ∈ S := by
          apply convexHull_min (𝕜 := ℝ) (t := S) (s := Set.range R.toPolygon.vertices)
          · rintro y ⟨i, rfl⟩
            exact Set.mem_iUnion_of_mem i (right_mem_segment ℝ 0 (R.vertex i))
          · exact hSconvex
          · exact hx
        rcases Set.mem_iUnion.mp hxS with ⟨i, hxi⟩
        refine Set.mem_iUnion_of_mem i ?_
        apply segment_subset_convexHull (𝕜 := ℝ)
          (x := (0 : E)) (y := R.vertex i)
          (s := ({0, R.vertex i, R.vertex (finRotate (m + 1) i)} : Set E))
          (by simp) (by simp)
        exact hxi
      · let f : Fin (m + 1) → ℝ := fun i =>
          PlanarArea.det2 (R.vertex i) x
        by_cases hneg : ∃ k : Fin (m + 1), f k < 0
        · let N : Finset (Fin (m + 1)) := Finset.univ.filter fun k => f k < 0
          have hN : N.Nonempty := by
            rcases hneg with ⟨k, hk⟩
            exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
          let k : Fin (m + 1) := N.min' hN
          have hkN : k ∈ N := N.min'_mem hN
          have hkneg : f k < 0 := (Finset.mem_filter.mp hkN).2
          have hk0 : k ≠ 0 := by
            intro hk0
            rw [hk0] at hkneg
            simp [f, hv0, PlanarArea.det2] at hkneg
          let j : Fin (m + 1) := ⟨k.val - 1, by omega⟩
          have hjlt : j < k := by
            change k.val - 1 < k.val
            have hkpos : 0 < k.val := Fin.pos_iff_ne_zero.mpr hk0
            omega
          have hjnotneg : ¬f j < 0 := by
            intro hjneg
            have hjN : j ∈ N :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjneg⟩
            exact (not_lt_of_ge (Finset.min'_le N j hjN)) hjlt
          have hjnonneg : 0 ≤ f j := le_of_not_gt hjnotneg
          have hjLast : j ≠ Fin.last m := by
            intro hjLast
            have hklt : k.val < m + 1 := k.isLt
            have hjLastVal := congrArg Fin.val hjLast
            change k.val - 1 = m at hjLastVal
            omega
          have hnext : finRotate (m + 1) j = k := by
            apply Fin.ext
            rw [coe_finRotate_of_ne_last hjLast]
            change k.val - 1 + 1 = k.val
            have hkpos : 0 < k.val := Fin.pos_iff_ne_zero.mpr hk0
            omega
          let a : E := R.vertex j
          let b : E := R.vertex k
          let d : ℝ := PlanarArea.det2 a b
          have hdnonneg : 0 ≤ d := hradial j k hjlt.le
          have hsupp := hsupportHull j x hx
          rw [hnext] at hsupp
          have hsuppFormula :
              PlanarArea.det2 (b - a) (x - a) = f k + d - f j := by
            simp only [a, b, d, f, PlanarArea.det2, PiLp.sub_apply]
            ring
          have hdpos : 0 < d := by
            by_contra hdpos
            have hd0 : d = 0 := le_antisymm (le_of_not_gt hdpos) hdnonneg
            rw [hsuppFormula, hd0] at hsupp
            nlinarith
          let α : ℝ := PlanarArea.det2 x b / d
          let β : ℝ := PlanarArea.det2 a x / d
          have hanti : PlanarArea.det2 x b = -(f k) := by
            simp only [b, f, PlanarArea.det2]
            ring
          have hα : 0 ≤ α := by
            exact div_nonneg (by nlinarith [hkneg, hanti]) hdpos.le
          have hβ : 0 ≤ β := div_nonneg hjnonneg hdpos.le
          have hxcomb : x = α • a + β • b := by
            ext c
            fin_cases c
            · change x 0 = α * a 0 + β * b 0
              dsimp only [α, β]
              field_simp [ne_of_gt hdpos]
              dsimp only [d]
              simp only [PlanarArea.det2]
              ring
            · change x 1 = α * a 1 + β * b 1
              dsimp only [α, β]
              field_simp [ne_of_gt hdpos]
              dsimp only [d]
              simp only [PlanarArea.det2]
              ring
          have hsuppEq :
              PlanarArea.det2 (b - a) (x - a) = d * (1 - α - β) := by
            rw [hxcomb]
            simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
              PiLp.smul_apply, smul_eq_mul, d]
            ring
          have hsum : α + β ≤ 1 := by
            rw [hsuppEq] at hsupp
            nlinarith
          have hmem := PlanarArea.mem_convexHull_triple
            (a := (0 : E)) (b := a) (c := b)
            (α := 1 - α - β) (β := α) (γ := β)
            (by linarith) hα hβ (by ring)
          have hxexpr : (1 - α - β) • (0 : E) + α • a + β • b = x := by
            simpa only [smul_zero, zero_add] using hxcomb.symm
          rw [hxexpr] at hmem
          refine Set.mem_iUnion_of_mem j ?_
          rw [fanTriangle, hnext]
          exact hmem
        · have hnonneg (i : Fin (m + 1)) : 0 ≤ f i := by
            exact le_of_not_gt fun hi => hneg ⟨i, hi⟩
          by_cases hpos : ∃ j : Fin (m + 1), 0 < f j
          · let P : Finset (Fin (m + 1)) := Finset.univ.filter fun j => 0 < f j
            have hP : P.Nonempty := by
              rcases hpos with ⟨j, hj⟩
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
            let j : Fin (m + 1) := P.max' hP
            have hjP : j ∈ P := P.max'_mem hP
            have hjpos : 0 < f j := (Finset.mem_filter.mp hjP).2
            have hjLast : j ≠ Fin.last m := by
              intro hjLast
              have hsupp := hsupportHull (Fin.last m) x hx
              rw [finRotate_last, hv0] at hsupp
              have hsuppLast :
                  PlanarArea.det2 (0 - R.vertex (Fin.last m))
                    (x - R.vertex (Fin.last m)) = -(f (Fin.last m)) := by
                simp only [f, PlanarArea.det2, PiLp.sub_apply, PiLp.zero_apply]
                ring
              rw [hsuppLast] at hsupp
              rw [hjLast] at hjpos
              nlinarith
            let k : Fin (m + 1) := finRotate (m + 1) j
            have hjlt : j < k := by
              change j.val < (finRotate (m + 1) j).val
              rw [coe_finRotate_of_ne_last hjLast]
              omega
            have hknotpos : ¬0 < f k := by
              intro hkpos
              have hkP : k ∈ P :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkpos⟩
              exact (not_lt_of_ge (Finset.le_max' P k hkP)) hjlt
            have hkzero : f k = 0 := le_antisymm (le_of_not_gt hknotpos) (hnonneg k)
            let d : ℝ := PlanarArea.det2 (R.vertex j) (R.vertex k)
            have hdnonneg : 0 ≤ d := hradial j k hjlt.le
            have hsupp := hsupportHull j x hx
            change 0 ≤ PlanarArea.det2 (R.vertex k - R.vertex j)
              (x - R.vertex j) at hsupp
            have hsuppFormula :
                PlanarArea.det2 (R.vertex k - R.vertex j)
                    (x - R.vertex j) = f k + d - f j := by
              simp only [f, d, PlanarArea.det2, PiLp.sub_apply]
              ring
            have hdpos : 0 < d := by
              rw [hsuppFormula, hkzero, zero_add] at hsupp
              nlinarith
            have hvk : R.vertex k ≠ 0 := by
              intro hvk
              simp [d, hvk, PlanarArea.det2] at hdpos
            have hxkdet : PlanarArea.det2 x (R.vertex k) = 0 := by
              have hk := hkzero
              simp only [f, PlanarArea.det2] at hk ⊢
              nlinarith
            rcases hscalar (R.vertex k) x hvk hxkdet with ⟨c, hcx⟩
            have hfj : f j = c * d := by
              change PlanarArea.det2 (R.vertex j) x = c * d
              rw [hcx]
              simp only [d, PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
              ring
            have hcpos : 0 < c := by
              nlinarith
            have hcle : c ≤ 1 := by
              rw [hsuppFormula, hkzero, zero_add, hfj] at hsupp
              nlinarith
            have hxseg : x ∈ segment ℝ 0 (R.vertex k) := by
              refine ⟨1 - c, c, by linarith, hcpos.le, by ring, ?_⟩
              rw [hcx]
              simp
            refine Set.mem_iUnion_of_mem j ?_
            apply segment_subset_convexHull (𝕜 := ℝ)
              (x := (0 : E)) (y := R.vertex k)
              (s := ({0, R.vertex j, R.vertex (finRotate (m + 1) j)} : Set E))
              (by simp) (by simp [k])
            simpa only [fanTriangle] using hxseg
          · have hfzero (i : Fin (m + 1)) : f i = 0 := by
              exact le_antisymm (le_of_not_gt fun hi => hpos ⟨i, hi⟩) (hnonneg i)
            have hxzero : x = 0 := by
              by_contra hxzero
              apply hcol
              have hv0mem : (0 : E) ∈ Set.range R.toPolygon.vertices := by
                exact ⟨0, by simpa [ClosedWalk.toPolygon] using hv0⟩
              rw [collinear_iff_of_mem hv0mem]
              refine ⟨x, ?_⟩
              intro p hp
              rcases hp with ⟨i, rfl⟩
              rcases hscalar x (R.vertex i) hxzero (hfzero i) with ⟨c, hc⟩
              exact ⟨c, by simpa [ClosedWalk.toPolygon, vadd_eq_add] using hc⟩
            subst x
            refine Set.mem_iUnion_of_mem (0 : Fin (m + 1)) ?_
            rw [fanTriangle]
            exact subset_convexHull ℝ _ (by simp)
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      apply convexHull_min (𝕜 := ℝ)
        (t := convexHull ℝ (Set.range R.toPolygon.vertices))
        (s := ({0, R.vertex i, R.vertex (finRotate (m + 1) i)} : Set E))
      · rintro y (rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ ⟨0, by simpa [ClosedWalk.toPolygon] using hv0⟩
        · exact subset_convexHull ℝ _ ⟨i, rfl⟩
        · exact subset_convexHull ℝ _ ⟨finRotate (m + 1) i, rfl⟩
      · exact convex_convexHull ℝ _
      · simpa only [fanTriangle] using hxi
  have haeOrdered (i j : Fin (m + 1)) (hij : i < j) :
      MeasureTheory.AEDisjoint volume (fanTriangle R i) (fanTriangle R j) := by
    by_cases hvj : R.vertex j = 0
    · have hnull : volume (fanTriangle R j) = 0 := by
        rw [fanTriangle, hvj, PlanarArea.volume_convexHull_triangle]
        simp [PlanarArea.det2]
      exact AEDisjoint.of_null_right hnull
    · have hiLast : i ≠ Fin.last m := by
        intro hi
        subst i
        exact (not_lt_of_ge (Fin.le_last j)) hij
      have hnextLe : finRotate (m + 1) i ≤ j := by
        change (finRotate (m + 1) i).val ≤ j.val
        rw [coe_finRotate_of_ne_last hiLast]
        omega
      have hleftVertex : PlanarArea.det2 (R.vertex j) (R.vertex i) ≤ 0 := by
        have h := hradial i j hij.le
        simp only [PlanarArea.det2] at h ⊢
        nlinarith
      have hleftNext : PlanarArea.det2 (R.vertex j)
          (R.vertex (finRotate (m + 1) i)) ≤ 0 := by
        have h := hradial (finRotate (m + 1) i) j hnextLe
        simp only [PlanarArea.det2] at h ⊢
        nlinarith
      have hleft : ∀ x ∈ fanTriangle R i,
          PlanarArea.det2 (R.vertex j) x ≤ 0 := by
        intro x hx
        have h := PlanarArea.convexHull_triple_ge_of_vertices
          (a := (0 : E)) (b := R.vertex i)
          (c := R.vertex (finRotate (m + 1) i))
          (α := -(R.vertex j 1)) (β := R.vertex j 0) (γ := 0)
          (by simp) (by
            simp only [PlanarArea.det2] at hleftVertex ⊢
            nlinarith)
          (by
            simp only [PlanarArea.det2] at hleftNext ⊢
            nlinarith)
        have hx' : x ∈ convexHull ℝ
            ({0, R.vertex i, R.vertex (finRotate (m + 1) i)} : Set E) := by
          simpa only [fanTriangle] using hx
        have := h x hx'
        simp only [PlanarArea.det2] at this ⊢
        nlinarith
      have hright : ∀ x ∈ fanTriangle R j,
          0 ≤ PlanarArea.det2 (R.vertex j) x := by
        intro x hx
        have h := PlanarArea.convexHull_triple_le_of_vertices
          (a := (0 : E)) (b := R.vertex j)
          (c := R.vertex (finRotate (m + 1) j))
          (α := -(R.vertex j 1)) (β := R.vertex j 0) (γ := 0)
          (by simp) (by ring_nf; exact le_rfl) (by
            have hj := hfaceDet j
            simp only [PlanarArea.det2] at hj ⊢
            nlinarith)
        have hx' : x ∈ convexHull ℝ
            ({0, R.vertex j, R.vertex (finRotate (m + 1) j)} : Set E) := by
          simpa only [fanTriangle] using hx
        have := h x hx'
        simp only [PlanarArea.det2] at this ⊢
        nlinarith
      have hcoef : -(R.vertex j 1) ≠ 0 ∨ R.vertex j 0 ≠ 0 := by
        by_contra h
        push_neg at h
        apply hvj
        ext c
        fin_cases c
        · exact h.2
        · exact neg_eq_zero.mp h.1
      show volume (fanTriangle R i ∩ fanTriangle R j) = 0
      apply measure_mono_null (t := {x : E |
        -(R.vertex j 1) * x 0 + R.vertex j 0 * x 1 = 0})
      · rintro x ⟨hxi, hxj⟩
        have hle := hleft x hxi
        have hge := hright x hxj
        simp only [Set.mem_setOf_eq]
        have heq : PlanarArea.det2 (R.vertex j) x = 0 := le_antisymm hle hge
        simp only [PlanarArea.det2] at heq ⊢
        nlinarith
      · exact PlanarArea.volume_line hcoef
  refine ⟨⟨hfaceDet, hcover, ?_⟩⟩
  intro i j hij
  by_cases hlt : i < j
  · exact haeOrdered i j hlt
  · have hjlt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hij.symm
    exact (haeOrdered j i hjlt).symm

/-- Trap-2 probe for the support-to-fan boundary: a four-edge family with two
noncollinear directions can be cyclically sorted, and the resulting trace
satisfies the full weak support law. -/
example :
    ∃ R : ClosedWalk 4,
      R.IsCyclicCCWEdgeSort (Equiv.refl (Fin 4)) ∧
      (∀ i r : Fin 4,
        0 ≤ PlanarArea.det2
          (R.vertex (finRotate 4 i) - R.vertex i)
          (R.vertex r - R.vertex i)) ∧
      ∃ a b : Fin 4, PlanarArea.det2 (R.edge a) (R.edge b) ≠ 0 := by
  let W : ClosedWalk 4 :=
    { edge := ![!₂[(1 : ℝ), 0], !₂[0, 1], !₂[-1, 0], !₂[0, -1]]
      sum_edge_eq_zero := by
        rw [Fin.sum_univ_four]
        ext c
        fin_cases c <;>
          norm_num [Matrix.cons_val_two, Matrix.cons_val_three] }
  rcases exists_isCyclicCCWEdgeSort W with ⟨σ, hσ⟩
  let R : ClosedWalk 4 := W.sortedCompanion σ
  have hR : R.IsCyclicCCWEdgeSort (Equiv.refl (Fin 4)) := by
    rcases hσ with ⟨cut, hcut⟩
    refine ⟨cut, ?_⟩
    intro p hp
    simpa [R] using hcut p hp
  have hchord : ∀ i j k : Fin 4, i ≤ j → j ≤ k →
      0 ≤ PlanarArea.det2 (R.vertex j - R.vertex i)
        (R.vertex k - R.vertex i) :=
    det_vertex_sub_vertex_nonneg_of_cyclicCCWEdgeSort R hR
  have hsupport : ∀ i r : Fin 4,
      0 ≤ PlanarArea.det2
        (R.vertex (finRotate 4 i) - R.vertex i)
        (R.vertex r - R.vertex i) := by
    intro i r
    by_cases hi : i = Fin.last 3
    · subst i
      have hv0 : R.vertex (0 : Fin 4) = 0 := by
        change (∑ j ∈ Finset.Iio (0 : Fin 4), R.edge j) = 0
        have hz : Finset.Iio (0 : Fin 4) = ∅ := by ext j; simp
        rw [hz]
        simp
      have h := hchord (0 : Fin 4) r (Fin.last 3)
        (Fin.zero_le r) (Fin.le_last r)
      rw [hv0] at h
      rw [finRotate_last, hv0]
      simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.zero_apply] at h ⊢
      nlinarith
    · have hrot : (finRotate 4 i).val = i.val + 1 :=
        coe_finRotate_of_ne_last hi
      by_cases hri : r ≤ i
      · have h := hchord r i (finRotate 4 i) hri (by
          change i.val ≤ (finRotate 4 i).val
          omega)
        simp only [PlanarArea.det2, PiLp.sub_apply] at h ⊢
        nlinarith
      · have hir : finRotate 4 i ≤ r := by
          change (finRotate 4 i).val ≤ r.val
          change ¬r.val ≤ i.val at hri
          omega
        exact hchord i (finRotate 4 i) r (by
          change i.val ≤ (finRotate 4 i).val
          omega) hir
  refine ⟨R, hR, hsupport, σ.symm 0, σ.symm 1, ?_⟩
  simp only [R, ClosedWalk.edge_sortedCompanion, Equiv.apply_symm_apply]
  norm_num [W, PlanarArea.det2]

/-- The measure-theoretic part of the sorted-trace area bridge.  Once the
partial-sum trace is certified to be the a.e.-disjoint closed fan from its
base vertex, the triangle formula identifies its intrinsic signed area with
the ordinary area of its vertex hull. -/
private theorem signedArea_eq_hullArea_of_radialFan {n : ℕ} (R : ClosedWalk n)
    (hdet : ∀ j : Fin n,
      0 ≤ PlanarArea.det2 (R.vertex j) (R.vertex (finRotate n j)))
    (hcover : convexHull ℝ (Set.range R.toPolygon.vertices) =
      ⋃ j : Fin n,
        convexHull ℝ ({0, R.vertex j, R.vertex (finRotate n j)} : Set E))
    (hae : Pairwise fun j k : Fin n => MeasureTheory.AEDisjoint volume
      (convexHull ℝ ({0, R.vertex j, R.vertex (finRotate n j)} : Set E))
      (convexHull ℝ ({0, R.vertex k, R.vertex (finRotate n k)} : Set E))) :
    R.signedArea = hullArea R.toPolygon := by
  have hface (j : Fin n) :
      (volume (convexHull ℝ
        ({0, R.vertex j, R.vertex (finRotate n j)} : Set E))).toReal =
        PlanarArea.det2 (R.vertex j) (R.vertex (finRotate n j)) / 2 := by
    rw [PlanarArea.volume_convexHull_triangle_toReal]
    simp only [sub_zero]
    rw [abs_of_nonneg (hdet j)]
  have hmeasure :
      volume (convexHull ℝ (Set.range R.toPolygon.vertices)) =
        ∑ j : Fin n,
          volume (convexHull ℝ
            ({0, R.vertex j, R.vertex (finRotate n j)} : Set E)) := by
    calc
      volume (convexHull ℝ (Set.range R.toPolygon.vertices)) =
          volume (⋃ j : Fin n,
            convexHull ℝ ({0, R.vertex j, R.vertex (finRotate n j)} : Set E)) :=
        congrArg volume hcover
      _ = ∑' j : Fin n,
          volume (convexHull ℝ
            ({0, R.vertex j, R.vertex (finRotate n j)} : Set E)) := by
        apply measure_iUnion₀ hae
        intro j
        exact ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet.nullMeasurableSet
      _ = ∑ j : Fin n,
          volume (convexHull ℝ
            ({0, R.vertex j, R.vertex (finRotate n j)} : Set E)) := by
        simpa using (tsum_fintype (f := fun j : Fin n =>
          volume (convexHull ℝ
            ({0, R.vertex j, R.vertex (finRotate n j)} : Set E))))
  calc
    R.signedArea = signedArea R.toPolygon :=
      R.polygon_signedArea_toPolygon.symm
    _ = ∑ j : Fin n,
        PlanarArea.det2 (R.vertex j) (R.vertex (finRotate n j)) / 2 := by
      simp only [signedArea, ClosedWalk.toPolygon]
      rw [← Finset.sum_div]
      ring
    _ = ∑ j : Fin n,
        (volume (convexHull ℝ
          ({0, R.vertex j, R.vertex (finRotate n j)} : Set E))).toReal := by
      exact Finset.sum_congr rfl fun j _ => (hface j).symm
    _ = (∑ j : Fin n,
        volume (convexHull ℝ
          ({0, R.vertex j, R.vertex (finRotate n j)} : Set E))).toReal := by
      rw [ENNReal.toReal_sum]
      intro j hj
      exact PlanarArea.volume_convexHull_triangle_ne_top
        0 (R.vertex j) (R.vertex (finRotate n j))
    _ = (volume (convexHull ℝ (Set.range R.toPolygon.vertices))).toReal :=
      congrArg ENNReal.toReal hmeasure.symm
    _ = hullArea R.toPolygon := rfl

/-- A cyclic polar sort supplies the literal convex radial-fan certificate
for its partial-sum trace, including all zero and flat degeneracies. -/
private theorem exists_sortedFanCertificate {n : ℕ} (Q : ClosedWalk n)
    (σ : Equiv.Perm (Fin n)) (hσ : Q.IsCyclicCCWEdgeSort σ) :
    Nonempty (SortedFanCertificate (Q.sortedCompanion σ)) := by
  cases n with
  | zero =>
      refine ⟨⟨fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩⟩
      simp [ClosedWalk.toPolygon, fanTriangle]
  | succ n =>
      cases n with
      | zero =>
          refine ⟨⟨?_, ?_, ?_⟩⟩
          · intro i
            fin_cases i
            have hIio : Finset.Iio (0 : Fin 1) = ∅ := by
              ext j
              simp
            simp [ClosedWalk.vertex, hIio, PlanarArea.det2]
          · have hIio : Finset.Iio (0 : Fin 1) = ∅ := by
              ext j
              simp
            have hv : ∀ i : Fin 1,
                (Q.sortedCompanion σ).vertex i = 0 := by
              intro i
              fin_cases i
              simp [ClosedWalk.vertex, hIio]
            have hrange :
                Set.range (Q.sortedCompanion σ).toPolygon.vertices = {0} := by
              ext x
              simp [ClosedWalk.toPolygon, hv, eq_comm]
            have hfan : ∀ i : Fin 1,
                fanTriangle (Q.sortedCompanion σ) i = {0} := by
              intro i
              rw [fanTriangle, hv i, hv (finRotate 1 i)]
              simp
            rw [hrange, convexHull_singleton]
            simp [hfan]
          · intro i j hij
            fin_cases i
            fin_cases j
            exact (hij rfl).elim
      | succ n =>
          cases n with
          | zero =>
              let R : ClosedWalk 2 := Q.sortedCompanion σ
              have hv0 : R.vertex (0 : Fin 2) = 0 := by
                rw [ClosedWalk.vertex]
                have h : Finset.Iio (0 : Fin 2) = ∅ := by
                  ext i
                  simp
                rw [h]
                simp
              have hv1 : R.vertex (1 : Fin 2) = R.edge 0 := by
                rw [ClosedWalk.vertex]
                have h : Finset.Iio (1 : Fin 2) = {0} := by
                  ext i
                  fin_cases i <;> simp
                rw [h]
                simp
              have hrange : Set.range R.toPolygon.vertices = {0, R.edge 0} := by
                ext x
                simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro ⟨i, rfl⟩
                  fin_cases i
                  · exact Or.inl hv0
                  · exact Or.inr hv1
                · rintro (rfl | rfl)
                  · exact ⟨0, hv0.symm⟩
                  · exact ⟨1, hv1⟩
              have hfan : ∀ i : Fin 2,
                  fanTriangle R i = convexHull ℝ ({0, R.edge 0} : Set E) := by
                intro i
                fin_cases i
                · change convexHull ℝ ({0, R.vertex (0 : Fin 2),
                    R.vertex (finRotate 2 (0 : Fin 2))} : Set E) = _
                  rw [show finRotate 2 (0 : Fin 2) = 1 by decide, hv0, hv1]
                  simp
                · change convexHull ℝ ({0, R.vertex (1 : Fin 2),
                    R.vertex (finRotate 2 (1 : Fin 2))} : Set E) = _
                  rw [show finRotate 2 (1 : Fin 2) = 0 by decide, hv0, hv1]
                  simpa [convexHull_pair] using segment_symm ℝ (R.edge 0) 0
              refine ⟨⟨?_, ?_, ?_⟩⟩
              · intro i
                fin_cases i <;> simp [R, hv0, hv1, PlanarArea.det2]
              · change convexHull ℝ (Set.range R.toPolygon.vertices) =
                    ⋃ i : Fin 2, fanTriangle R i
                rw [hrange]
                simp_rw [hfan]
                apply Set.Subset.antisymm
                · intro x hx
                  exact Set.mem_iUnion_of_mem (0 : Fin 2) hx
                · intro x hx
                  rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
                  exact hi
              · have hnull :
                    volume (convexHull ℝ ({0, R.edge 0} : Set E)) = 0 := by
                  rw [show ({0, R.edge 0} : Set E) =
                      {0, R.edge 0, R.edge 0} by simp]
                  rw [PlanarArea.volume_convexHull_triangle]
                  have hdet : PlanarArea.det2 (R.edge 0 - 0) (R.edge 0 - 0) = 0 := by
                    simp only [PlanarArea.det2]
                    ring
                  rw [hdet]
                  simp
                intro i j hij
                change MeasureTheory.AEDisjoint volume (fanTriangle R i) (fanTriangle R j)
                rw [hfan i, hfan j]
                exact AEDisjoint.of_null_left hnull
          | succ n =>
              cases n with
              | zero =>
                  let R : ClosedWalk 3 := Q.sortedCompanion σ
                  have hRcyc : R.IsCyclicCCWEdgeSort (Equiv.refl (Fin 3)) := by
                    rcases hσ with ⟨k, hk⟩
                    refine ⟨k, ?_⟩
                    intro p hp
                    simpa [R] using hk p hp
                  have hz0 : Finset.Iio (0 : Fin 3) = ∅ := by
                    ext i
                    fin_cases i <;> simp
                  have hz1 : Finset.Iio (1 : Fin 3) = {0} := by
                    ext i
                    fin_cases i <;> simp
                  have hz2 : Finset.Iio (2 : Fin 3) = {0, 1} := by
                    ext i
                    fin_cases i <;> simp
                  have hv0 : R.vertex (0 : Fin 3) = 0 := by
                    rw [ClosedWalk.vertex, hz0]
                    simp
                  have vertex_one (T : ClosedWalk 3) :
                      T.vertex (1 : Fin 3) = T.edge 0 := by
                    rw [ClosedWalk.vertex, hz1, Finset.sum_singleton]
                  have vertex_two (T : ClosedWalk 3) :
                      T.vertex (2 : Fin 3) = T.edge 0 + T.edge 1 := by
                    rw [ClosedWalk.vertex, hz2,
                      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
                  have hraw (T : ClosedWalk 3) :
                      (∑ j, ∑ i ∈ Finset.Iio j,
                        PlanarArea.det2 (T.edge i) (T.edge j)) =
                        PlanarArea.det2 (T.edge 0) (T.edge 1) := by
                    rw [Fin.sum_univ_three, hz0, hz1, hz2]
                    rw [Finset.sum_empty, Finset.sum_singleton,
                      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
                    simp only [zero_add]
                    have he2 : T.edge 2 = -(T.edge 0 + T.edge 1) := by
                      have hc := T.sum_edge_eq_zero
                      rw [Fin.sum_univ_three] at hc
                      apply eq_neg_of_add_eq_zero_left
                      simpa only [add_assoc, add_comm, add_left_comm] using hc
                    rw [he2]
                    simp only [PlanarArea.det2, PiLp.neg_apply, PiLp.add_apply]
                    ring
                  have harea (T : ClosedWalk 3) :
                      T.signedArea =
                        (1 / 2 : ℝ) * PlanarArea.det2 (T.edge 0) (T.edge 1) := by
                    simp only [ClosedWalk.signedArea]
                    rw [hraw]
                  rcases hRcyc with ⟨k, hk⟩
                  let S : ClosedWalk 3 := R.permute ((finRotate 3) ^ k)
                  have hSsort : ∀ p : Fin 3 × Fin 3, p.1 < p.2 →
                      polarLEIgnoringZero (S.edge p.1) (S.edge p.2) := by
                    intro p hp
                    simpa [S] using hk p hp
                  have hdS : 0 ≤ PlanarArea.det2 (S.edge 0) (S.edge 1) := by
                    have hfan := det_vertex_finRotate_nonneg_of_linearPolarSort
                      S hSsort (1 : Fin 3)
                    rw [show finRotate 3 (1 : Fin 3) = 2 by decide,
                      vertex_one S, vertex_two S] at hfan
                    have hid : PlanarArea.det2 (S.edge 0) (S.edge 0 + S.edge 1) =
                        PlanarArea.det2 (S.edge 0) (S.edge 1) := by
                      simp only [PlanarArea.det2, PiLp.add_apply]
                      ring
                    rwa [hid] at hfan
                  have hdet : 0 ≤ PlanarArea.det2 (R.edge 0) (R.edge 1) := by
                    have hrot := R.signedArea_permute_finRotate_pow k
                    change S.signedArea = R.signedArea at hrot
                    rw [harea S, harea R] at hrot
                    nlinarith
                  have hrange : Set.range R.toPolygon.vertices =
                      {0, R.vertex 1, R.vertex 2} := by
                    ext x
                    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
                    constructor
                    · rintro ⟨i, rfl⟩
                      fin_cases i
                      · exact Or.inl hv0
                      · exact Or.inr (Or.inl rfl)
                      · exact Or.inr (Or.inr rfl)
                    · rintro (rfl | rfl | rfl)
                      · exact ⟨0, hv0.symm⟩
                      · exact ⟨1, rfl⟩
                      · exact ⟨2, rfl⟩
                  have hfull : fanTriangle R (1 : Fin 3) =
                      convexHull ℝ (Set.range R.toPolygon.vertices) := by
                    rw [fanTriangle, show finRotate 3 (1 : Fin 3) = 2 by decide,
                      hrange]
                  have hfan_subset (i : Fin 3) : fanTriangle R i ⊆
                      convexHull ℝ (Set.range R.toPolygon.vertices) := by
                    apply convexHull_min
                    · intro x hx
                      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                      rcases hx with rfl | rfl | rfl
                      · exact subset_convexHull ℝ _ ⟨0, hv0⟩
                      · exact subset_convexHull ℝ _ ⟨i, rfl⟩
                      · exact subset_convexHull ℝ _ ⟨finRotate 3 i, rfl⟩
                    · exact convex_convexHull ℝ _
                  have hnull0 : volume (fanTriangle R (0 : Fin 3)) = 0 := by
                    rw [fanTriangle, show finRotate 3 (0 : Fin 3) = 1 by decide,
                      hv0, PlanarArea.volume_convexHull_triangle]
                    simp [PlanarArea.det2]
                  have hnull2 : volume (fanTriangle R (2 : Fin 3)) = 0 := by
                    rw [fanTriangle, show finRotate 3 (2 : Fin 3) = 0 by decide,
                      hv0, PlanarArea.volume_convexHull_triangle]
                    simp [PlanarArea.det2]
                  have hnull (i : Fin 3) (hi : i ≠ 1) :
                      volume (fanTriangle R i) = 0 := by
                    fin_cases i
                    · exact hnull0
                    · exact (hi rfl).elim
                    · exact hnull2
                  change Nonempty (SortedFanCertificate R)
                  refine ⟨⟨?_, ?_, ?_⟩⟩
                  · intro i
                    fin_cases i
                    · change 0 ≤ PlanarArea.det2 (R.vertex 0) (R.vertex 1)
                      rw [hv0]
                      simp [PlanarArea.det2]
                    · change 0 ≤ PlanarArea.det2 (R.vertex 1) (R.vertex 2)
                      rw [vertex_one R, vertex_two R]
                      have hid : PlanarArea.det2 (R.edge 0) (R.edge 0 + R.edge 1) =
                          PlanarArea.det2 (R.edge 0) (R.edge 1) := by
                        simp only [PlanarArea.det2, PiLp.add_apply]
                        ring
                      rwa [hid]
                    · change 0 ≤ PlanarArea.det2 (R.vertex 2) (R.vertex 0)
                      rw [hv0]
                      simp [PlanarArea.det2]
                  · apply Set.Subset.antisymm
                    · intro x hx
                      exact Set.mem_iUnion_of_mem (1 : Fin 3) (by rwa [hfull])
                    · intro x hx
                      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
                      exact hfan_subset i hi
                  · intro i j hij
                    by_cases hi : i = 1
                    · have hj : j ≠ 1 := by
                        intro hj
                        exact hij (hi.trans hj.symm)
                      exact AEDisjoint.of_null_right (hnull j hj)
                    · exact AEDisjoint.of_null_left (hnull i hi)
              | succ n =>
                  let R : ClosedWalk (n + 4) := Q.sortedCompanion σ
                  have hR : R.IsCyclicCCWEdgeSort (Equiv.refl (Fin (n + 4))) := by
                    rcases hσ with ⟨k, hk⟩
                    refine ⟨k, ?_⟩
                    intro p hp
                    simpa [R] using hk p hp
                  change Nonempty (SortedFanCertificate R)
                  exact exists_sortedFanCertificate_of_cyclicSort R (by omega) hR

/-- A cyclically angle-sorted closed trace has signed shoelace area equal to
the ordinary Lebesgue area of the convex hull of its partial-sum vertices. -/
theorem signedArea_sortedCompanion_eq_companionArea {n : ℕ} (Q : ClosedWalk n)
    (σ : Equiv.Perm (Fin n)) (hσ : Q.IsCyclicCCWEdgeSort σ) :
    (Q.sortedCompanion σ).signedArea = Q.companionArea σ := by
  let C : SortedFanCertificate (Q.sortedCompanion σ) :=
    (exists_sortedFanCertificate Q σ hσ).some
  exact signedArea_eq_hullArea_of_radialFan (Q.sortedCompanion σ)
    C.det_nonneg C.cover C.aeDisjoint

theorem edgeSortMax {n : ℕ} (Q : ClosedWalk n) (σ : Equiv.Perm (Fin n))
    (hσ : Q.IsCyclicCCWEdgeSort σ) :
    Q.signedArea ≤ Q.companionArea σ := by
  calc
    Q.signedArea ≤ (Q.sortedCompanion σ).signedArea :=
      sortedSignedArea_max Q σ hσ
    _ = Q.companionArea σ := signedArea_sortedCompanion_eq_companionArea Q σ hσ

/-- Consecutive boundary blocks whose endpoint chords trace the convex hull.
The flattening equation says that the blocks partition one literal cyclic cut
of the original boundary order.  The block-sum equation then identifies their
resultants with a closed hull walk; no simplicity is claimed for any reversed
walk constructed from the blocks. -/
structure HullBoundaryBlockCertificate {n : ℕ}
    (F : Polygon E n) where
  blocks : List (List (Fin n))
  cut : ℕ
  flatten_eq : blocks.flatten = (List.finRange n).rotate cut
  hullWalk : ClosedWalk blocks.length
  hullEdges : List.ofFn hullWalk.edge =
    blocks.map (fun block => (block.map (edgeVec F)).sum)
  hullSort : hullWalk.IsCyclicCCWEdgeSort (Equiv.refl (Fin blocks.length))
  hullArea_eq :
    hullWalk.companionArea (Equiv.refl (Fin blocks.length)) = hullArea F

/-! ## Private finite packaging for the strict-radial B99 specialization -/

/-- A nonempty source-consecutive block of polygon edges telescopes to the
chord from its first vertex to the successor of its final source index. -/
private theorem sum_edgeVec_of_sourceChain {n : ℕ} (F : Polygon E n)
    (a : Fin n) (l : List (Fin n))
    (hchain : (a :: l).IsChain fun i j => finRotate n i = j) :
    ((a :: l).map (edgeVec F)).sum =
      F (finRotate n ((a :: l).getLast (by simp))) - F a := by
  induction l generalizing a with
  | nil => simp [edgeVec]
  | cons b l ih =>
      have hab : finRotate n a = b := hchain.rel
      have htail : (b :: l).IsChain fun i j => finRotate n i = j := hchain.tail
      rw [List.map_cons, List.sum_cons, ih b htail]
      simp only [edgeVec]
      have hlast :
          (a :: b :: l).getLast (by simp) = (b :: l).getLast (by simp) := by
        simp
      rw [hlast, hab]
      module

/-- Every cyclic cut of the literal finite source order remains chained by
the cyclic-successor permutation. -/
private theorem finRange_rotate_isChain_finRotate {n : ℕ} (hn : 0 < n) (cut : ℕ) :
    ((List.finRange n).rotate cut).IsChain fun i j => finRotate n i = j := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  apply Fin.ext
  simp only [List.length_rotate, List.length_finRange] at hi
  simp [List.getElem_rotate, finRotate_apply, Fin.add_def, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm]

/-- Every chunk produced by splitting a cyclic source cut is itself a
source-consecutive edge block. -/
private theorem isChain_finRotate_of_mem_splitBy_finRange_rotate {n : ℕ}
    (hn : 0 < n) (cut : ℕ) (r : Fin n → Fin n → Bool)
    {block : List (Fin n)}
    (hblock : block ∈ ((List.finRange n).rotate cut).splitBy r) :
    block.IsChain fun i j => finRotate n i = j := by
  let source := (List.finRange n).rotate cut
  let blocks := source.splitBy r
  have hsource : source.IsChain fun i j => finRotate n i = j :=
    finRange_rotate_isChain_finRotate hn cut
  have hflat : blocks.flatten = source := List.flatten_splitBy r source
  have hnils : [] ∉ blocks := List.nil_notMem_splitBy r source
  have hall := (List.isChain_flatten hnils).mp (by simpa [hflat] using hsource) |>.1
  simpa [finRotate_apply] using
    hall block (by simpa [blocks, source] using hblock)

/-- Consecutive chunks of a split cyclic source cut meet at literal cyclic
successor indices. -/
private theorem splitBy_finRange_rotate_boundaryChain {n : ℕ}
    (hn : 0 < n) (cut : ℕ) (r : Fin n → Fin n → Bool) :
    (((List.finRange n).rotate cut).splitBy r).IsChain fun b₁ b₂ =>
      ∀ (h₁ : b₁ ≠ []) (h₂ : b₂ ≠ []),
        finRotate n (b₁.getLast h₁) = b₂.head h₂ := by
  let source := (List.finRange n).rotate cut
  let blocks := source.splitBy r
  have hsource : source.IsChain fun i j => finRotate n i = j :=
    finRange_rotate_isChain_finRotate hn cut
  have hflat : blocks.flatten = source := List.flatten_splitBy r source
  have hnils : [] ∉ blocks := List.nil_notMem_splitBy r source
  have hbetween :=
    (List.isChain_flatten hnils).mp (by simpa [hflat] using hsource) |>.2
  have hout : blocks.IsChain (fun b₁ b₂ =>
      ∀ (h₁ : b₁ ≠ []) (h₂ : b₂ ≠ []),
        finRotate n (b₁.getLast h₁) = b₂.head h₂) := by
    refine hbetween.imp ?_
    intro b₁ b₂ hrel
    intro h₁ h₂
    simpa [finRotate_apply] using
      hrel _ (List.getLast_mem_getLast? h₁) _ (List.head_mem_head? h₂)
  simpa [blocks, source] using hout

/-- The final index of a full cyclic source cut advances to its first index. -/
private theorem finRotate_getLast_finRange_rotate_eq_head {n : ℕ}
    (hn : 0 < n) (cut : ℕ) :
    let source := (List.finRange n).rotate cut
    let hs : source ≠ [] := by
      intro h
      have h' : (List.finRange n).rotate cut = [] := h
      simpa [Nat.ne_of_gt hn] using h'
    finRotate n (source.getLast hs) = source.head hs := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  dsimp only
  let source := (List.finRange n).rotate cut
  have hs : source ≠ [] := by simp [source, Nat.ne_of_gt hn]
  rw [List.getLast_eq_getElem hs, List.head_eq_getElem_zero hs]
  apply Fin.ext
  simp only [source, List.getElem_rotate, List.length_rotate,
    List.length_finRange, List.getElem_finRange, finRotate_apply, Fin.val_add,
    Fin.val_one, Fin.val_cast]
  by_cases hn1 : n = 1
  · subst n
    simp
  · have hone : 1 < n := by omega
    have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt hone
    have h1val : (1 : Fin n).val = 1 := h1mod
    rw [h1val, Nat.zero_add]
    calc
      ((n - 1 + cut) % n + 1) % n = (n - 1 + cut + 1) % n := by
        simpa [h1mod] using (Nat.add_mod (n - 1 + cut) 1 n).symm
      _ = (cut + n) % n := by congr 1 <;> omega
      _ = cut % n := Nat.add_mod_right cut n

/-- An ordinary chain plus its closing relation yields the uniform cyclic
successor relation on `Fin l.length`. -/
private theorem isChain_rel_get_finRotate_of_wrap {α : Type*}
    {R : α → α → Prop} {l : List α} (hl : l ≠ [])
    (hchain : l.IsChain R) (hwrap : R (l.getLast hl) (l.head hl))
    (i : Fin l.length) : R (l.get i) (l.get (finRotate l.length i)) := by
  have hlenpos : 0 < l.length := List.length_pos_iff.mpr hl
  letI : NeZero l.length := ⟨Nat.ne_of_gt hlenpos⟩
  by_cases hi : i.val + 1 < l.length
  · have h := hchain.getElem i.val hi
    have hrot : finRotate l.length i = ⟨i.val + 1, hi⟩ := by
      apply Fin.ext
      simp [finRotate_apply, Fin.add_def, Nat.mod_eq_of_lt hi]
    rw [hrot]
    exact h
  · have hilast : i.val = l.length - 1 := by omega
    have hget : l.get i = l.getLast hl := by
      rw [List.getLast_eq_getElem hl]
      apply congrArg l.get
      exact Fin.ext hilast
    have hrot : finRotate l.length i = ⟨0, hlenpos⟩ := by
      apply Fin.ext
      simp only [finRotate_apply, Fin.val_add, Fin.val_one, hilast]
      by_cases hlen1 : l.length = 1
      · simp [hlen1]
      · have hone : 1 < l.length := by omega
        have h1val : (1 : Fin l.length).val = 1 := Nat.mod_eq_of_lt hone
        rw [h1val, Nat.sub_add_cancel (by omega : 1 ≤ l.length), Nat.mod_self]
    have hzero : l.get ⟨0, hlenpos⟩ = l.head hl := by
      simpa using (List.head_eq_getElem_zero hl).symm
    rw [hget, hrot, hzero]
    exact hwrap

/-- Splitting preserves the two cyclic endpoints: the final element of the
final chunk and first element of the first chunk are the source endpoints. -/
private theorem splitBy_last_getLast_first_head_rel {α : Type*}
    (r : α → α → Bool) (l : List α) (hl : l ≠ [])
    (R : α → α → Prop) (hwrap : R (l.getLast hl) (l.head hl))
    (hblocks : l.splitBy r ≠ [])
    (hlast : (l.splitBy r).getLast hblocks ≠ [])
    (hfirst : (l.splitBy r).head hblocks ≠ []) :
    R ((l.splitBy r).getLast hblocks |>.getLast hlast)
      ((l.splitBy r).head hblocks |>.head hfirst) := by
  rw [List.getLast_getLast_splitBy r hl, List.head_head_splitBy r hl]
  exact hwrap

private theorem get_ne_nil_of_nil_not_mem {α : Type*}
    (blocks : List (List α)) (hnil : [] ∉ blocks) (i : Fin blocks.length) :
    blocks.get i ≠ [] := by
  intro h
  exact hnil (h ▸ List.get_mem blocks i)

/-- Polygon whose vertices are the first source vertices of a nonempty cyclic
block partition. -/
private def blockHeadPolygon {n : ℕ} (F : Polygon E n)
    (blocks : List (List (Fin n))) (hnil : [] ∉ blocks) :
    Polygon E blocks.length :=
  ⟨fun i => F ((blocks.get i).head (get_ne_nil_of_nil_not_mem blocks hnil i))⟩

/-- If each block is source-consecutive and its last source edge advances to
the next block head, the list of block resultants is exactly the cyclic edge
list of the block-head polygon. -/
private theorem ofFn_edgeVec_blockHeadPolygon_eq_blockSums {n : ℕ}
    (F : Polygon E n) (blocks : List (List (Fin n))) (hnil : [] ∉ blocks)
    (hwithin : ∀ block ∈ blocks,
      block.IsChain fun i j => finRotate n i = j)
    (hcyclic : ∀ i : Fin blocks.length,
      finRotate n ((blocks.get i).getLast
        (get_ne_nil_of_nil_not_mem blocks hnil i)) =
      (blocks.get (finRotate blocks.length i)).head
        (get_ne_nil_of_nil_not_mem blocks hnil (finRotate blocks.length i))) :
    List.ofFn (edgeVec (blockHeadPolygon F blocks hnil)) =
      blocks.map (fun block => (block.map (edgeVec F)).sum) := by
  rw [← List.ofFn_getElem_eq_map blocks
    (fun block => (block.map (edgeVec F)).sum)]
  rw [List.ofFn_inj]
  funext i
  let block := blocks.get i
  have hbmem : block ∈ blocks := List.get_mem blocks i
  have hbne : block ≠ [] := get_ne_nil_of_nil_not_mem blocks hnil i
  have hbchain := hwithin block hbmem
  have htel := sum_edgeVec_of_sourceChain F (block.head hbne) block.tail (by
    rw [List.cons_head_tail hbne]
    exact hbchain)
  have hblock : block.head hbne :: block.tail = block := List.cons_head_tail hbne
  have htel' : (block.map (edgeVec F)).sum =
      F (finRotate n (block.getLast hbne)) - F (block.head hbne) := by
    simpa only [hblock] using htel
  change edgeVec (blockHeadPolygon F blocks hnil) i =
    (block.map (edgeVec F)).sum
  rw [htel']
  simp only [edgeVec, blockHeadPolygon]
  rw [hcyclic i]

/-- Uniform cyclic last-to-next-head relation for all chunks of a split full
source cut, including the final-to-first wrap. -/
private theorem splitBy_finRange_rotate_cyclicBoundary {n : ℕ}
    (hn : 0 < n) (cut : ℕ) (r : Fin n → Fin n → Bool) :
    let blocks := ((List.finRange n).rotate cut).splitBy r
    let hnil : [] ∉ blocks := List.nil_notMem_splitBy r _
    ∀ i : Fin blocks.length,
      finRotate n ((blocks.get i).getLast
        (get_ne_nil_of_nil_not_mem blocks hnil i)) =
      (blocks.get (finRotate blocks.length i)).head
        (get_ne_nil_of_nil_not_mem blocks hnil (finRotate blocks.length i)) := by
  dsimp only
  let source := (List.finRange n).rotate cut
  let blocks := source.splitBy r
  have hs : source ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp [source] at hlen
    omega
  have hblocks : blocks ≠ [] := List.splitBy_ne_nil.2 hs
  have hnil : [] ∉ blocks := List.nil_notMem_splitBy r source
  let R : List (Fin n) → List (Fin n) → Prop := fun b₁ b₂ =>
    ∀ (h₁ : b₁ ≠ []) (h₂ : b₂ ≠ []),
      finRotate n (b₁.getLast h₁) = b₂.head h₂
  have hchain : blocks.IsChain R := by
    simpa [blocks, source, R] using splitBy_finRange_rotate_boundaryChain hn cut r
  have hsourceWrap :
      finRotate n (source.getLast hs) = source.head hs := by
    simpa [source] using finRotate_getLast_finRange_rotate_eq_head hn cut
  have hwrap : R (blocks.getLast hblocks) (blocks.head hblocks) := by
    intro hlast hfirst
    exact splitBy_last_getLast_first_head_rel r source hs
      (fun x y => finRotate n x = y) hsourceWrap hblocks hlast hfirst
  intro i
  have hrel := isChain_rel_get_finRotate_of_wrap hblocks hchain hwrap i
  exact hrel
    (get_ne_nil_of_nil_not_mem blocks hnil i)
    (get_ne_nil_of_nil_not_mem blocks hnil (finRotate blocks.length i))

/-- The identity companion of a positive-length polygon edge walk has exactly
the original polygon's hull area; its prefix-sum vertices are merely a
translation of the source vertices. -/
private theorem companionArea_closedWalkOfPolygon_refl
    {n : ℕ} (F : Polygon E n) (hn : 0 < n) :
    (closedWalkOfPolygon F).companionArea (Equiv.refl (Fin n)) = hullArea F := by
  let Q := closedWalkOfPolygon F
  have hvertex (i : Fin n) :
      (Q.sortedCompanion (Equiv.refl (Fin n))).toPolygon.vertices i =
        F i - F ⟨0, hn⟩ := by
    simpa [Q, ClosedWalk.toPolygon, ClosedWalk.sortedCompanion,
      ClosedWalk.permute, ClosedWalk.vertex] using
        vertex_closedWalkOfPolygon F i
  have hrange :
      range (Q.sortedCompanion (Equiv.refl (Fin n))).toPolygon.vertices =
        (-F ⟨0, hn⟩) +ᵥ range F.vertices := by
    rw [Set.vadd_set_range]
    congr 1
    funext i
    rw [hvertex]
    simp only [vadd_eq_add]
    abel
  unfold ClosedWalk.companionArea hullArea
  rw [show closedWalkOfPolygon F = Q by rfl, hrange, convexHull_vadd]
  congr 1
  change volume ((fun x : E => -F ⟨0, hn⟩ + x) ''
    convexHull ℝ (range F.vertices)) = volume (convexHull ℝ (range F.vertices))
  rw [Set.image_add_left, measure_preimage_add]

/-- Area transport used by the extreme-block packaging: once the block-head
polygon has the same vertex hull as `F`, its identity companion has `F`'s
hull area. -/
private theorem companionArea_closedWalkOfPolygon_refl_eq_hullArea
    {n m : ℕ} (F : Polygon E n) (P : Polygon E m) (hm : 0 < m)
    (hhull : convexHull ℝ (range P.vertices) =
      convexHull ℝ (range F.vertices)) :
    (closedWalkOfPolygon P).companionArea (Equiv.refl (Fin m)) = hullArea F := by
  rw [companionArea_closedWalkOfPolygon_refl P hm]
  unfold hullArea
  rw [hhull]

/-- Splitting immediately before every `p`-marked element, provided the first
element is marked, makes the block heads exactly the marked source elements. -/
private theorem exists_splitBy_block_head_iff {α : Type*} (p : α → Bool)
    (l : List α) (hl : l ≠ []) (hp0 : p (l.head hl) = true) (x : α) :
    (∃ b ∈ l.splitBy (fun _ y => !p y), ∃ hb : b ≠ [], b.head hb = x) ↔
      x ∈ l ∧ p x = true := by
  let r : α → α → Bool := fun _ y => !p y
  let bs : List (List α) := l.splitBy r
  have hbs : bs ≠ [] := List.splitBy_ne_nil.2 hl
  have hflat : bs.flatten = l := List.flatten_splitBy r l
  constructor
  · rintro ⟨b, hbbs, hb, rfl⟩
    have hheadmem : b.head hb ∈ b := List.head_mem hb
    have hmeml : b.head hb ∈ l := by
      rw [← hflat]
      exact List.mem_flatten.2 ⟨b, hbbs, hheadmem⟩
    refine ⟨hmeml, ?_⟩
    have hbbs' : b ∈ bs := by simpa [bs, r] using hbbs
    obtain ⟨b0, bt, hbsEq⟩ := List.exists_cons_of_ne_nil hbs
    have hbmem : b = b0 ∨ b ∈ bt := by
      rw [hbsEq] at hbbs'
      simpa using hbbs'
    rcases hbmem with rfl | hbmem
    · have hhead := List.head_head_splitBy r hl
      have hbsEq' : l.splitBy r = b :: bt := by simpa [bs] using hbsEq
      have hfirst : b.head hb = l.head hl := by
        simpa only [hbsEq', List.head_cons] using hhead
      rw [hfirst]
      exact hp0
    · let S : List α → List α → Prop := fun a b =>
        ∃ ha : a ≠ [], ∃ hb : b ≠ [], r (a.getLast ha) (b.head hb) = false
      letI : Trans S S S := ⟨by
        intro a b c hab hbc
        rcases hab with ⟨ha, hb, _⟩
        rcases hbc with ⟨_, hc, hbc⟩
        exact ⟨ha, hc, by simpa [r] using hbc⟩⟩
      have hchain : (b0 :: bt).IsChain S := by
        rw [← hbsEq]
        simpa only [S] using List.isChain_getLast_head_splitBy r l
      have hrel : S b0 b := hchain.rel_cons hbmem
      rcases hrel with ⟨_, _, hfalse⟩
      exact Bool.eq_true_of_not_eq_false' (by simpa [S, r] using hfalse)
  · rintro ⟨hxl, hpx⟩
    have hxflat : x ∈ bs.flatten := by simpa [hflat] using hxl
    obtain ⟨b, hbbs, hxb⟩ := List.mem_flatten.mp hxflat
    have hb : b ≠ [] := by
      apply List.ne_nil_of_mem_splitBy
      simpa [bs, r] using hbbs
    refine ⟨b, ?_, hb, ?_⟩
    · simpa [bs, r] using hbbs
    · by_contra hne
      have hxtail : x ∈ b.tail := by
        obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hb
        simp only [List.head_cons, List.tail_cons] at hne ⊢
        simp only [List.mem_cons] at hxb
        exact hxb.resolve_left (Ne.symm hne)
      let R : α → α → Prop := fun a b => r a b
      letI : Trans R R R := ⟨by
        intro a b c _ hbc
        simpa [R, r] using hbc⟩
      have hbchain : b.IsChain R := by
        simpa only [R] using List.isChain_of_mem_splitBy
          (r := r) (m := b) (by simpa [bs] using hbbs)
      have hrx : R (b.head hb) x := by
        rw [← List.cons_head_tail hb] at hbchain
        exact hbchain.rel_cons hxtail
      simp [R, r, hpx] at hrx

/-- Distinct blocks of a nodup flattened partition have distinct heads; an
injective source polygon therefore gives an injective block-head polygon. -/
private theorem blockHeadPolygon_injective_of_flatten_nodup {n : ℕ}
    (F : Polygon E n) (blocks : List (List (Fin n)))
    (hnil : [] ∉ blocks) (hF : Function.Injective F.vertices)
    (hflat : blocks.flatten.Nodup) :
    Function.Injective (blockHeadPolygon F blocks hnil).vertices := by
  have hpw : blocks.Pairwise List.Disjoint := (List.nodup_flatten.mp hflat).2
  intro i j hij
  change F ((blocks.get i).head
      (get_ne_nil_of_nil_not_mem blocks hnil i)) =
    F ((blocks.get j).head
      (get_ne_nil_of_nil_not_mem blocks hnil j)) at hij
  have hhead := hF hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hijlt | hjilt
  · have hd : List.Disjoint (blocks.get i) (blocks.get j) :=
      hpw.rel_get_of_lt hijlt
    have hi : (blocks.get i).head
        (get_ne_nil_of_nil_not_mem blocks hnil i) ∈ blocks.get i :=
      List.head_mem _
    have hj : (blocks.get i).head
        (get_ne_nil_of_nil_not_mem blocks hnil i) ∈ blocks.get j := by
      rw [hhead]
      exact List.head_mem _
    exact (List.disjoint_left.mp hd hi) hj
  · have hd : List.Disjoint (blocks.get j) (blocks.get i) :=
      hpw.rel_get_of_lt hjilt
    have hj : (blocks.get j).head
        (get_ne_nil_of_nil_not_mem blocks hnil j) ∈ blocks.get j :=
      List.head_mem _
    have hi : (blocks.get j).head
        (get_ne_nil_of_nil_not_mem blocks hnil j) ∈ blocks.get i := by
      rw [← hhead]
      exact List.head_mem _
    exact (List.disjoint_left.mp hd hj) hi

/-- The heads of a split are precisely the marked source entries, provided
the first source entry is marked and the source covers the whole index type. -/
private theorem range_blockHeadPolygon_splitBy_eq_markerImage {n : ℕ}
    (F : Polygon E n) (p : Fin n → Bool) (source : List (Fin n))
    (hs : source ≠ []) (hcover : ∀ i : Fin n, i ∈ source)
    (hp0 : p (source.head hs) = true) :
    let blocks := source.splitBy (fun _ y => !p y)
    let hnil : [] ∉ blocks := List.nil_notMem_splitBy _ _
    range (blockHeadPolygon F blocks hnil).vertices =
      F.vertices '' {i | p i = true} := by
  dsimp only
  let blocks := source.splitBy (fun _ y => !p y)
  have hnil : [] ∉ blocks := List.nil_notMem_splitBy _ _
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    let block := blocks.get j
    have hbmem : block ∈ source.splitBy (fun _ y => !p y) := by
      simpa [blocks, block] using List.get_mem blocks j
    have hbne : block ≠ [] := by
      exact get_ne_nil_of_nil_not_mem blocks hnil j
    have hmarked : p (block.head hbne) = true :=
      (exists_splitBy_block_head_iff p source hs hp0 (block.head hbne)).mp
        ⟨block, hbmem, hbne, rfl⟩ |>.2
    refine ⟨block.head hbne, hmarked, ?_⟩
    rfl
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨block, hbmem, hbne, hhead⟩ :=
      (exists_splitBy_block_head_iff p source hs hp0 i).mpr
        ⟨hcover i, hi⟩
    have hbmem' : block ∈ blocks := by simpa [blocks] using hbmem
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hbmem'
    refine ⟨j, ?_⟩
    change F ((blocks.get j).head
      (get_ne_nil_of_nil_not_mem blocks hnil j)) = F i
    rw [hhead]

/-- Extreme-point specialization of the marker-image lemma.  This is purely
the finite split/head bookkeeping: all geometry is isolated in `hmark`. -/
private theorem range_blockHeadPolygon_splitBy_eq_extremePoints {n : ℕ}
    (F : Polygon E n) (p : Fin n → Bool) (source : List (Fin n))
    (hs : source ≠ []) (hcover : ∀ i : Fin n, i ∈ source)
    (hp0 : p (source.head hs) = true)
    (hmark : ∀ i : Fin n, p i = true ↔
      F i ∈ extremePoints ℝ (convexHull ℝ (range F.vertices))) :
    let blocks := source.splitBy (fun _ y => !p y)
    let hnil : [] ∉ blocks := List.nil_notMem_splitBy _ _
    range (blockHeadPolygon F blocks hnil).vertices =
      extremePoints ℝ (convexHull ℝ (range F.vertices)) := by
  dsimp only
  rw [range_blockHeadPolygon_splitBy_eq_markerImage F p source hs hcover hp0]
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (hmark i).mp hi
  · intro hx
    obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hx
    exact ⟨i, (hmark i).mpr hx, rfl⟩

/-- A split of a rotated `finRange` has nodup flatten, so it can feed the
block-head injectivity lemma without further partition bookkeeping. -/
private theorem flatten_splitBy_finRange_rotate_nodup {n : ℕ} (cut : ℕ)
    (r : Fin n → Fin n → Bool) :
    (((List.finRange n).rotate cut).splitBy r).flatten.Nodup := by
  rw [List.flatten_splitBy]
  exact List.nodup_rotate.mpr (List.nodup_finRange n)

/-- A finite family whose convex hull has nonempty planar interior contains
at least three entries.  No injectivity premise is needed for this count. -/
private theorem three_le_of_interior_convexHull_range_nonempty {m : ℕ}
    (P : Polygon E m)
    (hint : (interior (convexHull ℝ (range P.vertices))).Nonempty) :
    3 ≤ m := by
  have hspan : affineSpan ℝ (range P.vertices) = ⊤ :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hint
  have hm : 0 < m := by
    simpa using
      (AffineSubspace.card_pos_of_affineSpan_eq_top ℝ E E hspan)
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hvspan : vectorSpan ℝ (range P.vertices) = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ E E hspan
  have hle := finrank_vectorSpan_range_add_one_le ℝ P.vertices
  rw [hvspan, finrank_top, finrank_euclideanSpace, Fintype.card_fin,
    Fintype.card_fin] at hle
  simpa using hle

/-! ## Private audited geometry for the strict-radial B99 specialization -/

private def b99ExtremeOneTurnChordSupportStatement : Prop :=
  ∀ {m : ℕ} (P : Polygon E m) (o : E),
    3 ≤ m →
    Function.Injective P.vertices →
    Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)) →
    o ∈ interior (convexHull ℝ (Set.range P.vertices)) →
    (let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
        Complex.orthonormalBasisOneI.repr.symm
      let radialArg : Fin m → ℝ := fun i =>
        Complex.arg (planeComplex (NormedSpace.normalize (P i - o)))
      ∃ cut : ℕ, ∀ p q : Fin m, p < q →
        radialArg (((finRotate m) ^ cut) p) <
          radialArg (((finRotate m) ^ cut) q)) →
    ∀ i r : Fin m,
      0 ≤ PlanarArea.det2 (edgeVec P i) (P r - P i)


private theorem b99ExtremeOneTurn_chordSupport :
    b99ExtremeOneTurnChordSupportStatement := by
  classical
  rw [b99ExtremeOneTurnChordSupportStatement]
  intro m P o hm hP_injective hExtremeRange hoKint hOneTurn
  let K : Set E := convexHull ℝ (Set.range P.vertices)
  let ray : Fin m → E := fun i => P i - o
  have hvertexK (i : Fin m) : P i ∈ K := by
    dsimp only [K]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hvertexExtreme (i : Fin m) : P i ∈ extremePoints ℝ K := by
    dsimp only [K]
    rw [← hExtremeRange]
    exact ⟨i, rfl⟩
  have hray_ne (i : Fin m) : ray i ≠ 0 := by
    intro hi
    have hio : P i = o := sub_eq_zero.mp hi
    have hdisj := disjoint_interior_extremePoints K
    exact Set.disjoint_left.mp hdisj (hio ▸ hoKint) (hvertexExtreme i)
  let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm
  let direction (i : Fin m) : Circle :=
    ⟨planeComplex (NormedSpace.normalize (ray i)), by
      change planeComplex (NormedSpace.normalize (ray i)) ∈
        Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact NormedSpace.norm_normalize (hray_ne i)⟩
  let rayArg : Fin m → ℝ := fun i =>
    Complex.arg (((direction i : Circle) : ℂ))
  have hOneTurn' : ∃ cut : ℕ, ∀ p q : Fin m, p < q →
      rayArg (((finRotate m) ^ cut) p) <
        rayArg (((finRotate m) ^ cut) q) := by
    simpa only [rayArg, direction, ray, planeComplex] using hOneTurn
  obtain ⟨cut, horder⟩ := hOneTurn'
  have hrayArg_injective : Function.Injective rayArg := by
    intro i j hij
    let ρ : Equiv.Perm (Fin m) := (finRotate m) ^ cut
    let p : Fin m := ρ.symm i
    let q : Fin m := ρ.symm j
    have hpmap : ρ p = i := ρ.apply_symm_apply i
    have hqmap : ρ q = j := ρ.apply_symm_apply j
    by_contra hijIndex
    have hpq : p ≠ q := by
      intro hpq
      apply hijIndex
      rw [← hpmap, ← hqmap, hpq]
    rcases lt_or_gt_of_ne hpq with hpq | hqp
    · have hlt := horder p q hpq
      rw [show ((finRotate m) ^ cut) p = i by exact hpmap,
        show ((finRotate m) ^ cut) q = j by exact hqmap] at hlt
      exact (ne_of_lt hlt) hij
    · have hlt := horder q p hqp
      rw [show ((finRotate m) ^ cut) q = j by exact hqmap,
        show ((finRotate m) ^ cut) p = i by exact hpmap] at hlt
      exact (ne_of_gt hlt) hij
  have hdirection_injective : Function.Injective direction := by
    intro i j hij
    apply hrayArg_injective
    exact congrArg (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) hij
  have hplaneComplex_det (u v : E) :
      PlanarArea.det2 u v =
        (star (planeComplex u) * planeComplex v).im := by
    dsimp only [planeComplex]
    rw [Complex.orthonormalBasisOneI_repr_symm_apply,
      Complex.orthonormalBasisOneI_repr_symm_apply]
    simp only [PlanarArea.det2, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, zero_add, neg_mul]
    ring
  have hconj_mul_angleDiff (a b : Circle) :
      star (a : ℂ) * (b : ℂ) =
        ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
    have hab := congrArg Subtype.val
      (Circle.exp_angleDiff_mul (x := a) (y := b))
    rw [← hab]
    calc
      star (a : ℂ) *
          (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) * (a : ℂ)) =
          (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) *
            (star (a : ℂ) * (a : ℂ))) := by ring
      _ = ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
        norm_num
  have hdet_direction (i j : Fin m) :
      PlanarArea.det2 (NormedSpace.normalize (ray i))
          (NormedSpace.normalize (ray j)) =
        Real.sin (Circle.angleDiff (direction i) (direction j)) := by
    rw [hplaneComplex_det]
    change
      (star (((direction i : Circle) : ℂ)) *
        (((direction j : Circle) : ℂ))).im = _
    rw [hconj_mul_angleDiff]
    simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, Complex.sin_ofReal_re, zero_mul, zero_add,
      add_zero, mul_one]
  have hdet_scale_left (r x : E) :
      PlanarArea.det2 r x =
        ‖r‖ * PlanarArea.det2 (NormedSpace.normalize r) x := by
    conv_lhs => rw [← NormedSpace.norm_smul_normalize r]
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdet_scale_right (x r : E) :
      PlanarArea.det2 x r =
        ‖r‖ * PlanarArea.det2 x (NormedSpace.normalize r) := by
    conv_lhs => rw [← NormedSpace.norm_smul_normalize r]
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcard : 3 ≤ m := hm
  have hinjective : Function.Injective P.vertices := hP_injective
  have hextreme : Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)) :=
    hExtremeRange
  have hinterior :
      o ∈ interior (convexHull ℝ (Set.range P.vertices)) := hoKint
  have honeTurn :=
    hOneTurn
  have hAngular :
      ∀ i : Fin m,
        0 < PlanarArea.det2 (P i - o) (P (finRotate m i) - o) ∧
        ∀ k : Fin m, k ≠ i → k ≠ finRotate m i →
          ¬(0 < PlanarArea.det2 (P i - o) (P k - o) ∧
            0 < PlanarArea.det2 (P k - o)
              (P (finRotate m i) - o)) := by
    classical
    letI : NeZero m := ⟨by omega⟩
    let K : Set E := convexHull ℝ (Set.range P.vertices)
    let ray : Fin m → E := fun i => P i - o
    have hray_ne (i : Fin m) : ray i ≠ 0 := by
      intro hi
      have hPi : P i = o := sub_eq_zero.mp hi
      have hiExtreme : P i ∈ extremePoints ℝ K := by
        dsimp only [K]
        rw [← hextreme]
        exact ⟨i, rfl⟩
      have hoExtreme : o ∈ extremePoints ℝ K := hPi ▸ hiExtreme
      exact Set.disjoint_left.mp (disjoint_interior_extremePoints K)
        hinterior hoExtreme
    let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
      Complex.orthonormalBasisOneI.repr.symm
    let direction (i : Fin m) : Circle :=
      ⟨planeComplex (NormedSpace.normalize (ray i)), by
        change planeComplex (NormedSpace.normalize (ray i)) ∈
          Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact NormedSpace.norm_normalize (hray_ne i)⟩
    let radialArg : Fin m → ℝ := fun i =>
      Complex.arg ((direction i : Circle) : ℂ)
    change ∃ cut : ℕ, ∀ p q : Fin m, p < q →
      radialArg (((finRotate m) ^ cut) p) <
        radialArg (((finRotate m) ^ cut) q) at honeTurn
    obtain ⟨cut, hordered⟩ := honeTurn
    let ρ : Equiv.Perm (Fin m) := (finRotate m) ^ cut
    have harg_strict : StrictMono (fun p : Fin m => radialArg (ρ p)) := by
      intro p q hpq
      exact hordered p q hpq
    have hdir_rot_injective :
        Function.Injective (fun p : Fin m => direction (ρ p)) := by
      intro p q hpq
      apply harg_strict.injective
      exact congrArg (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) hpq
    have hrotate_comm (p : Fin m) :
        ρ (finRotate m p) = finRotate m (ρ p) := by
      dsimp only [ρ]
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        (Commute.self_pow (finRotate m) cut).eq]
    have hnegOneEqLast : (-1 : Fin m) = ⟨m - 1, by omega⟩ := by
      apply Fin.ext
      simp [Fin.val_neg', Nat.mod_eq_of_lt (by omega : 1 < m)]
    have hrotate_ne (p : Fin m) : finRotate m p ≠ p := by
      by_cases hp : p = -1
      · subst p
        have hzero : finRotate m (-1) = 0 := by
          rw [finRotate_apply]
          simp
        rw [hzero, hnegOneEqLast]
        intro h
        have hv := congrArg Fin.val h
        change 0 = m - 1 at hv
        omega
      · exact ne_of_gt ((lt_finRotate_iff_ne_neg_one p).2 hp)
    have hplaneComplex_det (u v : E) :
        PlanarArea.det2 u v =
          (star (planeComplex u) * planeComplex v).im := by
      dsimp only [planeComplex]
      rw [Complex.orthonormalBasisOneI_repr_symm_apply,
        Complex.orthonormalBasisOneI_repr_symm_apply]
      simp only [PlanarArea.det2, Complex.mul_re, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, add_zero, zero_add, neg_mul]
      ring
    have hconj_mul_angleDiff (a b : Circle) :
        star (a : ℂ) * (b : ℂ) =
          ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
      have hab := congrArg Subtype.val
        (Circle.exp_angleDiff_mul (x := a) (y := b))
      rw [← hab]
      calc
        star (a : ℂ) *
            (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) * (a : ℂ)) =
            (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) *
              (star (a : ℂ) * (a : ℂ))) := by ring
        _ = ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
          norm_num
    have hdet_direction (i j : Fin m) :
        PlanarArea.det2 (NormedSpace.normalize (ray i))
            (NormedSpace.normalize (ray j)) =
          Real.sin (Circle.angleDiff (direction i) (direction j)) := by
      rw [hplaneComplex_det]
      change
        (star (((direction i : Circle) : ℂ)) *
          (((direction j : Circle) : ℂ))).im = _
      rw [hconj_mul_angleDiff]
      simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im, Complex.sin_ofReal_re, zero_mul, zero_add,
        add_zero, mul_one]
    have hdet_ray (i j : Fin m) :
        PlanarArea.det2 (ray i) (ray j) =
          (‖ray i‖ * ‖ray j‖) *
            Real.sin (Circle.angleDiff (direction i) (direction j)) := by
      conv_lhs =>
        rw [← NormedSpace.norm_smul_normalize (ray i),
          ← NormedSpace.norm_smul_normalize (ray j)]
      rw [show PlanarArea.det2 (‖ray i‖ • NormedSpace.normalize (ray i))
            (‖ray j‖ • NormedSpace.normalize (ray j)) =
          (‖ray i‖ * ‖ray j‖) *
            PlanarArea.det2 (NormedSpace.normalize (ray i))
              (NormedSpace.normalize (ray j)) by
        simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
        ring]
      rw [hdet_direction]
    have hangle_lt_pi_of_det_pos (i j : Fin m)
        (hij : 0 < PlanarArea.det2 (ray i) (ray j)) :
        Circle.angleDiff (direction i) (direction j) < Real.pi := by
      have hnorms : 0 < ‖ray i‖ * ‖ray j‖ :=
        mul_pos (norm_pos_iff.mpr (hray_ne i))
          (norm_pos_iff.mpr (hray_ne j))
      have hmul : 0 < (‖ray i‖ * ‖ray j‖) *
          Real.sin (Circle.angleDiff (direction i) (direction j)) := by
        rwa [← hdet_ray]
      have hsin : 0 < Real.sin
          (Circle.angleDiff (direction i) (direction j)) := by
        rcases (mul_pos_iff.mp hmul) with hpos | hneg
        · exact hpos.2
        · exact (not_lt_of_ge hnorms.le hneg.1).elim
      have hlt2pi := Circle.angleDiff_lt_two_pi (direction i) (direction j)
      by_contra hpi
      have hnonpos : Real.sin
          (Circle.angleDiff (direction i) (direction j)) ≤ 0 := by
        have hsub_nonpos :
            Circle.angleDiff (direction i) (direction j) -
                2 * Real.pi ≤ 0 := by linarith
        have hnegpi_le :
            -Real.pi ≤ Circle.angleDiff (direction i) (direction j) -
              2 * Real.pi := by linarith [Real.pi_pos]
        rw [← Real.sin_periodic.sub_eq]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le hsub_nonpos hnegpi_le
      exact (not_lt_of_ge hnonpos) hsin
    have hno_closed_halfplane (v : E) (hv : v ≠ 0)
        (hside : ∀ r : Fin m, 0 ≤ PlanarArea.det2 v (ray r)) : False := by
      let g : E →L[ℝ] ℝ :=
        v 0 • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1) -
          v 1 • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0)
      have hg_apply (x : E) : g x = PlanarArea.det2 v x := by
        simp [g, PlanarArea.det2]
      have hg_ne : g ≠ 0 := by
        intro hg
        have h0 := congrArg
          (fun f : E →L[ℝ] ℝ => f (!₂[(1 : ℝ), 0])) hg
        have h1 := congrArg
          (fun f : E →L[ℝ] ℝ => f (!₂[(0 : ℝ), 1])) hg
        have hv0 : v 0 = 0 := by simpa [g] using h1
        have hv1neg : -v 1 = 0 := by simpa [g] using h0
        have hv1 : v 1 = 0 := neg_eq_zero.mp hv1neg
        apply hv
        ext c
        fin_cases c
        · exact hv0
        · exact hv1
      have hgenerators : Set.range P.vertices ⊆ {x | g o ≤ g x} := by
        rintro x ⟨r, rfl⟩
        change g o ≤ g (P r)
        rw [← sub_nonneg, ← g.map_sub, hg_apply]
        exact hside r
      have hKside : K ⊆ {x | g o ≤ g x} := by
        dsimp only [K]
        exact convexHull_min hgenerators
          (convex_halfSpace_ge g.isLinear (g o))
      have hopen : IsOpen (g '' interior K) :=
        g.isOpenMap_of_ne_zero hg_ne _ isOpen_interior
      have himageSubset : g '' interior K ⊆ Set.Ici (g o) := by
        rintro y ⟨x, hx, rfl⟩
        exact hKside (interior_subset hx)
      have hgoImage : g o ∈ g '' interior K := ⟨o, hinterior, rfl⟩
      have hgoInterior : g o ∈ interior (Set.Ici (g o)) :=
        interior_maximal himageSubset hopen hgoImage
      rw [interior_Ici, Set.mem_Ioi] at hgoInterior
      exact (lt_irrefl _ hgoInterior)
    let a : Fin m → ℝ := fun p => radialArg (ρ p)
    have ha_strict : StrictMono a := harg_strict
    have ha_mono : Monotone a := ha_strict.monotone
    have hangleDiff_eq (p q : Fin m) :
        Circle.angleDiff (direction (ρ p)) (direction (ρ q)) =
          if a p ≤ a q then a q - a p else 2 * Real.pi + a q - a p := by
      rfl
    have hdir_adj_ne (p : Fin m) :
        direction (ρ p) ≠ direction (ρ (finRotate m p)) := by
      intro hp
      have hpidx : p = finRotate m p := hdir_rot_injective hp
      exact hrotate_ne p hpidx.symm
    have honeval : ((1 : Fin m) : ℕ) = 1 := by
      change 1 % m = 1
      rw [Nat.mod_eq_of_lt (by omega)]
    have hrotate_val_of_ne_neg_one (p : Fin m) (hp : p ≠ -1) :
        ((finRotate m p : Fin m) : ℕ) = (p : ℕ) + 1 := by
      have hpval_ne : (p : ℕ) ≠ m - 1 := by
        intro hpval
        apply hp
        rw [hnegOneEqLast]
        exact Fin.ext hpval
      have hpnext : (p : ℕ) + 1 < m := by omega
      rw [finRotate_apply]
      simp only [Fin.add_def, Fin.val_mk]
      rw [honeval, Nat.mod_eq_of_lt hpnext]
    have hgap_rot (p : Fin m) :
        0 < Circle.angleDiff (direction (ρ p))
            (direction (ρ (finRotate m p))) ∧
          Circle.angleDiff (direction (ρ p))
            (direction (ρ (finRotate m p))) < Real.pi := by
      constructor
      · exact Circle.angleDiff_pos (hdir_adj_ne p)
      · by_contra hgap
        have hgap_ge : Real.pi ≤ Circle.angleDiff (direction (ρ p))
            (direction (ρ (finRotate m p))) := le_of_not_gt hgap
        have hcomplement_le :
            Circle.angleDiff (direction (ρ (finRotate m p)))
                (direction (ρ p)) ≤ Real.pi := by
          have hsum := Circle.angleDiff_add_angleDiff (hdir_adj_ne p)
          linarith
        apply hno_closed_halfplane
          (ray (ρ (finRotate m p))) (hray_ne (ρ (finRotate m p)))
        intro r
        let q : Fin m := ρ.symm r
        have hrho : ρ q = r := ρ.apply_symm_apply r
        rw [← hrho]
        have hangle_le :
            Circle.angleDiff (direction (ρ (finRotate m p)))
                (direction (ρ q)) ≤ Real.pi := by
          apply le_trans _ hcomplement_le
          by_cases hp : p = -1
          · have hs0 : finRotate m p = 0 := by
              rw [hp, finRotate_apply]
              simp
            have hsq : a (finRotate m p) ≤ a q := by
              rw [hs0]
              exact ha_mono (Fin.zero_le q)
            have hqp : a q ≤ a p := by
              have hqLast : q ≤ (-1 : Fin m) := by
                rw [hnegOneEqLast]
                change (q : ℕ) ≤ m - 1
                omega
              rw [hp]
              exact ha_mono hqLast
            have hsp : a (finRotate m p) ≤ a p := hsq.trans hqp
            rw [hangleDiff_eq, if_pos hsq, hangleDiff_eq, if_pos hsp]
            linarith
          · have hps : p < finRotate m p :=
              (lt_finRotate_iff_ne_neg_one p).2 hp
            have haps : a p < a (finRotate m p) := ha_strict hps
            by_cases hqp : q ≤ p
            · have haq : a q ≤ a p := ha_mono hqp
              have haqs : a q < a (finRotate m p) := haq.trans_lt haps
              rw [hangleDiff_eq, if_neg (not_le.mpr haqs),
                hangleDiff_eq, if_neg (not_le.mpr haps)]
              linarith
            · have hpq : (p : ℕ) < (q : ℕ) := by
                exact_mod_cast lt_of_not_ge hqp
              have hsval := hrotate_val_of_ne_neg_one p hp
              have hsq : finRotate m p ≤ q := by
                change ((finRotate m p : Fin m) : ℕ) ≤ (q : ℕ)
                omega
              have hasq : a (finRotate m p) ≤ a q := ha_mono hsq
              have haqpi := Complex.arg_le_pi
                (((direction (ρ q) : Circle) : ℂ))
              have hapneg := Complex.neg_pi_lt_arg
                (((direction (ρ p) : Circle) : ℂ))
              change a q ≤ Real.pi at haqpi
              change -Real.pi < a p at hapneg
              rw [hangleDiff_eq, if_pos hasq,
                hangleDiff_eq, if_neg (not_le.mpr haps)]
              linarith
        rw [hdet_ray]
        exact mul_nonneg
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Real.sin_nonneg_of_nonneg_of_le_pi
            (Circle.angleDiff_nonneg _ _) hangle_le)
    have hdet_pos_rot (p : Fin m) :
        0 < PlanarArea.det2 (ray (ρ p))
          (ray (ρ (finRotate m p))) := by
      rw [hdet_ray]
      exact mul_pos
        (mul_pos (norm_pos_iff.mpr (hray_ne (ρ p)))
          (norm_pos_iff.mpr (hray_ne (ρ (finRotate m p)))))
        (Real.sin_pos_of_pos_of_lt_pi (hgap_rot p).1 (hgap_rot p).2)
    have hno_third_rot (p k : Fin m) (hkp : k ≠ p)
        (hks : k ≠ finRotate m p) :
        ¬(0 < PlanarArea.det2 (ray (ρ p)) (ray (ρ k)) ∧
          0 < PlanarArea.det2 (ray (ρ k))
            (ray (ρ (finRotate m p)))) := by
      rintro ⟨hpk, hksDet⟩
      have hpk_lt_pi := hangle_lt_pi_of_det_pos (ρ p) (ρ k) hpk
      have hks_lt_pi :=
        hangle_lt_pi_of_det_pos (ρ k) (ρ (finRotate m p)) hksDet
      by_cases hp : p = -1
      · have hs0 : finRotate m p = 0 := by
          rw [hp, finRotate_apply]
          simp
        have hzero_lt_k : (0 : Fin m) < k := by
          apply lt_of_le_of_ne (Fin.zero_le k)
          intro hk0
          apply hks
          rw [hs0, hk0]
        have hk_lt_last : k < (-1 : Fin m) := by
          have hkLast : k ≤ (-1 : Fin m) := by
            rw [hnegOneEqLast]
            change (k : ℕ) ≤ m - 1
            omega
          have hkneLast : k ≠ (-1 : Fin m) := by simpa [hp] using hkp
          exact lt_of_le_of_ne hkLast hkneLast
        have hask : a (finRotate m p) < a k := by
          rw [hs0]
          exact ha_strict hzero_lt_k
        have hakp : a k < a p := by
          rw [hp]
          exact ha_strict hk_lt_last
        have hasp : a (finRotate m p) < a p := hask.trans hakp
        have hgap_pos := (hgap_rot p).1
        rw [hangleDiff_eq, if_neg (not_le.mpr hakp)] at hpk_lt_pi
        rw [hangleDiff_eq, if_neg (not_le.mpr hask)] at hks_lt_pi
        rw [hangleDiff_eq, if_neg (not_le.mpr hasp)] at hgap_pos
        linarith
      · have hps : p < finRotate m p :=
          (lt_finRotate_iff_ne_neg_one p).2 hp
        have haps : a p < a (finRotate m p) := ha_strict hps
        by_cases hkle : k ≤ p
        · have hkp_lt : k < p := lt_of_le_of_ne hkle hkp
          have hakp : a k < a p := ha_strict hkp_lt
          have haks : a k < a (finRotate m p) := hakp.trans haps
          rw [hangleDiff_eq, if_neg (not_le.mpr hakp)] at hpk_lt_pi
          rw [hangleDiff_eq, if_pos haks.le] at hks_lt_pi
          linarith
        · have hpkval : (p : ℕ) < (k : ℕ) := by
            exact_mod_cast lt_of_not_ge hkle
          have hsval := hrotate_val_of_ne_neg_one p hp
          have hsk : finRotate m p ≤ k := by
            change ((finRotate m p : Fin m) : ℕ) ≤ (k : ℕ)
            omega
          have hsk_lt : finRotate m p < k := lt_of_le_of_ne hsk hks.symm
          have hask : a (finRotate m p) < a k := ha_strict hsk_lt
          have hapk : a p < a k := haps.trans hask
          rw [hangleDiff_eq, if_pos hapk.le] at hpk_lt_pi
          rw [hangleDiff_eq, if_neg (not_le.mpr hask)] at hks_lt_pi
          linarith
    intro i
    change 0 < PlanarArea.det2 (ray i) (ray (finRotate m i)) ∧
      ∀ k : Fin m, k ≠ i → k ≠ finRotate m i →
        ¬(0 < PlanarArea.det2 (ray i) (ray k) ∧
          0 < PlanarArea.det2 (ray k) (ray (finRotate m i)))
    let p : Fin m := ρ.symm i
    have hpi : ρ p = i := ρ.apply_symm_apply i
    have hps : ρ (finRotate m p) = finRotate m i := by
      rw [hrotate_comm, hpi]
    constructor
    · simpa only [hpi, hps] using hdet_pos_rot p
    · intro k hki hks
      let q : Fin m := ρ.symm k
      have hqk : ρ q = k := ρ.apply_symm_apply k
      have hqp : q ≠ p := by
        intro hqp
        apply hki
        calc
          k = ρ q := hqk.symm
          _ = ρ p := congrArg ρ hqp
          _ = i := hpi
      have hqs : q ≠ finRotate m p := by
        intro hqs'
        apply hks
        calc
          k = ρ q := hqk.symm
          _ = ρ (finRotate m p) := congrArg ρ hqs'
          _ = finRotate m i := hps
      intro hcone
      apply hno_third_rot p q hqp hqs
      simpa only [hpi, hps, hqk] using hcone
  have hradial : ∀ i : Fin m,
      0 < PlanarArea.det2 (ray i) (ray (finRotate m i)) := by
    intro i
    simpa only [ray] using (hAngular i).1
  have hNoCone : ∀ i r : Fin m,
      ¬(0 < PlanarArea.det2 (ray i) (ray r) ∧
        0 < PlanarArea.det2 (ray r) (ray (finRotate m i))) := by
    intro i r
    by_cases hri : r = i
    · subst r
      intro hcone
      have hself : PlanarArea.det2 (ray i) (ray i) = 0 := by
        simp only [PlanarArea.det2]
        ring
      rw [hself] at hcone
      exact (lt_irrefl 0) hcone.1
    by_cases hrs : r = finRotate m i
    · subst r
      intro hcone
      have hself : PlanarArea.det2 (ray (finRotate m i))
          (ray (finRotate m i)) = 0 := by
        simp only [PlanarArea.det2]
        ring
      rw [hself] at hcone
      exact (lt_irrefl 0) hcone.2
    simpa only [ray] using (hAngular i).2 r hri hrs
  have hcramer (x u v : E) (hD : PlanarArea.det2 u v ≠ 0) :
      x = (PlanarArea.det2 x v / PlanarArea.det2 u v) • u +
        (PlanarArea.det2 u x / PlanarArea.det2 u v) • v := by
    ext c
    fin_cases c
    · change x 0 =
        (PlanarArea.det2 x v / PlanarArea.det2 u v) * u 0 +
          (PlanarArea.det2 u x / PlanarArea.det2 u v) * v 0
      field_simp [hD]
      simp only [PlanarArea.det2]
      ring
    · change x 1 =
        (PlanarArea.det2 x v / PlanarArea.det2 u v) * u 1 +
          (PlanarArea.det2 u x / PlanarArea.det2 u v) * v 1
      field_simp [hD]
      simp only [PlanarArea.det2]
      ring
  have hnot_coeff (C : Set E) (hCconvex : Convex ℝ C)
      {base x other endpoint : E}
      (hbaseC : base ∈ C) (hxC : x ∈ C) (hotherC : other ∈ C)
      (hendpoint : endpoint ∈ extremePoints ℝ C)
      (hbase_ne_endpoint : base ≠ endpoint)
      {a b : ℝ}
      (hxcomb : x - base =
        a • (other - base) + b • (endpoint - base))
      (hsum : 1 < a + b) (ha : a ≤ 0) : False := by
    have hdpos : 0 < 1 - a := by linarith
    have hbpos : 0 < b := by linarith
    have hdb : 1 - a < b := by linarith
    let y : E :=
      (1 / (1 - a)) • x + (-a / (1 - a)) • other
    have hyC : y ∈ C := by
      apply hCconvex hxC hotherC
      · exact div_nonneg zero_le_one hdpos.le
      · exact div_nonneg (neg_nonneg.mpr ha) hdpos.le
      · field_simp [ne_of_gt hdpos]
        ring
    let t : ℝ := (1 - a) / b
    have htpos : 0 < t := div_pos hdpos hbpos
    have htlt : t < 1 := (div_lt_one hbpos).2 hdb
    have hxcoord (c : Fin 2) :
        x c - base c =
          a * (other c - base c) + b * (endpoint c - base c) := by
      have h := congrArg (fun z : E => z c) hxcomb
      simpa only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] using h
    have hseg : endpoint ∈ openSegment ℝ base y := by
      refine ⟨1 - t, t, by linarith, htpos, by ring, ?_⟩
      ext c
      fin_cases c
      · change (1 - t) * base 0 + t *
          ((1 / (1 - a)) * x 0 +
            (-a / (1 - a)) * other 0) = endpoint 0
        have hc := hxcoord (0 : Fin 2)
        dsimp only [t, y]
        field_simp [ne_of_gt hdpos, ne_of_gt hbpos]
        nlinarith
      · change (1 - t) * base 1 + t *
          ((1 / (1 - a)) * x 1 +
            (-a / (1 - a)) * other 1) = endpoint 1
        have hc := hxcoord (1 : Fin 2)
        dsimp only [t, y]
        field_simp [ne_of_gt hdpos, ne_of_gt hbpos]
        nlinarith
    have hbase_eq : base = endpoint :=
      (mem_extremePoints.mp hendpoint).2 base hbaseC y hyC hseg |>.1
    exact hbase_ne_endpoint hbase_eq
  have hchord_det (base p q x : E) (A B : ℝ)
      (hxcomb : x - base =
        A • (p - base) + B • (q - base)) :
      PlanarArea.det2 (q - p) (x - p) =
        PlanarArea.det2 (p - base) (q - base) * (1 - A - B) := by
    rw [show q - p = (q - base) - (p - base) by abel,
      show x - p = (x - base) - (p - base) by abel, hxcomb]
    simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  intro i r
  let j : Fin m := finRotate m i
  let p : E := P i
  let q : E := P j
  let x : E := P r
  let u : E := p - o
  let v : E := q - o
  let D : ℝ := PlanarArea.det2 u v
  have hKconvex : Convex ℝ K := by
    dsimp only [K]
    exact convex_convexHull ℝ _
  have hpExtreme : p ∈ extremePoints ℝ K := by
    simpa only [p] using hvertexExtreme i
  have hqExtreme : q ∈ extremePoints ℝ K := by
    simpa only [q, j] using hvertexExtreme (finRotate m i)
  have hxExtreme : x ∈ extremePoints ℝ K := by
    simpa only [x] using hvertexExtreme r
  have hpK : p ∈ K := extremePoints_subset hpExtreme
  have hqK : q ∈ K := extremePoints_subset hqExtreme
  have hxK : x ∈ K := extremePoints_subset hxExtreme
  have hoK : o ∈ K := interior_subset hoKint
  have hDpos : 0 < D := by
    simpa only [D, u, v, p, q, j, ray] using hradial i
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have ho_ne_p : o ≠ p := by
    intro hop
    have hu : u = 0 := by simp [u, hop]
    have hDz : D = 0 := by simp [D, hu, PlanarArea.det2]
    exact hDne hDz
  have ho_ne_q : o ≠ q := by
    intro hoq
    have hv : v = 0 := by simp [v, hoq]
    have hDz : D = 0 := by simp [D, hv, PlanarArea.det2]
    exact hDne hDz
  change 0 ≤ PlanarArea.det2 (q - p) (x - p)
  by_contra hsupport
  have hsneg : PlanarArea.det2 (q - p) (x - p) < 0 :=
    lt_of_not_ge hsupport
  let A : ℝ := PlanarArea.det2 (x - o) v / D
  let B : ℝ := PlanarArea.det2 u (x - o) / D
  have hxcomb : x - o = A • u + B • v := by
    simpa only [A, B, D] using hcramer (x - o) u v hDne
  have hsformula : PlanarArea.det2 (q - p) (x - p) =
      D * (1 - A - B) := by
    simpa only [D, u, v] using hchord_det o p q x A B hxcomb
  have hsum : 1 < A + B := by
    rw [hsformula] at hsneg
    nlinarith
  by_cases hApos : 0 < A
  · by_cases hBpos : 0 < B
    · apply hNoCone i r
      have hleft : PlanarArea.det2 u (x - o) = B * D := by
        rw [hxcomb]
        dsimp only [D]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hright : PlanarArea.det2 (x - o) v = A * D := by
        rw [hxcomb]
        dsimp only [D]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      constructor
      · simpa only [u, x, p, ray] using
          (show 0 < PlanarArea.det2 u (x - o) by
            rw [hleft]
            exact mul_pos hBpos hDpos)
      · simpa only [v, x, q, j, ray] using
          (show 0 < PlanarArea.det2 (x - o) v by
            rw [hright]
            exact mul_pos hApos hDpos)
    · have hBle : B ≤ 0 := le_of_not_gt hBpos
      have hxcomb' : x - o =
          B • (q - o) + A • (p - o) := by
        simpa only [u, v, add_comm] using hxcomb
      exact hnot_coeff K hKconvex hoK hxK hqK hpExtreme
        ho_ne_p hxcomb' (by linarith) hBle
  · have hAle : A ≤ 0 := le_of_not_gt hApos
    have hxcomb' : x - o =
        A • (p - o) + B • (q - o) := by
      simpa only [u, v] using hxcomb
    exact hnot_coeff K hKconvex hoK hxK hpK hqExtreme
      ho_ne_q hxcomb' hsum hAle

private theorem b99ExistsRotateSublistRotate {α : Type*}
    {l source : List α} (h : l.Sublist source) (cut : ℕ) :
    ∃ inducedCut : ℕ, (l.rotate inducedCut).Sublist (source.rotate cut) := by
  rw [List.rotate_eq_drop_append_take_mod]
  have hsource : source =
      source.take (cut % source.length) ++
        source.drop (cut % source.length) := by
    exact (List.take_append_drop (cut % source.length) source).symm
  rw [hsource] at h
  obtain ⟨l₁, l₂, rfl, hl₁, hl₂⟩ := List.sublist_append_iff.mp h
  refine ⟨l₁.length, ?_⟩
  rw [List.rotate_append_length_eq]
  exact hl₂.append hl₁

private theorem b99OfFnBlockHeadPolygonSublistFlattenMap {n : ℕ}
    (F : Polygon E n) (blocks : List (List (Fin n)))
    (hnil : [] ∉ blocks) :
    (List.ofFn (blockHeadPolygon F blocks hnil).vertices).Sublist
      (blocks.flatten.map F) := by
  induction blocks with
  | nil => simp [blockHeadPolygon]
  | cons block blocks ih =>
      have hblock : block ≠ [] := by
        intro hb
        exact hnil (by simp [hb])
      have hblocks : [] ∉ blocks := by
        intro hb
        exact hnil (by simp [hb])
      obtain ⟨head, tail, rfl⟩ := List.exists_cons_of_ne_nil hblock
      rw [List.flatten_cons, List.map_append]
      rw [List.ofFn_succ]
      have hhead : List.Sublist [F head] ((head :: tail).map F) := by simp
      simpa [blockHeadPolygon] using hhead.append (ih hblocks)

private theorem b99GetElemFinRangeRotateEqFinRotatePow {n : ℕ}
    (hn : 0 < n) (cut : ℕ) (p : Fin n) :
    ((List.finRange n).rotate cut)[p.val]'(by simp [p.isLt]) =
      ((finRotate n) ^ cut) p := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  apply Fin.ext
  simp only [List.getElem_rotate, List.length_finRange, List.getElem_finRange,
    Fin.val_cast]
  induction cut generalizing p with
  | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply]
      exact Nat.mod_eq_of_lt p.isLt
  | succ cut ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ← ih (finRotate n p)]
      rw [finRotate_apply]
      simp only [Fin.val_add, Fin.val_one']
      rw [Nat.mod_add_mod]
      rw [← Nat.add_assoc p.val cut 1]
      rw [← Nat.add_mod_mod (p.val + cut) 1 n]
      congr 1
      omega

private theorem b99GetElemOfFnRotateEqFinRotatePow
    {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α)
    (cut : ℕ) (p : Fin n) :
    ((List.ofFn f).rotate cut)[p.val]'(by simp [p.isLt]) =
      f (((finRotate n) ^ cut) p) := by
  have h := congrArg f (b99GetElemFinRangeRotateEqFinRotatePow hn cut p)
  simpa only [List.ofFn_eq_map, ← List.map_rotate, List.getElem_map] using h

/-- A cyclic subsequence obtained as the heads of consecutive blocks inherits
the strict one-turn order of the source cycle. -/
private theorem b99BlockHeadPolygonOneTurnOfSourceOneTurn {n : ℕ}
    (hn : 0 < n) (F : Polygon E n) (value : E → ℝ)
    (sourceCut : ℕ) (r : Fin n → Fin n → Bool)
    (hOneTurn : ∃ cut : ℕ, ∀ p q : Fin n, p < q →
      value (F (((finRotate n) ^ cut) p)) <
        value (F (((finRotate n) ^ cut) q))) :
    let blocks := ((List.finRange n).rotate sourceCut).splitBy r
    let hnil : [] ∉ blocks := List.nil_notMem_splitBy r _
    ∃ cut : ℕ, ∀ p q : Fin blocks.length, p < q →
      value ((blockHeadPolygon F blocks hnil)
        (((finRotate blocks.length) ^ cut) p)) <
      value ((blockHeadPolygon F blocks hnil)
        (((finRotate blocks.length) ^ cut) q)) := by
  dsimp only
  obtain ⟨turnCut, horder⟩ := hOneTurn
  let source : List (Fin n) := (List.finRange n).rotate sourceCut
  let orderedSource : List (Fin n) := (List.finRange n).rotate turnCut
  let blocks : List (List (Fin n)) := source.splitBy r
  have hnil : [] ∉ blocks := List.nil_notMem_splitBy r source
  let P : Polygon E blocks.length := blockHeadPolygon F blocks hnil
  have horderedPairwise :
      (orderedSource.map F).Pairwise (fun x y => value x < value y) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < n := by simpa [orderedSource] using hi
    have hj' : j < n := by simpa [orderedSource] using hj
    have h := horder ⟨i, hi'⟩ ⟨j, hj'⟩ hij
    simp only [orderedSource, List.getElem_map]
    rw [b99GetElemFinRangeRotateEqFinRotatePow hn turnCut ⟨i, hi'⟩,
      b99GetElemFinRangeRotateEqFinRotatePow hn turnCut ⟨j, hj'⟩]
    exact h
  let heads : List E := List.ofFn P.vertices
  have hheadsSource : heads.Sublist (source.map F) := by
    have h := b99OfFnBlockHeadPolygonSublistFlattenMap F blocks hnil
    simpa only [heads, P, blocks, List.flatten_splitBy] using h
  have hsourceRotated : source ~r orderedSource := by
    dsimp only [source, orderedSource]
    exact (List.IsRotated.forall (List.finRange n) sourceCut).trans
      (List.IsRotated.forall (List.finRange n) turnCut).symm
  have hsourceVerticesRotated : source.map F ~r orderedSource.map F :=
    hsourceRotated.map F
  obtain ⟨relativeCut, hrelativeCut⟩ := hsourceVerticesRotated
  obtain ⟨inducedCut, hheadsOrdered⟩ :=
    b99ExistsRotateSublistRotate hheadsSource relativeCut
  rw [hrelativeCut] at hheadsOrdered
  have hheadsPairwise := horderedPairwise.sublist hheadsOrdered
  have hsourceNe : source ≠ [] := by simp [source, Nat.ne_of_gt hn]
  have hblocksNe : blocks ≠ [] := List.splitBy_ne_nil.2 hsourceNe
  have hm : 0 < blocks.length :=
    Nat.pos_of_ne_zero (by simpa using hblocksNe)
  change ∃ cut : ℕ, ∀ p q : Fin blocks.length, p < q →
    value (P (((finRotate blocks.length) ^ cut) p)) <
      value (P (((finRotate blocks.length) ^ cut) q))
  refine ⟨inducedCut, ?_⟩
  intro p q hpq
  rw [List.pairwise_iff_getElem] at hheadsPairwise
  have hpLen : p.val < (heads.rotate inducedCut).length := by
    simpa [heads] using p.isLt
  have hqLen : q.val < (heads.rotate inducedCut).length := by
    simpa [heads] using q.isLt
  have h := hheadsPairwise p.val q.val hpLen hqLen hpq
  have hpGet : (heads.rotate inducedCut)[p.val]'hpLen =
      P (((finRotate blocks.length) ^ inducedCut) p) := by
    simpa only [heads] using
      b99GetElemOfFnRotateEqFinRotatePow hm P.vertices inducedCut p
  have hqGet : (heads.rotate inducedCut)[q.val]'hqLen =
      P (((finRotate blocks.length) ^ inducedCut) q) := by
    simpa only [heads] using
      b99GetElemOfFnRotateEqFinRotatePow hm P.vertices inducedCut q
  rw [hpGet, hqGet] at h
  exact h

/-- **STRICT-RADIAL-FAN HULL-BLOCK CERTIFICATE (B99).**
A simple positive polygon whose consecutive rays about `o` turn strictly
counterclockwise and whose literal fan triangles are pairwise area-disjoint
admits the exact cyclic hull-block certificate.  This is the audited radial
specialization only; it does not prove the older general B91 placeholder. -/
theorem strictRadialFan_hullBoundaryBlockCertificate {n : ℕ}
    (F : Polygon E n) (o : E) (hF : IsSimplePositiveCycle F)
    (hcard : 4 ≤ n)
    (hradial : ∀ i : Fin n,
      0 < PlanarArea.det2 (F i - o) (F (finRotate n i) - o))
    (hfan : Pairwise fun i j : Fin n => MeasureTheory.AEDisjoint volume
      (convexHull ℝ ({o, F i, F (finRotate n i)} : Set E))
      (convexHull ℝ ({o, F j, F (finRotate n j)} : Set E))) :
    Nonempty (HullBoundaryBlockCertificate F) := by
  classical
  let ray : Fin n → E := fun i => F i - o
  have hray_ne (i : Fin n) : ray i ≠ 0 := by
    intro hi
    have h := hradial i
    rw [show F i - o = ray i by rfl, hi] at h
    simp [PlanarArea.det2] at h
  let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm
  let direction (i : Fin n) : Circle :=
    ⟨planeComplex (NormedSpace.normalize (ray i)), by
      change planeComplex (NormedSpace.normalize (ray i)) ∈
        Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact NormedSpace.norm_normalize (hray_ne i)⟩
  have hplaneComplex_det (u v : E) :
      PlanarArea.det2 u v =
        (star (planeComplex u) * planeComplex v).im := by
    dsimp only [planeComplex]
    rw [Complex.orthonormalBasisOneI_repr_symm_apply,
      Complex.orthonormalBasisOneI_repr_symm_apply]
    simp only [PlanarArea.det2, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, zero_add, neg_mul]
    ring
  have hconj_mul_angleDiff (a b : Circle) :
      star (a : ℂ) * (b : ℂ) =
        ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
    have hab := congrArg Subtype.val
      (Circle.exp_angleDiff_mul (x := a) (y := b))
    rw [← hab]
    calc
      star (a : ℂ) *
          (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) * (a : ℂ)) =
          (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) *
            (star (a : ℂ) * (a : ℂ))) := by ring
      _ = ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
        norm_num
  have hdet_direction (i j : Fin n) :
      PlanarArea.det2 (NormedSpace.normalize (ray i))
          (NormedSpace.normalize (ray j)) =
        Real.sin (Circle.angleDiff (direction i) (direction j)) := by
    rw [hplaneComplex_det]
    change
      (star (((direction i : Circle) : ℂ)) *
        (((direction j : Circle) : ℂ))).im = _
    rw [hconj_mul_angleDiff]
    simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, Complex.sin_ofReal_re, zero_mul, zero_add,
      add_zero, mul_one]
  have hnormalize_pos (i : Fin n) :
      0 < PlanarArea.det2 (NormedSpace.normalize (ray i))
        (NormedSpace.normalize (ray (finRotate n i))) := by
    have h := hradial i
    change 0 < PlanarArea.det2 (ray i) (ray (finRotate n i)) at h
    have hiNorm : 0 < ‖ray i‖ := norm_pos_iff.mpr (hray_ne i)
    have hnNorm : 0 < ‖ray (finRotate n i)‖ :=
      norm_pos_iff.mpr (hray_ne (finRotate n i))
    have heq :
        PlanarArea.det2 (NormedSpace.normalize (ray i))
            (NormedSpace.normalize (ray (finRotate n i))) =
          ‖ray i‖⁻¹ * ‖ray (finRotate n i)‖⁻¹ *
            PlanarArea.det2 (ray i) (ray (finRotate n i)) := by
      simp only [NormedSpace.normalize, PlanarArea.det2, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [heq]
    exact mul_pos (mul_pos (inv_pos.mpr hiNorm) (inv_pos.mpr hnNorm)) h
  have hsin_pos (i : Fin n) :
      0 < Real.sin (Circle.angleDiff (direction i)
        (direction (finRotate n i))) := by
    rw [← hdet_direction]
    exact hnormalize_pos i
  have hangle_pos (i : Fin n) :
      0 < Circle.angleDiff (direction i) (direction (finRotate n i)) := by
    apply Circle.angleDiff_pos
    intro hsame
    have hs := hsin_pos i
    rw [hsame] at hs
    have hz : Circle.angleDiff (direction (finRotate n i))
        (direction (finRotate n i)) = 0 := by
      simp [Circle.angleDiff]
    rw [hz, Real.sin_zero] at hs
    exact (lt_irrefl 0 hs)
  have hangle_lt_pi (i : Fin n) :
      Circle.angleDiff (direction i) (direction (finRotate n i)) < Real.pi := by
    have hlt2pi := Circle.angleDiff_lt_two_pi
      (direction i) (direction (finRotate n i))
    by_contra hpi
    have hnonpos : Real.sin
        (Circle.angleDiff (direction i) (direction (finRotate n i))) ≤ 0 := by
      have hsub_nonpos :
          Circle.angleDiff (direction i) (direction (finRotate n i)) -
              2 * Real.pi ≤ 0 := by linarith
      have hnegpi_le :
          -Real.pi ≤
            Circle.angleDiff (direction i) (direction (finRotate n i)) -
              2 * Real.pi := by linarith [Real.pi_pos]
      rw [← Real.sin_periodic.sub_eq]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le hsub_nonpos hnegpi_le
    exact (not_lt_of_ge hnonpos) (hsin_pos i)
  have hstrictTriangle (u v : E) (hD : 0 < PlanarArea.det2 u v) :
      let a : E → ℝ := fun z =>
        PlanarArea.det2 (z - o) v / PlanarArea.det2 u v
      let b : E → ℝ := fun z =>
        PlanarArea.det2 u (z - o) / PlanarArea.det2 u v
      let S : Set E := {z | 0 < a z ∧ 0 < b z ∧ a z + b z < 1}
      IsOpen S ∧ S ⊆ convexHull ℝ ({o, o + u, o + v} : Set E) := by
    dsimp only
    constructor
    · have haCont : Continuous (fun z : E =>
          PlanarArea.det2 (z - o) v / PlanarArea.det2 u v) := by
        unfold PlanarArea.det2
        fun_prop
      have hbCont : Continuous (fun z : E =>
          PlanarArea.det2 u (z - o) / PlanarArea.det2 u v) := by
        unfold PlanarArea.det2
        fun_prop
      have hA : IsOpen {z : E |
          0 < PlanarArea.det2 (z - o) v / PlanarArea.det2 u v} :=
        isOpen_lt continuous_const haCont
      have hB : IsOpen {z : E |
          0 < PlanarArea.det2 u (z - o) / PlanarArea.det2 u v} :=
        isOpen_lt continuous_const hbCont
      have hAB : IsOpen {z : E |
          PlanarArea.det2 (z - o) v / PlanarArea.det2 u v +
            PlanarArea.det2 u (z - o) / PlanarArea.det2 u v < 1} :=
        isOpen_lt (haCont.add hbCont) continuous_const
      exact hA.inter (hB.inter hAB)
    · intro x hx
      rcases hx with ⟨ha, hb, hab⟩
      let z : E := x - o
      let d : ℝ := PlanarArea.det2 u v
      let a : ℝ := PlanarArea.det2 z v / d
      let b : ℝ := PlanarArea.det2 u z / d
      have hd : 0 < d := hD
      have ha' : 0 ≤ a := ha.le
      have hb' : 0 ≤ b := hb.le
      have hc' : 0 ≤ 1 - a - b := by linarith
      have hrepr : z = a • u + b • v := by
        ext c
        fin_cases c
        · change z 0 = a * u 0 + b * v 0
          dsimp only [a, b]
          field_simp [ne_of_gt hd]
          dsimp only [d]
          simp only [PlanarArea.det2]
          ring
        · change z 1 = a * u 1 + b * v 1
          dsimp only [a, b]
          field_simp [ne_of_gt hd]
          dsimp only [d]
          simp only [PlanarArea.det2]
          ring
      have hmem := PlanarArea.mem_convexHull_triple
        (a := o) (b := o + u) (c := o + v)
        (α := 1 - a - b) (β := a) (γ := b)
        hc' ha' hb' (by ring)
      have heq :
          (1 - a - b) • o + a • (o + u) + b • (o + v) = x := by
        calc
          _ = o + (a • u + b • v) := by module
          _ = o + z := by rw [hrepr]
          _ = x := by dsimp only [z]; module
      rw [heq] at hmem
      exact hmem
  have hsharedCone_impossible (ui vi uj vj x : E)
      (hDi : 0 < PlanarArea.det2 ui vi)
      (hDj : 0 < PlanarArea.det2 uj vj)
      (hxi : 0 < PlanarArea.det2 ui x ∧ 0 < PlanarArea.det2 x vi)
      (hxj : 0 < PlanarArea.det2 uj x ∧ 0 < PlanarArea.det2 x vj)
      (hae : AEDisjoint volume
        (convexHull ℝ ({o, o + ui, o + vi} : Set E))
        (convexHull ℝ ({o, o + uj, o + vj} : Set E))) : False := by
    let ai : ℝ := PlanarArea.det2 x vi / PlanarArea.det2 ui vi
    let bi : ℝ := PlanarArea.det2 ui x / PlanarArea.det2 ui vi
    let aj : ℝ := PlanarArea.det2 x vj / PlanarArea.det2 uj vj
    let bj : ℝ := PlanarArea.det2 uj x / PlanarArea.det2 uj vj
    have hai : 0 < ai := div_pos hxi.2 hDi
    have hbi : 0 < bi := div_pos hxi.1 hDi
    have haj : 0 < aj := div_pos hxj.2 hDj
    have hbj : 0 < bj := div_pos hxj.1 hDj
    let t : ℝ := (ai + bi + aj + bj + 1)⁻¹
    have hden : 0 < ai + bi + aj + bj + 1 := by positivity
    have ht : 0 < t := inv_pos.mpr hden
    have hti : t * (ai + bi) < 1 := by
      rw [show t = 1 / (ai + bi + aj + bj + 1) by simp [t]]
      rw [div_mul_eq_mul_div, div_lt_one hden]
      linarith
    have htj : t * (aj + bj) < 1 := by
      rw [show t = 1 / (ai + bi + aj + bj + 1) by simp [t]]
      rw [div_mul_eq_mul_div, div_lt_one hden]
      linarith
    let p : E := o + t • x
    let Si : Set E := {z |
      0 < PlanarArea.det2 (z - o) vi / PlanarArea.det2 ui vi ∧
      0 < PlanarArea.det2 ui (z - o) / PlanarArea.det2 ui vi ∧
      PlanarArea.det2 (z - o) vi / PlanarArea.det2 ui vi +
        PlanarArea.det2 ui (z - o) / PlanarArea.det2 ui vi < 1}
    let Sj : Set E := {z |
      0 < PlanarArea.det2 (z - o) vj / PlanarArea.det2 uj vj ∧
      0 < PlanarArea.det2 uj (z - o) / PlanarArea.det2 uj vj ∧
      PlanarArea.det2 (z - o) vj / PlanarArea.det2 uj vj +
        PlanarArea.det2 uj (z - o) / PlanarArea.det2 uj vj < 1}
    have hSi := hstrictTriangle ui vi hDi
    have hSj := hstrictTriangle uj vj hDj
    change IsOpen Si ∧ Si ⊆ _ at hSi
    change IsOpen Sj ∧ Sj ⊆ _ at hSj
    have hpSi : p ∈ Si := by
      change 0 < PlanarArea.det2 (p - o) vi / PlanarArea.det2 ui vi ∧
        0 < PlanarArea.det2 ui (p - o) / PlanarArea.det2 ui vi ∧
        PlanarArea.det2 (p - o) vi / PlanarArea.det2 ui vi +
          PlanarArea.det2 ui (p - o) / PlanarArea.det2 ui vi < 1
      have hpa : PlanarArea.det2 (p - o) vi / PlanarArea.det2 ui vi =
          t * ai := by
        dsimp only [p, ai]
        simp only [add_sub_cancel_left, PlanarArea.det2, PiLp.smul_apply,
          smul_eq_mul]
        field_simp [ne_of_gt hDi]
      have hpb : PlanarArea.det2 ui (p - o) / PlanarArea.det2 ui vi =
          t * bi := by
        dsimp only [p, bi]
        simp only [add_sub_cancel_left, PlanarArea.det2, PiLp.smul_apply,
          smul_eq_mul]
        field_simp [ne_of_gt hDi]
      rw [hpa, hpb]
      exact ⟨mul_pos ht hai, mul_pos ht hbi, by nlinarith⟩
    have hpSj : p ∈ Sj := by
      change 0 < PlanarArea.det2 (p - o) vj / PlanarArea.det2 uj vj ∧
        0 < PlanarArea.det2 uj (p - o) / PlanarArea.det2 uj vj ∧
        PlanarArea.det2 (p - o) vj / PlanarArea.det2 uj vj +
          PlanarArea.det2 uj (p - o) / PlanarArea.det2 uj vj < 1
      have hpa : PlanarArea.det2 (p - o) vj / PlanarArea.det2 uj vj =
          t * aj := by
        dsimp only [p, aj]
        simp only [add_sub_cancel_left, PlanarArea.det2, PiLp.smul_apply,
          smul_eq_mul]
        field_simp [ne_of_gt hDj]
      have hpb : PlanarArea.det2 uj (p - o) / PlanarArea.det2 uj vj =
          t * bj := by
        dsimp only [p, bj]
        simp only [add_sub_cancel_left, PlanarArea.det2, PiLp.smul_apply,
          smul_eq_mul]
        field_simp [ne_of_gt hDj]
      rw [hpa, hpb]
      exact ⟨mul_pos ht haj, mul_pos ht hbj, by nlinarith⟩
    have hpos : 0 < volume (Si ∩ Sj) :=
      (hSi.1.inter hSj.1).measure_pos volume ⟨p, hpSi, hpSj⟩
    have hnull : volume (Si ∩ Sj) = 0 :=
      measure_mono_null (inter_subset_inter hSi.2 hSj.2) hae.eq
    exact (ne_of_gt hpos) hnull
  have hcommonStartOverlap (u vi vj : E)
      (hui : 0 < PlanarArea.det2 u vi)
      (huj : 0 < PlanarArea.det2 u vj) :
      ∃ x : E,
        (0 < PlanarArea.det2 u x ∧ 0 < PlanarArea.det2 x vi) ∧
        (0 < PlanarArea.det2 u x ∧ 0 < PlanarArea.det2 x vj) := by
    let q : ℝ := PlanarArea.det2 vi vj
    by_cases hq : 0 ≤ q
    · refine ⟨u + vi, ?_⟩
      have hux : PlanarArea.det2 u (u + vi) =
          PlanarArea.det2 u vi := by
        simp only [PlanarArea.det2, PiLp.add_apply]
        ring
      have hxvi : PlanarArea.det2 (u + vi) vi =
          PlanarArea.det2 u vi := by
        simp only [PlanarArea.det2, PiLp.add_apply]
        ring
      have hxvj : PlanarArea.det2 (u + vi) vj =
          PlanarArea.det2 u vj + q := by
        dsimp only [q]
        simp only [PlanarArea.det2, PiLp.add_apply]
        ring
      rw [hux, hxvi, hxvj]
      exact ⟨⟨hui, hui⟩, hui, by linarith⟩
    · have hqneg : q < 0 := lt_of_not_ge hq
      let dj : ℝ := PlanarArea.det2 u vj
      let ε : ℝ := dj / (-2 * q)
      have hden : 0 < -2 * q :=
        mul_pos_of_neg_of_neg (by norm_num) hqneg
      have hdj : 0 < dj := huj
      have hε : 0 < ε := div_pos hdj hden
      refine ⟨u + ε • vi, ?_⟩
      have hux : PlanarArea.det2 u (u + ε • vi) =
          ε * PlanarArea.det2 u vi := by
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hxvi : PlanarArea.det2 (u + ε • vi) vi =
          PlanarArea.det2 u vi := by
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hxvj : PlanarArea.det2 (u + ε • vi) vj = dj / 2 := by
        have hq0 : q ≠ 0 := ne_of_lt hqneg
        rw [show PlanarArea.det2 (u + ε • vi) vj =
            PlanarArea.det2 u vj + ε * q by
          dsimp only [q]
          simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]
          ring]
        dsimp only [ε, dj]
        field_simp
        ring
      rw [hux, hxvi, hxvj]
      exact ⟨⟨mul_pos hε hui, hui⟩, mul_pos hε hui, by positivity⟩
  have hdet_scale_left (r x : E) :
      PlanarArea.det2 r x =
        ‖r‖ * PlanarArea.det2 (NormedSpace.normalize r) x := by
    conv_lhs => rw [← NormedSpace.norm_smul_normalize r]
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdet_scale_right (x r : E) :
      PlanarArea.det2 x r =
        ‖r‖ * PlanarArea.det2 x (NormedSpace.normalize r) := by
    conv_lhs => rw [← NormedSpace.norm_smul_normalize r]
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring
  let openCone (i : Fin n) : Set E := {x |
    0 < PlanarArea.det2 (ray i) x ∧
      0 < PlanarArea.det2 x (ray (finRotate n i))}
  have hopenCone_disjoint : Pairwise fun i j : Fin n =>
      Disjoint (openCone i) (openCone j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    apply hsharedCone_impossible
      (ray i) (ray (finRotate n i))
      (ray j) (ray (finRotate n j)) x
      (by simpa only [ray] using hradial i)
      (by simpa only [ray] using hradial j)
      hxi hxj
    have hpoint (k : Fin n) : o + ray k = F k := by
      dsimp only [ray]
      module
    simpa only [hpoint] using hfan hij
  have hdirection_injective : Function.Injective direction := by
    intro i j hd
    by_contra hij
    have hcoe := congrArg Subtype.val hd
    change planeComplex (NormedSpace.normalize (ray i)) =
      planeComplex (NormedSpace.normalize (ray j)) at hcoe
    have hnormeq : NormedSpace.normalize (ray i) =
        NormedSpace.normalize (ray j) := planeComplex.injective hcoe
    have hjpos := hnormalize_pos j
    rw [← hnormeq] at hjpos
    obtain ⟨x, hxi, hxj⟩ := hcommonStartOverlap
      (NormedSpace.normalize (ray i))
      (NormedSpace.normalize (ray (finRotate n i)))
      (NormedSpace.normalize (ray (finRotate n j)))
      (hnormalize_pos i) hjpos
    have hxiRaw : x ∈ openCone i := by
      change 0 < PlanarArea.det2 (ray i) x ∧
        0 < PlanarArea.det2 x (ray (finRotate n i))
      constructor
      · rw [hdet_scale_left]
        exact mul_pos (norm_pos_iff.mpr (hray_ne i)) hxi.1
      · rw [hdet_scale_right]
        exact mul_pos (norm_pos_iff.mpr (hray_ne (finRotate n i))) hxi.2
    have hxjRaw : x ∈ openCone j := by
      change 0 < PlanarArea.det2 (ray j) x ∧
        0 < PlanarArea.det2 x (ray (finRotate n j))
      constructor
      · rw [hdet_scale_left, ← hnormeq]
        exact mul_pos (norm_pos_iff.mpr (hray_ne j)) hxj.1
      · rw [hdet_scale_right]
        exact mul_pos (norm_pos_iff.mpr (hray_ne (finRotate n j))) hxj.2
    exact Set.disjoint_left.mp (hopenCone_disjoint hij) hxiRaw hxjRaw
  have hsmallPerturb (a b p q : ℝ) (ha : 0 < a) (hb : 0 < b) :
      ∃ ε : ℝ, 0 < ε ∧ 0 < a + ε * p ∧ 0 < b + ε * q := by
    let ep : ℝ := if p < 0 then a / (-2 * p) else 1
    let eq : ℝ := if q < 0 then b / (-2 * q) else 1
    have hep : 0 < ep := by
      dsimp only [ep]
      split_ifs with hp
      · exact div_pos ha (mul_pos_of_neg_of_neg (by norm_num) hp)
      · norm_num
    have heq : 0 < eq := by
      dsimp only [eq]
      split_ifs with hq
      · exact div_pos hb (mul_pos_of_neg_of_neg (by norm_num) hq)
      · norm_num
    let ε := min ep eq
    have hε : 0 < ε := lt_min hep heq
    refine ⟨ε, hε, ?_, ?_⟩
    · by_cases hp : p < 0
      · have hεep : ε ≤ ep := min_le_left _ _
        have hpcalc : a + ep * p = a / 2 := by
          dsimp only [ep]
          rw [if_pos hp]
          field_simp [ne_of_lt hp]
          ring
        nlinarith
      · have hp0 : 0 ≤ p := le_of_not_gt hp
        nlinarith
    · by_cases hq : q < 0
      · have hεeq : ε ≤ eq := min_le_right _ _
        have hqcalc : b + eq * q = b / 2 := by
          dsimp only [eq]
          rw [if_pos hq]
          field_simp [ne_of_lt hq]
          ring
        nlinarith
      · have hq0 : 0 ≤ q := le_of_not_gt hq
        nlinarith
  have hno_ray_inside (i k : Fin n) (hik : i ≠ k) :
      NormedSpace.normalize (ray k) ∉ openCone i := by
    intro hk
    let u : E := NormedSpace.normalize (ray k)
    let w : E := NormedSpace.normalize (ray (finRotate n k))
    let a : ℝ := PlanarArea.det2 (ray i) u
    let b : ℝ := PlanarArea.det2 u (ray (finRotate n i))
    let p : ℝ := PlanarArea.det2 (ray i) w
    let q : ℝ := PlanarArea.det2 w (ray (finRotate n i))
    have ha : 0 < a := hk.1
    have hb : 0 < b := hk.2
    obtain ⟨ε, hε, hfirst, hsecond⟩ := hsmallPerturb a b p q ha hb
    let x : E := u + ε • w
    have hxi : x ∈ openCone i := by
      change 0 < PlanarArea.det2 (ray i) x ∧
        0 < PlanarArea.det2 x (ray (finRotate n i))
      have hleft : PlanarArea.det2 (ray i) x = a + ε * p := by
        dsimp only [x, a, p]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hright : PlanarArea.det2 x (ray (finRotate n i)) =
          b + ε * q := by
        dsimp only [x, b, q]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      rw [hleft, hright]
      exact ⟨hfirst, hsecond⟩
    have hxk : x ∈ openCone k := by
      change 0 < PlanarArea.det2 (ray k) x ∧
        0 < PlanarArea.det2 x (ray (finRotate n k))
      have hnorm := hnormalize_pos k
      have hux : PlanarArea.det2 u x =
          ε * PlanarArea.det2 u w := by
        dsimp only [x]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hxw : PlanarArea.det2 x w = PlanarArea.det2 u w := by
        dsimp only [x]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      constructor
      · rw [hdet_scale_left, hux]
        exact mul_pos (norm_pos_iff.mpr (hray_ne k)) (mul_pos hε hnorm)
      · rw [hdet_scale_right, hxw]
        exact mul_pos
          (norm_pos_iff.mpr (hray_ne (finRotate n k))) hnorm
    exact Set.disjoint_left.mp (hopenCone_disjoint hik) hxi hxk
  let rayArg : Fin n → ℝ := fun i => Complex.arg (direction i)
  have hrayArg_injective : Function.Injective rayArg := by
    intro i j hij
    apply hdirection_injective
    exact Circle.injective_arg hij
  have hinside_of_angleDiff (i k : Fin n)
      (hik_pos : 0 < Circle.angleDiff (direction i) (direction k))
      (hik_lt : Circle.angleDiff (direction i) (direction k) < Real.pi)
      (hkn_pos : 0 < Circle.angleDiff (direction k)
        (direction (finRotate n i)))
      (hkn_lt : Circle.angleDiff (direction k)
        (direction (finRotate n i)) < Real.pi) :
      NormedSpace.normalize (ray k) ∈ openCone i := by
    change 0 < PlanarArea.det2 (ray i) (NormedSpace.normalize (ray k)) ∧
      0 < PlanarArea.det2 (NormedSpace.normalize (ray k))
        (ray (finRotate n i))
    constructor
    · rw [hdet_scale_left, hdet_direction]
      exact mul_pos (norm_pos_iff.mpr (hray_ne i))
        (Real.sin_pos_of_pos_of_lt_pi hik_pos hik_lt)
    · rw [hdet_scale_right, hdet_direction]
      exact mul_pos (norm_pos_iff.mpr (hray_ne (finRotate n i)))
        (Real.sin_pos_of_pos_of_lt_pi hkn_pos hkn_lt)
  have hinside_of_circular_between (i k : Fin n)
      (hk : if rayArg i < rayArg (finRotate n i) then
          rayArg i < rayArg k ∧ rayArg k < rayArg (finRotate n i)
        else
          rayArg i < rayArg k ∨ rayArg k < rayArg (finRotate n i)) :
      NormedSpace.normalize (ray k) ∈ openCone i := by
    by_cases hnonwrap : rayArg i < rayArg (finRotate n i)
    · rw [if_pos hnonwrap] at hk
      have hδeq : Circle.angleDiff (direction i)
          (direction (finRotate n i)) =
          rayArg (finRotate n i) - rayArg i := by
        rw [Circle.angleDiff, if_pos (le_of_lt hnonwrap)]
      have hikeq : Circle.angleDiff (direction i) (direction k) =
          rayArg k - rayArg i := by
        rw [Circle.angleDiff, if_pos (le_of_lt hk.1)]
      have hkneq : Circle.angleDiff (direction k)
          (direction (finRotate n i)) =
          rayArg (finRotate n i) - rayArg k := by
        rw [Circle.angleDiff, if_pos (le_of_lt hk.2)]
      apply hinside_of_angleDiff
      · rw [hikeq]
        linarith
      · rw [hikeq]
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        linarith
      · rw [hkneq]
        linarith
      · rw [hkneq]
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        linarith
    · rw [if_neg hnonwrap] at hk
      have hne : direction i ≠ direction (finRotate n i) := by
        intro hsame
        have hs := hsin_pos i
        rw [hsame] at hs
        have hz : Circle.angleDiff (direction (finRotate n i))
            (direction (finRotate n i)) = 0 := by
          simp [Circle.angleDiff]
        rw [hz, Real.sin_zero] at hs
        exact (lt_irrefl 0 hs)
      have hargne : rayArg i ≠ rayArg (finRotate n i) :=
        fun h => hne (Circle.injective_arg h)
      have hwrap : rayArg (finRotate n i) < rayArg i :=
        lt_of_le_of_ne (le_of_not_gt hnonwrap) hargne.symm
      have hδeq : Circle.angleDiff (direction i)
          (direction (finRotate n i)) =
          2 * Real.pi + rayArg (finRotate n i) - rayArg i := by
        rw [Circle.angleDiff, if_neg (not_le.mpr hwrap)]
      rcases hk with htail | hhead
      · have hikeq : Circle.angleDiff (direction i) (direction k) =
            rayArg k - rayArg i := by
          rw [Circle.angleDiff, if_pos (le_of_lt htail)]
        have hkneq : Circle.angleDiff (direction k)
            (direction (finRotate n i)) =
            2 * Real.pi + rayArg (finRotate n i) - rayArg k := by
          rw [Circle.angleDiff, if_neg (not_le.mpr (lt_trans hwrap htail))]
        have hik : i ≠ k := fun h => by subst k; exact (lt_irrefl _ htail)
        have hkn : k ≠ finRotate n i := fun h => by
          subst k
          exact (lt_irrefl _ (lt_trans hwrap htail))
        have hki_ne : direction i ≠ direction k := fun h =>
          hik (hdirection_injective h)
        have hkn_ne : direction k ≠ direction (finRotate n i) := fun h =>
          hkn (hdirection_injective h)
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        apply hinside_of_angleDiff
        · exact Circle.angleDiff_pos hki_ne
        · rw [hikeq]
          have hkpi := Complex.arg_le_pi ((direction k : Circle) : ℂ)
          have hnpi := Complex.neg_pi_lt_arg
            ((direction (finRotate n i) : Circle) : ℂ)
          linarith
        · exact Circle.angleDiff_pos hkn_ne
        · rw [hkneq]
          linarith
      · have hikeq : Circle.angleDiff (direction i) (direction k) =
            2 * Real.pi + rayArg k - rayArg i := by
          rw [Circle.angleDiff, if_neg (not_le.mpr (lt_trans hhead hwrap))]
        have hkneq : Circle.angleDiff (direction k)
            (direction (finRotate n i)) =
            rayArg (finRotate n i) - rayArg k := by
          rw [Circle.angleDiff, if_pos (le_of_lt hhead)]
        have hik : i ≠ k := fun h => by
          subst k
          exact (lt_irrefl _ (lt_trans hhead hwrap))
        have hkn : k ≠ finRotate n i := fun h => by
          subst k
          exact (lt_irrefl _ hhead)
        have hki_ne : direction i ≠ direction k := fun h =>
          hik (hdirection_injective h)
        have hkn_ne : direction k ≠ direction (finRotate n i) := fun h =>
          hkn (hdirection_injective h)
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        apply hinside_of_angleDiff
        · exact Circle.angleDiff_pos hki_ne
        · rw [hikeq]
          linarith
        · exact Circle.angleDiff_pos hkn_ne
        · rw [hkneq]
          have hipi := Complex.arg_le_pi ((direction i : Circle) : ℂ)
          have hkpi := Complex.neg_pi_lt_arg ((direction k : Circle) : ℂ)
          linarith
  let bad : Fin n → Prop := fun i =>
    ¬rayArg i < rayArg (finRotate n i)
  have hbad_max (i : Fin n) (hi : bad i) (k : Fin n) :
      rayArg k ≤ rayArg i := by
    by_contra hle
    have hiklt : rayArg i < rayArg k := lt_of_not_ge hle
    have hik : i ≠ k := fun h => by subst k; exact (lt_irrefl _ hiklt)
    have hins := hinside_of_circular_between i k (by
      rw [if_neg hi]
      exact Or.inl hiklt)
    exact hno_ray_inside i k hik hins
  have hbad_min (i : Fin n) (hi : bad i) (k : Fin n) :
      rayArg (finRotate n i) ≤ rayArg k := by
    by_contra hle
    have hklt : rayArg k < rayArg (finRotate n i) := lt_of_not_ge hle
    have hik : i ≠ k := fun h => by
      subst k
      exact hi hklt
    have hins := hinside_of_circular_between i k (by
      rw [if_neg hi]
      exact Or.inr hklt)
    exact hno_ray_inside i k hik hins
  have hbad_unique (i j : Fin n) (hi : bad i) (hj : bad j) : i = j := by
    apply hrayArg_injective
    exact le_antisymm (hbad_max j hj i) (hbad_max i hi j)
  have hnpos : 0 < n := by omega
  letI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  have honeval : ((1 : Fin n) : ℕ) = 1 := by
    change 1 % n = 1
    rw [Nat.mod_eq_of_lt (by omega)]
  have huniv_nonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
  obtain ⟨r, hrmem, hrmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) rayArg
      huniv_nonempty
  have hrbad : bad r := by
    intro hlt
    exact (not_lt_of_ge (hrmax (finRotate n r) (Finset.mem_univ _))) hlt
  let s : Fin n := finRotate n r
  let f : Fin n → Fin n := fun q => finCycle s q
  have hstep (q : ℕ) (hq : q + 1 < n) :
      f ⟨q + 1, hq⟩ = finRotate n (f ⟨q, by omega⟩) := by
    change (⟨q + 1, hq⟩ : Fin n) + s =
      finRotate n ((⟨q, by omega⟩ : Fin n) + s)
    rw [finRotate_apply]
    have hsucc : (⟨q + 1, hq⟩ : Fin n) =
        (⟨q, by omega⟩ : Fin n) + 1 := by
      apply Fin.ext
      simp only [Fin.add_def, Fin.val_mk]
      rw [honeval, Nat.mod_eq_of_lt hq]
    rw [hsucc]
    abel
  have hnobad (q : ℕ) (hq : q + 1 < n) :
      ¬bad (f ⟨q, by omega⟩) := by
    intro hqbad
    have heq : f ⟨q, by omega⟩ = r :=
      hbad_unique _ _ hqbad hrbad
    have hs : s = r + 1 := by
      simp only [s, finRotate_apply]
    have hcalc : ((⟨q, by omega⟩ : Fin n) + 1) + r = r := by
      calc
        ((⟨q, by omega⟩ : Fin n) + 1) + r =
            (⟨q, by omega⟩ : Fin n) + (r + 1) := by abel
        _ = (⟨q, by omega⟩ : Fin n) + s := by rw [← hs]
        _ = f ⟨q, by omega⟩ := rfl
        _ = r := heq
    have hzero : (⟨q, by omega⟩ : Fin n) + 1 = 0 := by
      apply add_right_cancel (b := r)
      simpa using hcalc
    have hval := congrArg Fin.val hzero
    simp only [Fin.add_def, Fin.val_mk, Fin.val_zero] at hval
    rw [honeval] at hval
    rw [Nat.mod_eq_of_lt hq] at hval
    omega
  have harg_step (q : ℕ) (hq : q + 1 < n) :
      rayArg (f ⟨q, by omega⟩) < rayArg (f ⟨q + 1, hq⟩) := by
    rw [hstep q hq]
    exact Classical.not_not.mp (hnobad q hq)
  have harg_linear (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a < b) :
      rayArg (f ⟨a, ha⟩) < rayArg (f ⟨b, hb⟩) := by
    induction b generalizing a with
    | zero => omega
    | succ b ih =>
        by_cases heq : a = b
        · subst a
          exact harg_step b hb
        · have hab' : a < b := by omega
          exact lt_trans (ih a ha (by omega) hab') (harg_step b hb)
  have hfPow (p : Fin n) : ((finRotate n) ^ s.val) p = f p := by
    change ((finRotate n)^[s.val]) p = f p
    rw [← finCycle_eq_finRotate_iterate]
  have honeTurn : ∃ cut : ℕ, ∀ p q : Fin n, p < q →
      rayArg (((finRotate n) ^ cut) p) <
        rayArg (((finRotate n) ^ cut) q) := by
    refine ⟨s.val, ?_⟩
    intro p q hpq
    rw [hfPow p, hfPow q]
    exact harg_linear p.val q.val p.isLt q.isLt hpq
  let vectorDirection (x : E) (hx : x ≠ 0) : Circle :=
    ⟨planeComplex (NormedSpace.normalize x), by
      change planeComplex (NormedSpace.normalize x) ∈
        Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact NormedSpace.norm_normalize hx⟩
  have hvectorDirection_ray (i : Fin n) :
      vectorDirection (ray i) (hray_ne i) = direction i := by
    rfl
  have hdet_vectorDirection (u v : E) (hu : u ≠ 0) (hv : v ≠ 0) :
      PlanarArea.det2 (NormedSpace.normalize u)
          (NormedSpace.normalize v) =
        Real.sin (Circle.angleDiff (vectorDirection u hu)
          (vectorDirection v hv)) := by
    rw [hplaneComplex_det]
    change
      (star ((((vectorDirection u hu : Circle) : ℂ))) *
        (((vectorDirection v hv : Circle) : ℂ))).im = _
    rw [hconj_mul_angleDiff]
    simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, Complex.sin_ofReal_re, zero_mul, zero_add,
      add_zero, mul_one]
  have hnormalized_in_openCone_of_angleDiff (i : Fin n) (x : E)
      (hx : x ≠ 0)
      (hix_pos : 0 < Circle.angleDiff (direction i)
        (vectorDirection x hx))
      (hix_lt : Circle.angleDiff (direction i)
        (vectorDirection x hx) < Real.pi)
      (hxn_pos : 0 < Circle.angleDiff (vectorDirection x hx)
        (direction (finRotate n i)))
      (hxn_lt : Circle.angleDiff (vectorDirection x hx)
        (direction (finRotate n i)) < Real.pi) :
      NormedSpace.normalize x ∈ openCone i := by
    change 0 < PlanarArea.det2 (ray i) (NormedSpace.normalize x) ∧
      0 < PlanarArea.det2 (NormedSpace.normalize x)
        (ray (finRotate n i))
    constructor
    · rw [hdet_scale_left,
        hdet_vectorDirection (ray i) x (hray_ne i) hx,
        hvectorDirection_ray]
      exact mul_pos (norm_pos_iff.mpr (hray_ne i))
        (Real.sin_pos_of_pos_of_lt_pi hix_pos hix_lt)
    · rw [hdet_scale_right,
        hdet_vectorDirection x (ray (finRotate n i)) hx
          (hray_ne (finRotate n i)),
        hvectorDirection_ray]
      exact mul_pos (norm_pos_iff.mpr (hray_ne (finRotate n i)))
        (Real.sin_pos_of_pos_of_lt_pi hxn_pos hxn_lt)
  have hnormalized_in_openCone_of_circular_between (i : Fin n) (x : E)
      (hx : x ≠ 0)
      (hbetween :
        let xArg := Complex.arg (((vectorDirection x hx : Circle) : ℂ))
        if rayArg i < rayArg (finRotate n i) then
          rayArg i < xArg ∧ xArg < rayArg (finRotate n i)
        else
          rayArg i < xArg ∨ xArg < rayArg (finRotate n i)) :
      NormedSpace.normalize x ∈ openCone i := by
    let xArg := Complex.arg (((vectorDirection x hx : Circle) : ℂ))
    change (if rayArg i < rayArg (finRotate n i) then
        rayArg i < xArg ∧ xArg < rayArg (finRotate n i)
      else rayArg i < xArg ∨ xArg < rayArg (finRotate n i)) at hbetween
    by_cases hnonwrap : rayArg i < rayArg (finRotate n i)
    · rw [if_pos hnonwrap] at hbetween
      have hδeq : Circle.angleDiff (direction i)
          (direction (finRotate n i)) =
          rayArg (finRotate n i) - rayArg i := by
        rw [Circle.angleDiff, if_pos (le_of_lt hnonwrap)]
      have hixeq : Circle.angleDiff (direction i)
          (vectorDirection x hx) = xArg - rayArg i := by
        rw [Circle.angleDiff, if_pos (le_of_lt hbetween.1)]
      have hxneq : Circle.angleDiff (vectorDirection x hx)
          (direction (finRotate n i)) =
          rayArg (finRotate n i) - xArg := by
        rw [Circle.angleDiff, if_pos (le_of_lt hbetween.2)]
      apply hnormalized_in_openCone_of_angleDiff i x hx
      · rw [hixeq]
        linarith
      · rw [hixeq]
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        linarith
      · rw [hxneq]
        linarith
      · rw [hxneq]
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        linarith
    · rw [if_neg hnonwrap] at hbetween
      have hne : direction i ≠ direction (finRotate n i) := by
        intro hsame
        have hs := hsin_pos i
        rw [hsame] at hs
        have hz : Circle.angleDiff (direction (finRotate n i))
            (direction (finRotate n i)) = 0 := by
          simp [Circle.angleDiff]
        rw [hz, Real.sin_zero] at hs
        exact (lt_irrefl 0 hs)
      have hargne : rayArg i ≠ rayArg (finRotate n i) :=
        fun h => hne (Circle.injective_arg h)
      have hwrap : rayArg (finRotate n i) < rayArg i :=
        lt_of_le_of_ne (le_of_not_gt hnonwrap) hargne.symm
      have hδeq : Circle.angleDiff (direction i)
          (direction (finRotate n i)) =
          2 * Real.pi + rayArg (finRotate n i) - rayArg i := by
        rw [Circle.angleDiff, if_neg (not_le.mpr hwrap)]
      rcases hbetween with htail | hhead
      · have hixeq : Circle.angleDiff (direction i)
            (vectorDirection x hx) = xArg - rayArg i := by
          rw [Circle.angleDiff, if_pos (le_of_lt htail)]
        have hxneq : Circle.angleDiff (vectorDirection x hx)
            (direction (finRotate n i)) =
            2 * Real.pi + rayArg (finRotate n i) - xArg := by
          rw [Circle.angleDiff,
            if_neg (not_le.mpr (lt_trans hwrap htail))]
        have hix_ne : direction i ≠ vectorDirection x hx := by
          intro heq
          have heqArg := congrArg
            (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) heq
          change rayArg i = xArg at heqArg
          linarith
        have hxn_ne : vectorDirection x hx ≠
            direction (finRotate n i) := by
          intro heq
          have heqArg := congrArg
            (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) heq
          change xArg = rayArg (finRotate n i) at heqArg
          linarith
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        apply hnormalized_in_openCone_of_angleDiff i x hx
        · exact Circle.angleDiff_pos hix_ne
        · rw [hixeq]
          have hxpi := Complex.arg_le_pi
            (((vectorDirection x hx : Circle) : ℂ))
          have hnpi := Complex.neg_pi_lt_arg
            (((direction (finRotate n i) : Circle) : ℂ))
          linarith
        · exact Circle.angleDiff_pos hxn_ne
        · rw [hxneq]
          linarith
      · have hixeq : Circle.angleDiff (direction i)
            (vectorDirection x hx) =
            2 * Real.pi + xArg - rayArg i := by
          rw [Circle.angleDiff,
            if_neg (not_le.mpr (lt_trans hhead hwrap))]
        have hxneq : Circle.angleDiff (vectorDirection x hx)
            (direction (finRotate n i)) =
            rayArg (finRotate n i) - xArg := by
          rw [Circle.angleDiff, if_pos (le_of_lt hhead)]
        have hix_ne : direction i ≠ vectorDirection x hx := by
          intro heq
          have heqArg := congrArg
            (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) heq
          change rayArg i = xArg at heqArg
          linarith
        have hxn_ne : vectorDirection x hx ≠
            direction (finRotate n i) := by
          intro heq
          have heqArg := congrArg
            (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) heq
          change xArg = rayArg (finRotate n i) at heqArg
          linarith
        have hδlt := hangle_lt_pi i
        rw [hδeq] at hδlt
        apply hnormalized_in_openCone_of_angleDiff i x hx
        · exact Circle.angleDiff_pos hix_ne
        · rw [hixeq]
          linarith
        · exact Circle.angleDiff_pos hxn_ne
        · rw [hxneq]
          have hipi := Complex.arg_le_pi
            (((direction i : Circle) : ℂ))
          have hxpi := Complex.neg_pi_lt_arg
            (((vectorDirection x hx : Circle) : ℂ))
          linarith
  have hdirection_cover (x : E) (hx : x ≠ 0) :
      (∃ i : Fin n, vectorDirection x hx = direction i) ∨
        ∃ i : Fin n, NormedSpace.normalize x ∈ openCone i := by
    let xArg := Complex.arg (((vectorDirection x hx : Circle) : ℂ))
    by_cases heq : ∃ i : Fin n, vectorDirection x hx = direction i
    · exact Or.inl heq
    · right
      have harg_ne (i : Fin n) : xArg ≠ rayArg i := by
        intro h
        apply heq
        refine ⟨i, Circle.injective_arg ?_⟩
        exact h
      by_cases hbelow : xArg < rayArg s
      · exact ⟨r, hnormalized_in_openCone_of_circular_between r x hx (by
          dsimp only
          rw [if_neg hrbad]
          exact Or.inr hbelow)⟩
      · by_cases habove : rayArg r < xArg
        · exact ⟨r, hnormalized_in_openCone_of_circular_between r x hx (by
            dsimp only
            rw [if_neg hrbad]
            exact Or.inl habove)⟩
        · have hsx : rayArg s < xArg :=
            lt_of_le_of_ne (le_of_not_gt hbelow) (harg_ne s).symm
          have hxr : xArg < rayArg r :=
            lt_of_le_of_ne (le_of_not_gt habove) (harg_ne r)
          have hex : ∃ q : ℕ, ∃ hq : q < n,
              xArg < rayArg (f ⟨q, hq⟩) := by
            let q : Fin n := (finCycle s).symm r
            refine ⟨q.val, q.isLt, ?_⟩
            have hq : f q = r := by
              dsimp only [f]
              exact (finCycle s).apply_symm_apply r
            rw [hq]
            exact hxr
          let q : ℕ := Nat.find hex
          obtain ⟨hq_lt, hqarg⟩ := Nat.find_spec hex
          have hqpos : 0 < q := by
            by_contra hq
            have hqzero : q = 0 := Nat.eq_zero_of_not_pos hq
            have hfzero : f ⟨q, hq_lt⟩ = s := by
              have hfin : (⟨q, hq_lt⟩ : Fin n) = ⟨0, hnpos⟩ :=
                Fin.ext hqzero
              rw [hfin]
              simp [f, finCycle]
            rw [hfzero] at hqarg
            exact (not_lt_of_ge hsx.le) hqarg
          let p : ℕ := q - 1
          have hp_lt_q : p < q := by
            dsimp only [p]
            omega
          have hp_lt_n : p < n := lt_trans hp_lt_q hq_lt
          have hprev_not :
              ¬xArg < rayArg (f ⟨p, hp_lt_n⟩) := by
            intro hp
            have hminFind := Nat.find_min hex hp_lt_q
            exact hminFind ⟨hp_lt_n, hp⟩
          have hprev_ne : rayArg (f ⟨p, hp_lt_n⟩) ≠ xArg := by
            intro hp
            apply heq
            refine ⟨f ⟨p, hp_lt_n⟩, ?_⟩
            apply Circle.injective_arg
            exact hp.symm
          have hprev : rayArg (f ⟨p, hp_lt_n⟩) < xArg :=
            lt_of_le_of_ne (le_of_not_gt hprev_not) hprev_ne
          have hp_succ : p + 1 = q := by
            dsimp only [p]
            omega
          have hp_succ_lt : p + 1 < n := by omega
          have hnext : f ⟨q, hq_lt⟩ =
              finRotate n (f ⟨p, hp_lt_n⟩) := by
            have hfin : (⟨q, hq_lt⟩ : Fin n) =
                ⟨p + 1, hp_succ_lt⟩ := Fin.ext hp_succ.symm
            rw [hfin]
            exact hstep p hp_succ_lt
          refine ⟨f ⟨p, hp_lt_n⟩,
            hnormalized_in_openCone_of_circular_between
              (f ⟨p, hp_lt_n⟩) x hx ?_⟩
          dsimp only
          have hnonwrap : rayArg (f ⟨p, hp_lt_n⟩) <
              rayArg (finRotate n (f ⟨p, hp_lt_n⟩)) :=
            Classical.not_not.mp (hnobad p hp_succ_lt)
          rw [if_pos hnonwrap]
          refine ⟨hprev, ?_⟩
          rw [← hnext]
          exact hqarg
  have hlinear_nonneg_of_rays (g : E →L[ℝ] ℝ)
      (hside : ∀ i : Fin n, 0 ≤ g (ray i)) (x : E) : 0 ≤ g x := by
    by_cases hx : x = 0
    · subst x
      simp
    · rcases hdirection_cover x hx with hray | hcone
      · obtain ⟨i, hi⟩ := hray
        have hcoe := congrArg Subtype.val hi
        change planeComplex (NormedSpace.normalize x) =
          planeComplex (NormedSpace.normalize (ray i)) at hcoe
        have hnormeq : NormedSpace.normalize x =
            NormedSpace.normalize (ray i) := planeComplex.injective hcoe
        have hgRay : g (ray i) =
            ‖ray i‖ * g (NormedSpace.normalize (ray i)) := by
          calc
            g (ray i) = g (‖ray i‖ • NormedSpace.normalize (ray i)) :=
              congrArg g (NormedSpace.norm_smul_normalize (ray i)).symm
            _ = ‖ray i‖ * g (NormedSpace.normalize (ray i)) := by
              simpa only [smul_eq_mul] using
                g.map_smul (‖ray i‖) (NormedSpace.normalize (ray i))
        have hgNorm : 0 ≤ g (NormedSpace.normalize (ray i)) := by
          have hnormpos : 0 < ‖ray i‖ := norm_pos_iff.mpr (hray_ne i)
          nlinarith [hside i]
        have hgX : g x = ‖x‖ * g (NormedSpace.normalize x) := by
          calc
            g x = g (‖x‖ • NormedSpace.normalize x) :=
              congrArg g (NormedSpace.norm_smul_normalize x).symm
            _ = ‖x‖ * g (NormedSpace.normalize x) := by
              simpa only [smul_eq_mul] using
                g.map_smul ‖x‖ (NormedSpace.normalize x)
        rw [hgX, hnormeq]
        exact mul_nonneg (norm_nonneg x) hgNorm
      · obtain ⟨i, hi⟩ := hcone
        let u : E := ray i
        let v : E := ray (finRotate n i)
        let z : E := NormedSpace.normalize x
        let d : ℝ := PlanarArea.det2 u v
        let a : ℝ := PlanarArea.det2 z v / d
        let b : ℝ := PlanarArea.det2 u z / d
        have hd : 0 < d := by
          simpa only [d, u, v, ray] using hradial i
        have ha : 0 < a := by
          dsimp only [a]
          exact div_pos hi.2 hd
        have hb : 0 < b := by
          dsimp only [b]
          exact div_pos hi.1 hd
        have hrepr : z = a • u + b • v := by
          ext c
          fin_cases c
          · change z 0 = a * u 0 + b * v 0
            dsimp only [a, b]
            field_simp [ne_of_gt hd]
            dsimp only [d]
            simp only [PlanarArea.det2]
            ring
          · change z 1 = a * u 1 + b * v 1
            dsimp only [a, b]
            field_simp [ne_of_gt hd]
            dsimp only [d]
            simp only [PlanarArea.det2]
            ring
        have hgZ : 0 ≤ g z := by
          rw [hrepr]
          simp only [map_add, map_smul]
          exact add_nonneg (mul_nonneg ha.le (hside i))
            (mul_nonneg hb.le (hside (finRotate n i)))
        have hgX : g x = ‖x‖ * g z := by
          calc
            g x = g (‖x‖ • NormedSpace.normalize x) :=
              congrArg g (NormedSpace.norm_smul_normalize x).symm
            _ = ‖x‖ * g z := by simp only [map_smul]; rfl
        rw [hgX]
        exact mul_nonneg (norm_nonneg x) hgZ
  have hno_linear_halfspace (g : E →L[ℝ] ℝ) (hg : g ≠ 0)
      (hside : ∀ i : Fin n, 0 ≤ g (ray i)) : False := by
    apply hg
    apply ContinuousLinearMap.ext
    intro x
    have hx := hlinear_nonneg_of_rays g hside x
    have hnx := hlinear_nonneg_of_rays g hside (-x)
    simp only [map_neg] at hnx
    simp only [zero_apply]
    linarith
  let K : Set E := convexHull ℝ (Set.range F.vertices)
  have hKconvex : Convex ℝ K := by
    exact convex_convexHull ℝ _
  have hKcompact : IsCompact K := by
    exact (Set.finite_range F.vertices).isCompact_convexHull ℝ
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hvertexK (i : Fin n) : F i ∈ K := by
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hoK : o ∈ K := by
    by_contra ho
    obtain ⟨g, u, hgo, hsep⟩ :=
      geometric_hahn_banach_point_closed hKconvex hKclosed ho
    have hg : g ≠ 0 := by
      intro hg
      have hs := hsep (F ⟨0, hnpos⟩) (hvertexK ⟨0, hnpos⟩)
      rw [hg] at hgo hs
      simp only [zero_apply] at hgo hs
      linarith
    have hside (i : Fin n) : 0 ≤ g (ray i) := by
      have hs := hsep (F i) (hvertexK i)
      have hmap : g (ray i) = g (F i) - g o := by
        dsimp only [ray]
        simp
      rw [hmap]
      linarith
    exact hno_linear_halfspace g hg hside
  let i₀ : Fin n := ⟨0, hnpos⟩
  let i₁ : Fin n := finRotate n i₀
  have hnotcol : ¬Collinear ℝ ({o, F i₀, F i₁} : Set E) := by
    intro hcol
    rcases (collinear_iff_of_mem
      (by simp : o ∈ ({o, F i₀, F i₁} : Set E))).mp hcol with ⟨v, hv⟩
    obtain ⟨a, ha⟩ := hv (F i₀) (by simp)
    obtain ⟨b, hb⟩ := hv (F i₁) (by simp)
    have hai : F i₀ - o = a • v := by
      rw [ha]
      simp [vadd_eq_add]
    have hbi : F i₁ - o = b • v := by
      rw [hb]
      simp [vadd_eq_add]
    have hdet := hradial i₀
    change 0 < PlanarArea.det2 (F i₀ - o) (F i₁ - o) at hdet
    rw [hai, hbi] at hdet
    have hz : PlanarArea.det2 (a • v) (b • v) = 0 := by
      simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hz] at hdet
    exact (lt_irrefl 0 hdet)
  have hAI : AffineIndependent ℝ ![o, F i₀, F i₁] :=
    affineIndependent_iff_not_collinear_set.mpr hnotcol
  have hspanTriple :
      affineSpan ℝ ({o, F i₀, F i₁} : Set E) = ⊤ := by
    have hspanRange : affineSpan ℝ (Set.range ![o, F i₀, F i₁]) = ⊤ :=
      (hAI.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by
        simp [finrank_euclideanSpace])
    have hrange : Set.range ![o, F i₀, F i₁] =
        ({o, F i₀, F i₁} : Set E) := by
      ext x
      simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_insert_iff,
        or_false]
    rw [hrange] at hspanRange
    exact hspanRange
  have hspanRange : affineSpan ℝ (Set.range F.vertices) = ⊤ := by
    have hoAff : o ∈ affineSpan ℝ (Set.range F.vertices) :=
      convexHull_subset_affineSpan (Set.range F.vertices) hoK
    have hsubset : ({o, F i₀, F i₁} : Set E) ⊆
        affineSpan ℝ (Set.range F.vertices) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hoAff
      · exact subset_affineSpan ℝ _ ⟨i₀, rfl⟩
      · exact subset_affineSpan ℝ _ ⟨i₁, rfl⟩
    apply top_unique
    rw [← hspanTriple]
    exact affineSpan_le.2 hsubset
  have hKspan : affineSpan ℝ K = ⊤ := by
    dsimp only [K]
    rw [affineSpan_convexHull]
    exact hspanRange
  have hKint : (interior K).Nonempty :=
    (hKconvex.interior_nonempty_iff_affineSpan_eq_top).2 hKspan
  have hoKint : o ∈ interior K := by
    by_contra hoInt
    obtain ⟨g, hg, hsep⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point
        hKconvex hoInt hKint
    apply hno_linear_halfspace (-g) (neg_ne_zero.mpr hg)
    intro i
    have hs := hsep (F i) (hvertexK i)
    have hmap : g (ray i) = g (F i) - g o := by
      dsimp only [ray]
      simp
    simp only [ContinuousLinearMap.neg_apply]
    rw [hmap]
    linarith
  obtain ⟨xExtreme, hxExtreme⟩ :=
    hKcompact.extremePoints_nonempty
      (show K.Nonempty from ⟨o, interior_subset hoKint⟩)
  obtain ⟨extremeIndex, hextremeIndex⟩ :
      ∃ i : Fin n, F i = xExtreme := by
    have hxExtreme' : xExtreme ∈ extremePoints ℝ
        (convexHull ℝ (Set.range F.vertices)) := by
      simpa only [K] using hxExtreme
    have hxRange : xExtreme ∈ Set.range F.vertices :=
      (extremePoints_convexHull_subset :
        extremePoints ℝ (convexHull ℝ (Set.range F.vertices)) ⊆
          Set.range F.vertices) hxExtreme'
    exact hxRange
  have hExtremeIndex :
      F extremeIndex ∈ extremePoints ℝ
        (convexHull ℝ (Set.range F.vertices)) := by
    rw [hextremeIndex]
    simpa only [K] using hxExtreme
  let blockCut : ℕ := extremeIndex.val
  let source : List (Fin n) := (List.finRange n).rotate blockCut
  have hsource_ne : source ≠ [] := by
    simp [source, Nat.ne_of_gt hnpos]
  have hsource_head : source.head hsource_ne = extremeIndex := by
    rw [List.head_eq_getElem_zero hsource_ne]
    apply Fin.ext
    simp only [source, blockCut, List.getElem_rotate, List.length_finRange,
      List.getElem_finRange, Fin.val_cast, Fin.val_zero, zero_add]
    exact Nat.mod_eq_of_lt extremeIndex.isLt
  let isExtreme : Fin n → Bool := fun i =>
    decide (F i ∈ extremePoints ℝ
      (convexHull ℝ (Set.range F.vertices)))
  have hmark (i : Fin n) : isExtreme i = true ↔
      F i ∈ extremePoints ℝ
        (convexHull ℝ (Set.range F.vertices)) := by
    simp only [isExtreme, decide_eq_true_eq]
  have hsource_cover (i : Fin n) : i ∈ source := by
    have hi : i ∈ List.finRange n := List.mem_finRange i
    exact (List.Perm.mem_iff (List.rotate_perm (List.finRange n) blockCut)).2 hi
  have hsource_marked : isExtreme (source.head hsource_ne) = true := by
    rw [hsource_head]
    exact (hmark extremeIndex).2 hExtremeIndex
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
  have hPHull : convexHull ℝ (Set.range P.vertices) = K := by
    dsimp only [K]
    rw [hPRange]
    exact (convexHull_eq_convexHull_extremePoints_range F).symm
  have hPInjective : Function.Injective P.vertices := by
    apply blockHeadPolygon_injective_of_flatten_nodup
      F blocks hblocks_nil hF.2.1
    simpa only [blocks, source] using
      (flatten_splitBy_finRange_rotate_nodup blockCut
        (fun _ y => !isExtreme y))
  have hPInterior : o ∈ interior (convexHull ℝ (Set.range P.vertices)) := by
    rw [hPHull]
    exact hoKint
  have hPExtremeSelf : Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)) := by
    rw [hPHull]
    simpa only [K] using hPRange
  have hPcard : 3 ≤ blocks.length := by
    apply three_le_of_interior_convexHull_range_nonempty P
    exact ⟨o, hPInterior⟩
  have hflatten : blocks.flatten = (List.finRange n).rotate blockCut := by
    simpa only [blocks, source] using
      (List.flatten_splitBy (fun _ y => !isExtreme y)
        ((List.finRange n).rotate blockCut))
  have hwithin : ∀ block ∈ blocks,
      block.IsChain fun i j => finRotate n i = j := by
    intro block hblock
    apply isChain_finRotate_of_mem_splitBy_finRange_rotate
      hnpos blockCut (fun _ y => !isExtreme y)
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
        hnpos blockCut (fun _ y => !isExtreme y))
  have hPEdges : List.ofFn (edgeVec P) =
      blocks.map (fun block => (block.map (edgeVec F)).sum) := by
    simpa only [P] using
      (ofFn_edgeVec_blockHeadPolygon_eq_blockSums
        F blocks hblocks_nil hwithin hcyclic)
  have hPArea :
      (closedWalkOfPolygon P).companionArea
          (Equiv.refl (Fin blocks.length)) = hullArea F := by
    exact companionArea_closedWalkOfPolygon_refl_eq_hullArea
      F P (by omega) hPHull
  letI : NeZero blocks.length := ⟨by omega⟩
  have hPnext_ne (i : Fin blocks.length) :
      finRotate blocks.length i ≠ i := by
    have hnegOneEqLast : (-1 : Fin blocks.length) =
        ⟨blocks.length - 1, by omega⟩ := by
      apply Fin.ext
      simp [Fin.val_neg', Nat.mod_eq_of_lt (by omega : 1 < blocks.length)]
    by_cases hi : i = -1
    · subst i
      have hzero : finRotate blocks.length (-1) = 0 := by
        rw [finRotate_apply]
        simp
      rw [hzero, hnegOneEqLast]
      intro h
      have hv := congrArg Fin.val h
      change 0 = blocks.length - 1 at hv
      omega
    · exact ne_of_gt ((lt_finRotate_iff_ne_neg_one i).2 hi)
  have hPStrictRadial_of_support
      (hSupportP : ∀ i r : Fin blocks.length,
        0 ≤ PlanarArea.det2 (edgeVec P i) (P r - P i)) :
      ∀ i : Fin blocks.length,
        0 < PlanarArea.det2 (P i - o)
          (P (finRotate blocks.length i) - o) := by
    intro i
    let e : E := edgeVec P i
    let N : E := !₂[e 1, -e 0]
    let g : StrongDual ℝ E := innerSL ℝ N
    have hedge_ne : e ≠ 0 := by
      dsimp only [e, edgeVec]
      apply sub_ne_zero.mpr
      intro hEq
      exact hPnext_ne i (hPInjective hEq)
    have hNne : N ≠ 0 := by
      intro h
      have h0 := congrArg (fun z : E => z 0) h
      have h1 := congrArg (fun z : E => z 1) h
      simp only [N, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, neg_eq_zero] at h0 h1
      apply hedge_ne
      ext q
      fin_cases q
      · exact neg_eq_zero.mp h1
      · exact h0
    have hg (x : E) : g x = PlanarArea.det2 x e := by
      dsimp only [g]
      simp only [innerSL_apply_apply]
      simp only [N, PlanarArea.det2, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, Real.inner_apply]
      ring
    have hvertexSide (r : Fin blocks.length) : g (P r) ≤ g (P i) := by
      have hs := hSupportP i r
      rw [hg, hg]
      dsimp only [e, edgeVec] at hs ⊢
      simp only [PlanarArea.det2, PiLp.sub_apply] at hs ⊢
      nlinarith
    have hside (x : E)
        (hx : x ∈ convexHull ℝ (Set.range P.vertices)) :
        g x ≤ g (P i) := by
      have hsubset : Set.range P.vertices ⊆ {y | g y ≤ g (P i)} := by
        rintro y ⟨r, rfl⟩
        exact hvertexSide r
      have hhalfspace : Convex ℝ {y : E | g y ≤ g (P i)} :=
        convex_halfSpace_le (.mk g.map_add g.map_smul) _
      exact (convexHull_min hsubset hhalfspace) hx
    have hstrict : g o < g (P i) := by
      have hoi := hside o (interior_subset hPInterior)
      apply lt_of_le_of_ne hoi
      intro heq
      obtain ⟨ε, hε, hball⟩ :=
        Metric.isOpen_iff.mp isOpen_interior o hPInterior
      have hNnorm : 0 < ‖N‖ := norm_pos_iff.mpr hNne
      let t : ℝ := ε / (2 * ‖N‖)
      have ht : 0 < t := by
        dsimp only [t]
        positivity
      let y : E := o + t • N
      have hyball : y ∈ Metric.ball o ε := by
        rw [Metric.mem_ball]
        change dist (o + t • N) o < ε
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos ht]
        dsimp only [t]
        field_simp
        nlinarith
      have hyHull : y ∈ convexHull ℝ (Set.range P.vertices) :=
        interior_subset (hball hyball)
      have hySide := hside y hyHull
      have hgNpos : 0 < g N := by
        dsimp only [g]
        rw [innerSL_apply_apply]
        exact real_inner_self_pos.mpr hNne
      have hgy : g y = g o + t * g N := by
        dsimp only [y]
        simp only [map_add, map_smul]
        rfl
      rw [hgy] at hySide
      nlinarith
    have hdetPE : 0 < PlanarArea.det2 (P i - o) e := by
      rw [hg, hg] at hstrict
      simp only [PlanarArea.det2, PiLp.sub_apply] at hstrict ⊢
      nlinarith
    have heq :
        PlanarArea.det2 (P i - o)
            (P (finRotate blocks.length i) - o) =
          PlanarArea.det2 (P i - o) e := by
      dsimp only [e, edgeVec]
      simp only [PlanarArea.det2, PiLp.sub_apply]
      ring
    rw [heq]
    exact hdetPE
  let radialValue : E → ℝ := fun x =>
    Complex.arg
      (Complex.orthonormalBasisOneI.repr.symm
        (NormedSpace.normalize (x - o)))
  have hradialValue_F (i : Fin n) : radialValue (F i) = rayArg i := by
    rfl
  have hSourceOneTurn : ∃ cut : ℕ, ∀ p q : Fin n, p < q →
      radialValue (F (((finRotate n) ^ cut) p)) <
        radialValue (F (((finRotate n) ^ cut) q)) := by
    obtain ⟨turnCut, hturn⟩ := honeTurn
    refine ⟨turnCut, ?_⟩
    intro p q hpq
    simpa only [hradialValue_F] using hturn p q hpq
  have hPoneTurnValue : ∃ cut : ℕ,
      ∀ p q : Fin blocks.length, p < q →
        radialValue (P (((finRotate blocks.length) ^ cut) p)) <
          radialValue (P (((finRotate blocks.length) ^ cut) q)) := by
    simpa only [P, blocks, source] using
      (b99BlockHeadPolygonOneTurnOfSourceOneTurn hnpos F radialValue
        blockCut (fun _ y => !isExtreme y) hSourceOneTurn)
  have hPoneTurn :
      (let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
          Complex.orthonormalBasisOneI.repr.symm
        let radialArg : Fin blocks.length → ℝ := fun i =>
          Complex.arg
            (planeComplex (NormedSpace.normalize (P i - o)))
        ∃ cut : ℕ, ∀ p q : Fin blocks.length, p < q →
          radialArg (((finRotate blocks.length) ^ cut) p) <
            radialArg (((finRotate blocks.length) ^ cut) q)) := by
    simpa only [radialValue] using hPoneTurnValue
  have hPSupport : ∀ i r : Fin blocks.length,
      0 ≤ PlanarArea.det2 (edgeVec P i) (P r - P i) :=
    b99ExtremeOneTurn_chordSupport P o hPcard hPInjective hPExtremeSelf
      hPInterior hPoneTurn
  have hPStrictRadial : ∀ i : Fin blocks.length,
      0 < PlanarArea.det2 (P i - o)
        (P (finRotate blocks.length i) - o) :=
    hPStrictRadial_of_support hPSupport
  have hPSort :
      (closedWalkOfPolygon P).IsCyclicCCWEdgeSort
        (Equiv.refl (Fin blocks.length)) :=
    isCyclicCCWEdgeSort_refl_of_injective_strictRadial_support
      P o hPcard hPInjective hPStrictRadial hPSupport
  exact ⟨{
    blocks := blocks
    cut := blockCut
    flatten_eq := hflatten
    hullWalk := closedWalkOfPolygon P
    hullEdges := by
      change List.ofFn (edgeVec P) =
        blocks.map (fun block => (block.map (edgeVec F)).sum)
      exact hPEdges
    hullSort := hPSort
    hullArea_eq := hPArea }⟩

/-- B12-facing virtual reversal obtained only from the strict radial-fan B99
certificate.  The triangular branch is independent of B99; four or more
vertices use the specialized certificate and the lower block-reversal algebra
above.  General B91 is deliberately not used. -/
theorem exists_virtualHullBlockReversal_of_strictRadialFan {n : ℕ}
    (F : Polygon E n) (o : E) (hF : IsSimplePositiveCycle F)
    (hRadial : ∀ i : Fin n,
      0 < PlanarArea.det2 (F i - o) (F (finRotate n i) - o))
    (hFanAED : Pairwise fun i j : Fin n => MeasureTheory.AEDisjoint volume
      (convexHull ℝ ({o, F i, F (finRotate n i)} : Set E))
      (convexHull ℝ ({o, F j, F (finRotate n j)} : Set E))) :
    ∃ τ : Equiv.Perm (Fin n),
      ((closedWalkOfPolygon F).permute τ).signedArea =
        2 * hullArea F - signedArea F := by
  classical
  by_cases hcard : 4 ≤ n
  · let B : HullBoundaryBlockCertificate F :=
      (strictRadialFan_hullBoundaryBlockCertificate
        F o hF hcard hRadial hFanAED).some
    have hflat : B.blocks.flatten.Perm (List.finRange n) := by
      rw [B.flatten_eq]
      exact List.rotate_perm _ _
    let τ : Equiv.Perm (Fin n) := blockReversePerm B.blocks hflat
    let e : Fin n → E := edgeVec F
    let vecBlocks : List (List E) := B.blocks.map (List.map e)
    have heclose : (List.ofFn e).sum = 0 := by
      rw [List.sum_ofFn]
      exact sum_edgeVec_eq_zero F
    have hvecFlatten :
        vecBlocks.flatten = (List.ofFn e).rotate B.cut := by
      calc
        vecBlocks.flatten = B.blocks.flatten.map e := by
          simpa [vecBlocks] using
            (List.map_flatten (L := B.blocks) (f := e)).symm
        _ = ((List.finRange n).rotate B.cut).map e := by rw [B.flatten_eq]
        _ = ((List.finRange n).map e).rotate B.cut :=
          List.map_rotate _ _ _
        _ = (List.ofFn e).rotate B.cut := by rw [List.ofFn_eq_map]
    have hPsource :
        listPairDetSum vecBlocks.flatten =
          2 * (closedWalkOfPolygon F).signedArea := by
      rw [hvecFlatten, listPairDetSum_rotate_of_sum_eq_zero _ _ heclose]
      exact ClosedWalk.listPairDetSum_edges (closedWalkOfPolygon F)
    have hrevMap (sourceBlocks : List (List (Fin n))) :
        (sourceBlocks.flatMap List.reverse).map e =
          (sourceBlocks.map (List.map e)).flatMap List.reverse := by
      induction sourceBlocks with
      | nil => rfl
      | cons block sourceBlocks ih =>
          simp only [List.flatMap_cons, List.map_append, List.map_cons,
            List.map_reverse, ih]
    have hrevEdges :
        List.ofFn ((closedWalkOfPolygon F).permute τ).edge =
          vecBlocks.flatMap List.reverse := by
      change List.ofFn (fun i => e (τ i)) = _
      calc
        List.ofFn (fun i => e (τ i)) = (List.ofFn τ).map e := by
          simpa [Function.comp_def] using
            (List.map_ofFn (f := τ) (g := e)).symm
        _ = (B.blocks.flatMap List.reverse).map e := by
          rw [ofFn_blockReversePerm B.blocks hflat]
        _ = vecBlocks.flatMap List.reverse := by
          simpa [vecBlocks] using hrevMap B.blocks
    have hPreverse :
        listPairDetSum (vecBlocks.flatMap List.reverse) =
          2 * ((closedWalkOfPolygon F).permute τ).signedArea := by
      rw [← hrevEdges]
      exact ClosedWalk.listPairDetSum_edges ((closedWalkOfPolygon F).permute τ)
    have hsumEdges :
        List.ofFn B.hullWalk.edge = vecBlocks.map List.sum := by
      simpa [vecBlocks, List.map_map, Function.comp_def] using B.hullEdges
    have hPsum :
        listPairDetSum (vecBlocks.map List.sum) =
          2 * B.hullWalk.signedArea := by
      rw [← hsumEdges]
      exact ClosedWalk.listPairDetSum_edges B.hullWalk
    have hReversalArea :
        ((closedWalkOfPolygon F).permute τ).signedArea + signedArea F =
          2 * B.hullWalk.signedArea := by
      have hblock := listPairDetSum_blockReverse vecBlocks
      rw [hPsource, hPreverse, hPsum] at hblock
      rw [← signedArea_closedWalkOfPolygon F]
      linarith
    have hHullWalkArea :=
      signedArea_sortedCompanion_eq_companionArea B.hullWalk
        (Equiv.refl (Fin B.blocks.length)) B.hullSort
    have hident :
        B.hullWalk.sortedCompanion (Equiv.refl (Fin B.blocks.length)) =
          B.hullWalk := by
      cases B.hullWalk
      rfl
    rw [hident, B.hullArea_eq] at hHullWalkArea
    refine ⟨τ, ?_⟩
    linarith
  · have hn : n = 3 := by
      have hn3 := hF.1
      omega
    subst n
    let Q : ClosedWalk 3 := closedWalkOfPolygon F
    have hsigned : signedArea F =
        PlanarArea.det2 (F 1 - F 0) (F 2 - F 0) / 2 := by
      simp only [signedArea, Fin.sum_univ_three]
      rw [show finRotate 3 (0 : Fin 3) = 1 by decide,
        show finRotate 3 (1 : Fin 3) = 2 by decide,
        show finRotate 3 (2 : Fin 3) = 0 by decide]
      simp only [PlanarArea.det2, PiLp.sub_apply]
      ring
    have hrange : Set.range F.vertices = {F 0, F 1, F 2} := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hhull : hullArea F = signedArea F := by
      rw [hullArea, hrange, PlanarArea.volume_convexHull_triangle_toReal,
        hsigned]
      have hdet : 0 < PlanarArea.det2 (F 1 - F 0) (F 2 - F 0) := by
        nlinarith [hF.2.2.2.2]
      rw [abs_of_pos hdet]
    have hQid : Q.permute (Equiv.refl (Fin 3)) = Q := by
      cases Q
      rfl
    refine ⟨Equiv.refl (Fin 3), ?_⟩
    change (Q.permute (Equiv.refl (Fin 3))).signedArea =
      2 * hullArea F - signedArea F
    rw [hQid, signedArea_closedWalkOfPolygon, hhull]
    ring

/-- The missing geometric common-boundary-order step for four or more
vertices: the extreme hull vertices cut a simple positive polygon boundary
into consecutive chains whose resultant chords form the counterclockwise hull
walk.  This statement asserts only the exact block data consumed by B91, not
a triangulation, pocket decomposition, or simplicity of the virtual reversal. -/
private theorem exists_hullBoundaryBlockCertificate {n : ℕ}
    (F : Polygon E n) (hF : IsSimplePositiveCycle F) (hcard : 4 ≤ n) :
    Nonempty (HullBoundaryBlockCertificate F) := by
  /- Statement-first geometric gap: formalize the Jordan/common-boundary cyclic
  order of the extreme vertices, including collinear hull contacts. -/
  sorry

/-- The exact intermediate data consumed by the virtual-hull area identity: a
coarsened counterclockwise hull walk, its ordinary hull-area identification,
and an existential edge permutation with the required pair-area split.

This certificate deliberately does **not** expose boundary blocks or assert
that `τ` is structurally assembled from block reversals; the public theorem
below retains its audited existential-only scope. -/
private structure HullWalkReversalAreaCertificate {n : ℕ}
    (F : Polygon E n) where
  hullEdgeCount : ℕ
  hullWalk : ClosedWalk hullEdgeCount
  hullSort : hullWalk.IsCyclicCCWEdgeSort (Equiv.refl (Fin hullEdgeCount))
  hullArea_eq :
    hullWalk.companionArea (Equiv.refl (Fin hullEdgeCount)) = hullArea F
  τ : Equiv.Perm (Fin n)
  reversalArea :
    ((closedWalkOfPolygon F).permute τ).signedArea + signedArea F =
      2 * hullWalk.signedArea

/-- A genuine simple positive polygon admits the coarsened hull-walk area
certificate required by the existential virtual reversal theorem. -/
private theorem exists_hullWalkReversalAreaCertificate {n : ℕ}
    (F : Polygon E n) (hF : IsSimplePositiveCycle F) :
    Nonempty (HullWalkReversalAreaCertificate F) := by
  by_cases hcard : 4 ≤ n
  · let B : HullBoundaryBlockCertificate F :=
      (exists_hullBoundaryBlockCertificate F hF hcard).some
    have hflat : B.blocks.flatten.Perm (List.finRange n) := by
      rw [B.flatten_eq]
      exact List.rotate_perm _ _
    let τ : Equiv.Perm (Fin n) := blockReversePerm B.blocks hflat
    let e : Fin n → E := edgeVec F
    let vecBlocks : List (List E) := B.blocks.map (List.map e)
    refine ⟨{
      hullEdgeCount := B.blocks.length
      hullWalk := B.hullWalk
      hullSort := B.hullSort
      hullArea_eq := B.hullArea_eq
      τ := τ
      reversalArea := ?_ }⟩
    have heclose : (List.ofFn e).sum = 0 := by
      rw [List.sum_ofFn]
      exact sum_edgeVec_eq_zero F
    have hvecFlatten :
        vecBlocks.flatten = (List.ofFn e).rotate B.cut := by
      calc
        vecBlocks.flatten = B.blocks.flatten.map e := by
          simpa [vecBlocks] using
            (List.map_flatten (L := B.blocks) (f := e)).symm
        _ = ((List.finRange n).rotate B.cut).map e := by rw [B.flatten_eq]
        _ = ((List.finRange n).map e).rotate B.cut := List.map_rotate _ _ _
        _ = (List.ofFn e).rotate B.cut := by rw [List.ofFn_eq_map]
    have hPsource :
        listPairDetSum vecBlocks.flatten =
          2 * (closedWalkOfPolygon F).signedArea := by
      rw [hvecFlatten, listPairDetSum_rotate_of_sum_eq_zero _ _ heclose]
      exact ClosedWalk.listPairDetSum_edges (closedWalkOfPolygon F)
    have hrevMap (blocks : List (List (Fin n))) :
        (blocks.flatMap List.reverse).map e =
          (blocks.map (List.map e)).flatMap List.reverse := by
      induction blocks with
      | nil => rfl
      | cons block blocks ih =>
        simp only [List.flatMap_cons, List.map_append, List.map_cons,
          List.map_reverse, ih]
    have hrevEdges :
        List.ofFn ((closedWalkOfPolygon F).permute τ).edge =
          vecBlocks.flatMap List.reverse := by
      change List.ofFn (fun i => e (τ i)) = _
      calc
        List.ofFn (fun i => e (τ i)) = (List.ofFn τ).map e := by
          simpa [Function.comp_def] using
            (List.map_ofFn (f := τ) (g := e)).symm
        _ = (B.blocks.flatMap List.reverse).map e := by
          rw [ofFn_blockReversePerm B.blocks hflat]
        _ = vecBlocks.flatMap List.reverse := by
          simpa [vecBlocks] using hrevMap B.blocks
    have hPreverse :
        listPairDetSum (vecBlocks.flatMap List.reverse) =
          2 * ((closedWalkOfPolygon F).permute τ).signedArea := by
      rw [← hrevEdges]
      exact ClosedWalk.listPairDetSum_edges ((closedWalkOfPolygon F).permute τ)
    have hsumEdges :
        List.ofFn B.hullWalk.edge = vecBlocks.map List.sum := by
      simpa [vecBlocks, List.map_map, Function.comp_def] using B.hullEdges
    have hPsum :
        listPairDetSum (vecBlocks.map List.sum) = 2 * B.hullWalk.signedArea := by
      rw [← hsumEdges]
      exact ClosedWalk.listPairDetSum_edges B.hullWalk
    have hblock := listPairDetSum_blockReverse vecBlocks
    rw [hPsource, hPreverse, hPsum] at hblock
    rw [← signedArea_closedWalkOfPolygon F]
    linarith
  · have hn : n = 3 := by
      have hn3 := hF.1
      omega
    subst n
    rcases hF with ⟨hthree, hinj, hnondeg, hinter, hpositive⟩
    let Q : ClosedWalk 3 := closedWalkOfPolygon F
    have hz0 : Finset.Iio (0 : Fin 3) = ∅ := by
      ext i
      fin_cases i <;> simp
    have hz1 : Finset.Iio (1 : Fin 3) = {0} := by
      ext i
      fin_cases i <;> simp
    have hz2 : Finset.Iio (2 : Fin 3) = {0, 1} := by
      ext i
      fin_cases i <;> simp
    have hraw (T : ClosedWalk 3) :
        (∑ j, ∑ i ∈ Finset.Iio j,
          PlanarArea.det2 (T.edge i) (T.edge j)) =
          PlanarArea.det2 (T.edge 0) (T.edge 1) := by
      rw [Fin.sum_univ_three, hz0, hz1, hz2]
      rw [Finset.sum_empty, Finset.sum_singleton,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      simp only [zero_add]
      have he2 : T.edge 2 = -(T.edge 0 + T.edge 1) := by
        have hc := T.sum_edge_eq_zero
        rw [Fin.sum_univ_three] at hc
        apply eq_neg_of_add_eq_zero_left
        simpa only [add_assoc, add_comm, add_left_comm] using hc
      rw [he2]
      simp only [PlanarArea.det2, PiLp.neg_apply, PiLp.add_apply]
      ring
    have harea (T : ClosedWalk 3) :
        T.signedArea =
          (1 / 2 : ℝ) * PlanarArea.det2 (T.edge 0) (T.edge 1) := by
      simp only [ClosedWalk.signedArea]
      rw [hraw]
    have hsigned : signedArea F =
        PlanarArea.det2 (F 1 - F 0) (F 2 - F 0) / 2 := by
      simp only [signedArea, Fin.sum_univ_three]
      rw [show finRotate 3 (0 : Fin 3) = 1 by decide,
        show finRotate 3 (1 : Fin 3) = 2 by decide,
        show finRotate 3 (2 : Fin 3) = 0 by decide]
      simp only [PlanarArea.det2, PiLp.sub_apply]
      ring
    have hQarea : Q.signedArea = signedArea F := by
      rw [harea Q, hsigned]
      change (1 / 2 : ℝ) * PlanarArea.det2 (edgeVec F 0) (edgeVec F 1) = _
      simp only [edgeVec]
      rw [show finRotate 3 (0 : Fin 3) = 1 by decide,
        show finRotate 3 (1 : Fin 3) = 2 by decide]
      simp only [PlanarArea.det2, PiLp.sub_apply]
      ring
    have hrange : Set.range F.vertices = {F 0, F 1, F 2} := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hhull : hullArea F = signedArea F := by
      rw [hullArea, hrange, PlanarArea.volume_convexHull_triangle_toReal,
        hsigned]
      have hdet : 0 < PlanarArea.det2 (F 1 - F 0) (F 2 - F 0) := by
        nlinarith
      rw [abs_of_pos hdet]
    obtain ⟨σ, hσ⟩ := exists_isCyclicCCWEdgeSort Q
    let S : ClosedWalk 3 := Q.sortedCompanion σ
    have hSsort : S.IsCyclicCCWEdgeSort (Equiv.refl (Fin 3)) := by
      have hσ' := hσ
      rcases hσ' with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      intro p hp
      simpa [S] using hk p hp
    have hB90 := signedArea_sortedCompanion_eq_companionArea Q σ hσ
    have hScomp : S.signedArea = Q.companionArea σ := by
      simpa [S] using hB90
    have hSnonneg : 0 ≤ S.signedArea := by
      rw [hScomp]
      exact ENNReal.toReal_nonneg
    have hpairSign :
        PlanarArea.det2 (Q.edge (σ 0)) (Q.edge (σ 1)) =
            PlanarArea.det2 (Q.edge 0) (Q.edge 1) ∨
          PlanarArea.det2 (Q.edge (σ 0)) (Q.edge (σ 1)) =
            -PlanarArea.det2 (Q.edge 0) (Q.edge 1) := by
      have he2 : Q.edge 2 = -(Q.edge 0 + Q.edge 1) := by
        have hc := Q.sum_edge_eq_zero
        rw [Fin.sum_univ_three] at hc
        apply eq_neg_of_add_eq_zero_left
        simpa only [add_assoc, add_comm, add_left_comm] using hc
      have hne : σ 0 ≠ σ 1 := by
        intro h
        exact Fin.zero_ne_one (σ.injective h)
      generalize h0 : σ 0 = a
      generalize h1 : σ 1 = b
      fin_cases a <;> fin_cases b
      all_goals norm_num at h0 h1
      all_goals try { exact (hne (h0.trans h1.symm)).elim }
      · exact Or.inl rfl
      · right
        change PlanarArea.det2 (Q.edge 0) (Q.edge 2) = _
        rw [he2]
        simp only [PlanarArea.det2, PiLp.neg_apply, PiLp.add_apply]
        ring
      · right
        change PlanarArea.det2 (Q.edge 1) (Q.edge 0) = _
        simp only [PlanarArea.det2]
        ring
      · left
        change PlanarArea.det2 (Q.edge 1) (Q.edge 2) = _
        rw [he2]
        simp only [PlanarArea.det2, PiLp.neg_apply, PiLp.add_apply]
        ring
      · left
        change PlanarArea.det2 (Q.edge 2) (Q.edge 0) = _
        rw [he2]
        simp only [PlanarArea.det2, PiLp.neg_apply, PiLp.add_apply]
        ring
      · right
        change PlanarArea.det2 (Q.edge 2) (Q.edge 1) = _
        rw [he2]
        simp only [PlanarArea.det2, PiLp.neg_apply, PiLp.add_apply]
        ring
    have hQpositive : 0 < Q.signedArea := by
      rwa [hQarea]
    have hSarea : S.signedArea = Q.signedArea := by
      rcases hpairSign with hpair | hpair
      · rw [harea S, harea Q]
        change (1 / 2 : ℝ) *
            PlanarArea.det2 (Q.edge (σ 0)) (Q.edge (σ 1)) = _
        rw [hpair]
      · exfalso
        have hneg : S.signedArea = -Q.signedArea := by
          rw [harea S, harea Q]
          change (1 / 2 : ℝ) *
              PlanarArea.det2 (Q.edge (σ 0)) (Q.edge (σ 1)) = _
          rw [hpair]
          ring
        nlinarith
    have hB90S := signedArea_sortedCompanion_eq_companionArea S
      (Equiv.refl (Fin 3)) hSsort
    have hSid : S.sortedCompanion (Equiv.refl (Fin 3)) = S := by
      cases S
      rfl
    rw [hSid] at hB90S
    refine ⟨{
      hullEdgeCount := 3
      hullWalk := S
      hullSort := hSsort
      hullArea_eq := ?_
      τ := Equiv.refl (Fin 3)
      reversalArea := ?_ }⟩
    · calc
        S.companionArea (Equiv.refl (Fin 3)) = S.signedArea := hB90S.symm
        _ = Q.signedArea := hSarea
        _ = signedArea F := hQarea
        _ = hullArea F := hhull.symm
    · have hQid : (Q.permute (Equiv.refl (Fin 3))).signedArea =
          Q.signedArea := by
        cases Q
        rfl
      change (Q.permute (Equiv.refl (Fin 3))).signedArea + signedArea F =
        2 * S.signedArea
      rw [hQid, hQarea, hSarea, hQarea]
      ring

/-- **VIRTUAL-HULL-CERTIFICATE.** This theorem exposes only the downstream
certificate extracted from the verified full hull-block-reversal construction:
existence of an edge permutation with the required signed-area identity. Its
type does not assert that the witness permutation is assembled from hull-chain
block reversals, and it must not be cited as formal certification of that
stronger structural claim. The permuted walk is deliberately not asserted to
be simple. -/
theorem exists_virtualHullBlockReversal {n : ℕ} (F : Polygon E n)
    (hF : IsSimplePositiveCycle F) :
    ∃ τ : Equiv.Perm (Fin n),
      ((closedWalkOfPolygon F).permute τ).signedArea =
        2 * hullArea F - signedArea F := by
  let C : HullWalkReversalAreaCertificate F :=
    (exists_hullWalkReversalAreaCertificate F hF).some
  refine ⟨C.τ, ?_⟩
  have hH := signedArea_sortedCompanion_eq_companionArea C.hullWalk
    (Equiv.refl (Fin C.hullEdgeCount)) C.hullSort
  have hperm : C.hullWalk.sortedCompanion (Equiv.refl _) = C.hullWalk := by
    cases C.hullWalk
    rfl
  rw [hperm, C.hullArea_eq] at hH
  linarith [C.reversalArea]

/-- **CVX (sorted-edge companion inequality).**  For every genuine
positive-area, positively oriented simple polygonal region, the convex
companion obtained by cyclically sorting exactly the same directed boundary
edges satisfies `area(Sor(F)) + area(F) ≥ 2 area(conv(F))`.

Collinear consecutive vertices and repeated edge directions are admitted by
`IsSimplePositiveCycle`; zero edges are removed only at the representation
boundary by its nondegeneracy condition. -/
theorem cvx {n : ℕ} (F : Polygon E n) (hF : IsSimplePositiveCycle F)
    (σ : Equiv.Perm (Fin n))
    (hσ : (closedWalkOfPolygon F).IsCyclicCCWEdgeSort σ) :
    2 * hullArea F ≤ polygonArea F + (closedWalkOfPolygon F).companionArea σ := by
  let Q := closedWalkOfPolygon F
  obtain ⟨τ, hτ⟩ := exists_virtualHullBlockReversal F hF
  let ρ : Equiv.Perm (Fin n) := σ.trans τ.symm
  have hρ : (Q.permute τ).IsCyclicCCWEdgeSort ρ := by
    rcases hσ with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    intro p hp
    simpa only [Q, ρ, ClosedWalk.edge_permute, Equiv.trans_apply,
      Equiv.apply_symm_apply] using hk p hp
  have hwalk : (Q.permute τ).sortedCompanion ρ = Q.sortedCompanion σ := by
    cases Q
    simp [ClosedWalk.sortedCompanion, ClosedWalk.permute, ρ]
  have hcomp : (Q.permute τ).companionArea ρ = Q.companionArea σ := by
    simp only [ClosedWalk.companionArea, hwalk]
  have hbound : 2 * hullArea F - signedArea F ≤ Q.companionArea σ := by
    rw [← hτ]
    exact (edgeSortMax (Q.permute τ) ρ hρ).trans_eq hcomp
  rw [signedArea_eq_polygonArea F hF] at hbound
  linarith

/-! ## Nontriviality and degeneracy checks -/

/-- First vertex of the standard witness triangle. -/
def triA : E := !₂[(0 : ℝ), 0]

/-- Second vertex of the standard witness triangle. -/
def triB : E := !₂[(1 : ℝ), 0]

/-- Third vertex of the standard witness triangle. -/
def triC : E := !₂[(0 : ℝ), 1]

/-- The standard positively oriented right triangle. -/
def triangle : Polygon E 3 :=
  ⟨![triA, triB, triC]⟩

theorem tri_linearIndependent_at_A :
    LinearIndependent ℝ ![triB - triA, triC - triA] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrArg (fun z : E ↦ z 0) h
  have h1 := congrArg (fun z : E ↦ z 1) h
  have hs : s = 0 := by simpa [triA, triB, triC] using h0
  have ht : t = 0 := by simpa [triA, triB, triC] using h1
  exact ⟨hs, ht⟩

theorem tri_linearIndependent_at_B :
    LinearIndependent ℝ ![triA - triB, triC - triB] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrArg (fun z : E ↦ z 0) h
  have h1 := congrArg (fun z : E ↦ z 1) h
  simp [triA, triB, triC] at h0 h1
  constructor <;> linarith

theorem tri_linearIndependent_at_C :
    LinearIndependent ℝ ![triB - triC, triA - triC] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrArg (fun z : E ↦ z 0) h
  have h1 := congrArg (fun z : E ↦ z 1) h
  simp [triA, triB, triC] at h0 h1
  constructor <;> linarith

@[simp] theorem triA_ne_triB : triA ≠ triB := by
  intro h
  have := congrArg (fun z : E ↦ z 0) h
  norm_num [triA, triB] at this

@[simp] theorem triA_ne_triC : triA ≠ triC := by
  intro h
  have := congrArg (fun z : E ↦ z 1) h
  norm_num [triA, triC] at this

@[simp] theorem triB_ne_triC : triB ≠ triC := by
  intro h
  have := congrArg (fun z : E ↦ z 0) h
  norm_num [triB, triC] at this

@[simp] theorem triB_ne_triA : triB ≠ triA := triA_ne_triB.symm

@[simp] theorem triC_ne_triA : triC ≠ triA := triA_ne_triC.symm

@[simp] theorem triC_ne_triB : triC ≠ triB := triB_ne_triC.symm

theorem triangle_edge_inter_01 :
    triangle.edgeSet ℝ 0 ∩ triangle.edgeSet ℝ 1 =
      edgeEndpoints triangle 0 ∩ edgeEndpoints triangle 1 := by
  change affineSegment ℝ triA triB ∩ affineSegment ℝ triB triC =
    {triA, triB} ∩ {triB, triC}
  simp_rw [affineSegment_eq_segment]
  rw [segment_symm ℝ triA triB,
    segment_inter_eq_endpoint_of_linearIndependent_sub ℝ tri_linearIndependent_at_B]
  ext x
  aesop

theorem triangle_edge_inter_02 :
    triangle.edgeSet ℝ 0 ∩ triangle.edgeSet ℝ 2 =
      edgeEndpoints triangle 0 ∩ edgeEndpoints triangle 2 := by
  change affineSegment ℝ triA triB ∩ affineSegment ℝ triC triA =
    {triA, triB} ∩ {triC, triA}
  simp_rw [affineSegment_eq_segment]
  rw [segment_symm ℝ triC triA,
    segment_inter_eq_endpoint_of_linearIndependent_sub ℝ tri_linearIndependent_at_A]
  ext x
  aesop

theorem triangle_edge_inter_12 :
    triangle.edgeSet ℝ 1 ∩ triangle.edgeSet ℝ 2 =
      edgeEndpoints triangle 1 ∩ edgeEndpoints triangle 2 := by
  change affineSegment ℝ triB triC ∩ affineSegment ℝ triC triA =
    {triB, triC} ∩ {triC, triA}
  simp_rw [affineSegment_eq_segment]
  rw [segment_symm ℝ triB triC,
    segment_inter_eq_endpoint_of_linearIndependent_sub ℝ tri_linearIndependent_at_C]
  ext x
  aesop

theorem triangle_edge_inter_10 :
    triangle.edgeSet ℝ 1 ∩ triangle.edgeSet ℝ 0 =
      edgeEndpoints triangle 1 ∩ edgeEndpoints triangle 0 := by
  rw [inter_comm (triangle.edgeSet ℝ 1) (triangle.edgeSet ℝ 0),
    inter_comm (edgeEndpoints triangle 1) (edgeEndpoints triangle 0)]
  exact triangle_edge_inter_01

theorem triangle_edge_inter_20 :
    triangle.edgeSet ℝ 2 ∩ triangle.edgeSet ℝ 0 =
      edgeEndpoints triangle 2 ∩ edgeEndpoints triangle 0 := by
  rw [inter_comm (triangle.edgeSet ℝ 2) (triangle.edgeSet ℝ 0),
    inter_comm (edgeEndpoints triangle 2) (edgeEndpoints triangle 0)]
  exact triangle_edge_inter_02

theorem triangle_edge_inter_21 :
    triangle.edgeSet ℝ 2 ∩ triangle.edgeSet ℝ 1 =
      edgeEndpoints triangle 2 ∩ edgeEndpoints triangle 1 := by
  rw [inter_comm (triangle.edgeSet ℝ 2) (triangle.edgeSet ℝ 1),
    inter_comm (edgeEndpoints triangle 2) (edgeEndpoints triangle 1)]
  exact triangle_edge_inter_12

theorem triangle_vertices_injective : Function.Injective triangle.vertices := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [triangle]

theorem triangle_hasNondegenerateEdges : triangle.HasNondegenerateEdges := by
  intro i
  fin_cases i <;>
    simp [triangle, finRotate_apply, Fin.add_def]

theorem triangle_signedArea : signedArea triangle = 1 / 2 := by
  norm_num [signedArea, triangle, triA, triB, triC, PlanarArea.det2,
    Fin.sum_univ_three, finRotate_apply, Fin.add_def]

/-- Trap-2 witness: the headline CVX hypotheses are inhabited by a genuine
positive-area simple polygonal region, not merely by a degenerate walk. -/
theorem triangle_isSimplePositiveCycle : IsSimplePositiveCycle triangle := by
  refine ⟨by norm_num, triangle_vertices_injective, triangle_hasNondegenerateEdges, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals simp at hij
    · exact triangle_edge_inter_01
    · exact triangle_edge_inter_02
    · exact triangle_edge_inter_10
    · exact triangle_edge_inter_12
    · exact triangle_edge_inter_20
    · exact triangle_edge_inter_21
  · rw [triangle_signedArea]
    norm_num

/-- The triangle's edge order is already a cyclic counterclockwise angular
sort (with the positive horizontal ray as cut). -/
theorem triangle_isCyclicCCWEdgeSort :
    (closedWalkOfPolygon triangle).IsCyclicCCWEdgeSort (Equiv.refl (Fin 3)) := by
  refine ⟨0, ?_⟩
  rintro ⟨i, j⟩ hij
  fin_cases i <;> fin_cases j
  all_goals
    norm_num at hij
  all_goals
    norm_num [ClosedWalk.IsCyclicCCWEdgeSort, polarLEIgnoringZero, polarLE,
      inUpperHalf, closedWalkOfPolygon, edgeVec, triangle, triA, triB, triC,
      PlanarArea.det2,
      finRotate_apply, Fin.add_def]

/-- The triangle closed walk has strictly positive signed area. -/
theorem triangle_closedWalk_signedArea :
    (closedWalkOfPolygon triangle).signedArea = 1 / 2 := by
  have h0 : Finset.Iio (0 : Fin 3) = ∅ := by decide
  have h1 : Finset.Iio (1 : Fin 3) = {0} := by decide
  have h2 : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
  norm_num [ClosedWalk.signedArea, closedWalkOfPolygon, edgeVec, triangle,
    triA, triB, triC, PlanarArea.det2, Fin.sum_univ_three, h0, h1, h2,
    finRotate_apply, Fin.add_def]
  rfl

/-- A closed walk consisting entirely of zero edges. -/
def zeroWalk (n : ℕ) : ClosedWalk n where
  edge := fun _ ↦ 0
  sum_edge_eq_zero := by simp

/-- Degenerate closed walks have zero signed area. -/
@[simp] theorem signedArea_zeroWalk (n : ℕ) : (zeroWalk n).signedArea = 0 := by
  simp [ClosedWalk.signedArea, zeroWalk, PlanarArea.det2]

/-- Every permutation is a legal angular sort of an all-zero walk. -/
theorem zeroWalk_isCyclicCCWEdgeSort (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (zeroWalk n).IsCyclicCCWEdgeSort σ := by
  refine ⟨0, ?_⟩
  intro p hp
  exact Or.inl rfl

end MathLab.PolygonRearrangement

#print axioms MathLab.PolygonRearrangement.EdgeChain.lineIntegral_reverse
#print axioms MathLab.PolygonRearrangement.enclosedRegion_eq_triangleFace_of_three
#print axioms MathLab.PolygonRearrangement.exists_positiveEarRemoval
#print axioms MathLab.PolygonRearrangement.exists_positiveTriangulation
#print axioms MathLab.PolygonRearrangement.signedArea_eq_polygonArea
#print axioms MathLab.PolygonRearrangement.exists_isCyclicCCWEdgeSort
#print axioms MathLab.PolygonRearrangement.isCyclicCCWEdgeSort_refl_of_injective_strictRadial_support
#print axioms MathLab.PolygonRearrangement.sortedSignedArea_max
#print axioms MathLab.PolygonRearrangement.signedArea_sortedCompanion_eq_companionArea
#print axioms MathLab.PolygonRearrangement.edgeSortMax
#print axioms MathLab.PolygonRearrangement.strictRadialFan_hullBoundaryBlockCertificate
#print axioms MathLab.PolygonRearrangement.exists_virtualHullBlockReversal_of_strictRadialFan
#print axioms MathLab.PolygonRearrangement.exists_virtualHullBlockReversal
#print axioms MathLab.PolygonRearrangement.cvx
#print axioms MathLab.PolygonRearrangement.triangle_isSimplePositiveCycle
#print axioms MathLab.PolygonRearrangement.triangle_isCyclicCCWEdgeSort
