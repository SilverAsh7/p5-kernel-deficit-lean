/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonEarInductionProofScratch
import MathLab.Geometry.PolygonEarBaseDiagonalScratch
import MathLab.Geometry.PolygonSplitOrientationScratch
import MathLab.Geometry.PositiveEarRemovalProofScratch

/-!
# Packaging a finite empty ear as a production ear removal

This off-aggregate module identifies the forward diagonal child with the
literal `Fin.succAbove` deletion used by `PositiveEarRemoval`.  The child is
read from the old successor of the deleted vertex, while `eraseVertex` is
read from its least surviving linear index; the two presentations differ by
one cyclic rotation.
-/

open MeasureTheory Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonEarRemovalPackagingScratch

open PolygonDiagonalSplitScratch
open PolygonDirectionCoordinateScratch
open PolygonEarInductionProofScratch
open PolygonEarBaseDiagonalScratch
open PolygonEarSelectorGeometryScratch
open PolygonFinZModBridgeScratch
open PolygonJordanBridgeScratch
open PolygonSplitEarLiftScratch
open PolygonSplitOrientationScratch
open PositiveEarRemovalProofScratch

/-! ## The cyclic index bridge for literal deletion -/

/-- Reading the surviving linear list from the old successor, cyclically,
recovers the forward old cyclic order with the deleted index skipped. -/
theorem succAbove_shift_eq_cyclic_succ {m : ℕ}
    (i : Fin (m + 4)) (t : ZMod (m + 3)) :
    i.succAbove
        (zmodToFin (((i.val : ℕ) : ZMod (m + 3)) + t)) =
      zmodToFin
        (finToZMod i + 1 + ((t.val : ℕ) : ZMod (m + 4))) := by
  have hi_lt : i.val < m + 4 := i.isLt
  have ht_lt : t.val < m + 3 := ZMod.val_lt t
  have ht_lt' : t.val < m + 4 := by omega
  have hq :
      (i.val % (m + 3) + t.val) % (m + 3) =
        (i.val + t.val) % (m + 3) := by
    calc
      (i.val % (m + 3) + t.val) % (m + 3) =
          (i.val % (m + 3) + t.val % (m + 3)) % (m + 3) := by
            rw [Nat.mod_eq_of_lt ht_lt]
      _ = (i.val + t.val) % (m + 3) :=
        (Nat.add_mod i.val t.val (m + 3)).symm
  have hr :
      ((i.val % (m + 4) + 1) % (m + 4) +
          t.val % (m + 4)) % (m + 4) =
        (i.val + 1 + t.val) % (m + 4) := by
    calc
      ((i.val % (m + 4) + 1) % (m + 4) +
          t.val % (m + 4)) % (m + 4) =
          ((i.val + 1) % (m + 4) +
            t.val % (m + 4)) % (m + 4) := by
              rw [Nat.mod_eq_of_lt hi_lt]
      _ = (i.val + 1 + t.val) % (m + 4) :=
        (Nat.add_mod (i.val + 1) t.val (m + 4)).symm
  apply Fin.ext
  simp only [Fin.succAbove, zmodToFin, finToZMod, ZMod.val_add,
    ZMod.val_natCast, show m + 1 + 3 = m + 4 by omega,
    ZMod.val_one'' (by omega : m + 4 ≠ 1)]
  split_ifs with h
  · simp only [Fin.val_castSucc]
    rw [hq, hr]
    change (i.val % (m + 3) + t.val) % (m + 3) < i.val at h
    rw [hq] at h
    have hsum_ge : m + 3 ≤ i.val + t.val := by
      by_contra hnot
      have hsum_lt : i.val + t.val < m + 3 := by omega
      rw [Nat.mod_eq_of_lt hsum_lt] at h
      exact (not_lt_of_ge (Nat.le_add_right i.val t.val)) h
    have hq_rem_lt : i.val + t.val - (m + 3) < m + 3 := by omega
    have hr_rem_lt : i.val + 1 + t.val - (m + 4) < m + 4 := by omega
    rw [Nat.mod_eq_sub_mod hsum_ge, Nat.mod_eq_of_lt hq_rem_lt,
      Nat.mod_eq_sub_mod (by omega : m + 4 ≤ i.val + 1 + t.val),
      Nat.mod_eq_of_lt hr_rem_lt]
    omega
  · simp only [Fin.val_succ]
    rw [hq, hr]
    change ¬(i.val % (m + 3) + t.val) % (m + 3) < i.val at h
    rw [hq] at h
    have hsum_lt : i.val + t.val < m + 3 := by
      by_contra hnot
      have hsum_ge : m + 3 ≤ i.val + t.val := by omega
      have hq_rem_lt : i.val + t.val - (m + 3) < m + 3 := by omega
      have hq_val :
          (i.val + t.val) % (m + 3) =
            i.val + t.val - (m + 3) := by
        rw [Nat.mod_eq_sub_mod hsum_ge, Nat.mod_eq_of_lt hq_rem_lt]
      rw [hq_val] at h
      apply h
      omega
    rw [Nat.mod_eq_of_lt hsum_lt,
      Nat.mod_eq_of_lt (by omega : i.val + 1 + t.val < m + 4)]
    omega

/-! ## Structural deletion before orientation is known -/

/-- A genuine internal predecessor--successor chord supplies the entire
edge-intersection field of the literal deletion.  Positivity is deliberately
absent: it is obtained later from the positively oriented diagonal child. -/
theorem eraseVertex_edges_meet_of_diagonal {n : ℕ}
    (F : Polygon E (n + 2)) (hF : IsSimplePositiveCycle F)
    (i : Fin (n + 2))
    (hdiag : ∀ k : Fin (n + 2),
      Disjoint
        (openSegment ℝ (F ((finRotate (n + 2)).symm i))
          (F (finRotate (n + 2) i)))
        (F.edgeSet ℝ k)) :
    ∀ j k : Fin (n + 1), j ≠ k →
      (eraseVertex F i).edgeSet ℝ j ∩
          (eraseVertex F i).edgeSet ℝ k =
        edgeEndpoints (eraseVertex F i) j ∩
          edgeEndpoints (eraseVertex F i) k := by
  by_cases hi0 : i = 0
  · subst i
    have hpred : (finRotate (n + 2)).symm (0 : Fin (n + 2)) =
        Fin.last (n + 1) := by
      apply (finRotate (n + 2)).injective
      simp
    have hdiag0 : ∀ k : Fin (n + 2),
        Disjoint
          (openSegment ℝ (F (Fin.last (n + 1))) (F 1))
          (F.edgeSet ℝ k) := by
      simpa only [hpred, finRotate_apply_zero] using hdiag
    intro j k hjk
    by_cases hj : j = Fin.last n
    · subst j
      exact edgeSet_eraseVertex_zero_last_inter_of_diagonal
        F hF hdiag0 k hjk.symm
    by_cases hk : k = Fin.last n
    · subst k
      rw [Set.inter_comm ((eraseVertex F 0).edgeSet ℝ j),
        Set.inter_comm (edgeEndpoints (eraseVertex F 0) j)]
      exact edgeSet_eraseVertex_zero_last_inter_of_diagonal
        F hF hdiag0 j hj
    exact edgeSet_eraseVertex_zero_inter_of_ne_last
      F hF j k hj hk hjk
  by_cases hilast : i = Fin.last (n + 1)
  · subst i
    have hpred :
        (finRotate (n + 2)).symm (Fin.last (n + 1)) =
          (Fin.last n).castSucc := by
      apply (finRotate (n + 2)).injective
      simp
    have hdiagLast : ∀ k : Fin (n + 2),
        Disjoint
          (openSegment ℝ (F (Fin.last n).castSucc) (F 0))
          (F.edgeSet ℝ k) := by
      simpa only [hpred, finRotate_last] using hdiag
    intro j k hjk
    by_cases hj : j = Fin.last n
    · subst j
      exact edgeSet_eraseVertex_last_last_inter_of_diagonal
        F hF hdiagLast k hjk.symm
    by_cases hk : k = Fin.last n
    · subst k
      rw [Set.inter_comm
          ((eraseVertex F (Fin.last (n + 1))).edgeSet ℝ j),
        Set.inter_comm
          (edgeEndpoints (eraseVertex F (Fin.last (n + 1))) j)]
      exact edgeSet_eraseVertex_last_last_inter_of_diagonal
        F hF hdiagLast j hj
    exact edgeSet_eraseVertex_last_inter_of_ne_last
      F hF j k hj hk hjk
  · intro j k hjk
    by_cases hj : j = i.pred hi0
    · subst j
      exact edgeSet_eraseVertex_interior_pred_inter_of_diagonal
        F hF i hi0 hilast hdiag k hjk.symm
    by_cases hk : k = i.pred hi0
    · subst k
      rw [Set.inter_comm ((eraseVertex F i).edgeSet ℝ j),
        Set.inter_comm (edgeEndpoints (eraseVertex F i) j)]
      exact edgeSet_eraseVertex_interior_pred_inter_of_diagonal
        F hF i hi0 hilast hdiag j hj
    exact edgeSet_eraseVertex_interior_inter_of_ne_pred
      F hF i hi0 hilast j k hj hk hjk

/-! ## The two special child cardinalities of an ear-base split -/

@[simp] theorem succ_sub_pred_val {m : ℕ} (k : ZMod (m + 4)) :
    ((k + 1) - (k - 1)).val = 2 := by
  rw [show (k + 1) - (k - 1) = (2 : ZMod (m + 4)) by ring,
    ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega)]

@[simp] theorem pred_sub_succ_val {m : ℕ} (k : ZMod (m + 4)) :
    ((k - 1) - (k + 1)).val = m + 2 := by
  have h2lt : 2 < m + 4 := by omega
  have h2val : (2 : ZMod (m + 4)).val = 2 := by
    rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt h2lt]
  have htwo : (2 : ZMod (m + 4)) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [h2val, ZMod.val_zero] at this
    omega
  rw [show (k - 1) - (k + 1) = -(2 : ZMod (m + 4)) by ring,
    ZMod.neg_val, if_neg htwo, h2val]
  omega

@[simp] theorem splitParameter_pred_succ {m : ℕ}
    (k : ZMod (m + 4)) :
    splitParameter (k - 1) (k + 1) = 0 := by
  simp only [splitParameter, succ_sub_pred_val]

@[simp] theorem splitParameter_succ_pred {m : ℕ}
    (k : ZMod (m + 4)) :
    splitParameter (k + 1) (k - 1) = m := by
  simp only [splitParameter, pred_sub_succ_val]
  omega

/-! ## Index equivalences for the two children -/

/-- Reindex the reverse (remainder) child by the literal deletion count. -/
def remainderIndexEquiv {m : ℕ} (k : ZMod (m + 4)) :
    ZMod (splitParameter (k + 1) (k - 1) + 3) ≃+* ZMod (m + 3) :=
  ZMod.ringEquivCongr
    (congrArg (fun r : ℕ => r + 3) (splitParameter_succ_pred k))

/-- Reindex the forward ear child by `ZMod 3`. -/
def triangleIndexEquiv {m : ℕ} (k : ZMod (m + 4)) :
    ZMod (splitParameter (k - 1) (k + 1) + 3) ≃+* ZMod 3 :=
  ZMod.ringEquivCongr
    (congrArg (fun r : ℕ => r + 3) (splitParameter_pred_succ k))

@[simp] theorem remainderIndexEquiv_val {m : ℕ} (k : ZMod (m + 4))
    (t : ZMod (splitParameter (k + 1) (k - 1) + 3)) :
    (remainderIndexEquiv k t).val = t.val := by
  exact ZMod.ringEquivCongr_val _ t

@[simp] theorem triangleIndexEquiv_val {m : ℕ} (k : ZMod (m + 4))
    (t : ZMod (splitParameter (k - 1) (k + 1) + 3)) :
    (triangleIndexEquiv k t).val = t.val := by
  exact ZMod.ringEquivCongr_val _ t

/-! ## The remainder child is the rotated literal deletion -/

/-- Vertexwise identification of the diagonal remainder child with the
canonical pre-polygon of `eraseVertex`, after the single cyclic shift forced
by `Fin.succAbove`'s linearly ordered presentation. -/
theorem remainderChild_vertex_eq_rotatedErase {m : ℕ}
    (F : Polygon E (m + 4))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ a b : Fin (m + 4), a ≠ b →
      F.edgeSet ℝ a ∩ F.edgeSet ℝ b =
        edgeEndpoints F a ∩ edgeEndpoints F b)
    (i : Fin (m + 4))
    (hEraseInjective : Function.Injective (eraseVertex F i).vertices)
    (hEraseEdges : ∀ a b : Fin (m + 3), a ≠ b →
      (eraseVertex F i).edgeSet ℝ a ∩
          (eraseVertex F i).edgeSet ℝ b =
        edgeEndpoints (eraseVertex F i) a ∩
          edgeEndpoints (eraseVertex F i) b)
    (hbase : IsDiagonal (toPrePolygon F hInjective hEdges)
      (finToZMod i - 1) (finToZMod i + 1))
    (t : ZMod (splitParameter (finToZMod i + 1)
      (finToZMod i - 1) + 3)) :
    (splitPrePolygon (toPrePolygon F hInjective hEdges)
        (isDiagonal_symm hbase)).vertex t =
      ((toPrePolygon (eraseVertex F i) hEraseInjective hEraseEdges).rotate
          ((i.val : ℕ) : ZMod (m + 3))).vertex
        (remainderIndexEquiv (finToZMod i) t) := by
  simp only [splitPrePolygon_vertex, splitVertex,
    Schoenflies.PrePolygon.rotate_vertex, toPrePolygon_vertex_zmod,
    eraseVertex_apply]
  exact congrArg F
    (succAbove_shift_eq_cyclic_succ i
      (remainderIndexEquiv (finToZMod i) t)).symm

/-! ## Reindexing invariance for pre-polygons -/

/-- A cyclic ring equivalence carrying every listed vertex to the
corresponding listed vertex preserves the literal carrier. -/
theorem prePolygon_carrier_eq_of_ringEquiv_vertices {a b : ℕ}
    (P : Schoenflies.PrePolygon a) (Q : Schoenflies.PrePolygon b)
    (e : ZMod (a + 3) ≃+* ZMod (b + 3))
    (hvertex : ∀ t, P.vertex t = Q.vertex (e t)) :
    P.carrier = Q.carrier := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨t, ht⟩
    apply Set.mem_iUnion_of_mem (e t)
    simpa only [Schoenflies.PrePolygon.edge, hvertex, map_add, map_one]
      using ht
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨u, hu⟩
    apply Set.mem_iUnion_of_mem (e.symm u)
    have hv₀ := hvertex (e.symm u)
    have hv₁ := hvertex (e.symm u + 1)
    simp only [e.apply_symm_apply] at hv₀
    rw [map_add, map_one, e.apply_symm_apply] at hv₁
    simpa only [Schoenflies.PrePolygon.edge, hv₀, hv₁] using hu

/-- The same vertexwise cyclic equivalence preserves the oriented shoelace
sum, not merely its absolute value. -/
theorem prePolygonShoelace_eq_of_ringEquiv_vertices {a b : ℕ}
    (P : Schoenflies.PrePolygon a) (Q : Schoenflies.PrePolygon b)
    (e : ZMod (a + 3) ≃+* ZMod (b + 3))
    (hvertex : ∀ t, P.vertex t = Q.vertex (e t)) :
    prePolygonShoelace P = prePolygonShoelace Q := by
  unfold prePolygonShoelace
  congr 1
  calc
    (∑ t : ZMod (a + 3),
        PlanarArea.det2 (P.vertex t) (P.vertex (t + 1))) =
        ∑ t : ZMod (a + 3),
          PlanarArea.det2 (Q.vertex (e t)) (Q.vertex (e t + 1)) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [hvertex t, hvertex (t + 1), map_add, map_one]
    _ = ∑ u : ZMod (b + 3),
          PlanarArea.det2 (Q.vertex u) (Q.vertex (u + 1)) := by
      exact Equiv.sum_comp e.toEquiv
        (fun u : ZMod (b + 3) =>
          PlanarArea.det2 (Q.vertex u) (Q.vertex (u + 1)))

/-- Cyclically rotating the starting index of a pre-polygon preserves its
oriented shoelace sum. -/
theorem prePolygonShoelace_rotate {m : ℕ}
    (P : Schoenflies.PrePolygon m) (s : ZMod (m + 3)) :
    prePolygonShoelace (P.rotate s) = prePolygonShoelace P := by
  unfold prePolygonShoelace
  congr 1
  calc
    (∑ t : ZMod (m + 3),
        PlanarArea.det2 ((P.rotate s).vertex t)
          ((P.rotate s).vertex (t + 1))) =
        ∑ t : ZMod (m + 3),
          PlanarArea.det2 (P.vertex (s + t))
            (P.vertex (s + t + 1)) := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [Schoenflies.PrePolygon.rotate_vertex]
      congr 2
      ring
    _ = ∑ u : ZMod (m + 3),
          PlanarArea.det2 (P.vertex u) (P.vertex (u + 1)) := by
      exact Equiv.sum_comp (Equiv.addLeft s)
        (fun u : ZMod (m + 3) =>
          PlanarArea.det2 (P.vertex u) (P.vertex (u + 1)))

/-! ## Literal deletion as the reverse diagonal child -/

/-- The reverse child cut off by an ear base has exactly the literal
`eraseVertex` boundary and signed area.  Both identities use the same cyclic
reindexing, preventing a carrier/area propagation mismatch. -/
theorem remainderChild_carrier_shoelace_eq_eraseVertex {m : ℕ}
    (F : Polygon E (m + 4)) (hF : IsSimplePositiveCycle F)
    (i : Fin (m + 4))
    (hbase : IsDiagonal (toPrePolygon F hF.2.1 hF.2.2.2.1)
      (finToZMod i - 1) (finToZMod i + 1)) :
    let R := splitPrePolygon (toPrePolygon F hF.2.1 hF.2.2.2.1)
      (isDiagonal_symm hbase)
    R.carrier = (eraseVertex F i).boundary ℝ ∧
      prePolygonShoelace R = signedArea (eraseVertex F i) := by
  let pred : Fin (m + 4) := (finRotate (m + 4)).symm i
  let succ : Fin (m + 4) := finRotate (m + 4) i
  have hFinBase : IsFinDiagonal F pred succ := by
    apply (isDiagonal_toPrePolygon_iff
      F hF.2.1 hF.2.2.2.1 pred succ).mp
    simpa only [pred, succ, finToZMod_finRotate_symm,
      finToZMod_finRotate] using hbase
  have hEraseInjective :
      Function.Injective (eraseVertex F i).vertices :=
    hF.2.1.comp Fin.succAbove_right_injective
  have hEraseEdges : ∀ a b : Fin (m + 3), a ≠ b →
      (eraseVertex F i).edgeSet ℝ a ∩
          (eraseVertex F i).edgeSet ℝ b =
        edgeEndpoints (eraseVertex F i) a ∩
          edgeEndpoints (eraseVertex F i) b :=
    eraseVertex_edges_meet_of_diagonal F hF i hFinBase.2.2.2
  let P := toPrePolygon F hF.2.1 hF.2.2.2.1
  let Q := toPrePolygon (eraseVertex F i) hEraseInjective hEraseEdges
  let R := splitPrePolygon P (isDiagonal_symm hbase)
  let s : ZMod (m + 3) := ((i.val : ℕ) : ZMod (m + 3))
  let e := remainderIndexEquiv (finToZMod i)
  have hvertex : ∀ t, R.vertex t = (Q.rotate s).vertex (e t) := by
    intro t
    simpa only [P, Q, R, s, e] using
      remainderChild_vertex_eq_rotatedErase
        F hF.2.1 hF.2.2.2.1 i hEraseInjective hEraseEdges hbase t
  have hcarrier : R.carrier = (Q.rotate s).carrier :=
    prePolygon_carrier_eq_of_ringEquiv_vertices R (Q.rotate s) e hvertex
  have hshoe : prePolygonShoelace R =
      prePolygonShoelace (Q.rotate s) :=
    prePolygonShoelace_eq_of_ringEquiv_vertices R (Q.rotate s) e hvertex
  refine ⟨?_, ?_⟩
  · calc
      R.carrier = (Q.rotate s).carrier := hcarrier
      _ = Q.carrier := Q.carrier_rotate s
      _ = (eraseVertex F i).boundary ℝ := by
        exact toPrePolygon_carrier_eq_boundary
          (eraseVertex F i) hEraseInjective hEraseEdges
  · calc
      prePolygonShoelace R = prePolygonShoelace (Q.rotate s) := hshoe
      _ = prePolygonShoelace Q := prePolygonShoelace_rotate Q s
      _ = signedArea (eraseVertex F i) := by
        exact prePolygonShoelace_toPrePolygon
          (eraseVertex F i) hEraseInjective hEraseEdges

/-! ## Reverse bridge from a pre-polygon to the production representation -/

/-- The literal production polygon obtained by reading a pre-polygon through
the public `Fin`/`ZMod` equivalence. -/
def productionPolygon {m : ℕ} (P : Schoenflies.PrePolygon m) :
    Polygon E (m + 3) :=
  ⟨fun i => P.vertex (finToZMod i)⟩

@[simp] theorem productionPolygon_apply {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i : Fin (m + 3)) :
    productionPolygon P i = P.vertex (finToZMod i) := rfl

theorem productionPolygon_edgeSet {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i : Fin (m + 3)) :
    (productionPolygon P).edgeSet ℝ i = P.edge (finToZMod i) := by
  simp only [Polygon.edgeSet, affineSegment_eq_segment,
    Schoenflies.PrePolygon.edge, productionPolygon_apply,
    ← finToZMod_finRotate]

/-- The reverse bridge preserves the literal finite union of closed edges. -/
theorem productionPolygon_boundary {m : ℕ}
    (P : Schoenflies.PrePolygon m) :
    (productionPolygon P).boundary ℝ = P.carrier := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    rw [productionPolygon_edgeSet] at hi
    exact Set.mem_iUnion_of_mem (finToZMod i) hi
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨t, ht⟩
    apply Set.mem_iUnion_of_mem (zmodToFin t)
    rw [productionPolygon_edgeSet, finToZMod_zmodToFin]
    exact ht

/-- The reverse bridge preserves the oriented shoelace, including sign. -/
theorem signedArea_productionPolygon {m : ℕ}
    (P : Schoenflies.PrePolygon m) :
    signedArea (productionPolygon P) = prePolygonShoelace P := by
  unfold signedArea prePolygonShoelace
  have hsum :
      (∑ i : Fin (m + 3),
        PlanarArea.det2 (productionPolygon P i)
          (productionPolygon P (finRotate (m + 3) i))) =
        ∑ i : Fin (m + 3),
          PlanarArea.det2 (P.vertex (finToZMod i))
            (P.vertex (finToZMod i + 1)) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [productionPolygon_apply, finToZMod_finRotate]
  rw [hsum]
  have hreindex :
      (∑ i : Fin (m + 3),
          PlanarArea.det2 (P.vertex (finToZMod i))
            (P.vertex (finToZMod i + 1))) =
        ∑ t : ZMod (m + 3),
          PlanarArea.det2 (P.vertex t) (P.vertex (t + 1)) := by
    exact Equiv.sum_comp (finZModEquiv m)
      (fun t : ZMod (m + 3) =>
        PlanarArea.det2 (P.vertex t) (P.vertex (t + 1)))
  rw [hreindex]
  ring

/-- A positively oriented pre-polygon gives the exact production simple
positive-cycle package, with no loss of its redundant-vertex convention. -/
theorem productionPolygon_isSimplePositiveCycle {m : ℕ}
    (P : Schoenflies.PrePolygon m)
    (hArea : 0 < prePolygonShoelace P) :
    IsSimplePositiveCycle (productionPolygon P) := by
  have hInjective : Function.Injective (productionPolygon P).vertices := by
    intro i j hij
    exact (finZModEquiv m).injective (P.vertex_inj hij)
  refine ⟨by omega, hInjective,
    hasNondegenerateEdges_of_injective _ (by omega) hInjective, ?_, ?_⟩
  · apply edge_inter_eq_endpoints_inter_of_subset
    intro i j hij x hx
    have hz : finToZMod i ≠ finToZMod j :=
      (finZModEquiv m).injective.ne hij
    have hxi : x ∈
        ({P.vertex (finToZMod i), P.vertex (finToZMod i + 1)} : Set E) :=
      P.edges_meet (finToZMod i) (finToZMod j) hz (by
        simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          productionPolygon_apply, ← finToZMod_finRotate,
          Schoenflies.PrePolygon.edge] using hx)
    have hxj : x ∈
        ({P.vertex (finToZMod j), P.vertex (finToZMod j + 1)} : Set E) :=
      P.edges_meet (finToZMod j) (finToZMod i) hz.symm (by
        simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          productionPolygon_apply, ← finToZMod_finRotate,
          Schoenflies.PrePolygon.edge, Set.mem_inter_iff] using
            And.intro hx.2 hx.1)
    simpa only [Set.mem_inter_iff, edgeEndpoints, productionPolygon_apply,
      finToZMod_finRotate] using And.intro hxi hxj
  · rw [signedArea_productionPolygon]
    exact hArea

/-! ## Cardinality-normalized cyclic reindexing -/

/-- Rebuild a pre-polygon on an equal-cardinality `ZMod` presentation.  A
ring equivalence is used because it preserves cyclic successor exactly. -/
def reindexPrePolygon {a b : ℕ} (P : Schoenflies.PrePolygon a)
    (e : ZMod (b + 3) ≃+* ZMod (a + 3)) :
    Schoenflies.PrePolygon b where
  vertex i := P.vertex (e i)
  vertex_inj i j hij := e.injective (P.vertex_inj hij)
  edges_meet i j hij := by
    simpa only [map_add, map_one] using
      P.edges_meet (e i) (e j) (e.injective.ne hij)

@[simp] theorem reindexPrePolygon_vertex {a b : ℕ}
    (P : Schoenflies.PrePolygon a)
    (e : ZMod (b + 3) ≃+* ZMod (a + 3)) (i : ZMod (b + 3)) :
    (reindexPrePolygon P e).vertex i = P.vertex (e i) := rfl

theorem reindexPrePolygon_carrier {a b : ℕ}
    (P : Schoenflies.PrePolygon a)
    (e : ZMod (b + 3) ≃+* ZMod (a + 3)) :
    (reindexPrePolygon P e).carrier = P.carrier := by
  exact prePolygon_carrier_eq_of_ringEquiv_vertices
    (reindexPrePolygon P e) P e fun _ => rfl

theorem prePolygonShoelace_reindexPrePolygon {a b : ℕ}
    (P : Schoenflies.PrePolygon a)
    (e : ZMod (b + 3) ≃+* ZMod (a + 3)) :
    prePolygonShoelace (reindexPrePolygon P e) =
      prePolygonShoelace P := by
  exact prePolygonShoelace_eq_of_ringEquiv_vertices
    (reindexPrePolygon P e) P e fun _ => rfl

/-! ## The normalized three-vertex ear child -/

def normalizedEarChild {m : ℕ}
    (P : Schoenflies.PrePolygon (m + 1)) (k : ZMod (m + 4))
    (hbase : IsDiagonal P (k - 1) (k + 1)) :
    Schoenflies.PrePolygon 0 :=
  reindexPrePolygon (splitPrePolygon P hbase) (triangleIndexEquiv k).symm

@[simp] theorem normalizedEarChild_vertex {m : ℕ}
    (P : Schoenflies.PrePolygon (m + 1)) (k : ZMod (m + 4))
    (hbase : IsDiagonal P (k - 1) (k + 1)) (r : ZMod 3) :
    (normalizedEarChild P k hbase).vertex r =
      P.vertex (k - 1 + ((r.val : ℕ) : ZMod (m + 4))) := by
  simp only [normalizedEarChild, reindexPrePolygon_vertex,
    splitPrePolygon_vertex, splitVertex]
  have hv : ((triangleIndexEquiv k).symm r).val = r.val := by
    rw [triangleIndexEquiv, ZMod.ringEquivCongr_symm]
    exact ZMod.ringEquivCongr_val _ r
  rw [hv]

/-- The closed bounded side of the three-vertex diagonal child is exactly
the production ear face selected by predecessor, ear, and successor. -/
theorem earChild_closure_inside_eq_triangleFace {m : ℕ}
    (F : Polygon E (m + 4)) (hF : IsSimplePositiveCycle F)
    (i : Fin (m + 4))
    (hbase : IsDiagonal (toPrePolygon F hF.2.1 hF.2.2.2.1)
      (finToZMod i - 1) (finToZMod i + 1))
    (hinside : openSegment ℝ
        ((toPrePolygon F hF.2.1 hF.2.2.2.1).vertex (finToZMod i - 1))
        ((toPrePolygon F hF.2.1 hF.2.2.2.1).vertex (finToZMod i + 1)) ⊆
      Schoenflies.inside
        (toPrePolygon F hF.2.1 hF.2.2.2.1).carrier) :
    closure (Schoenflies.inside
        (splitPrePolygon (toPrePolygon F hF.2.1 hF.2.2.2.1)
          hbase).carrier) =
      triangleFace F (earTriple i) := by
  let P := toPrePolygon F hF.2.1 hF.2.2.2.1
  let k : ZMod (m + 4) := finToZMod i
  let T := splitPrePolygon P hbase
  let T0 := normalizedEarChild P k hbase
  let G := productionPolygon T0
  have hPArea : 0 < prePolygonShoelace P := by
    dsimp only [P]
    rw [prePolygonShoelace_toPrePolygon]
    exact hF.2.2.2.2
  have hTArea : 0 < prePolygonShoelace T := by
    exact (splitPrePolygon_shoelace_pos P hbase hinside hPArea).1
  have hT0Area : 0 < prePolygonShoelace T0 := by
    dsimp only [T0]
    rw [normalizedEarChild,
      prePolygonShoelace_reindexPrePolygon]
    exact hTArea
  have hG : IsSimplePositiveCycle G :=
    productionPolygon_isSimplePositiveCycle T0 hT0Area
  have hboundary : G.boundary ℝ = T.carrier := by
    calc
      G.boundary ℝ = T0.carrier := productionPolygon_boundary T0
      _ = T.carrier := by
        exact reindexPrePolygon_carrier T (triangleIndexEquiv k).symm
  have hzero : G 0 = F ((finRotate (m + 4)).symm i) := by
    change T0.vertex (finToZMod (0 : Fin 3)) = _
    dsimp only [T0]
    rw [normalizedEarChild_vertex]
    have hval : (finToZMod (0 : Fin 3)).val = 0 := by
      exact ZMod.val_cast_of_lt (by omega)
    rw [hval]
    simp only [Nat.cast_zero, add_zero]
    dsimp only [P]
    rw [toPrePolygon_vertex_zmod, zmodToFin_sub_one]
    dsimp only [k]
    rw [zmodToFin_finToZMod]
  have hone : G 1 = F i := by
    change T0.vertex (finToZMod (1 : Fin 3)) = _
    dsimp only [T0]
    rw [normalizedEarChild_vertex]
    have hval : (finToZMod (1 : Fin 3)).val = 1 := by
      exact ZMod.val_cast_of_lt (by omega)
    rw [hval]
    simp only [Nat.cast_one]
    rw [show k - 1 + (1 : ZMod (m + 4)) = k by ring]
    dsimp only [P, k]
    rw [toPrePolygon_vertex_zmod, zmodToFin_finToZMod]
  have htwo : G 2 = F (finRotate (m + 4) i) := by
    change T0.vertex (finToZMod (2 : Fin 3)) = _
    dsimp only [T0]
    rw [normalizedEarChild_vertex]
    have hval : (finToZMod (2 : Fin 3)).val = 2 := by
      exact ZMod.val_cast_of_lt (by omega)
    rw [hval]
    rw [show k - 1 + ((2 : ℕ) : ZMod (m + 4)) = k + 1 by
      push_cast
      ring]
    dsimp only [P, k]
    rw [toPrePolygon_vertex_zmod, zmodToFin_add_one,
      zmodToFin_finToZMod]
  calc
    closure (Schoenflies.inside T.carrier) =
        closure (Schoenflies.inside (G.boundary ℝ)) := by rw [hboundary]
    _ = enclosedRegion G :=
      (enclosedRegion_eq_closure_inside_of_isSimplePositiveCycle G hG).symm
    _ = triangleFace G (0, 1, 2) :=
      enclosedRegion_eq_triangleFace_of_three G hG
    _ = triangleFace F (earTriple i) := by
      simp only [triangleFace, earTriple, hzero, hone, htwo]

/-! ## Final positive-ear packaging -/

/-- A finite empty strict ear of a genuine four-or-more-vertex polygon
supplies every field of the production `PositiveEarRemoval` certificate. -/
theorem positiveEarRemoval_of_finEarVertex {m : ℕ}
    (F : Polygon E (m + 4)) (hF : IsSimplePositiveCycle F)
    (i : Fin (m + 4)) (hear : IsFinEarVertex F i) :
    Nonempty (PositiveEarRemoval F) := by
  let P := toPrePolygon F hF.2.1 hF.2.2.2.1
  let k : ZMod (m + 4) := finToZMod i
  have hearP : IsEarVertex P k := by
    apply (isEarVertex_toPrePolygon_iff
      F hF.2.1 hF.2.2.2.1 i).mpr
    exact hear
  have hPArea : 0 < prePolygonShoelace P := by
    dsimp only [P]
    rw [prePolygonShoelace_toPrePolygon]
    exact hF.2.2.2.2
  have hLeft : BoundaryInsideLocallyLeft P :=
    PolygonDirectionalLocalLeftScratch.boundaryInsideLocallyLeft_of_shoelace_pos
      P hPArea
  have hbase : IsDiagonal P (k - 1) (k + 1) :=
    isDiagonal_pred_succ_of_isEarVertex P k (by omega) hearP
  have hEarClosure :=
    earTriangleInClosure_of_isEarVertex_of_localLeft P k hearP hLeft
  have hinside : openSegment ℝ (P.vertex (k - 1)) (P.vertex (k + 1)) ⊆
      Schoenflies.inside P.carrier := by
    intro x hx
    have hdetBase : 0 ≤ PlanarArea.det2
        (P.vertex k - P.vertex (k - 1))
        (P.vertex (k + 1) - P.vertex (k - 1)) := by
      rw [← cornerDet_eq_baseDet]
      exact hearP.1.le
    have hxTriangle : inTriangle (P.vertex (k - 1)) (P.vertex k)
        (P.vertex (k + 1)) x :=
      inTriangle_of_mem_segment_fst_thd _ _ _ _ hdetBase
        (openSegment_subset_segment ℝ _ _ hx)
    have hxClosure := hEarClosure x hxTriangle
    rw [(Schoenflies.IsRegionOf.inside P.carrier).closure_eq
      P.isSeparating_carrier] at hxClosure
    rcases hxClosure with hxInside | hxCarrier
    · exact hxInside
    · rcases Set.mem_iUnion.mp hxCarrier with ⟨e, he⟩
      exact (Set.disjoint_left.mp (hbase.2.2.2 e) hx he).elim
  let pred : Fin (m + 4) := (finRotate (m + 4)).symm i
  let succ : Fin (m + 4) := finRotate (m + 4) i
  have hFinBase : IsFinDiagonal F pred succ := by
    apply (isDiagonal_toPrePolygon_iff
      F hF.2.1 hF.2.2.2.1 pred succ).mp
    simpa only [P, k, pred, succ, finToZMod_finRotate_symm,
      finToZMod_finRotate] using hbase
  let T := splitPrePolygon P hbase
  let R := splitPrePolygon P (isDiagonal_symm hbase)
  obtain ⟨hTArea, hRArea⟩ :=
    splitPrePolygon_shoelace_pos P hbase hinside hPArea
  have hremData := remainderChild_carrier_shoelace_eq_eraseVertex
    F hF i (by simpa only [P, k] using hbase)
  have hEraseArea : 0 < signedArea (eraseVertex F i) := by
    rw [← hremData.2]
    exact hRArea
  have hremain : IsSimplePositiveCycle (eraseVertex F i) :=
    eraseVertex_isSimplePositiveCycle_of_diagonal
      F (by omega) hF i hFinBase.2.2.2 hEraseArea
  have hEarClosed : closure (Schoenflies.inside T.carrier) =
      triangleFace F (earTriple i) := by
    exact earChild_closure_inside_eq_triangleFace F hF i
      (by simpa only [P, k] using hbase)
      (by simpa only [P, k] using hinside)
  have hRemClosed : closure (Schoenflies.inside R.carrier) =
      enclosedRegion (eraseVertex F i) := by
    calc
      closure (Schoenflies.inside R.carrier) =
          closure (Schoenflies.inside ((eraseVertex F i).boundary ℝ)) := by
            rw [hremData.1]
      _ = enclosedRegion (eraseVertex F i) :=
        (enclosedRegion_eq_closure_inside_of_isSimplePositiveCycle
          (eraseVertex F i) hremain).symm
  have hParentClosed : enclosedRegion F =
      closure (Schoenflies.inside P.carrier) := by
    calc
      enclosedRegion F =
          closure (Schoenflies.inside (F.boundary ℝ)) :=
        enclosedRegion_eq_closure_inside_of_isSimplePositiveCycle F hF
      _ = closure (Schoenflies.inside P.carrier) := by
        dsimp only [P]
        rw [toPrePolygon_carrier_eq_boundary]
  have hsplit := closure_inside_eq_union_child_closures P hbase hinside
  have hcover : enclosedRegion F =
      enclosedRegion (eraseVertex F i) ∪ triangleFace F (earTriple i) := by
    calc
      enclosedRegion F = closure (Schoenflies.inside P.carrier) :=
        hParentClosed
      _ = closure (Schoenflies.inside T.carrier) ∪
          closure (Schoenflies.inside R.carrier) := hsplit
      _ = triangleFace F (earTriple i) ∪
          enclosedRegion (eraseVertex F i) := by rw [hEarClosed, hRemClosed]
      _ = enclosedRegion (eraseVertex F i) ∪
          triangleFace F (earTriple i) := Set.union_comm _ _
  have hinter := child_closures_inter_eq_diagonal P hbase hinside
  rw [hEarClosed, hRemClosed] at hinter
  have hpredVertex : P.vertex (k - 1) = F pred := by
    rw [show k - 1 = finToZMod pred by
      simp only [k, pred, finToZMod_finRotate_symm]]
    dsimp only [P]
    rw [toPrePolygon_vertex_finToZMod]
  have hsuccVertex : P.vertex (k + 1) = F succ := by
    rw [show k + 1 = finToZMod succ by
      simp only [k, succ, finToZMod_finRotate]]
    dsimp only [P]
    rw [toPrePolygon_vertex_finToZMod]
  apply positiveEarRemoval_of_topology F i hremain hear.1.le hcover
  intro x hx
  have hx' : x ∈ triangleFace F (earTriple i) ∩
      enclosedRegion (eraseVertex F i) := ⟨hx.2, hx.1⟩
  rw [hinter, hpredVertex, hsuccVertex] at hx'
  simpa only [pred, succ] using hx'

/-- Every genuine simple positive cycle with at least four vertices admits
the exact literal `Fin.succAbove` positive-ear removal requested by B95. -/
theorem exists_positiveEarRemoval {n : ℕ} (F : Polygon E (n + 1))
    (hcard : 4 ≤ n + 1) (hF : IsSimplePositiveCycle F) :
    Nonempty (PositiveEarRemoval F) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 3 :=
    ⟨n - 3, by omega⟩
  subst n
  obtain ⟨i, hi⟩ :=
    exists_finEarVertex_of_isSimplePositiveCycle F hF
  exact positiveEarRemoval_of_finEarVertex F hF i hi

/-! ## Trap-2 witness -/

example :
    ∃ (n : ℕ) (F : Polygon E (n + 1)),
      4 ≤ n + 1 ∧ IsSimplePositiveCycle F := by
  exact ⟨3, B91Scratch.square, by norm_num,
    B91Scratch.square_isSimplePositiveCycle⟩

end MathLab.PolygonRearrangement.PolygonEarRemovalPackagingScratch

open MathLab.PolygonRearrangement.PolygonEarRemovalPackagingScratch

#print axioms succAbove_shift_eq_cyclic_succ
#print axioms remainderChild_carrier_shoelace_eq_eraseVertex
#print axioms earChild_closure_inside_eq_triangleFace
#print axioms positiveEarRemoval_of_finEarVertex
#print axioms exists_positiveEarRemoval
