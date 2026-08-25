/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonEarSelectorGeometryScratch

/-!
# Public Fin/ZMod bridge for polygon ear selection

The Jordan bridge deliberately kept its internal `ZMod → Fin` conversion
private.  Ear selection is a downstream consumer which must move chosen
indices and geometric predicates in both directions, so this module exposes
the cardinality-`m + 3` equivalence and transports vertices, edges, corner
determinants, ears, and diagonals to production `Fin` indexing.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonFinZModBridgeScratch

open PolygonJordanBridgeScratch
open PolygonEarSelectorGeometryScratch

/-- Interpret a production finite index as its canonical residue class. -/
def finToZMod {m : ℕ} (i : Fin (m + 3)) : ZMod (m + 3) := i.val

/-- Choose the canonical finite representative of a residue class. -/
def zmodToFin {m : ℕ} (i : ZMod (m + 3)) : Fin (m + 3) :=
  ⟨i.val, ZMod.val_lt i⟩

@[simp] theorem zmodToFin_finToZMod {m : ℕ} (i : Fin (m + 3)) :
    zmodToFin (finToZMod i) = i := by
  apply Fin.ext
  exact ZMod.val_cast_of_lt i.isLt

@[simp] theorem finToZMod_zmodToFin {m : ℕ} (i : ZMod (m + 3)) :
    finToZMod (zmodToFin i) = i := by
  apply ZMod.val_injective (m + 3)
  exact ZMod.val_cast_of_lt (ZMod.val_lt i)

/-- The public equivalence between the two cyclic index presentations. -/
def finZModEquiv (m : ℕ) : Fin (m + 3) ≃ ZMod (m + 3) where
  toFun := finToZMod
  invFun := zmodToFin
  left_inv := zmodToFin_finToZMod
  right_inv := finToZMod_zmodToFin

@[simp] theorem finToZMod_inj {m : ℕ} {i j : Fin (m + 3)} :
    finToZMod i = finToZMod j ↔ i = j :=
  (finZModEquiv m).injective.eq_iff

@[simp] theorem zmodToFin_inj {m : ℕ} {i j : ZMod (m + 3)} :
    zmodToFin i = zmodToFin j ↔ i = j :=
  (finZModEquiv m).symm.injective.eq_iff

@[simp] theorem zmodToFin_add_one {m : ℕ} (i : ZMod (m + 3)) :
    zmodToFin (i + 1) = finRotate (m + 3) (zmodToFin i) := by
  letI : Fact (1 < m + 3) := ⟨by omega⟩
  apply Fin.ext
  simp only [zmodToFin, ZMod.val_add, ZMod.val_one, finRotate_apply,
    Fin.val_add, Fin.val_one]

@[simp] theorem finToZMod_finRotate {m : ℕ} (i : Fin (m + 3)) :
    finToZMod (finRotate (m + 3) i) = finToZMod i + 1 := by
  apply (finZModEquiv m).symm.injective
  change zmodToFin (finToZMod (finRotate (m + 3) i)) =
    zmodToFin (finToZMod i + 1)
  rw [zmodToFin_finToZMod, zmodToFin_add_one,
    zmodToFin_finToZMod]

@[simp] theorem zmodToFin_sub_one {m : ℕ} (i : ZMod (m + 3)) :
    zmodToFin (i - 1) = (finRotate (m + 3)).symm (zmodToFin i) := by
  apply (finRotate (m + 3)).injective
  rw [← zmodToFin_add_one (i - 1), sub_add_cancel,
    Equiv.apply_symm_apply]

@[simp] theorem finToZMod_finRotate_symm {m : ℕ} (i : Fin (m + 3)) :
    finToZMod ((finRotate (m + 3)).symm i) = finToZMod i - 1 := by
  apply (finZModEquiv m).symm.injective
  change zmodToFin (finToZMod ((finRotate (m + 3)).symm i)) =
    zmodToFin (finToZMod i - 1)
  rw [zmodToFin_finToZMod, zmodToFin_sub_one,
    zmodToFin_finToZMod]

/-- Production-index form of the selector's empty-triangle ear predicate. -/
def IsFinEarVertex {m : ℕ} (F : Polygon E (m + 3))
    (i : Fin (m + 3)) : Prop :=
  0 < triangleFaceDet F (earTriple i) ∧
    ∀ j, j ≠ (finRotate (m + 3)).symm i → j ≠ i →
      j ≠ finRotate (m + 3) i →
      ¬ inTriangle (F ((finRotate (m + 3)).symm i)) (F i)
        (F (finRotate (m + 3) i)) (F j)

/-- Production-index form of a nonadjacent open chord disjoint from every
old boundary edge. -/
def IsFinDiagonal {m : ℕ} (F : Polygon E (m + 3))
    (i j : Fin (m + 3)) : Prop :=
  i ≠ j ∧ finRotate (m + 3) i ≠ j ∧
    finRotate (m + 3) j ≠ i ∧
    ∀ k : Fin (m + 3),
      Disjoint (openSegment ℝ (F i) (F j)) (F.edgeSet ℝ k)

/-- The Jordan bridge's `PrePolygon` has literally the same vertex at the
corresponding public finite index. -/
@[simp] theorem toPrePolygon_vertex_finToZMod {m : ℕ}
    (F : Polygon E (m + 3)) (hInjective hEdges)
    (i : Fin (m + 3)) :
    (toPrePolygon F hInjective hEdges).vertex (finToZMod i) = F i := by
  simp [toPrePolygon_vertex, finToZMod]

/-- Edge transport under the public index equivalence. -/
theorem toPrePolygon_edge_finToZMod {m : ℕ}
    (F : Polygon E (m + 3)) (hInjective hEdges)
    (i : Fin (m + 3)) :
    (toPrePolygon F hInjective hEdges).edge (finToZMod i) =
      F.edgeSet ℝ i := by
  simp only [Schoenflies.PrePolygon.edge, Polygon.edgeSet,
    affineSegment_eq_segment, toPrePolygon_vertex_finToZMod,
    ← finToZMod_finRotate]

/-- Vertex transport for an arbitrary residue-class index. -/
@[simp] theorem toPrePolygon_vertex_zmod {m : ℕ}
    (F : Polygon E (m + 3)) (hInjective hEdges)
    (i : ZMod (m + 3)) :
    (toPrePolygon F hInjective hEdges).vertex i = F (zmodToFin i) := by
  calc
    (toPrePolygon F hInjective hEdges).vertex i =
        (toPrePolygon F hInjective hEdges).vertex
          (finToZMod (zmodToFin i)) := by rw [finToZMod_zmodToFin]
    _ = F (zmodToFin i) :=
      toPrePolygon_vertex_finToZMod F hInjective hEdges (zmodToFin i)

/-- Edge transport for an arbitrary residue-class index. -/
theorem toPrePolygon_edge_zmod {m : ℕ}
    (F : Polygon E (m + 3)) (hInjective hEdges)
    (i : ZMod (m + 3)) :
    (toPrePolygon F hInjective hEdges).edge i =
      F.edgeSet ℝ (zmodToFin i) := by
  calc
    (toPrePolygon F hInjective hEdges).edge i =
        (toPrePolygon F hInjective hEdges).edge
          (finToZMod (zmodToFin i)) := by rw [finToZMod_zmodToFin]
    _ = F.edgeSet ℝ (zmodToFin i) :=
      toPrePolygon_edge_finToZMod F hInjective hEdges (zmodToFin i)

/-- The selector's corner determinant is exactly the production ear
determinant under the public index equivalence. -/
theorem cornerDet_toPrePolygon {m : ℕ}
    (F : Polygon E (m + 3)) (hInjective hEdges)
    (i : ZMod (m + 3)) :
    cornerDet (toPrePolygon F hInjective hEdges) i =
      triangleFaceDet F (earTriple (zmodToFin i)) := by
  simp only [cornerDet, toPrePolygon_vertex_zmod, triangleFaceDet, earTriple,
    zmodToFin_sub_one, zmodToFin_add_one]
  simp only [PlanarArea.det2, PiLp.sub_apply]
  ring

@[simp] theorem cornerDet_toPrePolygon_finToZMod {m : ℕ}
    (F : Polygon E (m + 3)) (hInjective hEdges)
    (i : Fin (m + 3)) :
    cornerDet (toPrePolygon F hInjective hEdges) (finToZMod i) =
      triangleFaceDet F (earTriple i) := by
  rw [cornerDet_toPrePolygon, zmodToFin_finToZMod]

/-- Exact transport of the selector's diagonal predicate. -/
theorem isDiagonal_toPrePolygon_iff {m : ℕ}
    (F : Polygon E (m + 3)) (hInjective hEdges)
    (i j : Fin (m + 3)) :
    IsDiagonal (toPrePolygon F hInjective hEdges)
        (finToZMod i) (finToZMod j) ↔
      IsFinDiagonal F i j := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hij
      exact h.1 (congrArg finToZMod hij)
    · intro hij
      apply h.2.1
      rw [← finToZMod_finRotate, hij]
    · intro hij
      apply h.2.2.1
      rw [← finToZMod_finRotate, hij]
    · intro k
      simpa only [toPrePolygon_vertex_finToZMod,
        toPrePolygon_edge_finToZMod] using h.2.2.2 (finToZMod k)
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (finZModEquiv m).injective.ne h.1
    · rw [← finToZMod_finRotate]
      exact (finZModEquiv m).injective.ne h.2.1
    · rw [← finToZMod_finRotate]
      exact (finZModEquiv m).injective.ne h.2.2.1
    · intro k
      have hk := h.2.2.2 (zmodToFin k)
      simpa only [toPrePolygon_vertex_finToZMod,
        toPrePolygon_edge_zmod, zmodToFin_finToZMod] using hk

/-- Exact transport of the selector's empty-triangle ear predicate. -/
theorem isEarVertex_toPrePolygon_iff {m : ℕ}
    (F : Polygon E (m + 3)) (hInjective hEdges)
    (i : Fin (m + 3)) :
    IsEarVertex (toPrePolygon F hInjective hEdges) (finToZMod i) ↔
      IsFinEarVertex F i := by
  constructor
  · intro h
    refine ⟨by simpa only [cornerDet_toPrePolygon_finToZMod] using h.1, ?_⟩
    intro j hjp hji hjn
    have hz := h.2 (finToZMod j)
    have hzp : finToZMod j ≠ finToZMod i - 1 := by
      intro heq
      apply hjp
      exact (finZModEquiv m).injective
        (heq.trans (finToZMod_finRotate_symm i).symm)
    have hzi : finToZMod j ≠ finToZMod i :=
      (finZModEquiv m).injective.ne hji
    have hzn : finToZMod j ≠ finToZMod i + 1 := by
      intro heq
      apply hjn
      exact (finZModEquiv m).injective
        (heq.trans (finToZMod_finRotate i).symm)
    have hout := hz hzp hzi hzn
    rw [← finToZMod_finRotate_symm, ← finToZMod_finRotate] at hout
    simpa only [toPrePolygon_vertex_finToZMod] using hout
  · intro h
    refine ⟨by simpa only [cornerDet_toPrePolygon_finToZMod] using h.1, ?_⟩
    intro j hjp hji hjn
    let k : Fin (m + 3) := zmodToFin j
    have hjrepr : finToZMod k = j := finToZMod_zmodToFin j
    rw [← hjrepr] at hjp hji hjn ⊢
    have hkp : k ≠ (finRotate (m + 3)).symm i := by
      intro heq
      apply hjp
      rw [← finToZMod_finRotate_symm, heq]
    have hki : k ≠ i := by
      intro heq
      apply hji
      rw [heq]
    have hkn : k ≠ finRotate (m + 3) i := by
      intro heq
      apply hjn
      rw [← finToZMod_finRotate, heq]
    have hout := h.2 k hkp hki hkn
    rw [← finToZMod_finRotate_symm, ← finToZMod_finRotate]
    simpa only [toPrePolygon_vertex_finToZMod] using hout

/-- Production-index selector handoff: at any supplied strict convex corner,
the vendored finite geometry yields either an empty corner triangle or a
genuine nonadjacent open diagonal, with no private index conversion exposed
to the consumer. -/
theorem finEar_or_finDiagonal_at {m : ℕ}
    (F : Polygon E (m + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j)
    (i : Fin (m + 3))
    (hconv : 0 < triangleFaceDet F (earTriple i)) :
    IsFinEarVertex F i ∨
      ∃ j : Fin (m + 3),
        IsFinDiagonal F i j ∧
          0 < triangleFaceDet F (earTriple i) := by
  let P := toPrePolygon F hInjective hEdges
  have hzconv : 0 < cornerDet P (finToZMod i) := by
    simpa only [P, cornerDet_toPrePolygon_finToZMod] using hconv
  rcases ear_or_diagonal_at P (finToZMod i) hzconv with hear |
      ⟨w, hwdiag, hwconv⟩
  · exact Or.inl ((isEarVertex_toPrePolygon_iff
      F hInjective hEdges i).mp hear)
  · right
    let j : Fin (m + 3) := zmodToFin w
    have hwrepr : finToZMod j = w := finToZMod_zmodToFin w
    refine ⟨j, ?_, hconv⟩
    apply (isDiagonal_toPrePolygon_iff F hInjective hEdges i j).mp
    simpa only [hwrepr] using hwdiag

/-- Trap-2 witness: the public transport and selector hypotheses are
simultaneously inhabited by the standard nondegenerate triangle. -/
example :
    ∃ (m : ℕ) (F : Polygon E (m + 3)) (i : Fin (m + 3)),
      Function.Injective F.vertices ∧
        (∀ j k : Fin (m + 3), j ≠ k →
          F.edgeSet ℝ j ∩ F.edgeSet ℝ k =
            edgeEndpoints F j ∩ edgeEndpoints F k) ∧
        0 < triangleFaceDet F (earTriple i) := by
  refine ⟨0, triangle, 1, triangle_isSimplePositiveCycle.2.1,
    triangle_isSimplePositiveCycle.2.2.2.1, ?_⟩
  norm_num [triangleFaceDet, earTriple, triangle, triA, triB, triC,
    finRotate_apply, Fin.add_def, PlanarArea.det2]

#print axioms finZModEquiv
#print axioms cornerDet_toPrePolygon
#print axioms isDiagonal_toPrePolygon_iff
#print axioms isEarVertex_toPrePolygon_iff
#print axioms finEar_or_finDiagonal_at

end MathLab.PolygonRearrangement.PolygonFinZModBridgeScratch
