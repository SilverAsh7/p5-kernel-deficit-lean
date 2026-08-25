/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonGenericSupportDirectionScratch
import MathLab.Geometry.PolygonArcDisjointByIndexScratch

/-!
# Truncating the two source arcs incident to a strict support vertex

This file packages the finite and segment geometry used by the final
orientation anchor.  Two adjacent forward source arcs meet at a strict global
height minimum `p`.  A level strictly between `p` and every other listed
vertex cuts the incoming and outgoing incident edges.  Removing the two tips
at `p` leaves disjoint arcs in the upper height halfspace and in the convex
hull of the listed vertices.

The remaining passage from the truncated convex set to a Jordan curve with
the required literal `inside` is deliberately outside this finite package.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonSupportTruncatedArcsScratch

/-- A strict minimum of a finite cyclic vertex family admits a level strictly
between it and every other listed value. -/
theorem exists_level_between_strictMinimum {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E) (p : ZMod (m + 3))
    (hmin : ∀ j : ZMod (m + 3), j ≠ p →
      Schoenflies.hgt u (P.vertex p) < Schoenflies.hgt u (P.vertex j)) :
    ∃ c : ℝ, Schoenflies.hgt u (P.vertex p) < c ∧
      ∀ j : ZMod (m + 3), j ≠ p →
        c < Schoenflies.hgt u (P.vertex j) := by
  have hsucc : p + 1 ≠ p :=
    Schoenflies.ClosedPolygon.succ_ne_self (m := m) p
  have hnonempty : (Finset.univ.erase p : Finset (ZMod (m + 3))).Nonempty :=
    ⟨p + 1, Finset.mem_erase.mpr ⟨hsucc, Finset.mem_univ _⟩⟩
  obtain ⟨q, hqmem, hqmin⟩ := Finset.exists_min_image
    (Finset.univ.erase p)
    (fun j : ZMod (m + 3) => Schoenflies.hgt u (P.vertex j)) hnonempty
  have hqp : q ≠ p := (Finset.mem_erase.mp hqmem).1
  let c : ℝ :=
    (Schoenflies.hgt u (P.vertex p) +
      Schoenflies.hgt u (P.vertex q)) / 2
  refine ⟨c, ?_, ?_⟩
  · dsimp only [c]
    linarith [hmin q hqp]
  · intro j hjp
    have hjmem : j ∈ Finset.univ.erase p :=
      Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ _⟩
    have hqj := hqmin j hjmem
    dsimp only [c]
    linarith [hmin q hqp]

/-- The meeting point at a strictly intermediate height lies in the open
segment, not merely in the closed edge. -/
theorem meet_mem_openSegment_of_between {u a b : E} {c : ℝ}
    (hab : Schoenflies.hgt u a < Schoenflies.hgt u b)
    (hac : Schoenflies.hgt u a < c)
    (hcb : c < Schoenflies.hgt u b) :
    Schoenflies.meet u a b c ∈ openSegment ℝ a b := by
  have hseg : Schoenflies.meet u a b c ∈ segment ℝ a b :=
    Schoenflies.meet_mem_segment hab hac.le hcb.le
  have hheight : Schoenflies.hgt u (Schoenflies.meet u a b c) = c :=
    Schoenflies.hgt_meet hab.ne c
  have hleft : Schoenflies.meet u a b c ≠ a := by
    intro h
    have := congrArg (Schoenflies.hgt u) h
    rw [hheight] at this
    linarith
  have hright : Schoenflies.meet u a b c ≠ b := by
    intro h
    have := congrArg (Schoenflies.hgt u) h
    rw [hheight] at this
    linarith
  exact mem_openSegment_of_ne_left_right hleft.symm hright.symm hseg

/-- Splitting a forward edge count splits its source arc as a union. -/
theorem arc_add {m r s : ℕ} (P : Schoenflies.PrePolygon m)
    (a : ZMod (m + 3)) :
    P.arc a (r + s) = P.arc a r ∪ P.arc (a + (r : ZMod (m + 3))) s := by
  rw [Schoenflies.PrePolygon.arc, Schoenflies.PrePolygon.arc,
    Schoenflies.PrePolygon.arc, Schoenflies.PrePolygon.arcPieces_add,
    Schoenflies.cover_append]

/-- Every edge of a `PrePolygon` lies in the convex hull of its listed
vertices. -/
theorem carrier_subset_convexHull_range {m : ℕ}
    (P : Schoenflies.PrePolygon m) :
    P.carrier ⊆ convexHull ℝ (Set.range P.vertex) := by
  intro z hz
  obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hz
  rw [Schoenflies.PrePolygon.edge] at hzi
  exact (convex_convexHull ℝ (Set.range P.vertex)).segment_subset
    (subset_convexHull ℝ _ ⟨i, rfl⟩)
    (subset_convexHull ℝ _ ⟨i + 1, rfl⟩) hzi

/-- Two adjacent forward arcs whose combined run omits an edge can meet only
at their shared listed vertex. -/
theorem adjacent_arcs_inter_subset_singleton {m l k : ℕ}
    (P : Schoenflies.PrePolygon m) (b : ZMod (m + 3))
    (_hl : 1 ≤ l) (hk : 1 ≤ k) (hlk : l + k ≤ m + 2) :
    P.arc b l ∩ P.arc (b + (l : ZMod (m + 3))) k ⊆
      {P.vertex (b + (l : ZMod (m + 3)))} := by
  rintro z ⟨hzIn, hzOut⟩
  obtain ⟨s, hs, hzs⟩ :=
    Schoenflies.PrePolygon.mem_arc_iff.mp hzIn
  obtain ⟨t, ht, hzt⟩ :=
    Schoenflies.PrePolygon.mem_arc_iff.mp hzOut
  have hzt' : z ∈ P.edge (b + ((l + t : ℕ) : ZMod (m + 3))) := by
    simpa only [Nat.cast_add, add_assoc] using hzt
  have hij : b + (s : ZMod (m + 3)) ≠
      b + ((l + t : ℕ) : ZMod (m + 3)) := by
    intro heq
    have hcast : (s : ZMod (m + 3)) =
        ((l + t : ℕ) : ZMod (m + 3)) := add_left_cancel heq
    have hnat : s = l + t :=
      Schoenflies.ClosedPolygon.natCast_inj (by omega) (by omega) hcast
    omega
  have hA := P.edges_meet
    (b + (s : ZMod (m + 3)))
    (b + ((l + t : ℕ) : ZMod (m + 3))) hij
    (Set.mem_inter hzs hzt')
  have hB := P.edges_meet
    (b + ((l + t : ℕ) : ZMod (m + 3)))
    (b + (s : ZMod (m + 3))) hij.symm
    (Set.mem_inter hzt' hzs)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · have heq : s = l + t := P.natCast_shift_inj b (by omega) (by omega)
      (hA.symm.trans hB)
    omega
  · have heq : s = l + t + 1 := P.natCast_shift_inj b (by omega) (by omega) (by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hA.symm.trans hB)
    omega
  · have heq : s + 1 = l + t := P.natCast_shift_inj b (by omega) (by omega) (by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hA.symm.trans hB)
    have hsLast : s + 1 = l := by omega
    calc
      z = P.vertex (b + ((s + 1 : ℕ) : ZMod (m + 3))) := by
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hA
      _ = P.vertex (b + (l : ZMod (m + 3))) := by rw [hsLast]
  · have heq : s + 1 = l + t + 1 :=
      P.natCast_shift_inj b (by omega) (by omega) (by
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hA.symm.trans hB)
    omega

/-- A segment whose endpoints are above a height level stays above that
level. -/
theorem segment_subset_heightGe {u a b : E} {c : ℝ}
    (ha : c ≤ Schoenflies.hgt u a) (hb : c ≤ Schoenflies.hgt u b) :
    segment ℝ a b ⊆ {z : E | c ≤ Schoenflies.hgt u z} := by
  intro z hz
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have hheight :
      Schoenflies.hgt u (s • a + t • b) =
        s * Schoenflies.hgt u a + t * Schoenflies.hgt u b := by
    simp only [Schoenflies.hgt_eq, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  change c ≤ Schoenflies.hgt u (s • a + t • b)
  rw [hheight]
  calc
    c = s * c + t * c := by rw [← add_mul, hst, one_mul]
    _ ≤ s * Schoenflies.hgt u a + t * Schoenflies.hgt u b :=
      add_le_add (mul_le_mul_of_nonneg_left ha hs)
        (mul_le_mul_of_nonneg_left hb ht)

/-- A segment whose two endpoints are strictly above a level stays strictly
above that level. -/
theorem segment_subset_heightGt {u a b : E} {c : ℝ}
    (ha : c < Schoenflies.hgt u a) (hb : c < Schoenflies.hgt u b) :
    segment ℝ a b ⊆ {z : E | c < Schoenflies.hgt u z} := by
  intro z hz
  have hcmin : c < min (Schoenflies.hgt u a) (Schoenflies.hgt u b) :=
    lt_min ha hb
  have hzmin := segment_subset_heightGe
    (c := min (Schoenflies.hgt u a) (Schoenflies.hgt u b))
    (min_le_left _ _) (min_le_right _ _) hz
  exact lt_of_lt_of_le hcmin hzmin

/-- On a segment from a high endpoint to a level endpoint, only the level
endpoint can fail the strict height inequality. -/
theorem segment_diff_right_subset_heightGt {u a x : E} {c : ℝ}
    (ha : c < Schoenflies.hgt u a)
    (hx : Schoenflies.hgt u x = c) :
    segment ℝ a x \ {x} ⊆ {z : E | c < Schoenflies.hgt u z} := by
  rintro z ⟨hzSeg, hzNot⟩
  have hzx : z ≠ x := by simpa only [Set.mem_singleton_iff] using hzNot
  change c < Schoenflies.hgt u z
  by_cases hza : z = a
  · simpa only [hza] using ha
  · have hzOpen : z ∈ openSegment ℝ a x :=
      mem_openSegment_of_ne_left_right (Ne.symm hza) (Ne.symm hzx) hzSeg
    have hbounds := Schoenflies.hgt_lt_of_mem_openSegment
      (show Schoenflies.hgt u x < Schoenflies.hgt u a by rw [hx]; exact ha)
      (by simpa only [openSegment_symm] using hzOpen)
    simpa only [hx] using hbounds.1

/-- Symmetric form: on a segment from a level endpoint to a high endpoint,
only the first endpoint can fail the strict height inequality. -/
theorem segment_diff_left_subset_heightGt {u x b : E} {c : ℝ}
    (hx : Schoenflies.hgt u x = c)
    (hb : c < Schoenflies.hgt u b) :
    segment ℝ x b \ {x} ⊆ {z : E | c < Schoenflies.hgt u z} := by
  rw [segment_symm ℝ x b]
  exact segment_diff_right_subset_heightGt hb hx

/-- An arc stays above a height level when every vertex appearing in its
edge run does. -/
theorem arc_subset_heightGe_of_vertices {m r : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (a : ZMod (m + 3)) (c : ℝ)
    (hvertices : ∀ t : ℕ, t ≤ r →
      c ≤ Schoenflies.hgt u
        (P.vertex (a + (t : ZMod (m + 3))))) :
    P.arc a r ⊆ {z : E | c ≤ Schoenflies.hgt u z} := by
  intro z hz
  obtain ⟨t, ht, hzt⟩ :=
    Schoenflies.PrePolygon.mem_arc_iff.mp hz
  rw [Schoenflies.PrePolygon.edge] at hzt
  apply segment_subset_heightGe (hvertices t (by omega))
      (hvertices (t + 1) (by omega))
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hzt

/-- Strict vertex inequalities propagate across an entire source arc. -/
theorem arc_subset_heightGt_of_vertices {m r : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (a : ZMod (m + 3)) (c : ℝ)
    (hvertices : ∀ t : ℕ, t ≤ r →
      c < Schoenflies.hgt u
        (P.vertex (a + (t : ZMod (m + 3))))) :
    P.arc a r ⊆ {z : E | c < Schoenflies.hgt u z} := by
  intro z hz
  obtain ⟨t, ht, hzt⟩ :=
    Schoenflies.PrePolygon.mem_arc_iff.mp hz
  rw [Schoenflies.PrePolygon.edge] at hzt
  apply segment_subset_heightGt (hvertices t (by omega))
      (hvertices (t + 1) (by omega))
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hzt

/-- The incoming source arc with its terminal tip at the support vertex
removed at `x`. -/
def incomingTruncatedArc {m : ℕ} (P : Schoenflies.PrePolygon m)
    (b : ZMod (m + 3)) (l : ℕ) (x : E) : Set E :=
  P.arc b (l - 1) ∪
    segment ℝ (P.vertex (b + ((l - 1 : ℕ) : ZMod (m + 3)))) x

/-- The outgoing source arc with its initial tip at the support vertex
removed at `x`. -/
def outgoingTruncatedArc {m : ℕ} (P : Schoenflies.PrePolygon m)
    (p : ZMod (m + 3)) (k : ℕ) (x : E) : Set E :=
  segment ℝ x (P.vertex (p + 1)) ∪ P.arc (p + 1) (k - 1)

/-- The incoming truncated arc is contained in the original incoming arc. -/
theorem incomingTruncatedArc_subset_arc {m l : ℕ}
    (P : Schoenflies.PrePolygon m) (b : ZMod (m + 3)) (x : E)
    (hl : 1 ≤ l)
    (hx : x ∈ segment ℝ
      (P.vertex (b + ((l - 1 : ℕ) : ZMod (m + 3))))
      (P.vertex (b + (l : ZMod (m + 3))))) :
    incomingTruncatedArc P b l x ⊆ P.arc b l := by
  have hsplit := arc_add (P := P) (a := b) (r := l - 1) (s := 1)
  rw [show l - 1 + 1 = l by omega] at hsplit
  rw [hsplit]
  apply union_subset_union Set.Subset.rfl
  intro z hz
  rw [Schoenflies.PrePolygon.arc_one, Schoenflies.PrePolygon.edge]
  have hcast : ((l - 1 : ℕ) : ZMod (m + 3)) + 1 =
      (l : ZMod (m + 3)) := by
    have h := congrArg (fun n : ℕ => (n : ZMod (m + 3)))
      (Nat.sub_add_cancel hl)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  rw [add_assoc, hcast]
  exact (convex_segment _ _).segment_subset
    (left_mem_segment ℝ _ _) hx hz

/-- The outgoing truncated arc is contained in the original outgoing arc. -/
theorem outgoingTruncatedArc_subset_arc {m k : ℕ}
    (P : Schoenflies.PrePolygon m) (p : ZMod (m + 3)) (x : E)
    (hk : 1 ≤ k)
    (hx : x ∈ segment ℝ (P.vertex p) (P.vertex (p + 1))) :
    outgoingTruncatedArc P p k x ⊆ P.arc p k := by
  have hsplit := arc_add (P := P) (a := p) (r := 1) (s := k - 1)
  rw [show 1 + (k - 1) = k by omega] at hsplit
  rw [hsplit]
  apply union_subset_union
  · intro z hz
    rw [Schoenflies.PrePolygon.arc_one, Schoenflies.PrePolygon.edge]
    exact (convex_segment _ _).segment_subset hx
      (right_mem_segment ℝ _ _) hz
  · exact Set.Subset.rfl

/-- Cutting the last edge of a non-wrapping source arc leaves an arc with the
literal far endpoint and cut endpoint. -/
theorem isArcBetween_incomingTruncatedArc {m l : ℕ}
    (P : Schoenflies.PrePolygon m) (b : ZMod (m + 3)) (x : E)
    (hl : 1 ≤ l) (hlmax : l ≤ m + 2)
    (hx : x ∈ segment ℝ
      (P.vertex (b + ((l - 1 : ℕ) : ZMod (m + 3))))
      (P.vertex (b + (l : ZMod (m + 3)))))
    (hxne : P.vertex (b + ((l - 1 : ℕ) : ZMod (m + 3))) ≠ x) :
    Schoenflies.IsArcBetween (incomingTruncatedArc P b l x)
      (P.vertex b) x := by
  by_cases hlone : l = 1
  · subst l
    simpa [incomingTruncatedArc, Schoenflies.PrePolygon.arc] using
      Schoenflies.isArcBetween_segment hxne
  · have hlTail : 1 ≤ l - 1 := by omega
    have hTail := P.isArcBetween_arc b hlTail (by omega)
    have hSeg := Schoenflies.isArcBetween_segment hxne
    have hmeet : ∀ z ∈ P.arc b (l - 1),
        z ∈ segment ℝ
          (P.vertex (b + ((l - 1 : ℕ) : ZMod (m + 3)))) x →
        z = P.vertex (b + ((l - 1 : ℕ) : ZMod (m + 3))) := by
      intro z hzTail hzSeg
      have hzLast : z ∈
          P.arc (b + ((l - 1 : ℕ) : ZMod (m + 3))) 1 := by
        rw [Schoenflies.PrePolygon.arc_one, Schoenflies.PrePolygon.edge]
        have hcast : ((l - 1 : ℕ) : ZMod (m + 3)) + 1 =
            (l : ZMod (m + 3)) := by
          have h := congrArg (fun n : ℕ => (n : ZMod (m + 3)))
            (Nat.sub_add_cancel hl)
          simpa only [Nat.cast_add, Nat.cast_one] using h
        rw [add_assoc, hcast]
        exact (convex_segment _ _).segment_subset
          (left_mem_segment ℝ _ _) hx hzSeg
      exact Set.mem_singleton_iff.mp
        (adjacent_arcs_inter_subset_singleton (l := l - 1) (k := 1) P b
          hlTail (by omega) (by omega) ⟨hzTail, hzLast⟩)
    exact hTail.concatenate hSeg hmeet

/-- Cutting the first edge of a non-wrapping source arc leaves an arc with
the literal cut endpoint and far endpoint. -/
theorem isArcBetween_outgoingTruncatedArc {m k : ℕ}
    (P : Schoenflies.PrePolygon m) (p : ZMod (m + 3)) (x : E)
    (hk : 1 ≤ k) (hkmax : k ≤ m + 2)
    (hx : x ∈ segment ℝ (P.vertex p) (P.vertex (p + 1)))
    (hxne : x ≠ P.vertex (p + 1)) :
    Schoenflies.IsArcBetween (outgoingTruncatedArc P p k x)
      x (P.vertex (p + (k : ZMod (m + 3)))) := by
  by_cases hkone : k = 1
  · subst k
    simpa [outgoingTruncatedArc, Schoenflies.PrePolygon.arc] using
      Schoenflies.isArcBetween_segment hxne
  · have hkTail : 1 ≤ k - 1 := by omega
    have hSeg := Schoenflies.isArcBetween_segment hxne
    have hTail := P.isArcBetween_arc (p + 1) hkTail (by omega)
    have hmeet : ∀ z ∈ segment ℝ x (P.vertex (p + 1)),
        z ∈ P.arc (p + 1) (k - 1) → z = P.vertex (p + 1) := by
      intro z hzSeg hzTail
      have hzFirst : z ∈ P.arc p 1 := by
        rw [Schoenflies.PrePolygon.arc_one, Schoenflies.PrePolygon.edge]
        exact (convex_segment _ _).segment_subset hx
          (right_mem_segment ℝ _ _) hzSeg
      exact Set.mem_singleton_iff.mp
        (adjacent_arcs_inter_subset_singleton (l := 1) (k := k - 1) P p
          (by omega) hkTail (by omega) ⟨hzFirst, hzTail⟩)
    have hcast : ((k - 1 : ℕ) : ZMod (m + 3)) + 1 =
        (k : ZMod (m + 3)) := by
      have h := congrArg (fun n : ℕ => (n : ZMod (m + 3)))
        (Nat.sub_add_cancel hk)
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hidx : p + 1 + ((k - 1 : ℕ) : ZMod (m + 3)) =
        p + (k : ZMod (m + 3)) := by
      calc
        p + 1 + ((k - 1 : ℕ) : ZMod (m + 3)) =
            p + (((k - 1 : ℕ) : ZMod (m + 3)) + 1) := by ring
        _ = p + (k : ZMod (m + 3)) := by rw [hcast]
    have hConc := hSeg.concatenate hTail hmeet
    rw [hidx] at hConc
    exact hConc

/-- The explicit incoming truncated arc is polygonal. -/
theorem isPolygonal_incomingTruncatedArc {m l : ℕ}
    (P : Schoenflies.PrePolygon m) (b : ZMod (m + 3)) (x : E)
    (hl : 1 ≤ l) :
    Schoenflies.IsPolygonal (incomingTruncatedArc P b l x) := by
  by_cases hlone : l = 1
  · subst l
    simpa [incomingTruncatedArc, Schoenflies.PrePolygon.arc] using
      Schoenflies.isPolygonal_segment (P.vertex b) x
  · have hlTail : 1 ≤ l - 1 := by omega
    apply (P.isPolygonal_arc b hlTail).union
      (Schoenflies.isPolygonal_segment
        (P.vertex (b + ((l - 1 : ℕ) : ZMod (m + 3)))) x)
    exact ⟨P.vertex (b + ((l - 1 : ℕ) : ZMod (m + 3))),
      P.vertex_add_mem_arc b hlTail, left_mem_segment ℝ _ _⟩

/-- The explicit outgoing truncated arc is polygonal. -/
theorem isPolygonal_outgoingTruncatedArc {m k : ℕ}
    (P : Schoenflies.PrePolygon m) (p : ZMod (m + 3)) (x : E)
    (hk : 1 ≤ k) :
    Schoenflies.IsPolygonal (outgoingTruncatedArc P p k x) := by
  by_cases hkone : k = 1
  · subst k
    simpa [outgoingTruncatedArc, Schoenflies.PrePolygon.arc] using
      Schoenflies.isPolygonal_segment x (P.vertex (p + 1))
  · have hkTail : 1 ≤ k - 1 := by omega
    apply (Schoenflies.isPolygonal_segment x (P.vertex (p + 1))).union
      (P.isPolygonal_arc (p + 1) hkTail)
    exact ⟨P.vertex (p + 1), right_mem_segment ℝ _ _,
      P.vertex_mem_arc (p + 1) hkTail⟩

/-- The exact adjacent-source-arc package needed by support truncation.

The incoming arc starts at `b` and has `l` edges; hence its terminal support
index is `b + l`.  The outgoing arc starts there and has `k` edges.  The
bound `l + k ≤ m + 2` says that their combined run omits at least one edge of
the `(m+3)`-cycle, so the only possible common point is the support vertex.
-/
theorem exists_supportLevel_truncatedAdjacentArcs {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (b : ZMod (m + 3)) (l k : ℕ)
    (hl : 1 ≤ l) (hk : 1 ≤ k) (hlk : l + k ≤ m + 2)
    (hmin : ∀ j : ZMod (m + 3), j ≠ b + (l : ZMod (m + 3)) →
      Schoenflies.hgt u (P.vertex (b + (l : ZMod (m + 3)))) <
        Schoenflies.hgt u (P.vertex j)) :
    ∃ (c : ℝ) (xPrev xNext : E) (Qin Qout : Set E),
      Schoenflies.hgt u (P.vertex (b + (l : ZMod (m + 3)))) < c ∧
      (∀ j : ZMod (m + 3), j ≠ b + (l : ZMod (m + 3)) →
        c < Schoenflies.hgt u (P.vertex j)) ∧
      xPrev = Schoenflies.meet u
        (P.vertex (b + (l : ZMod (m + 3))))
        (P.vertex (b + (l : ZMod (m + 3)) - 1)) c ∧
      xNext = Schoenflies.meet u
        (P.vertex (b + (l : ZMod (m + 3))))
        (P.vertex (b + (l : ZMod (m + 3)) + 1)) c ∧
      xPrev ∈ openSegment ℝ
        (P.vertex (b + (l : ZMod (m + 3)) - 1))
        (P.vertex (b + (l : ZMod (m + 3)))) ∧
      xNext ∈ openSegment ℝ
        (P.vertex (b + (l : ZMod (m + 3))))
        (P.vertex (b + (l : ZMod (m + 3)) + 1)) ∧
      xPrev ≠ xNext ∧
      Schoenflies.IsArcBetween Qin (P.vertex b) xPrev ∧
      Schoenflies.IsArcBetween Qout xNext
        (P.vertex (b + (l : ZMod (m + 3)) + (k : ZMod (m + 3)))) ∧
      Schoenflies.IsPolygonal Qin ∧
      Schoenflies.IsPolygonal Qout ∧
      Qin ⊆ P.arc b l ∧
      Qout ⊆ P.arc (b + (l : ZMod (m + 3))) k ∧
      Disjoint Qin Qout ∧
      Qin \ {xPrev} ⊆ {z : E | c < Schoenflies.hgt u z} ∧
      Qout \ {xNext} ⊆ {z : E | c < Schoenflies.hgt u z} ∧
      Qin ∪ Qout ⊆
        convexHull ℝ (Set.range P.vertex) ∩
          {z : E | c ≤ Schoenflies.hgt u z} := by
  let p : ZMod (m + 3) := b + (l : ZMod (m + 3))
  have hmin' : ∀ j : ZMod (m + 3), j ≠ p →
      Schoenflies.hgt u (P.vertex p) < Schoenflies.hgt u (P.vertex j) := by
    simpa only [p] using hmin
  obtain ⟨c, hpc, hc⟩ :=
    exists_level_between_strictMinimum P u p hmin'
  have hpPrev : p - 1 ≠ p := by
    intro h
    exact Schoenflies.ClosedPolygon.one_ne_zero' (m := m) (by
      linear_combination -h)
  have hpNext : p + 1 ≠ p :=
    Schoenflies.ClosedPolygon.succ_ne_self (m := m) p
  have hpPrevHeight : Schoenflies.hgt u (P.vertex p) <
      Schoenflies.hgt u (P.vertex (p - 1)) := hmin' (p - 1) hpPrev
  have hpNextHeight : Schoenflies.hgt u (P.vertex p) <
      Schoenflies.hgt u (P.vertex (p + 1)) := hmin' (p + 1) hpNext
  have hcPrev : c < Schoenflies.hgt u (P.vertex (p - 1)) :=
    hc (p - 1) hpPrev
  have hcNext : c < Schoenflies.hgt u (P.vertex (p + 1)) :=
    hc (p + 1) hpNext
  let xPrev : E := Schoenflies.meet u (P.vertex p) (P.vertex (p - 1)) c
  let xNext : E := Schoenflies.meet u (P.vertex p) (P.vertex (p + 1)) c
  have hxPrevLow : xPrev ∈ openSegment ℝ (P.vertex p) (P.vertex (p - 1)) := by
    exact meet_mem_openSegment_of_between hpPrevHeight hpc hcPrev
  have hxPrevOpen : xPrev ∈ openSegment ℝ (P.vertex (p - 1)) (P.vertex p) := by
    simpa only [openSegment_symm] using hxPrevLow
  have hxNextOpen : xNext ∈ openSegment ℝ (P.vertex p) (P.vertex (p + 1)) := by
    exact meet_mem_openSegment_of_between hpNextHeight hpc hcNext
  have hxPrevHeight : Schoenflies.hgt u xPrev = c := by
    exact Schoenflies.hgt_meet hpPrevHeight.ne c
  have hxNextHeight : Schoenflies.hgt u xNext = c := by
    exact Schoenflies.hgt_meet hpNextHeight.ne c
  have hxPrevNext : xPrev ≠ xNext := by
    intro heq
    have hxPrevNotOut : xPrev ∉ P.edge p :=
      P.notMem_edge_of_mem_openSegment hpPrev.symm (by
        simpa only [show p - 1 + 1 = p by ring] using hxPrevOpen)
    apply hxPrevNotOut
    rw [Schoenflies.PrePolygon.edge]
    rw [heq]
    exact openSegment_subset_segment ℝ _ _ hxNextOpen
  have hcastL : ((l - 1 : ℕ) : ZMod (m + 3)) + 1 =
      (l : ZMod (m + 3)) := by
    have h := congrArg (fun n : ℕ => (n : ZMod (m + 3)))
      (Nat.sub_add_cancel hl)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hprevIndex : b + ((l - 1 : ℕ) : ZMod (m + 3)) = p - 1 := by
    dsimp only [p]
    rw [← hcastL]
    ring
  have hxPrevEdge : xPrev ∈ segment ℝ
      (P.vertex (b + ((l - 1 : ℕ) : ZMod (m + 3))))
      (P.vertex (b + (l : ZMod (m + 3)))) := by
    rw [hprevIndex]
    simpa only [p] using openSegment_subset_segment ℝ _ _ hxPrevOpen
  have hxNextEdge : xNext ∈ segment ℝ (P.vertex p) (P.vertex (p + 1)) :=
    openSegment_subset_segment ℝ _ _ hxNextOpen
  have hxPrevStartNe :
      P.vertex (b + ((l - 1 : ℕ) : ZMod (m + 3))) ≠ xPrev := by
    rw [hprevIndex]
    intro heq
    have hheight := congrArg (Schoenflies.hgt u) heq
    rw [hxPrevHeight] at hheight
    linarith
  have hxNextEndNe : xNext ≠ P.vertex (p + 1) := by
    intro heq
    have hheight := congrArg (Schoenflies.hgt u) heq
    rw [hxNextHeight] at hheight
    linarith
  let Qin : Set E := incomingTruncatedArc P b l xPrev
  let Qout : Set E := outgoingTruncatedArc P p k xNext
  have hlmax : l ≤ m + 2 := by omega
  have hkmax : k ≤ m + 2 := by omega
  have hQinArc : Schoenflies.IsArcBetween Qin (P.vertex b) xPrev := by
    exact isArcBetween_incomingTruncatedArc P b xPrev hl hlmax
      hxPrevEdge hxPrevStartNe
  have hQoutArc : Schoenflies.IsArcBetween Qout xNext
      (P.vertex (p + (k : ZMod (m + 3)))) := by
    exact isArcBetween_outgoingTruncatedArc P p xNext hk hkmax
      hxNextEdge hxNextEndNe
  have hQinPoly : Schoenflies.IsPolygonal Qin :=
    isPolygonal_incomingTruncatedArc P b xPrev hl
  have hQoutPoly : Schoenflies.IsPolygonal Qout :=
    isPolygonal_outgoingTruncatedArc P p xNext hk
  have hQinSub : Qin ⊆ P.arc b l :=
    incomingTruncatedArc_subset_arc P b xPrev hl hxPrevEdge
  have hQoutSub : Qout ⊆ P.arc p k :=
    outgoingTruncatedArc_subset_arc P p xNext hk hxNextEdge
  have hInTailVertices : ∀ t : ℕ, t ≤ l - 1 →
      c < Schoenflies.hgt u
        (P.vertex (b + (t : ZMod (m + 3)))) := by
    intro t ht
    apply hc
    intro heq
    have hcast : (t : ZMod (m + 3)) = (l : ZMod (m + 3)) := by
      apply add_left_cancel
      simpa only [p] using heq
    have hnat : t = l :=
      Schoenflies.ClosedPolygon.natCast_inj (by omega) (by omega) hcast
    omega
  have hOutTailVertices : ∀ t : ℕ, t ≤ k - 1 →
      c < Schoenflies.hgt u
        (P.vertex (p + 1 + (t : ZMod (m + 3)))) := by
    intro t ht
    apply hc
    intro heq
    have heq' : b + ((l + 1 + t : ℕ) : ZMod (m + 3)) =
        b + (l : ZMod (m + 3)) := by
      simpa only [p, Nat.cast_add, Nat.cast_one, add_assoc] using heq
    have hcast : ((l + 1 + t : ℕ) : ZMod (m + 3)) =
        (l : ZMod (m + 3)) := add_left_cancel heq'
    have hnat : l + 1 + t = l :=
      Schoenflies.ClosedPolygon.natCast_inj (by omega) (by omega) hcast
    omega
  have hInTailGt : P.arc b (l - 1) ⊆
      {z : E | c < Schoenflies.hgt u z} :=
    arc_subset_heightGt_of_vertices P u b c hInTailVertices
  have hOutTailGt : P.arc (p + 1) (k - 1) ⊆
      {z : E | c < Schoenflies.hgt u z} :=
    arc_subset_heightGt_of_vertices P u (p + 1) c hOutTailVertices
  have hPrevVertexGt : c < Schoenflies.hgt u
      (P.vertex (b + ((l - 1 : ℕ) : ZMod (m + 3)))) := by
    rw [hprevIndex]
    exact hcPrev
  have hQinGe : Qin ⊆ {z : E | c ≤ Schoenflies.hgt u z} := by
    intro z hz
    rcases hz with hz | hz
    · exact (show c < Schoenflies.hgt u z from hInTailGt hz).le
    · exact segment_subset_heightGe hPrevVertexGt.le
        (le_of_eq hxPrevHeight.symm) hz
  have hQoutGe : Qout ⊆ {z : E | c ≤ Schoenflies.hgt u z} := by
    intro z hz
    rcases hz with hz | hz
    · exact segment_subset_heightGe (le_of_eq hxNextHeight.symm)
        hcNext.le hz
    · exact (show c < Schoenflies.hgt u z from hOutTailGt hz).le
  have hQinGt : Qin \ {xPrev} ⊆
      {z : E | c < Schoenflies.hgt u z} := by
    rintro z ⟨hzQ, hzNot⟩
    rcases hzQ with hz | hz
    · exact hInTailGt hz
    · exact segment_diff_right_subset_heightGt hPrevVertexGt hxPrevHeight
        ⟨hz, hzNot⟩
  have hQoutGt : Qout \ {xNext} ⊆
      {z : E | c < Schoenflies.hgt u z} := by
    rintro z ⟨hzQ, hzNot⟩
    rcases hzQ with hz | hz
    · exact segment_diff_left_subset_heightGt hxNextHeight hcNext
        ⟨hz, hzNot⟩
    · exact hOutTailGt hz
  have hDisjoint : Disjoint Qin Qout := by
    rw [Set.disjoint_left]
    intro z hzIn hzOut
    have hzSupport := adjacent_arcs_inter_subset_singleton P b hl hk hlk
      ⟨hQinSub hzIn, hQoutSub hzOut⟩
    rw [Set.mem_singleton_iff] at hzSupport
    have hzHeight := hQinGe hzIn
    rw [hzSupport] at hzHeight
    exact (not_le_of_gt hpc) hzHeight
  have hHull : Qin ∪ Qout ⊆ convexHull ℝ (Set.range P.vertex) := by
    intro z hz
    rcases hz with hz | hz
    · exact carrier_subset_convexHull_range P
        (P.arc_subset_carrier b l (hQinSub hz))
    · exact carrier_subset_convexHull_range P
        (P.arc_subset_carrier p k (hQoutSub hz))
  have hUpper : Qin ∪ Qout ⊆ {z : E | c ≤ Schoenflies.hgt u z} := by
    intro z hz
    rcases hz with hz | hz
    · exact hQinGe hz
    · exact hQoutGe hz
  refine ⟨c, xPrev, xNext, Qin, Qout, ?_, ?_, ?_, ?_, ?_, ?_,
    hxPrevNext, hQinArc, ?_, hQinPoly, hQoutPoly, hQinSub, ?_, hDisjoint,
    hQinGt, hQoutGt, Set.subset_inter hHull hUpper⟩
  · simpa only [p] using hpc
  · simpa only [p] using hc
  · rfl
  · rfl
  · simpa only [p] using hxPrevOpen
  · simpa only [p] using hxNextOpen
  · simpa only [p, add_assoc] using hQoutArc
  · simpa only [p] using hQoutSub

/-! ## Trap-2 witness and axiom report -/

/-- The support-truncation hypotheses are simultaneously inhabited by the
standard nondegenerate triangle, a generic separating direction, and the two
one-edge arcs incident to its unique support vertex. -/
example :
    ∃ (m : ℕ) (P : Schoenflies.PrePolygon m) (u : E)
      (b : ZMod (m + 3)) (l k : ℕ),
      1 ≤ l ∧ 1 ≤ k ∧ l + k ≤ m + 2 ∧
      (∀ j : ZMod (m + 3), j ≠ b + (l : ZMod (m + 3)) →
        Schoenflies.hgt u (P.vertex (b + (l : ZMod (m + 3)))) <
          Schoenflies.hgt u (P.vertex j)) := by
  obtain ⟨u, i, -, -, hstrict⟩ :=
    PolygonGenericSupportDirectionScratch.exists_direction_strictGlobalMinimum
      triangle (by norm_num) triangle_isSimplePositiveCycle.2.1
  let P : Schoenflies.PrePolygon 0 :=
    PolygonJordanBridgeScratch.toPrePolygon triangle
      triangle_isSimplePositiveCycle.2.1
      triangle_isSimplePositiveCycle.2.2.2.1
  let p : ZMod 3 := PolygonFinZModBridgeScratch.finToZMod i
  refine ⟨0, P, u, p - 1, 1, 1, by omega, by omega, by omega, ?_⟩
  intro j hj
  have hsupport : p - 1 + ((1 : ℕ) : ZMod 3) = p := by ring
  have hjp : j ≠ p := by simpa only [hsupport] using hj
  have hfin : PolygonFinZModBridgeScratch.zmodToFin j ≠ i := by
    intro heq
    apply hjp
    apply PolygonFinZModBridgeScratch.zmodToFin_inj.mp
    rw [heq]
    dsimp only [p]
    rw [PolygonFinZModBridgeScratch.zmodToFin_finToZMod]
  rw [hsupport]
  rw [show P.vertex p = triangle i by
    exact PolygonFinZModBridgeScratch.toPrePolygon_vertex_finToZMod triangle
      triangle_isSimplePositiveCycle.2.1
      triangle_isSimplePositiveCycle.2.2.2.1 i]
  rw [show P.vertex j =
      triangle (PolygonFinZModBridgeScratch.zmodToFin j) by
    exact PolygonFinZModBridgeScratch.toPrePolygon_vertex_zmod triangle
      triangle_isSimplePositiveCycle.2.1
      triangle_isSimplePositiveCycle.2.2.2.1 j]
  exact hstrict _ hfin

#print axioms exists_level_between_strictMinimum
#print axioms meet_mem_openSegment_of_between
#print axioms adjacent_arcs_inter_subset_singleton
#print axioms isArcBetween_incomingTruncatedArc
#print axioms isArcBetween_outgoingTruncatedArc
#print axioms exists_supportLevel_truncatedAdjacentArcs

end MathLab.PolygonRearrangement.PolygonSupportTruncatedArcsScratch
