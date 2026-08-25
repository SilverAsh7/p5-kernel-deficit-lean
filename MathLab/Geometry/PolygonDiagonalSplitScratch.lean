/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonEarSelectorGeometryScratch
import Schoenflies.PrePolygonArc
import Schoenflies.GeneralCrosscut
import MathLab.Geometry.PolygonCrosscutClosureScratch

/-!
# Splitting a simple polygon along an internal diagonal

This off-aggregate module constructs the forward cyclic child of a
`Schoenflies.PrePolygon` along a diagonal.  Its vertices are the forward arc
`i, i+1, ..., j`; its closing edge is the diagonal `j → i`.  The construction
retains redundant collinear vertices and proves structural simplicity using
only `PrePolygon.edges_meet` and the open-diagonal disjointness certificate.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonDiagonalSplitScratch

open PolygonEarSelectorGeometryScratch

private theorem two_le_val_of_ne_zero_one {N : ℕ} [NeZero N]
    (x : ZMod N) (h₀ : x ≠ 0) (h₁ : x ≠ 1) : 2 ≤ x.val := by
  have hv₀ : x.val ≠ 0 := by
    rw [Ne, ZMod.val_eq_zero]
    exact h₀
  have hv₁ : x.val ≠ 1 := by
    intro h
    apply h₁
    have hx : ((x.val : ℕ) : ZMod N) = x := ZMod.natCast_zmod_val x
    rw [h] at hx
    simpa using hx.symm
  omega

/-- The forward difference of nonadjacent diagonal endpoints has value at
least two. -/
theorem diagonal_span_two_le {m : ℕ} (P : Schoenflies.PrePolygon m)
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j) :
    2 ≤ (j - i).val := by
  have h₀ : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hdiag.1)
  have h₁ : j - i ≠ 1 := by
    intro h
    apply hdiag.2.1
    rw [← h]
    ring
  exact two_le_val_of_ne_zero_one (j - i) h₀ h₁

private theorem val_add_val_neg {N : ℕ} [NeZero N]
    (x : ZMod N) (hx : x ≠ 0) : x.val + (-x).val = N := by
  rw [ZMod.neg_val, if_neg hx]
  have hxlt := ZMod.val_lt x
  omega

/-- Reversing an internal diagonal preserves its certificate. -/
theorem isDiagonal_symm {m : ℕ} {P : Schoenflies.PrePolygon m}
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j) :
    IsDiagonal P j i := by
  refine ⟨Ne.symm hdiag.1, hdiag.2.2.1, hdiag.2.1, ?_⟩
  intro k
  rw [openSegment_symm]
  exact hdiag.2.2.2 k

/-- The number of vertices in the forward child. -/
def splitCount {m : ℕ} (i j : ZMod (m + 3)) : ℕ :=
  (j - i).val + 1

/-- The `PrePolygon` parameter whose vertex count is `splitCount`. -/
def splitParameter {m : ℕ} (i j : ZMod (m + 3)) : ℕ :=
  (j - i).val - 2

theorem splitParameter_add_three {m : ℕ} {i j : ZMod (m + 3)}
    (hd₂ : 2 ≤ (j - i).val) :
    splitParameter i j + 3 = splitCount i j := by
  simp only [splitParameter, splitCount]
  omega

/-- Both endpoints being nonadjacent on the opposite side makes the forward
child strictly smaller than its parent. -/
theorem split_card_lt {m : ℕ} (P : Schoenflies.PrePolygon m)
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j) :
    splitParameter i j + 3 < m + 3 := by
  let x : ZMod (m + 3) := j - i
  have hx₀ : x ≠ 0 := sub_ne_zero.mpr (Ne.symm hdiag.1)
  have hnx₀ : -x ≠ 0 := neg_ne_zero.mpr hx₀
  have hnx₁ : -x ≠ 1 := by
    intro h
    apply hdiag.2.2.1
    have hx : j - i = -1 := by
      rw [show j - i = x by rfl, ← neg_neg x, h]
    linear_combination hx
  have hneg₂ : 2 ≤ (-x).val :=
    two_le_val_of_ne_zero_one (-x) hnx₀ hnx₁
  have hsum : x.val + (-x).val = m + 3 := val_add_val_neg x hx₀
  have hd₂ := diagonal_span_two_le P hdiag
  have hcount := splitParameter_add_three hd₂
  simp only [splitCount] at hcount
  change splitParameter i j + 3 < m + 3
  have hxval : x.val = (j - i).val := rfl
  omega

/-- The two original boundary arcs cut out by a diagonal's endpoints form the
literal cut pair consumed by the polygonal crosscut theorem. -/
theorem diagonal_isCutPair {m : ℕ} (P : Schoenflies.PrePolygon m)
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j) :
    Schoenflies.IsCutPair P.carrier (P.vertex i) (P.vertex j)
      (P.arc i (j - i).val)
      (P.arc j (m + 3 - (j - i).val)) := by
  have hd₂ := diagonal_span_two_le P hdiag
  have hcardlt := split_card_lt P hdiag
  have hdle : (j - i).val ≤ m + 1 := by
    simp only [splitParameter] at hcardlt
    omega
  have hijeq : i + ((j - i).val : ZMod (m + 3)) = j := by
    rw [ZMod.natCast_zmod_val]
    ring
  have hrest : 1 ≤ m + 3 - (j - i).val := by omega
  have hrestcast :
      ((m + 3 - (j - i).val : ℕ) : ZMod (m + 3)) = -(j - i) := by
    rw [Nat.cast_sub (by have := ZMod.val_lt (j - i); omega),
      ZMod.natCast_zmod_val, ZMod.natCast_self]
    ring
  have hwrap :
      j + ((m + 3 - (j - i).val : ℕ) : ZMod (m + 3)) = i := by
    rw [hrestcast]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hijeq] using
      P.isArcBetween_arc i (k := (j - i).val) (by omega) (by omega)
  · have h := P.isArcBetween_arc j
        (k := m + 3 - (j - i).val) hrest (by omega)
    rw [hwrap] at h
    exact h.reverse
  · simpa only [hijeq] using
      P.arc_union i (k := (j - i).val) (by omega)
  · simpa only [hijeq] using
      P.arc_inter i (k := (j - i).val) (by omega) (by omega)

/-- The reverse cyclic span is the complementary number of old edges. -/
theorem reverse_span_val {m : ℕ} {i j : ZMod (m + 3)} (hij : i ≠ j) :
    (i - j).val = m + 3 - (j - i).val := by
  have hx : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
  rw [show i - j = -(j - i) by ring, ZMod.neg_val, if_neg hx]

/-- A diagonal whose open chord lies in the bounded side is a straight
polygonal crosscut of the old carrier. -/
theorem diagonal_isCrosscut_of_inside {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier) :
    Schoenflies.IsCrosscut P.carrier
      (segment ℝ (P.vertex i) (P.vertex j)) (P.vertex i) (P.vertex j) := by
  refine {
    curve := P.isJordanCurve_carrier
    arc := Schoenflies.isArcBetween_segment (fun h => hdiag.1 (P.vertex_inj h))
    polygonal := Schoenflies.isPolygonal_segment _ _
    left_mem := P.vertex_mem_carrier i
    right_mem := P.vertex_mem_carrier j
    sdiff_subset := ?_
  }
  intro x hx
  have hxne : x ≠ P.vertex i ∧ x ≠ P.vertex j := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hx.2
  apply hinside
  exact mem_openSegment_of_ne_left_right
    (fun h => hxne.1 h.symm) (fun h => hxne.2 h.symm) hx.1

/-- Vertex `k` of the forward child is old vertex `i + k`. -/
def splitVertex {m : ℕ} (P : Schoenflies.PrePolygon m)
    (i j : ZMod (m + 3))
    (k : ZMod (splitParameter i j + 3)) : E :=
  P.vertex (i + ((k.val : ℕ) : ZMod (m + 3)))

@[simp] theorem splitVertex_zero {m : ℕ} (P : Schoenflies.PrePolygon m)
    (i j : ZMod (m + 3)) :
    splitVertex P i j 0 = P.vertex i := by
  simp [splitVertex]

theorem split_index_dichotomy {m : ℕ} {P : Schoenflies.PrePolygon m}
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j)
    (k : ZMod (splitParameter i j + 3)) :
    k.val < (j - i).val ∨ k.val = (j - i).val := by
  have hd₂ := diagonal_span_two_le P hdiag
  have hk := ZMod.val_lt k
  have hcount : splitParameter i j + 3 = (j - i).val + 1 := by
    simpa only [splitCount] using splitParameter_add_three hd₂
  omega

/-- Below the final child index, cyclic successor is ordinary successor. -/
theorem split_succ_val {m : ℕ} {P : Schoenflies.PrePolygon m}
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j)
    (k : ZMod (splitParameter i j + 3))
    (hk : k.val < (j - i).val) :
    (k + 1).val = k.val + 1 := by
  have hd₂ := diagonal_span_two_le P hdiag
  have hcount := splitParameter_add_three hd₂
  have hcast : k + 1 =
      ((k.val + 1 : ℕ) : ZMod (splitParameter i j + 3)) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hcount' : splitParameter i j + 3 = (j - i).val + 1 := by
    simpa only [splitCount] using hcount
  omega

/-- The successor of the final child index wraps to zero. -/
theorem split_last_succ_val {m : ℕ} {P : Schoenflies.PrePolygon m}
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j)
    (k : ZMod (splitParameter i j + 3))
    (hk : k.val = (j - i).val) :
    (k + 1).val = 0 := by
  have hd₂ := diagonal_span_two_le P hdiag
  have hcount := splitParameter_add_three hd₂
  have hcast : k + 1 =
      ((k.val + 1 : ℕ) : ZMod (splitParameter i j + 3)) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hcast, hk, ← splitCount, ← hcount, ZMod.natCast_self, ZMod.val_zero]

/-- Child vertex indices inject into the old forward arc. -/
theorem splitVertex_injective {m : ℕ} (P : Schoenflies.PrePolygon m)
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j) :
    Function.Injective (splitVertex P i j) := by
  intro a b hab
  apply ZMod.val_injective (splitParameter i j + 3)
  have hidx := P.vertex_inj hab
  have hcast : ((a.val : ℕ) : ZMod (m + 3)) =
      ((b.val : ℕ) : ZMod (m + 3)) := add_left_cancel hidx
  have hd₂ := diagonal_span_two_le P hdiag
  have hcount := splitParameter_add_three hd₂
  have had : a.val < m + 3 := by
    have ha := ZMod.val_lt a
    have hdlt := ZMod.val_lt (j - i)
    have hcount' : splitParameter i j + 3 = (j - i).val + 1 := by
      simpa only [splitCount] using hcount
    omega
  have hbd : b.val < m + 3 := by
    have hb := ZMod.val_lt b
    have hdlt := ZMod.val_lt (j - i)
    have hcount' : splitParameter i j + 3 = (j - i).val + 1 := by
      simpa only [splitCount] using hcount
    omega
  have hv := congrArg ZMod.val hcast
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt had,
    Nat.mod_eq_of_lt hbd] using hv

/-- The edge set of the forward child before bundling it as a `PrePolygon`. -/
def splitEdge {m : ℕ} (P : Schoenflies.PrePolygon m)
    (i j : ZMod (m + 3))
    (k : ZMod (splitParameter i j + 3)) : Set E :=
  segment ℝ (splitVertex P i j k) (splitVertex P i j (k + 1))

theorem splitVertex_succ_of_kept {m : ℕ} (P : Schoenflies.PrePolygon m)
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j)
    (k : ZMod (splitParameter i j + 3))
    (hk : k.val < (j - i).val) :
    splitVertex P i j (k + 1) =
      P.vertex ((i + ((k.val : ℕ) : ZMod (m + 3))) + 1) := by
  simp only [splitVertex]
  rw [split_succ_val hdiag k hk]
  congr 1
  push_cast
  ring

theorem splitEdge_kept {m : ℕ} (P : Schoenflies.PrePolygon m)
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j)
    (k : ZMod (splitParameter i j + 3))
    (hk : k.val < (j - i).val) :
    splitEdge P i j k =
      P.edge (i + ((k.val : ℕ) : ZMod (m + 3))) := by
  rw [splitEdge, Schoenflies.PrePolygon.edge,
    splitVertex_succ_of_kept P hdiag k hk]
  rfl

theorem splitVertex_last {m : ℕ} (P : Schoenflies.PrePolygon m)
    {i j : ZMod (m + 3)}
    (k : ZMod (splitParameter i j + 3))
    (hk : k.val = (j - i).val) :
    splitVertex P i j k = P.vertex j := by
  simp only [splitVertex]
  rw [hk, ZMod.natCast_zmod_val]
  congr 1
  ring

theorem splitVertex_last_succ {m : ℕ} (P : Schoenflies.PrePolygon m)
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j)
    (k : ZMod (splitParameter i j + 3))
    (hk : k.val = (j - i).val) :
    splitVertex P i j (k + 1) = P.vertex i := by
  simp only [splitVertex]
  rw [split_last_succ_val hdiag k hk]
  simp

theorem splitEdge_last {m : ℕ} (P : Schoenflies.PrePolygon m)
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j)
    (k : ZMod (splitParameter i j + 3))
    (hk : k.val = (j - i).val) :
    splitEdge P i j k = segment ℝ (P.vertex j) (P.vertex i) := by
  rw [splitEdge, splitVertex_last P k hk,
    splitVertex_last_succ P hdiag k hk]

private theorem segment_inter_subset_endpoints_of_open_disjoint
    {a b : E} {S : Set E}
    (hopen : Disjoint (openSegment ℝ a b) S) :
    segment ℝ a b ∩ S ⊆ {a, b} := by
  intro x hx
  by_cases hxa : x = a
  · exact Or.inl hxa
  by_cases hxb : x = b
  · exact Or.inr hxb
  have hxopen : x ∈ openSegment ℝ a b :=
    mem_openSegment_of_ne_left_right (fun h => hxa h.symm)
      (fun h => hxb h.symm) hx.1
  exact (Set.disjoint_left.mp hopen hxopen hx.2).elim

private theorem vertex_mem_edge_endpoints {m : ℕ}
    (P : Schoenflies.PrePolygon m) {c e : ZMod (m + 3)}
    (hc : P.vertex c ∈ P.edge e) :
    P.vertex c ∈ ({P.vertex e, P.vertex (e + 1)} : Set E) := by
  by_cases hce : c = e
  · exact Or.inl (by rw [hce])
  · exact P.edges_meet e c (Ne.symm hce)
      ⟨hc, left_mem_segment ℝ (P.vertex c) (P.vertex (c + 1))⟩

private theorem split_endpoints_kept {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (k : ZMod (splitParameter i j + 3))
    (hk : k.val < (j - i).val) :
    ({splitVertex P i j k, splitVertex P i j (k + 1)} : Set E) =
      {P.vertex (i + ((k.val : ℕ) : ZMod (m + 3))),
        P.vertex ((i + ((k.val : ℕ) : ZMod (m + 3))) + 1)} := by
  rw [splitVertex_succ_of_kept P hdiag k hk]
  rfl

private theorem split_endpoints_last {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (k : ZMod (splitParameter i j + 3))
    (hk : k.val = (j - i).val) :
    ({splitVertex P i j k, splitVertex P i j (k + 1)} : Set E) =
      {P.vertex j, P.vertex i} := by
  rw [splitVertex_last P k hk, splitVertex_last_succ P hdiag k hk]

/-- Any two distinct child edges meet only at endpoints of the first. -/
theorem split_edges_meet {m : ℕ} (P : Schoenflies.PrePolygon m)
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j) :
    ∀ a b : ZMod (splitParameter i j + 3), a ≠ b →
      splitEdge P i j a ∩ splitEdge P i j b ⊆
        {splitVertex P i j a, splitVertex P i j (a + 1)} := by
  intro a b hab x hx
  rcases split_index_dichotomy hdiag a with ha | ha <;>
    rcases split_index_dichotomy hdiag b with hb | hb
  · -- Both edges are inherited from the old forward arc.
    have holdne :
        i + ((a.val : ℕ) : ZMod (m + 3)) ≠
          i + ((b.val : ℕ) : ZMod (m + 3)) := by
      intro he
      apply hab
      apply splitVertex_injective P hdiag
      simp only [splitVertex, he]
    have hold := P.edges_meet
      (i + ((a.val : ℕ) : ZMod (m + 3)))
      (i + ((b.val : ℕ) : ZMod (m + 3))) holdne
      (by
        change x ∈
          P.edge (i + ((a.val : ℕ) : ZMod (m + 3))) ∩
            P.edge (i + ((b.val : ℕ) : ZMod (m + 3)))
        simpa only [splitEdge_kept P hdiag a ha,
          splitEdge_kept P hdiag b hb] using hx)
    rw [split_endpoints_kept P hdiag a ha]
    exact hold
  · -- An old edge against the closing diagonal.
    have hx' : x ∈
        P.edge (i + ((a.val : ℕ) : ZMod (m + 3))) ∩
          segment ℝ (P.vertex j) (P.vertex i) := by
      rw [← splitEdge_kept P hdiag a ha,
        ← splitEdge_last P hdiag b hb]
      exact hx
    have hopen : Disjoint
        (openSegment ℝ (P.vertex j) (P.vertex i))
        (P.edge (i + ((a.val : ℕ) : ZMod (m + 3)))) := by
      rw [openSegment_symm]
      exact hdiag.2.2.2 _
    have hpair := segment_inter_subset_endpoints_of_open_disjoint hopen
      ⟨hx'.2, hx'.1⟩
    have hxold : x ∈
        ({P.vertex (i + ((a.val : ℕ) : ZMod (m + 3))),
          P.vertex ((i + ((a.val : ℕ) : ZMod (m + 3))) + 1)} : Set E) := by
      rcases hpair with hpair | hpair
      · rw [hpair]
        exact vertex_mem_edge_endpoints P (by rw [← hpair]; exact hx'.1)
      · rw [hpair]
        exact vertex_mem_edge_endpoints P (by rw [← hpair]; exact hx'.1)
    rw [split_endpoints_kept P hdiag a ha]
    exact hxold
  · -- The closing diagonal against an old edge.
    have hx' : x ∈ segment ℝ (P.vertex j) (P.vertex i) ∩
        P.edge (i + ((b.val : ℕ) : ZMod (m + 3))) := by
      rw [← splitEdge_last P hdiag a ha,
        ← splitEdge_kept P hdiag b hb]
      exact hx
    have hopen : Disjoint
        (openSegment ℝ (P.vertex j) (P.vertex i))
        (P.edge (i + ((b.val : ℕ) : ZMod (m + 3)))) := by
      rw [openSegment_symm]
      exact hdiag.2.2.2 _
    have hpair := segment_inter_subset_endpoints_of_open_disjoint hopen hx'
    rw [split_endpoints_last P hdiag a ha]
    exact hpair
  · exact absurd (ZMod.val_injective _ (ha.trans hb.symm)) hab

/-- The forward arc closed by an internal diagonal is again a simple
`PrePolygon`. -/
def splitPrePolygon {m : ℕ} (P : Schoenflies.PrePolygon m)
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j) :
    Schoenflies.PrePolygon (splitParameter i j) where
  vertex := splitVertex P i j
  vertex_inj := splitVertex_injective P hdiag
  edges_meet := split_edges_meet P hdiag

@[simp] theorem splitPrePolygon_vertex {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j) (k : ZMod (splitParameter i j + 3)) :
    (splitPrePolygon P hdiag).vertex k = splitVertex P i j k := rfl

@[simp] theorem splitPrePolygon_edge {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j) (k : ZMod (splitParameter i j + 3)) :
    (splitPrePolygon P hdiag).edge k = splitEdge P i j k := rfl

/-- The child carrier is literally the forward old boundary arc together
with the closing diagonal. -/
theorem splitPrePolygon_carrier {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j) :
    (splitPrePolygon P hdiag).carrier =
      P.arc i (j - i).val ∪ segment ℝ (P.vertex j) (P.vertex i) := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩
    change x ∈ splitEdge P i j k at hk
    rcases split_index_dichotomy hdiag k with hkept | hlast
    · left
      apply Schoenflies.PrePolygon.mem_arc_iff.mpr
      refine ⟨k.val, hkept, ?_⟩
      rw [← splitEdge_kept P hdiag k hkept]
      exact hk
    · right
      rw [← splitEdge_last P hdiag k hlast]
      exact hk
  · rintro x (hxarc | hxdiag)
    · rcases Schoenflies.PrePolygon.mem_arc_iff.mp hxarc with ⟨t, ht, hxt⟩
      let k : ZMod (splitParameter i j + 3) :=
        ((t : ℕ) : ZMod (splitParameter i j + 3))
      have hd₂ := diagonal_span_two_le P hdiag
      have hcount : splitParameter i j + 3 = (j - i).val + 1 := by
        simpa only [splitCount] using splitParameter_add_three hd₂
      have hkval : k.val = t := by
        dsimp only [k]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
        omega
      apply Set.mem_iUnion_of_mem k
      change x ∈ splitEdge P i j k
      rw [splitEdge_kept P hdiag k (by rw [hkval]; exact ht), hkval]
      exact hxt
    · let k : ZMod (splitParameter i j + 3) :=
        (((j - i).val : ℕ) : ZMod (splitParameter i j + 3))
      have hd₂ := diagonal_span_two_le P hdiag
      have hcount : splitParameter i j + 3 = (j - i).val + 1 := by
        simpa only [splitCount] using splitParameter_add_three hd₂
      have hkval : k.val = (j - i).val := by
        dsimp only [k]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
        omega
      apply Set.mem_iUnion_of_mem k
      change x ∈ splitEdge P i j k
      rw [splitEdge_last P hdiag k hkval]
      exact hxdiag

theorem first_child_carrier_eq_side {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j) :
    (splitPrePolygon P hdiag).carrier =
      P.arc i (j - i).val ∪ segment ℝ (P.vertex i) (P.vertex j) := by
  rw [splitPrePolygon_carrier, segment_symm]

theorem second_child_carrier_eq_side {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j) :
    (splitPrePolygon P (isDiagonal_symm hdiag)).carrier =
      P.arc j (m + 3 - (j - i).val) ∪
        segment ℝ (P.vertex i) (P.vertex j) := by
  rw [splitPrePolygon_carrier, reverse_span_val hdiag.1]

/-- The old closed bounded side is the union of the two child closed bounded
sides produced by an internal diagonal. -/
theorem closure_inside_eq_union_child_closures {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier) :
    closure (Schoenflies.inside P.carrier) =
      closure (Schoenflies.inside (splitPrePolygon P hdiag).carrier) ∪
        closure (Schoenflies.inside
          (splitPrePolygon P (isDiagonal_symm hdiag)).carrier) := by
  have hcross := diagonal_isCrosscut_of_inside P hdiag hinside
  have hcut := diagonal_isCutPair P hdiag
  have h :=
    PolygonCrosscutClosureScratch.closure_inside_eq_union_closure_sides hcross hcut
  rw [← first_child_carrier_eq_side P hdiag,
    ← second_child_carrier_eq_side P hdiag] at h
  exact h

/-- The two child closed bounded sides overlap exactly in their shared
diagonal. -/
theorem child_closures_inter_eq_diagonal {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier) :
    closure (Schoenflies.inside (splitPrePolygon P hdiag).carrier) ∩
        closure (Schoenflies.inside
          (splitPrePolygon P (isDiagonal_symm hdiag)).carrier) =
      segment ℝ (P.vertex i) (P.vertex j) := by
  have hcross := diagonal_isCrosscut_of_inside P hdiag hinside
  have hcut := diagonal_isCutPair P hdiag
  have h := PolygonCrosscutClosureScratch.closure_sides_inter_eq_crosscut
    hcross hcut
  rw [← first_child_carrier_eq_side P hdiag,
    ← second_child_carrier_eq_side P hdiag] at h
  exact h

/-! ## Local clearance at a polygon vertex

The diagonal-interiority argument needs only a finite metric fact, not a
vertex-local form of Jordan--Schoenflies: a sufficiently small ball about a
listed vertex meets no nonincident edge.  Inside that ball, two strict
determinant inequalities exclude the two incident edges as well.
-/

/-- A listed vertex lies on no nonincident edge. -/
theorem vertex_not_mem_edge_of_nonincident {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i k : ZMod (m + 3)}
    (hki : k ≠ i) (hkip : k ≠ i - 1) :
    P.vertex i ∉ P.edge k := by
  intro hmem
  have hends := vertex_mem_edge_endpoints P hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hends
  rcases hends with hends | hends
  · exact hki (P.vertex_inj hends.symm)
  · apply hkip
    have hik : i = k + 1 := P.vertex_inj hends
    linear_combination -hik

/-- A vertex has positive metric distance from any fixed nonincident edge. -/
theorem vertex_infDist_edge_pos {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i k : ZMod (m + 3)}
    (hki : k ≠ i) (hkip : k ≠ i - 1) :
    0 < Metric.infDist (P.vertex i) (P.edge k) := by
  have hclosed : IsClosed (P.edge k) :=
    (Schoenflies.isCompact_segment _ _).isClosed
  have hne : (P.edge k).Nonempty :=
    ⟨P.vertex k, left_mem_segment ℝ _ _⟩
  rw [← hclosed.notMem_iff_infDist_pos hne]
  exact vertex_not_mem_edge_of_nonincident P hki hkip

/-- A finite isolating ball at a vertex misses every nonincident polygon
edge.  The radius is chosen as the minimum of the positive vertex--edge
distances, with a harmless unit fallback when there are no such edges. -/
theorem exists_vertex_isolating_ball {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i : ZMod (m + 3)) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ZMod (m + 3), k ≠ i → k ≠ i - 1 →
      Disjoint (Metric.ball (P.vertex i) r) (P.edge k) := by
  classical
  let S : Finset (ZMod (m + 3)) :=
    Finset.univ.filter (fun k => k ≠ i ∧ k ≠ i - 1)
  have hpos : ∀ k ∈ S, 0 < Metric.infDist (P.vertex i) (P.edge k) := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact vertex_infDist_edge_pos P hk.1 hk.2
  by_cases hSne : S.Nonempty
  · let r : ℝ := S.inf' hSne (fun k => Metric.infDist (P.vertex i) (P.edge k))
    refine ⟨r, Finset.lt_inf'_iff hSne |>.mpr hpos, ?_⟩
    intro k hki hkip
    have hkS : k ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hki, hkip⟩
    rw [Set.disjoint_left]
    intro x hxball hxedge
    have hrle : r ≤ Metric.infDist (P.vertex i) (P.edge k) :=
      Finset.inf'_le _ hkS
    have hinfle : Metric.infDist (P.vertex i) (P.edge k) ≤
        dist x (P.vertex i) := by
      rw [dist_comm]
      exact Metric.infDist_le_dist_of_mem hxedge
    exact (not_lt_of_ge (hrle.trans hinfle)) (Metric.mem_ball.mp hxball)
  · refine ⟨1, one_pos, ?_⟩
    intro k hki hkip
    exfalso
    apply hSne
    exact ⟨k, by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hki, hkip⟩⟩

private theorem det2_segment_zero (a b x : E)
    (hx : x ∈ segment ℝ a b) :
    PlanarArea.det2 (b - a) (x - a) = 0 := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
  have hv' : v = 1 - u := by linarith
  subst v
  simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- In an isolating ball at `i`, the strict open wedge between the incoming
and outgoing directed edges misses the entire polygon carrier. -/
theorem open_corner_wedge_off_carrier {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i : ZMod (m + 3))
    {r : ℝ}
    (hsep : ∀ k : ZMod (m + 3), k ≠ i → k ≠ i - 1 →
      Disjoint (Metric.ball (P.vertex i) r) (P.edge k))
    {q : E}
    (hin : 0 < PlanarArea.det2
      (P.vertex i - P.vertex (i - 1)) (q - P.vertex i))
    (hout : 0 < PlanarArea.det2
      (P.vertex (i + 1) - P.vertex i) (q - P.vertex i))
    (hqball : q ∈ Metric.ball (P.vertex i) r) :
    q ∉ P.carrier := by
  intro hq
  rcases Set.mem_iUnion.mp hq with ⟨k, hqk⟩
  by_cases hki : k = i
  · subst k
    have hz := det2_segment_zero (P.vertex i) (P.vertex (i + 1)) q hqk
    linarith
  by_cases hkip : k = i - 1
  · subst k
    rw [Schoenflies.PrePolygon.edge,
      show (i - 1 : ZMod (m + 3)) + 1 = i by ring] at hqk
    have hz := det2_segment_zero (P.vertex (i - 1)) (P.vertex i) q hqk
    have hz' : PlanarArea.det2
        (P.vertex i - P.vertex (i - 1)) (q - P.vertex i) = 0 := by
      simp only [PlanarArea.det2, PiLp.sub_apply] at hz ⊢
      linear_combination hz
    linarith
  exact Set.disjoint_left.mp (hsep k hki hkip) hqball hqk

/-- A nonadjacent listed vertex in a strict corner triangle lies in the
*open* corner wedge.  Equality in either triangle half-plane would put that
vertex on one of the two incident polygon edges, contradicting simplicity. -/
theorem diagonal_endpoint_mem_open_corner_wedge {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i w : ZMod (m + 3))
    (hdiag : IsDiagonal P i w)
    (hconv : 0 < cornerDet P i)
    (hwT : inTriangle (P.vertex (i - 1)) (P.vertex i)
      (P.vertex (i + 1)) (P.vertex w)) :
    0 < PlanarArea.det2
        (P.vertex i - P.vertex (i - 1)) (P.vertex w - P.vertex i) ∧
      0 < PlanarArea.det2
        (P.vertex (i + 1) - P.vertex i) (P.vertex w - P.vertex i) := by
  let a := P.vertex (i - 1)
  let b := P.vertex i
  let c := P.vertex (i + 1)
  let z := P.vertex w
  have hbase : 0 < PlanarArea.det2 (b - a) (c - a) := by
    rw [show PlanarArea.det2 (b - a) (c - a) = cornerDet P i by
      simpa only [a, b, c] using (cornerDet_eq_baseDet P i).symm]
    exact hconv
  have hwnePred : w ≠ i - 1 := by
    intro h
    apply hdiag.2.2.1
    rw [h]
    ring
  have hwne : w ≠ i := Ne.symm hdiag.1
  have hwneSucc : w ≠ i + 1 := Ne.symm hdiag.2.1
  have hfirst_nonneg : 0 ≤ PlanarArea.det2 (b - a) (z - b) := by
    have hshift : PlanarArea.det2 (b - a) (z - b) =
        PlanarArea.det2 (b - a) (z - a) := by
      simp only [PlanarArea.det2, PiLp.sub_apply]
      ring
    rw [hshift]
    simpa only [a, b, c, z] using hwT.1
  have hsecond_nonneg : 0 ≤ PlanarArea.det2 (c - b) (z - b) := by
    simpa only [a, b, c, z] using hwT.2.1
  constructor
  · apply lt_of_le_of_ne hfirst_nonneg
    intro hz
    have hz' : PlanarArea.det2 (b - a) (z - a) = 0 := by
      have hshift : PlanarArea.det2 (b - a) (z - b) =
          PlanarArea.det2 (b - a) (z - a) := by
        simp only [PlanarArea.det2, PiLp.sub_apply]
        ring
      rw [← hshift]
      exact hz.symm
    have hmem : P.vertex w ∈ P.edge (i - 1) := by
      rw [Schoenflies.PrePolygon.edge,
        show (i - 1 : ZMod (m + 3)) + 1 = i by ring]
      exact mem_segment_ab_of_inTriangle_fst_zero a b c z hbase
        (by simpa only [a, b, c, z] using hwT) hz'
    have hends := vertex_mem_edge_endpoints P hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      show (i - 1 : ZMod (m + 3)) + 1 = i by ring] at hends
    rcases hends with hends | hends
    · exact hwnePred (P.vertex_inj hends)
    · exact hwne (P.vertex_inj hends)
  · apply lt_of_le_of_ne hsecond_nonneg
    intro hz
    have hmem : P.vertex w ∈ P.edge i := by
      rw [Schoenflies.PrePolygon.edge]
      exact mem_segment_bc_of_inTriangle_snd_zero a b c z hbase
        (by simpa only [a, b, c, z] using hwT) hz.symm
    have hends := vertex_mem_edge_endpoints P hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hends
    rcases hends with hends | hends
    · exact hwne (P.vertex_inj hends)
    · exact hwneSucc (P.vertex_inj hends)

private theorem det2_affine_combo (d base p q : E) (u v : ℝ)
    (huv : u + v = 1) :
    PlanarArea.det2 d ((u • p + v • q) - base) =
      u * PlanarArea.det2 d (p - base) +
        v * PlanarArea.det2 d (q - base) := by
  have hv : v = 1 - u := by linarith
  subst v
  simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

private theorem positive_combo {u v A B : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hA : 0 < A) (hB : 0 < B) :
    0 < u * A + v * B := by
  by_cases hu0 : u = 0
  · subst u
    have hv1 : v = 1 := by linarith
    simpa only [zero_mul, zero_add, hv1, one_mul] using hB
  · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    exact add_pos_of_pos_of_nonneg (mul_pos hupos hA) (mul_nonneg hv hB.le)

/-- The open strict corner wedge is convex: a segment between two of its
points remains strictly between both incident edge rays. -/
theorem corner_wedge_segment_strict {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i : ZMod (m + 3))
    {p q z : E}
    (hpIn : 0 < PlanarArea.det2
      (P.vertex i - P.vertex (i - 1)) (p - P.vertex i))
    (hpOut : 0 < PlanarArea.det2
      (P.vertex (i + 1) - P.vertex i) (p - P.vertex i))
    (hqIn : 0 < PlanarArea.det2
      (P.vertex i - P.vertex (i - 1)) (q - P.vertex i))
    (hqOut : 0 < PlanarArea.det2
      (P.vertex (i + 1) - P.vertex i) (q - P.vertex i))
    (hz : z ∈ segment ℝ p q) :
    0 < PlanarArea.det2
        (P.vertex i - P.vertex (i - 1)) (z - P.vertex i) ∧
      0 < PlanarArea.det2
        (P.vertex (i + 1) - P.vertex i) (z - P.vertex i) := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  constructor
  · rw [det2_affine_combo _ _ _ _ _ _ huv]
    exact positive_combo hu hv huv hpIn hqIn
  · rw [det2_affine_combo _ _ _ _ _ _ huv]
    exact positive_combo hu hv huv hpOut hqOut

/-- Joining two strict-wedge points inside the isolating ball gives a path
in the complement of the polygon carrier. -/
theorem corner_wedge_segment_off_carrier {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i : ZMod (m + 3))
    {r : ℝ}
    (hsep : ∀ k : ZMod (m + 3), k ≠ i → k ≠ i - 1 →
      Disjoint (Metric.ball (P.vertex i) r) (P.edge k))
    {p q : E}
    (hpIn : 0 < PlanarArea.det2
      (P.vertex i - P.vertex (i - 1)) (p - P.vertex i))
    (hpOut : 0 < PlanarArea.det2
      (P.vertex (i + 1) - P.vertex i) (p - P.vertex i))
    (hqIn : 0 < PlanarArea.det2
      (P.vertex i - P.vertex (i - 1)) (q - P.vertex i))
    (hqOut : 0 < PlanarArea.det2
      (P.vertex (i + 1) - P.vertex i) (q - P.vertex i))
    (hpball : p ∈ Metric.ball (P.vertex i) r)
    (hqball : q ∈ Metric.ball (P.vertex i) r) :
    segment ℝ p q ⊆ P.carrierᶜ := by
  intro z hz
  have hstrict := corner_wedge_segment_strict P i
    hpIn hpOut hqIn hqOut hz
  have hzball := (convex_ball (P.vertex i) r).segment_subset
    hpball hqball hz
  exact open_corner_wedge_off_carrier P i hsep hstrict.1 hstrict.2 hzball

/-- Every positive-radius ball at the apex contains a point of the open
diagonal, and a diagonal endpoint in the strict corner triangle transfers
both strict wedge inequalities to that point. -/
theorem exists_near_diagonal_wedge_point {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i w : ZMod (m + 3))
    (hdiag : IsDiagonal P i w)
    (hconv : 0 < cornerDet P i)
    (hwT : inTriangle (P.vertex (i - 1)) (P.vertex i)
      (P.vertex (i + 1)) (P.vertex w))
    {r : ℝ} (hr : 0 < r) :
    ∃ q ∈ openSegment ℝ (P.vertex i) (P.vertex w),
      q ∈ Metric.ball (P.vertex i) r ∧
        0 < PlanarArea.det2
          (P.vertex i - P.vertex (i - 1)) (q - P.vertex i) ∧
        0 < PlanarArea.det2
          (P.vertex (i + 1) - P.vertex i) (q - P.vertex i) := by
  have hcl : P.vertex i ∈
      closure (openSegment ℝ (P.vertex i) (P.vertex w)) :=
    segment_subset_closure_openSegment
      (left_mem_segment ℝ (P.vertex i) (P.vertex w))
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨q, hqD, hqdist⟩ := hcl r hr
  have hqball : q ∈ Metric.ball (P.vertex i) r := by
    rw [Metric.mem_ball, dist_comm]
    exact hqdist
  obtain ⟨u, v, hu, hv, huv, hqeq⟩ := hqD
  have hqsub : q - P.vertex i = v • (P.vertex w - P.vertex i) := by
    rw [← hqeq]
    have hu' : u = 1 - v := by linarith
    rw [hu']
    module
  have hend := diagonal_endpoint_mem_open_corner_wedge P i w hdiag hconv hwT
  have hscale (d : E) (hd : 0 < PlanarArea.det2 d
      (P.vertex w - P.vertex i)) :
      0 < PlanarArea.det2 d (q - P.vertex i) := by
    rw [hqsub]
    have heq : PlanarArea.det2 d
        (v • (P.vertex w - P.vertex i)) =
        v * PlanarArea.det2 d (P.vertex w - P.vertex i) := by
      simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact mul_pos hv hd
  exact ⟨q, ⟨u, v, hu, hv, huv, hqeq⟩, hqball,
    hscale _ hend.1, hscale _ hend.2⟩

/-! ## Local-left orientation implies diagonal interiority -/

/-- The exact local orientation interface needed by the diagonal proof,
stated on the redundant-vertex-tolerant `PrePolygon` representation. -/
def BoundaryInsideLocallyLeft {m : ℕ}
    (P : Schoenflies.PrePolygon m) : Prop :=
  ∀ (i : ZMod (m + 3)) (x : E),
    x ∈ openSegment ℝ (P.vertex i) (P.vertex (i + 1)) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Metric.ball x ε,
        (y ∈ Schoenflies.inside P.carrier ↔
          0 < PlanarArea.det2
            (P.vertex (i + 1) - P.vertex i) (y - x))

/-- At a strict left corner, local-left orientation on the outgoing edge
produces a point of the bounded component lying strictly inside both corner
half-planes and in any prescribed ball about the apex. -/
theorem exists_inside_corner_wedge_point {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i : ZMod (m + 3))
    (hconv : 0 < cornerDet P i)
    (hleft : BoundaryInsideLocallyLeft P)
    {r : ℝ} (hr : 0 < r) :
    ∃ p ∈ Schoenflies.inside P.carrier,
      p ∈ Metric.ball (P.vertex i) r ∧
        0 < PlanarArea.det2
          (P.vertex i - P.vertex (i - 1)) (p - P.vertex i) ∧
        0 < PlanarArea.det2
          (P.vertex (i + 1) - P.vertex i) (p - P.vertex i) := by
  let a := P.vertex (i - 1)
  let b := P.vertex i
  let c := P.vertex (i + 1)
  let d := c - b
  have hbcl : b ∈ closure (openSegment ℝ b c) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ b c)
  rw [Metric.mem_closure_iff] at hbcl
  obtain ⟨x, hxedge, hxbdist⟩ := hbcl r hr
  have hxball : x ∈ Metric.ball b r := by
    rw [Metric.mem_ball, dist_comm]
    exact hxbdist
  obtain ⟨u, v, hu, hv, huv, hxeq⟩ := hxedge
  have hxsub : x - b = v • (c - b) := by
    rw [← hxeq]
    have hu' : u = 1 - v := by linarith
    rw [hu']
    module
  have hxIn : 0 < PlanarArea.det2 (b - a) (x - b) := by
    rw [hxsub]
    have heq : PlanarArea.det2 (b - a) (v • (c - b)) =
        v * PlanarArea.det2 (b - a) (c - b) := by
      simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact mul_pos hv (by simpa only [cornerDet, a, b, c] using hconv)
  obtain ⟨ε, hε, hlocal⟩ := hleft i x (by
    simpa only [b, c] using
      (show x ∈ openSegment ℝ b c from ⟨u, v, hu, hv, huv, hxeq⟩))
  let ν : E := Schoenflies.Plane.perp d
  let probe : ℝ → E := fun t => x + t • ν
  have hprobe0 : probe 0 = x := by simp [probe]
  have hcont : Continuous probe := by
    dsimp only [probe]
    fun_prop
  have hlim : Filter.Tendsto probe (nhds 0) (nhds x) := by
    have hca : ContinuousAt probe 0 := hcont.continuousAt
    rw [← hprobe0]
    exact hca
  have hεev : ∀ᶠ t in nhds (0 : ℝ),
      probe t ∈ Metric.ball x ε :=
    hlim (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  have hrev : ∀ᶠ t in nhds (0 : ℝ),
      probe t ∈ Metric.ball b r :=
    hlim (Metric.isOpen_ball.mem_nhds hxball)
  have hdetCont : Continuous (fun y : E =>
      PlanarArea.det2 (b - a) (y - b)) := by
    unfold PlanarArea.det2
    fun_prop
  have hopenIn : IsOpen {y : E |
      0 < PlanarArea.det2 (b - a) (y - b)} :=
    isOpen_lt continuous_const hdetCont
  have hinev : ∀ᶠ t in nhds (0 : ℝ),
      0 < PlanarArea.det2 (b - a) (probe t - b) :=
    hlim (hopenIn.mem_nhds hxIn)
  have hev : ∀ᶠ t in nhds (0 : ℝ),
      probe t ∈ Metric.ball x ε ∧
        probe t ∈ Metric.ball b r ∧
        0 < PlanarArea.det2 (b - a) (probe t - b) :=
    hεev.and (hrev.and hinev)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη, hηball⟩ := hev
  let t := η / 2
  have ht : 0 < t := by
    dsimp only [t]
    linarith
  have htball : t ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [sub_zero, abs_of_pos ht]
    dsimp only [t]
    linarith
  have hpall := hηball htball
  let p := probe t
  have hpOutAtX : 0 < PlanarArea.det2 d (p - x) := by
    have hpsub : p - x = t • ν := by
      simp only [p, probe]
      module
    rw [hpsub]
    have hscale : PlanarArea.det2 d (t • ν) =
        t * PlanarArea.det2 d ν := by
      simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hscale]
    have hperp : PlanarArea.det2 d ν = ‖d‖ ^ 2 := by
      change Schoenflies.Plane.det d (Schoenflies.Plane.perp d) = ‖d‖ ^ 2
      exact Schoenflies.Plane.det_perp_self d
    rw [hperp]
    have hdne : d ≠ 0 := by
      apply sub_ne_zero.mpr
      intro hcb
      apply Schoenflies.ClosedPolygon.succ_ne_self i
      exact P.vertex_inj hcb
    exact mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hdne))
  have hpInside : p ∈ Schoenflies.inside P.carrier := by
    apply (hlocal p hpall.1).mpr
    simpa only [d] using hpOutAtX
  have hpOutAtB : 0 < PlanarArea.det2 d (p - b) := by
    have hsplit : p - b = (p - x) + (x - b) := by module
    rw [hsplit]
    have hadd : PlanarArea.det2 d ((p - x) + (x - b)) =
        PlanarArea.det2 d (p - x) + PlanarArea.det2 d (x - b) := by
      simp only [PlanarArea.det2, PiLp.add_apply]
      ring
    rw [hadd]
    have hzero : PlanarArea.det2 d (x - b) = 0 := by
      rw [hxsub]
      simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul, d]
      ring
    rw [hzero, add_zero]
    exact hpOutAtX
  exact ⟨p, hpInside, by simpa only [b] using hpall.2.1,
    by simpa only [a, b] using hpall.2.2,
    by simpa only [d, b, c] using hpOutAtB⟩

/-- A diagonal from a strict corner to a vertex in its closed corner
triangle lies wholly in the bounded Jordan component once the traversal is
locally left-oriented. -/
theorem openDiagonal_subset_inside_of_localLeft {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i w : ZMod (m + 3))
    (hdiag : IsDiagonal P i w)
    (hconv : 0 < cornerDet P i)
    (hwT : inTriangle (P.vertex (i - 1)) (P.vertex i)
      (P.vertex (i + 1)) (P.vertex w))
    (hleft : BoundaryInsideLocallyLeft P) :
    openSegment ℝ (P.vertex i) (P.vertex w) ⊆
      Schoenflies.inside P.carrier := by
  obtain ⟨r, hr, hsep⟩ := exists_vertex_isolating_ball P i
  obtain ⟨pL, hpLinside, hpLball, hpLIn, hpLOut⟩ :=
    exists_inside_corner_wedge_point P i hconv hleft hr
  obtain ⟨q, hqD, hqball, hqIn, hqOut⟩ :=
    exists_near_diagonal_wedge_point P i w hdiag hconv hwT hr
  have hseg : segment ℝ pL q ⊆ P.carrierᶜ :=
    corner_wedge_segment_off_carrier P i hsep
      hpLIn hpLOut hqIn hqOut hpLball hqball
  have hsegComp : segment ℝ pL q ⊆
      connectedComponentIn P.carrierᶜ pL :=
    (convex_segment pL q).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ pL q) hseg
  have hpLcomp : connectedComponentIn P.carrierᶜ pL =
      Schoenflies.inside P.carrier :=
    P.isSeparating_carrier.connectedComponentIn_eq_inside hpLinside
  have hqInside : q ∈ Schoenflies.inside P.carrier := by
    rw [← hpLcomp]
    exact hsegComp (right_mem_segment ℝ pL q)
  have hDsub : openSegment ℝ (P.vertex i) (P.vertex w) ⊆ P.carrierᶜ := by
    intro z hz
    rw [Set.mem_compl_iff]
    intro hzC
    rcases Set.mem_iUnion.mp hzC with ⟨k, hzk⟩
    exact Set.disjoint_left.mp (hdiag.2.2.2 k) hz hzk
  have hDcomp : openSegment ℝ (P.vertex i) (P.vertex w) ⊆
      connectedComponentIn P.carrierᶜ q :=
    (convex_openSegment (P.vertex i) (P.vertex w)).isPreconnected
      |>.subset_connectedComponentIn hqD hDsub
  have hqcomp : connectedComponentIn P.carrierᶜ q =
      Schoenflies.inside P.carrier :=
    P.isSeparating_carrier.connectedComponentIn_eq_inside hqInside
  rw [← hqcomp]
  exact hDcomp

#print axioms diagonal_span_two_le
#print axioms splitVertex_injective
#print axioms splitEdge_kept
#print axioms splitEdge_last
#print axioms split_edges_meet
#print axioms splitPrePolygon
#print axioms splitPrePolygon_carrier
#print axioms closure_inside_eq_union_child_closures
#print axioms child_closures_inter_eq_diagonal
#print axioms exists_vertex_isolating_ball
#print axioms open_corner_wedge_off_carrier
#print axioms diagonal_endpoint_mem_open_corner_wedge
#print axioms corner_wedge_segment_off_carrier
#print axioms exists_near_diagonal_wedge_point
#print axioms exists_inside_corner_wedge_point
#print axioms openDiagonal_subset_inside_of_localLeft

end MathLab.PolygonRearrangement.PolygonDiagonalSplitScratch
