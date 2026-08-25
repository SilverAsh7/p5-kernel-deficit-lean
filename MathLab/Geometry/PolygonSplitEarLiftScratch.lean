/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonDiagonalSplitScratch

/-!
# Lifting an interior child ear across a polygonal diagonal split

The strong-induction proof splits a `PrePolygon` along an internal diagonal.
An ear of either child whose apex is not a diagonal endpoint has the same
three vertices in the parent.  To exclude vertices of the other child one
also needs the honest geometric fact that the child's closed ear triangle is
contained in the child's closed bounded region.  This module records that
fact as `EarTriangleInClosure`; it is not silently inferred from the finite
empty-triangle predicate.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonSplitEarLiftScratch

open PolygonDiagonalSplitScratch
open PolygonEarSelectorGeometryScratch

/-- The closed corner triangle at `k` lies in the closed bounded side of the
polygon.  This is the geometric invariant needed to lift an ear across a
diagonal split; `IsEarVertex` alone only records the finite vertex-exclusion
condition. -/
def EarTriangleInClosure {m : ℕ} (P : Schoenflies.PrePolygon m)
    (k : ZMod (m + 3)) : Prop :=
  ∀ x : E,
    inTriangle (P.vertex (k - 1)) (P.vertex k) (P.vertex (k + 1)) x →
      x ∈ closure (Schoenflies.inside P.carrier)

/-- The parent index represented by a forward-child index. -/
def liftSplitIndex {m : ℕ} {i j : ZMod (m + 3)}
    (k : ZMod (splitParameter i j + 3)) : ZMod (m + 3) :=
  i + ((k.val : ℕ) : ZMod (m + 3))

/-- Avoiding zero and the last cyclic index is exactly the arithmetic
interiority condition used by both split-ear lifts. -/
theorem zmod_val_interior_of_ne_zero_last {N : ℕ} (hN : 1 ≤ N)
    (k : ZMod N) (hzero : k ≠ 0)
    (hlast : k ≠ ((N - 1 : ℕ) : ZMod N)) :
    0 < k.val ∧ k.val + 1 < N := by
  let _ : NeZero N := ⟨by omega⟩
  have hkval₀ : k.val ≠ 0 := by
    intro h
    exact hzero ((ZMod.val_eq_zero k).mp h)
  have hkvallast : k.val ≠ N - 1 := by
    intro h
    apply hlast
    rw [← ZMod.natCast_zmod_val k, h]
  have hklt := ZMod.val_lt k
  omega

/-- Form matched to induction on the closing diagonal edge: its two endpoint
indices are the last child index and its cyclic successor. -/
theorem zmod_val_interior_of_avoiding_closingEdge {N : ℕ}
    (hN : 1 ≤ N) (k : ZMod N)
    (hlast : k ≠ ((N - 1 : ℕ) : ZMod N))
    (hlastSucc : k ≠ ((N - 1 : ℕ) : ZMod N) + 1) :
    0 < k.val ∧ k.val + 1 < N := by
  let _ : NeZero N := ⟨by omega⟩
  have hlastSuccZero : ((N - 1 : ℕ) : ZMod N) + 1 = 0 := by
    calc
      ((N - 1 : ℕ) : ZMod N) + 1 =
          ((N - 1 + 1 : ℕ) : ZMod N) := by push_cast; ring
      _ = (N : ZMod N) := by rw [Nat.sub_add_cancel hN]
      _ = 0 := ZMod.natCast_self N
  apply zmod_val_interior_of_ne_zero_last hN k
  · rwa [← hlastSuccZero]
  · exact hlast

@[simp] theorem splitVertex_eq_liftSplitIndex {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (k : ZMod (splitParameter i j + 3)) :
    splitVertex P i j k = P.vertex (liftSplitIndex k) := rfl

/-- Away from the first child index, predecessor is ordinary predecessor on
natural representatives. -/
theorem split_pred_val {m : ℕ} {P : Schoenflies.PrePolygon m}
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j)
    (k : ZMod (splitParameter i j + 3)) (hk : 0 < k.val) :
    (k - 1).val = k.val - 1 := by
  have hd₂ := diagonal_span_two_le P hdiag
  have hcount : splitParameter i j + 3 = (j - i).val + 1 := by
    simpa only [splitCount] using splitParameter_add_three hd₂
  have hlt : k.val - 1 < splitParameter i j + 3 := by
    have hklt := ZMod.val_lt k
    omega
  have heq : k - 1 =
      ((k.val - 1 : ℕ) : ZMod (splitParameter i j + 3)) := by
    apply add_right_cancel (b := (1 : ZMod (splitParameter i j + 3)))
    have hk₁ : 1 ≤ k.val := by omega
    calc
      k - 1 + 1 = k := sub_add_cancel k 1
      _ = ((k.val : ℕ) : ZMod (splitParameter i j + 3)) :=
        (ZMod.natCast_zmod_val k).symm
      _ = (((k.val - 1) + 1 : ℕ) :
          ZMod (splitParameter i j + 3)) := by
        rw [Nat.sub_add_cancel hk₁]
      _ = ((k.val - 1 : ℕ) : ZMod (splitParameter i j + 3)) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
  rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- An interior forward-child vertex has the same predecessor in the parent. -/
theorem liftSplitIndex_pred {m : ℕ} {P : Schoenflies.PrePolygon m}
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j)
    (k : ZMod (splitParameter i j + 3)) (hk : 0 < k.val) :
    liftSplitIndex (k - 1) = liftSplitIndex k - 1 := by
  simp only [liftSplitIndex, split_pred_val hdiag k hk]
  have hkone : 1 ≤ k.val := by omega
  rw [Nat.cast_sub hkone]
  ring

/-- Away from the last child index, successor is ordinary successor in the
parent. -/
theorem liftSplitIndex_succ {m : ℕ} {P : Schoenflies.PrePolygon m}
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j)
    (k : ZMod (splitParameter i j + 3))
    (hk : k.val + 1 < splitParameter i j + 3) :
    liftSplitIndex (k + 1) = liftSplitIndex k + 1 := by
  have hd₂ := diagonal_span_two_le P hdiag
  have hcount : splitParameter i j + 3 = (j - i).val + 1 := by
    simpa only [splitCount] using splitParameter_add_three hd₂
  have hkspan : k.val < (j - i).val := by omega
  simp only [liftSplitIndex, split_succ_val hdiag k hkspan]
  push_cast
  ring

/-- At a non-endpoint child index, the entire corner triple is inherited
literally from the parent. -/
theorem split_interior_triple {m : ℕ} (P : Schoenflies.PrePolygon m)
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j)
    (k : ZMod (splitParameter i j + 3))
    (hk₀ : 0 < k.val)
    (hk₁ : k.val + 1 < splitParameter i j + 3) :
    (splitPrePolygon P hdiag).vertex (k - 1) =
        P.vertex (liftSplitIndex k - 1) ∧
      (splitPrePolygon P hdiag).vertex k =
        P.vertex (liftSplitIndex k) ∧
      (splitPrePolygon P hdiag).vertex (k + 1) =
        P.vertex (liftSplitIndex k + 1) := by
  constructor
  · change P.vertex (liftSplitIndex (k - 1)) =
      P.vertex (liftSplitIndex k - 1)
    exact congrArg P.vertex (liftSplitIndex_pred hdiag k hk₀)
  · constructor
    · rfl
    · change P.vertex (liftSplitIndex (k + 1)) =
        P.vertex (liftSplitIndex k + 1)
      exact congrArg P.vertex (liftSplitIndex_succ hdiag k hk₁)

/-- The corner determinant at an interior child index is the parent's corner
determinant at the lifted index. -/
theorem cornerDet_split_interior {m : ℕ} (P : Schoenflies.PrePolygon m)
    {i j : ZMod (m + 3)} (hdiag : IsDiagonal P i j)
    (k : ZMod (splitParameter i j + 3))
    (hk₀ : 0 < k.val)
    (hk₁ : k.val + 1 < splitParameter i j + 3) :
    cornerDet (splitPrePolygon P hdiag) k =
      cornerDet P (liftSplitIndex k) := by
  rcases split_interior_triple P hdiag k hk₀ hk₁ with ⟨hprev, hcur, hnext⟩
  simp only [cornerDet]
  rw [hprev, hcur, hnext]

/-! ## The geometric region certificate of a finite ear -/

/-- The strict interior of the corner triangle, written in the same three
determinant coordinates as `inTriangle`. -/
def openCornerTriangle {m : ℕ} (P : Schoenflies.PrePolygon m)
    (k : ZMod (m + 3)) : Set E :=
  {x | 0 < PlanarArea.det2
          (P.vertex k - P.vertex (k - 1)) (x - P.vertex (k - 1)) ∧
        0 < PlanarArea.det2
          (P.vertex (k + 1) - P.vertex k) (x - P.vertex k) ∧
        0 < PlanarArea.det2
          (P.vertex (k - 1) - P.vertex (k + 1)) (x - P.vertex (k + 1))}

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

private theorem positive_affine_combo {u v A B : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hA : 0 < A) (hB : 0 < B) :
    0 < u * A + v * B := by
  by_cases hu₀ : u = 0
  · subst u
    have hv₁ : v = 1 := by linarith
    simpa only [zero_mul, zero_add, hv₁, one_mul] using hB
  · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu₀)
    exact add_pos_of_pos_of_nonneg (mul_pos hupos hA) (mul_nonneg hv hB.le)

private theorem det2_segment_zero (a b x : E)
    (hx : x ∈ segment ℝ a b) :
    PlanarArea.det2 (b - a) (x - a) = 0 := by
  obtain ⟨u, v, hu, hv, huv, hxeq⟩ := hx
  rw [← hxeq]
  have hu' : u = 1 - v := by linarith
  rw [hu']
  simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- The strict corner triangle is convex. -/
theorem convex_openCornerTriangle {m : ℕ}
    (P : Schoenflies.PrePolygon m) (k : ZMod (m + 3)) :
    Convex ℝ (openCornerTriangle P k) := by
  intro x hx y hy u v hu hv huv
  rcases hx with ⟨hx₁, hx₂, hx₃⟩
  rcases hy with ⟨hy₁, hy₂, hy₃⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [det2_affine_combo _ _ _ _ _ _ huv] <;>
    exact positive_affine_combo hu hv huv (by assumption) (by assumption)

/-- The barycentre belongs to the strict corner triangle at a positive
corner. -/
theorem cornerCentroid_mem_openCornerTriangle {m : ℕ}
    (P : Schoenflies.PrePolygon m) (k : ZMod (m + 3))
    (hconv : 0 < cornerDet P k) :
    (3 : ℝ)⁻¹ •
        (P.vertex (k - 1) + P.vertex k + P.vertex (k + 1)) ∈
      openCornerTriangle P k := by
  let a := P.vertex (k - 1)
  let b := P.vertex k
  let c := P.vertex (k + 1)
  let cen : E := (3 : ℝ)⁻¹ • (a + b + c)
  have hbase : 0 < PlanarArea.det2 (b - a) (c - b) := by
    simpa only [cornerDet, a, b, c] using hconv
  change cen ∈ openCornerTriangle P k
  refine ⟨?_, ?_, ?_⟩
  · have heq : PlanarArea.det2 (b - a) (cen - a) =
        PlanarArea.det2 (b - a) (c - b) / 3 := by
      simp only [cen, PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      norm_num
      ring
    rw [show P.vertex k - P.vertex (k - 1) = b - a by rfl,
      show cen - P.vertex (k - 1) = cen - a by rfl, heq]
    linarith
  · have heq : PlanarArea.det2 (c - b) (cen - b) =
        PlanarArea.det2 (b - a) (c - b) / 3 := by
      simp only [cen, PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      norm_num
      ring
    rw [show P.vertex (k + 1) - P.vertex k = c - b by rfl,
      show cen - P.vertex k = cen - b by rfl, heq]
    linarith
  · have heq : PlanarArea.det2 (a - c) (cen - c) =
        PlanarArea.det2 (b - a) (c - b) / 3 := by
      simp only [cen, PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      norm_num
      ring
    rw [show P.vertex (k - 1) - P.vertex (k + 1) = a - c by rfl,
      show cen - P.vertex (k + 1) = cen - c by rfl, heq]
    linarith

/-- A finite empty positive ear has no polygon carrier point in the strict
interior of its corner triangle. -/
theorem openCornerTriangle_subset_compl_of_isEarVertex {m : ℕ}
    (P : Schoenflies.PrePolygon m) (k : ZMod (m + 3))
    (hear : IsEarVertex P k) :
    openCornerTriangle P k ⊆ P.carrierᶜ := by
  intro x hx hxcarrier
  let a := P.vertex (k - 1)
  let b := P.vertex k
  let c := P.vertex (k + 1)
  have hbase : 0 < PlanarArea.det2 (b - a) (c - a) := by
    have h := hear.1
    rw [cornerDet_eq_baseDet] at h
    simpa only [a, b, c] using h
  rcases Set.mem_iUnion.mp hxcarrier with ⟨e, hxe⟩
  by_cases heprev : e = k - 1
  · subst e
    have hz := det2_segment_zero a b x (by
      simpa only [a, b, Schoenflies.PrePolygon.edge,
        show (k - 1 : ZMod (m + 3)) + 1 = k by ring] using hxe)
    simpa only [a, b] using (ne_of_gt hx.1 hz)
  by_cases hecur : e = k
  · subst e
    have hz := det2_segment_zero b c x (by
      simpa only [b, c, Schoenflies.PrePolygon.edge] using hxe)
    simpa only [b, c] using (ne_of_gt hx.2.1 hz)
  have hvertexDeep : ∀ t : ZMod (m + 3),
      P.vertex t ∈ P.edge e →
      inTriangle a b c (P.vertex t) →
      0 < PlanarArea.det2 (a - c) (P.vertex t - c) → False := by
    intro t hte httri htdeep
    by_cases htprev : t = k - 1
    · subst t
      have hz : PlanarArea.det2 (a - c) (a - c) = 0 := by
        simp only [PlanarArea.det2, PiLp.sub_apply]
        ring
      rw [hz] at htdeep
      linarith
    by_cases htcur : t = k
    · subst t
      exact (vertex_not_mem_edge_of_nonincident P hecur heprev) hte
    by_cases htnext : t = k + 1
    · subst t
      have hz : PlanarArea.det2 (a - c) (c - c) = 0 := by
        simp [PlanarArea.det2]
      rw [hz] at htdeep
      linarith
    exact hear.2 t htprev htcur htnext httri
  have hexit := deep_segment_exit a b c 0 le_rfl hbase
    (P.vertex e) (P.vertex (e + 1)) x hx.1 hx.2.1 hx.2.2
    (by simpa only [Schoenflies.PrePolygon.edge] using hxe)
  rcases hexit with ⟨q, hqe, hqab, hqdeep⟩ |
      ⟨q, hqe, hqbc, hqdeep⟩ |
      ⟨z, hzends, hztri, hzdeep⟩
  · have hpair := P.edges_meet (k - 1) e (Ne.symm heprev)
        (by
          refine ⟨?_, hqe⟩
          simpa only [a, b, Schoenflies.PrePolygon.edge,
            show (k - 1 : ZMod (m + 3)) + 1 = k by ring] using hqab)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
    rcases hpair with hqa | hqb
    · have hz : PlanarArea.det2 (a - c) (a - c) = 0 := by
        simp only [PlanarArea.det2, PiLp.sub_apply]
        ring
      rw [hqa, hz] at hqdeep
      linarith
    · have hqb' : q = b := by
        simpa only [b, show (k - 1 : ZMod (m + 3)) + 1 = k by ring] using hqb
      have hbmem : b ∈ P.edge e := by rwa [← hqb']
      exact (vertex_not_mem_edge_of_nonincident P hecur heprev) hbmem
  · have hpair := P.edges_meet k e (Ne.symm hecur)
        (by
          refine ⟨?_, hqe⟩
          simpa only [b, c, Schoenflies.PrePolygon.edge] using hqbc)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
    rcases hpair with hqb | hqc
    · have hqb' : q = b := by simpa only [b] using hqb
      have hbmem : b ∈ P.edge e := by rwa [← hqb']
      exact (vertex_not_mem_edge_of_nonincident P hecur heprev) hbmem
    · have hz : PlanarArea.det2 (a - c) (c - c) = 0 := by
        simp [PlanarArea.det2]
      rw [hqc, hz] at hqdeep
      linarith
  · rcases hzends with rfl | rfl
    · exact hvertexDeep e (left_mem_segment ℝ _ _) hztri hzdeep
    · exact hvertexDeep (e + 1) (right_mem_segment ℝ _ _) hztri hzdeep

/-- Every point of the closed corner triangle is a limit of points of its
strict interior when the corner determinant is positive. -/
theorem inTriangle_mem_closure_openCornerTriangle {m : ℕ}
    (P : Schoenflies.PrePolygon m) (k : ZMod (m + 3))
    (hconv : 0 < cornerDet P k) {x : E}
    (hx : inTriangle (P.vertex (k - 1)) (P.vertex k)
      (P.vertex (k + 1)) x) :
    x ∈ closure (openCornerTriangle P k) := by
  let cen : E := (3 : ℝ)⁻¹ •
    (P.vertex (k - 1) + P.vertex k + P.vertex (k + 1))
  have hcen : cen ∈ openCornerTriangle P k := by
    simpa only [cen] using cornerCentroid_mem_openCornerTriangle P k hconv
  have hseg : openSegment ℝ x cen ⊆ openCornerTriangle P k := by
    intro z hz
    obtain ⟨u, v, hu, hv, huv, hzeq⟩ := hz
    rcases hx with ⟨hx₁, hx₂, hx₃⟩
    rcases hcen with ⟨hc₁, hc₂, hc₃⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hzeq, det2_affine_combo _ _ _ _ _ _ huv]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le hx₁)
        (mul_pos hv hc₁)
    · rw [← hzeq, det2_affine_combo _ _ _ _ _ _ huv]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le hx₂)
        (mul_pos hv hc₂)
    · rw [← hzeq, det2_affine_combo _ _ _ _ _ _ huv]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le hx₃)
        (mul_pos hv hc₃)
  apply closure_mono hseg
  exact segment_subset_closure_openSegment (left_mem_segment ℝ x cen)

/-- Local-left orientation identifies the connected strict ear triangle with
the bounded component rather than the unbounded component. -/
theorem openCornerTriangle_subset_inside_of_localLeft {m : ℕ}
    (P : Schoenflies.PrePolygon m) (k : ZMod (m + 3))
    (hear : IsEarVertex P k)
    (hleft : BoundaryInsideLocallyLeft P) :
    openCornerTriangle P k ⊆ Schoenflies.inside P.carrier := by
  let a := P.vertex (k - 1)
  let b := P.vertex k
  let c := P.vertex (k + 1)
  have hbase : 0 < PlanarArea.det2 (b - a) (c - b) := by
    simpa only [cornerDet, a, b, c] using hear.1
  have hbthird : 0 < PlanarArea.det2 (a - c) (b - c) := by
    have heq : PlanarArea.det2 (a - c) (b - c) =
        PlanarArea.det2 (b - a) (c - b) := by
      simp only [PlanarArea.det2, PiLp.sub_apply]
      ring
    rw [heq]
    exact hbase
  have hcont : Continuous (fun y : E =>
      PlanarArea.det2 (a - c) (y - c)) := by
    unfold PlanarArea.det2
    fun_prop
  have hopen : IsOpen {y : E | 0 < PlanarArea.det2 (a - c) (y - c)} :=
    isOpen_lt continuous_const hcont
  have hnhds : {y : E | 0 < PlanarArea.det2 (a - c) (y - c)} ∈ nhds b :=
    hopen.mem_nhds hbthird
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨p, hpinside, hpball, hpIncoming, hpOutgoing⟩ :=
    exists_inside_corner_wedge_point P k hear.1 hleft hr
  have hpU : p ∈ openCornerTriangle P k := by
    refine ⟨?_, ?_, ?_⟩
    · have heq : PlanarArea.det2 (b - a) (p - a) =
          PlanarArea.det2 (b - a) (p - b) := by
        simp only [PlanarArea.det2, PiLp.sub_apply]
        ring
      rw [show P.vertex k - P.vertex (k - 1) = b - a by rfl,
        show p - P.vertex (k - 1) = p - a by rfl, heq]
      simpa only [a, b] using hpIncoming
    · simpa only [b, c] using hpOutgoing
    · exact hball hpball
  have hUoff : openCornerTriangle P k ⊆ P.carrierᶜ :=
    openCornerTriangle_subset_compl_of_isEarVertex P k hear
  have hUcomp : openCornerTriangle P k ⊆
      connectedComponentIn P.carrierᶜ p :=
    (convex_openCornerTriangle P k).isPreconnected
      |>.subset_connectedComponentIn hpU hUoff
  have hpcomp : connectedComponentIn P.carrierᶜ p =
      Schoenflies.inside P.carrier :=
    P.isSeparating_carrier.connectedComponentIn_eq_inside hpinside
  rw [← hpcomp]
  exact hUcomp

/-- A finite empty positive ear automatically carries the closed-region
certificate needed by diagonal-split induction. -/
theorem earTriangleInClosure_of_isEarVertex_of_localLeft {m : ℕ}
    (P : Schoenflies.PrePolygon m) (k : ZMod (m + 3))
    (hear : IsEarVertex P k)
    (hleft : BoundaryInsideLocallyLeft P) :
    EarTriangleInClosure P k := by
  intro x hx
  have hxcl : x ∈ closure (openCornerTriangle P k) :=
    inTriangle_mem_closure_openCornerTriangle P k hear.1 hx
  exact closure_mono
    (openCornerTriangle_subset_inside_of_localLeft P k hear hleft) hxcl

/-- Every parent vertex on the closed forward cyclic span from `i` to `j`
is represented by a vertex of the forward child. -/
theorem exists_splitIndex_of_forward_offset_le {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j l : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hle : (l - i).val ≤ (j - i).val) :
    ∃ k : ZMod (splitParameter i j + 3), liftSplitIndex k = l := by
  let k : ZMod (splitParameter i j + 3) :=
    (((l - i).val : ℕ) : ZMod (splitParameter i j + 3))
  have hd₂ := diagonal_span_two_le P hdiag
  have hcount : splitParameter i j + 3 = (j - i).val + 1 := by
    simpa only [splitCount] using splitParameter_add_three hd₂
  have hkval : k.val = (l - i).val := by
    dsimp only [k]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    omega
  refine ⟨k, ?_⟩
  simp only [liftSplitIndex, hkval]
  rw [ZMod.natCast_zmod_val]
  ring

/-- A parent vertex strictly past `j` on the forward span is represented by
the reverse child. -/
theorem exists_reverse_splitIndex_of_forward_offset_lt {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j l : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hlt : (j - i).val < (l - i).val) :
    ∃ k : ZMod (splitParameter j i + 3),
      (liftSplitIndex (i := j) (j := i) k) = l := by
  have hdlt := ZMod.val_lt (j - i)
  have hllt := ZMod.val_lt (l - i)
  have hcast : l - j =
      (((l - i).val - (j - i).val : ℕ) : ZMod (m + 3)) := by
    calc
      l - j = (l - i) - (j - i) := by ring
      _ = ((l - i).val : ZMod (m + 3)) -
          ((j - i).val : ZMod (m + 3)) := by
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      _ = (((l - i).val - (j - i).val : ℕ) :
          ZMod (m + 3)) := by
        rw [Nat.cast_sub (by omega)]
  have hdiffLt : (l - i).val - (j - i).val < m + 3 := by omega
  have hval : (l - j).val = (l - i).val - (j - i).val := by
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hdiffLt]
  have hrev : (i - j).val = m + 3 - (j - i).val :=
    reverse_span_val hdiag.1
  apply exists_splitIndex_of_forward_offset_le P (isDiagonal_symm hdiag)
  rw [hval, hrev]
  omega

/-- Every listed polygon vertex belongs to the closure of its bounded Jordan
component. -/
theorem vertex_mem_closure_inside {m : ℕ} (P : Schoenflies.PrePolygon m)
    (l : ZMod (m + 3)) :
    P.vertex l ∈ closure (Schoenflies.inside P.carrier) :=
  (Schoenflies.IsRegionOf.inside P.carrier).subset_closure
    P.isSeparating_carrier (P.vertex_mem_carrier l)

/-- A listed parent vertex on a diagonal segment is one of its two
endpoints. -/
theorem vertex_eq_endpoint_of_mem_diagonal {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j l : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hl : P.vertex l ∈ segment ℝ (P.vertex i) (P.vertex j)) :
    l = i ∨ l = j := by
  by_cases hli : P.vertex l = P.vertex i
  · exact Or.inl (P.vertex_inj hli)
  by_cases hlj : P.vertex l = P.vertex j
  · exact Or.inr (P.vertex_inj hlj)
  have hlopen : P.vertex l ∈
      openSegment ℝ (P.vertex i) (P.vertex j) :=
    mem_openSegment_of_ne_left_right
      (fun h => hli h.symm) (fun h => hlj h.symm) hl
  rcases Set.mem_iUnion.mp (P.vertex_mem_carrier l) with ⟨e, hle⟩
  exact (Set.disjoint_left.mp (hdiag.2.2.2 e) hlopen hle).elim

/-- An ear at a non-endpoint vertex of the forward child lifts to an ear of
the parent.  The closed-triangle invariant is precisely what excludes parent
vertices belonging to the other child. -/
theorem isEarVertex_of_splitInterior {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier)
    (k : ZMod (splitParameter i j + 3))
    (hk₀ : 0 < k.val)
    (hk₁ : k.val + 1 < splitParameter i j + 3)
    (hear : IsEarVertex (splitPrePolygon P hdiag) k)
    (hregion : EarTriangleInClosure (splitPrePolygon P hdiag) k) :
    IsEarVertex P (liftSplitIndex k) := by
  let Q₁ := splitPrePolygon P hdiag
  let Q₂ := splitPrePolygon P (isDiagonal_symm hdiag)
  rcases split_interior_triple P hdiag k hk₀ hk₁ with
    ⟨hprev, hcur, hnext⟩
  refine ⟨?_, ?_⟩
  · rw [← cornerDet_split_interior P hdiag k hk₀ hk₁]
    exact hear.1
  · intro l hlprev hlcur hlnext hltri
    by_cases hforward : (l - i).val ≤ (j - i).val
    · obtain ⟨q, hq⟩ :=
        exists_splitIndex_of_forward_offset_le P hdiag hforward
      have hqprev : q ≠ k - 1 := by
        intro heq
        apply hlprev
        calc
          l = liftSplitIndex q := hq.symm
          _ = liftSplitIndex (k - 1) := by rw [heq]
          _ = liftSplitIndex k - 1 := liftSplitIndex_pred hdiag k hk₀
      have hqcur : q ≠ k := by
        intro heq
        apply hlcur
        calc
          l = liftSplitIndex q := hq.symm
          _ = liftSplitIndex k := by rw [heq]
      have hqnext : q ≠ k + 1 := by
        intro heq
        apply hlnext
        calc
          l = liftSplitIndex q := hq.symm
          _ = liftSplitIndex (k + 1) := by rw [heq]
          _ = liftSplitIndex k + 1 := liftSplitIndex_succ hdiag k hk₁
      apply hear.2 q hqprev hqcur hqnext
      change inTriangle
        (Q₁.vertex (k - 1)) (Q₁.vertex k) (Q₁.vertex (k + 1))
          (Q₁.vertex q)
      rw [hprev, hcur, hnext]
      change inTriangle
        (P.vertex (liftSplitIndex k - 1))
        (P.vertex (liftSplitIndex k))
        (P.vertex (liftSplitIndex k + 1))
        (P.vertex (liftSplitIndex q))
      rwa [hq]
    · have hpast : (j - i).val < (l - i).val := by omega
      have hlcl₁ : P.vertex l ∈
          closure (Schoenflies.inside Q₁.carrier) := by
        apply hregion (P.vertex l)
        change inTriangle
          (Q₁.vertex (k - 1)) (Q₁.vertex k) (Q₁.vertex (k + 1))
            (P.vertex l)
        rw [hprev, hcur, hnext]
        exact hltri
      obtain ⟨q, hq⟩ :=
        exists_reverse_splitIndex_of_forward_offset_lt P hdiag hpast
      have hlcl₂ : P.vertex l ∈
          closure (Schoenflies.inside Q₂.carrier) := by
        have hqmem : Q₂.vertex q ∈
            closure (Schoenflies.inside Q₂.carrier) :=
          vertex_mem_closure_inside Q₂ q
        change P.vertex (liftSplitIndex (i := j) (j := i) q) ∈
          closure (Schoenflies.inside Q₂.carrier) at hqmem
        rwa [hq] at hqmem
      have hlseg : P.vertex l ∈
          segment ℝ (P.vertex i) (P.vertex j) := by
        have hinter : P.vertex l ∈
            closure (Schoenflies.inside Q₁.carrier) ∩
              closure (Schoenflies.inside Q₂.carrier) :=
          ⟨hlcl₁, hlcl₂⟩
        rw [child_closures_inter_eq_diagonal P hdiag hinside] at hinter
        exact hinter
      rcases vertex_eq_endpoint_of_mem_diagonal P hdiag hlseg with rfl | rfl
      · apply hforward
        simp
      · apply hforward
        simp

/-- The same inherited corner triangle remains in the parent closed bounded
region, since the forward child closure is one member of the exact crosscut
decomposition. -/
theorem earTriangleInClosure_of_splitInterior {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier)
    (k : ZMod (splitParameter i j + 3))
    (hk₀ : 0 < k.val)
    (hk₁ : k.val + 1 < splitParameter i j + 3)
    (hregion : EarTriangleInClosure (splitPrePolygon P hdiag) k) :
    EarTriangleInClosure P (liftSplitIndex k) := by
  let Q₁ := splitPrePolygon P hdiag
  let Q₂ := splitPrePolygon P (isDiagonal_symm hdiag)
  rcases split_interior_triple P hdiag k hk₀ hk₁ with
    ⟨hprev, hcur, hnext⟩
  intro x hx
  have hx₁ : x ∈ closure (Schoenflies.inside Q₁.carrier) := by
    apply hregion x
    change inTriangle
      (Q₁.vertex (k - 1)) (Q₁.vertex k) (Q₁.vertex (k + 1)) x
    rw [hprev, hcur, hnext]
    exact hx
  rw [closure_inside_eq_union_child_closures P hdiag hinside]
  exact Or.inl hx₁

/-- Paired form consumed by the strong-induction driver. -/
theorem earWithRegion_of_splitInterior {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier)
    (k : ZMod (splitParameter i j + 3))
    (hk₀ : 0 < k.val)
    (hk₁ : k.val + 1 < splitParameter i j + 3)
    (hear : IsEarVertex (splitPrePolygon P hdiag) k)
    (hregion : EarTriangleInClosure (splitPrePolygon P hdiag) k) :
    IsEarVertex P (liftSplitIndex k) ∧
      EarTriangleInClosure P (liftSplitIndex k) :=
  ⟨isEarVertex_of_splitInterior P hdiag hinside k hk₀ hk₁ hear hregion,
    earTriangleInClosure_of_splitInterior P hdiag hinside k hk₀ hk₁ hregion⟩

/-- Root-facing forward lift: child local-left orientation supplies the
closed-triangle invariant automatically. -/
theorem isEarVertex_of_splitInterior_of_localLeft {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier)
    (k : ZMod (splitParameter i j + 3))
    (hk₀ : 0 < k.val)
    (hk₁ : k.val + 1 < splitParameter i j + 3)
    (hear : IsEarVertex (splitPrePolygon P hdiag) k)
    (hChildLeft : BoundaryInsideLocallyLeft (splitPrePolygon P hdiag)) :
    IsEarVertex P (liftSplitIndex k) :=
  isEarVertex_of_splitInterior P hdiag hinside k hk₀ hk₁ hear
    (earTriangleInClosure_of_isEarVertex_of_localLeft
      (splitPrePolygon P hdiag) k hear hChildLeft)

/-- Symmetric lifting from the child following the reverse cyclic span. -/
theorem isEarVertex_of_reverseSplitInterior {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier)
    (k : ZMod (splitParameter j i + 3))
    (hk₀ : 0 < k.val)
    (hk₁ : k.val + 1 < splitParameter j i + 3)
    (hear : IsEarVertex (splitPrePolygon P (isDiagonal_symm hdiag)) k)
    (hregion : EarTriangleInClosure
      (splitPrePolygon P (isDiagonal_symm hdiag)) k) :
    IsEarVertex P (liftSplitIndex (i := j) (j := i) k) := by
  have hinside' : openSegment ℝ (P.vertex j) (P.vertex i) ⊆
      Schoenflies.inside P.carrier := by
    rwa [openSegment_symm]
  exact isEarVertex_of_splitInterior P (isDiagonal_symm hdiag) hinside'
    k hk₀ hk₁ hear hregion

/-- Paired reverse-child form consumed by the strong-induction driver. -/
theorem earWithRegion_of_reverseSplitInterior {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier)
    (k : ZMod (splitParameter j i + 3))
    (hk₀ : 0 < k.val)
    (hk₁ : k.val + 1 < splitParameter j i + 3)
    (hear : IsEarVertex (splitPrePolygon P (isDiagonal_symm hdiag)) k)
    (hregion : EarTriangleInClosure
      (splitPrePolygon P (isDiagonal_symm hdiag)) k) :
    IsEarVertex P (liftSplitIndex (i := j) (j := i) k) ∧
      EarTriangleInClosure P (liftSplitIndex (i := j) (j := i) k) := by
  have hinside' : openSegment ℝ (P.vertex j) (P.vertex i) ⊆
      Schoenflies.inside P.carrier := by
    rwa [openSegment_symm]
  exact earWithRegion_of_splitInterior P (isDiagonal_symm hdiag) hinside'
    k hk₀ hk₁ hear hregion

/-- Root-facing reverse lift: reverse-child local-left orientation supplies
the closed-triangle invariant automatically. -/
theorem isEarVertex_of_reverseSplitInterior_of_localLeft {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier)
    (k : ZMod (splitParameter j i + 3))
    (hk₀ : 0 < k.val)
    (hk₁ : k.val + 1 < splitParameter j i + 3)
    (hear : IsEarVertex (splitPrePolygon P (isDiagonal_symm hdiag)) k)
    (hChildLeft : BoundaryInsideLocallyLeft
      (splitPrePolygon P (isDiagonal_symm hdiag))) :
    IsEarVertex P (liftSplitIndex (i := j) (j := i) k) := by
  have hinside' : openSegment ℝ (P.vertex j) (P.vertex i) ⊆
      Schoenflies.inside P.carrier := by
    rwa [openSegment_symm]
  exact isEarVertex_of_splitInterior_of_localLeft P
    (isDiagonal_symm hdiag) hinside' k hk₀ hk₁ hear hChildLeft

#print axioms split_pred_val
#print axioms zmod_val_interior_of_avoiding_closingEdge
#print axioms split_interior_triple
#print axioms cornerDet_split_interior
#print axioms openCornerTriangle_subset_compl_of_isEarVertex
#print axioms earTriangleInClosure_of_isEarVertex_of_localLeft
#print axioms exists_reverse_splitIndex_of_forward_offset_lt
#print axioms vertex_eq_endpoint_of_mem_diagonal
#print axioms isEarVertex_of_splitInterior
#print axioms earWithRegion_of_splitInterior
#print axioms isEarVertex_of_splitInterior_of_localLeft
#print axioms isEarVertex_of_reverseSplitInterior
#print axioms earWithRegion_of_reverseSplitInterior
#print axioms isEarVertex_of_reverseSplitInterior_of_localLeft

end MathLab.PolygonRearrangement.PolygonSplitEarLiftScratch
