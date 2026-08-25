/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonOrientationTopologyScratch
import MathLab.Geometry.PolygonWindingProjectBridgeScratch
import Mathlib

/-!
# Edge isolation and concrete winding jumps

This scratch module connects production simple polygons to the arbitrary-real
winding core.  At a relative-interior point of one edge, structural simplicity
excludes every other edge.  For a nonhorizontal chosen edge, the generic
signed-jump theorem then gives an exact winding difference between nearby
positive- and negative-determinant probes.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonWindingEdgeIsolationScratch

open PolygonOrientationTopologyScratch
open CoordinatePairBridgeScratch
open PolygonWindingProjectBridgeScratch
open PolygonWindingOrientationScratch
open PolygonWindingOrientationScratch.RealCycle

private def finToZMod {N : ℕ} [NeZero N] (i : Fin N) : ZMod N :=
  (i.val : ZMod N)

private def zmodToFin {N : ℕ} [NeZero N] (i : ZMod N) : Fin N :=
  ⟨i.val, ZMod.val_lt i⟩

@[simp] private lemma zmodToFin_finToZMod {N : ℕ} [NeZero N]
    (i : Fin N) :
    zmodToFin (finToZMod i) = i := by
  apply Fin.ext
  exact ZMod.val_cast_of_lt i.isLt

@[simp] private lemma finToZMod_zmodToFin {N : ℕ} [NeZero N]
    (i : ZMod N) :
    finToZMod (zmodToFin i) = i := by
  apply ZMod.val_injective N
  simp [finToZMod, zmodToFin]

@[simp] private lemma zmodToFin_add_one {m : ℕ}
    (i : ZMod (m + 3)) :
    zmodToFin (i + 1) = finRotate (m + 3) (zmodToFin i) := by
  letI : Fact (1 < m + 3) := ⟨by omega⟩
  apply Fin.ext
  simp only [zmodToFin, ZMod.val_add, ZMod.val_one, finRotate_apply,
    Fin.val_add, Fin.val_one]

private def finToCycle {m : ℕ} (F : Polygon E (m + 3))
    (i : Fin (m + 3)) : ZMod (ofPolygon F).n :=
  (i.val : ZMod (ofPolygon F).n)

private def cycleToFin {m : ℕ} (F : Polygon E (m + 3))
    (i : ZMod (ofPolygon F).n) : Fin (m + 3) :=
  ⟨i.val, by simpa [ofPolygon] using ZMod.val_lt i⟩

@[simp] private lemma cycleToFin_finToCycle {m : ℕ}
    (F : Polygon E (m + 3)) (i : Fin (m + 3)) :
    cycleToFin F (finToCycle F i) = i := by
  apply Fin.ext
  have hi : i.val < (ofPolygon F).n := by
    simpa only [ofPolygon_n] using i.isLt
  exact ZMod.val_cast_of_lt hi

@[simp] private lemma finToCycle_cycleToFin {m : ℕ}
    (F : Polygon E (m + 3)) (i : ZMod (ofPolygon F).n) :
    finToCycle F (cycleToFin F i) = i := by
  apply ZMod.val_injective
  change ((i.val : ℕ) : ZMod (ofPolygon F).n).val = i.val
  exact ZMod.val_natCast_of_lt (ZMod.val_lt i)

@[simp] private lemma cycleToFin_add_one {m : ℕ}
    (F : Polygon E (m + 3)) (i : ZMod (ofPolygon F).n) :
    cycleToFin F (i + 1) =
      finRotate (m + 3) (cycleToFin F i) := by
  letI : Fact (1 < m + 3) := ⟨by omega⟩
  apply Fin.ext
  simp only [cycleToFin, ZMod.val_add, ZMod.val_one, finRotate_apply,
    Fin.val_add, Fin.val_one]
  rfl

@[simp] private lemma ofPolygon_vert_cycleToFin {m : ℕ}
    (F : Polygon E (m + 3)) (i : ZMod (ofPolygon F).n) :
    (ofPolygon F).vert i = coords (F (cycleToFin F i)) := by
  rfl

@[simp] lemma ofPolygon_vert_finToCycle {m : ℕ}
    (F : Polygon E (m + 3)) (i : Fin (m + 3)) :
    (ofPolygon F).vert (finToCycle F i) = coords (F i) := by
  rw [ofPolygon_vert_cycleToFin, cycleToFin_finToCycle]

@[simp] lemma ofPolygon_vert_finToCycle_add_one {m : ℕ}
    (F : Polygon E (m + 3)) (i : Fin (m + 3)) :
    (ofPolygon F).vert (finToCycle F i + 1) =
      coords (F (finRotate (m + 3) i)) := by
  rw [ofPolygon_vert_cycleToFin, cycleToFin_add_one,
    cycleToFin_finToCycle]

@[simp] lemma ofPolygon_vert_finToZMod {m : ℕ}
    (F : Polygon E (m + 3)) (i : Fin (m + 3)) :
    (ofPolygon F).vert ((i.val : ℕ) : ZMod (m + 3)) = coords (F i) := by
  rw [ofPolygon_vert]
  apply congrArg coords
  apply congrArg F.vertices
  apply Fin.ext
  exact ZMod.val_cast_of_lt i.isLt

@[simp] lemma ofPolygon_vert_zmodToFin {m : ℕ}
    (F : Polygon E (m + 3)) (i : ZMod (m + 3)) :
    (ofPolygon F).vert i = coords (F (zmodToFin i)) := by
  rfl

/-- A relative-interior point of one structurally simple edge belongs to no
other closed edge. -/
lemma openEdge_not_mem_other_edge {n : ℕ} (F : Polygon E n)
    (hS : IsUnorientedSimpleCycle F) (i : Fin n) (x : E)
    (hx : x ∈ openSegment ℝ (F i) (F (finRotate n i)))
    (j : Fin n) (hji : j ≠ i) :
    x ∉ F.edgeSet ℝ j := by
  have hnd : F.HasNondegenerateEdges := hS.2.2.1
  have hxleft : x ≠ F i := by
    intro h
    subst x
    exact hnd i ((left_mem_openSegment_iff).mp hx)
  have hxright : x ≠ F (finRotate n i) := by
    intro h
    subst x
    exact hnd i ((right_mem_openSegment_iff).mp hx)
  have hxnotEndpoints : x ∉ edgeEndpoints F i := by
    simp only [edgeEndpoints, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact not_or_intro hxleft hxright
  have hxi : x ∈ F.edgeSet ℝ i := by
    simpa only [Polygon.edgeSet, affineSegment_eq_segment] using
      (openSegment_subset_segment ℝ (F i) (F (finRotate n i)) hx)
  intro hxj
  have hxinter : x ∈ F.edgeSet ℝ i ∩ F.edgeSet ℝ j := ⟨hxi, hxj⟩
  rw [hS.2.2.2 i j (Ne.symm hji)] at hxinter
  exact hxnotEndpoints hxinter.1

/-- Pair-coordinate form of open-edge isolation for the real cycle associated
to a production polygon. -/
lemma coords_openEdge_not_mem_other_cycle_edge {m : ℕ}
    (F : Polygon E (m + 3)) (hS : IsUnorientedSimpleCycle F)
    (i : Fin (m + 3)) (x : E)
    (hx : x ∈ openSegment ℝ (F i) (F (finRotate (m + 3) i)))
    (j : ZMod (ofPolygon F).n)
    (hji : j ≠ finToCycle F i) :
    coords x ∉ (ofPolygon F).edgeSeg j := by
  have hjFin : cycleToFin F j ≠ i := by
    intro h
    apply hji
    rw [← finToCycle_cycleToFin F j, h]
  intro hp
  have himg :
      coords x ∈ coords '' segment ℝ (F (cycleToFin F j))
        (F (finRotate (m + 3) (cycleToFin F j))) := by
    rw [image_coords_segment]
    unfold RealCycle.edgeSeg at hp
    rw [ofPolygon_vert_cycleToFin F j,
      ofPolygon_vert_cycleToFin F (j + 1), cycleToFin_add_one] at hp
    exact hp
  rcases himg with ⟨y, hy, hcoord⟩
  have hyx : y = x := coordsHomeomorph.injective hcoord
  subst y
  apply openEdge_not_mem_other_edge F hS i x hx (cycleToFin F j) hjFin
  simpa only [Polygon.edgeSet, affineSegment_eq_segment] using hy

/-- On a nonhorizontal edge, a relative-interior point has second coordinate
different from both endpoint heights. -/
lemma openSegment_second_ne_endpoints {n : ℕ} (F : Polygon E n)
    (i : Fin n) (x : E)
    (hx : x ∈ openSegment ℝ (F i) (F (finRotate n i)))
    (hne : (F i) 1 ≠ (F (finRotate n i)) 1) :
    (coords (F i)).2 ≠ (coords x).2 ∧
      (coords (F (finRotate n i))).2 ≠ (coords x).2 := by
  rw [openSegment_eq_image_lineMap] at hx
  rcases hx with ⟨t, ht, rfl⟩
  have hy :
      (AffineMap.lineMap (F i) (F (finRotate n i)) t) 1 =
        (F i) 1 + t * ((F (finRotate n i)) 1 - (F i) 1) := by
    simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    ring
  simp only [coords_snd]
  constructor
  · intro h
    rw [hy] at h
    apply hne
    nlinarith [ht.1]
  · intro h
    rw [hy] at h
    apply hne
    nlinarith [ht.2]

lemma openSegment_second_between {n : ℕ} (F : Polygon E n)
    (i : Fin n) (x : E)
    (hx : x ∈ openSegment ℝ (F i) (F (finRotate n i)))
    (hne : (F i) 1 ≠ (F (finRotate n i)) 1) :
    min ((F i) 1) ((F (finRotate n i)) 1) < (coords x).2 ∧
      (coords x).2 <
        max ((F i) 1) ((F (finRotate n i)) 1) := by
  rw [openSegment_eq_image_lineMap] at hx
  rcases hx with ⟨t, ht, rfl⟩
  have hy :
      (coords (AffineMap.lineMap (F i) (F (finRotate n i)) t)).2 =
        (F i) 1 + t * ((F (finRotate n i)) 1 - (F i) 1) := by
    simp [coords, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    ring
  rw [hy]
  rcases lt_or_gt_of_ne hne with hab | hba
  · rw [min_eq_left hab.le, max_eq_right hab.le]
    constructor <;> nlinarith [ht.1, ht.2]
  · rw [min_eq_right hba.le, max_eq_left hba.le]
    constructor <;> nlinarith [ht.1, ht.2]

/-- Pair cross for a selected cycle edge is exactly the production
determinant based at that edge's initial vertex. -/
lemma cycle_cross_finToCycle_eq_det2 {m : ℕ}
    (F : Polygon E (m + 3)) (i : Fin (m + 3)) (p : ℝ × ℝ) :
    cross
        ((ofPolygon F).vert (finToCycle F i + 1) -
          (ofPolygon F).vert (finToCycle F i))
        (p - (ofPolygon F).vert (finToCycle F i)) =
      PlanarArea.det2 (edgeVec F i) (ofCoords p - F i) := by
  rw [ofPolygon_vert_finToCycle, ofPolygon_vert_finToCycle_add_one,
    ← coords_sub, ← coords_ofCoords p, ← coords_sub]
  exact pairCross_eq_det2 (edgeVec F i) (ofCoords p - F i)

/-- Moving the determinant base point from an interior edge point to the
initial endpoint does not change its value. -/
lemma det_edgeVec_sub_openPoint_eq {n : ℕ} (F : Polygon E n)
    (i : Fin n) (x y : E)
    (hx : x ∈ openSegment ℝ (F i) (F (finRotate n i))) :
    PlanarArea.det2 (edgeVec F i) (y - x) =
      PlanarArea.det2 (edgeVec F i) (y - F i) := by
  rw [openSegment_eq_image_lineMap] at hx
  rcases hx with ⟨t, _, rfl⟩
  simp only [edgeVec, PlanarArea.det2, AffineMap.lineMap_apply,
    vadd_eq_add, vsub_eq_sub, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

lemma cross_eq_zero_of_mem_segment (a b q : ℝ × ℝ)
    (hq : q ∈ segment ℝ a b) :
    cross (b - a) (q - a) = 0 := by
  rw [segment_eq_image] at hq
  rcases hq with ⟨t, _, rfl⟩
  unfold cross
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- An isolated edge is the only boundary edge visible in a sufficiently
small ball. -/
lemma boundary_locally_only_edge (P : RealCycle) (q₀ : ℝ × ℝ)
    (e : ZMod P.n)
    (hoff : ∀ j, j ≠ e → q₀ ∉ P.edgeSeg j) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q ∈ Metric.ball q₀ ρ,
      q ∈ P.boundary → q ∈ P.edgeSeg e := by
  classical
  have hpe : ∀ j ∈ (Finset.univ.erase e : Finset (ZMod P.n)),
      ∀ᶠ q in nhds q₀, q ∉ P.edgeSeg j := by
    intro j hj
    have hc : IsClosed (P.edgeSeg j) := by
      unfold RealCycle.edgeSeg
      rw [segment_eq_image]
      exact (isCompact_Icc.image (by fun_prop)).isClosed
    have hq₀ : q₀ ∈ (P.edgeSeg j)ᶜ :=
      hoff j (Finset.ne_of_mem_erase hj)
    change (P.edgeSeg j)ᶜ ∈ nhds q₀
    exact hc.isOpen_compl.mem_nhds hq₀
  have hev : ∀ᶠ q in nhds q₀,
      ∀ j ∈ (Finset.univ.erase e : Finset (ZMod P.n)),
        q ∉ P.edgeSeg j :=
    (Finset.eventually_all
      (I := (Finset.univ.erase e : Finset (ZMod P.n)))).mpr hpe
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ρ, hρ, hball⟩ := hev
  refine ⟨ρ, hρ, ?_⟩
  intro q hq hboundary
  rcases Set.mem_iUnion.mp hboundary with ⟨j, hj⟩
  by_cases hje : j = e
  · simpa only [hje] using hj
  · exact absurd hj
      (hball hq j (Finset.mem_erase.mpr ⟨hje, Finset.mem_univ j⟩))

private lemma pair_openSegment_snd_ne_endpoints (a b q : ℝ × ℝ)
    (hq : q ∈ openSegment ℝ a b) (hne : a.2 ≠ b.2) :
    a.2 ≠ q.2 ∧ b.2 ≠ q.2 := by
  rw [openSegment_eq_image_lineMap] at hq
  rcases hq with ⟨t, ht, rfl⟩
  have hy :
      (AffineMap.lineMap a b t).2 = a.2 + t * (b.2 - a.2) := by
    simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    ring
  constructor
  · intro h
    rw [hy] at h
    apply hne
    nlinarith [ht.1]
  · intro h
    rw [hy] at h
    apply hne
    nlinarith [ht.2]

private lemma pair_openSegment_snd_between (a b q : ℝ × ℝ)
    (hq : q ∈ openSegment ℝ a b) (hne : a.2 ≠ b.2) :
    min a.2 b.2 < q.2 ∧ q.2 < max a.2 b.2 := by
  rw [openSegment_eq_image_lineMap] at hq
  rcases hq with ⟨t, ht, rfl⟩
  have hy :
      (AffineMap.lineMap a b t).2 = a.2 + t * (b.2 - a.2) := by
    simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    ring
  rw [hy]
  rcases lt_or_gt_of_ne hne with hab | hba
  · rw [min_eq_left hab.le, max_eq_right hab.le]
    constructor <;> nlinarith [ht.1, ht.2]
  · rw [min_eq_right hba.le, max_eq_left hba.le]
    constructor <;> nlinarith [ht.1, ht.2]

private lemma cross_sub_openPoint_eq (a b q p : ℝ × ℝ)
    (hq : q ∈ openSegment ℝ a b) :
    cross (b - a) (p - q) = cross (b - a) (p - a) := by
  rw [openSegment_eq_image_lineMap] at hq
  rcases hq with ⟨t, _, rfl⟩
  unfold cross
  simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Generic isolated-open-edge wrapper.  It removes the height-slab and
boundary-side bookkeeping from `winding_jump_one_near_isolated`: every close
strict-left/strict-right pair (with cross product based at the chosen open
edge point) is off the boundary and has winding difference one. -/
theorem winding_jump_near_openEdge (P : RealCycle) (e : ZMod P.n)
    (q₀ : ℝ × ℝ)
    (hq₀ : q₀ ∈ openSegment ℝ (P.vert e) (P.vert (e + 1)))
    (hoff : ∀ j, j ≠ e → q₀ ∉ P.edgeSeg j)
    (hne : (P.vert e).2 ≠ (P.vert (e + 1)).2) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ pL ∈ Metric.ball q₀ ρ,
        ∀ pR ∈ Metric.ball q₀ ρ,
          0 < cross (P.vert (e + 1) - P.vert e) (pL - q₀) →
          cross (P.vert (e + 1) - P.vert e) (pR - q₀) < 0 →
          pL ∉ P.boundary ∧ pR ∉ P.boundary ∧
            P.winding pL - P.winding pR = 1 := by
  have hends := pair_openSegment_snd_ne_endpoints
    (P.vert e) (P.vert (e + 1)) q₀ hq₀ hne
  obtain ⟨ρj, hρj, hjump⟩ :=
    winding_jump_one_near_isolated P q₀ e hoff hends.1 hends.2 hne
  obtain ⟨ρi, hρi, hiso⟩ :=
    boundary_locally_only_edge P q₀ e hoff
  have hbetween := pair_openSegment_snd_between
    (P.vert e) (P.vert (e + 1)) q₀ hq₀ hne
  have hopen : IsOpen
      {p : ℝ × ℝ |
        min (P.vert e).2 (P.vert (e + 1)).2 < p.2 ∧
          p.2 < max (P.vert e).2 (P.vert (e + 1)).2} :=
    isOpen_Ioo.preimage continuous_snd
  have hnhds :
      {p : ℝ × ℝ |
        min (P.vert e).2 (P.vert (e + 1)).2 < p.2 ∧
          p.2 < max (P.vert e).2 (P.vert (e + 1)).2} ∈ nhds q₀ :=
    hopen.mem_nhds hbetween
  obtain ⟨ρh, hρh, hheight⟩ := Metric.mem_nhds_iff.mp hnhds
  let ρ := min ρj (min ρi ρh)
  have hρ : 0 < ρ := by
    simp only [ρ]
    exact lt_min hρj (lt_min hρi hρh)
  refine ⟨ρ, hρ, ?_⟩
  intro pL hpL pR hpR hcrossL₀ hcrossR₀
  have hpLj : pL ∈ Metric.ball q₀ ρj := by
    rw [Metric.mem_ball] at hpL ⊢
    exact hpL.trans_le (by
      simp only [ρ]
      exact min_le_left _ _)
  have hpRj : pR ∈ Metric.ball q₀ ρj := by
    rw [Metric.mem_ball] at hpR ⊢
    exact hpR.trans_le (by
      simp only [ρ]
      exact min_le_left _ _)
  have hpLi : pL ∈ Metric.ball q₀ ρi := by
    rw [Metric.mem_ball] at hpL ⊢
    exact hpL.trans_le (by
      simp only [ρ]
      exact (min_le_right _ _).trans (min_le_left _ _))
  have hpRi : pR ∈ Metric.ball q₀ ρi := by
    rw [Metric.mem_ball] at hpR ⊢
    exact hpR.trans_le (by
      simp only [ρ]
      exact (min_le_right _ _).trans (min_le_left _ _))
  have hpLh : pL ∈ Metric.ball q₀ ρh := by
    rw [Metric.mem_ball] at hpL ⊢
    exact hpL.trans_le (by
      simp only [ρ]
      exact (min_le_right _ _).trans (min_le_right _ _))
  have hpRh : pR ∈ Metric.ball q₀ ρh := by
    rw [Metric.mem_ball] at hpR ⊢
    exact hpR.trans_le (by
      simp only [ρ]
      exact (min_le_right _ _).trans (min_le_right _ _))
  have hheightL := hheight hpLh
  have hheightR := hheight hpRh
  have hcrossL :
      0 < cross (P.vert (e + 1) - P.vert e) (pL - P.vert e) := by
    rw [← cross_sub_openPoint_eq (P.vert e) (P.vert (e + 1)) q₀ pL hq₀]
    exact hcrossL₀
  have hcrossR :
      cross (P.vert (e + 1) - P.vert e) (pR - P.vert e) < 0 := by
    rw [← cross_sub_openPoint_eq (P.vert e) (P.vert (e + 1)) q₀ pR hq₀]
    exact hcrossR₀
  have hwind := hjump pL hpLj pR hpRj
    hheightL.1 hheightL.2 hheightR.1 hheightR.2 hcrossL hcrossR
  have hpLoff : pL ∉ P.boundary := by
    intro hb
    have hseg := hiso pL hpLi hb
    exact (ne_of_gt hcrossL) (cross_eq_zero_of_mem_segment _ _ _ hseg)
  have hpRoff : pR ∉ P.boundary := by
    intro hb
    have hseg := hiso pR hpRi hb
    exact (ne_of_lt hcrossR) (cross_eq_zero_of_mem_segment _ _ _ hseg)
  exact ⟨hpLoff, hpRoff, hwind⟩

/-- The two sides of an isolated nonhorizontal open edge contain explicit
off-boundary probes at every requested scale, and their winding values differ
by one. -/
theorem exists_winding_jump_pair_near_openEdge (P : RealCycle)
    (e : ZMod P.n) (q₀ : ℝ × ℝ)
    (hq₀ : q₀ ∈ openSegment ℝ (P.vert e) (P.vert (e + 1)))
    (hoff : ∀ j, j ≠ e → q₀ ∉ P.edgeSeg j)
    (hne : (P.vert e).2 ≠ (P.vert (e + 1)).2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ pL ∈ Metric.ball q₀ ε, ∃ pR ∈ Metric.ball q₀ ε,
      0 < cross (P.vert (e + 1) - P.vert e) (pL - q₀) ∧
        cross (P.vert (e + 1) - P.vert e) (pR - q₀) < 0 ∧
        pL ∉ P.boundary ∧ pR ∉ P.boundary ∧
          P.winding pL - P.winding pR = 1 := by
  obtain ⟨ρ, hρ, hjump⟩ :=
    winding_jump_near_openEdge P e q₀ hq₀ hoff hne
  let d := P.vert (e + 1) - P.vert e
  let ν : ℝ × ℝ := (-d.2, 0)
  let pL : ℝ → ℝ × ℝ := fun t => q₀ + t • ν
  let pR : ℝ → ℝ × ℝ := fun t => q₀ - t • ν
  have hpL0 : pL 0 = q₀ := by simp [pL]
  have hpR0 : pR 0 = q₀ := by simp [pR]
  have hcontL : Continuous pL := by
    dsimp only [pL]
    fun_prop
  have hcontR : Continuous pR := by
    dsimp only [pR]
    fun_prop
  have hlimL : Filter.Tendsto pL (nhds 0) (nhds q₀) := by
    have hca : ContinuousAt pL 0 := hcontL.continuousAt
    rw [← hpL0]
    exact hca
  have hlimR : Filter.Tendsto pR (nhds 0) (nhds q₀) := by
    have hca : ContinuousAt pR 0 := hcontR.continuousAt
    rw [← hpR0]
    exact hca
  have hρL : ∀ᶠ t in nhds (0 : ℝ), pL t ∈ Metric.ball q₀ ρ :=
    hlimL (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
  have hρR : ∀ᶠ t in nhds (0 : ℝ), pR t ∈ Metric.ball q₀ ρ :=
    hlimR (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
  have hεL : ∀ᶠ t in nhds (0 : ℝ), pL t ∈ Metric.ball q₀ ε :=
    hlimL (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  have hεR : ∀ᶠ t in nhds (0 : ℝ), pR t ∈ Metric.ball q₀ ε :=
    hlimR (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  have hev : ∀ᶠ t in nhds (0 : ℝ),
      (pL t ∈ Metric.ball q₀ ρ ∧ pR t ∈ Metric.ball q₀ ρ) ∧
        (pL t ∈ Metric.ball q₀ ε ∧ pR t ∈ Metric.ball q₀ ε) :=
    (hρL.and hρR).and (hεL.and hεR)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη, hball⟩ := hev
  let t := η / 2
  have ht : 0 < t := by
    dsimp only [t]
    linarith
  have htball : t ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [sub_zero, abs_of_pos ht]
    dsimp only [t]
    linarith
  have hall := hball htball
  have hd2 : d.2 ≠ 0 := by
    dsimp only [d]
    exact sub_ne_zero.mpr hne.symm
  have hd2sq : 0 < d.2 * d.2 := mul_self_pos.mpr hd2
  have hcrossL : 0 < cross d (pL t - q₀) := by
    simp only [pL, ν, cross, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    nlinarith
  have hcrossR : cross d (pR t - q₀) < 0 := by
    simp only [pR, ν, cross, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    nlinarith
  have hj := hjump (pL t) hall.1.1 (pR t) hall.1.2
    (by simpa only [d] using hcrossL)
    (by simpa only [d] using hcrossR)
  exact ⟨pL t, hall.2.1, pR t, hall.2.2,
    by simpa only [d] using hcrossL,
    by simpa only [d] using hcrossR, hj.1, hj.2.1, hj.2.2⟩

/-- Concrete production-edge wrapper. For a structurally simple polygon and
a nonhorizontal edge, every sufficiently close positive-determinant /
negative-determinant pair is off the literal pair-coordinate boundary and has
winding difference exactly one. -/
theorem winding_jump_near_project_openEdge {m : ℕ}
    (F : Polygon E (m + 3)) (hS : IsUnorientedSimpleCycle F)
    (i : Fin (m + 3)) (x : E)
    (hx : x ∈ openSegment ℝ (F i) (F (finRotate (m + 3) i)))
    (hne : (F i) 1 ≠ (F (finRotate (m + 3) i)) 1) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ pL ∈ Metric.ball (coords x) ρ,
        ∀ pR ∈ Metric.ball (coords x) ρ,
          0 < PlanarArea.det2 (edgeVec F i) (ofCoords pL - x) →
          PlanarArea.det2 (edgeVec F i) (ofCoords pR - x) < 0 →
          pL ∉ (ofPolygon F).boundary ∧
            pR ∉ (ofPolygon F).boundary ∧
            (ofPolygon F).winding pL -
              (ofPolygon F).winding pR = 1 := by
  let e : ZMod (ofPolygon F).n := finToCycle F i
  have hoff : ∀ j, j ≠ e →
      coords x ∉ (ofPolygon F).edgeSeg j := by
    intro j hj
    exact coords_openEdge_not_mem_other_cycle_edge F hS i x hx j hj
  have hends := openSegment_second_ne_endpoints F i x hx hne
  have h1e : ((ofPolygon F).vert e).2 ≠ (coords x).2 := by
    simpa only [e, ofPolygon_vert_finToCycle] using hends.1
  have h2e :
      ((ofPolygon F).vert (e + 1)).2 ≠ (coords x).2 := by
    simpa only [e, ofPolygon_vert_finToCycle_add_one] using hends.2
  have hneCycle :
      ((ofPolygon F).vert e).2 ≠
        ((ofPolygon F).vert (e + 1)).2 := by
    simpa only [e, ofPolygon_vert_finToCycle,
      ofPolygon_vert_finToCycle_add_one, coords_snd] using hne
  obtain ⟨ρj, hρj, hjump⟩ :=
    winding_jump_one_near_isolated (ofPolygon F) (coords x) e
      hoff h1e h2e hneCycle
  obtain ⟨ρi, hρi, hiso⟩ :=
    boundary_locally_only_edge (ofPolygon F) (coords x) e hoff
  have hbetween := openSegment_second_between F i x hx hne
  have hopen : IsOpen
      {p : ℝ × ℝ |
        min ((F i) 1) ((F (finRotate (m + 3) i)) 1) < p.2 ∧
          p.2 < max ((F i) 1) ((F (finRotate (m + 3) i)) 1)} :=
    isOpen_Ioo.preimage continuous_snd
  have hnhds :
      {p : ℝ × ℝ |
        min ((F i) 1) ((F (finRotate (m + 3) i)) 1) < p.2 ∧
          p.2 < max ((F i) 1) ((F (finRotate (m + 3) i)) 1)}
        ∈ nhds (coords x) :=
    hopen.mem_nhds hbetween
  obtain ⟨ρh, hρh, hheight⟩ := Metric.mem_nhds_iff.mp hnhds
  let ρ := min ρj (min ρi ρh)
  have hρ : 0 < ρ := by
    simp only [ρ]
    exact lt_min hρj (lt_min hρi hρh)
  refine ⟨ρ, hρ, ?_⟩
  intro pL hpL pR hpR hdetL hdetR
  have hpLj : pL ∈ Metric.ball (coords x) ρj := by
    rw [Metric.mem_ball] at hpL ⊢
    exact hpL.trans_le (by
      simp only [ρ]
      exact min_le_left _ _)
  have hpRj : pR ∈ Metric.ball (coords x) ρj := by
    rw [Metric.mem_ball] at hpR ⊢
    exact hpR.trans_le (by
      simp only [ρ]
      exact min_le_left _ _)
  have hpLi : pL ∈ Metric.ball (coords x) ρi := by
    rw [Metric.mem_ball] at hpL ⊢
    exact hpL.trans_le (by
      simp only [ρ]
      exact (min_le_right _ _).trans (min_le_left _ _))
  have hpRi : pR ∈ Metric.ball (coords x) ρi := by
    rw [Metric.mem_ball] at hpR ⊢
    exact hpR.trans_le (by
      simp only [ρ]
      exact (min_le_right _ _).trans (min_le_left _ _))
  have hpLh : pL ∈ Metric.ball (coords x) ρh := by
    rw [Metric.mem_ball] at hpL ⊢
    exact hpL.trans_le (by
      simp only [ρ]
      exact (min_le_right _ _).trans (min_le_right _ _))
  have hpRh : pR ∈ Metric.ball (coords x) ρh := by
    rw [Metric.mem_ball] at hpR ⊢
    exact hpR.trans_le (by
      simp only [ρ]
      exact (min_le_right _ _).trans (min_le_right _ _))
  have hheightL := hheight hpLh
  have hheightR := hheight hpRh
  have hLlo :
      min ((ofPolygon F).vert e).2
          ((ofPolygon F).vert (e + 1)).2 < pL.2 := by
    simpa only [e, ofPolygon_vert_finToCycle,
      ofPolygon_vert_finToCycle_add_one, coords_snd] using hheightL.1
  have hLhi :
      pL.2 < max ((ofPolygon F).vert e).2
          ((ofPolygon F).vert (e + 1)).2 := by
    simpa only [e, ofPolygon_vert_finToCycle,
      ofPolygon_vert_finToCycle_add_one, coords_snd] using hheightL.2
  have hRlo :
      min ((ofPolygon F).vert e).2
          ((ofPolygon F).vert (e + 1)).2 < pR.2 := by
    simpa only [e, ofPolygon_vert_finToCycle,
      ofPolygon_vert_finToCycle_add_one, coords_snd] using hheightR.1
  have hRhi :
      pR.2 < max ((ofPolygon F).vert e).2
          ((ofPolygon F).vert (e + 1)).2 := by
    simpa only [e, ofPolygon_vert_finToCycle,
      ofPolygon_vert_finToCycle_add_one, coords_snd] using hheightR.2
  have hdetL' :
      0 < PlanarArea.det2 (edgeVec F i) (ofCoords pL - F i) := by
    rw [← det_edgeVec_sub_openPoint_eq F i x (ofCoords pL) hx]
    exact hdetL
  have hdetR' :
      PlanarArea.det2 (edgeVec F i) (ofCoords pR - F i) < 0 := by
    rw [← det_edgeVec_sub_openPoint_eq F i x (ofCoords pR) hx]
    exact hdetR
  have hcrossL :
      0 < cross
        ((ofPolygon F).vert (e + 1) - (ofPolygon F).vert e)
        (pL - (ofPolygon F).vert e) := by
    simpa only [e, cycle_cross_finToCycle_eq_det2] using hdetL'
  have hcrossR :
      cross
        ((ofPolygon F).vert (e + 1) - (ofPolygon F).vert e)
        (pR - (ofPolygon F).vert e) < 0 := by
    simpa only [e, cycle_cross_finToCycle_eq_det2] using hdetR'
  have hwind :=
    hjump pL hpLj pR hpRj hLlo hLhi hRlo hRhi hcrossL hcrossR
  have hpLoff : pL ∉ (ofPolygon F).boundary := by
    intro hb
    have hseg := hiso pL hpLi hb
    exact (ne_of_gt hcrossL) (cross_eq_zero_of_mem_segment _ _ _ hseg)
  have hpRoff : pR ∉ (ofPolygon F).boundary := by
    intro hb
    have hseg := hiso pR hpRi hb
    exact (ne_of_lt hcrossR) (cross_eq_zero_of_mem_segment _ _ _ hseg)
  exact ⟨hpLoff, hpRoff, hwind⟩

#print axioms openEdge_not_mem_other_edge
#print axioms coords_openEdge_not_mem_other_cycle_edge
#print axioms winding_jump_near_openEdge
#print axioms exists_winding_jump_pair_near_openEdge
#print axioms winding_jump_near_project_openEdge

end MathLab.PolygonRearrangement.PolygonWindingEdgeIsolationScratch
