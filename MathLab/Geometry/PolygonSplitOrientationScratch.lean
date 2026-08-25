/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonDiagonalSplitScratch
import MathLab.Geometry.PolygonDirectionalLocalLeftScratch
import MathLab.Geometry.CoordinatePairBridgeScratch

/-!
# Orientation inherited by the two sides of an internal polygon diagonal

This off-aggregate workbench first records exact null-measure and area
additivity statements for the two `PrePolygon`s obtained by cutting along an
internal diagonal.  The orientation portion uses one common generic direction
for the parent and both children, so all Green/winding area comparisons occur
in the same pair-coordinate plane.
-/

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonSplitOrientationScratch

open PolygonEarSelectorGeometryScratch
open PolygonDiagonalSplitScratch
open PolygonDirectionCoordinateScratch
open PolygonDirectionalWindingComponentScratch
open PolygonDirectionalLocalLeftScratch
open PolygonWindingOrientationScratch
open PolygonWindingOrientationScratch.RealCycle
open PolygonWindingComponentSelectionScratch
open PolygonWindingEdgeIsolationScratch
open CoordinatePairBridgeScratch

theorem coords_measurePreserving :
    MeasureTheory.MeasurePreserving coords := by
  have h := (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (PiLp.volume_preserving_ofLp (Fin 2))
  convert h using 1 <;> try rfl

/-! ## Null boundaries and exact area additivity -/

/-- A closed segment in the production Euclidean plane has planar volume
zero. -/
theorem volume_segment_eq_zero (a b : E) :
    volume (segment ℝ a b) = 0 := by
  rw [← convexHull_pair]
  have hset : ({a, b} : Set E) = {a, a, b} := by simp
  rw [hset]
  exact PlanarArea.volume_convexHull_triangle_degenerate a a b (by
    simp [PlanarArea.det2])

/-- The coordinate-pair presentation uses the same Lebesgue normalization,
so its line segments are null as well. -/
theorem volume_pair_segment_eq_zero (p q : ℝ × ℝ) :
    volume (segment ℝ p q) = 0 := by
  let s : Set E := segment ℝ (ofCoords p) (ofCoords q)
  have himage : coords '' s = segment ℝ p q := by
    simpa only [s, coords_ofCoords] using
      image_coords_segment (ofCoords p) (ofCoords q)
  have hmeas : MeasurableSet (coords '' s) := by
    rw [himage, segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed.measurableSet
  have hmap := congrArg (fun μ : MeasureTheory.Measure (ℝ × ℝ) =>
    μ (coords '' s)) coords_measurePreserving.map_eq
  rw [MeasureTheory.Measure.map_apply coords_measurePreserving.measurable hmeas] at hmap
  have hpre : coords ⁻¹' (coords '' s) = s :=
    Set.preimage_image_eq s coordsHomeomorph.injective
  rw [hpre] at hmap
  rw [volume_segment_eq_zero] at hmap
  rw [himage] at hmap
  exact hmap.symm

/-- A `PrePolygon` carrier is a finite union of line segments and hence has
planar volume zero. -/
theorem volume_prePolygon_carrier_eq_zero {m : ℕ}
    (P : Schoenflies.PrePolygon m) : volume P.carrier = 0 := by
  unfold Schoenflies.PrePolygon.carrier
  apply measure_iUnion_null
  intro i
  exact volume_segment_eq_zero _ _

/-- Adding the polygonal boundary does not change the volume of the bounded
Jordan component. -/
theorem volume_closure_inside_eq_inside {m : ℕ}
    (P : Schoenflies.PrePolygon m) :
    volume (closure (Schoenflies.inside P.carrier)) =
      volume (Schoenflies.inside P.carrier) := by
  rw [(Schoenflies.IsRegionOf.inside P.carrier).closure_eq
    P.isSeparating_carrier]
  rw [MeasureTheory.measure_union₀
    P.isClosed_carrier.measurableSet.nullMeasurableSet
    (MeasureTheory.AEDisjoint.of_null_right
      (volume_prePolygon_carrier_eq_zero P)),
    volume_prePolygon_carrier_eq_zero, add_zero]

/-- At the level of closed bounded sides, the two diagonal children have
additive planar volume. -/
theorem volume_closure_inside_split_add {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier) :
    volume (closure (Schoenflies.inside P.carrier)) =
      volume (closure (Schoenflies.inside
        (splitPrePolygon P hdiag).carrier)) +
      volume (closure (Schoenflies.inside
        (splitPrePolygon P (isDiagonal_symm hdiag)).carrier)) := by
  let A := closure (Schoenflies.inside (splitPrePolygon P hdiag).carrier)
  let B := closure (Schoenflies.inside
    (splitPrePolygon P (isDiagonal_symm hdiag)).carrier)
  have hInter : A ∩ B = segment ℝ (P.vertex i) (P.vertex j) := by
    simpa only [A, B] using
      child_closures_inter_eq_diagonal P hdiag hinside
  have hnull : volume (A ∩ B) = 0 := by
    rw [hInter]
    exact volume_segment_eq_zero _ _
  have hAED : MeasureTheory.AEDisjoint volume A B := hnull
  rw [closure_inside_eq_union_child_closures P hdiag hinside]
  exact MeasureTheory.measure_union₀
    isClosed_closure.measurableSet.nullMeasurableSet hAED

/-- Exact area additivity for the open bounded Jordan components of the two
diagonal children. -/
theorem volume_inside_split_add {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier) :
    volume (Schoenflies.inside P.carrier) =
      volume (Schoenflies.inside (splitPrePolygon P hdiag).carrier) +
      volume (Schoenflies.inside
        (splitPrePolygon P (isDiagonal_symm hdiag)).carrier) := by
  rw [← volume_closure_inside_eq_inside P,
    ← volume_closure_inside_eq_inside (splitPrePolygon P hdiag),
    ← volume_closure_inside_eq_inside
      (splitPrePolygon P (isDiagonal_symm hdiag))]
  exact volume_closure_inside_split_add P hdiag hinside

/-! ## The same split in one common direction-adapted frame -/

/-- A homeomorphic direction frame commutes with closing the bounded Jordan
component. -/
theorem image_closure_inside_eq_closure_directionInside {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (hu : Schoenflies.Plane.IsDirection u) :
    directionCoords u '' closure (Schoenflies.inside P.carrier) =
      closure (directionInside u P.carrier) := by
  unfold directionInside
  change (directionHomeomorph u hu : E → ℝ × ℝ) ''
      closure (Schoenflies.inside P.carrier) =
    closure ((directionHomeomorph u hu : E → ℝ × ℝ) ''
      Schoenflies.inside P.carrier)
  exact (directionHomeomorph u hu).image_closure
    (Schoenflies.inside P.carrier)

/-- The two child closures still cover the parent closure after applying one
common direction frame. -/
theorem closure_directionInside_eq_union_child_closures {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier)
    (u : E) (hu : Schoenflies.Plane.IsDirection u) :
    closure (directionInside u P.carrier) =
      closure (directionInside u (splitPrePolygon P hdiag).carrier) ∪
        closure (directionInside u
          (splitPrePolygon P (isDiagonal_symm hdiag)).carrier) := by
  have h := congrArg (fun s : Set E => directionCoords u '' s)
    (closure_inside_eq_union_child_closures P hdiag hinside)
  rw [Set.image_union,
    image_closure_inside_eq_closure_directionInside P u hu,
    image_closure_inside_eq_closure_directionInside
      (splitPrePolygon P hdiag) u hu,
    image_closure_inside_eq_closure_directionInside
      (splitPrePolygon P (isDiagonal_symm hdiag)) u hu] at h
  exact h

/-- In a common direction frame the child closures intersect in the image
of the diagonal, namely the corresponding pair-coordinate segment. -/
theorem child_directionInside_closures_inter_eq_diagonal {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier)
    (u : E) (hu : Schoenflies.Plane.IsDirection u) :
    closure (directionInside u (splitPrePolygon P hdiag).carrier) ∩
        closure (directionInside u
          (splitPrePolygon P (isDiagonal_symm hdiag)).carrier) =
      segment ℝ (directionCoords u (P.vertex i))
        (directionCoords u (P.vertex j)) := by
  have h := congrArg (fun s : Set E => directionCoords u '' s)
    (child_closures_inter_eq_diagonal P hdiag hinside)
  have hinj : Function.Injective (directionCoords u) :=
    (directionHomeomorph u hu).injective
  rw [Set.image_inter hinj,
    image_closure_inside_eq_closure_directionInside
      (splitPrePolygon P hdiag) u hu,
    image_closure_inside_eq_closure_directionInside
      (splitPrePolygon P (isDiagonal_symm hdiag)) u hu,
    image_directionCoords_segment u hu] at h
  exact h

/-- The image of a polygonal carrier in any direction frame is null. -/
theorem volume_directionCarrier_eq_zero {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (hu : Schoenflies.Plane.IsDirection u) :
    volume (directionCoords u '' P.carrier) = 0 := by
  rw [← ofPrePolygonDirection_boundary_eq_image P u hu]
  exact boundary_volume_eq_zero (ofPrePolygonDirection P u)

/-- Closing a directional bounded component adds only its null polygonal
boundary. -/
theorem volume_closure_directionInside_eq_directionInside {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (hu : Schoenflies.Plane.IsDirection u) :
    volume (closure (directionInside u P.carrier)) =
      volume (directionInside u P.carrier) := by
  have hset : closure (directionInside u P.carrier) =
      directionInside u P.carrier ∪ directionCoords u '' P.carrier := by
    rw [← image_closure_inside_eq_closure_directionInside P u hu,
      (Schoenflies.IsRegionOf.inside P.carrier).closure_eq
        P.isSeparating_carrier,
      Set.image_union, directionInside]
  have hclosed : IsClosed (directionCoords u '' P.carrier) :=
    (directionHomeomorph u hu).isClosedMap P.carrier P.isClosed_carrier
  rw [hset, MeasureTheory.measure_union₀
    hclosed.measurableSet.nullMeasurableSet
    (MeasureTheory.AEDisjoint.of_null_right
      (volume_directionCarrier_eq_zero P u hu)),
    (volume_directionCarrier_eq_zero P u hu), add_zero]

/-- Exact pair-coordinate area additivity for the open child components,
with parent and children all read in the same frame. -/
theorem volume_directionInside_split_add {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier)
    (u : E) (hu : Schoenflies.Plane.IsDirection u) :
    volume (directionInside u P.carrier) =
      volume (directionInside u (splitPrePolygon P hdiag).carrier) +
        volume (directionInside u
          (splitPrePolygon P (isDiagonal_symm hdiag)).carrier) := by
  let A := closure (directionInside u (splitPrePolygon P hdiag).carrier)
  let B := closure (directionInside u
    (splitPrePolygon P (isDiagonal_symm hdiag)).carrier)
  have hInter : A ∩ B =
      segment ℝ (directionCoords u (P.vertex i))
        (directionCoords u (P.vertex j)) := by
    simpa only [A, B] using
      child_directionInside_closures_inter_eq_diagonal
        P hdiag hinside u hu
  have hnull : volume (A ∩ B) = 0 := by
    rw [hInter]
    exact volume_pair_segment_eq_zero _ _
  have hAED : MeasureTheory.AEDisjoint volume A B := hnull
  have hclosedAdd :
      volume (closure (directionInside u P.carrier)) =
        volume A + volume B := by
    rw [closure_directionInside_eq_union_child_closures
      P hdiag hinside u hu]
    exact MeasureTheory.measure_union₀
      isClosed_closure.measurableSet.nullMeasurableSet hAED
  rw [volume_closure_directionInside_eq_directionInside P u hu,
    volume_closure_directionInside_eq_directionInside
      (splitPrePolygon P hdiag) u hu,
    volume_closure_directionInside_eq_directionInside
      (splitPrePolygon P (isDiagonal_symm hdiag)) u hu] at hclosedAdd
  exact hclosedAdd

/-! ## Orientation-free absolute shoelace formula -/

/-- A signed unit jump across an edge forces the single winding value on the
bounded component to be `1` or `-1`, without presupposing an orientation. -/
theorem componentWinding_eq_one_or_neg_one_of_jump (P : RealCycle)
    {insideSet outsideSet : Set (ℝ × ℝ)}
    (hData : WindingComponentData P insideSet outsideSet) {k : ℤ}
    (hkin : ∀ q ∈ insideSet, P.winding q = k)
    (hkout : ∀ q ∈ outsideSet, P.winding q = 0)
    {pL pR : ℝ × ℝ} (hpL : pL ∉ P.boundary)
    (hpR : pR ∉ P.boundary)
    (hjump : P.winding pL - P.winding pR = 1) :
    k = 1 ∨ k = -1 := by
  have hcover (p : ℝ × ℝ) (hp : p ∉ P.boundary) :
      p ∈ insideSet ∪ outsideSet := by
    rw [hData.union_eq]
    exact hp
  rcases hcover pL hpL with hpLin | hpLout
  · rcases hcover pR hpR with hpRin | hpRout
    · rw [hkin pL hpLin, hkin pR hpRin] at hjump
      omega
    · rw [hkin pL hpLin, hkout pR hpRout] at hjump
      exact Or.inl (by omega)
  · rcases hcover pR hpR with hpRin | hpRout
    · rw [hkout pL hpLout, hkin pR hpRin] at hjump
      exact Or.inr (by omega)
    · rw [hkout pL hpLout, hkout pR hpRout] at hjump
      omega

/-- For a simple pre-polygon, unsigned shoelace area is exactly the volume
of its bounded component in any adapted nonhorizontal direction frame. -/
theorem abs_prePolygonShoelace_eq_directionInside_volume {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (hu : Schoenflies.Plane.IsDirection u)
    (hne : ∀ i : ZMod (m + 3),
      (directionCoords u (P.vertex i)).2 ≠
        (directionCoords u (P.vertex (i + 1))).2) :
    |prePolygonShoelace P| = volume.real (directionInside u P.carrier) := by
  have hData : WindingComponentData (ofPrePolygonDirection P u)
      (directionInside u P.carrier) (directionOutside u P.carrier) :=
    ofPrePolygonDirection_componentData P u hu
  obtain ⟨k, hkin, hkout, hfactor⟩ :=
    shoelace_eq_insideWinding_mul_volume_of_componentData
      (ofPrePolygonDirection P u) hData
  let e : ZMod (m + 3) := 0
  let x : E := midpoint ℝ (P.vertex e) (P.vertex (e + 1))
  have hx : x ∈ openSegment ℝ (P.vertex e) (P.vertex (e + 1)) := by
    exact midpoint_mem_openSegment _ _
  have hqx : directionCoords u x ∈
      openSegment ℝ ((ofPrePolygonDirection P u).vert e)
        ((ofPrePolygonDirection P u).vert
          (e + 1 : ZMod (m + 3))) := by
    simpa only [ofPrePolygonDirection_vert] using
      directionCoords_mem_cycle_openEdge P u hu e x hx
  have hoff : ∀ j, j ≠ e →
      directionCoords u x ∉ (ofPrePolygonDirection P u).edgeSeg j := by
    intro j hje
    exact directionCoords_openEdge_not_mem_other_cycle_edge
      P u hu e x hx j hje
  have hneQ :
      ((ofPrePolygonDirection P u).vert e).2 ≠
        ((ofPrePolygonDirection P u).vert
          (e + 1 : ZMod (m + 3))).2 := by
    simpa only [ofPrePolygonDirection_vert] using hne e
  obtain ⟨pL, _hpLball, pR, _hpRball, _hcrossL, _hcrossR,
      hpLoff, hpRoff, hjump⟩ :=
    exists_winding_jump_pair_near_openEdge
      (ofPrePolygonDirection P u) e (directionCoords u x)
      hqx hoff hneQ
      1 (by norm_num)
  have hk := componentWinding_eq_one_or_neg_one_of_jump
    (ofPrePolygonDirection P u) hData hkin hkout hpLoff hpRoff hjump
  rw [ofPrePolygonDirection_shoelace P u hu] at hfactor
  rcases hk with hk | hk
  · subst k
    norm_num at hfactor
    rw [hfactor, abs_of_nonneg (by positivity)]
  · rw [hk] at hfactor
    norm_num at hfactor
    rw [hfactor, abs_neg, abs_of_nonneg (by positivity)]

/-- The shoelace of a simple pre-polygon cannot vanish.  The direction
hypothesis is exactly the finite generic-position input used by the winding
jump calculation. -/
theorem prePolygonShoelace_ne_zero_of_direction {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (hu : Schoenflies.Plane.IsDirection u)
    (hne : ∀ i : ZMod (m + 3),
      (directionCoords u (P.vertex i)).2 ≠
        (directionCoords u (P.vertex (i + 1))).2) :
    prePolygonShoelace P ≠ 0 := by
  have habs := abs_prePolygonShoelace_eq_directionInside_volume P u hu hne
  have hvol : 0 < volume.real (directionInside u P.carrier) := by
    exact ENNReal.toReal_pos
      ((isOpen_directionInside hu P.isSeparating_carrier).measure_pos volume
        (isConnected_directionInside hu P.isSeparating_carrier).nonempty).ne'
      (isBounded_directionInside hu P.isSeparating_carrier).measure_lt_top.ne
  intro hzero
  rw [hzero, abs_zero] at habs
  linarith

/-! ## Shoelace additivity across the diagonal -/

private theorem sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M]
    (N : ℕ) [NeZero N] (G : ZMod N → M) :
    (∑ k : ZMod N, G k) = ∑ c ∈ Finset.range N, G (c : ZMod N) := by
  obtain ⟨p, rfl⟩ : ∃ p, N = p + 1 :=
    ⟨N - 1, by have := NeZero.ne N; omega⟩
  rw [← Fin.sum_univ_eq_sum_range
    (fun c => G (c : ZMod (p + 1))) (p + 1)]
  refine Fintype.sum_congr _ _ ?_
  intro k
  exact congrArg G (ZMod.natCast_rightInverse k).symm

private theorem val_add_val_neg {N : ℕ} [NeZero N]
    (x : ZMod N) (hx : x ≠ 0) : x.val + (-x).val = N := by
  rw [ZMod.neg_val, if_neg hx]
  have hxlt := ZMod.val_lt x
  omega

/-- The determinant numerator of a forward child is the sum over the kept
parent edges plus its closing diagonal term. -/
theorem splitPrePolygon_det_arc {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j) :
    (∑ k : ZMod (splitParameter i j + 3),
      PlanarArea.det2 ((splitPrePolygon P hdiag).vertex k)
        ((splitPrePolygon P hdiag).vertex (k + 1))) =
      (∑ c ∈ Finset.range (j - i).val,
        PlanarArea.det2
          (P.vertex (i + (c : ZMod (m + 3))))
          (P.vertex (i + (c : ZMod (m + 3)) + 1))) +
        PlanarArea.det2 (P.vertex j) (P.vertex i) := by
  have hd₂ := diagonal_span_two_le P hdiag
  have hN : splitParameter i j + 3 = (j - i).val + 1 := by
    simpa only [splitCount] using splitParameter_add_three hd₂
  have hvalc : ∀ c : ℕ, c < (j - i).val + 1 →
      ((c : ZMod (splitParameter i j + 3)).val : ℕ) = c := by
    intro c hc
    rw [ZMod.val_natCast, hN, Nat.mod_eq_of_lt hc]
  have hsucc : ∀ c : ℕ,
      ((c : ZMod (splitParameter i j + 3)) + 1) =
        ((c + 1 : ℕ) : ZMod (splitParameter i j + 3)) := by
    intro c
    push_cast
    ring
  have hconv :
      (∑ k : ZMod (splitParameter i j + 3),
        PlanarArea.det2 ((splitPrePolygon P hdiag).vertex k)
          ((splitPrePolygon P hdiag).vertex (k + 1))) =
        ∑ c ∈ Finset.range ((j - i).val + 1),
          PlanarArea.det2
            ((splitPrePolygon P hdiag).vertex
              (c : ZMod (splitParameter i j + 3)))
            ((splitPrePolygon P hdiag).vertex
              ((c : ZMod (splitParameter i j + 3)) + 1)) := by
    rw [sum_zmod_eq_sum_range (splitParameter i j + 3)]
    apply Finset.sum_congr
    · exact congrArg Finset.range hN
    · intro c _
      rfl
  rw [hconv, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl (fun c hc => ?_)
    rw [Finset.mem_range] at hc
    have e1 :
        (splitPrePolygon P hdiag).vertex
            (c : ZMod (splitParameter i j + 3)) =
          P.vertex (i + (c : ZMod (m + 3))) := by
      rw [splitPrePolygon_vertex, splitVertex, hvalc c (by omega)]
    have hsv :
        ((((c : ZMod (splitParameter i j + 3)) + 1).val : ℕ) :
            ZMod (m + 3)) =
          (c : ZMod (m + 3)) + 1 := by
      rw [hsucc, hvalc (c + 1) (by omega)]
      push_cast
      ring
    have e2 :
        (splitPrePolygon P hdiag).vertex
            ((c : ZMod (splitParameter i j + 3)) + 1) =
          P.vertex (i + (c : ZMod (m + 3)) + 1) := by
      rw [splitPrePolygon_vertex, splitVertex, hsv]
      congr 1
      ring
    rw [e1, e2]
  · have hjv : ((j - i).val : ZMod (m + 3)) = j - i :=
      ZMod.natCast_zmod_val _
    have e1 :
        (splitPrePolygon P hdiag).vertex
            (((j - i).val : ℕ) : ZMod (splitParameter i j + 3)) =
          P.vertex j := by
      rw [splitPrePolygon_vertex, splitVertex,
        hvalc (j - i).val (Nat.lt_succ_self _), hjv]
      congr 1
      ring
    have hz :
        (((j - i).val : ℕ) : ZMod (splitParameter i j + 3)) + 1 = 0 := by
      rw [hsucc]
      rw [← hN]
      exact ZMod.natCast_self (splitParameter i j + 3)
    have e2 :
        (splitPrePolygon P hdiag).vertex
            ((((j - i).val : ℕ) : ZMod (splitParameter i j + 3)) + 1) =
          P.vertex i := by
      rw [hz, splitPrePolygon_vertex, splitVertex, ZMod.val_zero]
      simp
    rw [e1, e2]

/-- The two child shoelaces add to the parent shoelace: every parent edge is
kept once and the two oppositely oriented diagonal terms cancel. -/
theorem splitPrePolygon_shoelace_add {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j) :
    prePolygonShoelace (splitPrePolygon P hdiag) +
        prePolygonShoelace
          (splitPrePolygon P (isDiagonal_symm hdiag)) =
      prePolygonShoelace P := by
  have hji : j ≠ i := Ne.symm hdiag.1
  rw [prePolygonShoelace, prePolygonShoelace, prePolygonShoelace,
    splitPrePolygon_det_arc P hdiag,
    splitPrePolygon_det_arc P (isDiagonal_symm hdiag)]
  have hcancel :
      PlanarArea.det2 (P.vertex j) (P.vertex i) +
        PlanarArea.det2 (P.vertex i) (P.vertex j) = 0 := by
    simp only [PlanarArea.det2]
    ring
  have hjarc :
      (∑ c ∈ Finset.range (i - j).val,
        PlanarArea.det2
          (P.vertex (j + (c : ZMod (m + 3))))
          (P.vertex (j + (c : ZMod (m + 3)) + 1))) =
      ∑ c ∈ Finset.range (i - j).val,
        PlanarArea.det2
          (P.vertex (i + (((j - i).val + c : ℕ) : ZMod (m + 3))))
          (P.vertex
            (i + (((j - i).val + c : ℕ) : ZMod (m + 3)) + 1)) := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have hidx :
        i + (((j - i).val + c : ℕ) : ZMod (m + 3)) =
          j + (c : ZMod (m + 3)) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rw [hidx]
  have hde : (j - i).val + (i - j).val = m + 3 := by
    have hsub : i - j = -(j - i) := by ring
    rw [hsub]
    exact val_add_val_neg (j - i) (sub_ne_zero.mpr hji)
  have hfull :
      (∑ c ∈ Finset.range (j - i).val,
        PlanarArea.det2
          (P.vertex (i + (c : ZMod (m + 3))))
          (P.vertex (i + (c : ZMod (m + 3)) + 1))) +
      (∑ c ∈ Finset.range (i - j).val,
        PlanarArea.det2
          (P.vertex (i + (((j - i).val + c : ℕ) : ZMod (m + 3))))
          (P.vertex
            (i + (((j - i).val + c : ℕ) : ZMod (m + 3)) + 1))) =
      ∑ x : ZMod (m + 3),
        PlanarArea.det2 (P.vertex x) (P.vertex (x + 1)) := by
    rw [← Finset.sum_range_add
      (fun c => PlanarArea.det2
        (P.vertex (i + (c : ZMod (m + 3))))
        (P.vertex (i + (c : ZMod (m + 3)) + 1)))
      (j - i).val (i - j).val, hde]
    rw [← sum_zmod_eq_sum_range (m + 3)
      (fun x => PlanarArea.det2 (P.vertex (i + x))
        (P.vertex (i + x + 1)))]
    rw [← Equiv.sum_comp (Equiv.addLeft i)
      (fun x => PlanarArea.det2 (P.vertex x) (P.vertex (x + 1)))]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only [Equiv.coe_addLeft]
  rw [hjarc]
  rw [show ∀ (a b : ℝ),
      (a + PlanarArea.det2 (P.vertex j) (P.vertex i)) / 2 +
        (b + PlanarArea.det2 (P.vertex i) (P.vertex j)) / 2 =
      (a + b) / 2 from fun a b => by
        rw [← add_div]
        rw [show
          a + PlanarArea.det2 (P.vertex j) (P.vertex i) +
              (b + PlanarArea.det2 (P.vertex i) (P.vertex j)) =
            (a + b) +
              (PlanarArea.det2 (P.vertex j) (P.vertex i) +
                PlanarArea.det2 (P.vertex i) (P.vertex j)) by ring,
          hcancel, add_zero]]
  rw [hfull]

/-! ## Positive orientation inherited by both children -/

/-- A single generic direction can be chosen nonhorizontal for every parent
edge and for every edge of both diagonal children (including the diagonal in
both orientations). -/
theorem exists_common_split_direction {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j) :
    ∃ u : E, Schoenflies.Plane.IsDirection u ∧
      (∀ k : ZMod (m + 3),
        (directionCoords u (P.vertex k)).2 ≠
          (directionCoords u (P.vertex (k + 1))).2) ∧
      (∀ k : ZMod (splitParameter i j + 3),
        (directionCoords u ((splitPrePolygon P hdiag).vertex k)).2 ≠
          (directionCoords u
            ((splitPrePolygon P hdiag).vertex (k + 1))).2) ∧
      (∀ k : ZMod (splitParameter j i + 3),
        (directionCoords u
          ((splitPrePolygon P (isDiagonal_symm hdiag)).vertex k)).2 ≠
        (directionCoords u
          ((splitPrePolygon P (isDiagonal_symm hdiag)).vertex (k + 1))).2) := by
  let L := splitPrePolygon P hdiag
  let R := splitPrePolygon P (isDiagonal_symm hdiag)
  obtain ⟨u, hu, hlev⟩ := Schoenflies.exists_direction_hgt_ne
    (P.pieces ++ L.pieces ++ R.pieces) (by
      intro Q hQ
      rcases List.mem_append.mp hQ with hPL | hR
      · rcases List.mem_append.mp hPL with hP | hL
        · exact P.pieces_nondeg Q hP
        · exact L.pieces_nondeg Q hL
      · exact R.pieces_nondeg Q hR)
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · intro k
    simpa only [directionCoords_snd] using hlev
      (P.vertex k, P.vertex (k + 1)) (by
        apply List.mem_append.mpr
        left
        apply List.mem_append.mpr
        left
        exact P.mem_pieces k)
  · intro k
    simpa only [L, directionCoords_snd] using hlev
      (L.vertex k, L.vertex (k + 1)) (by
        apply List.mem_append.mpr
        left
        apply List.mem_append.mpr
        right
        exact L.mem_pieces k)
  · intro k
    simpa only [R, directionCoords_snd] using hlev
      (R.vertex k, R.vertex (k + 1)) (by
        apply List.mem_append.mpr
        right
        exact R.mem_pieces k)

/-- Cutting a positively oriented pre-polygon along an internal diagonal
lying in its bounded component gives two positively oriented children. -/
theorem splitPrePolygon_shoelace_pos {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier)
    (hArea : 0 < prePolygonShoelace P) :
    0 < prePolygonShoelace (splitPrePolygon P hdiag) ∧
      0 < prePolygonShoelace
        (splitPrePolygon P (isDiagonal_symm hdiag)) := by
  obtain ⟨u, hu, hneP, hneL, hneR⟩ :=
    exists_common_split_direction P hdiag
  let L := splitPrePolygon P hdiag
  let R := splitPrePolygon P (isDiagonal_symm hdiag)
  have hPabs :=
    abs_prePolygonShoelace_eq_directionInside_volume P u hu hneP
  have hLabs :=
    abs_prePolygonShoelace_eq_directionInside_volume L u hu hneL
  have hRabs :=
    abs_prePolygonShoelace_eq_directionInside_volume R u hu hneR
  have hvol := volume_directionInside_split_add P hdiag hinside u hu
  have hLfin : volume (directionInside u L.carrier) ≠ ⊤ :=
    (isBounded_directionInside hu L.isSeparating_carrier).measure_lt_top.ne
  have hRfin : volume (directionInside u R.carrier) ≠ ⊤ :=
    (isBounded_directionInside hu R.isSeparating_carrier).measure_lt_top.ne
  have hvolReal :
      volume.real (directionInside u P.carrier) =
        volume.real (directionInside u L.carrier) +
          volume.real (directionInside u R.carrier) := by
    have h := congrArg ENNReal.toReal hvol
    rw [ENNReal.toReal_add hLfin hRfin] at h
    exact h
  have hPshoe : prePolygonShoelace P =
      |prePolygonShoelace L| + |prePolygonShoelace R| := by
    calc
      prePolygonShoelace P = |prePolygonShoelace P| :=
        (abs_of_pos hArea).symm
      _ = volume.real (directionInside u P.carrier) := hPabs
      _ = volume.real (directionInside u L.carrier) +
          volume.real (directionInside u R.carrier) := hvolReal
      _ = |prePolygonShoelace L| + |prePolygonShoelace R| := by
        rw [hLabs, hRabs]
  have hadd : prePolygonShoelace L + prePolygonShoelace R =
      prePolygonShoelace P := by
    exact splitPrePolygon_shoelace_add P hdiag
  have hLR :
      prePolygonShoelace L + prePolygonShoelace R =
        |prePolygonShoelace L| + |prePolygonShoelace R| := by
    rw [hadd, hPshoe]
  have hLnn : 0 ≤ prePolygonShoelace L := by
    linarith [hLR, le_abs_self (prePolygonShoelace L),
      le_abs_self (prePolygonShoelace R),
      abs_nonneg (prePolygonShoelace L)]
  have hRnn : 0 ≤ prePolygonShoelace R := by
    linarith [hLR, le_abs_self (prePolygonShoelace L),
      le_abs_self (prePolygonShoelace R),
      abs_nonneg (prePolygonShoelace R)]
  have hLne : prePolygonShoelace L ≠ 0 :=
    prePolygonShoelace_ne_zero_of_direction L u hu hneL
  have hRne : prePolygonShoelace R ≠ 0 :=
    prePolygonShoelace_ne_zero_of_direction R u hu hneR
  exact ⟨lt_of_le_of_ne hLnn (Ne.symm hLne),
    lt_of_le_of_ne hRnn (Ne.symm hRne)⟩

/-- The positive child shoelaces immediately give the locally-left bounded
side convention needed by the recursive ear argument. -/
theorem splitPrePolygon_boundaryInsideLocallyLeft {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hdiag : IsDiagonal P i j)
    (hinside : openSegment ℝ (P.vertex i) (P.vertex j) ⊆
      Schoenflies.inside P.carrier)
    (hArea : 0 < prePolygonShoelace P) :
    BoundaryInsideLocallyLeft (splitPrePolygon P hdiag) ∧
      BoundaryInsideLocallyLeft
        (splitPrePolygon P (isDiagonal_symm hdiag)) := by
  obtain ⟨hL, hR⟩ := splitPrePolygon_shoelace_pos
    P hdiag hinside hArea
  exact ⟨boundaryInsideLocallyLeft_of_shoelace_pos _ hL,
    boundaryInsideLocallyLeft_of_shoelace_pos _ hR⟩

#print axioms volume_inside_split_add
#print axioms volume_directionInside_split_add
#print axioms abs_prePolygonShoelace_eq_directionInside_volume
#print axioms splitPrePolygon_shoelace_add
#print axioms exists_common_split_direction
#print axioms splitPrePolygon_shoelace_pos
#print axioms splitPrePolygon_boundaryInsideLocallyLeft

end MathLab.PolygonRearrangement.PolygonSplitOrientationScratch
