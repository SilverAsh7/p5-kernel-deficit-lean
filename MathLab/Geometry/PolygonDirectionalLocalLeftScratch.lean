/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonDirectionalWindingComponentScratch
import MathLab.Geometry.PolygonLocalEdgeGeometryScratch
import MathLab.Geometry.PolygonWindingEdgeIsolationScratch
import MathLab.Geometry.PolygonDiagonalSplitScratch
import MathLab.Geometry.PolygonLocalLeftBridgeScratch

/-!
# Positive shoelace selects the locally-left Jordan side

This module joins the coordinate-free Green/component selector, the signed
local winding jump, and the exact local carrier equation.  The resulting
`PrePolygon` theorem is the local-orientation input used by the diagonal
split development; its production specialization proves the audited forward
orientation statement without a Jordan--Schoenflies orientation axiom.
-/

open Metric Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonDirectionalLocalLeftScratch

open PolygonDirectionCoordinateScratch
open PolygonDirectionalWindingComponentScratch
open PolygonWindingOrientationScratch
open PolygonWindingOrientationScratch.RealCycle
open PolygonWindingComponentSelectionScratch
open PolygonWindingEdgeIsolationScratch
open PolygonLocalEdgeGeometryScratch
open PolygonOrientationTopologyScratch
open PolygonDiagonalSplitScratch
open PolygonJordanBridgeScratch
open PolygonFinZModBridgeScratch

/-- Membership in the transported bounded component reflects membership in
the original bounded component. -/
theorem directionCoords_mem_directionInside_iff (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (C : Set E) (x : E) :
    directionCoords u x ∈ directionInside u C ↔
      x ∈ Schoenflies.inside C := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    have : y = x := (directionHomeomorph u hu).injective hxy
    simpa only [this] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Membership in the transported unbounded component reflects membership in
the original unbounded component. -/
theorem directionCoords_mem_directionOutside_iff (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (C : Set E) (x : E) :
    directionCoords u x ∈ directionOutside u C ↔
      x ∈ Schoenflies.outside C := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    have : y = x := (directionHomeomorph u hu).injective hxy
    simpa only [this] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- An open edge remains an open edge in the direction-adapted real cycle. -/
theorem directionCoords_mem_cycle_openEdge {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (i : ZMod (m + 3)) (x : E)
    (hx : x ∈ openSegment ℝ (P.vertex i) (P.vertex (i + 1))) :
    directionCoords u x ∈
      openSegment ℝ (directionCoords u (P.vertex i))
        (directionCoords u (P.vertex (i + 1))) := by
  rw [← image_directionCoords_openSegment u hu]
  exact ⟨x, hx, rfl⟩

/-- At the image of an open edge point, no other adapted-cycle edge occurs. -/
theorem directionCoords_openEdge_not_mem_other_cycle_edge {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (i : ZMod (m + 3)) (x : E)
    (hx : x ∈ openSegment ℝ (P.vertex i) (P.vertex (i + 1)))
    (j : ZMod (m + 3)) (hji : j ≠ i) :
    directionCoords u x ∉ (ofPrePolygonDirection P u).edgeSeg j := by
  intro hmem
  have himage : directionCoords u x ∈
      directionCoords u '' segment ℝ (P.vertex j) (P.vertex (j + 1)) := by
    rw [image_directionCoords_segment u hu]
    exact hmem
  rcases himage with ⟨y, hy, hxy⟩
  have hyx : y = x := (directionHomeomorph u hu).injective hxy
  subst y
  exact P.notMem_edge_of_mem_openSegment hji hx hy

/-- The adapted boundary reflects membership in the original carrier. -/
theorem directionCoords_mem_cycle_boundary_iff {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (x : E) :
    directionCoords u x ∈ (ofPrePolygonDirection P u).boundary ↔
      x ∈ P.carrier := by
  rw [ofPrePolygonDirection_boundary_eq_image P u hu]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have : y = x := (directionHomeomorph u hu).injective hxy
    simpa only [this] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The adapted frame converts the winding cross product based at an edge
point into the original geometric determinant. -/
theorem directionCoords_edge_cross {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (i : ZMod (m + 3))
    (x y : E) :
    cross
        (directionCoords u (P.vertex (i + 1)) -
          directionCoords u (P.vertex i))
        (directionCoords u y - directionCoords u x) =
      PlanarArea.det2 (P.vertex (i + 1) - P.vertex i) (y - x) := by
  rw [← directionCoords_sub, ← directionCoords_sub]
  exact directionCoords_cross u hu _ _

/-- Positive shoelace globally calibrates the adapted-cycle winding to one on
the bounded component and zero on the unbounded component. -/
theorem directional_winding_labels_of_shoelace_pos {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (hu : Schoenflies.Plane.IsDirection u)
    (hne : ∀ i : ZMod (m + 3),
      (directionCoords u (P.vertex i)).2 ≠
        (directionCoords u (P.vertex (i + 1))).2)
    (hArea : 0 < prePolygonShoelace P) :
    (∀ q ∈ directionInside u P.carrier,
        (ofPrePolygonDirection P u).winding q = 1) ∧
      (∀ q ∈ directionOutside u P.carrier,
        (ofPrePolygonDirection P u).winding q = 0) := by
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
  obtain ⟨pL, hpLball, pR, hpRball, hcrossL, hcrossR,
      hpLoff, hpRoff, hjump⟩ :=
    exists_winding_jump_pair_near_openEdge
      (ofPrePolygonDirection P u) e (directionCoords u x)
      hqx hoff (hne e) 1 (by norm_num)
  apply winding_eq_one_on_inside_of_exists_jump
    (ofPrePolygonDirection P u)
    (ofPrePolygonDirection_componentData P u hu)
  · rw [ofPrePolygonDirection_shoelace P u hu]
    exact hArea
  · exact ⟨pL, pR, hpLoff, hpRoff, hjump⟩

/-- In a fixed positive adapted frame, positive shoelace puts the bounded
Jordan component locally on the strict-left side of every directed edge. -/
theorem boundaryInsideLocallyLeft_of_direction {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E)
    (hu : Schoenflies.Plane.IsDirection u)
    (hL : ∀ Q ∈ P.pieces,
      Schoenflies.hgt u Q.1 ≠ Schoenflies.hgt u Q.2)
    (hArea : 0 < prePolygonShoelace P) :
    BoundaryInsideLocallyLeft P := by
  have hData := ofPrePolygonDirection_componentData P u hu
  have hneDirect : ∀ i : ZMod (m + 3),
      (directionCoords u (P.vertex i)).2 ≠
        (directionCoords u (P.vertex (i + 1))).2 := by
    intro i
    simpa only [directionCoords_snd] using
      hL (P.vertex i, P.vertex (i + 1)) (P.mem_pieces i)
  have hneCycle := ofPrePolygonDirection_snd_ne P u hL
  obtain ⟨hInsideWind, hOutsideWind⟩ :=
    directional_winding_labels_of_shoelace_pos P u hu hneDirect hArea
  intro i x hx
  have hqx : directionCoords u x ∈
      openSegment ℝ ((ofPrePolygonDirection P u).vert i)
        ((ofPrePolygonDirection P u).vert
          (i + 1 : ZMod (m + 3))) := by
    simpa only [ofPrePolygonDirection_vert] using
      directionCoords_mem_cycle_openEdge P u hu i x hx
  have hoff : ∀ j, j ≠ i →
      directionCoords u x ∉ (ofPrePolygonDirection P u).edgeSeg j := by
    intro j hji
    exact directionCoords_openEdge_not_mem_other_cycle_edge
      P u hu i x hx j hji
  obtain ⟨ρ, hρ, hjumpNear⟩ :=
    winding_jump_near_openEdge
      (ofPrePolygonDirection P u) i (directionCoords u x)
      hqx hoff (hneCycle i)
  obtain ⟨pL, hpLball, pR, hpRball, hcrossL, hcrossR,
      hpLoff, hpRoff, hjumpLR⟩ :=
    exists_winding_jump_pair_near_openEdge
      (ofPrePolygonDirection P u) i (directionCoords u x)
      hqx hoff (hneCycle i)
      ρ hρ
  obtain ⟨rLine, hrLine, hCarrier⟩ :=
    exists_ball_mem_carrier_iff_det_eq_zero P i x hx
  have hpreOpen : IsOpen
      ((directionCoords u) ⁻¹' Metric.ball (directionCoords u x) ρ) :=
    Metric.isOpen_ball.preimage (directionHomeomorph u hu).continuous
  have hxpre : x ∈
      (directionCoords u) ⁻¹' Metric.ball (directionCoords u x) ρ :=
    Metric.mem_ball_self hρ
  obtain ⟨rMap, hrMap, hMap⟩ :=
    Metric.isOpen_iff.mp hpreOpen x hxpre
  let ε := min rMap rLine
  have hε : 0 < ε := lt_min hrMap hrLine
  refine ⟨ε, hε, ?_⟩
  intro y hy
  have hyMap : directionCoords u y ∈
      Metric.ball (directionCoords u x) ρ := by
    exact hMap (ball_subset_ball (min_le_left rMap rLine) hy)
  have hyLine : y ∈ Metric.ball x rLine :=
    ball_subset_ball (min_le_right rMap rLine) hy
  have hcrossEq :
      cross
          ((ofPrePolygonDirection P u).vert
              (i + 1 : ZMod (m + 3)) -
            (ofPrePolygonDirection P u).vert i)
          (directionCoords u y - directionCoords u x) =
        PlanarArea.det2 (P.vertex (i + 1) - P.vertex i) (y - x) := by
    simpa only [ofPrePolygonDirection_vert] using
      directionCoords_edge_cross P u hu i x y
  constructor
  · intro hyInside
    have hyMappedInside : directionCoords u y ∈
        directionInside u P.carrier :=
      (directionCoords_mem_directionInside_iff u hu P.carrier y).2 hyInside
    rcases lt_trichotomy
        (PlanarArea.det2 (P.vertex (i + 1) - P.vertex i) (y - x)) 0 with
      hneg | hzero | hpos
    · have hcrossY :
          cross
              ((ofPrePolygonDirection P u).vert
                  (i + 1 : ZMod (m + 3)) -
                (ofPrePolygonDirection P u).vert i)
              (directionCoords u y - directionCoords u x) < 0 := by
        rw [hcrossEq]
        exact hneg
      have hJump := hjumpNear pL hpLball (directionCoords u y) hyMap
        hcrossL hcrossY
      have hClass := componentWinding_eq_one_of_jump
        (ofPrePolygonDirection P u) hData hInsideWind hOutsideWind
        (by norm_num : (0 : ℤ) < 1) hJump.1 hJump.2.1 hJump.2.2
      exact (Set.disjoint_left.mp hData.disjoint
        hyMappedInside hClass.2.2).elim
    · have hyCarrier : y ∈ P.carrier :=
        (hCarrier y hyLine).2 hzero
      exact (Schoenflies.inside_subset_compl hyInside hyCarrier).elim
    · exact hpos
  · intro hpos
    have hcrossY :
        0 < cross
            ((ofPrePolygonDirection P u).vert
                (i + 1 : ZMod (m + 3)) -
              (ofPrePolygonDirection P u).vert i)
            (directionCoords u y - directionCoords u x) := by
      rw [hcrossEq]
      exact hpos
    have hyNotCarrier : y ∉ P.carrier := by
      intro hyCarrier
      have hzero := (hCarrier y hyLine).1 hyCarrier
      have hzero' :
          PlanarArea.det2 (P.vertex (i + 1) - P.vertex i) (y - x) = 0 := by
        simpa only [PlanarArea.det2, Schoenflies.Plane.det] using hzero
      exact (ne_of_gt hpos) hzero'
    have hyOff : directionCoords u y ∉
        (ofPrePolygonDirection P u).boundary := by
      simpa only [directionCoords_mem_cycle_boundary_iff P u hu y] using
        hyNotCarrier
    have hJump := hjumpNear (directionCoords u y) hyMap pR hpRball
      hcrossY hcrossR
    have hClass := componentWinding_eq_one_of_jump
      (ofPrePolygonDirection P u) hData hInsideWind hOutsideWind
      (by norm_num : (0 : ℤ) < 1) hJump.1 hJump.2.1 hJump.2.2
    exact (directionCoords_mem_directionInside_iff u hu P.carrier y).1
      hClass.2.1

/-- Every pre-polygon with positive shoelace has its bounded Jordan side
locally on the strict-left side of every directed open edge. -/
theorem boundaryInsideLocallyLeft_of_shoelace_pos {m : ℕ}
    (P : Schoenflies.PrePolygon m) (hArea : 0 < prePolygonShoelace P) :
    BoundaryInsideLocallyLeft P := by
  obtain ⟨u, hu, hnonhorizontal⟩ := P.exists_direction_pieces
  exact boundaryInsideLocallyLeft_of_direction P u hu hnonhorizontal hArea

/-- Reverse transport of the local-left interface from the public
`PrePolygon` representation back to the production `Fin` presentation. -/
theorem boundaryInteriorLocallyLeft_of_toPrePolygon {m : ℕ}
    (F : Polygon E (m + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j)
    (hLeft : BoundaryInsideLocallyLeft
      (toPrePolygon F hInjective hEdges)) :
    BoundaryInteriorLocallyLeft F := by
  intro i x hx
  have hxZ : x ∈ openSegment ℝ
      ((toPrePolygon F hInjective hEdges).vertex (finToZMod i))
      ((toPrePolygon F hInjective hEdges).vertex (finToZMod i + 1)) := by
    simpa only [← finToZMod_finRotate,
      toPrePolygon_vertex_finToZMod] using hx
  obtain ⟨ε, hε, hlocal⟩ := hLeft (finToZMod i) x hxZ
  refine ⟨ε, hε, ?_⟩
  intro y hy
  rw [PolygonJordanBridgeScratch.enclosedRegion_diff_boundary_eq_inside,
    ← toPrePolygon_carrier_eq_boundary F hInjective hEdges]
  simpa only [← finToZMod_finRotate,
    toPrePolygon_vertex_finToZMod, edgeVec] using hlocal y hy

/-- Kernel proof of the audited forward orientation interface: structural
simplicity plus positive signed area puts the open bounded side locally left
along every directed edge. -/
theorem positiveSignedAreaImpliesBoundaryInteriorLocallyLeft :
    PositiveSignedAreaImpliesBoundaryInteriorLocallyLeftStatement := by
  intro n F hSimple hArea
  have hn : 3 ≤ n := hSimple.1
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 :=
    ⟨n - 3, by omega⟩
  let P := toPrePolygon F hSimple.2.1 hSimple.2.2.2
  have hPreArea : 0 < prePolygonShoelace P := by
    dsimp only [P]
    rw [prePolygonShoelace_toPrePolygon]
    exact hArea
  have hPreLeft : BoundaryInsideLocallyLeft P :=
    boundaryInsideLocallyLeft_of_shoelace_pos P hPreArea
  exact boundaryInteriorLocallyLeft_of_toPrePolygon
    F hSimple.2.1 hSimple.2.2.2 hPreLeft

#print axioms directionCoords_mem_directionInside_iff
#print axioms directionCoords_openEdge_not_mem_other_cycle_edge
#print axioms directional_winding_labels_of_shoelace_pos
#print axioms boundaryInsideLocallyLeft_of_direction
#print axioms boundaryInsideLocallyLeft_of_shoelace_pos
#print axioms boundaryInteriorLocallyLeft_of_toPrePolygon
#print axioms positiveSignedAreaImpliesBoundaryInteriorLocallyLeft

end MathLab.PolygonRearrangement.PolygonDirectionalLocalLeftScratch
