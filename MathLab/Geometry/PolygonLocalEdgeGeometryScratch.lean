/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import Schoenflies.PrePolygonSep
import Schoenflies.Line
import Schoenflies.UniformBound

/-!
# Exact local line geometry at an open polygon edge

Near a relative-interior point of a nondegenerate segment, determinant zero
is equivalent to remaining on that open segment.  For a `PrePolygon`, finite
edge clearance upgrades this to an exact local equation for the whole carrier.
-/

open Metric Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonLocalEdgeGeometryScratch


/-- Moving the determinant base point along its own open segment does not
change the determinant. -/
theorem det_sub_openPoint_eq {a b x y : Schoenflies.Plane}
    (hx : x ∈ openSegment ℝ a b) :
    Schoenflies.Plane.det (b - a) (y - x) =
      Schoenflies.Plane.det (b - a) (y - a) := by
  rw [openSegment_eq_image_lineMap] at hx
  rcases hx with ⟨t, _, rfl⟩
  simp only [Schoenflies.Plane.det, AffineMap.lineMap_apply,
    vadd_eq_add, vsub_eq_sub, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- In a sufficiently small ball around an open-segment point, every point
on the supporting line remains in the open segment. -/
theorem exists_ball_det_zero_mem_openSegment
    {a b x : Schoenflies.Plane}
    (hab : a ≠ b) (hx : x ∈ openSegment ℝ a b) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r,
      Schoenflies.Plane.det (b - a) (y - x) = 0 →
        y ∈ openSegment ℝ a b := by
  have hxLine : x ∈ Schoenflies.Plane.line a b :=
    by
      rw [openSegment_eq_image_lineMap] at hx
      rcases hx with ⟨t, _, rfl⟩
      exact Schoenflies.Plane.lineMap_mem_line a b t
  have hxCoord : Schoenflies.Plane.lineCoord a b x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [openSegment_eq_image_lineMap] at hx
    rcases hx with ⟨t, ht, rfl⟩
    simpa only [Schoenflies.Plane.lineCoord_lineMap hab] using ht
  have hopen : IsOpen
      (Schoenflies.Plane.lineCoord a b ⁻¹' Set.Ioo (0 : ℝ) 1) :=
    isOpen_Ioo.preimage (Schoenflies.Plane.continuous_lineCoord a b)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hxCoord
  refine ⟨r, hr, ?_⟩
  intro y hy hdet
  have hyLine : y ∈ Schoenflies.Plane.line a b := by
    apply (Schoenflies.Plane.mem_line_iff_det_eq_zero hab).2
    rw [← det_sub_openPoint_eq hx]
    exact hdet
  rw [openSegment_eq_image_lineMap]
  exact ⟨Schoenflies.Plane.lineCoord a b y, hball hy,
    Schoenflies.Plane.lineMap_lineCoord hyLine⟩

/-- At an open edge of a pre-polygon, a small ball meets the whole carrier
exactly in the zero set of the edge determinant. -/
theorem exists_ball_mem_carrier_iff_det_eq_zero {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i : ZMod (m + 3))
    (x : Schoenflies.Plane)
    (hx : x ∈ openSegment ℝ (P.vertex i) (P.vertex (i + 1))) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r,
      (y ∈ P.carrier ↔
        Schoenflies.Plane.det
          (P.vertex (i + 1) - P.vertex i) (y - x) = 0) := by
  obtain ⟨r₀, hr₀, hline⟩ :=
    exists_ball_det_zero_mem_openSegment (P.vertex_ne_succ i) hx
  obtain ⟨r₁, hr₁, hother⟩ := Schoenflies.exists_pos_forall_of_finite
    (S := {j : ZMod (m + 3) | j ≠ i}) (Set.toFinite _)
    (P := fun j ε => ∀ y ∈ ball x ε, y ∉ P.edge j)
    (fun _ _ _ _ hδε hQ y hy => hQ y (ball_subset_ball hδε hy))
    (fun j hj => by
      have hc : IsClosed (P.edge j) := by
        unfold Schoenflies.PrePolygon.edge
        rw [segment_eq_image]
        exact (isCompact_Icc.image (by fun_prop)).isClosed
      obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp
        hc.isOpen_compl
        x (P.notMem_edge_of_mem_openSegment hj hx)
      exact ⟨ρ, hρ, fun y hy => hsub hy⟩)
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  refine ⟨r, hr, ?_⟩
  intro y hy
  have hyr₀ : y ∈ ball x r₀ :=
    ball_subset_ball (min_le_left r₀ r₁) hy
  have hyr₁ : y ∈ ball x r₁ :=
    ball_subset_ball (min_le_right r₀ r₁) hy
  constructor
  · intro hyCarrier
    rcases Set.mem_iUnion.mp hyCarrier with ⟨j, hyj⟩
    by_cases hji : j = i
    · subst j
      rw [det_sub_openPoint_eq hx]
      exact Schoenflies.det_eq_zero_of_mem_segment
        (right_mem_segment ℝ (P.vertex i) (P.vertex (i + 1))) hyj
        (left_mem_segment ℝ (P.vertex i) (P.vertex (i + 1)))
    · exact absurd hyj (hother j hji y hyr₁)
  · intro hdet
    exact P.edge_subset_carrier i
      (openSegment_subset_segment ℝ _ _ (hline y hyr₀ hdet))

#print axioms det_sub_openPoint_eq
#print axioms exists_ball_det_zero_mem_openSegment
#print axioms exists_ball_mem_carrier_iff_det_eq_zero

end MathLab.PolygonRearrangement.PolygonLocalEdgeGeometryScratch
