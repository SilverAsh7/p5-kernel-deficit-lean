/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonWindingProjectBridgeScratch
import MathLab.Geometry.PolygonOrientationComponentBridgeScratch
import MathLab.Geometry.PolygonJordanBridgeScratch
import Mathlib.Analysis.Convex.Measure

/-!
# Component selection for real polygon winding

This admission-free downstream workbench isolates the short measure/topology
argument after the generic winding function has been proved locally constant
off a simple polygonal boundary.  It does not reprove local constancy or a
signed edge jump; those belong to the generic winding module.
-/

open Bornology MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonWindingComponentSelectionScratch

open PolygonWindingOrientationScratch
open PolygonWindingOrientationScratch.RealCycle
open CoordinatePairBridgeScratch
open PolygonOrientationComponentBridgeScratch

/-- A finite union of line segments in the real plane has zero planar
Lebesgue measure. -/
theorem boundary_volume_eq_zero (P : RealCycle) : volume P.boundary = 0 := by
  rw [RealCycle.boundary]
  apply measure_iUnion_null
  intro i
  let L : AffineSubspace ℝ (ℝ × ℝ) :=
    affineSpan ℝ ({P.vert i, P.vert (i + 1)} : Set (ℝ × ℝ))
  have hLne : L ≠ ⊤ := by
    intro htop
    have hfin : Module.finrank ℝ L.direction ≤ 1 := by
      change Module.finrank ℝ
        (affineSpan ℝ ({P.vert i, P.vert (i + 1)} : Set (ℝ × ℝ))).direction ≤ 1
      rw [direction_affineSpan, vectorSpan_pair_rev]
      simpa using
        (finrank_span_le_card (R := ℝ) (M := ℝ × ℝ)
          ({P.vert (i + 1) - P.vert i} : Set (ℝ × ℝ)))
    have htopdir : L.direction = ⊤ := by
      rw [htop, AffineSubspace.direction_top]
    rw [htopdir] at hfin
    norm_num [Module.finrank_prod] at hfin
  apply measure_mono_null (μ := volume)
    (show segment ℝ (P.vert i) (P.vert (i + 1)) ⊆ (L : Set (ℝ × ℝ)) by
      exact L.convex.segment_subset
        (mem_affineSpan ℝ (by simp)) (mem_affineSpan ℝ (by simp)))
  exact MeasureTheory.Measure.addHaar_affineSubspace volume L hLne

/-- The exact downstream interface supplied by local constancy of winding:
winding is constant on every preconnected subset of the boundary complement. -/
def WindingConstantOffBoundary (P : RealCycle) : Prop :=
  ∀ {s : Set (ℝ × ℝ)}, s ⊆ P.boundaryᶜ → IsPreconnected s →
    ∀ {p q : ℝ × ℝ}, p ∈ s → q ∈ s → P.winding p = P.winding q

/-- The generic local-constancy development supplies the exact component
interface used below. -/
theorem windingConstantOffBoundary (P : RealCycle) :
    WindingConstantOffBoundary P := by
  intro s hs hpre p q hp hq
  exact P.winding_const_of_isPreconnected hs hpre hp hq

/-! ## Coordinate-independent two-component interface -/

/-- Exactly the complement-component data used by the Green/sign selector.
The names `insideSet` and `outsideSet` record boundedness, not an orientation
choice. -/
structure WindingComponentData (P : RealCycle)
    (insideSet outsideSet : Set (ℝ × ℝ)) : Prop where
  union_eq : insideSet ∪ outsideSet = P.boundaryᶜ
  disjoint : Disjoint insideSet outsideSet
  inside_connected : IsConnected insideSet
  outside_connected : IsConnected outsideSet
  inside_open : IsOpen insideSet
  inside_bounded : IsBounded insideSet
  outside_unbounded : ¬ IsBounded outsideSet

/-- Winding vanishes on the unbounded component of any supplied Jordan
two-component decomposition. -/
theorem winding_eq_zero_on_outside_of_componentData (P : RealCycle)
    {insideSet outsideSet : Set (ℝ × ℝ)}
    (hData : WindingComponentData P insideSet outsideSet) :
    ∀ q ∈ outsideSet, P.winding q = 0 := by
  obtain ⟨q₀, hq₀out, hq₀zero⟩ :
      ∃ q₀ ∈ outsideSet, P.winding q₀ = 0 := by
    by_contra h
    push Not at h
    have hsub : outsideSet ⊆ {q : ℝ × ℝ | P.winding q ≠ 0} := by
      intro q hq
      exact h q hq
    exact hData.outside_unbounded ((P.windingSupport_bounded).subset hsub)
  intro q hq
  rw [← hq₀zero]
  have hsub : outsideSet ⊆ P.boundaryᶜ := by
    rw [← hData.union_eq]
    exact Set.subset_union_right
  exact windingConstantOffBoundary P hsub
    hData.outside_connected.isPreconnected hq hq₀out

/-- Winding is a single integer on the bounded component and zero on the
unbounded component. -/
theorem exists_insideWinding_of_componentData (P : RealCycle)
    {insideSet outsideSet : Set (ℝ × ℝ)}
    (hData : WindingComponentData P insideSet outsideSet) :
    ∃ k : ℤ,
      (∀ q ∈ insideSet, P.winding q = k) ∧
      (∀ q ∈ outsideSet, P.winding q = 0) := by
  obtain ⟨q₀, hq₀⟩ := hData.inside_connected.nonempty
  refine ⟨P.winding q₀, ?_,
    winding_eq_zero_on_outside_of_componentData P hData⟩
  intro q hq
  have hsub : insideSet ⊆ P.boundaryᶜ := by
    rw [← hData.union_eq]
    exact Set.subset_union_left
  exact windingConstantOffBoundary P hsub
    hData.inside_connected.isPreconnected hq hq₀

/-- Green's theorem factors through an arbitrary supplied bounded component. -/
theorem shoelace_eq_insideWinding_mul_volume_of_componentData
    (P : RealCycle) {insideSet outsideSet : Set (ℝ × ℝ)}
    (hData : WindingComponentData P insideSet outsideSet) :
    ∃ k : ℤ,
      (∀ q ∈ insideSet, P.winding q = k) ∧
      (∀ q ∈ outsideSet, P.winding q = 0) ∧
      P.shoelace = volume.real insideSet * (k : ℝ) := by
  obtain ⟨k, hkin, hkout⟩ := exists_insideWinding_of_componentData P hData
  refine ⟨k, hkin, hkout, ?_⟩
  have hae : (fun q : ℝ × ℝ => (P.winding q : ℝ)) =ᵐ[volume]
      insideSet.indicator (fun _ => (k : ℝ)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (boundary_volume_eq_zero P)]
      with q hq
    have hcover : q ∈ insideSet ∪ outsideSet := by
      rw [hData.union_eq]
      exact hq
    rcases hcover with hqin | hqout
    · rw [Set.indicator_of_mem hqin, hkin q hqin]
    · rw [Set.indicator_of_notMem, hkout q hqout]
      · norm_num
      · intro hqin
        exact Set.disjoint_left.1 hData.disjoint hqin hqout
  rw [← P.greens_theorem, integral_congr_ae hae,
    MeasureTheory.integral_indicator_const _ hData.inside_open.measurableSet,
    smul_eq_mul]

/-- Positive shoelace selects a strictly positive integer on the bounded
component, for any coordinate presentation. -/
theorem insideWinding_pos_of_componentData (P : RealCycle)
    {insideSet outsideSet : Set (ℝ × ℝ)}
    (hData : WindingComponentData P insideSet outsideSet)
    (hArea : 0 < P.shoelace) :
    ∃ k : ℤ,
      (∀ q ∈ insideSet, P.winding q = k) ∧
      (∀ q ∈ outsideSet, P.winding q = 0) ∧
      0 < k := by
  obtain ⟨k, hkin, hkout, hfactor⟩ :=
    shoelace_eq_insideWinding_mul_volume_of_componentData P hData
  have hvol : 0 < volume.real insideSet := by
    exact ENNReal.toReal_pos
      (hData.inside_open.measure_pos volume
        hData.inside_connected.nonempty).ne'
      hData.inside_bounded.measure_lt_top.ne
  have hkreal : 0 < (k : ℝ) := by
    nlinarith [hfactor]
  exact ⟨k, hkin, hkout, by exact_mod_cast hkreal⟩

/-- A positive unit winding jump calibrates the bounded component to `1`. -/
theorem componentWinding_eq_one_of_jump (P : RealCycle)
    {insideSet outsideSet : Set (ℝ × ℝ)}
    (hData : WindingComponentData P insideSet outsideSet) {k : ℤ}
    (hkin : ∀ q ∈ insideSet, P.winding q = k)
    (hkout : ∀ q ∈ outsideSet, P.winding q = 0)
    (hkpos : 0 < k) {pL pR : ℝ × ℝ}
    (hpL : pL ∉ P.boundary) (hpR : pR ∉ P.boundary)
    (hjump : P.winding pL - P.winding pR = 1) :
    k = 1 ∧ pL ∈ insideSet ∧ pR ∈ outsideSet := by
  have hcover (p : ℝ × ℝ) (hp : p ∉ P.boundary) :
      p ∈ insideSet ∪ outsideSet := by
    rw [hData.union_eq]
    exact hp
  rcases hcover pL hpL with hpLin | hpLout
  · rcases hcover pR hpR with hpRin | hpRout
    · rw [hkin pL hpLin, hkin pR hpRin] at hjump
      omega
    · rw [hkin pL hpLin, hkout pR hpRout] at hjump
      exact ⟨by omega, hpLin, hpRout⟩
  · rcases hcover pR hpR with hpRin | hpRout
    · rw [hkout pL hpLout, hkin pR hpRin] at hjump
      omega
    · rw [hkout pL hpLout, hkout pR hpRout] at hjump
      omega

/-- The coordinate-free Green/component selector used by adapted frames. -/
theorem winding_eq_one_on_inside_of_exists_jump (P : RealCycle)
    {insideSet outsideSet : Set (ℝ × ℝ)}
    (hData : WindingComponentData P insideSet outsideSet)
    (hArea : 0 < P.shoelace)
    (hJump : ∃ pL pR : ℝ × ℝ,
      pL ∉ P.boundary ∧ pR ∉ P.boundary ∧
        P.winding pL - P.winding pR = 1) :
    (∀ q ∈ insideSet, P.winding q = 1) ∧
      (∀ q ∈ outsideSet, P.winding q = 0) := by
  obtain ⟨k, hkin, hkout, hkpos⟩ :=
    insideWinding_pos_of_componentData P hData hArea
  obtain ⟨pL, pR, hpL, hpR, hjump⟩ := hJump
  have hk := componentWinding_eq_one_of_jump P hData hkin hkout hkpos hpL hpR hjump
  rw [hk.1] at hkin
  exact ⟨hkin, hkout⟩

/-- Local constancy and Jordan separation force winding to vanish throughout
the unbounded complementary component.  The only point-selection input is
that the support of winding is bounded whereas the outside is not. -/
theorem winding_eq_zero_on_pairOutside (P : RealCycle) (C : Set E)
    (hBoundary : P.boundary = coords '' C)
    (hSep : Schoenflies.IsSeparating C)
    (hConst : WindingConstantOffBoundary P) :
    ∀ q ∈ pairOutside C, P.winding q = 0 := by
  obtain ⟨q₀, hq₀out, hq₀zero⟩ :
      ∃ q₀ ∈ pairOutside C, P.winding q₀ = 0 := by
    by_contra h
    push Not at h
    have hsub : pairOutside C ⊆
        {q : ℝ × ℝ | P.winding q ≠ 0} := by
      intro q hq
      exact h q hq
    exact (not_isBounded_pairOutside hSep)
      ((P.windingSupport_bounded).subset hsub)
  intro q hq
  rw [← hq₀zero]
  have hsub : pairOutside C ⊆ P.boundaryᶜ := by
    rw [hBoundary, ← pairInside_union_pairOutside C]
    exact Set.subset_union_right
  exact hConst hsub (isConnected_pairOutside hSep).isPreconnected hq hq₀out

/-- On a separated polygonal boundary, component constancy packages the
integer winding value on the bounded component and zero on the outside. -/
theorem exists_pairInsideWinding (P : RealCycle) (C : Set E)
    (hBoundary : P.boundary = coords '' C)
    (hSep : Schoenflies.IsSeparating C)
    (hConst : WindingConstantOffBoundary P) :
    ∃ k : ℤ,
      (∀ q ∈ pairInside C, P.winding q = k) ∧
      (∀ q ∈ pairOutside C, P.winding q = 0) := by
  obtain ⟨q₀, hq₀⟩ := (isConnected_pairInside hSep).nonempty
  refine ⟨P.winding q₀, ?_,
    winding_eq_zero_on_pairOutside P C hBoundary hSep hConst⟩
  intro q hq
  have hsub : pairInside C ⊆ P.boundaryᶜ := by
    rw [hBoundary, ← pairInside_union_pairOutside C]
    exact Set.subset_union_left
  exact hConst hsub (isConnected_pairInside hSep).isPreconnected hq hq₀

/-- Green's identity factors through the single integer winding value of the
bounded component. -/
theorem shoelace_eq_insideWinding_mul_volume (P : RealCycle)
    (C : Set E) (hBoundary : P.boundary = coords '' C)
    (hSep : Schoenflies.IsSeparating C)
    (hConst : WindingConstantOffBoundary P) :
    ∃ k : ℤ,
      (∀ q ∈ pairInside C, P.winding q = k) ∧
      (∀ q ∈ pairOutside C, P.winding q = 0) ∧
      P.shoelace = volume.real (pairInside C) * (k : ℝ) := by
  obtain ⟨k, hkin, hkout⟩ :=
    exists_pairInsideWinding P C hBoundary hSep hConst
  refine ⟨k, hkin, hkout, ?_⟩
  have hae : (fun q : ℝ × ℝ => (P.winding q : ℝ)) =ᵐ[volume]
      (pairInside C).indicator (fun _ => (k : ℝ)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (boundary_volume_eq_zero P)]
      with q hq
    have hcover : q ∈ pairInside C ∪ pairOutside C := by
      rw [pairInside_union_pairOutside, ← hBoundary]
      exact hq
    rcases hcover with hqin | hqout
    · rw [Set.indicator_of_mem hqin, hkin q hqin]
    · rw [Set.indicator_of_notMem, hkout q hqout]
      · norm_num
      · intro hqin
        exact Set.disjoint_left.1 (disjoint_pairInside_pairOutside C) hqin hqout
  rw [← P.greens_theorem, integral_congr_ae hae,
    MeasureTheory.integral_indicator_const _ (isOpen_pairInside hSep).measurableSet,
    smul_eq_mul]

/-- Positive shoelace area selects a strictly positive integer winding on the
bounded component.  This is the global one-bit orientation choice. -/
theorem insideWinding_pos_of_shoelace_pos (P : RealCycle)
    (C : Set E) (hBoundary : P.boundary = coords '' C)
    (hSep : Schoenflies.IsSeparating C)
    (hConst : WindingConstantOffBoundary P)
    (hArea : 0 < P.shoelace) :
    ∃ k : ℤ,
      (∀ q ∈ pairInside C, P.winding q = k) ∧
      (∀ q ∈ pairOutside C, P.winding q = 0) ∧
      0 < k := by
  obtain ⟨k, hkin, hkout, hfactor⟩ :=
    shoelace_eq_insideWinding_mul_volume P C hBoundary hSep hConst
  have hvol : 0 < volume.real (pairInside C) := by
    exact ENNReal.toReal_pos
      ((isOpen_pairInside hSep).measure_pos volume
        (isConnected_pairInside hSep).nonempty).ne'
      (isBounded_pairInside hSep).measure_lt_top.ne
  have hkreal : 0 < (k : ℝ) := by
    nlinarith [hfactor]
  exact ⟨k, hkin, hkout, by exact_mod_cast hkreal⟩

/-- Fully instantiated real-cycle orientation bit: positive shoelace area
forces a positive integer winding on the bounded Jordan component. -/
theorem insideWinding_pos (P : RealCycle) (C : Set E)
    (hBoundary : P.boundary = coords '' C)
    (hSep : Schoenflies.IsSeparating C)
    (hArea : 0 < P.shoelace) :
    ∃ k : ℤ,
      (∀ q ∈ pairInside C, P.winding q = k) ∧
      (∀ q ∈ pairOutside C, P.winding q = 0) ∧
      0 < k :=
  insideWinding_pos_of_shoelace_pos P C hBoundary hSep
    (windingConstantOffBoundary P) hArea

/-- A single positively signed crossing calibrates the positive component
winding to exactly `1`; the positive-cross probe is inside and the
negative-cross probe is outside. -/
theorem insideWinding_eq_one_of_jump (P : RealCycle) (C : Set E)
    (hBoundary : P.boundary = coords '' C) {k : ℤ}
    (hkin : ∀ q ∈ pairInside C, P.winding q = k)
    (hkout : ∀ q ∈ pairOutside C, P.winding q = 0)
    (hkpos : 0 < k) {pL pR : ℝ × ℝ}
    (hpL : pL ∉ P.boundary) (hpR : pR ∉ P.boundary)
    (hjump : P.winding pL - P.winding pR = 1) :
    k = 1 ∧ pL ∈ pairInside C ∧ pR ∈ pairOutside C := by
  have hcover (p : ℝ × ℝ) (hp : p ∉ P.boundary) :
      p ∈ pairInside C ∪ pairOutside C := by
    rw [pairInside_union_pairOutside, ← hBoundary]
    exact hp
  rcases hcover pL hpL with hpLin | hpLout
  · rcases hcover pR hpR with hpRin | hpRout
    · rw [hkin pL hpLin, hkin pR hpRin] at hjump
      omega
    · rw [hkin pL hpLin, hkout pR hpRout] at hjump
      exact ⟨by omega, hpLin, hpRout⟩
  · rcases hcover pR hpR with hpRin | hpRout
    · rw [hkout pL hpLout, hkin pR hpRin] at hjump
      omega
    · rw [hkout pL hpLout, hkout pR hpRout] at hjump
      omega

/-- Green/sign selection plus one isolated signed crossing gives the exact
inside/outside winding labels. -/
theorem winding_eq_one_on_pairInside_of_exists_jump (P : RealCycle)
    (C : Set E) (hBoundary : P.boundary = coords '' C)
    (hSep : Schoenflies.IsSeparating C) (hArea : 0 < P.shoelace)
    (hJump : ∃ pL pR : ℝ × ℝ,
      pL ∉ P.boundary ∧ pR ∉ P.boundary ∧
        P.winding pL - P.winding pR = 1) :
    (∀ q ∈ pairInside C, P.winding q = 1) ∧
      (∀ q ∈ pairOutside C, P.winding q = 0) := by
  obtain ⟨k, hkin, hkout, hkpos⟩ := insideWinding_pos P C hBoundary hSep hArea
  obtain ⟨pL, pR, hpL, hpR, hjump⟩ := hJump
  have hk := insideWinding_eq_one_of_jump P C hBoundary hkin hkout hkpos hpL hpR hjump
  rw [hk.1] at hkin
  exact ⟨hkin, hkout⟩

/-- Production-polygon specialization of the global orientation bit. -/
theorem polygon_insideWinding_pos {m : ℕ} (F : Polygon E (m + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j)
    (hArea : 0 < signedArea F) :
    ∃ k : ℤ,
      (∀ q ∈ pairInside (F.boundary ℝ),
        (PolygonWindingProjectBridgeScratch.ofPolygon F).winding q = k) ∧
      (∀ q ∈ pairOutside (F.boundary ℝ),
        (PolygonWindingProjectBridgeScratch.ofPolygon F).winding q = 0) ∧
      0 < k := by
  apply insideWinding_pos
    (PolygonWindingProjectBridgeScratch.ofPolygon F) (F.boundary ℝ)
  · exact PolygonWindingProjectBridgeScratch.ofPolygon_boundary_eq_image F
  · exact PolygonJordanBridgeScratch.isSeparating_boundary F hInjective hEdges
  · rwa [PolygonWindingProjectBridgeScratch.ofPolygon_shoelace_eq_signedArea]

#print axioms boundary_volume_eq_zero
#print axioms windingConstantOffBoundary
#print axioms winding_eq_zero_on_pairOutside
#print axioms exists_pairInsideWinding
#print axioms shoelace_eq_insideWinding_mul_volume
#print axioms insideWinding_pos_of_shoelace_pos
#print axioms insideWinding_pos
#print axioms insideWinding_eq_one_of_jump
#print axioms winding_eq_one_on_pairInside_of_exists_jump
#print axioms polygon_insideWinding_pos

end MathLab.PolygonRearrangement.PolygonWindingComponentSelectionScratch
