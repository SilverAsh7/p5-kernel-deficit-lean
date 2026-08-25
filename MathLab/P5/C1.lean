/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.P5.SKV

/-!
# P5 / B10 — C1, statement-first candidate

For a simple positively oriented polygonal cycle `F`, let `K_F` be the
visibility kernel of its literal enclosed region.  Blueprint B10/C1 says that
the kernel deficit dominates twice the convex-hull deficit:

```text
area(F) * (area(F) - area(K_F))
  >= 2 * area(K_F) * (area(conv(F)) - area(F)).
```

The public statement below uses the algebraically identical polynomial form

```text
2 * area(K_F) * area(conv(F))
  <= area(F)^2 + area(K_F) * area(F).
```

This form has no subtraction and therefore does not obscure the empty- or
zero-area-kernel branch.  Phase 1 supplied the statement, one hypothesis
witness, and the encoding report.  After the independent statement audit
passed with no delta, Phase 3 filled the proof through the certified B12 API.
-/

open MeasureTheory Set

noncomputable section

namespace MathLab.P5

open MathLab.PolygonRearrangement
open CapUnion

/-! ## Generic visibility-kernel facts -/

/-- The visibility kernel of any set in a real vector space is convex. -/
private theorem visibilityKernel_convex_generic (U : Set E) :
    Convex ℝ (visibilityKernel U) := by
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  change ∀ q ∈ U, segment ℝ z q ⊆ U
  intro q hq
  rw [← convexJoin_singletons (x := x) (y := y) (𝕜 := ℝ)] at hz
  rw [← convexJoin_singletons (x := z) (y := q) (𝕜 := ℝ)]
  have hmono :
      convexJoin ℝ {z} {q} ⊆
        convexJoin ℝ (convexJoin ℝ {x} {y}) {q} :=
    convexJoin_mono (singleton_subset_iff.mpr hz) subset_rfl
  rw [convexJoin_assoc] at hmono
  refine hmono.trans ?_
  intro w hw
  rw [mem_convexJoin] at hw
  obtain ⟨x', hx', r, hr, hwr⟩ := hw
  simp only [mem_singleton_iff] at hx'
  subst x'
  rw [convexJoin_singletons] at hr
  exact hx r (hy q hq hr) hwr

/-- The visibility kernel of a closed set is closed. -/
private theorem visibilityKernel_isClosed_generic {U : Set E} (hU : IsClosed U) :
    IsClosed (visibilityKernel U) := by
  apply isClosed_of_closure_subset
  intro x hx
  change ∀ y ∈ U, segment ℝ x y ⊆ U
  intro y hy z hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  let g : E → E := fun a ↦ AffineMap.lineMap a y t
  have hg : Continuous g := continuous_id.lineMap continuous_const continuous_const
  have hpre : IsClosed (g ⁻¹' U) := hU.preimage hg
  have hsub : visibilityKernel U ⊆ g ⁻¹' U := by
    intro a ha
    change AffineMap.lineMap a y t ∈ U
    apply ha y hy
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  exact hpre.closure_subset (closure_mono hsub hx)

/-! ## Polygon-region topology -/

/-- A finite polygonal boundary is compact. -/
private theorem polygon_boundary_isCompact {n : ℕ} (F : Polygon E n) :
    IsCompact (F.boundary ℝ) := by
  rw [Polygon.boundary]
  apply isCompact_iUnion
  intro i
  rw [Polygon.edgeSet_eq_image_edgePath]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- Every listed vertex lies on the polygonal boundary. -/
private theorem polygon_vertex_mem_boundary {n : ℕ} (F : Polygon E n) (i : Fin n) :
    F i ∈ F.boundary ℝ := by
  rw [Polygon.boundary]
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  change F i ∈ affineSegment ℝ (F i) (F (finRotate n i))
  exact left_mem_affineSegment ℝ _ _

/-- The literal enclosed region of a genuine cycle is nonempty. -/
private theorem enclosedRegion_nonempty {n : ℕ} (F : Polygon E n)
    (hF : IsSimplePositiveCycle F) : (enclosedRegion F).Nonempty := by
  have hn : 3 ≤ n := hF.1
  let i : Fin n := ⟨0, by omega⟩
  exact ⟨F i, Or.inl (polygon_vertex_mem_boundary F i)⟩

/-- The literal region, defined by bounded complementary components, is closed. -/
private theorem enclosedRegion_isClosed {n : ℕ} (F : Polygon E n) :
    IsClosed (enclosedRegion F) := by
  have hBclosed : IsClosed (F.boundary ℝ) :=
    (polygon_boundary_isCompact F).isClosed
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hxnot : x ∉ enclosedRegion F := hx
  have hxB : x ∈ (F.boundary ℝ)ᶜ := by
    rw [mem_compl_iff]
    intro hx'
    exact hxnot (Or.inl hx')
  have hxUnbounded :
      ¬ Bornology.IsBounded (connectedComponentIn (F.boundary ℝ)ᶜ x) := by
    intro hbounded
    exact hxnot (Or.inr ⟨hxB, hbounded⟩)
  let C := connectedComponentIn (F.boundary ℝ)ᶜ x
  have hCopen : IsOpen C := hBclosed.isOpen_compl.connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hxB
  have hCsub : C ⊆ (enclosedRegion F)ᶜ := by
    intro y hy
    rw [mem_compl_iff]
    intro hyRegion
    rcases hyRegion with hyBoundary | ⟨hyB, hyBounded⟩
    · exact (connectedComponentIn_subset (F.boundary ℝ)ᶜ x hy) hyBoundary
    · have heq : C = connectedComponentIn (F.boundary ℝ)ᶜ y :=
        connectedComponentIn_eq hy
      rw [← heq] at hyBounded
      exact hxUnbounded hyBounded
  exact Filter.mem_of_superset (hCopen.mem_nhds hxC) hCsub

/-- Every boundary edge lies in the convex hull of the listed vertices. -/
private theorem polygon_boundary_subset_vertexHull {n : ℕ} (F : Polygon E n) :
    F.boundary ℝ ⊆ convexHull ℝ (range F.vertices) := by
  intro x hx
  rw [Polygon.boundary] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  change x ∈ affineSegment ℝ (F i) (F (finRotate n i)) at hi
  rw [affineSegment_eq_segment] at hi
  apply (convex_convexHull ℝ (range F.vertices)).segment_subset _ _ hi
  · exact subset_convexHull ℝ _ ⟨i, rfl⟩
  · exact subset_convexHull ℝ _ ⟨finRotate n i, rfl⟩

/-- Every bounded complementary component of a genuine polygonal boundary lies
in the convex hull of the listed vertices. -/
private theorem enclosedRegion_subset_vertexHull {n : ℕ}
    (F : Polygon E n) (hF : IsSimplePositiveCycle F) :
    enclosedRegion F ⊆ convexHull ℝ (range F.vertices) := by
  let C : Set E := convexHull ℝ (range F.vertices)
  have hCcv : Convex ℝ C := convex_convexHull ℝ _
  have hBsub : F.boundary ℝ ⊆ C := polygon_boundary_subset_vertexHull F
  have hn : 0 < n := lt_of_lt_of_le (by omega : 0 < 3) hF.1
  let i : Fin n := ⟨0, hn⟩
  let p : E := F i
  have hpC : p ∈ C := subset_convexHull ℝ _ ⟨i, rfl⟩
  intro x hx
  rcases hx with hxB | ⟨_hxNotB, hxBounded⟩
  · exact hBsub hxB
  · by_contra hxC
    let R : Set E := AffineMap.lineMap p x '' Ici (1 : ℝ)
    have hpx : p ≠ x := by
      intro h
      apply hxC
      rw [← h]
      exact hpC
    have hxR : x ∈ R := by
      refine ⟨1, by simp, ?_⟩
      simp
    have hRConnected : IsConnected R := by
      exact isConnected_Ici.image (AffineMap.lineMap p x)
        AffineMap.lineMap_continuous.continuousOn
    have hRSubset : R ⊆ (F.boundary ℝ)ᶜ := by
      rintro z ⟨t, ht, rfl⟩ hzB
      have hzC : AffineMap.lineMap p x t ∈ C := hBsub hzB
      have hw : Wbtw ℝ p x (AffineMap.lineMap p x t) :=
        wbtw_iff_left_eq_or_right_mem_image_Ici.mpr
          (Or.inr ⟨t, ht, rfl⟩)
      exact hxC (hCcv.segment_subset hpC hzC hw.mem_segment)
    have hRNotBounded : ¬ Bornology.IsBounded R := by
      intro hRBounded
      obtain ⟨D, hD⟩ := hRBounded.exists_norm_le
      have hd : 0 < ‖x - p‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hpx.symm)
      let t : ℝ := (|D| + ‖p‖ + 1) / ‖x - p‖ + 1
      have ht : 1 ≤ t := by
        dsimp [t]
        have : 0 ≤ (|D| + ‖p‖ + 1) / ‖x - p‖ := by positivity
        linarith
      have hlineR : AffineMap.lineMap p x t ∈ R := ⟨t, ht, rfl⟩
      have hlineBound := hD (AffineMap.lineMap p x t) hlineR
      have hlineSub : AffineMap.lineMap p x t - p = t • (x - p) := by
        rw [AffineMap.lineMap_apply_module]
        module
      have hnorm := norm_sub_le (AffineMap.lineMap p x t) p
      rw [hlineSub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans ht)] at hnorm
      have htmul :
          t * ‖x - p‖ = |D| + ‖p‖ + 1 + ‖x - p‖ := by
        dsimp [t]
        field_simp [ne_of_gt hd]
      rw [htmul] at hnorm
      have hle : |D| + ‖p‖ + 1 + ‖x - p‖ ≤ D + ‖p‖ :=
        hnorm.trans (by
          simpa [add_comm] using add_le_add_right hlineBound ‖p‖)
      nlinarith [le_abs_self D, norm_nonneg (x - p)]
    have hRComponent :
        R ⊆ connectedComponentIn (F.boundary ℝ)ᶜ x :=
      hRConnected.isPreconnected.subset_connectedComponentIn hxR hRSubset
    exact hRNotBounded (hxBounded.subset hRComponent)

/-- A genuine polygon's literal enclosed region is compact. -/
private theorem enclosedRegion_isCompact {n : ℕ} (F : Polygon E n)
    (hF : IsSimplePositiveCycle F) : IsCompact (enclosedRegion F) := by
  exact (finite_range F.vertices).isCompact_convexHull ℝ |>.of_isClosed_subset
    (enclosedRegion_isClosed F) (enclosedRegion_subset_vertexHull F hF)

/-! ## Visibility caps -/

/-- A nonempty visibility kernel lies in the set it sees. -/
private theorem visibilityKernel_subset_generic {U : Set E} (hU : U.Nonempty) :
    visibilityKernel U ⊆ U := by
  intro x hx
  exact (starConvex_iff_segment_subset.mpr hx).mem hU

/-- Adjoining a visible point to a nonempty visibility kernel and taking its
convex hull stays inside the original set. -/
private theorem visibilityKernel_cap_subset_generic {U : Set E}
    (hKne : (visibilityKernel U).Nonempty) {v : E} (hv : v ∈ U) :
    convexHull ℝ (insert v (visibilityKernel U)) ⊆ U := by
  intro z hz
  rw [convexHull_insert hKne,
    (visibilityKernel_convex_generic U).convexHull_eq, mem_convexJoin] at hz
  obtain ⟨v', hv', k, hk, hzk⟩ := hz
  simp only [mem_singleton_iff] at hv'
  subst v'
  apply hk v hv
  rwa [segment_symm]

/-! ## Public statement -/

/-- **C1 / B10 — the kernel deficit dominates twice the hull deficit.**

Every genuine simple positively oriented polygonal cycle satisfies the C1
area inequality.  The kernel is the geometric visibility kernel of the
literal closed region bounded by the cycle; no nonemptiness or positive-area
hypothesis is imposed on that kernel. -/
theorem c1 {n : ℕ} (F : Polygon E n) (hF : IsSimplePositiveCycle F) :
    let K_F := visibilityKernel (enclosedRegion F)
    2 * areaReal K_F * hullArea F ≤
      polygonArea F ^ 2 + areaReal K_F * polygonArea F := by
  dsimp only
  let R : Set E := enclosedRegion F
  let K : Set E := visibilityKernel R
  let V : Finset E := Finset.univ.image F.vertices
  let U : Set E := ⋃ v ∈ V, convexHull ℝ (insert v K)
  change 2 * areaReal K * hullArea F ≤
    polygonArea F ^ 2 + areaReal K * polygonArea F
  by_cases hKzero : areaReal K = 0
  · rw [hKzero]
    nlinarith [sq_nonneg (polygonArea F)]
  · have hRne : R.Nonempty := by
      simpa only [R] using enclosedRegion_nonempty F hF
    have hRclosed : IsClosed R := by
      simpa only [R] using enclosedRegion_isClosed F
    have hRcompact : IsCompact R := by
      simpa only [R] using enclosedRegion_isCompact F hF
    have hRsubHull : R ⊆ convexHull ℝ (range F.vertices) := by
      simpa only [R] using enclosedRegion_subset_vertexHull F hF
    have hKcv : Convex ℝ K := by
      simpa only [K] using visibilityKernel_convex_generic R
    have hKclosed : IsClosed K := by
      simpa only [K] using visibilityKernel_isClosed_generic hRclosed
    have hKsubR : K ⊆ R := by
      simpa only [K] using visibilityKernel_subset_generic hRne
    have hKcompact : IsCompact K :=
      hRcompact.of_isClosed_subset hKclosed hKsubR
    have hKne : K.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      apply hKzero
      simp [areaReal, h]
    have hn : 0 < n := lt_of_lt_of_le (by omega : 0 < 3) hF.1
    let i₀ : Fin n := ⟨0, hn⟩
    have hVne : V.Nonempty := by
      dsimp only [V]
      apply Finset.image_nonempty.mpr
      exact ⟨i₀, Finset.mem_univ i₀⟩
    have hVset : (V : Set E) = range F.vertices := by
      ext x
      simp [V]
    have hKV : K ⊆ convexHull ℝ (V : Set E) := by
      rw [hVset]
      exact hKsubR.trans hRsubHull
    have hUsubR : U ⊆ R := by
      intro z hz
      change z ∈ ⋃ v ∈ V, convexHull ℝ (insert v K) at hz
      obtain ⟨v, hz⟩ := mem_iUnion.mp hz
      obtain ⟨hv, hzCap⟩ := mem_iUnion.mp hz
      have hvRange : v ∈ range F.vertices := by
        rw [← hVset]
        exact hv
      obtain ⟨i, rfl⟩ := hvRange
      apply visibilityKernel_cap_subset_generic (U := R) hKne _ hzCap
      change F i ∈ enclosedRegion F
      exact Or.inl (polygon_vertex_mem_boundary F i)
    have hS := S_zero K hKcv hKcompact hKne V hVne hKV
    change 2 * (volume K).toReal *
        (volume (convexHull ℝ (V : Set E))).toReal ≤
      (volume U).toReal ^ 2 +
        (volume K).toReal * (volume U).toReal at hS
    have hUR : (volume U).toReal ≤ (volume R).toReal :=
      ENNReal.toReal_mono (ne_of_lt hRcompact.measure_lt_top)
        (measure_mono hUsubR)
    have hfactor :
        0 ≤ ((volume R).toReal - (volume U).toReal) *
          ((volume R).toReal + (volume U).toReal + (volume K).toReal) :=
      mul_nonneg (sub_nonneg.mpr hUR) (by positivity)
    have hmono :
        (volume U).toReal ^ 2 + (volume K).toReal * (volume U).toReal ≤
          (volume R).toReal ^ 2 + (volume K).toReal * (volume R).toReal := by
      nlinarith
    have hfinal := hS.trans hmono
    rw [hVset] at hfinal
    simpa only [areaReal, hullArea, polygonArea, K, R] using hfinal

/-! ## Nontriviality witness -/

/-- The sole hypothesis of `c1` is inhabited by the standard counterclockwise
right triangle.  Its existing kernel-checked certificate includes three
vertices, injectivity, nondegenerate edges, exact simple-edge intersections,
and strictly positive signed area. -/
example : ∃ F : Polygon E 3, IsSimplePositiveCycle F :=
  ⟨triangle, triangle_isSimplePositiveCycle⟩

/-! ## Encoding and faithfulness report

* **Orientation.** `IsSimplePositiveCycle F` includes
  `0 < signedArea F`.  Positive orientation is the standing P5 representation
  convention, not an extra geometric restriction on C1.
* **Simple polygon.** The same predicate requires `3 ≤ n`, injective listed
  vertices, nondegenerate edges, and intersection of distinct closed edges
  exactly at their common listed endpoints.  It permits collinear boundary
  subdivisions and repeated edge directions, as intended.
* **Enclosed-region area.** `polygonArea F` is
  `(volume (enclosedRegion F)).toReal`.  `enclosedRegion F` is the actual edge
  boundary together with the bounded complementary component, so the theorem
  concerns ordinary Lebesgue area of the closed Jordan region, not shoelace
  area or a syntactic vertex-list surrogate.
* **Visibility kernel.** `K_F` is
  `CapUnion.visibilityKernel (enclosedRegion F)`, namely the points whose
  closed segment to every point of the region stays in the region.  For a
  simple polygonal Jordan region this is the standard polygon kernel and is
  extensionally the closed inward-half-plane kernel used by the informal P5
  convention.  No half-plane/visibility equivalence is added as a hypothesis.
* **Hull.** `hullArea F` is the area of
  `convexHull ℝ (Set.range F.vertices)`, exactly `area(conv(F))`.
* **Empty and zero-area kernels.** No kernel nonemptiness, interior, or
  positive-area premise appears.  If `K_F` is empty, a point, or a segment,
  `areaReal K_F = 0` and the displayed claim becomes `0 ≤ polygonArea F ^ 2`.
  Thus the immediate branch in B10 is represented rather than excluded.
* **Finiteness / junk values.** A genuine finite simple polygon has bounded
  enclosed region and finite vertex hull; its nonempty region also forces its
  visibility kernel to lie in that region.  Consequently the three `.toReal`
  area readings are finite-area readings, not the junk value assigned to
  `⊤`.  The subtraction-free polynomial form also avoids truncated
  `ℝ≥0∞` subtraction.
* **Quantifier order.** First choose arbitrary `n`, then the polygon `F`, then
  supply its representation certificate `hF`.  Region, kernel, and hull are
  definitionally derived afterward from that same `F`; no kernel, center,
  triangulation, generator set, or uniform selector is quantified in advance.
* **Dependency firewall.** After the Phase-2 statement audit passed this exact
  signature with no delta, the proof consumes the axiom-clean public `S_zero`
  API for B12.  It does not depend on the separately packaged
  positive-triangulation area certificate, shoelace/region-area bridge, or
  general rearrangement route.
-/

#print axioms c1

end MathLab.P5
