/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.B91Scratch
import MathLab.Geometry.HullBoundaryBlockCertificateScratch

/-!
# B91 extreme-block-head cyclic order: proof workbench

This off-aggregate module attacks the sole geometric remainder in the general
virtual-hull certificate.  It contains no admission.  The finite split/head,
extreme-point, support, and angular-sort layers are discharged here or in the
imported scratch modules.  The remaining boundary-order input is isolated in
`ExtremeSourceHullOrderStatement`; it is a direct radial-coordinate form of
the audited informal hull-order theorem B116, not a replacement axiom for the
target.
-/

open MeasureTheory Set

noncomputable section

namespace MathLab.PolygonRearrangement.ExtremeBlockHeadCyclicOrderProofScratch

open B91Scratch B99PackagingScratch
open HullBoundaryBlockCertificateScratch

/-! ## Algebraic hull nondegeneracy from positive shoelace area -/

/-- Translating every listed vertex leaves signed shoelace area unchanged. -/
theorem signedArea_translate {n : ℕ} (F : Polygon E n) (a : E) :
    signedArea (⟨fun i => F i - a⟩ : Polygon E n) = signedArea F := by
  simp only [signedArea, PlanarArea.det2, PiLp.sub_apply]
  rw [show (∑ i : Fin n,
      ((F i 0 - a 0) * (F (finRotate n i) 1 - a 1) -
        (F i 1 - a 1) * (F (finRotate n i) 0 - a 0))) =
      (∑ i : Fin n, (F i 0 * F (finRotate n i) 1 -
        F i 1 * F (finRotate n i) 0)) by
    simp only [Finset.sum_sub_distrib]
    have hx : (∑ i : Fin n, F (finRotate n i) 0) = ∑ i : Fin n, F i 0 := by
      exact Equiv.sum_comp (finRotate n) (fun i => F i 0)
    have hy : (∑ i : Fin n, F (finRotate n i) 1) = ∑ i : Fin n, F i 1 := by
      exact Equiv.sum_comp (finRotate n) (fun i => F i 1)
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [hx, hy]
    ring]

/-- Positive shoelace area forces the finite vertex hull to be genuinely
two-dimensional.  This uses only finite determinant algebra; simplicity and
Jordan separation play no role. -/
theorem interior_convexHull_range_nonempty_of_signedArea_pos {n : ℕ}
    (F : Polygon E n) (hcard : 3 ≤ n) (hpos : 0 < signedArea F) :
    (interior (convexHull ℝ (Set.range F.vertices))).Nonempty := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let G : Polygon E n := ⟨fun i => F i - F i₀⟩
  have hGpos : 0 < signedArea G := by
    rw [signedArea_translate F (F i₀)]
    exact hpos
  have hsumpos :
      0 < ∑ i : Fin n,
        PlanarArea.det2 (F i - F i₀)
          (F (finRotate n i) - F i₀) := by
    change 0 < (1 / 2 : ℝ) *
      ∑ i : Fin n,
        PlanarArea.det2 (F i - F i₀)
          (F (finRotate n i) - F i₀) at hGpos
    nlinarith
  obtain ⟨i, hdet⟩ : ∃ i : Fin n,
      0 < PlanarArea.det2 (F i - F i₀)
        (F (finRotate n i) - F i₀) := by
    by_contra h
    push Not at h
    have hnonpos :
        (∑ i : Fin n,
          PlanarArea.det2 (F i - F i₀)
            (F (finRotate n i) - F i₀)) ≤ 0 := by
      exact Finset.sum_nonpos fun i _ => h i
    exact (not_lt_of_ge hnonpos) hsumpos
  have hnotcol :
      ¬Collinear ℝ ({F i₀, F i, F (finRotate n i)} : Set E) := by
    intro hcol
    rcases (collinear_iff_of_mem
      (by simp : F i₀ ∈ ({F i₀, F i, F (finRotate n i)} : Set E))).mp hcol with
      ⟨v, hv⟩
    obtain ⟨a, ha⟩ := hv (F i) (by simp)
    obtain ⟨b, hb⟩ := hv (F (finRotate n i)) (by simp)
    have hai : F i - F i₀ = a • v := by
      rw [ha]
      simp [vadd_eq_add]
    have hbi : F (finRotate n i) - F i₀ = b • v := by
      rw [hb]
      simp [vadd_eq_add]
    rw [hai, hbi] at hdet
    have hz : PlanarArea.det2 (a • v) (b • v) = 0 := by
      simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hz] at hdet
    exact (lt_irrefl 0 hdet)
  have hAI : AffineIndependent ℝ ![F i₀, F i, F (finRotate n i)] :=
    affineIndependent_iff_not_collinear_set.mpr hnotcol
  have hspanTriple :
      affineSpan ℝ ({F i₀, F i, F (finRotate n i)} : Set E) = ⊤ := by
    have hspanRange :
        affineSpan ℝ (Set.range ![F i₀, F i, F (finRotate n i)]) = ⊤ :=
      (hAI.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by
        simp [finrank_euclideanSpace])
    have hrange :
        Set.range ![F i₀, F i, F (finRotate n i)] =
          ({F i₀, F i, F (finRotate n i)} : Set E) := by
      ext x
      simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_insert_iff,
        or_false]
    rwa [hrange] at hspanRange
  have hsubset : ({F i₀, F i, F (finRotate n i)} : Set E) ⊆
      Set.range F.vertices := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨i₀, rfl⟩
    · exact ⟨i, rfl⟩
    · exact ⟨finRotate n i, rfl⟩
  have hspan : affineSpan ℝ (Set.range F.vertices) = ⊤ := by
    apply top_unique
    rw [← hspanTriple]
    exact affineSpan_mono ℝ hsubset
  exact (interior_convexHull_nonempty_iff_affineSpan_eq_top).2 hspan

/-! ## Convex-extreme one-turn data imply cyclic chord-direction order -/

/-- If every displayed chord supports the vertex hull on its left and an
interior point exists, then every consecutive radial turn about that point is
strictly counterclockwise. -/
theorem strictRadial_of_support_of_interior {m : ℕ} (P : Polygon E m) (o : E)
    (hcard : 3 ≤ m) (hPInjective : Function.Injective P.vertices)
    (hPInterior : o ∈ interior (convexHull ℝ (Set.range P.vertices)))
    (hSupportP : ∀ i r : Fin m,
      0 ≤ PlanarArea.det2 (edgeVec P i) (P r - P i)) :
    ∀ i : Fin m,
      0 < PlanarArea.det2 (P i - o) (P (finRotate m i) - o) := by
  letI : NeZero m := ⟨by omega⟩
  have hPnext_ne (i : Fin m) : finRotate m i ≠ i := by
    have hnegOneEqLast : (-1 : Fin m) = ⟨m - 1, by omega⟩ := by
      apply Fin.ext
      simp [Fin.val_neg', Nat.mod_eq_of_lt (by omega : 1 < m)]
    by_cases hi : i = -1
    · subst i
      have hzero : finRotate m (-1) = 0 := by
        rw [finRotate_apply]
        simp
      rw [hzero, hnegOneEqLast]
      intro h
      have hv := congrArg Fin.val h
      change 0 = m - 1 at hv
      omega
    · exact ne_of_gt ((lt_finRotate_iff_ne_neg_one i).2 hi)
  intro i
  let e : E := edgeVec P i
  let N : E := !₂[e 1, -e 0]
  let g : StrongDual ℝ E := innerSL ℝ N
  have hedge_ne : e ≠ 0 := by
    dsimp only [e, edgeVec]
    apply sub_ne_zero.mpr
    intro hEq
    exact hPnext_ne i (hPInjective hEq)
  have hNne : N ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : E => z 0) h
    have h1 := congrArg (fun z : E => z 1) h
    simp only [N, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, neg_eq_zero] at h0 h1
    apply hedge_ne
    ext q
    fin_cases q
    · exact neg_eq_zero.mp h1
    · exact h0
  have hg (x : E) : g x = PlanarArea.det2 x e := by
    dsimp only [g]
    simp only [innerSL_apply_apply]
    simp only [N, PlanarArea.det2, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, Real.inner_apply]
    ring
  have hvertexSide (r : Fin m) : g (P r) ≤ g (P i) := by
    have hs := hSupportP i r
    rw [hg, hg]
    dsimp only [e, edgeVec] at hs ⊢
    simp only [PlanarArea.det2, PiLp.sub_apply] at hs ⊢
    nlinarith
  have hside (x : E) (hx : x ∈ convexHull ℝ (Set.range P.vertices)) :
      g x ≤ g (P i) := by
    have hsubset : Set.range P.vertices ⊆ {y | g y ≤ g (P i)} := by
      rintro y ⟨r, rfl⟩
      exact hvertexSide r
    have hhalfspace : Convex ℝ {y : E | g y ≤ g (P i)} :=
      convex_halfSpace_le (.mk g.map_add g.map_smul) _
    exact (convexHull_min hsubset hhalfspace) hx
  have hstrict : g o < g (P i) := by
    have hoi := hside o (interior_subset hPInterior)
    apply lt_of_le_of_ne hoi
    intro heq
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp isOpen_interior o hPInterior
    have hNnorm : 0 < ‖N‖ := norm_pos_iff.mpr hNne
    let t : ℝ := ε / (2 * ‖N‖)
    have ht : 0 < t := by
      dsimp only [t]
      positivity
    let y : E := o + t • N
    have hyball : y ∈ Metric.ball o ε := by
      rw [Metric.mem_ball]
      change dist (o + t • N) o < ε
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      dsimp only [t]
      field_simp
      nlinarith
    have hyHull : y ∈ convexHull ℝ (Set.range P.vertices) :=
      interior_subset (hball hyball)
    have hySide := hside y hyHull
    have hgNpos : 0 < g N := by
      dsimp only [g]
      rw [innerSL_apply_apply]
      exact real_inner_self_pos.mpr hNne
    have hgy : g y = g o + t * g N := by
      dsimp only [y]
      simp only [map_add, map_smul]
      rfl
    rw [hgy] at hySide
    nlinarith
  have hdetPE : 0 < PlanarArea.det2 (P i - o) e := by
    rw [hg, hg] at hstrict
    simp only [PlanarArea.det2, PiLp.sub_apply] at hstrict ⊢
    nlinarith
  have heq :
      PlanarArea.det2 (P i - o) (P (finRotate m i) - o) =
        PlanarArea.det2 (P i - o) e := by
    dsimp only [e, edgeVec]
    simp only [PlanarArea.det2, PiLp.sub_apply]
    ring
  rw [heq]
  exact hdetPE

/-- The already-kernel-proved B114/B110 algebra after the sole B116-style
one-turn input: extreme vertices in one radial turn have supporting chords,
hence their chord directions are cyclically counterclockwise-sorted. -/
theorem isCyclicCCWEdgeSort_of_extreme_oneTurn {m : ℕ}
    (P : Polygon E m) (o : E) (hcard : 3 ≤ m)
    (hPInjective : Function.Injective P.vertices)
    (hExtremeRange : Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)))
    (hPInterior : o ∈ interior (convexHull ℝ (Set.range P.vertices)))
    (hOneTurn :
      let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
        Complex.orthonormalBasisOneI.repr.symm
      let radialArg : Fin m → ℝ := fun i =>
        Complex.arg (planeComplex (NormedSpace.normalize (P i - o)))
      ∃ cut : ℕ, ∀ p q : Fin m, p < q →
        radialArg (((finRotate m) ^ cut) p) <
          radialArg (((finRotate m) ^ cut) q)) :
    (closedWalkOfPolygon P).IsCyclicCCWEdgeSort
      (Equiv.refl (Fin m)) := by
  have hSupport : ∀ i r : Fin m,
      0 ≤ PlanarArea.det2 (edgeVec P i) (P r - P i) :=
    B91Scratch.extremeOneTurn_chordSupport P o hcard hPInjective
      hExtremeRange hPInterior hOneTurn
  have hStrictRadial : ∀ i : Fin m,
      0 < PlanarArea.det2 (P i - o) (P (finRotate m i) - o) :=
    strictRadial_of_support_of_interior P o hcard hPInjective hPInterior hSupport
  exact isCyclicCCWEdgeSort_refl_of_injective_strictRadial_support
    P o hcard hPInjective hStrictRadial hSupport

/-! ## Exact finite infrastructure for the extracted extreme heads -/

theorem range_extremeBlockHeadPolygon {n : ℕ} (F : Polygon E n)
    (start : Fin n)
    (hstart : F start ∈
      extremePoints ℝ (convexHull ℝ (Set.range F.vertices))) :
    Set.range (extremeBlockHeadPolygon F start).vertices =
      extremePoints ℝ (convexHull ℝ (Set.range F.vertices)) := by
  classical
  have hnpos : 0 < n := start.pos
  let source : List (Fin n) := extremeSource start
  have hsource_ne : source ≠ [] := by
    simp [source, extremeSource, Nat.ne_of_gt hnpos]
  have hsource_head : source.head hsource_ne = start := by
    rw [List.head_eq_getElem_zero hsource_ne]
    apply Fin.ext
    simp only [source, extremeSource, List.getElem_rotate,
      List.length_finRange, List.getElem_finRange, Fin.val_cast, zero_add]
    exact Nat.mod_eq_of_lt start.isLt
  let isExtreme : Fin n → Bool := extremeMarker F
  have hmark (i : Fin n) : isExtreme i = true ↔
      F i ∈ extremePoints ℝ
        (convexHull ℝ (Set.range F.vertices)) := by
    change decide (F i ∈ extremePoints ℝ
      (convexHull ℝ (Set.range F.vertices))) = true ↔ _
    exact Bool.decide_iff _
  have hsource_cover (i : Fin n) : i ∈ source := by
    have hi : i ∈ List.finRange n := List.mem_finRange i
    exact (List.Perm.mem_iff
      (List.rotate_perm (List.finRange n) start.val)).2 hi
  have hsource_marked : isExtreme (source.head hsource_ne) = true := by
    rw [hsource_head]
    exact (hmark start).2 hstart
  simpa only [extremeBlockHeadPolygon, extremeBlocks, extremeSource,
    source, isExtreme, extremeMarker] using
    (range_blockHeadPolygon_splitBy_eq_extremePoints
      F isExtreme source hsource_ne hsource_cover hsource_marked hmark)

theorem extremeBlockHeadPolygon_injective {n : ℕ} (F : Polygon E n)
    (start : Fin n) (hFInjective : Function.Injective F.vertices) :
    Function.Injective (extremeBlockHeadPolygon F start).vertices := by
  classical
  let blocks : List (List (Fin n)) := extremeBlocks F start
  have hnil : [] ∉ blocks := by
    exact List.nil_notMem_splitBy
      (fun _ y => !(extremeMarker F y)) (extremeSource start)
  change Function.Injective (blockHeadPolygon F blocks hnil).vertices
  apply blockHeadPolygon_injective_of_flatten_nodup
    F blocks hnil hFInjective
  simpa only [blocks, extremeBlocks, extremeSource] using
    (flatten_splitBy_finRange_rotate_nodup start.val
      (fun _ y => !(extremeMarker F y)))

theorem convexHull_extremeBlockHeadPolygon {n : ℕ} (F : Polygon E n)
    (start : Fin n)
    (hstart : F start ∈
      extremePoints ℝ (convexHull ℝ (Set.range F.vertices))) :
    convexHull ℝ (Set.range (extremeBlockHeadPolygon F start).vertices) =
      convexHull ℝ (Set.range F.vertices) := by
  exact convexHull_eq_of_range_eq_extremePoints F
    (extremeBlockHeadPolygon F start)
    (range_extremeBlockHeadPolygon F start hstart)

/-- Every nonempty finite vertex hull has an extreme listed vertex. -/
theorem exists_extremeVertex {n : ℕ} (F : Polygon E n) (hn : 0 < n) :
    ∃ start : Fin n,
      F start ∈ extremePoints ℝ
        (convexHull ℝ (Set.range F.vertices)) := by
  have hrange : (Set.range F.vertices).Nonempty :=
    ⟨F ⟨0, hn⟩, ⟨⟨0, hn⟩, rfl⟩⟩
  have hCnonempty :
      (convexHull ℝ (Set.range F.vertices)).Nonempty :=
    hrange.mono (subset_convexHull ℝ _)
  have hCcompact :
      IsCompact (convexHull ℝ (Set.range F.vertices)) :=
    (Set.finite_range F.vertices).isCompact_convexHull ℝ
  obtain ⟨x, hx⟩ := hCcompact.extremePoints_nonempty hCnonempty
  have hxrange : x ∈ Set.range F.vertices :=
    extremePoints_convexHull_subset hx
  obtain ⟨start, rfl⟩ := hxrange
  exact ⟨start, hx⟩

/-! ## The precise remaining B116 bridge -/

/-- Strict cyclic radial order of a finite polygon about a point.  The
existential cut absorbs the branch cut of `Complex.arg`. -/
def IsOneRadialTurn {m : ℕ} (P : Polygon E m) (o : E) : Prop :=
  let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm
  let radialArg : Fin m → ℝ := fun i =>
    Complex.arg (planeComplex (NormedSpace.normalize (P i - o)))
  ∃ cut : ℕ, ∀ p q : Fin m, p < q →
    radialArg (((finRotate m) ^ cut) p) <
      radialArg (((finRotate m) ^ cut) q)

/-- The first irreducible proposition after finite convex-hull infrastructure:
the source order restricted to hull-extreme vertices agrees with their radial
order about an interior point.  This is precisely the common-boundary-order
content of B116. -/
def ExtremeBlockHeadOneTurnAtInteriorStatement : Prop :=
  ∀ {n : ℕ} (F : Polygon E n),
    IsSimplePositiveCycle F → 4 ≤ n →
    ∀ (start : Fin n),
      F start ∈ extremePoints ℝ
        (convexHull ℝ (Set.range F.vertices)) →
    ∀ (o : E), o ∈ interior (convexHull ℝ (Set.range F.vertices)) →
      IsOneRadialTurn (extremeBlockHeadPolygon F start) o

/-- Trap-2 witness: every premise at the remaining one-turn boundary is
simultaneously inhabited by the genuine counterclockwise unit square. -/
theorem extremeBlockHeadOneTurn_hypotheses_nonempty :
    ∃ (n : ℕ) (F : Polygon E n) (start : Fin n) (o : E),
      IsSimplePositiveCycle F ∧ 4 ≤ n ∧
      F start ∈ extremePoints ℝ
        (convexHull ℝ (Set.range F.vertices)) ∧
      o ∈ interior (convexHull ℝ (Set.range F.vertices)) := by
  let F : Polygon E 4 := B91Scratch.square
  have hF : IsSimplePositiveCycle F := B91Scratch.square_isSimplePositiveCycle
  obtain ⟨start, hstart⟩ := exists_extremeVertex F (by norm_num)
  obtain ⟨o, ho⟩ :=
    interior_convexHull_range_nonempty_of_signedArea_pos
      F hF.1 hF.2.2.2.2
  exact ⟨4, F, start, o, hF, by norm_num, hstart, ho⟩

/-- Radial-coordinate form of the one missing common-boundary-order theorem.
The order is imposed only on the extracted extreme vertices, not on all source
vertices (the latter would falsely assume star-shapedness).  B114 supplies the
interior point and identifies the extreme set; B116 supplies its source cyclic
order. -/
def ExtremeBlockHeadRadialOrderStatement : Prop :=
  ∀ {n : ℕ} (F : Polygon E n),
    IsSimplePositiveCycle F → 4 ≤ n →
      ∃ (start : Fin n) (o : E),
        F start ∈ extremePoints ℝ
          (convexHull ℝ (Set.range F.vertices)) ∧
        o ∈ interior (convexHull ℝ (Set.range F.vertices)) ∧
        (let P := extremeBlockHeadPolygon F start
         let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
           Complex.orthonormalBasisOneI.repr.symm
         let radialArg : Fin (extremeBlocks F start).length → ℝ := fun i =>
           Complex.arg (planeComplex (NormedSpace.normalize (P i - o)))
         ∃ cut : ℕ, ∀ p q : Fin (extremeBlocks F start).length, p < q →
           radialArg (((finRotate (extremeBlocks F start).length) ^ cut) p) <
             radialArg (((finRotate (extremeBlocks F start).length) ^ cut) q))

/-- Hull nondegeneracy and extreme-vertex existence are not part of the
topological obstruction: they turn the pure one-turn statement into the
existential radial-order interface by finite algebra alone. -/
theorem radialOrder_of_oneTurnAtInterior
    (hOneTurn : ExtremeBlockHeadOneTurnAtInteriorStatement) :
    ExtremeBlockHeadRadialOrderStatement := by
  intro n F hF hcard
  obtain ⟨start, hstart⟩ := exists_extremeVertex F (by omega)
  obtain ⟨o, ho⟩ :=
    interior_convexHull_range_nonempty_of_signedArea_pos
      F hF.1 hF.2.2.2.2
  refine ⟨start, o, hstart, ho, ?_⟩
  exact hOneTurn F hF hcard start hstart o ho

/-- All finite convex/extreme geometry after B116: its radial order form
implies the exact audited B91 residual statement. -/
theorem extremeBlockHeadCyclicOrder_of_radialOrder
    (hOrder : ExtremeBlockHeadRadialOrderStatement) :
    ExtremeBlockHeadCyclicOrderStatement := by
  intro n F hF hcard
  obtain ⟨start, o, hstart, ho, hOneTurn⟩ := hOrder F hF hcard
  refine ⟨start, hstart, ?_⟩
  let P := extremeBlockHeadPolygon F start
  have hPRange : Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range F.vertices)) := by
    simpa only [P] using range_extremeBlockHeadPolygon F start hstart
  have hPHull : convexHull ℝ (Set.range P.vertices) =
      convexHull ℝ (Set.range F.vertices) := by
    simpa only [P] using convexHull_extremeBlockHeadPolygon F start hstart
  have hPInjective : Function.Injective P.vertices := by
    simpa only [P] using extremeBlockHeadPolygon_injective F start hF.2.1
  have hPInterior : o ∈ interior (convexHull ℝ (Set.range P.vertices)) := by
    rw [hPHull]
    exact ho
  have hPcard : 3 ≤ (extremeBlocks F start).length := by
    apply three_le_of_interior_convexHull_range_nonempty P
    exact ⟨o, hPInterior⟩
  have hPExtremeSelf : Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)) := by
    rw [hPHull]
    exact hPRange
  have hPSort := isCyclicCCWEdgeSort_of_extreme_oneTurn
    P o hPcard hPInjective hPExtremeSelf hPInterior
    (by simpa only [P] using hOneTurn)
  simpa only [P] using hPSort

/-- End-to-end integration term for the exact private B91 certificate.  The
only parameter is the explicit B116 radial-order bridge above; every later
list, support, edge-sort, block-sum, hull-area, and reversal-package step is
kernel checked. -/
theorem exists_hullBoundaryBlockCertificate_of_radialOrder
    (hOrder : ExtremeBlockHeadRadialOrderStatement) {n : ℕ}
    (F : Polygon E n) (hF : IsSimplePositiveCycle F) (hcard : 4 ≤ n) :
    Nonempty (HullBoundaryBlockCertificate F) := by
  exact exists_hullBoundaryBlockCertificate_of_extremeBlockHeadCyclicOrder
    (extremeBlockHeadCyclicOrder_of_radialOrder hOrder) F hF hcard

/-- Final conditional integration with the obstruction reduced to B116's
pure common-boundary one-turn proposition. -/
theorem exists_hullBoundaryBlockCertificate_of_oneTurnAtInterior
    (hOneTurn : ExtremeBlockHeadOneTurnAtInteriorStatement) {n : ℕ}
    (F : Polygon E n) (hF : IsSimplePositiveCycle F) (hcard : 4 ≤ n) :
    Nonempty (HullBoundaryBlockCertificate F) := by
  exact exists_hullBoundaryBlockCertificate_of_radialOrder
    (radialOrder_of_oneTurnAtInterior hOneTurn) F hF hcard

#print axioms signedArea_translate
#print axioms interior_convexHull_range_nonempty_of_signedArea_pos
#print axioms strictRadial_of_support_of_interior
#print axioms isCyclicCCWEdgeSort_of_extreme_oneTurn
#print axioms range_extremeBlockHeadPolygon
#print axioms extremeBlockHeadPolygon_injective
#print axioms convexHull_extremeBlockHeadPolygon
#print axioms exists_extremeVertex
#print axioms extremeBlockHeadOneTurn_hypotheses_nonempty
#print axioms radialOrder_of_oneTurnAtInterior
#print axioms extremeBlockHeadCyclicOrder_of_radialOrder
#print axioms exists_hullBoundaryBlockCertificate_of_radialOrder
#print axioms exists_hullBoundaryBlockCertificate_of_oneTurnAtInterior

end MathLab.PolygonRearrangement.ExtremeBlockHeadCyclicOrderProofScratch
