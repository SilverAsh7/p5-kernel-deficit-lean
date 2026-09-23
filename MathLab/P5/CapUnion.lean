/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import Mathlib
import MathLab.Geometry.PlanarArea
import MathLab.Geometry.PolygonRearrangement
import MathLab.MeasureTheory.PlanarBrunnMinkowski

/-!
# P5 / B12 — cap unions, support data, and compact export

This file is the set/measure side of the formalization of B12.  The polygon
edge-rearrangement theorem lives in `MathLab.Geometry.PolygonRearrangement`;
this file deliberately does not duplicate its finite cyclic data.

The definitions below descend the informal cap construction literally:

* `cap K v = conv (K ∪ {v})`;
* `capUnion K V = ⋃ v ∈ V, cap K v`;
* `visibilityKernel U` is the set of points whose segment to every point of
  `U` stays in `U`.

No convex-position, irredundancy, positive-area, or interior hypothesis is
built into these definitions.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

noncomputable section

namespace MathLab.P5.CapUnion

/-- The ambient Euclidean plane. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- One cap, literally `conv (K ∪ {v})`.  `insert v K = K ∪ {v}` extensionally. -/
def cap (K : Set Point) (v : Point) : Set Point := convexHull ℝ (insert v K)

/-- The finite union of all caps indexed by the given finite generator set. -/
def capUnion (K : Set Point) (V : Finset Point) : Set Point :=
  ⋃ v ∈ V, cap K v

/-- Visibility kernel: `x` sees every point of `U` along the closed segment.
The definition is total, with the vacuous convention `visibilityKernel ∅ = univ`. -/
def visibilityKernel (U : Set Point) : Set Point :=
  {x | ∀ y ∈ U, segment ℝ x y ⊆ U}

@[simp]
theorem mem_capUnion {K : Set Point} {V : Finset Point} {x : Point} :
    x ∈ capUnion K V ↔ ∃ v ∈ V, x ∈ cap K v := by
  simp [capUnion]

theorem subset_cap (K : Set Point) (v : Point) : K ⊆ cap K v := by
  exact (subset_insert v K).trans (subset_convexHull ℝ _)

theorem generator_mem_cap (K : Set Point) (v : Point) : v ∈ cap K v :=
  subset_convexHull ℝ _ (mem_insert v K)

theorem generator_subset_capUnion (K : Set Point) (V : Finset Point) :
    (V : Set Point) ⊆ capUnion K V := by
  intro v hv
  exact mem_capUnion.2 ⟨v, hv, generator_mem_cap K v⟩

theorem body_subset_capUnion {K : Set Point} {V : Finset Point} (hVne : V.Nonempty) :
    K ⊆ capUnion K V := by
  obtain ⟨v, hv⟩ := hVne
  exact (subset_cap K v).trans fun _ hx => mem_capUnion.2 ⟨v, hv, hx⟩

theorem convex_cap (K : Set Point) (v : Point) : Convex ℝ (cap K v) :=
  convex_convexHull ℝ _

theorem cap_subset_convexHull {K : Set Point} {V : Finset Point}
    (hKV : K ⊆ convexHull ℝ (V : Set Point)) {v : Point} (hv : v ∈ V) :
    cap K v ⊆ convexHull ℝ (V : Set Point) := by
  exact convexHull_min (insert_subset (subset_convexHull ℝ _ hv) hKV)
    (convex_convexHull ℝ _)

theorem capUnion_subset_convexHull {K : Set Point} {V : Finset Point}
    (hKV : K ⊆ convexHull ℝ (V : Set Point)) :
    capUnion K V ⊆ convexHull ℝ (V : Set Point) := by
  intro x hx
  obtain ⟨v, hv, hxv⟩ := mem_capUnion.1 hx
  exact cap_subset_convexHull hKV hv hxv

/-- The cap union has exactly the generator hull as its convex hull. -/
theorem convexHull_capUnion {K : Set Point} {V : Finset Point}
    (hKV : K ⊆ convexHull ℝ (V : Set Point)) :
    convexHull ℝ (capUnion K V) = convexHull ℝ (V : Set Point) := by
  refine subset_antisymm ?_ ?_
  · exact convexHull_min (capUnion_subset_convexHull hKV) (convex_convexHull ℝ _)
  · exact convexHull_mono (generator_subset_capUnion K V)

/-- Every point of `K` sees every point of the cap union.  This is the exact
visibility-kernel part of the cap interface and uses no polygon boundary API. -/
theorem body_subset_visibilityKernel {K : Set Point} {V : Finset Point} :
    K ⊆ visibilityKernel (capUnion K V) := by
  intro x hx
  intro y hy
  obtain ⟨v, hv, hyv⟩ := mem_capUnion.1 hy
  have hxv : x ∈ cap K v := subset_cap K v hx
  exact (convex_cap K v).segment_subset hxv hyv |>.trans fun z hz =>
    mem_capUnion.2 ⟨v, hv, hz⟩

theorem capUnion_nullMeasurableSet (K : Set Point) (V : Finset Point) :
    NullMeasurableSet (capUnion K V) volume := by
  unfold capUnion
  refine .biUnion V.finite_toSet.countable fun v _ => ?_
  exact (convex_cap K v).nullMeasurableSet volume

theorem capUnion_volume_ne_top {K : Set Point} {V : Finset Point}
    (hKV : K ⊆ convexHull ℝ (V : Set Point)) : volume (capUnion K V) ≠ ⊤ := by
  exact ne_top_of_le_ne_top
    ((V.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne)
    (measure_mono (capUnion_subset_convexHull hKV))

/-! ## Support values

`supportValue K z` is the ordinary support function `max_{x∈K} ⟪x,z⟫`.
The `sSup` definition is total; the lemmas below certify attainment and the
upper-bound property under exactly the nonempty compact hypotheses used in
the informal proof.
-/

/-- The support value of `K` in direction `z`. -/
def supportValue (K : Set Point) (z : Point) : ℝ :=
  sSup ((fun x : Point => ⟪x, z⟫_ℝ) '' K)

theorem exists_supportPoint {K : Set Point} (hKcp : IsCompact K) (hKne : K.Nonempty)
    (z : Point) :
    ∃ x ∈ K, supportValue K z = ⟪x, z⟫_ℝ ∧ ∀ y ∈ K, ⟪y, z⟫_ℝ ≤ ⟪x, z⟫_ℝ := by
  simpa [supportValue] using hKcp.exists_sSup_image_eq_and_ge hKne
    ((continuous_id.inner continuous_const).continuousOn)

theorem inner_le_supportValue {K : Set Point} (hKcp : IsCompact K) (hKne : K.Nonempty)
    {x z : Point} (hx : x ∈ K) : ⟪x, z⟫_ℝ ≤ supportValue K z := by
  obtain ⟨p, hp, heq, hmax⟩ := exists_supportPoint hKcp hKne z
  rw [heq]
  exact hmax x hx

theorem supportValue_eq_inner {K : Set Point} (hKcp : IsCompact K) (hKne : K.Nonempty)
    (z : Point) : ∃ x ∈ K, supportValue K z = ⟪x, z⟫_ℝ := by
  obtain ⟨x, hx, heq, -⟩ := exists_supportPoint hKcp hKne z
  exact ⟨x, hx, heq⟩

/-- Composing an inner product with a differentiable direction curve differentiates in the
direction derivative. -/
theorem hasDerivAt_inner_direction (x : Point) {u : ℝ → Point} {u' : Point} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ ⟪x, u s⟫_ℝ) ⟪x, u'⟫_ℝ t := by
  simpa using (hasDerivAt_const t x).inner ℝ hu

/-- If a point attains the support value along a differentiable direction curve, it computes the
derivative of that support value. No uniqueness of the support point is required.

This is the scalar envelope argument used in
`Brsanch/ns-lean-proofs@b73f537d1646165fbdc0993c5b2e223355dc3469`. -/
theorem deriv_supportValue_of_eq_inner {K : Set Point} (hKcp : IsCompact K)
    (hKne : K.Nonempty) (u : ℝ → Point) {u' x : Point} {t : ℝ} (hx : x ∈ K)
    (hAttains : supportValue K (u t) = ⟪x, u t⟫_ℝ) (hu : HasDerivAt u u' t)
    (hDiff : DifferentiableAt ℝ (fun s ↦ supportValue K (u s)) t) :
    deriv (fun s ↦ supportValue K (u s)) t = ⟪x, u'⟫_ℝ := by
  let gap : ℝ → ℝ := fun s ↦ supportValue K (u s) - ⟪x, u s⟫_ℝ
  have hGapNonneg : ∀ s, 0 ≤ gap s := fun s ↦
    sub_nonneg.mpr (inner_le_supportValue hKcp hKne hx)
  have hGapZero : gap t = 0 := by simp [gap, hAttains]
  have hGapDeriv : HasDerivAt gap
      (deriv (fun s ↦ supportValue K (u s)) t - ⟪x, u'⟫_ℝ) t :=
    hDiff.hasDerivAt.sub (hasDerivAt_inner_direction x hu)
  have hLocalMin : IsLocalMin gap t := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    rw [hGapZero]
    exact hGapNonneg s
  exact sub_eq_zero.mp (hLocalMin.hasDerivAt_eq_zero hGapDeriv)

/-- Affine-direction specialization of `deriv_supportValue_of_eq_inner`. -/
theorem deriv_supportValue_add_smul_of_eq_inner {K : Set Point} (hKcp : IsCompact K)
    (hKne : K.Nonempty) (u v : Point) {x : Point} {t : ℝ} (hx : x ∈ K)
    (hAttains : supportValue K (u + t • v) = ⟪x, u + t • v⟫_ℝ)
    (hDiff : DifferentiableAt ℝ (fun s : ℝ ↦ supportValue K (u + s • v)) t) :
    deriv (fun s : ℝ ↦ supportValue K (u + s • v)) t = ⟪x, v⟫_ℝ := by
  simpa using deriv_supportValue_of_eq_inner hKcp hKne (fun s ↦ u + s • v) hx hAttains
    ((hasDerivAt_const t u).add ((hasDerivAt_id t).smul_const v)) hDiff

/-- Support is additive under Minkowski addition of nonempty compact sets. -/
private theorem supportValue_add {A B : Set Point} (hAcp : IsCompact A)
    (hAne : A.Nonempty) (hBcp : IsCompact B) (hBne : B.Nonempty) (z : Point) :
    supportValue (A + B) z = supportValue A z + supportValue B z := by
  obtain ⟨a, ha, hAeq, hAmax⟩ := exists_supportPoint hAcp hAne z
  obtain ⟨b, hb, hBeq, hBmax⟩ := exists_supportPoint hBcp hBne z
  apply le_antisymm
  · obtain ⟨c, hc, hceq, -⟩ :=
      exists_supportPoint (hAcp.add hBcp) (hAne.add hBne) z
    obtain ⟨a', ha', b', hb', rfl⟩ := hc
    rw [hceq, hAeq, hBeq, inner_add_left]
    exact add_le_add (hAmax a' ha') (hBmax b' hb')
  · rw [hAeq, hBeq, ← inner_add_left]
    exact inner_le_supportValue (hAcp.add hBcp) (hAne.add hBne)
      ⟨a, ha, b, hb, rfl⟩

@[simp] private theorem supportValue_zero {K : Set Point} (hKcp : IsCompact K)
    (hKne : K.Nonempty) : supportValue K 0 = 0 := by
  obtain ⟨x, hx, heq, -⟩ := exists_supportPoint hKcp hKne 0
  simpa using heq

/-- Positive homogeneity of support, including the zero scalar. -/
private theorem supportValue_smul_of_nonneg {K : Set Point} (hKcp : IsCompact K)
    (hKne : K.Nonempty) (z : Point) {c : ℝ} (hc : 0 ≤ c) :
    supportValue K (c • z) = c * supportValue K z := by
  obtain ⟨p, hp, hpEq, hpMax⟩ := exists_supportPoint hKcp hKne z
  obtain ⟨q, hq, hqEq, -⟩ := exists_supportPoint hKcp hKne (c • z)
  apply le_antisymm
  · rw [hqEq, hpEq, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hpMax q hq) hc
  · rw [hpEq]
    calc
      c * ⟪p, z⟫_ℝ = ⟪p, c • z⟫_ℝ := (real_inner_smul_right p z c).symm
      _ ≤ supportValue K (c • z) := inner_le_supportValue hKcp hKne hp

/-- A linear support value of a nonempty finite hull is attained at one of the
listed generators. -/
private theorem exists_finset_supportVertex (W : Finset Point) (hWne : W.Nonempty)
    (z : Point) :
    ∃ w ∈ W,
      supportValue (convexHull ℝ (W : Set Point)) z = ⟪w, z⟫_ℝ ∧
      ∀ w' ∈ W, ⟪w', z⟫_ℝ ≤ ⟪w, z⟫_ℝ := by
  obtain ⟨w, hw, hwmax⟩ := W.exists_max_image (fun x => ⟪x, z⟫_ℝ) hWne
  have hHullNe : (convexHull ℝ (W : Set Point)).Nonempty :=
    ⟨w, subset_convexHull ℝ _ hw⟩
  have hHalfConv : Convex ℝ {x : Point | ⟪x, z⟫_ℝ ≤ ⟪w, z⟫_ℝ} := by
    rintro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
    have hax := mul_le_mul_of_nonneg_left hx ha
    have hby := mul_le_mul_of_nonneg_left hy hb
    calc
      a * ⟪x, z⟫_ℝ + b * ⟪y, z⟫_ℝ ≤
          a * ⟪w, z⟫_ℝ + b * ⟪w, z⟫_ℝ := add_le_add hax hby
      _ = ⟪w, z⟫_ℝ := by rw [← add_mul, hab, one_mul]
  have hUpper : ∀ x ∈ convexHull ℝ (W : Set Point), ⟪x, z⟫_ℝ ≤ ⟪w, z⟫_ℝ :=
    convexHull_min (fun x hx => hwmax x hx) hHalfConv
  refine ⟨w, hw, ?_, hwmax⟩
  apply le_antisymm
  · obtain ⟨x, hx, heq, -⟩ := exists_supportPoint
      (W.finite_toSet.isCompact_convexHull ℝ) hHullNe z
    rw [heq]
    exact hUpper x hx
  · exact inner_le_supportValue (W.finite_toSet.isCompact_convexHull ℝ) hHullNe
      (subset_convexHull ℝ _ hw)

/-! ## Algebraic B12 join and the zero-area branch -/

/-- Ordered-semiring form of the final polygonal join.  `hCVX` is
`2c ≤ h+u`; `hMK` is `kh ≤ u²`.  No subtraction or division occurs. -/
theorem b12_of_companion_and_product {k u c h : ℝ≥0∞}
    (hCVX : 2 * c ≤ h + u) (hMK : k * h ≤ u ^ 2) :
    2 * k * c ≤ u ^ 2 + k * u := by
  calc
    2 * k * c = k * (2 * c) := by ac_rfl
    _ ≤ k * (h + u) := by gcongr
    _ = k * h + k * u := mul_add k h u
    _ ≤ u ^ 2 + k * u := add_le_add hMK le_rfl

/-- The complete `area(K)=0` branch of B12. -/
theorem b12_of_volume_eq_zero (K : Set Point) (V : Finset Point) (hK0 : volume K = 0) :
    2 * volume K * volume (convexHull ℝ (V : Set Point))
      ≤ volume (capUnion K V) ^ 2 + volume K * volume (capUnion K V) := by
  simp [hK0]

/-! ## Measure-continuity helpers for compact export -/

/-- A convex set and any intermediate set with the same closure have the
same planar volume.  This is the boundary-null step used twice below: first
for the body approximation and then for each cap. -/
private theorem volume_eq_of_convex_between_closure {s t : Set Point}
    (hscv : Convex ℝ s) (hst : s ⊆ t) (hts : t ⊆ closure s) :
    volume s = volume t := by
  apply measure_eq_measure_of_null_sdiff hst
  apply measure_mono_null (t := frontier s) ?_ (hscv.addHaar_frontier volume)
  intro x hx
  exact ⟨hts hx.1, fun hxi => hx.2 (interior_subset hxi)⟩

/-- Convexity of an increasing union, specialized to sequences. -/
private theorem convex_iUnion_of_monotone (s : ℕ → Set Point)
    (hscv : ∀ n, Convex ℝ (s n)) (hsmono : Monotone s) :
    Convex ℝ (⋃ n, s n) := by
  exact hsmono.directed_le.convex_iUnion hscv

/-- Enlarging the body enlarges each cap. -/
private theorem cap_mono {K L : Set Point} (hKL : K ⊆ L) (v : Point) :
    cap K v ⊆ cap L v := by
  exact convexHull_mono (insert_subset_insert hKL)

/-- Enlarging the body enlarges its finite cap union. -/
private theorem capUnion_mono {K L : Set Point} (hKL : K ⊆ L) (V : Finset Point) :
    capUnion K V ⊆ capUnion L V := by
  intro x hx
  obtain ⟨v, hv, hxv⟩ := mem_capUnion.1 hx
  exact mem_capUnion.2 ⟨v, hv, cap_mono hKL v hxv⟩

/-- A compact convex planar set of positive volume is full-dimensional. -/
private theorem nonempty_interior_of_volume_ne_zero {K : Set Point}
    (hKcv : Convex ℝ K) (hKcp : IsCompact K) (hK0 : volume K ≠ 0) :
    (interior K).Nonempty := by
  by_contra hKint
  rw [not_nonempty_iff_eq_empty] at hKint
  apply hK0
  have hfrontier : frontier K = K := by
    rw [hKcp.isClosed.frontier_eq, hKint, sdiff_empty]
  rw [← hfrontier]
  exact hKcv.addHaar_frontier volume

/-! ## Polygonal interface and compact export

The polygonal theorem remains a bounded, audited statement layer for the
separate edge-rearrangement and mixed-area development.  The compact theorem
below exports that interface to every nonempty compact convex body.
-/

/-- A set is polygonal here precisely when it is the convex hull of a finite
set.  This admits lower-dimensional polytopes, as B12 does. -/
def IsPolygonalConvex (K : Set Point) : Prop :=
  ∃ W : Finset Point, K = convexHull ℝ (W : Set Point)

/-- Minkowski addition preserves the finite-hull encoding. -/
private theorem IsPolygonalConvex.add {A B : Set Point}
    (hA : IsPolygonalConvex A) (hB : IsPolygonalConvex B) :
    IsPolygonalConvex (A + B) := by
  obtain ⟨W, rfl⟩ := hA
  obtain ⟨Z, rfl⟩ := hB
  refine ⟨(W ×ˢ Z).image fun p => p.1 + p.2, ?_⟩
  rw [← convexHull_add]
  congr 1
  ext x
  simp

/-- The common compact-convex/generator hypotheses are inhabited, including
the lower-dimensional cases that B12 intentionally permits. -/
example :
    ∃ (K : Set Point) (V : Finset Point),
      Convex ℝ K ∧ IsCompact K ∧ K.Nonempty ∧ V.Nonempty ∧
        K ⊆ convexHull ℝ (V : Set Point) := by
  refine ⟨{0}, {0}, convex_singleton 0, isCompact_singleton, singleton_nonempty 0, by simp, ?_⟩
  simp only [Finset.coe_singleton]
  exact subset_convexHull ℝ _

/-! ## Audited-helper candidates for polygonal B12

The declarations in this section mirror Lemmas 3.1 and 4.1--4.3 of the
verified informal proof.  Their signatures are frozen for statement audit
before proof effort; no conclusion below packages B12 itself.  The mixed-area
declarations are deliberately the polygonal/sorted-companion variants
sufficient for S1, not an unrestricted compact-convex mixed-area package.
-/

/-- Clockwise quarter-turn of an oriented edge.  For a counterclockwise
boundary this points outward and satisfies
`inner q (outwardNormal (q' - q)) = det2 q q'`. -/
def outwardNormal (e : Point) : Point := !₂[e 1, -e 0]

/-- The anisotropic edge-support sum `∑ h_K(N(e))` of a closed edge walk. -/
def edgeSupportSum {n : ℕ} (K : Set Point)
    (Q : MathLab.PolygonRearrangement.ClosedWalk n) : ℝ :=
  ∑ i, supportValue K (outwardNormal (Q.edge i))

/-- Finite real area associated with a planar set.  Finiteness is supplied by
the compactness hypotheses of the theorems using this definition. -/
def areaReal (A : Set Point) : ℝ := (volume A).toReal

/-- Polarized planar mixed area, normalized by
`area(A + B) = area(A) + 2 V(A,B) + area(B)`. -/
def planarMixedArea (A B : Set Point) : ℝ :=
  (areaReal (A + B) - areaReal A - areaReal B) / 2

/-- Convex hull traced by the sorted companion of a closed edge walk. -/
def companionHull {n : ℕ} (Q : MathLab.PolygonRearrangement.ClosedWalk n)
    (σ : Equiv.Perm (Fin n)) : Set Point :=
  convexHull ℝ (range (Q.sortedCompanion σ).toPolygon.vertices)

/-- Coordinate identity underlying the inward-half-plane support bound. -/
private theorem inner_outwardNormal_sub (q q' : Point) :
    ⟪q, outwardNormal (q' - q)⟫_ℝ = MathLab.PlanarArea.det2 q q' := by
  simp [outwardNormal, MathLab.PlanarArea.det2, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Translating a triangle to its fan center turns its oriented determinant
into the difference of the boundary-edge support functional at the vertex and
at the center. -/
private theorem det2_sub_sub_eq_inner_sub_outwardNormal (o q q' : Point) :
    MathLab.PlanarArea.det2 (q - o) (q' - o) =
      ⟪q, outwardNormal (q' - q)⟫_ℝ - ⟪o, outwardNormal (q' - q)⟫_ℝ := by
  simp [outwardNormal, MathLab.PlanarArea.det2, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Shoelace area is invariant under translating every cyclic vertex by the
same fan center. -/
private theorem signedArea_eq_sum_det2_sub {n : ℕ} (F : Polygon Point n) (o : Point) :
    MathLab.PolygonRearrangement.signedArea F =
      ∑ i : Fin n,
        MathLab.PlanarArea.det2 (F i - o) (F (finRotate n i) - o) / 2 := by
  have hterm (i : Fin n) :
      MathLab.PlanarArea.det2 (F i - o) (F (finRotate n i) - o) =
        MathLab.PlanarArea.det2 (F i) (F (finRotate n i)) +
          MathLab.PlanarArea.det2 o (F i) -
            MathLab.PlanarArea.det2 o (F (finRotate n i)) := by
    simp only [MathLab.PlanarArea.det2, PiLp.sub_apply]
    ring
  have hrotate :
      (∑ i : Fin n, MathLab.PlanarArea.det2 o (F (finRotate n i))) =
        ∑ i : Fin n, MathLab.PlanarArea.det2 o (F i) := by
    simpa using Equiv.sum_comp (finRotate n)
      (fun i : Fin n => MathLab.PlanarArea.det2 o (F i))
  have hsum :
      (∑ i : Fin n, MathLab.PlanarArea.det2 (F i - o) (F (finRotate n i) - o)) =
        ∑ i : Fin n, MathLab.PlanarArea.det2 (F i) (F (finRotate n i)) := by
    calc
      _ = ∑ i : Fin n,
          (MathLab.PlanarArea.det2 (F i) (F (finRotate n i)) +
            MathLab.PlanarArea.det2 o (F i) -
              MathLab.PlanarArea.det2 o (F (finRotate n i))) := by
        exact Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i : Fin n, MathLab.PlanarArea.det2 (F i) (F (finRotate n i))) +
          (∑ i : Fin n, MathLab.PlanarArea.det2 o (F i)) -
            ∑ i : Fin n, MathLab.PlanarArea.det2 o (F (finRotate n i)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = ∑ i : Fin n, MathLab.PlanarArea.det2 (F i) (F (finRotate n i)) := by
        rw [hrotate]
        ring
  rw [MathLab.PolygonRearrangement.signedArea, ← hsum]
  calc
    (1 / 2 : ℝ) *
        (∑ i : Fin n, MathLab.PlanarArea.det2 (F i - o) (F (finRotate n i) - o)) =
      (∑ i : Fin n, MathLab.PlanarArea.det2 (F i - o) (F (finRotate n i) - o)) /
        2 := by ring
    _ = ∑ i : Fin n,
        MathLab.PlanarArea.det2 (F i - o) (F (finRotate n i) - o) / 2 := by
      rw [Finset.sum_div]

/-- Adjoining one generator to a finite convex hull is again a finite convex
hull.  This is the finite-polyhedral input for the CAP construction. -/
private theorem isPolygonalConvex_cap {K : Set Point} (hKpoly : IsPolygonalConvex K)
    (v : Point) : IsPolygonalConvex (cap K v) := by
  obtain ⟨W, rfl⟩ := hKpoly
  refine ⟨insert v W, ?_⟩
  simp only [cap, Finset.coe_insert, insert_eq]
  exact convexHull_convexHull_union_right ({v} : Set Point) (W : Set Point)

/-- A polygonal cap is compact. -/
private theorem isCompact_cap_of_isPolygonalConvex {K : Set Point}
    (hKpoly : IsPolygonalConvex K) (v : Point) : IsCompact (cap K v) := by
  obtain ⟨W, hW⟩ := isPolygonalConvex_cap hKpoly v
  rw [hW]
  exact W.finite_toSet.isCompact_convexHull ℝ

/-- A finite union of polygonal caps is compact. -/
private theorem isCompact_capUnion_of_isPolygonalConvex {K : Set Point}
    (hKpoly : IsPolygonalConvex K) (V : Finset Point) : IsCompact (capUnion K V) := by
  rw [capUnion]
  exact V.isCompact_biUnion fun v _ => isCompact_cap_of_isPolygonalConvex hKpoly v

/-- A nonempty cap union containing a positive-area body has positive area. -/
private theorem volume_capUnion_pos {K : Set Point} {V : Finset Point}
    (hKpos : 0 < volume K) (hVne : V.Nonempty) : 0 < volume (capUnion K V) :=
  hKpos.trans_le (measure_mono (body_subset_capUnion hVne))

/-- Every point of the common body is a star center of the cap union. -/
private theorem starConvex_capUnion {K : Set Point} {V : Finset Point} {x : Point}
    (hx : x ∈ K) : StarConvex ℝ x (capUnion K V) := by
  unfold capUnion
  exact starConvex_iUnion₂ fun v _ =>
    (convex_cap K v).starConvex (subset_cap K v hx)

/-- The frontier of a finite union is covered by the frontiers of its pieces. -/
private theorem frontier_capUnion_subset (K : Set Point) (V : Finset Point) :
    frontier (capUnion K V) ⊆ ⋃ v ∈ (V : Set Point), frontier (cap K v) := by
  induction V using Finset.induction_on with
  | empty => simp [capUnion]
  | @insert v V hv ih =>
      rw [show capUnion K (insert v V) = cap K v ∪ capUnion K V by
        ext x
        simp [mem_capUnion]]
      calc
        frontier (cap K v ∪ capUnion K V) ⊆
            frontier (cap K v) ∪ frontier (capUnion K V) :=
          (frontier_union_subset _ _).trans
            (union_subset_union inter_subset_left inter_subset_right)
        _ ⊆ ⋃ x ∈ ((insert v V : Finset Point) : Set Point), frontier (cap K x) := by
          simpa [hv] using union_subset_union
            (Subset.rfl : frontier (cap K v) ⊆ frontier (cap K v)) ih

/-- A finite cap union with a common interior body has no lower-dimensional
spikes: it is the closure of its interior. -/
private theorem closure_interior_capUnion_eq {K : Set Point}
    (hKpoly : IsPolygonalConvex K) (hKint : (interior K).Nonempty)
    (V : Finset Point) :
    closure (interior (capUnion K V)) = capUnion K V := by
  apply subset_antisymm
  · exact closure_minimal interior_subset
      (isCompact_capUnion_of_isPolygonalConvex hKpoly V).isClosed
  · intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_capUnion.1 hx
    have hCapInt : (interior (cap K v)).Nonempty :=
      hKint.mono (interior_mono (subset_cap K v))
    have hCapRegular : closure (interior (cap K v)) = cap K v := by
      rw [(convex_cap K v).closure_interior_eq_closure_of_nonempty_interior hCapInt,
        (isCompact_cap_of_isPolygonalConvex hKpoly v).isClosed.closure_eq]
    have hxClosure : x ∈ closure (interior (cap K v)) := by
      rwa [hCapRegular]
    apply closure_mono (interior_mono ?_) hxClosure
    intro y hy
    exact mem_capUnion.2 ⟨v, hv, hy⟩

/-- A finite convex hull in the plane is compact. -/
private theorem IsPolygonalConvex.isCompact {A : Set Point}
    (hA : IsPolygonalConvex A) : IsCompact A := by
  obtain ⟨W, rfl⟩ := hA
  exact W.finite_toSet.isCompact_convexHull ℝ

/-- A finite union of finite convex hulls is compact. -/
private theorem isCompact_iUnion_finset_polygonalConvex {ι : Type*}
    (I : Finset ι) (A : ι → Set Point)
    (hApoly : ∀ i ∈ I, IsPolygonalConvex (A i)) :
    IsCompact (⋃ i ∈ (I : Set ι), A i) := by
  exact I.isCompact_biUnion fun i hi => (hApoly i hi).isCompact

/-- A point common to every member of a finite family is a star center of
their union. -/
private theorem starConvex_iUnion_finset_of_common_point {ι : Type*}
    (I : Finset ι) (A : ι → Set Point) (o : Point)
    (hAcv : ∀ i ∈ I, Convex ℝ (A i)) (ho : ∀ i ∈ I, o ∈ A i) :
    StarConvex ℝ o (⋃ i ∈ (I : Set ι), A i) := by
  exact starConvex_iUnion₂ fun i hi => (hAcv i hi).starConvex (ho i hi)

/-- A common interior point remains interior to the finite union. -/
private theorem mem_interior_iUnion_finset_of_common_interior {ι : Type*}
    (I : Finset ι) (hIne : I.Nonempty) (A : ι → Set Point) (o : Point)
    (ho : ∀ i ∈ I, o ∈ interior (A i)) :
    o ∈ interior (⋃ i ∈ (I : Set ι), A i) := by
  obtain ⟨i, hi⟩ := hIne
  exact interior_mono (by
    intro x hx
    exact mem_iUnion_of_mem i (mem_iUnion_of_mem hi hx)) (ho i hi)

/-- Every noncentral point of the union is joined to the common interior point
by an open segment lying in the union's interior. -/
private theorem openSegment_common_interior_subset_interior_iUnion {ι : Type*}
    (I : Finset ι) (A : ι → Set Point) (o : Point)
    (hAcv : ∀ i ∈ I, Convex ℝ (A i))
    (ho : ∀ i ∈ I, o ∈ interior (A i)) {x : Point}
    (hx : x ∈ ⋃ i ∈ (I : Set ι), A i) :
    openSegment ℝ o x ⊆ interior (⋃ i ∈ (I : Set ι), A i) := by
  simp only [mem_iUnion] at hx
  obtain ⟨i, hiI, hxi⟩ := hx
  exact (hAcv i hiI).openSegment_interior_self_subset_interior (ho i hiI) hxi |>.trans
    (interior_mono fun y hy => mem_iUnion_of_mem i (mem_iUnion_of_mem hiI hy))

/-- Every noncentral point of a compact finite polygon union lies between the
common center and a point of the union's frontier on the same affine ray. -/
private theorem exists_frontier_wbtw_common_interior_iUnion {ι : Type*}
    (I : Finset ι) (A : ι → Set Point) (o : Point)
    (hApoly : ∀ i ∈ I, IsPolygonalConvex (A i))
    {x : Point} (hx : x ∈ ⋃ i ∈ (I : Set ι), A i) (hox : o ≠ x) :
    ∃ b ∈ frontier (⋃ i ∈ (I : Set ι), A i), Wbtw ℝ o x b := by
  let U : Set Point := ⋃ i ∈ (I : Set ι), A i
  let L : AffineSubspace ℝ Point := affineSpan ℝ ({o, x} : Set Point)
  let f : Point → ℝ := fun z => ⟪z - o, x - o⟫_ℝ
  have hUcp : IsCompact U := isCompact_iUnion_finset_polygonalConvex I A hApoly
  have hLclosed : IsClosed (L : Set Point) := AffineSubspace.closed_of_finiteDimensional L
  have hScp : IsCompact (U ∩ (L : Set Point)) := hUcp.inter_right hLclosed
  have hxS : x ∈ U ∩ (L : Set Point) := by
    refine ⟨hx, ?_⟩
    exact right_mem_affineSpan_pair ℝ o x
  have hfcont : Continuous f := by
    fun_prop
  obtain ⟨b, hbS, hbmax⟩ :=
    hScp.exists_isMaxOn ⟨x, hxS⟩ hfcont.continuousOn
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hbS.2
  have hnorm : 0 < ⟪x - o, x - o⟫_ℝ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr hox.symm)
  have hf_line (r : ℝ) : f (AffineMap.lineMap o x r) = r * ⟪x - o, x - o⟫_ℝ := by
    have hvec : AffineMap.lineMap o x r - o = r • (x - o) := by
      rw [AffineMap.lineMap_apply_module]
      module
    change ⟪AffineMap.lineMap o x r - o, x - o⟫_ℝ = _
    rw [hvec, real_inner_smul_left]
  have ht_one : 1 ≤ t := by
    have hmax_x : f x ≤ f b := hbmax hxS
    have hfx : f x = 1 * ⟪x - o, x - o⟫_ℝ := by
      simpa using hf_line 1
    have hfb : f b = t * ⟪x - o, x - o⟫_ℝ := by
      rw [← ht]
      exact hf_line t
    rw [hfx, hfb] at hmax_x
    nlinarith
  have hb_not_int : b ∉ interior U := by
    intro hbint
    let g : ℝ → Point := fun r => AffineMap.lineMap o x r
    have hgcont : Continuous g := AffineMap.lineMap_continuous
    have hopen : IsOpen (g ⁻¹' interior U) :=
      isOpen_interior.preimage hgcont
    have htpre : t ∈ g ⁻¹' interior U := by
      change g t ∈ interior U
      rw [show g t = b by simpa [g] using ht]
      exact hbint
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t htpre
    let r : ℝ := t + ε / 2
    have hrball : r ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp [r]
      have hsub : t + ε / 2 - t = ε / 2 := by ring
      rw [hsub, abs_of_pos (half_pos hε)]
      linarith
    have hrU : AffineMap.lineMap o x r ∈ U :=
      interior_subset (hball hrball)
    have hrL : AffineMap.lineMap o x r ∈ (L : Set Point) :=
      AffineMap.lineMap_mem_affineSpan_pair r o x
    have hmax_r : f (AffineMap.lineMap o x r) ≤ f b := hbmax ⟨hrU, hrL⟩
    rw [← ht, hf_line, hf_line] at hmax_r
    dsimp [r] at hmax_r
    nlinarith
  refine ⟨b, ⟨subset_closure hbS.1, hb_not_int⟩, ?_⟩
  rw [wbtw_iff_left_eq_or_right_mem_image_Ici]
  exact Or.inr ⟨t, ht_one, ht⟩

/-- The common interior point lies in the convex hull of the radial frontier. -/
private theorem common_interior_mem_convexHull_frontier_iUnion {ι : Type*}
    (I : Finset ι) (hIne : I.Nonempty) (A : ι → Set Point) (o : Point)
    (hApoly : ∀ i ∈ I, IsPolygonalConvex (A i))
    (ho : ∀ i ∈ I, o ∈ interior (A i)) :
    o ∈ convexHull ℝ (frontier (⋃ i ∈ (I : Set ι), A i)) := by
  let U : Set Point := ⋃ i ∈ (I : Set ι), A i
  have hoU : o ∈ interior U :=
    mem_interior_iUnion_finset_of_common_interior I hIne A o ho
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior o hoU
  let δ : ℝ := ε / 2
  let d : Point := EuclideanSpace.single 0 1
  let xp : Point := o + δ • d
  let xm : Point := o - δ • d
  have hδ : 0 < δ := half_pos hε
  have hd0 : d ≠ 0 := by
    simp [d]
  have hxp_ne : o ≠ xp := by
    intro h
    have hz : 0 = δ • d := by
      simpa only [xp, sub_self, add_sub_cancel_left] using congrArg (fun z => z - o) h
    have : δ • d = 0 := hz.symm
    exact (smul_ne_zero hδ.ne' hd0) this
  have hxm_ne : o ≠ xm := by
    intro h
    have : δ • d = 0 := by
      apply sub_eq_self.mp
      exact h.symm
    exact (smul_ne_zero hδ.ne' hd0) this
  have hxpU : xp ∈ U := by
    apply interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm]
    have hhalf : δ < ε := by
      dsimp [δ]
      linarith
    simpa [xp, norm_smul, d, abs_of_pos hδ] using hhalf
  have hxmU : xm ∈ U := by
    apply interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm]
    have hhalf : δ < ε := by
      dsimp [δ]
      linarith
    simpa [xm, norm_smul, d, abs_of_pos hδ] using hhalf
  obtain ⟨bp, hbpf, hbp⟩ :=
    exists_frontier_wbtw_common_interior_iUnion I A o hApoly hxpU hxp_ne
  obtain ⟨bm, hbmf, hbm⟩ :=
    exists_frontier_wbtw_common_interior_iUnion I A o hApoly hxmU hxm_ne
  obtain ⟨tp, htp, htpEq⟩ := hbp.right_mem_image_Ici_of_left_ne hxp_ne
  obtain ⟨tm, htm, htmEq⟩ := hbm.right_mem_image_Ici_of_left_ne hxm_ne
  have hbpEq : bp = (tp * δ) • d + o := by
    rw [← htpEq]
    simp only [AffineMap.lineMap_apply_module, xp]
    module
  have hbmEq : bm = (-tm * δ) • d + o := by
    rw [← htmEq]
    simp only [AffineMap.lineMap_apply_module, xm]
    module
  have hbetween : Wbtw ℝ bm o bp := by
    rw [hbpEq, hbmEq]
    have htm0 : 0 ≤ tm := le_trans zero_le_one htm
    have htp0 : 0 ≤ tp := le_trans zero_le_one htp
    exact wbtw_smul_vadd_smul_vadd_of_nonpos_of_nonneg o d
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr htm0) hδ.le)
      (mul_nonneg htp0 hδ.le)
  have hoSeg : o ∈ segment ℝ bm bp := by
    rw [← affineSegment_eq_segment]
    exact hbetween
  exact (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ hbmf) (subset_convexHull ℝ _ hbpf) hoSeg

/-- A finite union of convex finite hulls with a common interior point has no
lower-dimensional spikes. -/
private theorem closure_interior_iUnion_finset_polygonalConvex_eq {ι : Type*}
    (I : Finset ι) (A : ι → Set Point) (o : Point)
    (hAcv : ∀ i ∈ I, Convex ℝ (A i))
    (hApoly : ∀ i ∈ I, IsPolygonalConvex (A i))
    (ho : ∀ i ∈ I, o ∈ interior (A i)) :
    closure (interior (⋃ i ∈ (I : Set ι), A i)) =
      ⋃ i ∈ (I : Set ι), A i := by
  apply subset_antisymm
  · exact closure_minimal interior_subset
      (isCompact_iUnion_finset_polygonalConvex I A hApoly).isClosed
  · intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i, hiI, hxi⟩ := hx
    have hAiInt : (interior (A i)).Nonempty := ⟨o, ho i hiI⟩
    have hAiRegular : closure (interior (A i)) = A i := by
      rw [(hAcv i hiI).closure_interior_eq_closure_of_nonempty_interior hAiInt,
        (hApoly i hiI).isCompact.isClosed.closure_eq]
    have hxClosure : x ∈ closure (interior (A i)) := by
      rwa [hAiRegular]
    apply closure_mono (interior_mono ?_) hxClosure
    intro y hy
    exact mem_iUnion_of_mem i (mem_iUnion_of_mem hiI hy)

/-- Trap-2 witness for the common-interior radial-arrangement and extraction
hypotheses: one full-dimensional simplex in the plane. -/
private example :
    ∃ (I : Finset Unit) (A : Unit → Set Point) (o : Point),
      I.Nonempty ∧
      (∀ i ∈ I, Convex ℝ (A i)) ∧
      (∀ i ∈ I, IsPolygonalConvex (A i)) ∧
      ∀ i ∈ I, o ∈ interior (A i) := by
  obtain ⟨b, hb, -⟩ := exists_mem_interior_convexHull_affineBasis
    (s := (Set.univ : Set Point)) (x := (0 : Point)) (by simp)
  let W : Finset Point := Finset.univ.image b
  have hW : (W : Set Point) = range b := by
    ext x
    simp [W]
  refine ⟨{()}, fun _ => convexHull ℝ (range b), 0, by simp, ?_, ?_, ?_⟩
  · intro i hi
    exact convex_convexHull ℝ _
  · intro i hi
    exact ⟨W, by rw [hW]⟩
  · intro i hi
    exact hb

/-- **FINITE RADIAL SEGMENT-COVER POLYGONIZATION.**  A compact planar region
whose common center sees every noncentral point through its interior, and
whose frontier is covered by finitely many source-labelled segments, admits
one exact counterclockwise simple polygonal boundary.  Candidate segments may
be redundant, overlapping, degenerate, or partly internal; the conclusion
selects and subdivides only the actual frontier atoms. -/
private theorem exists_ccwRadialBoundaryAtoms_of_finite_sourceSegmentCover
    {ι β : Type*} (I : Finset ι) (hIne : I.Nonempty) (A : ι → Set Point)
    (U : Set Point) (o : Point) (hUcp : IsCompact U) (hoU : o ∈ interior U)
    (hRadialInterior : ∀ x ∈ U, openSegment ℝ o x ⊆ interior U)
    (S : Finset β) (p q : β → Point) (candidateSource : β → ι)
    (hCandidateSource : ∀ s ∈ S,
      candidateSource s ∈ I ∧ segment ℝ (p s) (q s) ⊆ frontier (A (candidateSource s)))
    (hFrontierCover : frontier U ⊆ ⋃ s ∈ (S : Set β), segment ℝ (p s) (q s)) :
    ∃ (n : ℕ) (F : Polygon Point n) (source : Fin n → ι),
      3 ≤ n ∧
      Function.Injective F.vertices ∧
      F.HasNondegenerateEdges ∧
      (∀ j k : Fin n, j ≠ k →
        F.edgeSet ℝ j ∩ F.edgeSet ℝ k =
          MathLab.PolygonRearrangement.edgeEndpoints F j ∩
            MathLab.PolygonRearrangement.edgeEndpoints F k) ∧
      F.boundary ℝ = frontier U ∧
      (∀ j : Fin n,
        source j ∈ I ∧ F.edgeSet ℝ j ⊆ frontier (A (source j))) ∧
      ∀ j : Fin n,
        0 < MathLab.PlanarArea.det2 (F j - o) (F (finRotate n j) - o) := by
  classical
  have hUclosed : IsClosed U := hUcp.isClosed
  have hFrontierSubsetU : frontier U ⊆ U := by
    intro x hx
    have hx' : x ∈ closure U := frontier_subset_closure hx
    simpa [hUclosed.closure_eq] using hx'
  have hFrontierCompact : IsCompact (frontier U) :=
    hUcp.of_isClosed_subset isClosed_frontier hFrontierSubsetU
  have hoNotFrontier : o ∉ frontier U := fun hoF => hoF.2 hoU
  have hFrontierRayUnique {x y : Point} (hx : x ∈ frontier U)
      (hy : y ∈ frontier U) (hsame : SameRay ℝ (x - o) (y - o)) : x = y := by
    rcases wbtw_total_of_sameRay_vsub_left (x := o) (y := x) (z := y) hsame with hxy | hyx
    · by_contra hne
      have hox : o ≠ x := by
        intro h
        exact hoNotFrontier (h ▸ hx)
      have hxOpen : x ∈ openSegment ℝ o y :=
        mem_openSegment_of_ne_left_right hox (Ne.symm hne) hxy.mem_segment
      exact hx.2 (hRadialInterior y (hFrontierSubsetU hy) hxOpen)
    · by_contra hne
      have hoy : o ≠ y := by
        intro h
        exact hoNotFrontier (h ▸ hy)
      have hyOpen : y ∈ openSegment ℝ o x :=
        mem_openSegment_of_ne_left_right hoy hne hyx.mem_segment
      exact hy.2 (hRadialInterior x (hFrontierSubsetU hx) hyOpen)
  have hExistsFrontierWbtw {x : Point} (hx : x ∈ U) (hox : o ≠ x) :
      ∃ b ∈ frontier U, Wbtw ℝ o x b := by
    let L : AffineSubspace ℝ Point := affineSpan ℝ ({o, x} : Set Point)
    let f : Point → ℝ := fun z => ⟪z - o, x - o⟫_ℝ
    have hLclosed : IsClosed (L : Set Point) :=
      AffineSubspace.closed_of_finiteDimensional L
    have hScp : IsCompact (U ∩ (L : Set Point)) := hUcp.inter_right hLclosed
    have hxS : x ∈ U ∩ (L : Set Point) :=
      ⟨hx, right_mem_affineSpan_pair ℝ o x⟩
    have hfcont : Continuous f := by fun_prop
    obtain ⟨b, hbS, hbmax⟩ :=
      hScp.exists_isMaxOn ⟨x, hxS⟩ hfcont.continuousOn
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hbS.2
    have hnorm : 0 < ⟪x - o, x - o⟫_ℝ :=
      real_inner_self_pos.mpr (sub_ne_zero.mpr hox.symm)
    have hf_line (r : ℝ) :
        f (AffineMap.lineMap o x r) = r * ⟪x - o, x - o⟫_ℝ := by
      have hvec : AffineMap.lineMap o x r - o = r • (x - o) := by
        rw [AffineMap.lineMap_apply_module]
        module
      change ⟪AffineMap.lineMap o x r - o, x - o⟫_ℝ = _
      rw [hvec, real_inner_smul_left]
    have ht_one : 1 ≤ t := by
      have hmax_x : f x ≤ f b := hbmax hxS
      have hfx : f x = 1 * ⟪x - o, x - o⟫_ℝ := by
        simpa using hf_line 1
      have hfb : f b = t * ⟪x - o, x - o⟫_ℝ := by
        rw [← ht]
        exact hf_line t
      rw [hfx, hfb] at hmax_x
      nlinarith
    have hb_not_int : b ∉ interior U := by
      intro hbint
      let g : ℝ → Point := fun r => AffineMap.lineMap o x r
      have hgcont : Continuous g := AffineMap.lineMap_continuous
      have hopen : IsOpen (g ⁻¹' interior U) := isOpen_interior.preimage hgcont
      have htpre : t ∈ g ⁻¹' interior U := by
        change g t ∈ interior U
        rw [show g t = b by simpa [g] using ht]
        exact hbint
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t htpre
      let r : ℝ := t + ε / 2
      have hrball : r ∈ Metric.ball t ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        dsimp [r]
        have hsub : t + ε / 2 - t = ε / 2 := by ring
        rw [hsub, abs_of_pos (half_pos hε)]
        linarith
      have hrU : AffineMap.lineMap o x r ∈ U :=
        interior_subset (hball hrball)
      have hrL : AffineMap.lineMap o x r ∈ (L : Set Point) :=
        AffineMap.lineMap_mem_affineSpan_pair r o x
      have hmax_r : f (AffineMap.lineMap o x r) ≤ f b := hbmax ⟨hrU, hrL⟩
      rw [← ht, hf_line, hf_line] at hmax_r
      dsimp [r] at hmax_r
      nlinarith
    refine ⟨b, ⟨subset_closure hbS.1, hb_not_int⟩, ?_⟩
    rw [wbtw_iff_left_eq_or_right_mem_image_Ici]
    exact Or.inr ⟨t, ht_one, ht⟩
  let direction : (frontier U) → Metric.sphere (0 : Point) 1 := fun x =>
    ⟨‖(x : Point) - o‖⁻¹ • ((x : Point) - o), by
      rw [mem_sphere_zero_iff_norm, norm_smul]
      have hne : (x : Point) - o ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        exact hoNotFrontier (h.symm ▸ x.2)
      rw [Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
  have hDirectionContinuous : Continuous direction := by
    apply Continuous.subtype_mk
    have hsub : Continuous (fun x : frontier U => (x : Point) - o) := by fun_prop
    have hnorm : Continuous (fun x : frontier U => ‖(x : Point) - o‖) := hsub.norm
    have hnorm_ne : ∀ x : frontier U, ‖(x : Point) - o‖ ≠ 0 := by
      intro x
      rw [norm_ne_zero_iff, sub_ne_zero]
      exact fun h => hoNotFrontier (h.symm ▸ x.2)
    exact (hnorm.inv₀ hnorm_ne).smul hsub
  have hDirectionInjective : Function.Injective direction := by
    intro x y hxy
    have hx0 : (x : Point) - o ≠ 0 :=
      sub_ne_zero.mpr fun h => hoNotFrontier (h.symm ▸ x.2)
    have hy0 : (y : Point) - o ≠ 0 :=
      sub_ne_zero.mpr fun h => hoNotFrontier (h.symm ▸ y.2)
    have hdir := congrArg Subtype.val hxy
    change ‖(x : Point) - o‖⁻¹ • ((x : Point) - o) =
      ‖(y : Point) - o‖⁻¹ • ((y : Point) - o) at hdir
    exact Subtype.ext <| hFrontierRayUnique x.2 y.2 <|
      (sameRay_iff_inv_norm_smul_eq_of_ne hx0 hy0).2 hdir
  have hDirectionSurjective : Function.Surjective direction := by
    intro u
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior o hoU
    let δ : ℝ := ε / 2
    let x : Point := o + δ • (u : Point)
    have hδ : 0 < δ := half_pos hε
    have huNorm : ‖(u : Point)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hu0 : (u : Point) ≠ 0 := by
      intro h
      rw [h, norm_zero] at huNorm
      norm_num at huNorm
    have hxBall : x ∈ Metric.ball o ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [x, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, huNorm, mul_one,
        abs_of_pos hδ]
      dsimp [δ]
      linarith
    have hxU : x ∈ U := interior_subset (hball hxBall)
    have hox : o ≠ x := by
      intro h
      have hzero : δ • (u : Point) = 0 := by
        simpa [x] using congrArg (fun z : Point => z - o) h.symm
      exact (smul_ne_zero hδ.ne' hu0) hzero
    obtain ⟨b, hbFrontier, hxb⟩ := hExistsFrontierWbtw hxU hox
    refine ⟨⟨b, hbFrontier⟩, Subtype.ext ?_⟩
    have hx0 : x - o ≠ 0 := sub_ne_zero.mpr hox.symm
    have hb0 : b - o ≠ 0 := sub_ne_zero.mpr fun h => hoNotFrontier (h.symm ▸ hbFrontier)
    have hnormed := hxb.sameRay_vsub_left.inv_norm_smul_eq hx0 hb0
    change ‖b - o‖⁻¹ • (b - o) = (u : Point)
    rw [← hnormed]
    have hxo : x - o = δ • (u : Point) := by simp [x]
    rw [hxo, norm_smul, Real.norm_eq_abs, abs_of_pos hδ, huNorm]
    rw [smul_smul]
    field_simp
    simp
  letI : CompactSpace (frontier U) := isCompact_iff_compactSpace.mp hFrontierCompact
  let radialHomeomorph : (frontier U) ≃ₜ Metric.sphere (0 : Point) 1 :=
    (hDirectionContinuous.isClosedEmbedding hDirectionInjective).isEmbedding
      |>.toHomeomorphOfSurjective hDirectionSurjective
  let carrier : β → AffineSubspace ℝ Point := fun s =>
    affineSpan ℝ ({p s, q s} : Set Point)
  let crossing : β → β → Point := fun s t =>
    if h : (segment ℝ (p s) (q s) ∩ segment ℝ (p t) (q t)).Nonempty then
      Classical.choose h
    else o
  have hCrossingMem {s t : β}
      (h : (segment ℝ (p s) (q s) ∩ segment ℝ (p t) (q t)).Nonempty) :
      crossing s t ∈ segment ℝ (p s) (q s) ∩ segment ℝ (p t) (q t) := by
    simpa only [crossing, dif_pos h] using Classical.choose_spec h
  let breakpoints : Finset Point :=
    (S.image p ∪ S.image q) ∪ S.biUnion fun s => S.image (crossing s)
  have hpBreakpoint {s : β} (hs : s ∈ S) : p s ∈ breakpoints := by
    simp only [breakpoints, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    exact Or.inl (Or.inl ⟨s, hs, rfl⟩)
  have hqBreakpoint {s : β} (hs : s ∈ S) : q s ∈ breakpoints := by
    simp only [breakpoints, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
  have hCrossingEq {s t : β} (hst : carrier s ≠ carrier t) {x : Point}
      (hxs : x ∈ segment ℝ (p s) (q s)) (hxt : x ∈ segment ℝ (p t) (q t)) :
      crossing s t = x := by
    have hne : (segment ℝ (p s) (q s) ∩ segment ℝ (p t) (q t)).Nonempty :=
      ⟨x, hxs, hxt⟩
    have hc := hCrossingMem hne
    by_contra hcx
    have hxCarrierS : x ∈ carrier s := by
      apply affineSegment_subset_affineSpan ℝ (p s) (q s)
      simpa only [affineSegment_eq_segment] using hxs
    have hcCarrierS : crossing s t ∈ carrier s := by
      apply affineSegment_subset_affineSpan ℝ (p s) (q s)
      simpa only [affineSegment_eq_segment] using hc.1
    have hxCarrierT : x ∈ carrier t := by
      apply affineSegment_subset_affineSpan ℝ (p t) (q t)
      simpa only [affineSegment_eq_segment] using hxt
    have hcCarrierT : crossing s t ∈ carrier t := by
      apply affineSegment_subset_affineSpan ℝ (p t) (q t)
      simpa only [affineSegment_eq_segment] using hc.2
    have hsLine : affineSpan ℝ ({x, crossing s t} : Set Point) = carrier s :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hxCarrierS hcCarrierS (Ne.symm hcx)
    have htLine : affineSpan ℝ ({x, crossing s t} : Set Point) = carrier t :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hxCarrierT hcCarrierT (Ne.symm hcx)
    exact hst (hsLine.symm.trans htLine)
  have hCrossingBreakpoint {s t : β} (hs : s ∈ S) (ht : t ∈ S) :
      crossing s t ∈ breakpoints := by
    simp only [breakpoints, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    exact Or.inr ⟨s, hs, t, ht, rfl⟩
  have hCarrierUniqueAt {x : Point} (hxNot : x ∉ breakpoints) {s t : β}
      (hs : s ∈ S) (ht : t ∈ S)
      (hxs : x ∈ segment ℝ (p s) (q s)) (hxt : x ∈ segment ℝ (p t) (q t)) :
      carrier s = carrier t := by
    by_contra hst
    apply hxNot
    rw [← hCrossingEq hst hxs hxt]
    exact hCrossingBreakpoint hs ht
  have hCandidateNondegenerateAt {x : Point} (hxNot : x ∉ breakpoints) {s : β}
      (hs : s ∈ S) (hxs : x ∈ segment ℝ (p s) (q s)) : p s ≠ q s := by
    intro h
    have hxEq : x = p s := by simpa [h] using hxs
    apply hxNot
    rw [hxEq]
    exact hpBreakpoint hs
  let planeComplex : Point ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let circleDirection : frontier U → Circle := fun x =>
    ⟨planeComplex (direction x : Point), by
      change planeComplex (direction x : Point) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm]
      rw [LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp (direction x).2⟩
  have hCircleDirectionContinuous : Continuous circleDirection := by
    apply Continuous.subtype_mk
    exact planeComplex.continuous.comp
      (continuous_subtype_val.comp hDirectionContinuous)
  have hCircleDirectionInjective : Function.Injective circleDirection := by
    intro x y hxy
    apply hDirectionInjective
    apply Subtype.ext
    apply planeComplex.injective
    exact congrArg Subtype.val hxy
  have hCircleDirectionSurjective : Function.Surjective circleDirection := by
    intro z
    let u : Metric.sphere (0 : Point) 1 :=
      ⟨planeComplex.symm (z : ℂ), by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact Circle.norm_coe z⟩
    obtain ⟨x, hx⟩ := hDirectionSurjective u
    refine ⟨x, Subtype.ext ?_⟩
    change planeComplex (direction x : Point) = (z : ℂ)
    rw [hx]
    exact planeComplex.apply_symm_apply (z : ℂ)
  let frontierCircle : frontier U ≃ₜ Circle :=
    (hCircleDirectionContinuous.isClosedEmbedding hCircleDirectionInjective).isEmbedding
      |>.toHomeomorphOfSurjective hCircleDirectionSurjective
  letI : LinearOrder Circle :=
    LinearOrder.lift' Circle.argEquiv Circle.argEquiv.injective
  let breakpointFrontier : Set (frontier U) :=
    ((↑) : frontier U → Point) ⁻¹' (breakpoints : Set Point)
  have hBreakpointFrontierFinite : breakpointFrontier.Finite :=
    breakpoints.finite_toSet.preimage Subtype.val_injective.injOn
  let boundaryBreaks : Finset (frontier U) := hBreakpointFrontierFinite.toFinset
  have mem_boundaryBreaks (x : frontier U) :
      x ∈ boundaryBreaks ↔ (x : Point) ∈ breakpoints := by
    exact hBreakpointFrontierFinite.mem_toFinset
  let circleI : Circle := ⟨Complex.I, by
    change Complex.I ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    exact Complex.norm_I⟩
  have hCircleINeOne : circleI ≠ 1 := by
    intro h
    have hi := congrArg (fun z : Circle => (z : ℂ).im) h
    norm_num [circleI] at hi
  have hCircleINeNegOne : circleI ≠ -1 := by
    intro h
    have hi := congrArg (fun z : Circle => (z : ℂ).im) h
    norm_num [circleI] at hi
  have hOneNeNegOne : (1 : Circle) ≠ -1 := by
    intro h
    have hre := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at hre
  let canonicalCuts : Finset Circle := {1, -1, circleI}
  have hCanonicalCutsCard : canonicalCuts.card = 3 := by
    have h1 : (1 : Circle) ∉ ({-1, circleI} : Finset Circle) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hOneNeNegOne, hCircleINeOne.symm⟩
    have hm : (-1 : Circle) ∉ ({circleI} : Finset Circle) := by
      simpa only [Finset.mem_singleton] using hCircleINeNegOne.symm
    dsimp only [canonicalCuts]
    rw [Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem hm, Finset.card_singleton]
  let quadrantCuts : Finset Circle := insert (-circleI) canonicalCuts
  let cutDirections : Finset Circle :=
    boundaryBreaks.image frontierCircle ∪ quadrantCuts
  have hCanonicalCutsSubset : canonicalCuts ⊆ cutDirections := by
    exact (Finset.subset_insert _ _).trans Finset.subset_union_right
  have hCutDirectionsCard : 3 ≤ cutDirections.card := by
    rw [← hCanonicalCutsCard]
    exact Finset.card_le_card hCanonicalCutsSubset
  let n : ℕ := cutDirections.card
  let orderedCut : Fin n ↪o Circle := cutDirections.orderEmbOfFin rfl
  have hOrderedCutMem (j : Fin n) : orderedCut j ∈ cutDirections :=
    Finset.orderEmbOfFin_mem cutDirections rfl j
  have hOrderedCutInjective : Function.Injective orderedCut := orderedCut.injective
  let F : Polygon Point n :=
    ⟨fun j => (frontierCircle.symm (orderedCut j) : Point)⟩
  have hFInjective : Function.Injective F.vertices := by
    intro j k hjk
    apply hOrderedCutInjective
    apply frontierCircle.symm.injective
    exact Subtype.ext hjk
  have hn3 : 3 ≤ n := by simpa only [n] using hCutDirectionsCard
  letI : NeZero n := ⟨by omega⟩
  have hNegOneEqLast : (-1 : Fin n) = ⟨n - 1, by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_neg', Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hNegOneVal : ((-1 : Fin n) : ℕ) = n - 1 := by
    rw [hNegOneEqLast]
  have hRotateNe (j : Fin n) : finRotate n j ≠ j := by
    by_cases hj : j = -1
    · subst j
      have hzero : finRotate n (-1) = 0 := by
        rw [finRotate_apply]
        simp
      rw [hzero]
      rw [hNegOneEqLast]
      intro h
      have hv := congrArg Fin.val h
      change 0 = n - 1 at hv
      omega
    · exact ne_of_gt ((lt_finRotate_iff_ne_neg_one j).2 hj)
  have hCircleLeIffArgLe (a b : Circle) :
      a ≤ b ↔ Complex.arg (a : ℂ) ≤ Complex.arg (b : ℂ) := Iff.rfl
  have hRangePathEqIcc {a b : Circle} (hab : a ≤ b) :
      Set.range (Circle.path a b) = Set.Icc a b := by
    rw [Circle.range_path]
    have habArg : Complex.arg (a : ℂ) ≤ Complex.arg (b : ℂ) :=
      (hCircleLeIffArgLe a b).mp hab
    have hsum : Circle.angleDiff a b + Complex.arg (a : ℂ) =
        Complex.arg (b : ℂ) := by
      simp only [Circle.angleDiff, if_pos habArg]
      ring
    rw [hsum]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      have htLower : -Real.pi < t :=
        (Complex.neg_pi_lt_arg (a : ℂ)).trans_le ht.1
      have htUpper : t ≤ Real.pi := ht.2.trans (Complex.arg_le_pi (b : ℂ))
      have harg : Complex.arg ((Circle.exp t : Circle) : ℂ) = t :=
        Circle.arg_exp htLower htUpper
      change a ≤ Circle.exp t ∧ Circle.exp t ≤ b
      rw [hCircleLeIffArgLe, hCircleLeIffArgLe, harg]
      exact ht
    · intro hz
      change a ≤ z ∧ z ≤ b at hz
      refine ⟨Complex.arg (z : ℂ), ?_, Circle.exp_arg z⟩
      exact ⟨(hCircleLeIffArgLe a z).mp hz.1,
        (hCircleLeIffArgLe z b).mp hz.2⟩
  have hOpenArcNoCut (j : Fin n) :
      Disjoint (Circle.path (orderedCut j) (orderedCut (finRotate n j)) ''
        Set.Ioo (0 : unitInterval) 1) (cutDirections : Set Circle) := by
    rw [Set.disjoint_left]
    rintro z ⟨t, ht, htz⟩ hzCut
    have hzRange : z ∈ Set.range orderedCut := by
      rw [Finset.range_orderEmbOfFin cutDirections rfl]
      exact hzCut
    obtain ⟨k, rfl⟩ := hzRange
    by_cases hj : j = -1
    · subst j
      have hrot : finRotate n (-1) = 0 := by
        rw [finRotate_apply]
        simp
      rw [hrot] at htz
      have hminmax : orderedCut 0 ≤ orderedCut k ∧
          orderedCut k ≤ orderedCut (-1) := by
        constructor
        · exact orderedCut.monotone (Fin.zero_le k)
        · apply orderedCut.monotone
          change (k : ℕ) ≤ ((-1 : Fin n) : ℕ)
          rw [hNegOneVal]
          omega
      have hkReverse : orderedCut k ∈ Set.range (Circle.path (orderedCut 0)
          (orderedCut (-1))) := by
        have hba : orderedCut 0 ≤ orderedCut (-1) :=
          hminmax.1.trans hminmax.2
        rw [hRangePathEqIcc hba]
        exact hminmax
      have hkCompl : orderedCut k ∈
          (Set.range (Circle.path (orderedCut 0) (orderedCut (-1))))ᶜ := by
        rw [Circle.compl_range_path]
        · exact ⟨t, ht, htz⟩
        · exact (orderedCut.injective.ne (by
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_zero] at hv
            rw [hNegOneVal] at hv
            omega)).symm
      exact hkCompl hkReverse
    · have hjlt : j < finRotate n j :=
        (lt_finRotate_iff_ne_neg_one j).2 hj
      have hab : orderedCut j ≤ orderedCut (finRotate n j) :=
        orderedCut.monotone hjlt.le
      have hkIcc : orderedCut k ∈ Set.Icc (orderedCut j)
          (orderedCut (finRotate n j)) := by
        rw [← hRangePathEqIcc hab]
        exact ⟨t, htz⟩
      have hpathInj : Function.Injective
          (Circle.path (orderedCut j) (orderedCut (finRotate n j))) :=
        Circle.path_injective_of_ne (orderedCut.injective.ne (hRotateNe j).symm)
      have hkNeJ : k ≠ j := by
        intro hkj
        subst k
        have ht0 : t = 0 := hpathInj (by simpa using htz)
        exact ht.1.ne' ht0
      have hkNeRot : k ≠ finRotate n j := by
        intro hkj
        subst k
        have ht1 : t = 1 := hpathInj (by simpa using htz)
        exact ht.2.ne ht1
      have hjk : j < k := orderedCut.lt_iff_lt.mp <|
        lt_of_le_of_ne hkIcc.1 (fun h => hkNeJ (orderedCut.injective h.symm))
      have hkr : k < finRotate n j := orderedCut.lt_iff_lt.mp <|
        lt_of_le_of_ne hkIcc.2 (fun h => hkNeRot (orderedCut.injective h))
      have hjLastVal : (j : ℕ) ≠ n - 1 := by
        intro hval
        apply hj
        apply Fin.ext
        rw [hNegOneVal]
        exact hval
      have hjSuccLt : (j : ℕ) + 1 < n := by omega
      have hrotval : ((finRotate n j : Fin n) : ℕ) = (j : ℕ) + 1 := by
        rw [finRotate_apply]
        exact Fin.val_add_one_of_lt' hjSuccLt
      change (j : ℕ) < (k : ℕ) at hjk
      change (k : ℕ) < ((finRotate n j : Fin n) : ℕ) at hkr
      rw [hrotval] at hkr
      omega
  let arcPoint (j : Fin n) (t : unitInterval) : Point :=
    (frontierCircle.symm
      (Circle.path (orderedCut j) (orderedCut (finRotate n j)) t) : frontier U)
  have hArcPointFrontier (j : Fin n) (t : unitInterval) :
      arcPoint j t ∈ frontier U :=
    (frontierCircle.symm
      (Circle.path (orderedCut j) (orderedCut (finRotate n j)) t)).2
  have hArcPointNotBreakpoint (j : Fin n) {t : unitInterval}
      (ht : t ∈ Set.Ioo (0 : unitInterval) 1) : arcPoint j t ∉ breakpoints := by
    intro hbreak
    let x : frontier U :=
      frontierCircle.symm (Circle.path (orderedCut j) (orderedCut (finRotate n j)) t)
    have hxBoundaryBreak : x ∈ boundaryBreaks := by
      apply (mem_boundaryBreaks x).mpr
      exact hbreak
    have hxImage : frontierCircle x ∈ boundaryBreaks.image frontierCircle :=
      Finset.mem_image.mpr ⟨x, hxBoundaryBreak, rfl⟩
    have hxCut : Circle.path (orderedCut j) (orderedCut (finRotate n j)) t ∈
        cutDirections := by
      have : frontierCircle x ∈ cutDirections := by
        dsimp only [cutDirections]
        exact Finset.mem_union_left _ hxImage
      simpa only [x, frontierCircle.apply_symm_apply] using this
    exact Set.disjoint_left.mp (hOpenArcNoCut j) ⟨t, ht, rfl⟩ hxCut
  let arcMid : unitInterval := ⟨(2 : ℝ)⁻¹, by norm_num⟩
  have hArcMid : arcMid ∈ Set.Ioo (0 : unitInterval) 1 := by
    constructor
    · change (0 : ℝ) < (2 : ℝ)⁻¹
      norm_num
    · change (2 : ℝ)⁻¹ < (1 : ℝ)
      norm_num
  have hMidCover (j : Fin n) :
      ∃ s ∈ S, arcPoint j arcMid ∈ segment ℝ (p s) (q s) := by
    have hmem := hFrontierCover (hArcPointFrontier j arcMid)
    simp only [mem_iUnion] at hmem
    obtain ⟨s, hs, hseg⟩ := hmem
    exact ⟨s, by simpa using hs, hseg⟩
  let edgeCandidate : Fin n → β := fun j => Classical.choose (hMidCover j)
  have hEdgeCandidateMem (j : Fin n) : edgeCandidate j ∈ S :=
    (Classical.choose_spec (hMidCover j)).1
  have hMidMemCandidate (j : Fin n) :
      arcPoint j arcMid ∈ segment ℝ (p (edgeCandidate j)) (q (edgeCandidate j)) :=
    (Classical.choose_spec (hMidCover j)).2
  have hEdgeCandidateNe (j : Fin n) :
      p (edgeCandidate j) ≠ q (edgeCandidate j) :=
    hCandidateNondegenerateAt (hArcPointNotBreakpoint j hArcMid)
      (hEdgeCandidateMem j) (hMidMemCandidate j)
  let segmentUnion (T : Finset β) : Set Point :=
    ⋃ s ∈ (T : Set β), segment ℝ (p s) (q s)
  have mem_segmentUnion {T : Finset β} {x : Point} :
      x ∈ segmentUnion T ↔ ∃ s ∈ T, x ∈ segment ℝ (p s) (q s) := by
    simp only [segmentUnion, mem_iUnion]
    constructor
    · rintro ⟨s, hs, hx⟩
      exact ⟨s, by simpa using hs, hx⟩
    · rintro ⟨s, hs, hx⟩
      exact ⟨s, by simpa using hs, hx⟩
  have hSegmentClosed (s : β) : IsClosed (segment ℝ (p s) (q s)) := by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hSegmentUnionClosed (T : Finset β) : IsClosed (segmentUnion T) := by
    dsimp only [segmentUnion]
    exact isClosed_biUnion_finset fun s _ => hSegmentClosed s
  let sameCarrier (j : Fin n) : Finset β :=
    S.filter fun s => carrier s = carrier (edgeCandidate j)
  let otherCarrier (j : Fin n) : Finset β :=
    S.filter fun s => carrier s ≠ carrier (edgeCandidate j)
  have hArcPointContinuous (j : Fin n) : Continuous (arcPoint j) := by
    dsimp only [arcPoint]
    fun_prop
  have hInteriorArcCarrierUnion (j : Fin n) {t : unitInterval}
      (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
      arcPoint j t ∈ segmentUnion (sameCarrier j) := by
    let D : Set unitInterval := Set.Ioo 0 1
    let g : D → Point := fun u => arcPoint j (u : unitInterval)
    have hg : Continuous g := (hArcPointContinuous j).comp continuous_subtype_val
    let C : Set D := g ⁻¹' segmentUnion (sameCarrier j)
    have hCclosed : IsClosed C := (hSegmentUnionClosed _).preimage hg
    have hComplEq : Cᶜ = g ⁻¹' segmentUnion (otherCarrier j) := by
      ext u
      constructor
      · intro hu
        have hcover := hFrontierCover (hArcPointFrontier j (u : unitInterval))
        simp only [mem_iUnion] at hcover
        obtain ⟨s, hsSet, hsseg⟩ := hcover
        have hsS : s ∈ S := by simpa using hsSet
        have hsNe : carrier s ≠ carrier (edgeCandidate j) := by
          intro hsEq
          apply hu
          apply mem_segmentUnion.mpr
          refine ⟨s, ?_, hsseg⟩
          simp only [sameCarrier, Finset.mem_filter]
          exact ⟨hsS, hsEq⟩
        apply mem_segmentUnion.mpr
        refine ⟨s, ?_, hsseg⟩
        simp only [otherCarrier, Finset.mem_filter]
        exact ⟨hsS, hsNe⟩
      · intro huOther huSame
        obtain ⟨s, hsOther, hsseg⟩ := mem_segmentUnion.mp huOther
        obtain ⟨r, hrSame, hrseg⟩ := mem_segmentUnion.mp huSame
        have hsData : s ∈ S ∧ carrier s ≠ carrier (edgeCandidate j) := by
          simpa only [otherCarrier, Finset.mem_filter] using hsOther
        have hrData : r ∈ S ∧ carrier r = carrier (edgeCandidate j) := by
          simpa only [sameCarrier, Finset.mem_filter] using hrSame
        have hcar : carrier r = carrier s :=
          hCarrierUniqueAt (hArcPointNotBreakpoint j u.2)
            hrData.1 hsData.1 hrseg hsseg
        exact hsData.2 (hcar.symm.trans hrData.2)
    have hCopen : IsOpen C := by
      rw [← isClosed_compl_iff]
      rw [hComplEq]
      exact (hSegmentUnionClosed _).preimage hg
    letI : PreconnectedSpace D := Subtype.preconnectedSpace (by
      simpa only [D] using
        (isPreconnected_Ioo :
          IsPreconnected (Set.Ioo (0 : unitInterval) 1)))
    have hCne : C.Nonempty := by
      refine ⟨⟨arcMid, hArcMid⟩, ?_⟩
      apply mem_segmentUnion.mpr
      refine ⟨edgeCandidate j, ?_, hMidMemCandidate j⟩
      simp only [sameCarrier, Finset.mem_filter]
      exact ⟨hEdgeCandidateMem j, trivial⟩
    have hCuniv : C = Set.univ := IsClopen.eq_univ ⟨hCclosed, hCopen⟩ hCne
    have hu : (⟨t, ht⟩ : D) ∈ C := by
      rw [hCuniv]
      trivial
    exact hu
  have hSameCarrierUnionSubset (j : Fin n) :
      segmentUnion (sameCarrier j) ⊆ carrier (edgeCandidate j) := by
    intro x hx
    obtain ⟨s, hsSame, hxs⟩ := mem_segmentUnion.mp hx
    have hsData : s ∈ S ∧ carrier s = carrier (edgeCandidate j) := by
      simpa only [sameCarrier, Finset.mem_filter] using hsSame
    rw [← hsData.2]
    apply affineSegment_subset_affineSpan ℝ (p s) (q s)
    simpa only [affineSegment_eq_segment] using hxs
  let edgeDirection (j : Fin n) : Point :=
    q (edgeCandidate j) - p (edgeCandidate j)
  have hEdgeDirectionNe (j : Fin n) : edgeDirection j ≠ 0 := by
    simpa only [edgeDirection, sub_ne_zero] using (hEdgeCandidateNe j).symm
  have hEdgeDirectionInnerPos (j : Fin n) :
      0 < ⟪edgeDirection j, edgeDirection j⟫_ℝ :=
    real_inner_self_pos.mpr (hEdgeDirectionNe j)
  let edgeParam (j : Fin n) (x : Point) : ℝ :=
    ⟪x - p (edgeCandidate j), edgeDirection j⟫_ℝ /
      ⟪edgeDirection j, edgeDirection j⟫_ℝ
  have hEdgeParamContinuous (j : Fin n) : Continuous (edgeParam j) := by
    dsimp only [edgeParam]
    fun_prop
  have hEdgeParamLineMap (j : Fin n) (r : ℝ) :
      edgeParam j (AffineMap.lineMap (p (edgeCandidate j))
        (q (edgeCandidate j)) r) = r := by
    have hvec :
        AffineMap.lineMap (p (edgeCandidate j)) (q (edgeCandidate j)) r -
            p (edgeCandidate j) = r • edgeDirection j := by
      rw [AffineMap.lineMap_apply_module]
      dsimp only [edgeDirection]
      module
    dsimp only [edgeParam]
    rw [hvec, real_inner_smul_left]
    exact mul_div_cancel_right₀ r (hEdgeDirectionInnerPos j).ne'
  have hLineMapEdgeParam (j : Fin n) {x : Point}
      (hx : x ∈ carrier (edgeCandidate j)) :
      AffineMap.lineMap (p (edgeCandidate j)) (q (edgeCandidate j))
        (edgeParam j x) = x := by
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    rw [← hr, hEdgeParamLineMap]
  have hMemEdgeCandidateSegmentIff (j : Fin n) {x : Point}
      (hx : x ∈ carrier (edgeCandidate j)) :
      x ∈ segment ℝ (p (edgeCandidate j)) (q (edgeCandidate j)) ↔
        edgeParam j x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [segment_eq_image_lineMap]
    constructor
    · rintro ⟨r, hr, rfl⟩
      simpa only [hEdgeParamLineMap] using hr
    · intro hr
      exact ⟨edgeParam j x, hr, hLineMapEdgeParam j hx⟩
  have hInteriorArcCarrier (j : Fin n) {t : unitInterval}
      (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
      arcPoint j t ∈ carrier (edgeCandidate j) :=
    hSameCarrierUnionSubset j (hInteriorArcCarrierUnion j ht)
  have hInteriorArcParamNeZero (j : Fin n) {t : unitInterval}
      (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
      edgeParam j (arcPoint j t) ≠ 0 := by
    intro hzero
    have hline := hLineMapEdgeParam j (hInteriorArcCarrier j ht)
    rw [hzero, AffineMap.lineMap_apply_zero] at hline
    exact hArcPointNotBreakpoint j ht (hline ▸ hpBreakpoint (hEdgeCandidateMem j))
  have hInteriorArcParamNeOne (j : Fin n) {t : unitInterval}
      (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
      edgeParam j (arcPoint j t) ≠ 1 := by
    intro hone
    have hline := hLineMapEdgeParam j (hInteriorArcCarrier j ht)
    rw [hone, AffineMap.lineMap_apply_one] at hline
    exact hArcPointNotBreakpoint j ht (hline ▸ hqBreakpoint (hEdgeCandidateMem j))
  have hArcMidParamIoo (j : Fin n) :
      edgeParam j (arcPoint j arcMid) ∈ Set.Ioo (0 : ℝ) 1 := by
    have hmidIcc : edgeParam j (arcPoint j arcMid) ∈ Set.Icc (0 : ℝ) 1 :=
      (hMemEdgeCandidateSegmentIff j (hInteriorArcCarrier j hArcMid)).mp
        (hMidMemCandidate j)
    exact ⟨lt_of_le_of_ne hmidIcc.1
        (hInteriorArcParamNeZero j hArcMid).symm,
      lt_of_le_of_ne hmidIcc.2 (hInteriorArcParamNeOne j hArcMid)⟩
  have hInteriorArcParamIoo (j : Fin n) {t : unitInterval}
      (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
      edgeParam j (arcPoint j t) ∈ Set.Ioo (0 : ℝ) 1 := by
    let D : Set unitInterval := Set.Ioo 0 1
    let f : D → ℝ := fun u => edgeParam j (arcPoint j (u : unitInterval))
    have hf : Continuous f :=
      (hEdgeParamContinuous j).comp
        ((hArcPointContinuous j).comp continuous_subtype_val)
    letI : PreconnectedSpace D := Subtype.preconnectedSpace (by
      simpa only [D] using
        (isPreconnected_Ioo :
          IsPreconnected (Set.Ioo (0 : unitInterval) 1)))
    let m : D := ⟨arcMid, hArcMid⟩
    let u : D := ⟨t, ht⟩
    have hm : f m ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa only [f, m] using hArcMidParamIoo j
    have huPos : 0 < f u := by
      by_contra hpos
      have huLe : f u ≤ 0 := le_of_not_gt hpos
      obtain ⟨v, hv⟩ := intermediate_value_univ₂
        (a := u) (b := m) (f := f) (g := fun _ => (0 : ℝ))
        hf continuous_const huLe hm.1.le
      exact hInteriorArcParamNeZero j v.2 (by
        simpa only [f] using hv)
    have huLt : f u < 1 := by
      by_contra hlt
      have huGe : 1 ≤ f u := le_of_not_gt hlt
      obtain ⟨v, hv⟩ := intermediate_value_univ₂
        (a := m) (b := u) (f := f) (g := fun _ => (1 : ℝ))
        hf continuous_const hm.2.le huGe
      exact hInteriorArcParamNeOne j v.2 (by
        simpa only [f] using hv)
    constructor
    · simpa only [f, u] using huPos
    · simpa only [f, u] using huLt
  have hInteriorArcMemCandidate (j : Fin n) {t : unitInterval}
      (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
      arcPoint j t ∈ segment ℝ (p (edgeCandidate j)) (q (edgeCandidate j)) :=
    (hMemEdgeCandidateSegmentIff j (hInteriorArcCarrier j ht)).mpr
      ⟨(hInteriorArcParamIoo j ht).1.le, (hInteriorArcParamIoo j ht).2.le⟩
  have hClosureUnitIntervalIoo :
      closure (Set.Ioo (0 : unitInterval) 1) = Set.univ := by
    rw [closure_Ioo (by norm_num : (0 : unitInterval) ≠ 1)]
    ext t
    simp only [Set.mem_Icc, Set.mem_univ, iff_true]
    exact ⟨t.2.1, t.2.2⟩
  have hArcMemCandidate (j : Fin n) (t : unitInterval) :
      arcPoint j t ∈ segment ℝ (p (edgeCandidate j)) (q (edgeCandidate j)) := by
    let P : Set unitInterval := (arcPoint j) ⁻¹'
      segment ℝ (p (edgeCandidate j)) (q (edgeCandidate j))
    have hPclosed : IsClosed P :=
      (hSegmentClosed (edgeCandidate j)).preimage (hArcPointContinuous j)
    have hIooSubset : Set.Ioo (0 : unitInterval) 1 ⊆ P := by
      intro u hu
      exact hInteriorArcMemCandidate j hu
    have hClosureSubset : closure (Set.Ioo (0 : unitInterval) 1) ⊆ P :=
      closure_minimal hIooSubset hPclosed
    exact hClosureSubset (hClosureUnitIntervalIoo ▸ Set.mem_univ t)
  have hArcCarrier (j : Fin n) (t : unitInterval) :
      arcPoint j t ∈ carrier (edgeCandidate j) := by
    apply affineSegment_subset_affineSpan ℝ
      (p (edgeCandidate j)) (q (edgeCandidate j))
    simpa only [affineSegment_eq_segment] using hArcMemCandidate j t
  let arcParam (j : Fin n) (t : unitInterval) : ℝ :=
    edgeParam j (arcPoint j t)
  have hArcParamContinuous (j : Fin n) : Continuous (arcParam j) :=
    (hEdgeParamContinuous j).comp (hArcPointContinuous j)
  have hArcPointEqLineMap (j : Fin n) (t : unitInterval) :
      AffineMap.lineMap (p (edgeCandidate j)) (q (edgeCandidate j))
        (arcParam j t) = arcPoint j t := by
    simpa only [arcParam] using hLineMapEdgeParam j (hArcCarrier j t)
  have hArcPointInjective (j : Fin n) : Function.Injective (arcPoint j) := by
    intro t u htu
    have hsub : frontierCircle.symm
          (Circle.path (orderedCut j) (orderedCut (finRotate n j)) t) =
        frontierCircle.symm
          (Circle.path (orderedCut j) (orderedCut (finRotate n j)) u) :=
      Subtype.ext htu
    have hpath := frontierCircle.symm.injective hsub
    exact Circle.path_injective_of_ne
      (orderedCut.injective.ne (hRotateNe j).symm) hpath
  have hArcParamInjective (j : Fin n) : Function.Injective (arcParam j) := by
    intro t u htu
    apply hArcPointInjective j
    rw [← hArcPointEqLineMap j t, ← hArcPointEqLineMap j u, htu]
  have hArcParamRange (j : Fin n) :
      Set.range (arcParam j) = segment ℝ (arcParam j 0) (arcParam j 1) := by
    rcases (hArcParamContinuous j).strictMono_of_inj_boundedOrder'
        (hArcParamInjective j) with hmono | hanti
    · have h01 : arcParam j 0 ≤ arcParam j 1 :=
        hmono.monotone (by norm_num)
      rw [segment_eq_Icc h01]
      apply subset_antisymm
      · rintro y ⟨t, rfl⟩
        exact ⟨hmono.monotone t.2.1, hmono.monotone t.2.2⟩
      · exact intermediate_value_univ 0 1 (hArcParamContinuous j)
    · have h10 : arcParam j 1 ≤ arcParam j 0 :=
        hanti.antitone (by norm_num)
      rw [segment_symm, segment_eq_Icc h10]
      apply subset_antisymm
      · rintro y ⟨t, rfl⟩
        exact ⟨hanti.antitone t.2.2, hanti.antitone t.2.1⟩
      · exact intermediate_value_univ 1 0 (hArcParamContinuous j)
  have hArcPointZero (j : Fin n) : arcPoint j 0 = F j := by
    dsimp only [arcPoint, F]
    simp
  have hArcPointOne (j : Fin n) : arcPoint j 1 = F (finRotate n j) := by
    dsimp only [arcPoint, F]
    simp
  have hArcRange (j : Fin n) :
      Set.range (arcPoint j) = segment ℝ (F j) (F (finRotate n j)) := by
    let L : ℝ →ᵃ[ℝ] Point :=
      AffineMap.lineMap (p (edgeCandidate j)) (q (edgeCandidate j))
    have hRangeMap : Set.range (arcPoint j) = L '' Set.range (arcParam j) := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨arcParam j t, ⟨t, rfl⟩, by
          simpa only [L] using hArcPointEqLineMap j t⟩
      · rintro ⟨r, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, by simpa only [L] using (hArcPointEqLineMap j t).symm⟩
    rw [hRangeMap, hArcParamRange]
    rw [image_segment]
    simp only [L, hArcPointEqLineMap, hArcPointZero, hArcPointOne]
  have hFNondegenerate : F.HasNondegenerateEdges := by
    intro j
    exact hFInjective.ne (hRotateNe j).symm
  let source : Fin n → ι := fun j => candidateSource (edgeCandidate j)
  have hEdgeFrontierU (j : Fin n) : F.edgeSet ℝ j ⊆ frontier U := by
    rw [Polygon.edgeSet, affineSegment_eq_segment, ← hArcRange]
    rintro x ⟨t, rfl⟩
    exact hArcPointFrontier j t
  have hEdgeSource (j : Fin n) :
      source j ∈ I ∧ F.edgeSet ℝ j ⊆ frontier (A (source j)) := by
    have hs := hCandidateSource (edgeCandidate j) (hEdgeCandidateMem j)
    refine ⟨by simpa only [source] using hs.1, ?_⟩
    rw [Polygon.edgeSet, affineSegment_eq_segment]
    rw [← hArcRange]
    rintro x ⟨t, rfl⟩
    have hsSubset : segment ℝ (p (edgeCandidate j)) (q (edgeCandidate j)) ⊆
        frontier (A (source j)) := by
      simpa only [source] using hs.2
    exact hsSubset (hArcMemCandidate j t)
  have hBoundarySubset : F.boundary ℝ ⊆ frontier U := by
    intro x hx
    simp only [Polygon.boundary, mem_iUnion] at hx
    obtain ⟨j, hxj⟩ := hx
    exact hEdgeFrontierU j hxj
  have hArgOne : Complex.arg (((1 : Circle) : ℂ)) = 0 := by
    norm_num
  have hArgNegOne : Complex.arg (((-1 : Circle) : ℂ)) = Real.pi := by
    norm_num
  have hArgCircleI : Complex.arg ((circleI : Circle) : ℂ) = Real.pi / 2 := by
    norm_num [circleI]
  have hArgNegCircleI : Complex.arg ((-circleI : Circle) : ℂ) = -Real.pi / 2 := by
    change Complex.arg (-Complex.I) = -Real.pi / 2
    simpa only [neg_div] using Complex.arg_neg_I
  have hOneCut : (1 : Circle) ∈ cutDirections :=
    hCanonicalCutsSubset (by simp [canonicalCuts])
  have hNegOneCut : (-1 : Circle) ∈ cutDirections :=
    hCanonicalCutsSubset (by simp [canonicalCuts])
  have hCircleICut : circleI ∈ cutDirections :=
    hCanonicalCutsSubset (by simp [canonicalCuts])
  have hNegCircleICut : -circleI ∈ cutDirections := by
    dsimp only [cutDirections, quadrantCuts]
    exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hNoCutStrictBetween (j : Fin n) (hj : j ≠ -1) {z : Circle}
      (hz : z ∈ cutDirections) (hjz : orderedCut j < z)
      (hzr : z < orderedCut (finRotate n j)) : False := by
    have hzRange : z ∈ Set.range orderedCut := by
      rw [Finset.range_orderEmbOfFin cutDirections rfl]
      exact hz
    obtain ⟨k, rfl⟩ := hzRange
    have hjk : j < k := orderedCut.lt_iff_lt.mp hjz
    have hkr : k < finRotate n j := orderedCut.lt_iff_lt.mp hzr
    have hjLastVal : (j : ℕ) ≠ n - 1 := by
      intro hval
      apply hj
      apply Fin.ext
      rw [hNegOneVal]
      exact hval
    have hjSuccLt : (j : ℕ) + 1 < n := by omega
    have hrotval : ((finRotate n j : Fin n) : ℕ) = (j : ℕ) + 1 := by
      rw [finRotate_apply]
      exact Fin.val_add_one_of_lt' hjSuccLt
    change (j : ℕ) < (k : ℕ) at hjk
    change (k : ℕ) < ((finRotate n j : Fin n) : ℕ) at hkr
    rw [hrotval] at hkr
    omega
  have hCircleArcCover :
      (⋃ j : Fin n,
        Set.range (Circle.path (orderedCut j) (orderedCut (finRotate n j)))) =
          Set.univ := by
    have hZeroNeNegOne : (0 : Fin n) ≠ -1 := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_zero] at hv
      rw [hNegOneVal] at hv
      omega
    have hEndNe : orderedCut 0 ≠ orderedCut (-1) :=
      orderedCut.injective.ne hZeroNeNegOne
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hzWhole : z ∈
        Set.range (Circle.path (orderedCut 0) (orderedCut (-1))) ∪
          Set.range (Circle.path (orderedCut (-1)) (orderedCut 0)) := by
      rw [Circle.range_path_union_range_path hEndNe]
      trivial
    rcases hzWhole with hzLinear | hzWrap
    · have hzIcc : z ∈ Set.Icc (orderedCut 0) (orderedCut (-1)) := by
        rw [← hRangePathEqIcc
          (orderedCut.monotone (Fin.zero_le (-1 : Fin n)))]
        exact hzLinear
      let T : Finset (Fin n) := Finset.univ.filter fun j => orderedCut j ≤ z
      have hTne : T.Nonempty := by
        refine ⟨0, ?_⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hzIcc.1
      obtain ⟨j, hjT, hjMax⟩ := Finset.exists_max_image T id hTne
      have hjLower : orderedCut j ≤ z := by
        simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hjT
      by_cases hjLast : j = -1
      · subst j
        refine ⟨-1, ?_⟩
        have hzEq : z = orderedCut (-1) := le_antisymm hzIcc.2 hjLower
        rw [hzEq]
        exact ⟨0, by simp⟩
      · have hjlt : j < finRotate n j :=
          (lt_finRotate_iff_ne_neg_one j).2 hjLast
        have hzUpper : z ≤ orderedCut (finRotate n j) := by
          by_contra hnot
          have hrotLower : orderedCut (finRotate n j) ≤ z :=
            (lt_of_not_ge hnot).le
          have hrotT : finRotate n j ∈ T := by
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hrotLower
          have hmax := hjMax (finRotate n j) hrotT
          change finRotate n j ≤ j at hmax
          exact (not_le_of_gt hjlt) hmax
        refine ⟨j, ?_⟩
        rw [hRangePathEqIcc (orderedCut.monotone hjlt.le)]
        exact ⟨hjLower, hzUpper⟩
    · refine ⟨-1, ?_⟩
      have hrot : finRotate n (-1) = 0 := by
        rw [finRotate_apply]
        simp
      rw [hrot]
      exact hzWrap
  have hBoundarySuperset : frontier U ⊆ F.boundary ℝ := by
    intro x hx
    let ξ : frontier U := ⟨x, hx⟩
    have hz : frontierCircle ξ ∈
        ⋃ j : Fin n,
          Set.range (Circle.path (orderedCut j) (orderedCut (finRotate n j))) := by
      rw [hCircleArcCover]
      trivial
    simp only [Set.mem_iUnion] at hz
    obtain ⟨j, t, ht⟩ := hz
    have hxt : arcPoint j t = x := by
      have hsub : frontierCircle.symm
          (Circle.path (orderedCut j) (orderedCut (finRotate n j)) t) = ξ := by
        apply frontierCircle.injective
        simpa only [frontierCircle.apply_symm_apply] using ht
      exact congrArg Subtype.val hsub
    simp only [Polygon.boundary, Set.mem_iUnion]
    refine ⟨j, ?_⟩
    rw [Polygon.edgeSet, affineSegment_eq_segment, ← hArcRange]
    exact ⟨t, hxt⟩
  have hBoundary : F.boundary ℝ = frontier U :=
    Set.Subset.antisymm hBoundarySubset hBoundarySuperset
  have hCircleArcIntersection : ∀ j k : Fin n, j ≠ k →
      Set.range (Circle.path (orderedCut j) (orderedCut (finRotate n j))) ∩
          Set.range (Circle.path (orderedCut k) (orderedCut (finRotate n k))) =
        ({orderedCut j, orderedCut (finRotate n j)} : Set Circle) ∩
          ({orderedCut k, orderedCut (finRotate n k)} : Set Circle) := by
    have hZeroNeNegOne : (0 : Fin n) ≠ -1 := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_zero] at hv
      rw [hNegOneVal] at hv
      omega
    have hEndNe : orderedCut 0 ≠ orderedCut (-1) :=
      orderedCut.injective.ne hZeroNeNegOne
    have hRotateVal {j : Fin n} (hj : j ≠ -1) :
        ((finRotate n j : Fin n) : ℕ) = (j : ℕ) + 1 := by
      have hjLastVal : (j : ℕ) ≠ n - 1 := by
        intro hval
        apply hj
        apply Fin.ext
        rw [hNegOneVal]
        exact hval
      have hjSuccLt : (j : ℕ) + 1 < n := by omega
      rw [finRotate_apply]
      exact Fin.val_add_one_of_lt' hjSuccLt
    have hInteriorBounds (j : Fin n) (hj : j ≠ -1) {x : Circle}
        (hx : x ∈ Circle.path (orderedCut j) (orderedCut (finRotate n j)) ''
          Set.Ioo (0 : unitInterval) 1) :
        orderedCut j < x ∧ x < orderedCut (finRotate n j) := by
      obtain ⟨t, ht, rfl⟩ := hx
      have hjlt : j < finRotate n j :=
        (lt_finRotate_iff_ne_neg_one j).2 hj
      have hpathNe : orderedCut j ≠ orderedCut (finRotate n j) :=
        orderedCut.injective.ne (ne_of_lt hjlt)
      have hpathInj := Circle.path_injective_of_ne hpathNe
      have hIcc :
          Circle.path (orderedCut j) (orderedCut (finRotate n j)) t ∈
            Set.Icc (orderedCut j) (orderedCut (finRotate n j)) := by
        rw [← hRangePathEqIcc (orderedCut.monotone hjlt.le)]
        exact ⟨t, rfl⟩
      constructor
      · apply lt_of_le_of_ne hIcc.1
        intro heq
        have ht0 : (0 : unitInterval) = t := hpathInj (by simpa using heq)
        exact ht.1.ne ht0
      · apply lt_of_le_of_ne hIcc.2
        intro heq
        have ht1 : t = (1 : unitInterval) := hpathInj (by simpa using heq)
        exact ht.2.ne ht1
    have hInteriorGlobal {j : Fin n} (hj : j ≠ -1) {x : Circle}
        (hx : x ∈ Circle.path (orderedCut j) (orderedCut (finRotate n j)) ''
          Set.Ioo (0 : unitInterval) 1) :
        x ∈ Set.range (Circle.path (orderedCut 0) (orderedCut (-1))) := by
      have hb := hInteriorBounds j hj hx
      rw [hRangePathEqIcc (orderedCut.monotone (Fin.zero_le (-1 : Fin n)))]
      constructor
      · exact (orderedCut.monotone (Fin.zero_le j)).trans hb.1.le
      · apply hb.2.le.trans
        apply orderedCut.monotone
        change ((finRotate n j : Fin n) : ℕ) ≤ ((-1 : Fin n) : ℕ)
        rw [hNegOneVal]
        omega
    have hInteriorDisjoint {j k : Fin n} (hjk : j ≠ k) :
        Disjoint
          (Circle.path (orderedCut j) (orderedCut (finRotate n j)) ''
            Set.Ioo (0 : unitInterval) 1)
          (Circle.path (orderedCut k) (orderedCut (finRotate n k)) ''
            Set.Ioo (0 : unitInterval) 1) := by
      rw [Set.disjoint_left]
      intro x hxj hxk
      by_cases hj : j = -1
      · subst j
        have hk : k ≠ -1 := by
          intro hk
          exact hjk hk.symm
        have hxComp : x ∈
            (Set.range (Circle.path (orderedCut 0) (orderedCut (-1))))ᶜ := by
          rw [Circle.compl_range_path hEndNe]
          have hrot : finRotate n (-1) = 0 := by
            rw [finRotate_apply]
            simp
          rw [hrot] at hxj
          exact hxj
        exact hxComp (hInteriorGlobal hk hxk)
      · by_cases hk : k = -1
        · subst k
          have hxComp : x ∈
              (Set.range (Circle.path (orderedCut 0) (orderedCut (-1))))ᶜ := by
            rw [Circle.compl_range_path hEndNe]
            have hrot : finRotate n (-1) = 0 := by
              rw [finRotate_apply]
              simp
            rw [hrot] at hxk
            exact hxk
          exact hxComp (hInteriorGlobal hj hxj)
        · have hbj := hInteriorBounds j hj hxj
          have hbk := hInteriorBounds k hk hxk
          rcases lt_or_gt_of_ne hjk with hjklt | hkjlt
          · have hrot_le : finRotate n j ≤ k := by
              change ((finRotate n j : Fin n) : ℕ) ≤ (k : ℕ)
              rw [hRotateVal hj]
              change (j : ℕ) < (k : ℕ) at hjklt
              omega
            have hcutLe : orderedCut (finRotate n j) ≤ orderedCut k :=
              orderedCut.monotone hrot_le
            exact (not_lt_of_ge (hcutLe.trans hbk.1.le)) hbj.2
          · have hrot_le : finRotate n k ≤ j := by
              change ((finRotate n k : Fin n) : ℕ) ≤ (j : ℕ)
              rw [hRotateVal hk]
              change (k : ℕ) < (j : ℕ) at hkjlt
              omega
            have hcutLe : orderedCut (finRotate n k) ≤ orderedCut j :=
              orderedCut.monotone hrot_le
            exact (not_lt_of_ge (hcutLe.trans hbj.1.le)) hbk.2
    have hRangeEndpointOrInterior (j : Fin n) {x : Circle}
        (hx : x ∈ Set.range
          (Circle.path (orderedCut j) (orderedCut (finRotate n j)))) :
        x ∈ ({orderedCut j, orderedCut (finRotate n j)} : Set Circle) ∨
          x ∈ Circle.path (orderedCut j) (orderedCut (finRotate n j)) ''
            Set.Ioo (0 : unitInterval) 1 := by
      obtain ⟨t, rfl⟩ := hx
      by_cases ht0 : t = 0
      · left
        subst t
        simp
      by_cases ht1 : t = 1
      · left
        subst t
        simp
      · right
        refine ⟨t, ?_, rfl⟩
        exact ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
          lt_of_le_of_ne t.2.2 ht1⟩
    have hEndpointIsCut (j : Fin n) {x : Circle}
        (hx : x ∈ ({orderedCut j, orderedCut (finRotate n j)} : Set Circle)) :
        x ∈ cutDirections := by
      rcases hx with (rfl | rfl)
      · exact hOrderedCutMem j
      · exact hOrderedCutMem (finRotate n j)
    have hEndpointsSubsetRange (j : Fin n) :
        ({orderedCut j, orderedCut (finRotate n j)} : Set Circle) ⊆
          Set.range (Circle.path (orderedCut j) (orderedCut (finRotate n j))) := by
      intro x hx
      rcases hx with (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    intro j k hjk
    apply Set.Subset.antisymm
    · rintro x ⟨hxj, hxk⟩
      rcases hRangeEndpointOrInterior j hxj with hxjEnd | hxjInt
      · refine ⟨hxjEnd, ?_⟩
        rcases hRangeEndpointOrInterior k hxk with hxkEnd | hxkInt
        · exact hxkEnd
        · exact False.elim
            (Set.disjoint_left.mp (hOpenArcNoCut k) hxkInt
              (hEndpointIsCut j hxjEnd))
      · rcases hRangeEndpointOrInterior k hxk with hxkEnd | hxkInt
        · exact False.elim
            (Set.disjoint_left.mp (hOpenArcNoCut j) hxjInt
              (hEndpointIsCut k hxkEnd))
        · exact False.elim
            (Set.disjoint_left.mp (hInteriorDisjoint hjk) hxjInt hxkInt)
    · rintro x ⟨hxj, hxk⟩
      exact ⟨hEndpointsSubsetRange j hxj, hEndpointsSubsetRange k hxk⟩
  have hEdgeIntersection : ∀ j k : Fin n, j ≠ k →
      F.edgeSet ℝ j ∩ F.edgeSet ℝ k =
        MathLab.PolygonRearrangement.edgeEndpoints F j ∩
          MathLab.PolygonRearrangement.edgeEndpoints F k := by
    have hEndpointMemEdge (j : Fin n) {x : Point}
        (hx : x ∈ MathLab.PolygonRearrangement.edgeEndpoints F j) :
        x ∈ F.edgeSet ℝ j := by
      rcases hx with (rfl | rfl)
      · exact left_mem_affineSegment ℝ _ _
      · exact right_mem_affineSegment ℝ _ _
    intro j k hjk
    apply Set.Subset.antisymm
    · rintro x ⟨hxj, hxk⟩
      have hxjRange : x ∈ Set.range (arcPoint j) := by
        rw [hArcRange]
        simpa only [Polygon.edgeSet, affineSegment_eq_segment] using hxj
      have hxkRange : x ∈ Set.range (arcPoint k) := by
        rw [hArcRange]
        simpa only [Polygon.edgeSet, affineSegment_eq_segment] using hxk
      obtain ⟨t, ht⟩ := hxjRange
      obtain ⟨u, hu⟩ := hxkRange
      have hpathEq :
          Circle.path (orderedCut j) (orderedCut (finRotate n j)) t =
            Circle.path (orderedCut k) (orderedCut (finRotate n k)) u := by
        apply frontierCircle.symm.injective
        apply Subtype.ext
        exact ht.trans hu.symm
      have hzEnds :
          Circle.path (orderedCut j) (orderedCut (finRotate n j)) t ∈
            ({orderedCut j, orderedCut (finRotate n j)} : Set Circle) ∩
              ({orderedCut k, orderedCut (finRotate n k)} : Set Circle) := by
        rw [← hCircleArcIntersection j k hjk]
        exact ⟨⟨t, rfl⟩, ⟨u, hpathEq.symm⟩⟩
      constructor
      · rcases hzEnds.1 with hjLeft | hjRight
        · left
          have harc : arcPoint j t = F j := by
            dsimp only [arcPoint, F]
            rw [hjLeft]
          exact ht.symm.trans harc
        · right
          have harc : arcPoint j t = F (finRotate n j) := by
            dsimp only [arcPoint, F]
            rw [hjRight]
          exact ht.symm.trans harc
      · have hkEnds :
            Circle.path (orderedCut k) (orderedCut (finRotate n k)) u ∈
              ({orderedCut k, orderedCut (finRotate n k)} : Set Circle) := by
          rw [← hpathEq]
          exact hzEnds.2
        rcases hkEnds with hkLeft | hkRight
        · left
          have harc : arcPoint k u = F k := by
            dsimp only [arcPoint, F]
            rw [hkLeft]
          exact hu.symm.trans harc
        · right
          have harc : arcPoint k u = F (finRotate n k) := by
            dsimp only [arcPoint, F]
            rw [hkRight]
          exact hu.symm.trans harc
    · rintro x ⟨hxj, hxk⟩
      exact ⟨hEndpointMemEdge j hxj, hEndpointMemEdge k hxk⟩
  have hOrderedCutLastEqNegOne : orderedCut (-1) = (-1 : Circle) := by
    apply le_antisymm
    · change Complex.arg ((orderedCut (-1) : Circle) : ℂ) ≤
        Complex.arg (((-1 : Circle) : ℂ))
      rw [hArgNegOne]
      exact Complex.arg_le_pi _
    · have hnegRange : (-1 : Circle) ∈ Set.range orderedCut := by
        rw [Finset.range_orderEmbOfFin cutDirections rfl]
        exact hNegOneCut
      obtain ⟨k, hk⟩ := hnegRange
      rw [← hk]
      apply orderedCut.monotone
      change (k : ℕ) ≤ ((-1 : Fin n) : ℕ)
      rw [hNegOneVal]
      omega
  have hOrderedCutZeroLeNegCircleI : orderedCut 0 ≤ -circleI := by
    have hnegIRange : -circleI ∈ Set.range orderedCut := by
      rw [Finset.range_orderEmbOfFin cutDirections rfl]
      exact hNegCircleICut
    obtain ⟨k, hk⟩ := hnegIRange
    rw [← hk]
    exact orderedCut.monotone (Fin.zero_le k)
  have hNonwrapArgDiffLe (j : Fin n) (hj : j ≠ -1) :
      Complex.arg ((orderedCut (finRotate n j) : Circle) : ℂ) -
          Complex.arg ((orderedCut j : Circle) : ℂ) ≤ Real.pi / 2 := by
    have hjlt : j < finRotate n j :=
      (lt_finRotate_iff_ne_neg_one j).2 hj
    have habCircle : orderedCut j < orderedCut (finRotate n j) :=
      orderedCut.strictMono hjlt
    have habArg : Complex.arg ((orderedCut j : Circle) : ℂ) <
        Complex.arg ((orderedCut (finRotate n j) : Circle) : ℂ) := by
      exact habCircle
    by_contra hgapNot
    have hgap : Real.pi / 2 <
        Complex.arg ((orderedCut (finRotate n j) : Circle) : ℂ) -
          Complex.arg ((orderedCut j : Circle) : ℂ) := lt_of_not_ge hgapNot
    have haLower := Complex.neg_pi_lt_arg ((orderedCut j : Circle) : ℂ)
    have hbUpper := Complex.arg_le_pi ((orderedCut (finRotate n j) : Circle) : ℂ)
    by_cases haNegI :
        Complex.arg ((orderedCut j : Circle) : ℂ) < -Real.pi / 2
    · have hjq : orderedCut j < -circleI := by
        change Complex.arg ((orderedCut j : Circle) : ℂ) <
          Complex.arg ((-circleI : Circle) : ℂ)
        rw [hArgNegCircleI]
        exact haNegI
      have hqb : -circleI < orderedCut (finRotate n j) := by
        change Complex.arg ((-circleI : Circle) : ℂ) <
          Complex.arg ((orderedCut (finRotate n j) : Circle) : ℂ)
        rw [hArgNegCircleI]
        nlinarith [Real.pi_pos]
      exact hNoCutStrictBetween j hj hNegCircleICut hjq hqb
    · have haGeNegI : -Real.pi / 2 ≤
          Complex.arg ((orderedCut j : Circle) : ℂ) := le_of_not_gt haNegI
      by_cases haZero : Complex.arg ((orderedCut j : Circle) : ℂ) < 0
      · have hjq : orderedCut j < (1 : Circle) := by
          change Complex.arg ((orderedCut j : Circle) : ℂ) <
            Complex.arg (((1 : Circle) : ℂ))
          rw [hArgOne]
          exact haZero
        have hqb : (1 : Circle) < orderedCut (finRotate n j) := by
          change Complex.arg (((1 : Circle) : ℂ)) <
            Complex.arg ((orderedCut (finRotate n j) : Circle) : ℂ)
          rw [hArgOne]
          nlinarith
        exact hNoCutStrictBetween j hj hOneCut hjq hqb
      · have haGeZero : 0 ≤
            Complex.arg ((orderedCut j : Circle) : ℂ) := le_of_not_gt haZero
        by_cases haI : Complex.arg ((orderedCut j : Circle) : ℂ) < Real.pi / 2
        · have hjq : orderedCut j < circleI := by
            change Complex.arg ((orderedCut j : Circle) : ℂ) <
              Complex.arg ((circleI : Circle) : ℂ)
            rw [hArgCircleI]
            exact haI
          have hqb : circleI < orderedCut (finRotate n j) := by
            change Complex.arg ((circleI : Circle) : ℂ) <
              Complex.arg ((orderedCut (finRotate n j) : Circle) : ℂ)
            rw [hArgCircleI]
            nlinarith
          exact hNoCutStrictBetween j hj hCircleICut hjq hqb
        · have haGeI : Real.pi / 2 ≤
              Complex.arg ((orderedCut j : Circle) : ℂ) := le_of_not_gt haI
          nlinarith [Real.pi_pos]
  have hAngleDiffLe (j : Fin n) :
      Circle.angleDiff (orderedCut j) (orderedCut (finRotate n j)) ≤
        Real.pi / 2 := by
    by_cases hj : j = -1
    · subst j
      have hrot : finRotate n (-1) = 0 := by
        rw [finRotate_apply]
        simp
      rw [hrot, hOrderedCutLastEqNegOne]
      have hbArg : Complex.arg ((orderedCut 0 : Circle) : ℂ) ≤ -Real.pi / 2 := by
        have hle := hOrderedCutZeroLeNegCircleI
        change Complex.arg ((orderedCut 0 : Circle) : ℂ) ≤
          Complex.arg ((-circleI : Circle) : ℂ) at hle
        rwa [hArgNegCircleI] at hle
      have hnot : ¬ Complex.arg (((-1 : Circle) : ℂ)) ≤
          Complex.arg ((orderedCut 0 : Circle) : ℂ) := by
        rw [hArgNegOne]
        nlinarith [Real.pi_pos]
      have hnotPi : ¬ Real.pi ≤
          Complex.arg ((orderedCut 0 : Circle) : ℂ) := by
        simpa only [hArgNegOne] using hnot
      simp only [Circle.angleDiff, hArgNegOne, if_neg hnotPi]
      nlinarith
    · have hjlt : j < finRotate n j :=
        (lt_finRotate_iff_ne_neg_one j).2 hj
      have habArg : Complex.arg ((orderedCut j : Circle) : ℂ) ≤
          Complex.arg ((orderedCut (finRotate n j) : Circle) : ℂ) := by
        exact orderedCut.monotone hjlt.le
      simp only [Circle.angleDiff, if_pos habArg]
      exact hNonwrapArgDiffLe j hj
  have hSinAngleDiffPos (j : Fin n) :
      0 < Real.sin (Circle.angleDiff (orderedCut j)
        (orderedCut (finRotate n j))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact Circle.angleDiff_pos
        (orderedCut.injective.ne (hRotateNe j).symm)
    · exact (hAngleDiffLe j).trans_lt (half_lt_self Real.pi_pos)
  have hPlaneComplexDet (u v : Point) :
      MathLab.PlanarArea.det2 u v =
        (star (planeComplex u) * planeComplex v).im := by
    dsimp only [planeComplex]
    rw [Complex.orthonormalBasisOneI_repr_symm_apply,
      Complex.orthonormalBasisOneI_repr_symm_apply]
    simp only [MathLab.PlanarArea.det2, Complex.mul_re, Complex.mul_im,
      Complex.star_def,
      Complex.conj_re,
      Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, zero_add, neg_mul]
    ring
  have hCircleDirectionVertex (j : Fin n) :
      circleDirection (frontierCircle.symm (orderedCut j)) = orderedCut j := by
    change frontierCircle (frontierCircle.symm (orderedCut j)) = orderedCut j
    exact frontierCircle.apply_symm_apply (orderedCut j)
  have hPlaneDirectionVertex (j : Fin n) :
      planeComplex (direction (frontierCircle.symm (orderedCut j)) : Point) =
        ((orderedCut j : Circle) : ℂ) := by
    exact congrArg Subtype.val (hCircleDirectionVertex j)
  have hConjMulAngleDiff (a b : Circle) :
      star (a : ℂ) * (b : ℂ) =
        ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
    have hab := congrArg Subtype.val
      (Circle.exp_angleDiff_mul (x := a) (y := b))
    rw [← hab]
    calc
      star (a : ℂ) *
          (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) * (a : ℂ)) =
          (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) *
            (star (a : ℂ) * (a : ℂ))) := by ring
      _ = ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        rw [Circle.norm_coe]
        norm_num
  have hNormalizedDet (j : Fin n) :
      MathLab.PlanarArea.det2
          (direction (frontierCircle.symm (orderedCut j)) : Point)
          (direction (frontierCircle.symm (orderedCut (finRotate n j))) : Point) =
        Real.sin (Circle.angleDiff (orderedCut j)
          (orderedCut (finRotate n j))) := by
    rw [hPlaneComplexDet, hPlaneDirectionVertex, hPlaneDirectionVertex,
      hConjMulAngleDiff]
    simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.cos_ofReal_im, Complex.cos_ofReal_re,
      Complex.sin_ofReal_im, Complex.sin_ofReal_re, zero_mul, zero_add,
      add_zero, mul_one]
  have hFNeCenter (j : Fin n) : F j ≠ o := by
    intro hjo
    apply hoNotFrontier
    have hjFrontier := (frontierCircle.symm (orderedCut j)).2
    change (frontierCircle.symm (orderedCut j) : Point) = o at hjo
    simpa only [hjo] using hjFrontier
  have hRadialDet (j : Fin n) :
      0 < MathLab.PlanarArea.det2 (F j - o) (F (finRotate n j) - o) := by
    let x : Point := F j - o
    let y : Point := F (finRotate n j) - o
    have hx : x ≠ 0 := by
      simpa only [x, sub_ne_zero] using hFNeCenter j
    have hy : y ≠ 0 := by
      simpa only [y, sub_ne_zero] using hFNeCenter (finRotate n j)
    have hxInvPos : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
    have hyInvPos : 0 < ‖y‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hy)
    have hscaled : 0 < MathLab.PlanarArea.det2 (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) := by
      rw [hNormalizedDet]
      exact hSinAngleDiffPos j
    have hdetScale :
        MathLab.PlanarArea.det2 (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) =
          (‖x‖⁻¹ * ‖y‖⁻¹) * MathLab.PlanarArea.det2 x y := by
      simp only [MathLab.PlanarArea.det2, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [hdetScale] at hscaled
    have hdetPos : 0 < MathLab.PlanarArea.det2 x y :=
      pos_of_mul_pos_right hscaled (mul_pos hxInvPos hyInvPos).le
    simpa only [x, y] using hdetPos
  exact ⟨n, F, source, hn3, hFInjective, hFNondegenerate,
    hEdgeIntersection, hBoundary, hEdgeSource, hRadialDet⟩

/-- **FINITE COMMON-INTERIOR RADIAL BOUNDARY ARRANGEMENT.**  The frontier of
a finite family of convex polygons sharing an interior point can be
subdivided into a counterclockwise cyclic list of nonradial segment atoms.
Every emitted atom retains one source member whose frontier contains it.  The
strict radial determinant is the construction-level orientation datum; the
ordinary-region and radial-fan consequences are deliberately not bundled into
this statement. -/
private theorem exists_ccwRadialBoundaryAtoms_iUnion_polygonalConvex_of_common_interior
    {ι : Type*} (I : Finset ι) (hIne : I.Nonempty) (A : ι → Set Point) (o : Point)
    (hAcv : ∀ i ∈ I, Convex ℝ (A i))
    (hApoly : ∀ i ∈ I, IsPolygonalConvex (A i))
    (ho : ∀ i ∈ I, o ∈ interior (A i)) :
    ∃ (n : ℕ) (F : Polygon Point n) (source : Fin n → ι),
      3 ≤ n ∧
      Function.Injective F.vertices ∧
      F.HasNondegenerateEdges ∧
      (∀ j k : Fin n, j ≠ k →
        F.edgeSet ℝ j ∩ F.edgeSet ℝ k =
          MathLab.PolygonRearrangement.edgeEndpoints F j ∩
            MathLab.PolygonRearrangement.edgeEndpoints F k) ∧
      F.boundary ℝ = frontier (⋃ i ∈ (I : Set ι), A i) ∧
      (∀ j : Fin n,
        source j ∈ I ∧ F.edgeSet ℝ j ⊆ frontier (A (source j))) ∧
      ∀ j : Fin n,
        0 < MathLab.PlanarArea.det2 (F j - o) (F (finRotate n j) - o) := by
  classical
  /- A first construction ingredient: the frontier of each full-dimensional
  finite hull is covered by the finitely many segments joining pairs of its
  listed generators.  We prove this locally so that the audited arrangement
  statement remains the only public proof boundary. -/
  have hFrontierFiniteHull (W : Finset Point)
      (hInt : (interior (convexHull ℝ (W : Set Point))).Nonempty) :
      ∀ x ∈ frontier (convexHull ℝ (W : Set Point)),
        ∃ p ∈ W, ∃ q ∈ W,
          x ∈ segment ℝ p q ∧ segment ℝ p q ⊆
            frontier (convexHull ℝ (W : Set Point)) := by
    intro x hx
    have hCclosed : IsClosed (convexHull ℝ (W : Set Point)) :=
      W.finite_toSet.isCompact_convexHull ℝ |>.isClosed
    have hxC : x ∈ convexHull ℝ (W : Set Point) := by
      have := frontier_subset_closure hx
      rwa [hCclosed.closure_eq] at this
    obtain ⟨f, hfInterior⟩ := geometric_hahn_banach_open_point
      (convex_convexHull ℝ (W : Set Point)).interior isOpen_interior hx.2
    have hfne : f ≠ 0 := by
      intro hf
      obtain ⟨a, ha⟩ := hInt
      have := hfInterior a ha
      simpa [hf] using this
    have hregular : closure (interior (convexHull ℝ (W : Set Point))) =
        convexHull ℝ (W : Set Point) := by
      rw [(convex_convexHull ℝ (W : Set Point)).closure_interior_eq_closure_of_nonempty_interior
          hInt,
        hCclosed.closure_eq]
    have hfmax : ∀ a ∈ convexHull ℝ (W : Set Point), f a ≤ f x := by
      intro a ha
      have haClosure : a ∈ closure (interior (convexHull ℝ (W : Set Point))) := by
        rwa [hregular]
      exact closure_minimal
        (fun y hy => le_of_lt (hfInterior y hy))
        (isClosed_le f.continuous continuous_const) haClosure
    obtain ⟨κ, hκfin, z, w, hzW, hzAI, hwpos, hwsum, hwcomb⟩ :=
      eq_pos_convex_span_of_mem_convexHull hxC
    letI : Fintype κ := hκfin
    have hzmax (i : κ) : f (z i) ≤ f x :=
      hfmax (z i) (subset_convexHull ℝ _ (hzW ⟨i, rfl⟩))
    have hfcomb : (∑ i : κ, w i * f (z i)) = f x := by
      calc
        (∑ i : κ, w i * f (z i)) = f (∑ i : κ, w i • z i) := by
          simp only [map_sum, map_smul, smul_eq_mul]
        _ = f x := by rw [hwcomb]
    have hdefsum : (∑ i : κ, w i * (f x - f (z i))) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hwsum, one_mul, hfcomb, sub_self]
    have hzface (i : κ) : f (z i) = f x := by
      have hterm : w i * (f x - f (z i)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          mul_nonneg (hwpos j).le (sub_nonneg.mpr (hzmax j))).mp hdefsum i
          (Finset.mem_univ i)
      exact (sub_eq_zero.mp <|
        (mul_eq_zero.mp hterm).resolve_left (hwpos i).ne').symm
    have hκpos : 0 < Fintype.card κ := by
      by_contra hκ
      have hκzero : Fintype.card κ = 0 := Nat.eq_zero_of_not_pos hκ
      haveI : IsEmpty κ := Fintype.card_eq_zero_iff.mp hκzero
      simpa using hwsum
    letI : Nonempty κ := Fintype.card_pos_iff.mp hκpos
    let i₀ : κ := Classical.choice inferInstance
    let normal : Point := (InnerProductSpace.toDual ℝ Point).symm f
    let tangent : Point := outwardNormal normal
    have hnormal : normal ≠ 0 := by
      intro hnormal0
      apply hfne
      apply (InnerProductSpace.toDual ℝ Point).symm.injective
      simpa [normal] using hnormal0
    have htangent : tangent ≠ 0 := by
      intro htangent0
      have h0 := congrArg (fun u : Point => u 0) htangent0
      have h1 := congrArg (fun u : Point => u 1) htangent0
      apply hnormal
      ext i
      fin_cases i
      · simpa [tangent, outwardNormal] using h1
      · simpa [tangent, outwardNormal] using h0
    have hnormal_tangent : ⟪normal, tangent⟫_ℝ = 0 := by
      simp [tangent, outwardNormal, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    letI : Fact (Module.finrank ℝ Point = 2) := ⟨by simp [Point]⟩
    have hvspan (i : κ) : z i - z i₀ ∈ ℝ ∙ tangent := by
      have hnormal_v : ⟪normal, z i - z i₀⟫_ℝ = 0 := by
        rw [InnerProductSpace.toDual_symm_apply]
        simp [normal, map_sub, hzface]
      exact Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
        hnormal htangent hnormal_v hnormal_tangent
    have hspan : vectorSpan ℝ (range z) ≤ ℝ ∙ tangent := by
      rw [vectorSpan_range_eq_span_range_vsub_right ℝ z i₀]
      exact Submodule.span_le.2 fun v hv => by
        obtain ⟨i, rfl⟩ := hv
        exact hvspan i
    have hdim : Module.finrank ℝ (vectorSpan ℝ (range z)) ≤ 1 := by
      calc
        Module.finrank ℝ (vectorSpan ℝ (range z)) ≤ Module.finrank ℝ (ℝ ∙ tangent) :=
          Submodule.finrank_mono hspan
        _ = 1 := finrank_span_singleton htangent
    have hκcard : Fintype.card κ ≤ 2 := by
      rw [← hzAI.finrank_vectorSpan_add_one]
      omega
    have hxRange : x ∈ convexHull ℝ (range z) :=
      mem_convexHull_of_exists_fintype w z (fun i => (hwpos i).le) hwsum
        (fun i => mem_range_self i) hwcomb
    have hSegmentFrontier (i j : κ) :
        segment ℝ (z i) (z j) ⊆ frontier (convexHull ℝ (W : Set Point)) := by
      have hLevelConv : Convex ℝ (f ⁻¹' ({f x} : Set ℝ)) :=
        (convex_singleton (f x)).is_linear_preimage f.isLinear
      have hLevel : segment ℝ (z i) (z j) ⊆ f ⁻¹' ({f x} : Set ℝ) :=
        hLevelConv.segment_subset (by simp [hzface]) (by simp [hzface])
      have hHull : segment ℝ (z i) (z j) ⊆ convexHull ℝ (W : Set Point) :=
        (convex_convexHull ℝ (W : Set Point)).segment_subset
          (subset_convexHull ℝ _ (hzW ⟨i, rfl⟩))
          (subset_convexHull ℝ _ (hzW ⟨j, rfl⟩))
      intro y hy
      refine ⟨subset_closure (hHull hy), ?_⟩
      intro hyInt
      have hstrict := hfInterior y hyInt
      have heq : f y = f x := by simpa using hLevel hy
      linarith
    by_cases hMore : ∃ i : κ, i ≠ i₀
    · obtain ⟨i₁, hi₁⟩ := hMore
      have hcover (i : κ) : i = i₀ ∨ i = i₁ := by
        by_contra hi
        push_neg at hi
        have hthree : ({i₀, i₁, i} : Finset κ).card = 3 := by
          simp [hi₁.symm, hi.1.symm, hi.2.symm]
        have hle : ({i₀, i₁, i} : Finset κ).card ≤
            (Finset.univ : Finset κ).card :=
          Finset.card_le_card (Finset.subset_univ _)
        rw [hthree, Finset.card_univ] at hle
        omega
      have hrange : range z ⊆ ({z i₀, z i₁} : Set Point) := by
        rintro y ⟨i, rfl⟩
        rcases hcover i with rfl | rfl <;> simp
      refine ⟨z i₀, hzW ⟨i₀, rfl⟩, z i₁, hzW ⟨i₁, rfl⟩, ?_,
        hSegmentFrontier i₀ i₁⟩
      rw [← convexHull_pair]
      exact convexHull_mono hrange hxRange
    · push_neg at hMore
      have hrange : range z ⊆ ({z i₀, z i₀} : Set Point) := by
        rintro y ⟨i, rfl⟩
        have hi := hMore i
        simp [hi]
      refine ⟨z i₀, hzW ⟨i₀, rfl⟩, z i₀, hzW ⟨i₀, rfl⟩, ?_,
        hSegmentFrontier i₀ i₀⟩
      rw [← convexHull_pair]
      exact convexHull_mono hrange hxRange
  let U : Set Point := ⋃ i ∈ (I : Set ι), A i
  have hFrontierFinset (T : Finset ι) :
      frontier (⋃ i ∈ (T : Set ι), A i) ⊆
        ⋃ i ∈ (T : Set ι), frontier (A i) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
        rw [show (⋃ j ∈ ((insert i T : Finset ι) : Set ι), A j) =
            A i ∪ ⋃ j ∈ (T : Set ι), A j by
          ext x
          simp]
        calc
          frontier (A i ∪ ⋃ j ∈ (T : Set ι), A j) ⊆
              frontier (A i) ∪ frontier (⋃ j ∈ (T : Set ι), A j) :=
            (frontier_union_subset _ _).trans
              (union_subset_union inter_subset_left inter_subset_right)
          _ ⊆ ⋃ j ∈ ((insert i T : Finset ι) : Set ι), frontier (A j) := by
            simpa [hi] using union_subset_union
              (Subset.rfl : frontier (A i) ⊆ frontier (A i)) ih
  have hFrontierUnion : frontier U ⊆ ⋃ i ∈ (I : Set ι), frontier (A i) := by
    simpa only [U] using hFrontierFinset I
  let J := {i // i ∈ I}
  let W : J → Finset Point := fun i => Classical.choose (hApoly i.1 i.2)
  have hW (i : J) : A i.1 = convexHull ℝ (W i : Set Point) :=
    Classical.choose_spec (hApoly i.1 i.2)
  let SegIdx := Σ i : J, ({p // p ∈ W i} × {q // q ∈ W i})
  let segOf : SegIdx → Set Point := fun s => segment ℝ s.2.1.1 s.2.2.1
  let srcOf : SegIdx → ι := fun s => s.1.1
  let S : Finset SegIdx := Finset.univ.filter fun s => segOf s ⊆ frontier (A (srcOf s))
  have hFiniteSegmentCover : frontier U ⊆ ⋃ s ∈ (S : Set SegIdx), segOf s := by
    intro x hx
    have hxPieces := hFrontierUnion hx
    simp only [mem_iUnion] at hxPieces
    obtain ⟨i, hiI, hxi⟩ := hxPieces
    let j : J := ⟨i, hiI⟩
    have hjInt : (interior (convexHull ℝ (W j : Set Point))).Nonempty := by
      refine ⟨o, ?_⟩
      rw [← hW j]
      exact ho i hiI
    have hxj : x ∈ frontier (convexHull ℝ (W j : Set Point)) := by
      rw [← hW j]
      exact hxi
    obtain ⟨p, hpW, q, hqW, hxseg, hsegfrontier⟩ :=
      hFrontierFiniteHull (W j) hjInt x hxj
    let s : SegIdx := ⟨j, (⟨p, hpW⟩, ⟨q, hqW⟩)⟩
    have hsS : s ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [segOf, srcOf, s, j, hW j] using hsegfrontier
    exact mem_iUnion_of_mem s (mem_iUnion_of_mem hsS (by simpa [segOf, s] using hxseg))
  have hUcp : IsCompact U :=
    isCompact_iUnion_finset_polygonalConvex I A hApoly
  have hoU : o ∈ interior U :=
    mem_interior_iUnion_finset_of_common_interior I hIne A o ho
  have hRadialInterior : ∀ x ∈ U, openSegment ℝ o x ⊆ interior U := by
    intro x hx
    exact openSegment_common_interior_subset_interior_iUnion I A o hAcv ho hx
  have hCandidateSource : ∀ s ∈ S,
      srcOf s ∈ I ∧ segOf s ⊆ frontier (A (srcOf s)) := by
    intro s hs
    constructor
    · exact s.1.2
    · simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hs
  simpa only [U, segOf, srcOf] using
    exists_ccwRadialBoundaryAtoms_of_finite_sourceSegmentCover
      I hIne A U o hUcp hoU hRadialInterior S
      (fun s => s.2.1.1) (fun s => s.2.2.1) srcOf hCandidateSource hFiniteSegmentCover

/-- **COMMON-INTERIOR POLYGON-UNION EXTRACTION (CAP implementation
interface).**  A nonempty finite family of convex finite hulls with one common
interior point has a genuine positively oriented simple polygonal boundary.
The conclusion identifies the literal boundary, bounded-component region, and
vertex hull needed downstream, and retains the construction's supporting-side
certificate for every point in the full common intersection.  It also records
the literal radial fan cover from the common interior point and the pairwise
almost-disjointness of its closed triangular faces.  No generic star-convex or
regular-closed extraction claim is made. -/
private theorem exists_simplePositiveCycle_iUnion_polygonalConvex_of_common_interior
    {ι : Type*} (I : Finset ι) (hIne : I.Nonempty) (A : ι → Set Point) (o : Point)
    (hAcv : ∀ i ∈ I, Convex ℝ (A i))
    (hApoly : ∀ i ∈ I, IsPolygonalConvex (A i))
    (ho : ∀ i ∈ I, o ∈ interior (A i)) :
    ∃ (n : ℕ) (F : Polygon Point n),
      MathLab.PolygonRearrangement.IsSimplePositiveCycle F ∧
      F.boundary ℝ = frontier (⋃ i ∈ (I : Set ι), A i) ∧
      MathLab.PolygonRearrangement.enclosedRegion F =
        ⋃ i ∈ (I : Set ι), A i ∧
      convexHull ℝ (range F.vertices) =
        convexHull ℝ (⋃ i ∈ (I : Set ι), A i) ∧
      (∀ j : Fin n, ∀ y : Point, (∀ i ∈ I, y ∈ A i) →
        ⟪y, outwardNormal (MathLab.PolygonRearrangement.edgeVec F j)⟫_ℝ ≤
          ⟪F j, outwardNormal (MathLab.PolygonRearrangement.edgeVec F j)⟫_ℝ) ∧
      (⋃ i ∈ (I : Set ι), A i) =
        ⋃ j : Fin n,
          convexHull ℝ ({o, F j, F (finRotate n j)} : Set Point) ∧
      Pairwise fun j k : Fin n => MeasureTheory.AEDisjoint volume
        (convexHull ℝ ({o, F j, F (finRotate n j)} : Set Point))
        (convexHull ℝ ({o, F k, F (finRotate n k)} : Set Point)) := by
  obtain ⟨n, F, source, hn, hinj, hnondeg, hedge, hBoundary, hsource, hradial⟩ :=
    exists_ccwRadialBoundaryAtoms_iUnion_polygonalConvex_of_common_interior
      I hIne A o hAcv hApoly ho
  haveI : Nonempty (Fin n) :=
    Fin.pos_iff_nonempty.mp (lt_of_lt_of_le (by norm_num) hn)
  have hSigned : 0 < MathLab.PolygonRearrangement.signedArea F := by
    rw [signedArea_eq_sum_det2_sub F o]
    exact Finset.sum_pos
      (fun j _ => div_pos (hradial j) (by norm_num)) Finset.univ_nonempty
  have hF : MathLab.PolygonRearrangement.IsSimplePositiveCycle F :=
    ⟨hn, hinj, hnondeg, hedge, hSigned⟩
  have hUcompact : IsCompact (⋃ i ∈ (I : Set ι), A i) :=
    isCompact_iUnion_finset_polygonalConvex I A hApoly
  have hFrontierSubset :
      frontier (⋃ i ∈ (I : Set ι), A i) ⊆ ⋃ i ∈ (I : Set ι), A i := by
    intro x hx
    have hxClosure : x ∈ closure (⋃ i ∈ (I : Set ι), A i) :=
      frontier_subset_closure hx
    rwa [hUcompact.isClosed.closure_eq] at hxClosure
  have hFrontierHull :
      frontier (⋃ i ∈ (I : Set ι), A i) ⊆
        convexHull ℝ (range F.vertices) := by
    intro x hx
    rw [← hBoundary] at hx
    simp only [Polygon.boundary, mem_iUnion] at hx
    obtain ⟨j, hxj⟩ := hx
    rw [Polygon.edgeSet, affineSegment_eq_segment] at hxj
    exact (convex_convexHull ℝ (range F.vertices)).segment_subset
      (subset_convexHull ℝ _ ⟨j, rfl⟩)
      (subset_convexHull ℝ _ ⟨finRotate n j, rfl⟩) hxj
  have hCenterHull : o ∈ convexHull ℝ (range F.vertices) :=
    convexHull_min hFrontierHull (convex_convexHull ℝ _) <|
      common_interior_mem_convexHull_frontier_iUnion I hIne A o hApoly ho
  have hUnionHull :
      (⋃ i ∈ (I : Set ι), A i) ⊆ convexHull ℝ (range F.vertices) := by
    intro x hx
    by_cases hxo : o = x
    · rwa [← hxo]
    · obtain ⟨b, hbFrontier, hbetween⟩ :=
        exists_frontier_wbtw_common_interior_iUnion I A o hApoly hx hxo
      exact (convex_convexHull ℝ (range F.vertices)).segment_subset
        hCenterHull (hFrontierHull hbFrontier) (mem_segment_iff_wbtw.mpr hbetween)
  have hVertexUnion : range F.vertices ⊆ ⋃ i ∈ (I : Set ι), A i := by
    rintro x ⟨j, rfl⟩
    apply hFrontierSubset
    rw [← hBoundary]
    exact mem_iUnion_of_mem j (left_mem_affineSegment ℝ _ _)
  have hHull :
      convexHull ℝ (range F.vertices) =
        convexHull ℝ (⋃ i ∈ (I : Set ι), A i) := by
    apply subset_antisymm
    · exact convexHull_mono hVertexUnion
    · exact convexHull_min hUnionHull (convex_convexHull ℝ _)
  have hFanSubsetUnion :
      (⋃ j : Fin n,
        convexHull ℝ ({o, F j, F (finRotate n j)} : Set Point)) ⊆
        ⋃ i ∈ (I : Set ι), A i := by
    apply iUnion_subset
    intro j
    obtain ⟨hsourceI, hsourceEdge⟩ := hsource j
    have hsourceClosed : IsClosed (A (source j)) :=
      (hApoly (source j) hsourceI).isCompact.isClosed
    have hsourceFrontier : frontier (A (source j)) ⊆ A (source j) := by
      intro x hx
      have hxClosure : x ∈ closure (A (source j)) := frontier_subset_closure hx
      rwa [hsourceClosed.closure_eq] at hxClosure
    have hleft : F j ∈ A (source j) :=
      hsourceFrontier <| hsourceEdge <| left_mem_affineSegment ℝ _ _
    have hright : F (finRotate n j) ∈ A (source j) :=
      hsourceFrontier <| hsourceEdge <| right_mem_affineSegment ℝ _ _
    have hcenter : o ∈ A (source j) := interior_subset (ho (source j) hsourceI)
    have htri :
        convexHull ℝ ({o, F j, F (finRotate n j)} : Set Point) ⊆ A (source j) :=
      convexHull_min (by
        rintro x (rfl | rfl | rfl)
        · exact hcenter
        · exact hleft
        · exact hright) (hAcv (source j) hsourceI)
    exact htri.trans fun x hx =>
      mem_iUnion_of_mem (source j) (mem_iUnion_of_mem hsourceI hx)
  have hUnionSubsetFan :
      (⋃ i ∈ (I : Set ι), A i) ⊆
        ⋃ j : Fin n,
          convexHull ℝ ({o, F j, F (finRotate n j)} : Set Point) := by
    intro x hx
    by_cases hox : o = x
    · subst x
      let j : Fin n := Classical.choice inferInstance
      exact mem_iUnion_of_mem j (subset_convexHull ℝ _ (by simp))
    · obtain ⟨b, hbFrontier, hbetween⟩ :=
        exists_frontier_wbtw_common_interior_iUnion I A o hApoly hx hox
      rw [← hBoundary] at hbFrontier
      simp only [Polygon.boundary, mem_iUnion] at hbFrontier
      obtain ⟨j, hbj⟩ := hbFrontier
      have htriConv :
          Convex ℝ (convexHull ℝ ({o, F j, F (finRotate n j)} : Set Point)) :=
        convex_convexHull ℝ _
      have hbTri :
          b ∈ convexHull ℝ ({o, F j, F (finRotate n j)} : Set Point) := by
        rw [Polygon.edgeSet, affineSegment_eq_segment] at hbj
        exact htriConv.segment_subset
          (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) hbj
      exact mem_iUnion_of_mem j <| htriConv.segment_subset
        (subset_convexHull ℝ _ (by simp)) hbTri (mem_segment_iff_wbtw.mpr hbetween)
  have hFanCover :
      (⋃ i ∈ (I : Set ι), A i) =
        ⋃ j : Fin n,
          convexHull ℝ ({o, F j, F (finRotate n j)} : Set Point) :=
    subset_antisymm hUnionSubsetFan hFanSubsetUnion
  have hCommonSide :
      ∀ j : Fin n, ∀ y : Point, (∀ i ∈ I, y ∈ A i) →
        ⟪y, outwardNormal (MathLab.PolygonRearrangement.edgeVec F j)⟫_ℝ ≤
          ⟪F j, outwardNormal (MathLab.PolygonRearrangement.edgeVec F j)⟫_ℝ := by
    intro j y hy
    let q : Point := F j
    let q' : Point := F (finRotate n j)
    let e : Point := q' - q
    let N : Point := outwardNormal e
    let m : Point := midpoint ℝ q q'
    obtain ⟨hsourceI, hsourceEdge⟩ := hsource j
    have hAclosed : IsClosed (A (source j)) :=
      (hApoly (source j) hsourceI).isCompact.isClosed
    have hfrontierA : frontier (A (source j)) ⊆ A (source j) := by
      intro x hx
      have hxClosure : x ∈ closure (A (source j)) := frontier_subset_closure hx
      rwa [hAclosed.closure_eq] at hxClosure
    have hqEdge : q ∈ F.edgeSet ℝ j := by
      exact left_mem_affineSegment ℝ _ _
    have hq'Edge : q' ∈ F.edgeSet ℝ j := by
      exact right_mem_affineSegment ℝ _ _
    have hmEdge : m ∈ F.edgeSet ℝ j := by
      rw [Polygon.edgeSet, affineSegment_eq_segment]
      exact midpoint_mem_segment q q'
    have hqA : q ∈ A (source j) := hfrontierA (hsourceEdge hqEdge)
    have hq'A : q' ∈ A (source j) := hfrontierA (hsourceEdge hq'Edge)
    have hmNotInterior : m ∉ interior (A (source j)) :=
      (hsourceEdge hmEdge).2
    obtain ⟨f, hfInterior⟩ := geometric_hahn_banach_open_point
      (hAcv (source j) hsourceI).interior isOpen_interior hmNotInterior
    have hfne : f ≠ 0 := by
      intro hf
      have := hfInterior o (ho (source j) hsourceI)
      simpa [hf] using this
    have hAregular : closure (interior (A (source j))) = A (source j) := by
      rw [(hAcv (source j) hsourceI).closure_interior_eq_closure_of_nonempty_interior
          ⟨o, ho (source j) hsourceI⟩,
        hAclosed.closure_eq]
    have hfA : ∀ x ∈ A (source j), f x ≤ f m := by
      intro x hx
      have hxClosure : x ∈ closure (interior (A (source j))) := by
        rwa [hAregular]
      exact closure_minimal
        (fun z hz => le_of_lt (hfInterior z hz))
        (isClosed_Iic.preimage f.continuous) hxClosure
    have hfq : f q = f m := by
      have hq := hfA q hqA
      have hq' := hfA q' hq'A
      have hm : f m = (f q + f q') / 2 := by
        simp [m, midpoint_eq_smul_add]
        ring
      linarith
    have hfq' : f q' = f m := by
      have hq := hfA q hqA
      have hq' := hfA q' hq'A
      have hm : f m = (f q + f q') / 2 := by
        simp [m, midpoint_eq_smul_add]
        ring
      linarith
    let w : Point := (InnerProductSpace.toDual ℝ Point).symm f
    have hwne : w ≠ 0 := by
      intro hw
      apply hfne
      apply (InnerProductSpace.toDual ℝ Point).symm.injective
      simpa [w] using hw
    have hene : e ≠ 0 := by
      exact sub_ne_zero.mpr (hnondeg j).symm
    have hNne : N ≠ 0 := by
      intro hN
      have hN0 := congrArg (fun z : Point => z 0) hN
      have hN1 := congrArg (fun z : Point => z 1) hN
      apply hene
      ext i
      fin_cases i
      · simpa [N, outwardNormal] using hN1
      · simpa [N, outwardNormal] using hN0
    have hew : ⟪e, w⟫_ℝ = 0 := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      simp [e, map_sub, hfq, hfq']
    have heN : ⟪e, N⟫_ℝ = 0 := by
      simp [N, outwardNormal, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    letI : Fact (Module.finrank ℝ Point = 2) := ⟨by simp [Point]⟩
    obtain ⟨c, hcw⟩ := Submodule.mem_span_singleton.mp <|
      Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
        hene hNne hew heN
    have hf_as_inner (x : Point) : f x = c * ⟪x, N⟫_ℝ := by
      calc
        f x = ⟪w, x⟫_ℝ := InnerProductSpace.toDual_symm_apply.symm
        _ = ⟪c • N, x⟫_ℝ := by rw [hcw]
        _ = c * ⟪x, N⟫_ℝ := by
          rw [real_inner_smul_left, real_inner_comm]
    have hgoq : ⟪o, N⟫_ℝ < ⟪q, N⟫_ℝ := by
      have hr := hradial j
      rw [det2_sub_sub_eq_inner_sub_outwardNormal] at hr
      simpa [N, e, q, q', MathLab.PolygonRearrangement.edgeVec] using sub_pos.mp hr
    have hc : 0 < c := by
      have hstrict := hfInterior o (ho (source j) hsourceI)
      rw [← hfq, hf_as_inner, hf_as_inner] at hstrict
      nlinarith
    have hyA : y ∈ A (source j) := hy (source j) hsourceI
    have hymax := hfA y hyA
    rw [← hfq, hf_as_inner, hf_as_inner] at hymax
    have := le_of_mul_le_mul_left hymax hc
    simpa [N, e, q, q', MathLab.PolygonRearrangement.edgeVec] using this
  have hRadialFrontierUnique {x b c : Point} (hxo : x ≠ o)
      (hbFrontier : b ∈ frontier (⋃ i ∈ (I : Set ι), A i))
      (hcFrontier : c ∈ frontier (⋃ i ∈ (I : Set ι), A i))
      (hxb : x ∈ segment ℝ o b) (hxc : x ∈ segment ℝ o c) : b = c := by
    have hwxb : Wbtw ℝ o x b := mem_segment_iff_wbtw.mp hxb
    have hwxc : Wbtw ℝ o x c := mem_segment_iff_wbtw.mp hxc
    have hsame : SameRay ℝ (b - o) (c - o) := by
      exact hwxb.sameRay_vsub_left.symm.trans hwxc.sameRay_vsub_left fun hzero => by
        have : x = o := sub_eq_zero.mp hzero
        exact (hxo this).elim
    rcases wbtw_total_of_sameRay_vsub_left (x := o) (y := b) (z := c) hsame with hwbc | hwcb
    · by_contra hbc
      have hob : o ≠ b := by
        intro hob
        subst b
        have : x = o := by simpa using hxb
        exact hxo this
      have hbOpen : b ∈ openSegment ℝ o c :=
        mem_openSegment_of_ne_left_right hob (Ne.symm hbc) hwbc.mem_segment
      have hbInterior : b ∈ interior (⋃ i ∈ (I : Set ι), A i) :=
        openSegment_common_interior_subset_interior_iUnion I A o hAcv ho
          (hFrontierSubset hcFrontier) hbOpen
      exact hbFrontier.2 hbInterior
    · by_contra hbc
      have hoc : o ≠ c := by
        intro hoc
        subst c
        have : x = o := by simpa using hxc
        exact hxo this
      have hcOpen : c ∈ openSegment ℝ o b :=
        mem_openSegment_of_ne_left_right hoc hbc hwcb.mem_segment
      have hcInterior : c ∈ interior (⋃ i ∈ (I : Set ι), A i) :=
        openSegment_common_interior_subset_interior_iUnion I A o hAcv ho
          (hFrontierSubset hbFrontier) hcOpen
      exact hcFrontier.2 hcInterior
  have hSegmentNull (p : Point) : volume (segment ℝ o p) = 0 := by
    rw [← convexHull_pair]
    rw [show ({o, p} : Set Point) = {o, p, p} by simp]
    rw [MathLab.PlanarArea.volume_convexHull_triangle]
    have hdet : MathLab.PlanarArea.det2 (p - o) (p - o) = 0 := by
      simp [MathLab.PlanarArea.det2]
      ring
    rw [hdet]
    norm_num
  have hFanAEDisjoint : Pairwise fun j k : Fin n => MeasureTheory.AEDisjoint volume
      (convexHull ℝ ({o, F j, F (finRotate n j)} : Set Point))
      (convexHull ℝ ({o, F k, F (finRotate n k)} : Set Point)) := by
    intro j k hjk
    unfold MeasureTheory.AEDisjoint
    apply measure_mono_null (t := segment ℝ o (F j) ∪ segment ℝ o (F (finRotate n j)))
    · rintro x ⟨hxj, hxk⟩
      by_cases hxo : x = o
      · subst x
        exact Or.inl (left_mem_segment ℝ _ _)
      have hxj' := hxj
      rw [← convexJoin_singleton_segment o (F j) (F (finRotate n j))] at hxj'
      obtain ⟨a, ha, b, hb, hxb⟩ := mem_convexJoin.mp hxj'
      have haeq : a = o := by simpa using ha
      subst a
      have hxk' := hxk
      rw [← convexJoin_singleton_segment o (F k) (F (finRotate n k))] at hxk'
      obtain ⟨a, ha, c, hc, hxc⟩ := mem_convexJoin.mp hxk'
      have haeq : a = o := by simpa using ha
      subst a
      have hbFrontier : b ∈ frontier (⋃ i ∈ (I : Set ι), A i) := by
        rw [← hBoundary]
        exact mem_iUnion_of_mem j (by
          rw [Polygon.edgeSet, affineSegment_eq_segment]
          exact hb)
      have hcFrontier : c ∈ frontier (⋃ i ∈ (I : Set ι), A i) := by
        rw [← hBoundary]
        exact mem_iUnion_of_mem k (by
          rw [Polygon.edgeSet, affineSegment_eq_segment]
          exact hc)
      have hbc : b = c := hRadialFrontierUnique hxo hbFrontier hcFrontier hxb hxc
      subst c
      have hbEdges : b ∈ F.edgeSet ℝ j ∩ F.edgeSet ℝ k := by
        constructor
        · rw [Polygon.edgeSet, affineSegment_eq_segment]
          exact hb
        · rw [Polygon.edgeSet, affineSegment_eq_segment]
          exact hc
      rw [hedge j k hjk] at hbEdges
      have hbEndpoint := hbEdges.1
      simp [MathLab.PolygonRearrangement.edgeEndpoints] at hbEndpoint
      rcases hbEndpoint with hbj | hbj
      · subst b
        exact Or.inl hxb
      · subst b
        exact Or.inr (by simpa using hxb)
    · exact measure_union_null (hSegmentNull (F j))
        (hSegmentNull (F (finRotate n j)))
  have hInteriorComponentBounded {x : Point}
      (hxU : x ∈ ⋃ i ∈ (I : Set ι), A i)
      (hxFrontier : x ∉ frontier (⋃ i ∈ (I : Set ι), A i)) :
      Bornology.IsBounded
        (connectedComponentIn (frontier (⋃ i ∈ (I : Set ι), A i))ᶜ x) := by
    have hxInterior : x ∈ interior (⋃ i ∈ (I : Set ι), A i) := by
      by_contra hx
      exact hxFrontier ⟨subset_closure hxU, hx⟩
    have hComponentCover :
        connectedComponentIn (frontier (⋃ i ∈ (I : Set ι), A i))ᶜ x ⊆
          interior (⋃ i ∈ (I : Set ι), A i) ∪
            (⋃ i ∈ (I : Set ι), A i)ᶜ := by
      intro z hz
      have hzNotFrontier := connectedComponentIn_subset
        (frontier (⋃ i ∈ (I : Set ι), A i))ᶜ x hz
      by_cases hzU : z ∈ ⋃ i ∈ (I : Set ι), A i
      · left
        by_contra hzInterior
        exact hzNotFrontier ⟨subset_closure hzU, hzInterior⟩
      · exact Or.inr hzU
    have hComponentMeetsInterior :
        (connectedComponentIn (frontier (⋃ i ∈ (I : Set ι), A i))ᶜ x ∩
          interior (⋃ i ∈ (I : Set ι), A i)).Nonempty :=
      ⟨x, mem_connectedComponentIn hxFrontier, hxInterior⟩
    have hComponentSubsetInterior :
        connectedComponentIn (frontier (⋃ i ∈ (I : Set ι), A i))ᶜ x ⊆
          interior (⋃ i ∈ (I : Set ι), A i) :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union
        isOpen_interior hUcompact.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset)
        hComponentCover hComponentMeetsInterior
    exact hUcompact.isBounded.subset (hComponentSubsetInterior.trans interior_subset)
  have hExteriorComponentUnbounded {x : Point}
      (hxU : x ∉ ⋃ i ∈ (I : Set ι), A i) :
      ¬ Bornology.IsBounded
        (connectedComponentIn (frontier (⋃ i ∈ (I : Set ι), A i))ᶜ x) := by
    let R : Set Point := AffineMap.lineMap o x '' Ici (1 : ℝ)
    have hox : o ≠ x := by
      intro h
      apply hxU
      rw [← h]
      exact interior_subset <|
        mem_interior_iUnion_finset_of_common_interior I hIne A o ho
    have hxR : x ∈ R := by
      refine ⟨1, by simp, ?_⟩
      simp
    have hRConnected : IsConnected R := by
      exact isConnected_Ici.image (AffineMap.lineMap o x)
        AffineMap.lineMap_continuous.continuousOn
    have hRSubset : R ⊆ (frontier (⋃ i ∈ (I : Set ι), A i))ᶜ := by
      rintro z ⟨t, ht, rfl⟩ hzFrontier
      have hzU : AffineMap.lineMap o x t ∈ ⋃ i ∈ (I : Set ι), A i :=
        hFrontierSubset hzFrontier
      by_cases hzx : AffineMap.lineMap o x t = x
      · exact hxU (hzx ▸ hzU)
      have hw : Wbtw ℝ o x (AffineMap.lineMap o x t) :=
        wbtw_iff_left_eq_or_right_mem_image_Ici.mpr (Or.inr ⟨t, ht, rfl⟩)
      have hxOpen : x ∈ openSegment ℝ o (AffineMap.lineMap o x t) :=
        mem_openSegment_of_ne_left_right hox hzx hw.mem_segment
      have hxInterior : x ∈ interior (⋃ i ∈ (I : Set ι), A i) :=
        openSegment_common_interior_subset_interior_iUnion I A o hAcv ho hzU hxOpen
      exact hxU (interior_subset hxInterior)
    have hRNotBounded : ¬ Bornology.IsBounded R := by
      intro hRBounded
      obtain ⟨C, hC⟩ := hRBounded.exists_norm_le
      have hd : 0 < ‖x - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hox.symm)
      let t : ℝ := (|C| + ‖o‖ + 1) / ‖x - o‖ + 1
      have ht : 1 ≤ t := by
        dsimp [t]
        have : 0 ≤ (|C| + ‖o‖ + 1) / ‖x - o‖ := by positivity
        linarith
      have hlineR : AffineMap.lineMap o x t ∈ R := ⟨t, ht, rfl⟩
      have hlineBound := hC (AffineMap.lineMap o x t) hlineR
      have hlineSub : AffineMap.lineMap o x t - o = t • (x - o) := by
        rw [AffineMap.lineMap_apply_module]
        module
      have hnorm := norm_sub_le (AffineMap.lineMap o x t) o
      rw [hlineSub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht)] at hnorm
      have htmul : t * ‖x - o‖ = |C| + ‖o‖ + 1 + ‖x - o‖ := by
        dsimp [t]
        field_simp [ne_of_gt hd]
      rw [htmul] at hnorm
      have hle : |C| + ‖o‖ + 1 + ‖x - o‖ ≤ C + ‖o‖ :=
        hnorm.trans (by
          simpa [add_comm] using add_le_add_right hlineBound ‖o‖)
      nlinarith [le_abs_self C, norm_nonneg (x - o)]
    have hRComponent :
        R ⊆ connectedComponentIn (frontier (⋃ i ∈ (I : Set ι), A i))ᶜ x :=
      hRConnected.isPreconnected.subset_connectedComponentIn hxR hRSubset
    intro hComponentBounded
    exact hRNotBounded (hComponentBounded.subset hRComponent)
  have hRegion : MathLab.PolygonRearrangement.enclosedRegion F =
      ⋃ i ∈ (I : Set ι), A i := by
    rw [MathLab.PolygonRearrangement.enclosedRegion, hBoundary]
    ext x
    constructor
    · rintro (hxFrontier | ⟨hxNotFrontier, hxBounded⟩)
      · exact hFrontierSubset hxFrontier
      · by_contra hxU
        exact hExteriorComponentUnbounded hxU hxBounded
    · intro hxU
      by_cases hxFrontier : x ∈ frontier (⋃ i ∈ (I : Set ι), A i)
      · exact Or.inl hxFrontier
      · exact Or.inr ⟨hxFrontier, hInteriorComponentBounded hxU hxFrontier⟩
  refine ⟨n, F, hF, hBoundary, ?_⟩
  exact ⟨hRegion, hHull, hCommonSide, hFanCover, hFanAEDisjoint⟩

/-- The audited radial fan certificate converts the polygon's signed
shoelace area directly into the Lebesgue area of the cap-local union, without
using a general simple-polygon triangulation theorem. -/
private theorem signedArea_eq_areaReal_of_radialFan {n : ℕ}
    (F : Polygon Point n) (o : Point) (U : Set Point)
    (hside : ∀ j : Fin n,
      ⟪o, outwardNormal (MathLab.PolygonRearrangement.edgeVec F j)⟫_ℝ ≤
        ⟪F j, outwardNormal (MathLab.PolygonRearrangement.edgeVec F j)⟫_ℝ)
    (hcover : U = ⋃ j : Fin n,
      convexHull ℝ ({o, F j, F (finRotate n j)} : Set Point))
    (hae : Pairwise fun j k : Fin n => MeasureTheory.AEDisjoint volume
      (convexHull ℝ ({o, F j, F (finRotate n j)} : Set Point))
      (convexHull ℝ ({o, F k, F (finRotate n k)} : Set Point))) :
    MathLab.PolygonRearrangement.signedArea F = areaReal U := by
  have hdet (j : Fin n) :
      0 ≤ MathLab.PlanarArea.det2 (F j - o) (F (finRotate n j) - o) := by
    rw [det2_sub_sub_eq_inner_sub_outwardNormal]
    exact sub_nonneg.mpr (hside j)
  have hface (j : Fin n) :
      (volume (convexHull ℝ
        ({o, F j, F (finRotate n j)} : Set Point))).toReal =
        MathLab.PlanarArea.det2 (F j - o) (F (finRotate n j) - o) / 2 := by
    rw [MathLab.PlanarArea.volume_convexHull_triangle_toReal]
    rw [abs_of_nonneg (hdet j)]
  have hmeasure :
      volume U = ∑ j : Fin n,
        volume (convexHull ℝ
          ({o, F j, F (finRotate n j)} : Set Point)) := by
    calc
      volume U = volume (⋃ j : Fin n,
          convexHull ℝ ({o, F j, F (finRotate n j)} : Set Point)) :=
        congrArg volume hcover
      _ = ∑' j : Fin n,
          volume (convexHull ℝ
            ({o, F j, F (finRotate n j)} : Set Point)) := by
        apply measure_iUnion₀ hae
        intro j
        exact ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet.nullMeasurableSet
      _ = ∑ j : Fin n,
          volume (convexHull ℝ
            ({o, F j, F (finRotate n j)} : Set Point)) := by
        simpa using (tsum_fintype (f := fun j : Fin n =>
          volume (convexHull ℝ
            ({o, F j, F (finRotate n j)} : Set Point))))
  calc
    MathLab.PolygonRearrangement.signedArea F =
        ∑ j : Fin n,
          MathLab.PlanarArea.det2 (F j - o) (F (finRotate n j) - o) / 2 :=
      signedArea_eq_sum_det2_sub F o
    _ = ∑ j : Fin n,
        (volume (convexHull ℝ
          ({o, F j, F (finRotate n j)} : Set Point))).toReal := by
      exact Finset.sum_congr rfl fun j _ => (hface j).symm
    _ = (∑ j : Fin n,
        volume (convexHull ℝ
          ({o, F j, F (finRotate n j)} : Set Point))).toReal := by
      rw [ENNReal.toReal_sum]
      intro j hj
      exact MathLab.PlanarArea.volume_convexHull_triangle_ne_top
        o (F j) (F (finRotate n j))
    _ = (volume U).toReal := congrArg ENNReal.toReal hmeasure.symm
    _ = areaReal U := rfl

/-- **CAP-INTERFACE.**  A positive-area polygonal body and any fixed finite
generator set have a cap union represented by a genuine positive simple
polygonal cycle.  Its vertex hull is the generator hull, and every boundary
edge has `K` in its closed inward half-plane. -/
theorem exists_capUnion_isSimplePositiveCycle
    (K : Set Point) (hKcv : Convex ℝ K) (hKcp : IsCompact K) (hKne : K.Nonempty)
    (hKpoly : IsPolygonalConvex K) (hKpos : 0 < volume K)
    (V : Finset Point) (hVne : V.Nonempty)
    (hKV : K ⊆ convexHull ℝ (V : Set Point)) :
    ∃ (n : ℕ) (F : Polygon Point n),
      MathLab.PolygonRearrangement.IsSimplePositiveCycle F ∧
      MathLab.PolygonRearrangement.enclosedRegion F = capUnion K V ∧
      convexHull ℝ (range F.vertices) = convexHull ℝ (V : Set Point) ∧
      ∀ i : Fin n, ∀ y ∈ K,
        ⟪y, outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)⟫_ℝ ≤
          ⟪F i, outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)⟫_ℝ := by
  have hKint : (interior K).Nonempty :=
    nonempty_interior_of_volume_ne_zero hKcv hKcp hKpos.ne'
  obtain ⟨o, hoK⟩ := hKint
  have hoCap : ∀ v ∈ V, o ∈ interior (cap K v) := by
    intro v hv
    exact interior_mono (subset_cap K v) hoK
  obtain ⟨n, F, hF, hBoundary, hRegion, hHull, hCommonSide,
    _hFanCover, _hFanAEDisjoint⟩ :=
    exists_simplePositiveCycle_iUnion_polygonalConvex_of_common_interior
      V hVne (cap K) o
      (fun v hv => convex_cap K v)
      (fun v hv => isPolygonalConvex_cap hKpoly v) hoCap
  refine ⟨n, F, hF, ?_, ?_, ?_⟩
  · simpa [capUnion] using hRegion
  · calc
      convexHull ℝ (range F.vertices) = convexHull ℝ (capUnion K V) := by
        simpa [capUnion] using hHull
      _ = convexHull ℝ (V : Set Point) := convexHull_capUnion hKV
  · intro i y hyK
    exact hCommonSide i y (fun v hv => subset_cap K v hyK)

/-- **SIGNED KERNEL-SUPPORT.**  The inward-half-plane certificate bounds the
anisotropic support sum directly by twice the boundary's shoelace area. -/
theorem edgeSupportSum_le_two_signedArea
    (K : Set Point) (hKcp : IsCompact K) (hKne : K.Nonempty)
    {n : ℕ} (F : Polygon Point n)
    (hside : ∀ i : Fin n, ∀ y ∈ K,
      ⟪y, outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)⟫_ℝ ≤
        ⟪F i, outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)⟫_ℝ) :
    edgeSupportSum K (MathLab.PolygonRearrangement.closedWalkOfPolygon F) ≤
      2 * MathLab.PolygonRearrangement.signedArea F := by
  have hterm (i : Fin n) :
      supportValue K (outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)) ≤
        ⟪F i, outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)⟫_ℝ := by
    obtain ⟨y, hy, heq, -⟩ :=
      exists_supportPoint hKcp hKne
        (outwardNormal (MathLab.PolygonRearrangement.edgeVec F i))
    rw [heq]
    exact hside i y hy
  calc
    edgeSupportSum K (MathLab.PolygonRearrangement.closedWalkOfPolygon F) =
        ∑ i, supportValue K
          (outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)) := by
      rfl
    _ ≤ ∑ i, ⟪F i,
        outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)⟫_ℝ := by
      exact Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ i, MathLab.PlanarArea.det2 (F i) (F (finRotate n i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact inner_outwardNormal_sub (F i) (F (finRotate n i))
    _ = 2 * MathLab.PolygonRearrangement.signedArea F := by
      rw [MathLab.PolygonRearrangement.signedArea]
      ring

/-- Sorting only permutes the directed edges, so the support sum is
unchanged. -/
theorem edgeSupportSum_sortedCompanion {n : ℕ} (K : Set Point)
    (Q : MathLab.PolygonRearrangement.ClosedWalk n) (σ : Equiv.Perm (Fin n)) :
    edgeSupportSum K (Q.sortedCompanion σ) = edgeSupportSum K Q := by
  simp only [edgeSupportSum, MathLab.PolygonRearrangement.ClosedWalk.edge_sortedCompanion]
  exact Equiv.sum_comp σ (fun i => supportValue K (outwardNormal (Q.edge i)))

private theorem vertex_closedWalkOfPolygon_eq_sub_zero
    {n : ℕ} (F : Polygon Point n) (hn : 0 < n) (i : Fin n) :
    (MathLab.PolygonRearrangement.closedWalkOfPolygon F).vertex i =
      F i - F ⟨0, hn⟩ := by
  cases n with
  | zero => omega
  | succ n =>
      refine Fin.induction ?_ (fun i ih => ?_) i
      · simp only [MathLab.PolygonRearrangement.ClosedWalk.vertex]
        have hidx : (0 : Fin (n + 1)) = ⟨0, hn⟩ := Fin.ext (by simp)
        rw [hidx, sub_self]
        apply Finset.sum_eq_zero
        intro j hj
        exact (Fin.not_lt_zero j (Finset.mem_Iio.mp hj)).elim
      · have hrotate : finRotate (n + 1) i.castSucc = i.succ := by
          apply Fin.ext
          simp
        calc
          (MathLab.PolygonRearrangement.closedWalkOfPolygon F).vertex i.succ =
              (MathLab.PolygonRearrangement.closedWalkOfPolygon F).vertex
                (finRotate (n + 1) i.castSucc) := by rw [hrotate]
          _ = (MathLab.PolygonRearrangement.closedWalkOfPolygon F).vertex i.castSucc +
                (MathLab.PolygonRearrangement.closedWalkOfPolygon F).edge i.castSucc :=
              (MathLab.PolygonRearrangement.closedWalkOfPolygon F).vertex_finRotate i.castSucc
          _ = (F i.castSucc - F ⟨0, Nat.succ_pos n⟩) +
                (F i.succ - F i.castSucc) := by
              rw [ih]
              simp only [MathLab.PolygonRearrangement.edge_closedWalkOfPolygon,
                MathLab.PolygonRearrangement.edgeVec, hrotate]
          _ = F i.succ - F ⟨0, Nat.succ_pos n⟩ := by module

/-- The edge-prefix companion of a positive-length polygon is its vertex hull
translated so that the zeroth vertex is the origin. -/
private theorem vadd_companionHull_closedWalkOfPolygon_refl
    {n : ℕ} (F : Polygon Point n) (hn : 0 < n) :
    F ⟨0, hn⟩ +ᵥ companionHull
        (MathLab.PolygonRearrangement.closedWalkOfPolygon F)
        (Equiv.refl (Fin n)) =
      convexHull ℝ (range F.vertices) := by
  let Q := MathLab.PolygonRearrangement.closedWalkOfPolygon F
  have hvertex (i : Fin n) :
      (Q.sortedCompanion (Equiv.refl (Fin n))).toPolygon.vertices i =
        F i - F ⟨0, hn⟩ := by
    simpa [Q, MathLab.PolygonRearrangement.ClosedWalk.toPolygon,
      MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion,
      MathLab.PolygonRearrangement.ClosedWalk.permute,
      MathLab.PolygonRearrangement.ClosedWalk.vertex] using
        vertex_closedWalkOfPolygon_eq_sub_zero F hn i
  have hrange :
      range (Q.sortedCompanion (Equiv.refl (Fin n))).toPolygon.vertices =
        (-F ⟨0, hn⟩) +ᵥ range F.vertices := by
    rw [Set.vadd_set_range]
    congr 1
    funext i
    rw [hvertex]
    simp only [vadd_eq_add]
    abel
  rw [companionHull, show
    MathLab.PolygonRearrangement.closedWalkOfPolygon F = Q by rfl, hrange,
    convexHull_vadd]
  ext x
  simp

/-- Every two-edge closed walk is cyclically weakly polar-sorted in its
displayed order: if the displayed cut is the wrong one, the unique nontrivial
cyclic rotation reverses it.  This is the segment stratum of the finite-hull
boundary theorem. -/
private theorem isCyclicCCWEdgeSort_refl_of_card_two
    (Q : MathLab.PolygonRearrangement.ClosedWalk 2) :
    Q.IsCyclicCCWEdgeSort (Equiv.refl (Fin 2)) := by
  have hpolar_total (u v : Point) :
      MathLab.PolygonRearrangement.polarLE u v ∨
        MathLab.PolygonRearrangement.polarLE v u := by
    unfold MathLab.PolygonRearrangement.polarLE
    have hanti : MathLab.PlanarArea.det2 v u = -MathLab.PlanarArea.det2 u v := by
      simp only [MathLab.PlanarArea.det2]
      ring
    by_cases hu : MathLab.PolygonRearrangement.inUpperHalf u <;>
      by_cases hv : MathLab.PolygonRearrangement.inUpperHalf v
    · rcases le_total 0 (MathLab.PlanarArea.det2 u v) with h | h
      · exact Or.inl (Or.inr ⟨⟨fun _ => hv, fun _ => hu⟩, h⟩)
      · exact Or.inr (Or.inr ⟨⟨fun _ => hu, fun _ => hv⟩, by rw [hanti]; linarith⟩)
    · exact Or.inl (Or.inl ⟨hu, hv⟩)
    · exact Or.inr (Or.inl ⟨hv, hu⟩)
    · rcases le_total 0 (MathLab.PlanarArea.det2 u v) with h | h
      · exact Or.inl (Or.inr
          ⟨⟨fun huv => False.elim (hu huv), fun hvu => False.elim (hv hvu)⟩, h⟩)
      · exact Or.inr (Or.inr
          ⟨⟨fun hvu => False.elim (hv hvu), fun huv => False.elim (hu huv)⟩,
            by rw [hanti]; linarith⟩)
  rcases hpolar_total (Q.edge 0) (Q.edge 1) with h01 | h10
  · refine ⟨0, ?_⟩
    rintro ⟨i, j⟩ hij
    fin_cases i <;> fin_cases j
    all_goals norm_num at hij
    simpa [MathLab.PolygonRearrangement.polarLEIgnoringZero] using
      (show MathLab.PolygonRearrangement.polarLEIgnoringZero
          (Q.edge 0) (Q.edge 1) from Or.inr (Or.inr h01))
  · refine ⟨1, ?_⟩
    rintro ⟨i, j⟩ hij
    fin_cases i <;> fin_cases j
    all_goals norm_num at hij
    simpa [MathLab.PolygonRearrangement.polarLEIgnoringZero, finRotate_apply] using
      (show MathLab.PolygonRearrangement.polarLEIgnoringZero
          (Q.edge 1) (Q.edge 0) from Or.inr (Or.inr h10))

/-- **AUDITED PRODUCTION HELPER — FINITE CONVEX-BOUNDARY ENUMERATION.**  A nonempty
finite planar hull admits a positive-length cyclic vertex enumeration whose
directed boundary edges are cyclically weakly counterclockwise-sorted.  The
identity permutation is intentional: cyclic cuts are already built into
`IsCyclicCCWEdgeSort`.  Points (`m = 1`) and segments (`m = 2`) remain in
scope, as do flat/codirected boundary subdivisions. -/
private theorem exists_ccwBoundaryPolygon_convexHull_finset
    (W : Finset Point) (hWne : W.Nonempty) :
    ∃ (m : ℕ) (F : Polygon Point m),
      0 < m ∧
      (MathLab.PolygonRearrangement.closedWalkOfPolygon F).IsCyclicCCWEdgeSort
        (Equiv.refl (Fin m)) ∧
      convexHull ℝ (W : Set Point) = convexHull ℝ (range F.vertices) := by
  let C : Set Point := convexHull ℝ (W : Set Point)
  have hCcompact : IsCompact C := W.finite_toSet.isCompact_convexHull ℝ
  have hCconvex : Convex ℝ C := convex_convexHull ℝ _
  have hExtFinite : (extremePoints ℝ C).Finite :=
    W.finite_toSet.subset extremePoints_convexHull_subset
  let X : Finset Point := hExtFinite.toFinset
  have hXcoe : (X : Set Point) = extremePoints ℝ C := by
    simp [X]
  have hHull : C = convexHull ℝ (X : Set Point) := by
    have hkm : closure (convexHull ℝ (extremePoints ℝ C)) = C :=
      closure_convexHull_extremePoints hCcompact hCconvex
    have hclosed : IsClosed (convexHull ℝ (extremePoints ℝ C)) :=
      hExtFinite.isClosed_convexHull ℝ
    rw [hclosed.closure_eq] at hkm
    rw [hXcoe]
    exact hkm.symm
  have hCne : C.Nonempty := by
    obtain ⟨w, hw⟩ := hWne
    exact ⟨w, subset_convexHull ℝ _ hw⟩
  have hXne : X.Nonempty := by
    by_contra h
    have hXempty : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hXempty] at hHull
    simp only [Finset.coe_empty, convexHull_empty] at hHull
    rw [hHull] at hCne
    exact not_nonempty_empty hCne
  by_cases hcard : X.card = 1
  · obtain ⟨w, hX⟩ := Finset.card_eq_one.mp hcard
    let F : Polygon Point 1 := ⟨fun _ => w⟩
    refine ⟨1, F, by norm_num, ?_, ?_⟩
    · refine ⟨0, ?_⟩
      rintro ⟨i, j⟩ hij
      fin_cases i
      fin_cases j
      norm_num at hij
    · rw [show convexHull ℝ (W : Set Point) = C by rfl, hHull, hX]
      simp [F]
  · by_cases hcard2 : X.card = 2
    · obtain ⟨u, v, huv, hX⟩ := Finset.card_eq_two.mp hcard2
      let F : Polygon Point 2 := ⟨![u, v]⟩
      refine ⟨2, F, by norm_num, ?_, ?_⟩
      · exact isCyclicCCWEdgeSort_refl_of_card_two
          (MathLab.PolygonRearrangement.closedWalkOfPolygon F)
      · rw [show convexHull ℝ (W : Set Point) = C by rfl, hHull, hX]
        simpa [F] using (segment_symm ℝ u v)
    · /- AUDITED CORE REMAINDER (B97-SCRATCH-CONVEX-BOUNDARY): the
        cardinality-at-least-three finite planar hull needs its degenerate-safe
        cyclic extreme-point boundary enumeration. -/
      have hcard3 : 2 < X.card := by
        have hpos : 0 < X.card := Finset.card_pos.mpr hXne
        omega
      obtain ⟨a, haX, b, hbX, c, hcX, hab, hac, hbc⟩ :=
        Finset.two_lt_card.mp hcard3
      have haExt : a ∈ extremePoints ℝ C := by
        rw [← hXcoe]
        exact haX
      have hbExt : b ∈ extremePoints ℝ C := by
        rw [← hXcoe]
        exact hbX
      have hcExt : c ∈ extremePoints ℝ C := by
        rw [← hXcoe]
        exact hcX
      have hnotcol : ¬Collinear ℝ ({a, b, c} : Set Point) := by
        intro hcol
        rcases hcol.wbtw_or_wbtw_or_wbtw with habc | hbca | hcab
        · have hforce :=
            (mem_extremePoints_iff_forall_segment.mp hbExt).2
              a haExt.1 c hcExt.1 habc.mem_segment
          rcases hforce with h | h
          · exact hab h
          · exact hbc h.symm
        · have hforce :=
            (mem_extremePoints_iff_forall_segment.mp hcExt).2
              b hbExt.1 a haExt.1 hbca.mem_segment
          rcases hforce with h | h
          · exact hbc h
          · exact hac h
        · have hforce :=
            (mem_extremePoints_iff_forall_segment.mp haExt).2
              c hcExt.1 b hbExt.1 hcab.mem_segment
          rcases hforce with h | h
          · exact hac h.symm
          · exact hab h.symm
      have hAI : AffineIndependent ℝ ![a, b, c] :=
        affineIndependent_iff_not_collinear_set.mpr hnotcol
      have hspanABC : affineSpan ℝ ({a, b, c} : Set Point) = ⊤ := by
        have hspanRange : affineSpan ℝ (range ![a, b, c]) = ⊤ :=
          (hAI.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by
            simp [finrank_euclideanSpace])
        have hrange : range ![a, b, c] = ({a, b, c} : Set Point) := by
          ext x
          simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union,
            Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_insert_iff,
            or_false]
        rw [hrange] at hspanRange
        exact hspanRange
      have hABCX : ({a, b, c} : Set Point) ⊆ (X : Set Point) := by
        intro x hx
        simp only [mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact haX
        · exact hbX
        · exact hcX
      have hspanX : affineSpan ℝ (X : Set Point) = ⊤ := by
        apply top_unique
        rw [← hspanABC]
        exact affineSpan_mono ℝ hABCX
      have hXint : (interior (convexHull ℝ (X : Set Point))).Nonempty :=
        (interior_convexHull_nonempty_iff_affineSpan_eq_top).2 hspanX
      have hCint : (interior C).Nonempty := by
        rw [hHull]
        exact hXint
      have hCpos : 0 < volume C :=
        Measure.measure_pos_of_nonempty_interior volume hCint
      have hCpoly : IsPolygonalConvex C := ⟨W, rfl⟩
      have hCX : C ⊆ convexHull ℝ (X : Set Point) := by
        rw [← hHull]
      obtain ⟨m, F, hF, _hRegion, hFHull, hside⟩ :=
        exists_capUnion_isSimplePositiveCycle C hCconvex hCcompact hCne
          hCpoly hCpos X hXne hCX
      obtain ⟨o, ho⟩ := hCint
      have hm : 0 < m := lt_of_lt_of_le (by norm_num) hF.1
      have hEdgeNe (i : Fin m) :
          MathLab.PolygonRearrangement.edgeVec F i ≠ 0 := by
        apply sub_ne_zero.mpr
        exact (hF.2.2.1 i).symm
      have hNormalNe (i : Fin m) :
          outwardNormal (MathLab.PolygonRearrangement.edgeVec F i) ≠ 0 := by
        intro h
        have h0 := congrArg (fun z : Point => z 0) h
        have h1 := congrArg (fun z : Point => z 1) h
        simp only [outwardNormal, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, neg_eq_zero] at h0 h1
        apply hEdgeNe i
        ext q
        fin_cases q
        · exact neg_eq_zero.mp h1
        · exact h0
      have hstrict (i : Fin m) :
          ⟪o, outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)⟫_ℝ <
            ⟪F i, outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)⟫_ℝ := by
        have hoi := hside i o (interior_subset ho)
        apply lt_of_le_of_ne hoi
        intro heq
        let v : Point := outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)
        have hv : v ≠ 0 := hNormalNe i
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior o ho
        have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let t : ℝ := ε / (2 * ‖v‖)
        have ht : 0 < t := by
          dsimp [t]
          positivity
        let y : Point := o + t • v
        have hyball : y ∈ Metric.ball o ε := by
          rw [Metric.mem_ball]
          change dist (o + t • v) o < ε
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos ht]
          dsimp [t]
          field_simp
          nlinarith
        have hyC : y ∈ C := interior_subset (hball hyball)
        have hy := hside i y hyC
        have hvv : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
        dsimp [y] at hy
        rw [inner_add_left, real_inner_smul_left] at hy
        dsimp [v] at heq hy
        nlinarith
      have hRadial (i : Fin m) :
          0 < MathLab.PlanarArea.det2 (F i - o) (F (finRotate m i) - o) := by
        have h := hstrict i
        simp only [outwardNormal, MathLab.PolygonRearrangement.edgeVec,
          MathLab.PlanarArea.det2, PiLp.inner_apply, Fin.sum_univ_two,
          PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.tail_cons, Real.inner_apply] at h ⊢
        nlinarith
      have hSupport' (i r : Fin m) :
          0 ≤ MathLab.PlanarArea.det2
            (MathLab.PolygonRearrangement.edgeVec F i) (F r - F i) := by
        have hFrC : F r ∈ C := by
          rw [hHull, ← hFHull]
          exact subset_convexHull ℝ _ ⟨r, rfl⟩
        have h := hside i (F r) hFrC
        simp only [outwardNormal, MathLab.PolygonRearrangement.edgeVec,
          MathLab.PlanarArea.det2, PiLp.inner_apply, Fin.sum_univ_two,
          PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.tail_cons, Real.inner_apply] at h ⊢
        nlinarith
      have hsort := MathLab.PolygonRearrangement.isCyclicCCWEdgeSort_refl_of_injective_strictRadial_support
        F o hF.1 hF.2.1 hRadial hSupport'
      refine ⟨m, F, hm, hsort, ?_⟩
      calc
        convexHull ℝ (W : Set Point) = C := rfl
        _ = convexHull ℝ (X : Set Point) := hHull
        _ = convexHull ℝ (range F.vertices) := hFHull.symm

/-- Concatenation of two closed edge multisets.  This is the raw input to an
angular merge; its displayed order is deliberately not asserted to be
cyclically sorted. -/
private def appendClosedWalk {n m : ℕ}
    (Q : MathLab.PolygonRearrangement.ClosedWalk n)
    (R : MathLab.PolygonRearrangement.ClosedWalk m) :
    MathLab.PolygonRearrangement.ClosedWalk (n + m) where
  edge := Fin.append Q.edge R.edge
  sum_edge_eq_zero := by
    simp [Fin.sum_univ_add, Q.sum_edge_eq_zero, R.sum_edge_eq_zero]

/-- The zeroth prefix vertex of a positive-length closed walk is the origin. -/
private theorem vertex_zero {n : ℕ}
    (Q : MathLab.PolygonRearrangement.ClosedWalk n) (hn : 0 < n) :
    Q.vertex ⟨0, hn⟩ = 0 := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [MathLab.PolygonRearrangement.ClosedWalk.vertex]
  have hIio : Finset.Iio (⟨0, hn⟩ : Fin n) = ∅ := by
    ext i
    simp
  rw [hIio]
  simp

/-- Rebase identity for one cyclic edge rotation.  It is the exact
prefix-sum statement behind translation invariance of the companion hull. -/
private theorem vertex_permute_finRotate_add_edge_zero
    {n : ℕ} (Q : MathLab.PolygonRearrangement.ClosedWalk n) (hn : 0 < n)
    (i : Fin n) :
    (Q.permute (finRotate n)).vertex i + Q.edge ⟨0, hn⟩ =
      Q.vertex (finRotate n i) := by
  cases n with
  | zero => omega
  | succ n =>
      let T := Q.permute (finRotate (n + 1))
      change T.vertex i + Q.edge (0 : Fin (n + 1)) =
        Q.vertex (finRotate (n + 1) i)
      refine Fin.induction ?_ (fun j ih => ?_) i
      · have hT0 : T.vertex (0 : Fin (n + 1)) = 0 := by
          simpa using vertex_zero T (Nat.succ_pos n)
        have hQ0 : Q.vertex (0 : Fin (n + 1)) = 0 := by
          simpa using vertex_zero Q (Nat.succ_pos n)
        rw [hT0, Q.vertex_finRotate (0 : Fin (n + 1)), hQ0]
      · have hrotate : finRotate (n + 1) j.castSucc = j.succ := by
          apply Fin.ext
          simp
        calc
          T.vertex j.succ + Q.edge (0 : Fin (n + 1)) =
              (T.vertex j.castSucc + T.edge j.castSucc) +
                Q.edge (0 : Fin (n + 1)) := by
                  rw [← T.vertex_finRotate j.castSucc, hrotate]
          _ = (T.vertex j.castSucc + Q.edge (0 : Fin (n + 1))) +
                Q.edge (finRotate (n + 1) j.castSucc) := by
                  simp only [T, MathLab.PolygonRearrangement.ClosedWalk.edge_permute]
                  abel
          _ = Q.vertex (finRotate (n + 1) j.castSucc) +
                Q.edge (finRotate (n + 1) j.castSucc) := by rw [ih]
          _ = Q.vertex (finRotate (n + 1) (finRotate (n + 1) j.castSucc)) :=
                (Q.vertex_finRotate (finRotate (n + 1) j.castSucc)).symm
          _ = Q.vertex (finRotate (n + 1) j.succ) := by rw [hrotate]

/-- Convex hull of the prefix vertices of a closed walk. -/
private def closedWalkHull {n : ℕ}
    (Q : MathLab.PolygonRearrangement.ClosedWalk n) : Set Point :=
  convexHull ℝ (range Q.toPolygon.vertices)

/-- The positive horizontal unit direction defining the fixed polar cut. -/
private def horizontalUnit : Point := !₂[(1 : ℝ), 0]

private def verticalUnit : Point := !₂[(0 : ℝ), 1]

private theorem continuousLinearMap_apply_eq_coordinates
    (f : StrongDual ℝ Point) (x : Point) :
    f x = f horizontalUnit * x 0 + f verticalUnit * x 1 := by
  have hx : x = x 0 • horizontalUnit + x 1 • verticalUnit := by
    ext i
    fin_cases i <;> simp [horizontalUnit, verticalUnit]
  calc
    f x = f (x 0 • horizontalUnit + x 1 • verticalUnit) := congrArg f hx
    _ = x 0 * f horizontalUnit + x 1 * f verticalUnit := by simp
    _ = f horizontalUnit * x 0 + f verticalUnit * x 1 := by ring

private theorem y_nonneg_of_inUpperHalf {x : Point}
    (hx : MathLab.PolygonRearrangement.inUpperHalf x) : 0 ≤ x 1 := by
  rcases hx with hx | ⟨hx, -⟩ <;> linarith

private theorem y_nonpos_of_not_inUpperHalf {x : Point}
    (hx : ¬MathLab.PolygonRearrangement.inUpperHalf x) : x 1 ≤ 0 := by
  by_contra h
  exact hx (Or.inl (lt_of_not_ge h))

private theorem x_nonneg_of_inUpperHalf_of_y_eq_zero {x : Point}
    (hx : MathLab.PolygonRearrangement.inUpperHalf x) (hy : x 1 = 0) :
    0 ≤ x 0 := by
  rcases hx with hx | ⟨-, hx⟩
  · linarith
  · exact hx

private theorem x_neg_of_not_inUpperHalf_of_y_eq_zero {x : Point}
    (hx : ¬MathLab.PolygonRearrangement.inUpperHalf x) (hy : x 1 = 0) :
    x 0 < 0 :=
  lt_of_not_ge (fun h => hx (Or.inr ⟨hy, h⟩))

private theorem det2_nonneg_of_polarLEIgnoringZero_of_sameHalf
    {u v : Point} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (huv : MathLab.PolygonRearrangement.polarLEIgnoringZero u v)
    (hsame : MathLab.PolygonRearrangement.inUpperHalf u ↔
      MathLab.PolygonRearrangement.inUpperHalf v) :
    0 ≤ MathLab.PlanarArea.det2 u v := by
  rcases huv with hu | hv | hp
  · exact (hu0 hu).elim
  · exact (hv0 hv).elim
  · rcases hp with hcross | ⟨-, hdet⟩
    · exact (hcross.2 (hsame.mp hcross.1)).elim
    · exact hdet

private theorem not_lower_before_upper_of_polarLEIgnoringZero
    {u v : Point} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (huv : MathLab.PolygonRearrangement.polarLEIgnoringZero u v)
    (hu : ¬MathLab.PolygonRearrangement.inUpperHalf u)
    (hv : MathLab.PolygonRearrangement.inUpperHalf v) : False := by
  rcases huv with hu' | hv' | hp
  · exact hu0 hu'
  · exact hv0 hv'
  · rcases hp with hcross | ⟨hsame, -⟩
    · exact hu hcross.1
    · exact hu (hsame.mpr hv)

private theorem not_functional_neg_pos_in_upper_of_polarLEIgnoringZero
    (f : StrongDual ℝ Point) {u v : Point}
    (ha : 0 ≤ f horizontalUnit)
    (hu : MathLab.PolygonRearrangement.inUpperHalf u)
    (hv : MathLab.PolygonRearrangement.inUpperHalf v)
    (huv : MathLab.PolygonRearrangement.polarLEIgnoringZero u v) :
    ¬(f u < 0 ∧ 0 < f v) := by
  rintro ⟨hfu, hfv⟩
  have hu0 : u ≠ 0 := by intro h; rw [h, map_zero] at hfu; linarith
  have hv0 : v ≠ 0 := by intro h; rw [h, map_zero] at hfv; linarith
  have hdet := det2_nonneg_of_polarLEIgnoringZero_of_sameHalf hu0 hv0 huv
    ⟨fun _ => hv, fun _ => hu⟩
  have huy := y_nonneg_of_inUpperHalf hu
  have hvy := y_nonneg_of_inUpperHalf hv
  have huypos : 0 < u 1 := by
    rcases lt_or_eq_of_le huy with h | h
    · exact h
    · have hux := x_nonneg_of_inUpperHalf_of_y_eq_zero hu h.symm
      have hfu0 : 0 ≤ f u := by
        rw [continuousLinearMap_apply_eq_coordinates f u, h.symm]
        simp only [mul_zero, add_zero]
        exact mul_nonneg ha hux
      linarith
  have hid : u 1 * f v - v 1 * f u =
      -(f horizontalUnit) * MathLab.PlanarArea.det2 u v := by
    rw [continuousLinearMap_apply_eq_coordinates f u,
      continuousLinearMap_apply_eq_coordinates f v]
    simp only [MathLab.PlanarArea.det2]
    ring
  have hleft : 0 < u 1 * f v - v 1 * f u := by
    have h₁ := mul_pos huypos hfv
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hvy hfu.le
    linarith
  have hright : -(f horizontalUnit) * MathLab.PlanarArea.det2 u v ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hdet
  linarith

private theorem not_functional_pos_neg_in_lower_of_polarLEIgnoringZero
    (f : StrongDual ℝ Point) {u v : Point}
    (ha : 0 ≤ f horizontalUnit)
    (hu : ¬MathLab.PolygonRearrangement.inUpperHalf u)
    (hv : ¬MathLab.PolygonRearrangement.inUpperHalf v)
    (huv : MathLab.PolygonRearrangement.polarLEIgnoringZero u v) :
    ¬(0 < f u ∧ f v < 0) := by
  rintro ⟨hfu, hfv⟩
  have hu0 : u ≠ 0 := by intro h; rw [h, map_zero] at hfu; linarith
  have hv0 : v ≠ 0 := by intro h; rw [h, map_zero] at hfv; linarith
  have hdet := det2_nonneg_of_polarLEIgnoringZero_of_sameHalf hu0 hv0 huv
    ⟨fun h => (hu h).elim, fun h => (hv h).elim⟩
  have huy := y_nonpos_of_not_inUpperHalf hu
  have hvy := y_nonpos_of_not_inUpperHalf hv
  have huyneg : u 1 < 0 := by
    rcases lt_or_eq_of_le huy with h | h
    · exact h
    · have hux := x_neg_of_not_inUpperHalf_of_y_eq_zero hu h
      have hfu0 : f u ≤ 0 := by
        rw [continuousLinearMap_apply_eq_coordinates f u, h]
        simp only [mul_zero, add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos ha hux.le
      linarith
  have hid : u 1 * f v - v 1 * f u =
      -(f horizontalUnit) * MathLab.PlanarArea.det2 u v := by
    rw [continuousLinearMap_apply_eq_coordinates f u,
      continuousLinearMap_apply_eq_coordinates f v]
    simp only [MathLab.PlanarArea.det2]
    ring
  have hleft : 0 < u 1 * f v - v 1 * f u := by
    have h₁ := mul_pos_of_neg_of_neg huyneg hfv
    have h₂ := mul_nonpos_of_nonpos_of_nonneg hvy hfu.le
    linarith
  have hright : -(f horizontalUnit) * MathLab.PlanarArea.det2 u v ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hdet
  linarith

private theorem not_functional_pos_neg_in_upper_of_polarLEIgnoringZero
    (f : StrongDual ℝ Point) {u v : Point}
    (ha : f horizontalUnit < 0)
    (hu : MathLab.PolygonRearrangement.inUpperHalf u)
    (hv : MathLab.PolygonRearrangement.inUpperHalf v)
    (huv : MathLab.PolygonRearrangement.polarLEIgnoringZero u v) :
    ¬(0 < f u ∧ f v < 0) := by
  rintro ⟨hfu, hfv⟩
  have hu0 : u ≠ 0 := by intro h; rw [h, map_zero] at hfu; linarith
  have hv0 : v ≠ 0 := by intro h; rw [h, map_zero] at hfv; linarith
  have hdet := det2_nonneg_of_polarLEIgnoringZero_of_sameHalf hu0 hv0 huv
    ⟨fun _ => hv, fun _ => hu⟩
  have huy := y_nonneg_of_inUpperHalf hu
  have hvy := y_nonneg_of_inUpperHalf hv
  have huypos : 0 < u 1 := by
    rcases lt_or_eq_of_le huy with h | h
    · exact h
    · have hux := x_nonneg_of_inUpperHalf_of_y_eq_zero hu h.symm
      have hfu0 : f u ≤ 0 := by
        rw [continuousLinearMap_apply_eq_coordinates f u, h.symm]
        simp only [mul_zero, add_zero]
        exact mul_nonpos_of_nonpos_of_nonneg ha.le hux
      linarith
  have hid : u 1 * f v - v 1 * f u =
      -(f horizontalUnit) * MathLab.PlanarArea.det2 u v := by
    rw [continuousLinearMap_apply_eq_coordinates f u,
      continuousLinearMap_apply_eq_coordinates f v]
    simp only [MathLab.PlanarArea.det2]
    ring
  have hleft : u 1 * f v - v 1 * f u < 0 := by
    have h₁ := mul_neg_of_pos_of_neg huypos hfv
    have h₂ := mul_nonneg hvy hfu.le
    linarith
  have hright : 0 ≤ -(f horizontalUnit) * MathLab.PlanarArea.det2 u v :=
    mul_nonneg (neg_nonneg.mpr ha.le) hdet
  linarith

private theorem not_functional_neg_pos_in_lower_of_polarLEIgnoringZero
    (f : StrongDual ℝ Point) {u v : Point}
    (ha : f horizontalUnit < 0)
    (hu : ¬MathLab.PolygonRearrangement.inUpperHalf u)
    (hv : ¬MathLab.PolygonRearrangement.inUpperHalf v)
    (huv : MathLab.PolygonRearrangement.polarLEIgnoringZero u v) :
    ¬(f u < 0 ∧ 0 < f v) := by
  rintro ⟨hfu, hfv⟩
  have hu0 : u ≠ 0 := by intro h; rw [h, map_zero] at hfu; linarith
  have hv0 : v ≠ 0 := by intro h; rw [h, map_zero] at hfv; linarith
  have hdet := det2_nonneg_of_polarLEIgnoringZero_of_sameHalf hu0 hv0 huv
    ⟨fun h => (hu h).elim, fun h => (hv h).elim⟩
  have huy := y_nonpos_of_not_inUpperHalf hu
  have hvy := y_nonpos_of_not_inUpperHalf hv
  have huyneg : u 1 < 0 := by
    rcases lt_or_eq_of_le huy with h | h
    · exact h
    · have hux := x_neg_of_not_inUpperHalf_of_y_eq_zero hu h
      have hfu0 : 0 < f u := by
        rw [continuousLinearMap_apply_eq_coordinates f u, h]
        simp only [mul_zero, add_zero]
        exact mul_pos_of_neg_of_neg ha hux
      linarith
  have hid : u 1 * f v - v 1 * f u =
      -(f horizontalUnit) * MathLab.PlanarArea.det2 u v := by
    rw [continuousLinearMap_apply_eq_coordinates f u,
      continuousLinearMap_apply_eq_coordinates f v]
    simp only [MathLab.PlanarArea.det2]
    ring
  have hleft : u 1 * f v - v 1 * f u < 0 := by
    have h₁ := mul_neg_of_neg_of_pos huyneg hfv
    have h₂ := mul_nonneg_of_nonpos_of_nonpos hvy hfu.le
    linarith
  have hright : 0 ≤ -(f horizontalUnit) * MathLab.PlanarArea.det2 u v :=
    mul_nonneg (neg_nonneg.mpr ha.le) hdet
  linarith

/-- The scalar support code of a based fixed-cut sorted edge trace.  The two
branches record the initial positive block or, equivalently after wraparound,
the terminal negative block.  Unlike a maximum, this expression is visibly
additive over literal edge multisets. -/
private def fixedCutSupportCode {n : ℕ}
    (Q : MathLab.PolygonRearrangement.ClosedWalk n)
    (f : StrongDual ℝ Point) : ℝ := by
  classical
  exact if 0 ≤ f horizontalUnit then
      ∑ i with MathLab.PolygonRearrangement.inUpperHalf (Q.edge i) ∧
        0 < f (Q.edge i), f (Q.edge i)
    else
      -∑ i with ¬MathLab.PolygonRearrangement.inUpperHalf (Q.edge i) ∧
        f (Q.edge i) < 0, f (Q.edge i)

/-- **AUDIT FREEZE — LINEAR SORTED MINKOWSKI PREFIX HULL.**  If two
positive-length closed edge walks and a literal interleaving of their edges
are all weakly polar-sorted across the fixed positive-horizontal cut, then
the interleaved prefix-vertex hull is exactly the Minkowski sum of the two
input prefix-vertex hulls.  The permutation acts on the literal append, so no
edge may be changed or discarded; zero edges, weak angular ties, and
lower-dimensional hulls remain in scope. -/
private theorem closedWalkHull_permute_append_eq_add_of_linearPolarSort
    {n m : ℕ} (S : MathLab.PolygonRearrangement.ClosedWalk n) (hn : 0 < n)
    (T : MathLab.PolygonRearrangement.ClosedWalk m) (hm : 0 < m)
    (hS : ∀ p : Fin n × Fin n, p.1 < p.2 →
      MathLab.PolygonRearrangement.polarLEIgnoringZero
        (S.edge p.1) (S.edge p.2))
    (hT : ∀ p : Fin m × Fin m, p.1 < p.2 →
      MathLab.PolygonRearrangement.polarLEIgnoringZero
        (T.edge p.1) (T.edge p.2))
    (υ : Equiv.Perm (Fin (n + m)))
    (hυ : ∀ p : Fin (n + m) × Fin (n + m), p.1 < p.2 →
      MathLab.PolygonRearrangement.polarLEIgnoringZero
        (((appendClosedWalk S T).permute υ).edge p.1)
        (((appendClosedWalk S T).permute υ).edge p.2)) :
    closedWalkHull ((appendClosedWalk S T).permute υ) =
      closedWalkHull S + closedWalkHull T := by
  classical
  let U := (appendClosedWalk S T).permute υ
  have hsupport : ∀ {l : ℕ}
      (R : MathLab.PolygonRearrangement.ClosedWalk l), 0 < l →
      (∀ p : Fin l × Fin l, p.1 < p.2 →
        MathLab.PolygonRearrangement.polarLEIgnoringZero
          (R.edge p.1) (R.edge p.2)) →
      ∀ f : StrongDual ℝ Point,
        (∀ x ∈ closedWalkHull R, f x ≤ fixedCutSupportCode R f) ∧
        ∃ x ∈ closedWalkHull R, f x = fixedCutSupportCode R f := by
    intro l R hl hR f
    have hclose : (∑ i : Fin l, f (R.edge i)) = 0 := by
      rw [← map_sum, R.sum_edge_eq_zero, map_zero]
    have hvertex (i : Fin l) :
        f (R.vertex i) = ∑ j ∈ Finset.Iio i, f (R.edge j) := by
      rw [MathLab.PolygonRearrangement.ClosedWalk.vertex, map_sum]
    have hmem_vertex (i : Fin l) : R.vertex i ∈ closedWalkHull R := by
      apply subset_convexHull ℝ
      exact ⟨i, rfl⟩
    have hconvex_bound
        (hbound : ∀ i : Fin l, f (R.vertex i) ≤ fixedCutSupportCode R f) :
        ∀ x ∈ closedWalkHull R, f x ≤ fixedCutSupportCode R f := by
      rw [closedWalkHull]
      apply convexHull_min
      · rintro x ⟨i, rfl⟩
        exact hbound i
      · exact convex_halfSpace_le (.mk f.map_add f.map_smul) _
    by_cases ha : 0 ≤ f horizontalUnit
    · have hcode_nonneg : 0 ≤ fixedCutSupportCode R f := by
        rw [fixedCutSupportCode, if_pos ha]
        apply Finset.sum_nonneg
        intro i hi
        exact (Finset.mem_filter.mp hi).2.2.le
      have hvertex_le (i : Fin l) :
          f (R.vertex i) ≤ fixedCutSupportCode R f := by
        by_cases htrail : ∃ j : Fin l, j < i ∧
            ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge j) ∧
            0 < f (R.edge j)
        · obtain ⟨j, hji, hjlower, hjpos⟩ := htrail
          have hj0 : R.edge j ≠ 0 := by
            intro h
            rw [h, map_zero] at hjpos
            linarith
          have hsuffix_nonneg :
              0 ≤ ∑ k ∈ Finset.Ici i, f (R.edge k) := by
            apply Finset.sum_nonneg
            intro k hk
            have hik : i ≤ k := Finset.mem_Ici.mp hk
            have hjk : j < k := lt_of_lt_of_le hji hik
            by_cases hk0 : R.edge k = 0
            · simp [hk0]
            have hrel := hR (j, k) hjk
            have hklower :
                ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge k) := by
              intro hkupper
              exact not_lower_before_upper_of_polarLEIgnoringZero
                hj0 hk0 hrel hjlower hkupper
            by_contra hkneg
            have hklt : f (R.edge k) < 0 := lt_of_not_ge hkneg
            exact not_functional_pos_neg_in_lower_of_polarLEIgnoringZero
              f ha hjlower hklower hrel ⟨hjpos, hklt⟩
          have hdisj : Disjoint (Finset.Iio i) (Finset.Ici i) := by
            rw [Finset.disjoint_left]
            intro k hklt hkle
            exact (not_le_of_gt (Finset.mem_Iio.mp hklt))
              (Finset.mem_Ici.mp hkle)
          have hunion : Finset.Iio i ∪ Finset.Ici i = Finset.univ := by
            ext k
            simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici,
              Finset.mem_univ, iff_true]
            exact lt_or_ge k i
          have hclose' := hclose
          rw [← hunion, Finset.sum_union hdisj] at hclose'
          rw [hvertex]
          linarith
        · rw [hvertex]
          calc
            (∑ j ∈ Finset.Iio i, f (R.edge j)) ≤
                ∑ j ∈ Finset.Iio i,
                  if MathLab.PolygonRearrangement.inUpperHalf (R.edge j) ∧
                    0 < f (R.edge j) then f (R.edge j) else 0 := by
              apply Finset.sum_le_sum
              intro j hj
              by_cases hp :
                  MathLab.PolygonRearrangement.inUpperHalf (R.edge j) ∧
                    0 < f (R.edge j)
              · simp [hp]
              · simp only [hp, if_false]
                by_contra hjpos
                have hjpos' : 0 < f (R.edge j) := lt_of_not_ge hjpos
                by_cases hjupper :
                    MathLab.PolygonRearrangement.inUpperHalf (R.edge j)
                · exact hp ⟨hjupper, hjpos'⟩
                · exact htrail ⟨j, Finset.mem_Iio.mp hj, hjupper, hjpos'⟩
            _ ≤ ∑ j : Fin l,
                  if MathLab.PolygonRearrangement.inUpperHalf (R.edge j) ∧
                    0 < f (R.edge j) then f (R.edge j) else 0 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              intro j hj hjnot
              split_ifs with hp
              · exact hp.2.le
              · exact le_rfl
            _ = fixedCutSupportCode R f := by
              simp only [fixedCutSupportCode, ha, if_true, Finset.sum_filter]
      have hattain : ∃ x ∈ closedWalkHull R,
          f x = fixedCutSupportCode R f := by
        let P : Finset (Fin l) := Finset.univ.filter (fun i =>
          MathLab.PolygonRearrangement.inUpperHalf (R.edge i) ∧
            0 < f (R.edge i))
        by_cases hP : P.Nonempty
        · let p : Fin l := P.max' hP
          have hpP : p ∈ P := P.max'_mem hP
          have hpupper :
              MathLab.PolygonRearrangement.inUpperHalf (R.edge p) :=
            (Finset.mem_filter.mp hpP).2.1
          have hppos : 0 < f (R.edge p) :=
            (Finset.mem_filter.mp hpP).2.2
          have hp0 : R.edge p ≠ 0 := by
            intro h
            rw [h, map_zero] at hppos
            linarith
          have hnonneg_before {j : Fin l} (hjp : j ≤ p) :
              0 ≤ f (R.edge j) := by
            by_cases hj0 : R.edge j = 0
            · simp [hj0]
            by_contra hjneg
            have hjlt0 : f (R.edge j) < 0 := lt_of_not_ge hjneg
            by_cases hjpEq : j = p
            · subst j
              linarith
            have hjlt : j < p := lt_of_le_of_ne hjp hjpEq
            have hrel := hR (j, p) hjlt
            by_cases hjupper :
                MathLab.PolygonRearrangement.inUpperHalf (R.edge j)
            · exact not_functional_neg_pos_in_upper_of_polarLEIgnoringZero
                f ha hjupper hpupper hrel ⟨hjlt0, hppos⟩
            · exact not_lower_before_upper_of_polarLEIgnoringZero
                hj0 hp0 hrel hjupper hpupper
          have hpnext : p.val + 1 < l := by
            by_contra hpn
            have hall (j : Fin l) : j ≤ p := by
              apply Fin.le_iff_val_le_val.mpr
              omega
            have hsumpos : 0 < ∑ j : Fin l, f (R.edge j) := by
              apply Finset.sum_pos'
              · intro j hj
                exact hnonneg_before (hall j)
              · exact ⟨p, Finset.mem_univ p, hppos⟩
            linarith
          let k : Fin l := ⟨p.val + 1, hpnext⟩
          have hIio : Finset.Iio k = Finset.Iic p := by
            ext j
            simp only [Finset.mem_Iio, Finset.mem_Iic]
            change j.val < p.val + 1 ↔ j.val ≤ p.val
            omega
          have hupper_before_of_pos {j : Fin l} (hjp : j ≤ p)
              (hjpos : 0 < f (R.edge j)) :
              MathLab.PolygonRearrangement.inUpperHalf (R.edge j) := by
            by_contra hjlower
            have hj0 : R.edge j ≠ 0 := by
              intro h
              rw [h, map_zero] at hjpos
              linarith
            by_cases hjpEq : j = p
            · subst j
              exact hjlower hpupper
            have hjlt : j < p := lt_of_le_of_ne hjp hjpEq
            exact not_lower_before_upper_of_polarLEIgnoringZero
              hj0 hp0 (hR (j, p) hjlt) hjlower hpupper
          have hfilter :
              (Finset.Iic p).filter (fun j =>
                MathLab.PolygonRearrangement.inUpperHalf (R.edge j) ∧
                  0 < f (R.edge j)) = P := by
            ext j
            constructor
            · intro hj
              have hj' := (Finset.mem_filter.mp hj).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'⟩
            · intro hj
              have hjP := (Finset.mem_filter.mp hj).2
              have hjle : j ≤ p := P.le_max' j hj
              exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hjle, hjP⟩
          refine ⟨R.vertex k, hmem_vertex k, ?_⟩
          rw [hvertex, hIio, fixedCutSupportCode, if_pos ha]
          change (∑ j ∈ Finset.Iic p, f (R.edge j)) = ∑ j ∈ P, f (R.edge j)
          rw [← hfilter, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j hj
          have hjle : j ≤ p := Finset.mem_Iic.mp hj
          have hjnonneg := hnonneg_before hjle
          by_cases hjpos : 0 < f (R.edge j)
          · have hjupper := hupper_before_of_pos hjle hjpos
            simp [hjupper, hjpos]
          · have hjzero : f (R.edge j) = 0 :=
              le_antisymm (le_of_not_gt hjpos) hjnonneg
            simp [hjzero]
        · have hPempty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
          let z : Fin l := ⟨0, hl⟩
          refine ⟨R.vertex z, hmem_vertex z, ?_⟩
          have hz : R.vertex z = 0 := vertex_zero R hl
          rw [hz, map_zero, fixedCutSupportCode, if_pos ha]
          have hfilter : Finset.univ.filter (fun i =>
              MathLab.PolygonRearrangement.inUpperHalf (R.edge i) ∧
                0 < f (R.edge i)) = ∅ := by
            simpa [P] using hPempty
          rw [hfilter]
          simp
      exact ⟨hconvex_bound hvertex_le, hattain⟩
    · have ha' : f horizontalUnit < 0 := lt_of_not_ge ha
      have hcode_nonneg : 0 ≤ fixedCutSupportCode R f := by
        rw [fixedCutSupportCode, if_neg ha]
        apply neg_nonneg.mpr
        apply Finset.sum_nonpos
        intro i hi
        exact (Finset.mem_filter.mp hi).2.2.le
      have hvertex_le (i : Fin l) :
          f (R.vertex i) ≤ fixedCutSupportCode R f := by
        by_cases hearly : ∃ j : Fin l, j ∈ Finset.Ici i ∧
            MathLab.PolygonRearrangement.inUpperHalf (R.edge j) ∧
            f (R.edge j) < 0
        · obtain ⟨j, hji, hjupper, hjneg⟩ := hearly
          have hj0 : R.edge j ≠ 0 := by
            intro h
            rw [h, map_zero] at hjneg
            linarith
          have hprefix_nonpos :
              ∑ k ∈ Finset.Iio i, f (R.edge k) ≤ 0 := by
            apply Finset.sum_nonpos
            intro k hk
            have hki : k < i := Finset.mem_Iio.mp hk
            have hij : i ≤ j := Finset.mem_Ici.mp hji
            have hkj : k < j := lt_of_lt_of_le hki hij
            by_cases hk0 : R.edge k = 0
            · simp [hk0]
            have hrel := hR (k, j) hkj
            by_contra hkpos
            have hkpos' : 0 < f (R.edge k) := lt_of_not_ge hkpos
            have hkupper :
                MathLab.PolygonRearrangement.inUpperHalf (R.edge k) := by
              by_contra hklower
              exact not_lower_before_upper_of_polarLEIgnoringZero
                hk0 hj0 hrel hklower hjupper
            exact not_functional_pos_neg_in_upper_of_polarLEIgnoringZero
              f ha' hkupper hjupper hrel ⟨hkpos', hjneg⟩
          rw [hvertex]
          exact hprefix_nonpos.trans hcode_nonneg
        · have hsumle :
              (∑ k with
                ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge k) ∧
                  f (R.edge k) < 0, f (R.edge k)) ≤
                ∑ k ∈ Finset.Ici i, f (R.edge k) := by
            have hsumle' :
                (∑ k : Fin l,
                  if ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge k) ∧
                    f (R.edge k) < 0 then f (R.edge k) else 0) ≤
                  ∑ k : Fin l, if i ≤ k then f (R.edge k) else 0 := by
              apply Finset.sum_le_sum
              intro k hk
              by_cases hik : i ≤ k
              · simp only [hik, if_true]
                by_cases hN :
                    ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge k) ∧
                      f (R.edge k) < 0
                · simp [hN]
                · simp only [hN, if_false]
                  by_contra hkneg
                  have hkneg' : f (R.edge k) < 0 := lt_of_not_ge hkneg
                  by_cases hkupper :
                      MathLab.PolygonRearrangement.inUpperHalf (R.edge k)
                  · exact hearly ⟨k, Finset.mem_Ici.mpr hik, hkupper, hkneg'⟩
                  · exact hN ⟨hkupper, hkneg'⟩
              · simp only [hik, if_false]
                by_cases hN :
                    ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge k) ∧
                      f (R.edge k) < 0
                · simp [hN, hN.2.le]
                · simp [hN]
            have hIci : Finset.univ.filter (fun k : Fin l => i ≤ k) =
                Finset.Ici i := by
              ext k
              simp
            calc
              (∑ k with
                  ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge k) ∧
                    f (R.edge k) < 0, f (R.edge k)) =
                  ∑ k : Fin l,
                    if ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge k) ∧
                      f (R.edge k) < 0 then f (R.edge k) else 0 := by
                rw [Finset.sum_filter]
              _ ≤ ∑ k : Fin l, if i ≤ k then f (R.edge k) else 0 := hsumle'
              _ = ∑ k ∈ Finset.Ici i, f (R.edge k) := by
                rw [← Finset.sum_filter, hIci]
          have hdisj : Disjoint (Finset.Iio i) (Finset.Ici i) := by
            rw [Finset.disjoint_left]
            intro k hklt hkle
            exact (not_le_of_gt (Finset.mem_Iio.mp hklt))
              (Finset.mem_Ici.mp hkle)
          have hunion : Finset.Iio i ∪ Finset.Ici i = Finset.univ := by
            ext k
            simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici,
              Finset.mem_univ, iff_true]
            exact lt_or_ge k i
          have hclose' := hclose
          rw [← hunion, Finset.sum_union hdisj] at hclose'
          rw [hvertex, fixedCutSupportCode, if_neg ha]
          linarith
      have hattain : ∃ x ∈ closedWalkHull R,
          f x = fixedCutSupportCode R f := by
        let N : Finset (Fin l) := Finset.univ.filter (fun i =>
          ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge i) ∧
            f (R.edge i) < 0)
        by_cases hN : N.Nonempty
        · let p : Fin l := N.min' hN
          have hpN : p ∈ N := N.min'_mem hN
          have hplower :
              ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge p) :=
            (Finset.mem_filter.mp hpN).2.1
          have hpneg : f (R.edge p) < 0 :=
            (Finset.mem_filter.mp hpN).2.2
          have hp0 : R.edge p ≠ 0 := by
            intro h
            rw [h, map_zero] at hpneg
            linarith
          have hnonpos_after {j : Fin l} (hpj : p ≤ j) :
              f (R.edge j) ≤ 0 := by
            by_cases hj0 : R.edge j = 0
            · simp [hj0]
            by_contra hjpos
            have hjpos' : 0 < f (R.edge j) := lt_of_not_ge hjpos
            by_cases hpjEq : p = j
            · subst j
              linarith
            have hpjlt : p < j := lt_of_le_of_ne hpj hpjEq
            have hrel := hR (p, j) hpjlt
            by_cases hjupper :
                MathLab.PolygonRearrangement.inUpperHalf (R.edge j)
            · exact not_lower_before_upper_of_polarLEIgnoringZero
                hp0 hj0 hrel hplower hjupper
            · exact not_functional_neg_pos_in_lower_of_polarLEIgnoringZero
                f ha' hplower hjupper hrel ⟨hpneg, hjpos'⟩
          have hlower_after_of_neg {j : Fin l} (hpj : p ≤ j)
              (hjneg : f (R.edge j) < 0) :
              ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge j) := by
            intro hjupper
            have hj0 : R.edge j ≠ 0 := by
              intro h
              rw [h, map_zero] at hjneg
              linarith
            by_cases hpjEq : p = j
            · subst j
              exact hplower hjupper
            have hpjlt : p < j := lt_of_le_of_ne hpj hpjEq
            exact not_lower_before_upper_of_polarLEIgnoringZero
              hp0 hj0 (hR (p, j) hpjlt) hplower hjupper
          have hfilter :
              (Finset.Ici p).filter (fun j =>
                ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge j) ∧
                  f (R.edge j) < 0) = N := by
            ext j
            constructor
            · intro hj
              have hj' := (Finset.mem_filter.mp hj).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'⟩
            · intro hj
              have hjN := (Finset.mem_filter.mp hj).2
              have hpj : p ≤ j := N.min'_le j hj
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ici.mpr hpj, hjN⟩
          have hsuffix :
              (∑ j ∈ Finset.Ici p, f (R.edge j)) = ∑ j ∈ N, f (R.edge j) := by
            rw [← hfilter, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro j hj
            have hpj : p ≤ j := Finset.mem_Ici.mp hj
            have hjnonpos := hnonpos_after hpj
            by_cases hjneg : f (R.edge j) < 0
            · have hjlower := hlower_after_of_neg hpj hjneg
              simp [hjlower, hjneg]
            · have hjzero : f (R.edge j) = 0 :=
                le_antisymm hjnonpos (not_lt.mp hjneg)
              simp [hjzero]
          have hdisj : Disjoint (Finset.Iio p) (Finset.Ici p) := by
            rw [Finset.disjoint_left]
            intro j hjlt hjle
            exact (not_le_of_gt (Finset.mem_Iio.mp hjlt))
              (Finset.mem_Ici.mp hjle)
          have hunion : Finset.Iio p ∪ Finset.Ici p = Finset.univ := by
            ext j
            simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici,
              Finset.mem_univ, iff_true]
            exact lt_or_ge j p
          have hclose' := hclose
          rw [← hunion, Finset.sum_union hdisj, hsuffix] at hclose'
          refine ⟨R.vertex p, hmem_vertex p, ?_⟩
          rw [hvertex, fixedCutSupportCode, if_neg ha]
          linarith
        · have hNempty : N = ∅ := Finset.not_nonempty_iff_eq_empty.mp hN
          let z : Fin l := ⟨0, hl⟩
          refine ⟨R.vertex z, hmem_vertex z, ?_⟩
          have hz : R.vertex z = 0 := vertex_zero R hl
          rw [hz, map_zero, fixedCutSupportCode, if_neg ha]
          have hfilter : Finset.univ.filter (fun i =>
              ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge i) ∧
                f (R.edge i) < 0) = ∅ := by
            simpa [N] using hNempty
          rw [hfilter]
          simp
      exact ⟨hconvex_bound hvertex_le, hattain⟩
  have hsum_perm_append (g : Point → ℝ) :
      (∑ i : Fin (n + m), g (U.edge i)) =
        (∑ i : Fin n, g (S.edge i)) + ∑ j : Fin m, g (T.edge j) := by
    calc
      (∑ i : Fin (n + m), g (U.edge i)) =
          ∑ i : Fin (n + m), g ((appendClosedWalk S T).edge (υ i)) := by
        rfl
      _ = ∑ i : Fin (n + m), g ((appendClosedWalk S T).edge i) :=
        Equiv.sum_comp υ (fun i : Fin (n + m) =>
          g ((appendClosedWalk S T).edge i))
      _ = (∑ i : Fin n, g (S.edge i)) + ∑ j : Fin m, g (T.edge j) := by
        rw [Fin.sum_univ_add]
        simp [appendClosedWalk]
  have hcode (f : StrongDual ℝ Point) :
      fixedCutSupportCode U f =
        fixedCutSupportCode S f + fixedCutSupportCode T f := by
    by_cases ha : 0 ≤ f horizontalUnit
    · have hsum := hsum_perm_append (fun e =>
          if MathLab.PolygonRearrangement.inUpperHalf e ∧ 0 < f e then f e else 0)
      simp only [fixedCutSupportCode, ha, if_true, Finset.sum_filter] at hsum ⊢
      exact hsum
    · have hsum := hsum_perm_append (fun e =>
          if ¬MathLab.PolygonRearrangement.inUpperHalf e ∧ f e < 0 then f e else 0)
      simp only [fixedCutSupportCode, ha, if_false, Finset.sum_filter] at hsum ⊢
      rw [hsum]
      ring
  have hUlength : 0 < n + m := by omega
  have hUbound (f : StrongDual ℝ Point) :=
    (hsupport U hUlength hυ f).1
  have hUattain (f : StrongDual ℝ Point) :=
    (hsupport U hUlength hυ f).2
  have hSumSupport (f : StrongDual ℝ Point) :
      (∀ x ∈ closedWalkHull S + closedWalkHull T,
        f x ≤ fixedCutSupportCode S f + fixedCutSupportCode T f) ∧
      ∃ x ∈ closedWalkHull S + closedWalkHull T,
        f x = fixedCutSupportCode S f + fixedCutSupportCode T f := by
    obtain ⟨hSbound, s, hs, hsEq⟩ := hsupport S hn hS f
    obtain ⟨hTbound, t, ht, htEq⟩ := hsupport T hm hT f
    constructor
    · rintro x ⟨s', hs', t', ht', rfl⟩
      rw [map_add]
      exact add_le_add (hSbound s' hs') (hTbound t' ht')
    · refine ⟨s + t, ⟨s, hs, t, ht, rfl⟩, ?_⟩
      rw [map_add, hsEq, htEq]
  have hHullCompact : ∀ {l : ℕ}
      (R : MathLab.PolygonRearrangement.ClosedWalk l),
      IsCompact (closedWalkHull R) := by
    intro l R
    exact (finite_range R.toPolygon.vertices).isCompact_convexHull ℝ
  have hHullConvex : ∀ {l : ℕ}
      (R : MathLab.PolygonRearrangement.ClosedWalk l),
      Convex ℝ (closedWalkHull R) := by
    intro l R
    exact convex_convexHull ℝ _
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hxnot
    obtain ⟨f, c, hsep, hcx⟩ := geometric_hahn_banach_closed_point
      ((hHullConvex S).add (hHullConvex T))
      ((hHullCompact S).add (hHullCompact T)).isClosed hxnot
    obtain ⟨y, hy, hyEq⟩ := (hSumSupport f).2
    have hxle := hUbound f x hx
    have hylt := hsep y hy
    rw [hcode f, ← hyEq] at hxle
    linarith
  · intro x hx
    by_contra hxnot
    obtain ⟨f, c, hsep, hcx⟩ := geometric_hahn_banach_closed_point
      (hHullConvex U) (hHullCompact U).isClosed hxnot
    obtain ⟨y, hy, hyEq⟩ := hUattain f
    have hxle := (hSumSupport f).1 x hx
    have hylt := hsep y hy
    rw [← hcode f, ← hyEq] at hxle
    linarith

/-- A one-edge closed walk has only the origin as a prefix vertex. -/
private theorem closedWalkHull_eq_singleton_zero_of_card_one
    (Q : MathLab.PolygonRearrangement.ClosedWalk 1) :
    closedWalkHull Q = {0} := by
  have hv (i : Fin 1) : Q.vertex i = 0 := by
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hi]
    simpa using vertex_zero Q (by omega)
  rw [closedWalkHull]
  have hrange : range Q.toPolygon.vertices = {0} := by
    ext x
    simp [MathLab.PolygonRearrangement.ClosedWalk.toPolygon, hv, eq_comm]
  rw [hrange, convexHull_singleton]

/-- One cyclic edge rotation only translates the prefix-vertex hull. -/
private theorem closedWalkHull_eq_vadd_permute_finRotate
    {n : ℕ} (Q : MathLab.PolygonRearrangement.ClosedWalk n) (hn : 0 < n) :
    closedWalkHull Q =
      Q.edge ⟨0, hn⟩ +ᵥ closedWalkHull (Q.permute (finRotate n)) := by
  let T := Q.permute (finRotate n)
  have hrange : Q.edge ⟨0, hn⟩ +ᵥ range T.toPolygon.vertices =
      range Q.toPolygon.vertices := by
    ext x
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      refine ⟨finRotate n i, ?_⟩
      simpa [T, MathLab.PolygonRearrangement.ClosedWalk.toPolygon, add_comm] using
        (vertex_permute_finRotate_add_edge_zero Q hn i).symm
    · rintro ⟨i, rfl⟩
      let j := (finRotate n).symm i
      refine ⟨T.vertex j, ⟨j, rfl⟩, ?_⟩
      have h := vertex_permute_finRotate_add_edge_zero Q hn j
      rw [Equiv.apply_symm_apply] at h
      simpa [T, MathLab.PolygonRearrangement.ClosedWalk.toPolygon, add_comm] using h
  rw [closedWalkHull, closedWalkHull, ← convexHull_vadd, hrange]

/-- Any finite cyclic cut translates, rather than changes, a closed walk's
prefix-vertex hull. -/
private theorem exists_closedWalkHull_eq_vadd_permute_finRotate_pow
    {n : ℕ} (Q : MathLab.PolygonRearrangement.ClosedWalk n) (hn : 0 < n)
    (k : ℕ) :
    ∃ a : Point, closedWalkHull Q =
      a +ᵥ closedWalkHull (Q.permute ((finRotate n) ^ k)) := by
  induction k with
  | zero =>
      refine ⟨0, ?_⟩
      have hid : Q.permute ((finRotate n) ^ 0) = Q := by
        cases Q
        rfl
      rw [hid]
      simp
  | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      let T := Q.permute ((finRotate n) ^ k)
      have hstep := closedWalkHull_eq_vadd_permute_finRotate T hn
      refine ⟨a + T.edge ⟨0, hn⟩, ?_⟩
      rw [ha, hstep, pow_succ]
      change a +ᵥ (T.edge ⟨0, hn⟩ +ᵥ closedWalkHull
        (Q.permute (((finRotate n) ^ k * finRotate n))) ) = _
      exact (add_vadd a (T.edge ⟨0, hn⟩)
        (closedWalkHull (Q.permute ((finRotate n) ^ k * finRotate n)))).symm

/-- Act independently by two permutations on the two literal blocks of a
finite append. -/
private def blockPerm {n m : ℕ} (rho : Equiv.Perm (Fin n))
    (theta : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (n + m)) :=
  ((finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)).symm).trans
    ((Equiv.sumCongr rho theta).trans finSumFinEquiv)

@[simp] private theorem blockPerm_castAdd {n m : ℕ}
    (rho : Equiv.Perm (Fin n)) (theta : Equiv.Perm (Fin m)) (i : Fin n) :
    blockPerm rho theta (Fin.castAdd m i) = Fin.castAdd m (rho i) := by
  simp [blockPerm]

@[simp] private theorem blockPerm_natAdd {n m : ℕ}
    (rho : Equiv.Perm (Fin n)) (theta : Equiv.Perm (Fin m)) (i : Fin m) :
    blockPerm rho theta (Fin.natAdd n i) = Fin.natAdd n (theta i) := by
  simp [blockPerm]

/-- A closed walk is determined by its edge function. -/
private theorem closedWalk_eq_of_edge_eq {l : ℕ}
    (A B : MathLab.PolygonRearrangement.ClosedWalk l)
    (h : A.edge = B.edge) : A = B := by
  cases A with
  | mk a ha =>
      cases B with
      | mk b hb =>
          cases h
          rfl

/-- Permuting each block of a literal append is the literal append of the
two permuted blocks. -/
private theorem permute_append_blockPerm {n m : ℕ}
    (S : MathLab.PolygonRearrangement.ClosedWalk n)
    (T : MathLab.PolygonRearrangement.ClosedWalk m)
    (rho : Equiv.Perm (Fin n)) (theta : Equiv.Perm (Fin m)) :
    (appendClosedWalk S T).permute (blockPerm rho theta) =
      appendClosedWalk (S.permute rho) (T.permute theta) := by
  apply closedWalk_eq_of_edge_eq
  funext i
  generalize hiPart : finSumFinEquiv.symm i = iPart
  have hiEq := congrArg finSumFinEquiv hiPart
  cases iPart with
  | inl j =>
      have hi : i = Fin.castAdd m j := by simpa using hiEq
      subst i
      simp [appendClosedWalk, MathLab.PolygonRearrangement.ClosedWalk.permute]
  | inr j =>
      have hi : i = Fin.natAdd n j := by simpa using hiEq
      subst i
      simp [appendClosedWalk, MathLab.PolygonRearrangement.ClosedWalk.permute]

/-- Nested edge permutations compose in the order induced by `Equiv.trans`. -/
private theorem permute_permute {l : ℕ}
    (A : MathLab.PolygonRearrangement.ClosedWalk l)
    (rho theta : Equiv.Perm (Fin l)) :
    (A.permute rho).permute theta = A.permute (theta.trans rho) := by
  apply closedWalk_eq_of_edge_eq
  rfl

/-- Translating two summand sets translates their pointwise sum by the sum
of the two translation vectors. -/
private theorem vadd_set_add_vadd_set (a b : Point) (H K : Set Point) :
    (a +ᵥ H) + (b +ᵥ K) = (a + b) +ᵥ (H + K) := by
  ext x
  simp only [Set.mem_add, Set.mem_vadd_set]
  constructor
  · rintro ⟨x₁, ⟨u, hu, hux₁⟩, x₂, ⟨v, hv, hvx₂⟩, hx⟩
    subst x₁
    subst x₂
    subst x
    refine ⟨u + v, ⟨u, hu, v, hv, rfl⟩, ?_⟩
    simp only [vadd_eq_add]
    abel
  · rintro ⟨y, ⟨u, hu, v, hv, huv⟩, hyx⟩
    subst y
    subst x
    refine ⟨a +ᵥ u, ⟨u, hu, rfl⟩, b +ᵥ v, ⟨v, hv, rfl⟩, ?_⟩
    simp only [vadd_eq_add]
    abel

/-- Extend a permutation by fixing a new leading position. -/
private def prependPerm {m : ℕ} (ρ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (1 + m)) :=
  ((finSumFinEquiv : Fin 1 ⊕ Fin m ≃ Fin (1 + m)).symm.trans
      ((Equiv.refl (Fin 1)).sumCongr ρ)).trans
    (finSumFinEquiv : Fin 1 ⊕ Fin m ≃ Fin (1 + m))

@[simp] private theorem prependPerm_castAdd {m : ℕ}
    (ρ : Equiv.Perm (Fin m)) (i : Fin 1) :
    prependPerm ρ (Fin.castAdd m i) = Fin.castAdd m i := by
  simp [prependPerm]

@[simp] private theorem prependPerm_natAdd {m : ℕ}
    (ρ : Equiv.Perm (Fin m)) (i : Fin m) :
    prependPerm ρ (Fin.natAdd 1 i) = Fin.natAdd 1 (ρ i) := by
  simp [prependPerm]

/-- Extend a permutation by fixing a new trailing position. -/
private def appendPerm {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  ((finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)).symm.trans
      (ρ.sumCongr (Equiv.refl (Fin 1)))).trans
    (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1))

@[simp] private theorem appendPerm_castAdd {n : ℕ}
    (ρ : Equiv.Perm (Fin n)) (i : Fin n) :
    appendPerm ρ (Fin.castAdd 1 i) = Fin.castAdd 1 (ρ i) := by
  simp [appendPerm]

@[simp] private theorem appendPerm_natAdd {n : ℕ}
    (ρ : Equiv.Perm (Fin n)) (i : Fin 1) :
    appendPerm ρ (Fin.natAdd n i) = Fin.natAdd n i := by
  simp [appendPerm]

/-- Prefix vertices after fixing a leading zero edge and permuting the tail
are exactly the prefix vertices of the permuted tail. -/
private theorem vertex_permute_append_prependPerm_natAdd
    {m : ℕ} (Z : MathLab.PolygonRearrangement.ClosedWalk 1)
    (S : MathLab.PolygonRearrangement.ClosedWalk m) (hZ0 : Z.edge 0 = 0)
    (ρ : Equiv.Perm (Fin m)) (hm : 0 < m) (i : Fin m) :
    ((appendClosedWalk Z S).permute (prependPerm ρ)).vertex (Fin.natAdd 1 i) =
      (S.permute ρ).vertex i := by
  cases m with
  | zero => omega
  | succ m =>
      let A := appendClosedWalk Z S
      let T := A.permute (prependPerm ρ)
      let U := S.permute ρ
      change T.vertex (Fin.natAdd 1 i) = U.vertex i
      have hT0 : T.vertex (0 : Fin (1 + (m + 1))) = 0 := by
        simpa using vertex_zero T (by omega)
      have hU0 : U.vertex (0 : Fin (m + 1)) = 0 := by
        simpa using vertex_zero U (by omega)
      have hTe0 : T.edge (0 : Fin (1 + (m + 1))) = 0 := by
        change Fin.append Z.edge S.edge
          (prependPerm ρ (0 : Fin (1 + (m + 1)))) = 0
        have hzero : (0 : Fin (1 + (m + 1))) =
            Fin.castAdd (m + 1) (0 : Fin 1) := rfl
        rw [hzero, prependPerm_castAdd, Fin.append_left, hZ0]
      refine Fin.induction ?_ (fun j ih => ?_) i
      · have hrot : finRotate (1 + (m + 1)) (0 : Fin (1 + (m + 1))) =
            Fin.natAdd 1 (0 : Fin (m + 1)) := by
          apply Fin.ext
          simp only [finRotate_apply]
          have haddlt :
              (0 : Fin (1 + (m + 1))).val +
                  (1 : Fin (1 + (m + 1))).val < 1 + (m + 1) := by
            change 0 + (1 % (1 + (m + 1))) < 1 + (m + 1)
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          rw [Fin.val_add_eq_of_add_lt haddlt]
          change 0 + (1 % (1 + (m + 1))) = 1
          rw [Nat.mod_eq_of_lt (by omega)]
        calc
          T.vertex (Fin.natAdd 1 (0 : Fin (m + 1))) =
              T.vertex (finRotate (1 + (m + 1)) (0 : Fin (1 + (m + 1)))) := by
                rw [hrot]
          _ = T.vertex 0 + T.edge 0 := T.vertex_finRotate 0
          _ = 0 := by rw [hT0, hTe0]; simp
          _ = U.vertex 0 := hU0.symm
      · have hrotT :
            finRotate (1 + (m + 1)) (Fin.natAdd 1 j.castSucc) =
              Fin.natAdd 1 j.succ := by
          apply Fin.ext
          simp only [finRotate_apply]
          have haddlt :
              (Fin.natAdd 1 j.castSucc : Fin (1 + (m + 1))).val +
                  (1 : Fin (1 + (m + 1))).val < 1 + (m + 1) := by
            change (1 + j.val) + (1 % (1 + (m + 1))) < 1 + (m + 1)
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          rw [Fin.val_add_eq_of_add_lt haddlt]
          change (1 + j.val) + (1 : Fin (1 + (m + 1))).val =
            1 + (j.val + 1)
          have hone : (1 : Fin (1 + (m + 1))).val = 1 := by
            change 1 % (1 + (m + 1)) = 1
            exact Nat.mod_eq_of_lt (by omega)
          rw [hone]
          omega
        have hrotU : finRotate (m + 1) j.castSucc = j.succ := by
          apply Fin.ext
          simp
        have hTedge : T.edge (Fin.natAdd 1 j.castSucc) = U.edge j.castSucc := by
          change Fin.append Z.edge S.edge
              (prependPerm ρ (Fin.natAdd 1 j.castSucc)) = S.edge (ρ j.castSucc)
          rw [prependPerm_natAdd, Fin.append_right]
        calc
          T.vertex (Fin.natAdd 1 j.succ) =
              T.vertex (finRotate (1 + (m + 1)) (Fin.natAdd 1 j.castSucc)) := by
                rw [hrotT]
          _ = T.vertex (Fin.natAdd 1 j.castSucc) +
                T.edge (Fin.natAdd 1 j.castSucc) :=
              T.vertex_finRotate (Fin.natAdd 1 j.castSucc)
          _ = U.vertex j.castSucc + U.edge j.castSucc := by rw [ih, hTedge]
          _ = U.vertex (finRotate (m + 1) j.castSucc) :=
              (U.vertex_finRotate j.castSucc).symm
          _ = U.vertex j.succ := by rw [hrotU]

/-- A fixed leading zero edge contributes only a duplicate origin to the
prefix-vertex range, so deleting it does not change the companion hull. -/
private theorem closedWalkHull_permute_append_prependPerm
    {m : ℕ} (Z : MathLab.PolygonRearrangement.ClosedWalk 1)
    (S : MathLab.PolygonRearrangement.ClosedWalk m) (hZ0 : Z.edge 0 = 0)
    (ρ : Equiv.Perm (Fin m)) (hm : 0 < m) :
    closedWalkHull ((appendClosedWalk Z S).permute (prependPerm ρ)) =
      closedWalkHull (S.permute ρ) := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let T := (appendClosedWalk Z S).permute (prependPerm ρ)
  let U := S.permute ρ
  have hT0 : T.vertex (0 : Fin (1 + m)) = 0 := by
    simpa using vertex_zero T (by omega)
  have hU0 : U.vertex (0 : Fin m) = 0 := by
    simpa using vertex_zero U hm
  have htail (i : Fin m) :
      T.vertex (Fin.natAdd 1 i) = U.vertex i := by
    simpa [T, U] using
      vertex_permute_append_prependPerm_natAdd Z S hZ0 ρ hm i
  have hrange : range T.toPolygon.vertices = range U.toPolygon.vertices := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      generalize hz :
          (finSumFinEquiv : Fin 1 ⊕ Fin m ≃ Fin (1 + m)).symm i = z
      cases z with
      | inl j =>
          have hi : i = Fin.castAdd m j := by
            simpa using congrArg
              (finSumFinEquiv : Fin 1 ⊕ Fin m ≃ Fin (1 + m)) hz
          have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
          rw [hj] at hi
          refine ⟨0, ?_⟩
          have hcast : Fin.castAdd m (0 : Fin 1) =
              (0 : Fin (1 + m)) := by
            apply Fin.ext
            rfl
          rw [hi, hcast]
          simpa [MathLab.PolygonRearrangement.ClosedWalk.toPolygon] using
            (hT0.trans hU0.symm).symm
      | inr j =>
          have hi : i = Fin.natAdd 1 j := by
            simpa using congrArg
              (finSumFinEquiv : Fin 1 ⊕ Fin m ≃ Fin (1 + m)) hz
          refine ⟨j, ?_⟩
          simpa [hi, MathLab.PolygonRearrangement.ClosedWalk.toPolygon] using
            (htail j).symm
    · rintro ⟨i, rfl⟩
      refine ⟨Fin.natAdd 1 i, ?_⟩
      simpa [MathLab.PolygonRearrangement.ClosedWalk.toPolygon] using
        htail i
  simpa [closedWalkHull, T, U] using congrArg (convexHull ℝ) hrange

/-- Prefix vertices before a fixed trailing zero edge are exactly those of
the permuted leading walk. -/
private theorem vertex_permute_append_appendPerm_castAdd
    {n : ℕ} (S : MathLab.PolygonRearrangement.ClosedWalk n)
    (Z : MathLab.PolygonRearrangement.ClosedWalk 1)
    (ρ : Equiv.Perm (Fin n)) (hn : 0 < n) (i : Fin n) :
    ((appendClosedWalk S Z).permute (appendPerm ρ)).vertex (Fin.castAdd 1 i) =
      (S.permute ρ).vertex i := by
  cases n with
  | zero => omega
  | succ n =>
      let A := appendClosedWalk S Z
      let T := A.permute (appendPerm ρ)
      let U := S.permute ρ
      change T.vertex (Fin.castAdd 1 i) = U.vertex i
      have hT0 : T.vertex (0 : Fin ((n + 1) + 1)) = 0 := by
        simpa using vertex_zero T (by omega)
      have hU0 : U.vertex (0 : Fin (n + 1)) = 0 := by
        simpa using vertex_zero U (by omega)
      refine Fin.induction ?_ (fun j ih => ?_) i
      · have hidx : Fin.castAdd 1 (0 : Fin (n + 1)) =
            (0 : Fin ((n + 1) + 1)) := by
          apply Fin.ext
          rfl
        rw [hidx, hT0, hU0]
      · have hrotT :
            finRotate ((n + 1) + 1) (Fin.castAdd 1 j.castSucc) =
              Fin.castAdd 1 j.succ := by
          apply Fin.ext
          simp only [finRotate_apply]
          have haddlt :
              (Fin.castAdd 1 j.castSucc : Fin ((n + 1) + 1)).val +
                  (1 : Fin ((n + 1) + 1)).val < (n + 1) + 1 := by
            change j.val + (1 % ((n + 1) + 1)) < (n + 1) + 1
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          rw [Fin.val_add_eq_of_add_lt haddlt]
          change j.val + (1 : Fin ((n + 1) + 1)).val = j.val + 1
          have hone : (1 : Fin ((n + 1) + 1)).val = 1 := by
            change 1 % ((n + 1) + 1) = 1
            exact Nat.mod_eq_of_lt (by omega)
          rw [hone]
        have hrotU : finRotate (n + 1) j.castSucc = j.succ := by
          apply Fin.ext
          simp
        have hTedge : T.edge (Fin.castAdd 1 j.castSucc) = U.edge j.castSucc := by
          change Fin.append S.edge Z.edge
              (appendPerm ρ (Fin.castAdd 1 j.castSucc)) = S.edge (ρ j.castSucc)
          rw [appendPerm_castAdd, Fin.append_left]
        calc
          T.vertex (Fin.castAdd 1 j.succ) =
              T.vertex (finRotate ((n + 1) + 1)
                (Fin.castAdd 1 j.castSucc)) := by rw [hrotT]
          _ = T.vertex (Fin.castAdd 1 j.castSucc) +
                T.edge (Fin.castAdd 1 j.castSucc) :=
              T.vertex_finRotate (Fin.castAdd 1 j.castSucc)
          _ = U.vertex j.castSucc + U.edge j.castSucc := by rw [ih, hTedge]
          _ = U.vertex (finRotate (n + 1) j.castSucc) :=
              (U.vertex_finRotate j.castSucc).symm
          _ = U.vertex j.succ := by rw [hrotU]

/-- A fixed trailing zero edge contributes only a duplicate origin to the
prefix-vertex range, so deleting it does not change the companion hull. -/
private theorem closedWalkHull_permute_append_appendPerm
    {n : ℕ} (S : MathLab.PolygonRearrangement.ClosedWalk n)
    (Z : MathLab.PolygonRearrangement.ClosedWalk 1) (hZ0 : Z.edge 0 = 0)
    (ρ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    closedWalkHull ((appendClosedWalk S Z).permute (appendPerm ρ)) =
      closedWalkHull (S.permute ρ) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let T := (appendClosedWalk S Z).permute (appendPerm ρ)
  let U := S.permute ρ
  have hprefix (i : Fin n) : T.vertex (Fin.castAdd 1 i) = U.vertex i := by
    simpa [T, U] using
      vertex_permute_append_appendPerm_castAdd S Z ρ hn i
  have hT0 : T.vertex (0 : Fin (n + 1)) = 0 := by
    simpa using vertex_zero T (by omega)
  have hU0 : U.vertex (0 : Fin n) = 0 := by
    simpa using vertex_zero U hn
  have hTailEdge : T.edge (Fin.natAdd n (0 : Fin 1)) = 0 := by
    change Fin.append S.edge Z.edge
      (appendPerm ρ (Fin.natAdd n (0 : Fin 1))) = 0
    rw [appendPerm_natAdd, Fin.append_right, hZ0]
  have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := by
    apply Fin.ext
    simp
  have hTailVertex : T.vertex (Fin.natAdd n (0 : Fin 1)) = 0 := by
    have hstep := T.vertex_finRotate (Fin.last n)
    rw [show finRotate (n + 1) (Fin.last n) = 0 by
      apply Fin.ext
      simp] at hstep
    rw [← hlast, hTailEdge, hT0] at hstep
    simpa using hstep.symm
  have hrange : range T.toPolygon.vertices = range U.toPolygon.vertices := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      generalize hz :
          (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)).symm i = z
      cases z with
      | inl j =>
          have hi : i = Fin.castAdd 1 j := by
            simpa using congrArg
              (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)) hz
          refine ⟨j, ?_⟩
          simpa [hi, MathLab.PolygonRearrangement.ClosedWalk.toPolygon] using
            (hprefix j).symm
      | inr j =>
          have hi : i = Fin.natAdd n j := by
            simpa using congrArg
              (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)) hz
          have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
          rw [hj] at hi
          refine ⟨0, ?_⟩
          simpa [hi, MathLab.PolygonRearrangement.ClosedWalk.toPolygon] using
            (hTailVertex.trans hU0.symm).symm
    · rintro ⟨i, rfl⟩
      refine ⟨Fin.castAdd 1 i, ?_⟩
      simpa [MathLab.PolygonRearrangement.ClosedWalk.toPolygon] using hprefix i
  simpa [closedWalkHull, T, U] using congrArg (convexHull ℝ) hrange

set_option maxHeartbeats 800000
/-- A zero edge placed before a linearly weak-polar-sorted tail preserves that
linear order, hence supplies cyclic cut zero for the literal append. -/
private theorem isCyclicCCWEdgeSort_permute_append_prependPerm
    {m : ℕ} (Z : MathLab.PolygonRearrangement.ClosedWalk 1)
    (S : MathLab.PolygonRearrangement.ClosedWalk m) (hZ0 : Z.edge 0 = 0)
    (ρ : Equiv.Perm (Fin m))
    (hsort : ∀ p : Fin m × Fin m, p.1 < p.2 →
      MathLab.PolygonRearrangement.polarLEIgnoringZero
        ((S.permute ρ).edge p.1) ((S.permute ρ).edge p.2)) :
    ((appendClosedWalk Z S).permute (prependPerm ρ)).IsCyclicCCWEdgeSort
      (Equiv.refl (Fin (1 + m))) := by
  let T := (appendClosedWalk Z S).permute (prependPerm ρ)
  let U := S.permute ρ
  have hhead (i : Fin 1) : T.edge (Fin.castAdd m i) = 0 := by
    change Fin.append Z.edge S.edge
      (prependPerm ρ (Fin.castAdd m i)) = 0
    rw [prependPerm_castAdd, Fin.append_left]
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hi, hZ0]
  have htail (i : Fin m) : T.edge (Fin.natAdd 1 i) = U.edge i := by
    change Fin.append Z.edge S.edge
      (prependPerm ρ (Fin.natAdd 1 i)) = S.edge (ρ i)
    rw [prependPerm_natAdd, Fin.append_right]
  refine ⟨0, ?_⟩
  rintro ⟨i, j⟩ hij
  change i < j at hij
  change MathLab.PolygonRearrangement.polarLEIgnoringZero
    (T.edge (((finRotate (1 + m)) ^ 0) i))
    (T.edge (((finRotate (1 + m)) ^ 0) j))
  simp only [pow_zero, Equiv.Perm.one_apply]
  generalize hiPart :
      (finSumFinEquiv : Fin 1 ⊕ Fin m ≃ Fin (1 + m)).symm i = iPart
  generalize hjPart :
      (finSumFinEquiv : Fin 1 ⊕ Fin m ≃ Fin (1 + m)).symm j = jPart
  have hiEq := congrArg
    (finSumFinEquiv : Fin 1 ⊕ Fin m ≃ Fin (1 + m)) hiPart
  have hjEq := congrArg
    (finSumFinEquiv : Fin 1 ⊕ Fin m ≃ Fin (1 + m)) hjPart
  cases iPart with
  | inl i0 =>
      cases jPart with
      | inl j0 =>
          have hi : i = Fin.castAdd m i0 := by simpa using hiEq
          have hj : j = Fin.castAdd m j0 := by simpa using hjEq
          have hfalse : False := by
            rw [hi, hj] at hij
            change i0.val < j0.val at hij
            omega
          exact hfalse.elim
      | inr j0 =>
          have hi : i = Fin.castAdd m i0 := by simpa using hiEq
          rw [hi, hhead]
          exact Or.inl rfl
  | inr i0 =>
      cases jPart with
      | inl j0 =>
          have hi : i = Fin.natAdd 1 i0 := by simpa using hiEq
          have hj : j = Fin.castAdd m j0 := by simpa using hjEq
          have hfalse : False := by
            rw [hi, hj] at hij
            change 1 + i0.val < j0.val at hij
            omega
          exact hfalse.elim
      | inr j0 =>
          have hi : i = Fin.natAdd 1 i0 := by simpa using hiEq
          have hj : j = Fin.natAdd 1 j0 := by simpa using hjEq
          have hij0 : i0 < j0 := by
            rw [hi, hj] at hij
            simpa using hij
          rw [hi, hj, htail, htail]
          exact hsort (i0, j0) hij0

/-- A linearly weak-polar-sorted prefix followed by a zero edge remains
linearly sorted, hence supplies cyclic cut zero for the literal append. -/
private theorem isCyclicCCWEdgeSort_permute_append_appendPerm
    {n : ℕ} (S : MathLab.PolygonRearrangement.ClosedWalk n)
    (Z : MathLab.PolygonRearrangement.ClosedWalk 1) (hZ0 : Z.edge 0 = 0)
    (ρ : Equiv.Perm (Fin n))
    (hsort : ∀ p : Fin n × Fin n, p.1 < p.2 →
      MathLab.PolygonRearrangement.polarLEIgnoringZero
        ((S.permute ρ).edge p.1) ((S.permute ρ).edge p.2)) :
    ((appendClosedWalk S Z).permute (appendPerm ρ)).IsCyclicCCWEdgeSort
      (Equiv.refl (Fin (n + 1))) := by
  let T := (appendClosedWalk S Z).permute (appendPerm ρ)
  let U := S.permute ρ
  have hprefix (i : Fin n) : T.edge (Fin.castAdd 1 i) = U.edge i := by
    change Fin.append S.edge Z.edge
      (appendPerm ρ (Fin.castAdd 1 i)) = S.edge (ρ i)
    rw [appendPerm_castAdd, Fin.append_left]
  have htail (i : Fin 1) : T.edge (Fin.natAdd n i) = 0 := by
    change Fin.append S.edge Z.edge
      (appendPerm ρ (Fin.natAdd n i)) = 0
    rw [appendPerm_natAdd, Fin.append_right]
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hi, hZ0]
  refine ⟨0, ?_⟩
  rintro ⟨i, j⟩ hij
  change i < j at hij
  change MathLab.PolygonRearrangement.polarLEIgnoringZero
    (T.edge (((finRotate (n + 1)) ^ 0) i))
    (T.edge (((finRotate (n + 1)) ^ 0) j))
  simp only [pow_zero, Equiv.Perm.one_apply]
  generalize hiPart :
      (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)).symm i = iPart
  generalize hjPart :
      (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)).symm j = jPart
  have hiEq := congrArg
    (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)) hiPart
  have hjEq := congrArg
    (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)) hjPart
  cases iPart with
  | inl i0 =>
      cases jPart with
      | inl j0 =>
          have hi : i = Fin.castAdd 1 i0 := by simpa using hiEq
          have hj : j = Fin.castAdd 1 j0 := by simpa using hjEq
          have hij0 : i0 < j0 := by
            rw [hi, hj] at hij
            change i0.val < j0.val at hij
            exact hij
          rw [hi, hj, hprefix, hprefix]
          exact hsort (i0, j0) hij0
      | inr j0 =>
          have hj : j = Fin.natAdd n j0 := by simpa using hjEq
          rw [hj, htail]
          exact Or.inr (Or.inl rfl)
  | inr i0 =>
      cases jPart with
      | inl j0 =>
          have hi : i = Fin.natAdd n i0 := by simpa using hiEq
          have hj : j = Fin.castAdd 1 j0 := by simpa using hjEq
          have hfalse : False := by
            rw [hi, hj] at hij
            change n + i0.val < j0.val at hij
            omega
          exact hfalse.elim
      | inr j0 =>
          have hi : i = Fin.natAdd n i0 := by simpa using hiEq
          have hj : j = Fin.natAdd n j0 := by simpa using hjEq
          have hfalse : False := by
            rw [hi, hj] at hij
            change n + i0.val < n + j0.val at hij
            omega
          exact hfalse.elim

/-- Inserting a fixed leading zero edge does not change the shoelace area of
the permuted tail. -/
private theorem signedArea_permute_append_prependPerm
    {m : ℕ} (Z : MathLab.PolygonRearrangement.ClosedWalk 1)
    (S : MathLab.PolygonRearrangement.ClosedWalk m) (hZ0 : Z.edge 0 = 0)
    (ρ : Equiv.Perm (Fin m)) (hm : 0 < m) :
    ((appendClosedWalk Z S).permute (prependPerm ρ)).signedArea =
      (S.permute ρ).signedArea := by
  let T := (appendClosedWalk Z S).permute (prependPerm ρ)
  let U := S.permute ρ
  have hT0 : T.vertex (0 : Fin (1 + m)) = 0 := by
    simpa using vertex_zero T (by omega)
  have hvertex (i : Fin m) :
      T.vertex (Fin.natAdd 1 i) = U.vertex i := by
    simpa [T, U] using
      vertex_permute_append_prependPerm_natAdd Z S hZ0 ρ hm i
  have hedge (i : Fin m) : T.edge (Fin.natAdd 1 i) = U.edge i := by
    change Fin.append Z.edge S.edge
      (prependPerm ρ (Fin.natAdd 1 i)) = S.edge (ρ i)
    rw [prependPerm_natAdd, Fin.append_right]
  have hnext (i : Fin m) :
      T.vertex (finRotate (1 + m) (Fin.natAdd 1 i)) =
        U.vertex (finRotate m i) := by
    rw [T.vertex_finRotate, U.vertex_finRotate, hvertex, hedge]
  have hsum :
      (∑ i : Fin (1 + m), MathLab.PlanarArea.det2
        (T.vertex i) (T.vertex (finRotate (1 + m) i))) =
      ∑ i : Fin m, MathLab.PlanarArea.det2
        (U.vertex i) (U.vertex (finRotate m i)) := by
    rw [Fin.sum_univ_add, Fin.sum_univ_one]
    have hhead : Fin.castAdd m (0 : Fin 1) =
        (0 : Fin (1 + m)) := by
      apply Fin.ext
      rfl
    rw [hhead, hT0]
    simp only [MathLab.PlanarArea.det2, PiLp.zero_apply, zero_mul, sub_self,
      zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hvertex, hnext]
  rw [← MathLab.PolygonRearrangement.ClosedWalk.polygon_signedArea_toPolygon T,
    ← MathLab.PolygonRearrangement.ClosedWalk.polygon_signedArea_toPolygon U]
  change (1 / 2 : ℝ) * (∑ i : Fin (1 + m), MathLab.PlanarArea.det2
      (T.vertex i) (T.vertex (finRotate (1 + m) i))) =
    (1 / 2 : ℝ) * (∑ i : Fin m, MathLab.PlanarArea.det2
      (U.vertex i) (U.vertex (finRotate m i)))
  rw [hsum]

/-- Inserting a fixed trailing zero edge does not change the shoelace area of
the permuted prefix. -/
private theorem signedArea_permute_append_appendPerm
    {n : ℕ} (S : MathLab.PolygonRearrangement.ClosedWalk n)
    (Z : MathLab.PolygonRearrangement.ClosedWalk 1) (hZ0 : Z.edge 0 = 0)
    (ρ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    ((appendClosedWalk S Z).permute (appendPerm ρ)).signedArea =
      (S.permute ρ).signedArea := by
  let T := (appendClosedWalk S Z).permute (appendPerm ρ)
  let U := S.permute ρ
  have hvertex (i : Fin n) :
      T.vertex (Fin.castAdd 1 i) = U.vertex i := by
    simpa [T, U] using
      vertex_permute_append_appendPerm_castAdd S Z ρ hn i
  have hedge (i : Fin n) : T.edge (Fin.castAdd 1 i) = U.edge i := by
    change Fin.append S.edge Z.edge
      (appendPerm ρ (Fin.castAdd 1 i)) = S.edge (ρ i)
    rw [appendPerm_castAdd, Fin.append_left]
  have hnext (i : Fin n) :
      T.vertex (finRotate (n + 1) (Fin.castAdd 1 i)) =
        U.vertex (finRotate n i) := by
    rw [T.vertex_finRotate, U.vertex_finRotate, hvertex, hedge]
  have hT0 : T.vertex (0 : Fin (n + 1)) = 0 := by
    simpa using vertex_zero T (by omega)
  have hTailEdge : T.edge (Fin.natAdd n (0 : Fin 1)) = 0 := by
    change Fin.append S.edge Z.edge
      (appendPerm ρ (Fin.natAdd n (0 : Fin 1))) = 0
    rw [appendPerm_natAdd, Fin.append_right, hZ0]
  have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := by
    apply Fin.ext
    simp
  have hTailVertex : T.vertex (Fin.natAdd n (0 : Fin 1)) = 0 := by
    have hstep := T.vertex_finRotate (Fin.last n)
    rw [show finRotate (n + 1) (Fin.last n) = 0 by
      apply Fin.ext
      simp] at hstep
    rw [← hlast, hTailEdge, hT0] at hstep
    simpa using hstep.symm
  have hsum :
      (∑ i : Fin (n + 1), MathLab.PlanarArea.det2
        (T.vertex i) (T.vertex (finRotate (n + 1) i))) =
      ∑ i : Fin n, MathLab.PlanarArea.det2
        (U.vertex i) (U.vertex (finRotate n i)) := by
    rw [Fin.sum_univ_add, Fin.sum_univ_one]
    have hpref :
        (∑ i : Fin n, MathLab.PlanarArea.det2
          (T.vertex (Fin.castAdd 1 i))
          (T.vertex (finRotate (n + 1) (Fin.castAdd 1 i)))) =
        ∑ i : Fin n, MathLab.PlanarArea.det2
          (U.vertex i) (U.vertex (finRotate n i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hvertex, hnext]
    rw [hpref, hTailVertex]
    simp [MathLab.PlanarArea.det2]
  rw [← MathLab.PolygonRearrangement.ClosedWalk.polygon_signedArea_toPolygon T,
    ← MathLab.PolygonRearrangement.ClosedWalk.polygon_signedArea_toPolygon U]
  change (1 / 2 : ℝ) * (∑ i : Fin (n + 1), MathLab.PlanarArea.det2
      (T.vertex i) (T.vertex (finRotate (n + 1) i))) =
    (1 / 2 : ℝ) * (∑ i : Fin n, MathLab.PlanarArea.det2
      (U.vertex i) (U.vertex (finRotate n i)))
  rw [hsum]

/-- Two cyclic weak-polar sorts of the same closed edge multiset have the
same intrinsic signed area.  This is the antisymmetric consequence of the
lower, axiom-clean edge-sort maximum theorem. -/
private theorem signedArea_sortedCompanion_eq_of_two_sorts
    {l : ℕ} (A : MathLab.PolygonRearrangement.ClosedWalk l)
    (σ : Equiv.Perm (Fin l)) (hσ : A.IsCyclicCCWEdgeSort σ)
    (τ : Equiv.Perm (Fin l)) (hτ : A.IsCyclicCCWEdgeSort τ) :
    (A.sortedCompanion σ).signedArea = (A.sortedCompanion τ).signedArea := by
  let η : Equiv.Perm (Fin l) := τ.trans σ.symm
  have hη : (A.sortedCompanion σ).IsCyclicCCWEdgeSort η := by
    rcases hτ with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    intro p hp
    simpa [η, MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion,
      MathLab.PolygonRearrangement.ClosedWalk.permute] using hk p hp
  have hwalkη :
      (A.sortedCompanion σ).sortedCompanion η = A.sortedCompanion τ := by
    cases A
    simp [η, MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion,
      MathLab.PolygonRearrangement.ClosedWalk.permute]
  have hle := MathLab.PolygonRearrangement.sortedSignedArea_max
    (A.sortedCompanion σ) η hη
  rw [hwalkη] at hle
  let θ : Equiv.Perm (Fin l) := σ.trans τ.symm
  have hθ : (A.sortedCompanion τ).IsCyclicCCWEdgeSort θ := by
    rcases hσ with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    intro p hp
    simpa [θ, MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion,
      MathLab.PolygonRearrangement.ClosedWalk.permute] using hk p hp
  have hwalkθ :
      (A.sortedCompanion τ).sortedCompanion θ = A.sortedCompanion σ := by
    cases A
    simp [θ, MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion,
      MathLab.PolygonRearrangement.ClosedWalk.permute]
  have hge := MathLab.PolygonRearrangement.sortedSignedArea_max
    (A.sortedCompanion τ) θ hθ
  rw [hwalkθ] at hge
  exact le_antisymm hle hge

/-- A one-edge closed walk has zero intrinsic signed area. -/
private theorem signedArea_eq_zero_of_card_one
    (Q : MathLab.PolygonRearrangement.ClosedWalk 1) : Q.signedArea = 0 := by
  rw [MathLab.PolygonRearrangement.ClosedWalk.signedArea, Fin.sum_univ_one]
  have hIio : Finset.Iio (0 : Fin 1) = ∅ := by
    ext i
    fin_cases i
    simp
  rw [hIio]
  simp

/-- Every positive-length companion hull is nonempty and compact. -/
private theorem companionHull_isCompact {l : ℕ}
    (Q : MathLab.PolygonRearrangement.ClosedWalk l)
    (σ : Equiv.Perm (Fin l)) : IsCompact (companionHull Q σ) := by
  exact (finite_range _).isCompact_convexHull ℝ

private theorem companionHull_nonempty {l : ℕ}
    (Q : MathLab.PolygonRearrangement.ClosedWalk l)
    (σ : Equiv.Perm (Fin l)) (hl : 0 < l) :
    (companionHull Q σ).Nonempty := by
  let i : Fin l := ⟨0, hl⟩
  exact ⟨(Q.sortedCompanion σ).toPolygon.vertices i,
    subset_convexHull ℝ _ ⟨i, rfl⟩⟩

/-- The support sum of a one-edge closed walk vanishes against every nonempty
compact body because its unique edge and outward normal are zero. -/
private theorem edgeSupportSum_eq_zero_of_card_one
    (K : Set Point) (hKcp : IsCompact K) (hKne : K.Nonempty)
    (Q : MathLab.PolygonRearrangement.ClosedWalk 1) :
    edgeSupportSum K Q = 0 := by
  have hQ0 : Q.edge (0 : Fin 1) = 0 := by
    simpa using Q.sum_edge_eq_zero
  obtain ⟨x, hx, hsupp⟩ := supportValue_eq_inner hKcp hKne (0 : Point)
  have hnormal : outwardNormal (0 : Point) = 0 := by
    ext i
    fin_cases i <;> simp [outwardNormal]
  rw [edgeSupportSum, Fin.sum_univ_one, hQ0]
  rw [hnormal]
  simpa using hsupp

/-- A singleton at the origin has zero support in every direction. -/
private theorem edgeSupportSum_singleton_zero
    {l : ℕ} (Q : MathLab.PolygonRearrangement.ClosedWalk l) :
    edgeSupportSum ({0} : Set Point) Q = 0 := by
  have hsupp (z : Point) : supportValue ({0} : Set Point) z = 0 := by
    obtain ⟨x, hx, heq⟩ := supportValue_eq_inner isCompact_singleton
      (singleton_nonempty 0) z
    have hx0 : x = 0 := by simpa using hx
    rw [heq, hx0]
    simp
  rw [edgeSupportSum]
  simp_rw [hsupp]
  simp

set_option maxHeartbeats 200000

/-- Planar Lebesgue area is invariant under translation. -/
private theorem areaReal_vadd (a : Point) (A : Set Point) :
    areaReal (a +ᵥ A) = areaReal A := by
  unfold areaReal
  congr 1
  change volume ((fun x : Point => a + x) '' A) = volume A
  rw [Set.image_add_left, measure_preimage_add]

/-- The public B90 bridge, restated in the `areaReal`/`companionHull`
vocabulary used by B97.  This lemma becomes axiom-clean exactly when the
concurrently owned B90 core becomes axiom-clean. -/
private theorem areaReal_companionHull_eq_signedArea
    {n : ℕ} (Q : MathLab.PolygonRearrangement.ClosedWalk n)
    (σ : Equiv.Perm (Fin n)) (hσ : Q.IsCyclicCCWEdgeSort σ) :
    areaReal (companionHull Q σ) = (Q.sortedCompanion σ).signedArea := by
  symm
  simpa [areaReal, companionHull,
    MathLab.PolygonRearrangement.ClosedWalk.companionArea,
    MathLab.PolygonRearrangement.hullArea] using
      MathLab.PolygonRearrangement.signedArea_sortedCompanion_eq_companionArea
        Q σ hσ

/-- **AUDIT FREEZE — STABLE ANGULAR-MERGE HULL.**  Sorting the literal
concatenation of two already cyclically sorted positive-length edge multisets
produces, up to translation, the Minkowski sum of their companion hulls.
Zero edges, weak angular ties, and lower-dimensional hulls are retained. -/
private theorem exists_stableAngularMergeHull
    {n m : ℕ} (Q : MathLab.PolygonRearrangement.ClosedWalk n)
    (σ : Equiv.Perm (Fin n)) (hσ : Q.IsCyclicCCWEdgeSort σ) (hn : 0 < n)
    (R : MathLab.PolygonRearrangement.ClosedWalk m)
    (τ : Equiv.Perm (Fin m)) (hτ : R.IsCyclicCCWEdgeSort τ) (hm : 0 < m) :
    ∃ (υ : Equiv.Perm (Fin (n + m))) (a : Point),
      (appendClosedWalk (Q.sortedCompanion σ)
        (R.sortedCompanion τ)).IsCyclicCCWEdgeSort υ ∧
      companionHull Q σ + companionHull R τ =
        a +ᵥ companionHull
          (appendClosedWalk (Q.sortedCompanion σ) (R.sortedCompanion τ)) υ := by
  by_cases hboth : n = 1 ∧ m = 1
  · rcases hboth with ⟨rfl, rfl⟩
    have hQ0 : Q.edge 0 = 0 := by
      simpa using Q.sum_edge_eq_zero
    have hR0 : R.edge 0 = 0 := by
      simpa using R.sum_edge_eq_zero
    have hQs0 (i : Fin 1) : (Q.sortedCompanion σ).edge i = 0 := by
      have hi : σ i = 0 := Subsingleton.elim _ _
      simpa [MathLab.PolygonRearrangement.ClosedWalk.edge_sortedCompanion, hi] using hQ0
    have hRs0 (i : Fin 1) : (R.sortedCompanion τ).edge i = 0 := by
      have hi : τ i = 0 := Subsingleton.elim _ _
      simpa [MathLab.PolygonRearrangement.ClosedWalk.edge_sortedCompanion, hi] using hR0
    let A : MathLab.PolygonRearrangement.ClosedWalk 2 :=
      appendClosedWalk (Q.sortedCompanion σ) (R.sortedCompanion τ)
    have hA0 (i : Fin 2) : A.edge i = 0 := by
      fin_cases i
      · change Fin.append (Q.sortedCompanion σ).edge
            (R.sortedCompanion τ).edge (Fin.castAdd 1 (0 : Fin 1)) = 0
        rw [Fin.append_left]
        exact hQs0 0
      · change Fin.append (Q.sortedCompanion σ).edge
            (R.sortedCompanion τ).edge (Fin.natAdd 1 (0 : Fin 1)) = 0
        rw [Fin.append_right]
        exact hRs0 0
    have hQvertex (i : Fin 1) : (Q.sortedCompanion σ).vertex i = 0 := by
      fin_cases i
      rw [MathLab.PolygonRearrangement.ClosedWalk.vertex]
      change (∑ j ∈ Finset.Iio (0 : Fin 1),
        (Q.sortedCompanion σ).edge j) = 0
      have hIio : Finset.Iio (0 : Fin 1) = ∅ := by
        ext j
        fin_cases j
        simp
      rw [hIio]
      simp
    have hRvertex (i : Fin 1) : (R.sortedCompanion τ).vertex i = 0 := by
      fin_cases i
      rw [MathLab.PolygonRearrangement.ClosedWalk.vertex]
      change (∑ j ∈ Finset.Iio (0 : Fin 1),
        (R.sortedCompanion τ).edge j) = 0
      have hIio : Finset.Iio (0 : Fin 1) = ∅ := by
        ext j
        fin_cases j
        simp
      rw [hIio]
      simp
    have hAvertex (i : Fin 2) : A.vertex i = 0 := by
      fin_cases i
      · rw [MathLab.PolygonRearrangement.ClosedWalk.vertex]
        change (∑ j ∈ Finset.Iio (0 : Fin 2), A.edge j) = 0
        have hIio : Finset.Iio (0 : Fin 2) = ∅ := by
          ext j
          fin_cases j <;> simp
        rw [hIio]
        simp
      · rw [MathLab.PolygonRearrangement.ClosedWalk.vertex]
        change (∑ j ∈ Finset.Iio (1 : Fin 2), A.edge j) = 0
        have hIio : Finset.Iio (1 : Fin 2) = {0} := by
          ext j
          fin_cases j <;> simp
        rw [hIio, Finset.sum_singleton, hA0]
    have hQHull : companionHull Q σ = {0} := by
      rw [companionHull]
      have hrange :
          range (Q.sortedCompanion σ).toPolygon.vertices = {0} := by
        ext x
        simp [MathLab.PolygonRearrangement.ClosedWalk.toPolygon, hQvertex, eq_comm]
      rw [hrange, convexHull_singleton]
    have hRHull : companionHull R τ = {0} := by
      rw [companionHull]
      have hrange :
          range (R.sortedCompanion τ).toPolygon.vertices = {0} := by
        ext x
        simp [MathLab.PolygonRearrangement.ClosedWalk.toPolygon, hRvertex, eq_comm]
      rw [hrange, convexHull_singleton]
    have hAHull : companionHull A (Equiv.refl (Fin 2)) = {0} := by
      rw [companionHull]
      have hAid : A.sortedCompanion (Equiv.refl (Fin 2)) = A := by
        cases A
        rfl
      rw [hAid]
      have hrange : range A.toPolygon.vertices = {0} := by
        ext x
        simp [MathLab.PolygonRearrangement.ClosedWalk.toPolygon, hAvertex, eq_comm]
      rw [hrange, convexHull_singleton]
    refine ⟨Equiv.refl (Fin 2), 0, ?_, ?_⟩
    · refine ⟨0, ?_⟩
      rintro ⟨i, j⟩ hij
      fin_cases i <;> fin_cases j
      all_goals norm_num at hij
      exact Or.inl (hA0 0)
    · change companionHull Q σ + companionHull R τ =
          (0 : Point) +ᵥ companionHull A (Equiv.refl (Fin 2))
      rw [hQHull, hRHull, hAHull]
      simp
  · /- AUDITED CORE REMAINDER (B97-SCRATCH-ANGULAR-MERGE-HULL): stable
      weak-angular interleaving and prefix-hull/Minkowski identification when
      at least one input has more than one edge. -/
    by_cases hn1 : n = 1
    · subst n
      let Z := Q.sortedCompanion σ
      let S := R.sortedCompanion τ
      have hZ0 : Z.edge (0 : Fin 1) = 0 := by
        simpa using Z.sum_edge_eq_zero
      rcases hτ with ⟨k, hk⟩
      let ρ : Equiv.Perm (Fin m) := (finRotate m) ^ k
      let U := S.permute ρ
      have hlinear : ∀ p : Fin m × Fin m, p.1 < p.2 →
          MathLab.PolygonRearrangement.polarLEIgnoringZero
            (U.edge p.1) (U.edge p.2) := by
        intro p hp
        simpa [U, S, ρ,
          MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion,
          MathLab.PolygonRearrangement.ClosedWalk.permute] using hk p hp
      let A := appendClosedWalk Z S
      let υ : Equiv.Perm (Fin (1 + m)) := prependPerm ρ
      have hAsort : A.IsCyclicCCWEdgeSort υ := by
        rcases isCyclicCCWEdgeSort_permute_append_prependPerm
            Z S hZ0 ρ hlinear with ⟨cut, hcut⟩
        refine ⟨cut, ?_⟩
        intro p hp
        simpa [A, υ, MathLab.PolygonRearrangement.ClosedWalk.permute] using
          hcut p hp
      obtain ⟨a, ha⟩ :=
        exists_closedWalkHull_eq_vadd_permute_finRotate_pow S hm k
      have hAU : closedWalkHull (A.permute υ) = closedWalkHull U := by
        simpa [A, υ, U] using
          closedWalkHull_permute_append_prependPerm Z S hZ0 ρ hm
      have hZHull : closedWalkHull Z = {0} :=
        closedWalkHull_eq_singleton_zero_of_card_one Z
      refine ⟨υ, a, hAsort, ?_⟩
      change closedWalkHull Z + closedWalkHull S =
        a +ᵥ closedWalkHull (A.permute υ)
      rw [hZHull, hAU]
      simpa [U, ρ] using ha
    · by_cases hm1 : m = 1
      · subst m
        let S := Q.sortedCompanion σ
        let Z := R.sortedCompanion τ
        have hZ0 : Z.edge (0 : Fin 1) = 0 := by
          simpa using Z.sum_edge_eq_zero
        rcases hσ with ⟨k, hk⟩
        let ρ : Equiv.Perm (Fin n) := (finRotate n) ^ k
        let U := S.permute ρ
        have hlinear : ∀ p : Fin n × Fin n, p.1 < p.2 →
            MathLab.PolygonRearrangement.polarLEIgnoringZero
              (U.edge p.1) (U.edge p.2) := by
          intro p hp
          simpa [U, S, ρ,
            MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion,
            MathLab.PolygonRearrangement.ClosedWalk.permute] using hk p hp
        let A := appendClosedWalk S Z
        let υ : Equiv.Perm (Fin (n + 1)) := appendPerm ρ
        have hAsort : A.IsCyclicCCWEdgeSort υ := by
          rcases isCyclicCCWEdgeSort_permute_append_appendPerm
              S Z hZ0 ρ hlinear with ⟨cut, hcut⟩
          refine ⟨cut, ?_⟩
          intro p hp
          simpa [A, υ, MathLab.PolygonRearrangement.ClosedWalk.permute] using
            hcut p hp
        obtain ⟨a, ha⟩ :=
          exists_closedWalkHull_eq_vadd_permute_finRotate_pow S hn k
        have hAU : closedWalkHull (A.permute υ) = closedWalkHull U := by
          simpa [A, υ, U] using
            closedWalkHull_permute_append_appendPerm S Z hZ0 ρ hn
        have hZHull : closedWalkHull Z = {0} :=
          closedWalkHull_eq_singleton_zero_of_card_one Z
        refine ⟨υ, a, hAsort, ?_⟩
        change closedWalkHull S + closedWalkHull Z =
          a +ᵥ closedWalkHull (A.permute υ)
        rw [hZHull, hAU]
        simpa [U, ρ] using ha
      · /- Remaining audited core: both inputs have at least two edges; this
          is the genuine stable weak-angular merge. -/
        let S := Q.sortedCompanion σ
        let T := R.sortedCompanion τ
        rcases hσ with ⟨k, hk⟩
        rcases hτ with ⟨q, hq⟩
        let rho : Equiv.Perm (Fin n) := (finRotate n) ^ k
        let theta : Equiv.Perm (Fin m) := (finRotate m) ^ q
        let S0 := S.permute rho
        let T0 := T.permute theta
        have hSlinear : ∀ p : Fin n × Fin n, p.1 < p.2 →
            MathLab.PolygonRearrangement.polarLEIgnoringZero
              (S0.edge p.1) (S0.edge p.2) := by
          intro p hp
          simpa [S0, S, rho,
            MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion,
            MathLab.PolygonRearrangement.ClosedWalk.permute] using hk p hp
        have hTlinear : ∀ p : Fin m × Fin m, p.1 < p.2 →
            MathLab.PolygonRearrangement.polarLEIgnoringZero
              (T0.edge p.1) (T0.edge p.2) := by
          intro p hp
          simpa [T0, T, theta,
            MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion,
            MathLab.PolygonRearrangement.ClosedWalk.permute] using hq p hp
        let A := appendClosedWalk S T
        let beta : Equiv.Perm (Fin (n + m)) := blockPerm rho theta
        let B := appendClosedWalk S0 T0
        have hAB : A.permute beta = B := by
          simpa [A, B, beta] using
            permute_append_blockPerm S T rho theta
        obtain ⟨gamma, r, hgamma⟩ :=
          MathLab.PolygonRearrangement.exists_isCyclicCCWEdgeSort B
        let delta : Equiv.Perm (Fin (n + m)) :=
          ((finRotate (n + m)) ^ r).trans gamma
        have hdeltalinear : ∀ p : Fin (n + m) × Fin (n + m),
            p.1 < p.2 → MathLab.PolygonRearrangement.polarLEIgnoringZero
              ((B.permute delta).edge p.1)
              ((B.permute delta).edge p.2) := by
          intro p hp
          simpa [delta, MathLab.PolygonRearrangement.ClosedWalk.permute] using
            hgamma p hp
        have hmerge : closedWalkHull (B.permute delta) =
            closedWalkHull S0 + closedWalkHull T0 := by
          simpa [B] using
            closedWalkHull_permute_append_eq_add_of_linearPolarSort
              S0 hn T0 hm hSlinear hTlinear delta hdeltalinear
        let upsilon : Equiv.Perm (Fin (n + m)) := delta.trans beta
        have hAU : A.permute upsilon = B.permute delta := by
          calc
            A.permute upsilon = A.permute (delta.trans beta) := by rfl
            _ = (A.permute beta).permute delta :=
              (permute_permute A beta delta).symm
            _ = B.permute delta := by rw [hAB]
        have hAlinear : ∀ p : Fin (n + m) × Fin (n + m),
            p.1 < p.2 → MathLab.PolygonRearrangement.polarLEIgnoringZero
              ((A.permute upsilon).edge p.1)
              ((A.permute upsilon).edge p.2) := by
          intro p hp
          rw [hAU]
          exact hdeltalinear p hp
        have hAsort : A.IsCyclicCCWEdgeSort upsilon := by
          refine ⟨0, ?_⟩
          intro p hp
          simpa [MathLab.PolygonRearrangement.ClosedWalk.permute] using
            hAlinear p hp
        have hmergeA : closedWalkHull (A.permute upsilon) =
            closedWalkHull S0 + closedWalkHull T0 := by
          rw [hAU]
          exact hmerge
        obtain ⟨a, ha⟩ :=
          exists_closedWalkHull_eq_vadd_permute_finRotate_pow S hn k
        obtain ⟨b, hb⟩ :=
          exists_closedWalkHull_eq_vadd_permute_finRotate_pow T hm q
        refine ⟨upsilon, a + b, hAsort, ?_⟩
        change closedWalkHull S + closedWalkHull T =
          (a + b) +ᵥ closedWalkHull (A.permute upsilon)
        rw [ha, hb, hmergeA]
        exact vadd_set_add_vadd_set a b (closedWalkHull S0) (closedWalkHull T0)

/-! ### Routine finite pair-determinant algebra for the coefficient core -/

/-- Ordered pair-determinant sum of a vector list. -/
private def scratchPairDetSum : List Point → ℝ
  | [] => 0
  | u :: l => (l.map (MathLab.PlanarArea.det2 u)).sum + scratchPairDetSum l

/-- The list pair-determinant sum is the upper-triangular finite sum used by
`ClosedWalk.signedArea`. -/
private theorem scratchPairDetSum_ofFn {n : ℕ} (f : Fin n → Point) :
    scratchPairDetSum (List.ofFn f) =
      ∑ j : Fin n, ∑ i ∈ Finset.Iio j,
        MathLab.PlanarArea.det2 (f i) (f j) := by
  induction n with
  | zero => simp [scratchPairDetSum]
  | succ n ih =>
      rw [List.ofFn_succ]
      simp only [scratchPairDetSum]
      rw [Fin.sum_univ_succ]
      have hzero : (∑ i ∈ Finset.Iio (0 : Fin (n + 1)),
          MathLab.PlanarArea.det2 (f i) (f 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact (Fin.not_lt_zero i (Finset.mem_Iio.mp hi)).elim
      simp only [hzero, zero_add]
      have hinner (j : Fin n) :
          (∑ i ∈ Finset.Iio j.succ,
              MathLab.PlanarArea.det2 (f i) (f j.succ)) =
            MathLab.PlanarArea.det2 (f 0) (f j.succ) +
              ∑ i ∈ Finset.Iio j,
                MathLab.PlanarArea.det2 (f i.succ) (f j.succ) := by
        have hset : Finset.Iio j.succ =
            insert 0 ((Finset.Iio j).map (Fin.succEmb n)) := by
          ext i
          refine Fin.cases ?_ (fun k => ?_) i
          · simp
          · simp
        rw [hset, Finset.sum_insert (by simp), Finset.sum_map]
        congr 1
      simp_rw [hinner]
      simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
      rw [ih (fun i => f i.succ), Finset.sum_add_distrib]

/-- The scratch list normalization equals twice intrinsic signed area. -/
private theorem scratchPairDetSum_edges {n : ℕ}
    (Q : MathLab.PolygonRearrangement.ClosedWalk n) :
    scratchPairDetSum (List.ofFn Q.edge) = 2 * Q.signedArea := by
  rw [scratchPairDetSum_ofFn]
  simp only [MathLab.PolygonRearrangement.ClosedWalk.signedArea]
  ring

private def nonzeroPoint (v : Point) : Bool := decide (v ≠ 0)

@[simp] private theorem det2_zero_left_scratch (v : Point) :
    MathLab.PlanarArea.det2 0 v = 0 := by
  simp [MathLab.PlanarArea.det2]

@[simp] private theorem det2_zero_right_scratch (v : Point) :
    MathLab.PlanarArea.det2 v 0 = 0 := by
  simp [MathLab.PlanarArea.det2]

private theorem sum_det2_filter_ne_zero (u : Point) (l : List Point) :
    ((l.filter nonzeroPoint).map
      (MathLab.PlanarArea.det2 u)).sum =
      (l.map (MathLab.PlanarArea.det2 u)).sum := by
  induction l with
  | nil => simp
  | cons v l ih =>
      by_cases hv : v = 0
      · subst v
        simp [nonzeroPoint, ih, MathLab.PlanarArea.det2]
      · simp [nonzeroPoint, hv, ih]

/-- Removing zero vectors does not alter an ordered pair-determinant sum. -/
private theorem scratchPairDetSum_filter_ne_zero (l : List Point) :
    scratchPairDetSum (l.filter nonzeroPoint) = scratchPairDetSum l := by
  induction l with
  | nil => simp [scratchPairDetSum]
  | cons u l ih =>
      by_cases hu : u = 0
      · subst u
        have hsum : (l.map (MathLab.PlanarArea.det2 0)).sum = 0 := by
          have hmap : l.map (MathLab.PlanarArea.det2 0) =
              l.map (fun _ : Point => (0 : ℝ)) := by
            apply List.map_congr_left
            intro v hv
            exact det2_zero_left_scratch v
          rw [hmap]
          simp
        rw [List.filter_cons]
        simp only [show nonzeroPoint 0 = false by simp [nonzeroPoint],
          Bool.false_eq_true, if_false, scratchPairDetSum, ih, hsum, zero_add]
      · simp only [List.filter_cons]
        rw [if_pos (by simp [nonzeroPoint, hu])]
        simp only [scratchPairDetSum, ih]
        rw [sum_det2_filter_ne_zero]

/-- **AUDITED PRODUCTION HELPER — FIXED-CUT ANGULAR-MERGE SUPPORT COEFFICIENT.**
For two positive-length closed edge walks displayed in weak polar order at
the positive-horizontal cut, every weakly sorted literal interleaving has
the exact cross term given by the support sum of the second prefix hull
against the first edge walk.  Zero edges, weak angular ties, and
lower-dimensional prefix hulls remain in scope. -/
private theorem
    signedArea_permute_append_eq_add_add_edgeSupportSum_of_linearPolarSort
    {n m : ℕ} (S : MathLab.PolygonRearrangement.ClosedWalk n) (hn : 0 < n)
    (T : MathLab.PolygonRearrangement.ClosedWalk m) (hm : 0 < m)
    (hS : ∀ p : Fin n × Fin n, p.1 < p.2 →
      MathLab.PolygonRearrangement.polarLEIgnoringZero
        (S.edge p.1) (S.edge p.2))
    (hT : ∀ p : Fin m × Fin m, p.1 < p.2 →
      MathLab.PolygonRearrangement.polarLEIgnoringZero
        (T.edge p.1) (T.edge p.2))
    (upsilon : Equiv.Perm (Fin (n + m)))
    (hupsilon : ∀ p : Fin (n + m) × Fin (n + m), p.1 < p.2 →
      MathLab.PolygonRearrangement.polarLEIgnoringZero
        (((appendClosedWalk S T).permute upsilon).edge p.1)
        (((appendClosedWalk S T).permute upsilon).edge p.2)) :
    ((appendClosedWalk S T).permute upsilon).signedArea =
      S.signedArea + T.signedArea + edgeSupportSum (closedWalkHull T) S := by
  classical
  let U := (appendClosedWalk S T).permute upsilon
  let lS : List Point := List.ofFn S.edge
  let lT : List Point := List.ofFn T.edge
  let lU : List Point := List.ofFn U.edge
  have hlSsort : lS.Pairwise
      MathLab.PolygonRearrangement.polarLEIgnoringZero := by
    simp only [lS, List.pairwise_ofFn]
    intro i j hij
    exact hS (i, j) hij
  have hlTsort : lT.Pairwise
      MathLab.PolygonRearrangement.polarLEIgnoringZero := by
    simp only [lT, List.pairwise_ofFn]
    intro i j hij
    exact hT (i, j) hij
  have hlUsort : lU.Pairwise
      MathLab.PolygonRearrangement.polarLEIgnoringZero := by
    simp only [lU, List.pairwise_ofFn]
    intro i j hij
    exact hupsilon (i, j) hij
  have hlUperm : lU.Perm (lS ++ lT) := by
    have hp := Equiv.Perm.ofFn_comp_perm upsilon
      (appendClosedWalk S T).edge
    change (List.ofFn ((appendClosedWalk S T).edge ∘ upsilon)).Perm
      (List.ofFn S.edge ++ List.ofFn T.edge)
    simpa [appendClosedWalk] using hp
  let K : Point → Point → ℝ := fun a b =>
    if MathLab.PolygonRearrangement.polarLEIgnoringZero a b then
      MathLab.PlanarArea.det2 a b else MathLab.PlanarArea.det2 b a
  have hdetAnti (a b : Point) :
      MathLab.PlanarArea.det2 b a = -MathLab.PlanarArea.det2 a b := by
    simp only [MathLab.PlanarArea.det2]
    ring
  have hpolarTotal (a b : Point) :
      MathLab.PolygonRearrangement.polarLE a b ∨
        MathLab.PolygonRearrangement.polarLE b a := by
    unfold MathLab.PolygonRearrangement.polarLE
    by_cases ha : MathLab.PolygonRearrangement.inUpperHalf a <;>
      by_cases hb : MathLab.PolygonRearrangement.inUpperHalf b
    · rcases le_total 0 (MathLab.PlanarArea.det2 a b) with h | h
      · exact Or.inl (Or.inr ⟨⟨fun _ => hb, fun _ => ha⟩, h⟩)
      · exact Or.inr (Or.inr
          ⟨⟨fun _ => ha, fun _ => hb⟩, by rw [hdetAnti]; linarith⟩)
    · exact Or.inl (Or.inl ⟨ha, hb⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)
    · rcases le_total 0 (MathLab.PlanarArea.det2 a b) with h | h
      · exact Or.inl (Or.inr
          ⟨⟨fun hab => False.elim (ha hab),
              fun hba => False.elim (hb hba)⟩, h⟩)
      · exact Or.inr (Or.inr
          ⟨⟨fun hba => False.elim (hb hba),
              fun hab => False.elim (ha hab)⟩,
            by rw [hdetAnti]; linarith⟩)
  have hRTotal (a b : Point) :
      MathLab.PolygonRearrangement.polarLEIgnoringZero a b ∨
        MathLab.PolygonRearrangement.polarLEIgnoringZero b a := by
    by_cases ha : a = 0
    · exact Or.inl (Or.inl ha)
    by_cases hb : b = 0
    · exact Or.inr (Or.inl hb)
    rcases hpolarTotal a b with hab | hba
    · exact Or.inl (Or.inr (Or.inr hab))
    · exact Or.inr (Or.inr (Or.inr hba))
  have hmutualDetZero (a b : Point)
      (hab : MathLab.PolygonRearrangement.polarLEIgnoringZero a b)
      (hba : MathLab.PolygonRearrangement.polarLEIgnoringZero b a) :
      MathLab.PlanarArea.det2 a b = 0 := by
    rcases hab with ha0 | hb0 | hab
    · simp [ha0, MathLab.PlanarArea.det2]
    · simp [hb0, MathLab.PlanarArea.det2]
    rcases hba with hb0 | ha0 | hba
    · simp [hb0, MathLab.PlanarArea.det2]
    · simp [ha0, MathLab.PlanarArea.det2]
    unfold MathLab.PolygonRearrangement.polarLE at hab hba
    rcases hab with ⟨ha, hb⟩ | ⟨hsame, hdet⟩
    · rcases hba with ⟨hb', ha'⟩ | ⟨hsame', hdet'⟩
      · exact (ha' ha).elim
      · exact (hb (hsame'.mpr ha)).elim
    · rcases hba with ⟨hb, ha⟩ | ⟨hsame', hdet'⟩
      · exact (ha (hsame.mpr hb)).elim
      · rw [hdetAnti] at hdet'
        linarith
  have hKsymm (a b : Point) : K a b = K b a := by
    dsimp only [K]
    by_cases hab : MathLab.PolygonRearrangement.polarLEIgnoringZero a b
    · rw [if_pos hab]
      by_cases hba : MathLab.PolygonRearrangement.polarLEIgnoringZero b a
      · rw [if_pos hba, hmutualDetZero a b hab hba,
          hmutualDetZero b a hba hab]
      · rw [if_neg hba]
    · have hba := (hRTotal a b).resolve_left hab
      rw [if_neg hab, if_pos hba]
  have hKdiag (a : Point) : K a a = 0 := by
    dsimp only [K]
    split <;> simp only [MathLab.PlanarArea.det2] <;> ring
  have hKrel {a b : Point}
      (hab : MathLab.PolygonRearrangement.polarLEIgnoringZero a b) :
      K a b = MathLab.PlanarArea.det2 a b := by
    simp only [K, if_pos hab]
  have hpairDouble (l : List Point)
      (hl : l.Pairwise MathLab.PolygonRearrangement.polarLEIgnoringZero) :
      2 * scratchPairDetSum l =
        (l.map (fun a => (l.map (K a)).sum)).sum := by
    induction l with
    | nil => simp [scratchPairDetSum]
    | cons a l ih =>
        simp only [List.pairwise_cons] at hl
        rcases hl with ⟨ha, hll⟩
        have hk : (l.map (K a)).sum =
            (l.map (MathLab.PlanarArea.det2 a)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro x hx
          exact hKrel (ha x hx)
        have hks : (l.map (fun x => K x a)).sum =
            (l.map (K a)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro x hx
          exact hKsymm x a
        simp only [scratchPairDetSum, List.map_cons, List.sum_cons,
          hKdiag, zero_add]
        rw [List.sum_map_add, hk, hks, hk, ← ih hll]
        ring
  let D : List Point → ℝ :=
    fun l => (l.map (fun a => (l.map (K a)).sum)).sum
  let C : ℝ := (lS.map (fun a => (lT.map (K a)).sum)).sum
  have hD_perm {a b : List Point} (hp : a.Perm b) : D a = D b := by
    have hinner (x : Point) :
        (a.map (K x)).sum = (b.map (K x)).sum :=
      (hp.map (K x)).sum_eq
    calc
      D a = (a.map (fun x => (b.map (K x)).sum)).sum := by
        dsimp only [D]
        apply congrArg List.sum
        apply List.map_congr_left
        intro x hx
        exact hinner x
      _ = (b.map (fun x => (b.map (K x)).sum)).sum :=
        (hp.map (fun x => (b.map (K x)).sum)).sum_eq
      _ = D b := rfl
  have hsum_swap (a b : List Point) :
      (b.map (fun y => (a.map (fun x => K x y)).sum)).sum =
        (a.map (fun x => (b.map (K x)).sum)).sum := by
    induction a with
    | nil => simp
    | cons x a ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [List.sum_map_add, ih]
  have hcross_swap :
      (lT.map (fun b => (lS.map (K b)).sum)).sum = C := by
    calc
      (lT.map (fun b => (lS.map (K b)).sum)).sum =
          (lT.map (fun b => (lS.map (fun a => K a b)).sum)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro b hb
        apply congrArg List.sum
        apply List.map_congr_left
        intro a ha
        exact hKsymm b a
      _ = (lS.map (fun a => (lT.map (K a)).sum)).sum :=
        hsum_swap lS lT
      _ = C := rfl
  have hD_append : D (lS ++ lT) = D lS + D lT + 2 * C := by
    dsimp only [D, C]
    simp only [List.map_append, List.sum_append, List.sum_map_add]
    rw [hcross_swap]
    ring
  have hDU : D lU = D lS + D lT + 2 * C := by
    rw [hD_perm hlUperm, hD_append]
  have hK_formula_nonneg (e t : Point) (hey : 0 ≤ e 1) :
      K e t =
        2 * (if MathLab.PolygonRearrangement.inUpperHalf t ∧
          0 < MathLab.PlanarArea.det2 t e then
            MathLab.PlanarArea.det2 t e else 0) -
          MathLab.PlanarArea.det2 t e := by
    by_cases he0 : e = 0
    · subst e
      simp [K, MathLab.PolygonRearrangement.polarLEIgnoringZero,
        MathLab.PlanarArea.det2]
    by_cases ht0 : t = 0
    · subst t
      simp [K, MathLab.PolygonRearrangement.polarLEIgnoringZero,
        MathLab.PlanarArea.det2]
    by_cases he : MathLab.PolygonRearrangement.inUpperHalf e
    · by_cases ht : MathLab.PolygonRearrangement.inUpperHalf t
      · by_cases hg : 0 < MathLab.PlanarArea.det2 t e
        · have hnot :
              ¬MathLab.PolygonRearrangement.polarLEIgnoringZero e t := by
            intro hrel
            have hd := det2_nonneg_of_polarLEIgnoringZero_of_sameHalf
              he0 ht0 hrel ⟨fun _ => ht, fun _ => he⟩
            rw [hdetAnti e t] at hg
            linarith
          rw [show K e t = MathLab.PlanarArea.det2 t e by simp [K, hnot]]
          rw [if_pos ⟨ht, hg⟩]
          ring
        · have hrel :
              MathLab.PolygonRearrangement.polarLEIgnoringZero e t := by
            refine Or.inr (Or.inr (Or.inr ⟨⟨fun _ => ht, fun _ => he⟩, ?_⟩))
            have ha := hdetAnti e t
            linarith
          rw [hKrel hrel]
          rw [if_neg (fun h => hg h.2)]
          rw [hdetAnti e t]
          ring
      · have hrel :
            MathLab.PolygonRearrangement.polarLEIgnoringZero e t :=
          Or.inr (Or.inr (Or.inl ⟨he, ht⟩))
        rw [hKrel hrel]
        rw [if_neg (fun h => ht h.1)]
        rw [hdetAnti e t]
        ring
    · have hey0 : e 1 = 0 :=
          le_antisymm (y_nonpos_of_not_inUpperHalf he) hey
      have hex : e 0 < 0 :=
        x_neg_of_not_inUpperHalf_of_y_eq_zero he hey0
      by_cases ht : MathLab.PolygonRearrangement.inUpperHalf t
      · have hnot :
            ¬MathLab.PolygonRearrangement.polarLEIgnoringZero e t :=
          fun hrel => not_lower_before_upper_of_polarLEIgnoringZero
            he0 ht0 hrel he ht
        have htY : 0 ≤ t 1 := y_nonneg_of_inUpperHalf ht
        have hg0 : 0 ≤ MathLab.PlanarArea.det2 t e := by
          have hp : t 1 * e 0 ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos htY hex.le
          simp only [MathLab.PlanarArea.det2, hey0, mul_zero, zero_sub]
          linarith
        rw [show K e t = MathLab.PlanarArea.det2 t e by simp [K, hnot]]
        by_cases hg : 0 < MathLab.PlanarArea.det2 t e
        · rw [if_pos ⟨ht, hg⟩]
          ring
        · have hgz : MathLab.PlanarArea.det2 t e = 0 :=
            le_antisymm (not_lt.mp hg) hg0
          rw [if_neg (fun h => hg h.2), hgz]
          ring
      · have htY : t 1 ≤ 0 := y_nonpos_of_not_inUpperHalf ht
        have hg : MathLab.PlanarArea.det2 t e ≤ 0 := by
          have hp : 0 ≤ t 1 * e 0 :=
            mul_nonneg_of_nonpos_of_nonpos htY hex.le
          simp only [MathLab.PlanarArea.det2, hey0, mul_zero, zero_sub]
          linarith
        have hrel :
            MathLab.PolygonRearrangement.polarLEIgnoringZero e t := by
          refine Or.inr (Or.inr (Or.inr
            ⟨⟨fun h => (he h).elim, fun h => (ht h).elim⟩, ?_⟩))
          have ha := hdetAnti e t
          linarith
        rw [hKrel hrel]
        rw [if_neg (fun h => ht h.1)]
        rw [hdetAnti e t]
        ring
  have hK_formula_neg (e t : Point) (hey : e 1 < 0) :
      K e t =
        -2 * (if ¬MathLab.PolygonRearrangement.inUpperHalf t ∧
          MathLab.PlanarArea.det2 t e < 0 then
            MathLab.PlanarArea.det2 t e else 0) +
          MathLab.PlanarArea.det2 t e := by
    have he : ¬MathLab.PolygonRearrangement.inUpperHalf e := by
      intro he
      linarith [y_nonneg_of_inUpperHalf he]
    have he0 : e ≠ 0 := by
      intro h
      subst e
      simp only [PiLp.zero_apply] at hey
      linarith
    by_cases ht0 : t = 0
    · subst t
      simp [K, MathLab.PolygonRearrangement.polarLEIgnoringZero,
        MathLab.PlanarArea.det2]
    by_cases ht : MathLab.PolygonRearrangement.inUpperHalf t
    · have hnot :
          ¬MathLab.PolygonRearrangement.polarLEIgnoringZero e t :=
        fun hrel => not_lower_before_upper_of_polarLEIgnoringZero
          he0 ht0 hrel he ht
      rw [show K e t = MathLab.PlanarArea.det2 t e by simp [K, hnot]]
      rw [if_neg (fun h => h.1 ht)]
      ring
    · by_cases hg : MathLab.PlanarArea.det2 t e < 0
      · have hrel :
            MathLab.PolygonRearrangement.polarLEIgnoringZero e t := by
          refine Or.inr (Or.inr (Or.inr
            ⟨⟨fun h => (he h).elim, fun h => (ht h).elim⟩, ?_⟩))
          have ha := hdetAnti e t
          linarith
        rw [hKrel hrel]
        rw [if_pos ⟨ht, hg⟩]
        rw [hdetAnti e t]
        ring
      · by_cases hgz : MathLab.PlanarArea.det2 t e = 0
        · have hrel :
              MathLab.PolygonRearrangement.polarLEIgnoringZero e t := by
            refine Or.inr (Or.inr (Or.inr
              ⟨⟨fun h => (he h).elim, fun h => (ht h).elim⟩, ?_⟩))
            have ha := hdetAnti e t
            linarith
          rw [hKrel hrel]
          rw [if_neg (fun h => hg h.2)]
          have ha := hdetAnti e t
          linarith
        · have hpos : 0 < MathLab.PlanarArea.det2 t e :=
            lt_of_le_of_ne (not_lt.mp hg) (Ne.symm hgz)
          have hnot :
              ¬MathLab.PolygonRearrangement.polarLEIgnoringZero e t := by
            intro hrel
            have hd := det2_nonneg_of_polarLEIgnoringZero_of_sameHalf
              he0 ht0 hrel
                ⟨fun h => (he h).elim, fun h => (ht h).elim⟩
            rw [hdetAnti e t] at hpos
            linarith
          rw [show K e t = MathLab.PlanarArea.det2 t e by simp [K, hnot]]
          rw [if_neg (fun h => hg h.2)]
          ring
  have hdet_sum_zero (e : Point) :
      (lT.map (fun t => MathLab.PlanarArea.det2 t e)).sum = 0 := by
    have hsum (l : List Point) :
        (l.map (fun t => MathLab.PlanarArea.det2 t e)).sum =
          MathLab.PlanarArea.det2 l.sum e := by
      induction l with
      | nil => simp [MathLab.PlanarArea.det2]
      | cons t l ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          simp only [MathLab.PlanarArea.det2, PiLp.add_apply]
          ring
    rw [hsum]
    have hlTzero : lT.sum = 0 := by
      dsimp only [lT]
      rw [List.sum_ofFn]
      exact T.sum_edge_eq_zero
    rw [hlTzero]
    simp [MathLab.PlanarArea.det2]
  have hsum_two_sub (l : List Point) (a b : Point → ℝ) :
      (l.map (fun x => 2 * a x - b x)).sum =
        2 * (l.map a).sum - (l.map b).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
  have hsum_neg_two_add (l : List Point) (a b : Point → ℝ) :
      (l.map (fun x => -2 * a x + b x)).sum =
        -2 * (l.map a).sum + (l.map b).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
  have hKsum_code (e : Point) :
      (lT.map (K e)).sum =
        2 * fixedCutSupportCode T
          (innerSL ℝ (outwardNormal e)) := by
    let f : StrongDual ℝ Point := innerSL ℝ (outwardNormal e)
    have hf (x : Point) : f x = MathLab.PlanarArea.det2 x e := by
      dsimp only [f]
      simp only [innerSL_apply_apply]
      simp [outwardNormal, MathLab.PlanarArea.det2,
        PiLp.inner_apply, Fin.sum_univ_two]
      ring
    have hfHorizontal : f horizontalUnit = e 1 := by
      rw [hf]
      simp [horizontalUnit, MathLab.PlanarArea.det2]
    change (lT.map (K e)).sum = 2 * fixedCutSupportCode T f
    by_cases ha : 0 ≤ f horizontalUnit
    · have hey : 0 ≤ e 1 := by rwa [hfHorizontal] at ha
      have haDet : 0 ≤ MathLab.PlanarArea.det2 horizontalUnit e := by
        rw [← hf horizontalUnit]
        exact ha
      calc
        (lT.map (K e)).sum =
            (lT.map (fun t =>
              2 * (if MathLab.PolygonRearrangement.inUpperHalf t ∧
                0 < MathLab.PlanarArea.det2 t e then
                  MathLab.PlanarArea.det2 t e else 0) -
                MathLab.PlanarArea.det2 t e)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro t ht
          exact hK_formula_nonneg e t hey
        _ = 2 * (lT.map (fun t =>
              if MathLab.PolygonRearrangement.inUpperHalf t ∧
                0 < MathLab.PlanarArea.det2 t e then
                  MathLab.PlanarArea.det2 t e else 0)).sum -
              (lT.map (fun t => MathLab.PlanarArea.det2 t e)).sum :=
          hsum_two_sub lT _ _
        _ = 2 * (lT.map (fun t =>
              if MathLab.PolygonRearrangement.inUpperHalf t ∧
                0 < MathLab.PlanarArea.det2 t e then
                  MathLab.PlanarArea.det2 t e else 0)).sum := by
          rw [hdet_sum_zero]
          ring
        _ = 2 * fixedCutSupportCode T f := by
          simp only [lT, List.map_ofFn, List.sum_ofFn,
            Function.comp_apply, fixedCutSupportCode, haDet, if_true,
            Finset.sum_filter, hf]
    · have hey : e 1 < 0 := by
        rw [hfHorizontal] at ha
        exact lt_of_not_ge ha
      have haDet : ¬0 ≤ MathLab.PlanarArea.det2 horizontalUnit e := by
        rw [← hf horizontalUnit]
        exact ha
      calc
        (lT.map (K e)).sum =
            (lT.map (fun t =>
              -2 * (if ¬MathLab.PolygonRearrangement.inUpperHalf t ∧
                MathLab.PlanarArea.det2 t e < 0 then
                  MathLab.PlanarArea.det2 t e else 0) +
                MathLab.PlanarArea.det2 t e)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro t ht
          exact hK_formula_neg e t hey
        _ = -2 * (lT.map (fun t =>
              if ¬MathLab.PolygonRearrangement.inUpperHalf t ∧
                MathLab.PlanarArea.det2 t e < 0 then
                  MathLab.PlanarArea.det2 t e else 0)).sum +
              (lT.map (fun t => MathLab.PlanarArea.det2 t e)).sum :=
          hsum_neg_two_add lT _ _
        _ = -2 * (lT.map (fun t =>
              if ¬MathLab.PolygonRearrangement.inUpperHalf t ∧
                MathLab.PlanarArea.det2 t e < 0 then
                  MathLab.PlanarArea.det2 t e else 0)).sum := by
          rw [hdet_sum_zero]
          ring
        _ = 2 * fixedCutSupportCode T f := by
          simp only [lT, List.map_ofFn, List.sum_ofFn,
            Function.comp_apply, fixedCutSupportCode, haDet, if_false,
            Finset.sum_filter, hf]
          ring
  have hsupport : ∀ {l : ℕ}
      (R : MathLab.PolygonRearrangement.ClosedWalk l), 0 < l →
      (∀ p : Fin l × Fin l, p.1 < p.2 →
        MathLab.PolygonRearrangement.polarLEIgnoringZero
          (R.edge p.1) (R.edge p.2)) →
      ∀ f : StrongDual ℝ Point,
        (∀ x ∈ closedWalkHull R, f x ≤ fixedCutSupportCode R f) ∧
        ∃ x ∈ closedWalkHull R, f x = fixedCutSupportCode R f := by
    intro l R hl hR f
    have hclose : (∑ i : Fin l, f (R.edge i)) = 0 := by
      rw [← map_sum, R.sum_edge_eq_zero, map_zero]
    have hvertex (i : Fin l) :
        f (R.vertex i) = ∑ j ∈ Finset.Iio i, f (R.edge j) := by
      rw [MathLab.PolygonRearrangement.ClosedWalk.vertex, map_sum]
    have hmem_vertex (i : Fin l) : R.vertex i ∈ closedWalkHull R := by
      apply subset_convexHull ℝ
      exact ⟨i, rfl⟩
    have hconvex_bound
        (hbound : ∀ i : Fin l, f (R.vertex i) ≤ fixedCutSupportCode R f) :
        ∀ x ∈ closedWalkHull R, f x ≤ fixedCutSupportCode R f := by
      rw [closedWalkHull]
      apply convexHull_min
      · rintro x ⟨i, rfl⟩
        exact hbound i
      · exact convex_halfSpace_le (.mk f.map_add f.map_smul) _
    by_cases ha : 0 ≤ f horizontalUnit
    · have hcode_nonneg : 0 ≤ fixedCutSupportCode R f := by
        rw [fixedCutSupportCode, if_pos ha]
        apply Finset.sum_nonneg
        intro i hi
        exact (Finset.mem_filter.mp hi).2.2.le
      have hvertex_le (i : Fin l) :
          f (R.vertex i) ≤ fixedCutSupportCode R f := by
        by_cases htrail : ∃ j : Fin l, j < i ∧
            ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge j) ∧
            0 < f (R.edge j)
        · obtain ⟨j, hji, hjlower, hjpos⟩ := htrail
          have hj0 : R.edge j ≠ 0 := by
            intro h
            rw [h, map_zero] at hjpos
            linarith
          have hsuffix_nonneg :
              0 ≤ ∑ k ∈ Finset.Ici i, f (R.edge k) := by
            apply Finset.sum_nonneg
            intro k hk
            have hik : i ≤ k := Finset.mem_Ici.mp hk
            have hjk : j < k := lt_of_lt_of_le hji hik
            by_cases hk0 : R.edge k = 0
            · simp [hk0]
            have hrel := hR (j, k) hjk
            have hklower :
                ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge k) := by
              intro hkupper
              exact not_lower_before_upper_of_polarLEIgnoringZero
                hj0 hk0 hrel hjlower hkupper
            by_contra hkneg
            have hklt : f (R.edge k) < 0 := lt_of_not_ge hkneg
            exact not_functional_pos_neg_in_lower_of_polarLEIgnoringZero
              f ha hjlower hklower hrel ⟨hjpos, hklt⟩
          have hdisj : Disjoint (Finset.Iio i) (Finset.Ici i) := by
            rw [Finset.disjoint_left]
            intro k hklt hkle
            exact (not_le_of_gt (Finset.mem_Iio.mp hklt))
              (Finset.mem_Ici.mp hkle)
          have hunion : Finset.Iio i ∪ Finset.Ici i = Finset.univ := by
            ext k
            simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici,
              Finset.mem_univ, iff_true]
            exact lt_or_ge k i
          have hclose' := hclose
          rw [← hunion, Finset.sum_union hdisj] at hclose'
          rw [hvertex]
          linarith
        · rw [hvertex]
          calc
            (∑ j ∈ Finset.Iio i, f (R.edge j)) ≤
                ∑ j ∈ Finset.Iio i,
                  if MathLab.PolygonRearrangement.inUpperHalf (R.edge j) ∧
                    0 < f (R.edge j) then f (R.edge j) else 0 := by
              apply Finset.sum_le_sum
              intro j hj
              by_cases hp :
                  MathLab.PolygonRearrangement.inUpperHalf (R.edge j) ∧
                    0 < f (R.edge j)
              · simp [hp]
              · simp only [hp, if_false]
                by_contra hjpos
                have hjpos' : 0 < f (R.edge j) := lt_of_not_ge hjpos
                by_cases hjupper :
                    MathLab.PolygonRearrangement.inUpperHalf (R.edge j)
                · exact hp ⟨hjupper, hjpos'⟩
                · exact htrail ⟨j, Finset.mem_Iio.mp hj, hjupper, hjpos'⟩
            _ ≤ ∑ j : Fin l,
                  if MathLab.PolygonRearrangement.inUpperHalf (R.edge j) ∧
                    0 < f (R.edge j) then f (R.edge j) else 0 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              intro j hj hjnot
              split_ifs with hp
              · exact hp.2.le
              · exact le_rfl
            _ = fixedCutSupportCode R f := by
              simp only [fixedCutSupportCode, ha, if_true, Finset.sum_filter]
      have hattain : ∃ x ∈ closedWalkHull R,
          f x = fixedCutSupportCode R f := by
        let P : Finset (Fin l) := Finset.univ.filter (fun i =>
          MathLab.PolygonRearrangement.inUpperHalf (R.edge i) ∧
            0 < f (R.edge i))
        by_cases hP : P.Nonempty
        · let p : Fin l := P.max' hP
          have hpP : p ∈ P := P.max'_mem hP
          have hpupper :
              MathLab.PolygonRearrangement.inUpperHalf (R.edge p) :=
            (Finset.mem_filter.mp hpP).2.1
          have hppos : 0 < f (R.edge p) :=
            (Finset.mem_filter.mp hpP).2.2
          have hp0 : R.edge p ≠ 0 := by
            intro h
            rw [h, map_zero] at hppos
            linarith
          have hnonneg_before {j : Fin l} (hjp : j ≤ p) :
              0 ≤ f (R.edge j) := by
            by_cases hj0 : R.edge j = 0
            · simp [hj0]
            by_contra hjneg
            have hjlt0 : f (R.edge j) < 0 := lt_of_not_ge hjneg
            by_cases hjpEq : j = p
            · subst j
              linarith
            have hjlt : j < p := lt_of_le_of_ne hjp hjpEq
            have hrel := hR (j, p) hjlt
            by_cases hjupper :
                MathLab.PolygonRearrangement.inUpperHalf (R.edge j)
            · exact not_functional_neg_pos_in_upper_of_polarLEIgnoringZero
                f ha hjupper hpupper hrel ⟨hjlt0, hppos⟩
            · exact not_lower_before_upper_of_polarLEIgnoringZero
                hj0 hp0 hrel hjupper hpupper
          have hpnext : p.val + 1 < l := by
            by_contra hpn
            have hall (j : Fin l) : j ≤ p := by
              apply Fin.le_iff_val_le_val.mpr
              omega
            have hsumpos : 0 < ∑ j : Fin l, f (R.edge j) := by
              apply Finset.sum_pos'
              · intro j hj
                exact hnonneg_before (hall j)
              · exact ⟨p, Finset.mem_univ p, hppos⟩
            linarith
          let k : Fin l := ⟨p.val + 1, hpnext⟩
          have hIio : Finset.Iio k = Finset.Iic p := by
            ext j
            simp only [Finset.mem_Iio, Finset.mem_Iic]
            change j.val < p.val + 1 ↔ j.val ≤ p.val
            omega
          have hupper_before_of_pos {j : Fin l} (hjp : j ≤ p)
              (hjpos : 0 < f (R.edge j)) :
              MathLab.PolygonRearrangement.inUpperHalf (R.edge j) := by
            by_contra hjlower
            have hj0 : R.edge j ≠ 0 := by
              intro h
              rw [h, map_zero] at hjpos
              linarith
            by_cases hjpEq : j = p
            · subst j
              exact hjlower hpupper
            have hjlt : j < p := lt_of_le_of_ne hjp hjpEq
            exact not_lower_before_upper_of_polarLEIgnoringZero
              hj0 hp0 (hR (j, p) hjlt) hjlower hpupper
          have hfilter :
              (Finset.Iic p).filter (fun j =>
                MathLab.PolygonRearrangement.inUpperHalf (R.edge j) ∧
                  0 < f (R.edge j)) = P := by
            ext j
            constructor
            · intro hj
              have hj' := (Finset.mem_filter.mp hj).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'⟩
            · intro hj
              have hjP := (Finset.mem_filter.mp hj).2
              have hjle : j ≤ p := P.le_max' j hj
              exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hjle, hjP⟩
          refine ⟨R.vertex k, hmem_vertex k, ?_⟩
          rw [hvertex, hIio, fixedCutSupportCode, if_pos ha]
          change (∑ j ∈ Finset.Iic p, f (R.edge j)) = ∑ j ∈ P, f (R.edge j)
          rw [← hfilter, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j hj
          have hjle : j ≤ p := Finset.mem_Iic.mp hj
          have hjnonneg := hnonneg_before hjle
          by_cases hjpos : 0 < f (R.edge j)
          · have hjupper := hupper_before_of_pos hjle hjpos
            simp [hjupper, hjpos]
          · have hjzero : f (R.edge j) = 0 :=
              le_antisymm (le_of_not_gt hjpos) hjnonneg
            simp [hjzero]
        · have hPempty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
          let z : Fin l := ⟨0, hl⟩
          refine ⟨R.vertex z, hmem_vertex z, ?_⟩
          have hz : R.vertex z = 0 := vertex_zero R hl
          rw [hz, map_zero, fixedCutSupportCode, if_pos ha]
          have hfilter : Finset.univ.filter (fun i =>
              MathLab.PolygonRearrangement.inUpperHalf (R.edge i) ∧
                0 < f (R.edge i)) = ∅ := by
            simpa [P] using hPempty
          rw [hfilter]
          simp
      exact ⟨hconvex_bound hvertex_le, hattain⟩
    · have ha' : f horizontalUnit < 0 := lt_of_not_ge ha
      have hcode_nonneg : 0 ≤ fixedCutSupportCode R f := by
        rw [fixedCutSupportCode, if_neg ha]
        apply neg_nonneg.mpr
        apply Finset.sum_nonpos
        intro i hi
        exact (Finset.mem_filter.mp hi).2.2.le
      have hvertex_le (i : Fin l) :
          f (R.vertex i) ≤ fixedCutSupportCode R f := by
        by_cases hearly : ∃ j : Fin l, j ∈ Finset.Ici i ∧
            MathLab.PolygonRearrangement.inUpperHalf (R.edge j) ∧
            f (R.edge j) < 0
        · obtain ⟨j, hji, hjupper, hjneg⟩ := hearly
          have hj0 : R.edge j ≠ 0 := by
            intro h
            rw [h, map_zero] at hjneg
            linarith
          have hprefix_nonpos :
              ∑ k ∈ Finset.Iio i, f (R.edge k) ≤ 0 := by
            apply Finset.sum_nonpos
            intro k hk
            have hki : k < i := Finset.mem_Iio.mp hk
            have hij : i ≤ j := Finset.mem_Ici.mp hji
            have hkj : k < j := lt_of_lt_of_le hki hij
            by_cases hk0 : R.edge k = 0
            · simp [hk0]
            have hrel := hR (k, j) hkj
            by_contra hkpos
            have hkpos' : 0 < f (R.edge k) := lt_of_not_ge hkpos
            have hkupper :
                MathLab.PolygonRearrangement.inUpperHalf (R.edge k) := by
              by_contra hklower
              exact not_lower_before_upper_of_polarLEIgnoringZero
                hk0 hj0 hrel hklower hjupper
            exact not_functional_pos_neg_in_upper_of_polarLEIgnoringZero
              f ha' hkupper hjupper hrel ⟨hkpos', hjneg⟩
          rw [hvertex]
          exact hprefix_nonpos.trans hcode_nonneg
        · have hsumle :
              (∑ k with
                ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge k) ∧
                  f (R.edge k) < 0, f (R.edge k)) ≤
                ∑ k ∈ Finset.Ici i, f (R.edge k) := by
            have hsumle' :
                (∑ k : Fin l,
                  if ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge k) ∧
                    f (R.edge k) < 0 then f (R.edge k) else 0) ≤
                  ∑ k : Fin l, if i ≤ k then f (R.edge k) else 0 := by
              apply Finset.sum_le_sum
              intro k hk
              by_cases hik : i ≤ k
              · simp only [hik, if_true]
                by_cases hN :
                    ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge k) ∧
                      f (R.edge k) < 0
                · simp [hN]
                · simp only [hN, if_false]
                  by_contra hkneg
                  have hkneg' : f (R.edge k) < 0 := lt_of_not_ge hkneg
                  by_cases hkupper :
                      MathLab.PolygonRearrangement.inUpperHalf (R.edge k)
                  · exact hearly ⟨k, Finset.mem_Ici.mpr hik, hkupper, hkneg'⟩
                  · exact hN ⟨hkupper, hkneg'⟩
              · simp only [hik, if_false]
                by_cases hN :
                    ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge k) ∧
                      f (R.edge k) < 0
                · simp [hN, hN.2.le]
                · simp [hN]
            have hIci : Finset.univ.filter (fun k : Fin l => i ≤ k) =
                Finset.Ici i := by
              ext k
              simp
            calc
              (∑ k with
                  ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge k) ∧
                    f (R.edge k) < 0, f (R.edge k)) =
                  ∑ k : Fin l,
                    if ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge k) ∧
                      f (R.edge k) < 0 then f (R.edge k) else 0 := by
                rw [Finset.sum_filter]
              _ ≤ ∑ k : Fin l, if i ≤ k then f (R.edge k) else 0 := hsumle'
              _ = ∑ k ∈ Finset.Ici i, f (R.edge k) := by
                rw [← Finset.sum_filter, hIci]
          have hdisj : Disjoint (Finset.Iio i) (Finset.Ici i) := by
            rw [Finset.disjoint_left]
            intro k hklt hkle
            exact (not_le_of_gt (Finset.mem_Iio.mp hklt))
              (Finset.mem_Ici.mp hkle)
          have hunion : Finset.Iio i ∪ Finset.Ici i = Finset.univ := by
            ext k
            simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici,
              Finset.mem_univ, iff_true]
            exact lt_or_ge k i
          have hclose' := hclose
          rw [← hunion, Finset.sum_union hdisj] at hclose'
          rw [hvertex, fixedCutSupportCode, if_neg ha]
          linarith
      have hattain : ∃ x ∈ closedWalkHull R,
          f x = fixedCutSupportCode R f := by
        let N : Finset (Fin l) := Finset.univ.filter (fun i =>
          ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge i) ∧
            f (R.edge i) < 0)
        by_cases hN : N.Nonempty
        · let p : Fin l := N.min' hN
          have hpN : p ∈ N := N.min'_mem hN
          have hplower :
              ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge p) :=
            (Finset.mem_filter.mp hpN).2.1
          have hpneg : f (R.edge p) < 0 :=
            (Finset.mem_filter.mp hpN).2.2
          have hp0 : R.edge p ≠ 0 := by
            intro h
            rw [h, map_zero] at hpneg
            linarith
          have hnonpos_after {j : Fin l} (hpj : p ≤ j) :
              f (R.edge j) ≤ 0 := by
            by_cases hj0 : R.edge j = 0
            · simp [hj0]
            by_contra hjpos
            have hjpos' : 0 < f (R.edge j) := lt_of_not_ge hjpos
            by_cases hpjEq : p = j
            · subst j
              linarith
            have hpjlt : p < j := lt_of_le_of_ne hpj hpjEq
            have hrel := hR (p, j) hpjlt
            by_cases hjupper :
                MathLab.PolygonRearrangement.inUpperHalf (R.edge j)
            · exact not_lower_before_upper_of_polarLEIgnoringZero
                hp0 hj0 hrel hplower hjupper
            · exact not_functional_neg_pos_in_lower_of_polarLEIgnoringZero
                f ha' hplower hjupper hrel ⟨hpneg, hjpos'⟩
          have hlower_after_of_neg {j : Fin l} (hpj : p ≤ j)
              (hjneg : f (R.edge j) < 0) :
              ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge j) := by
            intro hjupper
            have hj0 : R.edge j ≠ 0 := by
              intro h
              rw [h, map_zero] at hjneg
              linarith
            by_cases hpjEq : p = j
            · subst j
              exact hplower hjupper
            have hpjlt : p < j := lt_of_le_of_ne hpj hpjEq
            exact not_lower_before_upper_of_polarLEIgnoringZero
              hp0 hj0 (hR (p, j) hpjlt) hplower hjupper
          have hfilter :
              (Finset.Ici p).filter (fun j =>
                ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge j) ∧
                  f (R.edge j) < 0) = N := by
            ext j
            constructor
            · intro hj
              have hj' := (Finset.mem_filter.mp hj).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'⟩
            · intro hj
              have hjN := (Finset.mem_filter.mp hj).2
              have hpj : p ≤ j := N.min'_le j hj
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ici.mpr hpj, hjN⟩
          have hsuffix :
              (∑ j ∈ Finset.Ici p, f (R.edge j)) = ∑ j ∈ N, f (R.edge j) := by
            rw [← hfilter, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro j hj
            have hpj : p ≤ j := Finset.mem_Ici.mp hj
            have hjnonpos := hnonpos_after hpj
            by_cases hjneg : f (R.edge j) < 0
            · have hjlower := hlower_after_of_neg hpj hjneg
              simp [hjlower, hjneg]
            · have hjzero : f (R.edge j) = 0 :=
                le_antisymm hjnonpos (not_lt.mp hjneg)
              simp [hjzero]
          have hdisj : Disjoint (Finset.Iio p) (Finset.Ici p) := by
            rw [Finset.disjoint_left]
            intro j hjlt hjle
            exact (not_le_of_gt (Finset.mem_Iio.mp hjlt))
              (Finset.mem_Ici.mp hjle)
          have hunion : Finset.Iio p ∪ Finset.Ici p = Finset.univ := by
            ext j
            simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici,
              Finset.mem_univ, iff_true]
            exact lt_or_ge j p
          have hclose' := hclose
          rw [← hunion, Finset.sum_union hdisj, hsuffix] at hclose'
          refine ⟨R.vertex p, hmem_vertex p, ?_⟩
          rw [hvertex, fixedCutSupportCode, if_neg ha]
          linarith
        · have hNempty : N = ∅ := Finset.not_nonempty_iff_eq_empty.mp hN
          let z : Fin l := ⟨0, hl⟩
          refine ⟨R.vertex z, hmem_vertex z, ?_⟩
          have hz : R.vertex z = 0 := vertex_zero R hl
          rw [hz, map_zero, fixedCutSupportCode, if_neg ha]
          have hfilter : Finset.univ.filter (fun i =>
              ¬MathLab.PolygonRearrangement.inUpperHalf (R.edge i) ∧
                f (R.edge i) < 0) = ∅ := by
            simpa [N] using hNempty
          rw [hfilter]
          simp
      exact ⟨hconvex_bound hvertex_le, hattain⟩
  have hTcompact : IsCompact (closedWalkHull T) := by
    rw [closedWalkHull]
    exact (Set.finite_range _).isCompact_convexHull ℝ
  have hTnonempty : (closedWalkHull T).Nonempty := by
    rw [closedWalkHull]
    let z : Fin m := ⟨0, hm⟩
    refine ⟨T.toPolygon.vertices z, ?_⟩
    apply subset_convexHull ℝ
    exact ⟨z, rfl⟩
  have hsupport_code (e : Point) :
      supportValue (closedWalkHull T) (outwardNormal e) =
        fixedCutSupportCode T (innerSL ℝ (outwardNormal e)) := by
    let f : StrongDual ℝ Point := innerSL ℝ (outwardNormal e)
    have hfInner (x : Point) :
        f x = inner ℝ x (outwardNormal e) := by
      dsimp only [f]
      rw [innerSL_apply_apply, real_inner_comm]
    rcases hsupport T hm hT f with ⟨hbound, x, hx, hxcode⟩
    obtain ⟨y, hy, hsupport_y⟩ :=
      supportValue_eq_inner hTcompact hTnonempty (outwardNormal e)
    change supportValue (closedWalkHull T) (outwardNormal e) =
      fixedCutSupportCode T f
    apply le_antisymm
    · rw [hsupport_y, ← hfInner]
      exact hbound y hy
    · calc
        fixedCutSupportCode T f = f x := hxcode.symm
        _ = inner ℝ x (outwardNormal e) := hfInner x
        _ ≤ supportValue (closedWalkHull T) (outwardNormal e) :=
          inner_le_supportValue hTcompact hTnonempty hx
  have hKsum_support (e : Point) :
      (lT.map (K e)).sum =
        2 * supportValue (closedWalkHull T) (outwardNormal e) := by
    calc
      (lT.map (K e)).sum =
          2 * fixedCutSupportCode T (innerSL ℝ (outwardNormal e)) :=
        hKsum_code e
      _ = 2 * supportValue (closedWalkHull T) (outwardNormal e) := by
        rw [hsupport_code]
  have hC_support : C = 2 * edgeSupportSum (closedWalkHull T) S := by
    dsimp only [C, lS]
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply, edgeSupportSum]
    simp_rw [hKsum_support]
    rw [Finset.mul_sum]
  have hDUarea : D lU = 4 * U.signedArea := by
    have hp : scratchPairDetSum lU = 2 * U.signedArea := by
      simpa only [lU] using scratchPairDetSum_edges U
    calc
      D lU = 2 * scratchPairDetSum lU :=
        (hpairDouble lU hlUsort).symm
      _ = 4 * U.signedArea := by rw [hp]; ring
  have hDSarea : D lS = 4 * S.signedArea := by
    have hp : scratchPairDetSum lS = 2 * S.signedArea := by
      simpa only [lS] using scratchPairDetSum_edges S
    calc
      D lS = 2 * scratchPairDetSum lS :=
        (hpairDouble lS hlSsort).symm
      _ = 4 * S.signedArea := by rw [hp]; ring
  have hDTarea : D lT = 4 * T.signedArea := by
    have hp : scratchPairDetSum lT = 2 * T.signedArea := by
      simpa only [lT] using scratchPairDetSum_edges T
    calc
      D lT = 2 * scratchPairDetSum lT :=
        (hpairDouble lT hlTsort).symm
      _ = 4 * T.signedArea := by rw [hp]; ring
  have harea4 :
      4 * U.signedArea = 4 * S.signedArea + 4 * T.signedArea +
        4 * edgeSupportSum (closedWalkHull T) S := by
    calc
      4 * U.signedArea = D lU := hDUarea.symm
      _ = D lS + D lT + 2 * C := hDU
      _ = 4 * S.signedArea + 4 * T.signedArea +
          4 * edgeSupportSum (closedWalkHull T) S := by
        rw [hDSarea, hDTarea, hC_support]
        ring
  change U.signedArea =
    S.signedArea + T.signedArea + edgeSupportSum (closedWalkHull T) S
  linarith

/-- **AUDITED PRODUCTION HELPER — ANGULAR-MERGE SUPPORT COEFFICIENT.**  The intrinsic
signed area of any cyclic sort of the literal concatenated edge multiset is
the sum of the two input signed areas plus exactly the unnormalised support
sum of the second companion against the first edges.  This isolates the
coefficient/sign calculation from the Minkowski-hull identification. -/
private theorem signedArea_sortedAppend_eq_add_add_edgeSupportSum
    {n m : ℕ} (Q : MathLab.PolygonRearrangement.ClosedWalk n)
    (σ : Equiv.Perm (Fin n)) (hσ : Q.IsCyclicCCWEdgeSort σ) (hn : 0 < n)
    (R : MathLab.PolygonRearrangement.ClosedWalk m)
    (τ : Equiv.Perm (Fin m)) (hτ : R.IsCyclicCCWEdgeSort τ) (hm : 0 < m)
    (υ : Equiv.Perm (Fin (n + m)))
    (hυ : (appendClosedWalk (Q.sortedCompanion σ)
      (R.sortedCompanion τ)).IsCyclicCCWEdgeSort υ) :
    ((appendClosedWalk (Q.sortedCompanion σ) (R.sortedCompanion τ)).sortedCompanion
      υ).signedArea =
      (Q.sortedCompanion σ).signedArea + (R.sortedCompanion τ).signedArea +
        edgeSupportSum (companionHull R τ) (Q.sortedCompanion σ) := by
  by_cases hboth : n = 1 ∧ m = 1
  · rcases hboth with ⟨rfl, rfl⟩
    have hQ0 : Q.edge 0 = 0 := by
      simpa using Q.sum_edge_eq_zero
    have hR0 : R.edge 0 = 0 := by
      simpa using R.sum_edge_eq_zero
    have hQs0 (i : Fin 1) : (Q.sortedCompanion σ).edge i = 0 := by
      have hi : σ i = 0 := Subsingleton.elim _ _
      simpa [MathLab.PolygonRearrangement.ClosedWalk.edge_sortedCompanion, hi] using hQ0
    have hRs0 (i : Fin 1) : (R.sortedCompanion τ).edge i = 0 := by
      have hi : τ i = 0 := Subsingleton.elim _ _
      simpa [MathLab.PolygonRearrangement.ClosedWalk.edge_sortedCompanion, hi] using hR0
    let A : MathLab.PolygonRearrangement.ClosedWalk 2 :=
      appendClosedWalk (Q.sortedCompanion σ) (R.sortedCompanion τ)
    have hA0 (i : Fin 2) : A.edge i = 0 := by
      fin_cases i
      · change Fin.append (Q.sortedCompanion σ).edge
            (R.sortedCompanion τ).edge (Fin.castAdd 1 (0 : Fin 1)) = 0
        rw [Fin.append_left]
        exact hQs0 0
      · change Fin.append (Q.sortedCompanion σ).edge
            (R.sortedCompanion τ).edge (Fin.natAdd 1 (0 : Fin 1)) = 0
        rw [Fin.append_right]
        exact hRs0 0
    have hQarea : (Q.sortedCompanion σ).signedArea = 0 := by
      rw [MathLab.PolygonRearrangement.ClosedWalk.signedArea, Fin.sum_univ_one]
      have hIio : Finset.Iio (0 : Fin 1) = ∅ := by
        ext i
        fin_cases i
        simp
      rw [hIio]
      simp
    have hRarea : (R.sortedCompanion τ).signedArea = 0 := by
      rw [MathLab.PolygonRearrangement.ClosedWalk.signedArea, Fin.sum_univ_one]
      have hIio : Finset.Iio (0 : Fin 1) = ∅ := by
        ext i
        fin_cases i
        simp
      rw [hIio]
      simp
    have hAarea : (A.sortedCompanion υ).signedArea = 0 := by
      simp [MathLab.PolygonRearrangement.ClosedWalk.signedArea,
        MathLab.PolygonRearrangement.ClosedWalk.edge_sortedCompanion, hA0,
        MathLab.PlanarArea.det2]
    have hRvertex (i : Fin 1) : (R.sortedCompanion τ).vertex i = 0 := by
      fin_cases i
      rw [MathLab.PolygonRearrangement.ClosedWalk.vertex]
      change (∑ j ∈ Finset.Iio (0 : Fin 1),
        (R.sortedCompanion τ).edge j) = 0
      have hIio : Finset.Iio (0 : Fin 1) = ∅ := by
        ext j
        fin_cases j
        simp
      rw [hIio]
      simp
    have hRHull : companionHull R τ = {0} := by
      rw [companionHull]
      have hrange :
          range (R.sortedCompanion τ).toPolygon.vertices = {0} := by
        ext x
        simp [MathLab.PolygonRearrangement.ClosedWalk.toPolygon, hRvertex, eq_comm]
      rw [hrange, convexHull_singleton]
    have hsupp : supportValue ({0} : Set Point) 0 = 0 := by
      obtain ⟨x, hx, heq⟩ := supportValue_eq_inner
        (isCompact_singleton : IsCompact ({0} : Set Point)) (singleton_nonempty 0) 0
      simpa using heq
    have hsupport :
        edgeSupportSum (companionHull R τ) (Q.sortedCompanion σ) = 0 := by
      rw [hRHull]
      rw [edgeSupportSum, Fin.sum_univ_one, hQs0]
      have hout : outwardNormal (0 : Point) = 0 := by
        ext i
        fin_cases i <;> simp [outwardNormal]
      rw [hout, hsupp]
    change (A.sortedCompanion υ).signedArea = _
    rw [hAarea, hQarea, hRarea, hsupport]
    ring
  · /- AUDITED CORE REMAINDER (B97-SCRATCH-ANGULAR-MERGE-SUPPORT):
      stable weak-polar order uniqueness and the exact prefix-support/cross-
      determinant calculation when at least one input has more than one edge. -/
    by_cases hn1 : n = 1
    · subst n
      let Z := Q.sortedCompanion σ
      let S := R.sortedCompanion τ
      have hZ0 : Z.edge (0 : Fin 1) = 0 := by
        simpa using Z.sum_edge_eq_zero
      rcases hτ with ⟨k, hk⟩
      let ρ : Equiv.Perm (Fin m) := (finRotate m) ^ k
      let U := S.permute ρ
      have hlinear : ∀ p : Fin m × Fin m, p.1 < p.2 →
          MathLab.PolygonRearrangement.polarLEIgnoringZero
            (U.edge p.1) (U.edge p.2) := by
        intro p hp
        simpa [U, S, ρ,
          MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion,
          MathLab.PolygonRearrangement.ClosedWalk.permute] using hk p hp
      let A := appendClosedWalk Z S
      let η : Equiv.Perm (Fin (1 + m)) := prependPerm ρ
      have hAη : A.IsCyclicCCWEdgeSort η := by
        rcases isCyclicCCWEdgeSort_permute_append_prependPerm
            Z S hZ0 ρ hlinear with ⟨cut, hcut⟩
        refine ⟨cut, ?_⟩
        intro p hp
        simpa [A, η, MathLab.PolygonRearrangement.ClosedWalk.permute] using
          hcut p hp
      have hsortEq :
          (A.sortedCompanion υ).signedArea =
            (A.sortedCompanion η).signedArea :=
        signedArea_sortedCompanion_eq_of_two_sorts A υ hυ η hAη
      have hcanonical : (A.sortedCompanion η).signedArea = S.signedArea := by
        have hins := signedArea_permute_append_prependPerm Z S hZ0 ρ hm
        have hrot := S.signedArea_permute_finRotate_pow k
        calc
          (A.sortedCompanion η).signedArea = U.signedArea := by
            simpa [A, η, U,
              MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion] using hins
          _ = S.signedArea := by simpa [U, ρ] using hrot
      have hZarea : Z.signedArea = 0 := signedArea_eq_zero_of_card_one Z
      have hsupport : edgeSupportSum (companionHull R τ) Z = 0 :=
        edgeSupportSum_eq_zero_of_card_one (companionHull R τ)
          (companionHull_isCompact R τ) (companionHull_nonempty R τ hm) Z
      change (A.sortedCompanion υ).signedArea =
        Z.signedArea + S.signedArea + edgeSupportSum (companionHull R τ) Z
      rw [hsortEq, hcanonical, hZarea, hsupport]
      ring
    · by_cases hm1 : m = 1
      · subst m
        let S := Q.sortedCompanion σ
        let Z := R.sortedCompanion τ
        have hZ0 : Z.edge (0 : Fin 1) = 0 := by
          simpa using Z.sum_edge_eq_zero
        rcases hσ with ⟨k, hk⟩
        let ρ : Equiv.Perm (Fin n) := (finRotate n) ^ k
        let U := S.permute ρ
        have hlinear : ∀ p : Fin n × Fin n, p.1 < p.2 →
            MathLab.PolygonRearrangement.polarLEIgnoringZero
              (U.edge p.1) (U.edge p.2) := by
          intro p hp
          simpa [U, S, ρ,
            MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion,
            MathLab.PolygonRearrangement.ClosedWalk.permute] using hk p hp
        let A := appendClosedWalk S Z
        let η : Equiv.Perm (Fin (n + 1)) := appendPerm ρ
        have hAη : A.IsCyclicCCWEdgeSort η := by
          rcases isCyclicCCWEdgeSort_permute_append_appendPerm
              S Z hZ0 ρ hlinear with ⟨cut, hcut⟩
          refine ⟨cut, ?_⟩
          intro p hp
          simpa [A, η, MathLab.PolygonRearrangement.ClosedWalk.permute] using
            hcut p hp
        have hsortEq :
            (A.sortedCompanion υ).signedArea =
              (A.sortedCompanion η).signedArea :=
          signedArea_sortedCompanion_eq_of_two_sorts A υ hυ η hAη
        have hcanonical : (A.sortedCompanion η).signedArea = S.signedArea := by
          have hins := signedArea_permute_append_appendPerm S Z hZ0 ρ hn
          have hrot := S.signedArea_permute_finRotate_pow k
          calc
            (A.sortedCompanion η).signedArea = U.signedArea := by
              simpa [A, η, U,
                MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion] using hins
            _ = S.signedArea := by simpa [U, ρ] using hrot
        have hZarea : Z.signedArea = 0 := signedArea_eq_zero_of_card_one Z
        have hZHull : companionHull R τ = {0} := by
          change closedWalkHull Z = {0}
          exact closedWalkHull_eq_singleton_zero_of_card_one Z
        have hsupport : edgeSupportSum (companionHull R τ) S = 0 := by
          rw [hZHull]
          exact edgeSupportSum_singleton_zero S
        change (A.sortedCompanion υ).signedArea =
          S.signedArea + Z.signedArea + edgeSupportSum (companionHull R τ) S
        rw [hsortEq, hcanonical, hZarea, hsupport]
        ring
      · /- Remaining audited core: both inputs have at least two edges; this
          is the genuine cross-determinant/support calculation. -/
        classical
        let S := Q.sortedCompanion σ
        let T := R.sortedCompanion τ
        rcases hσ with ⟨k, hk⟩
        rcases hτ with ⟨q, hq⟩
        let rho : Equiv.Perm (Fin n) := (finRotate n) ^ k
        let theta : Equiv.Perm (Fin m) := (finRotate m) ^ q
        let S0 := S.permute rho
        let T0 := T.permute theta
        have hSlinear : ∀ p : Fin n × Fin n, p.1 < p.2 →
            MathLab.PolygonRearrangement.polarLEIgnoringZero
              (S0.edge p.1) (S0.edge p.2) := by
          intro p hp
          simpa [S0, S, rho,
            MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion,
            MathLab.PolygonRearrangement.ClosedWalk.permute] using hk p hp
        have hTlinear : ∀ p : Fin m × Fin m, p.1 < p.2 →
            MathLab.PolygonRearrangement.polarLEIgnoringZero
              (T0.edge p.1) (T0.edge p.2) := by
          intro p hp
          simpa [T0, T, theta,
            MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion,
            MathLab.PolygonRearrangement.ClosedWalk.permute] using hq p hp
        let A := appendClosedWalk S T
        let beta : Equiv.Perm (Fin (n + m)) := blockPerm rho theta
        let B := appendClosedWalk S0 T0
        have hAB : A.permute beta = B := by
          simpa [A, B, beta] using
            permute_append_blockPerm S T rho theta
        obtain ⟨gamma, r, hgamma⟩ :=
          MathLab.PolygonRearrangement.exists_isCyclicCCWEdgeSort B
        let delta : Equiv.Perm (Fin (n + m)) :=
          ((finRotate (n + m)) ^ r).trans gamma
        have hdeltalinear : ∀ p : Fin (n + m) × Fin (n + m),
            p.1 < p.2 → MathLab.PolygonRearrangement.polarLEIgnoringZero
              ((B.permute delta).edge p.1)
              ((B.permute delta).edge p.2) := by
          intro p hp
          simpa [delta, MathLab.PolygonRearrangement.ClosedWalk.permute] using
            hgamma p hp
        have hcoeff0 : (B.permute delta).signedArea =
            S0.signedArea + T0.signedArea +
              edgeSupportSum (closedWalkHull T0) S0 := by
          simpa [B] using
            signedArea_permute_append_eq_add_add_edgeSupportSum_of_linearPolarSort
              S0 hn T0 hm hSlinear hTlinear delta hdeltalinear
        let upsilon : Equiv.Perm (Fin (n + m)) := delta.trans beta
        have hAU : A.permute upsilon = B.permute delta := by
          calc
            A.permute upsilon = A.permute (delta.trans beta) := by rfl
            _ = (A.permute beta).permute delta :=
              (permute_permute A beta delta).symm
            _ = B.permute delta := by rw [hAB]
        have hAlinear : ∀ p : Fin (n + m) × Fin (n + m),
            p.1 < p.2 → MathLab.PolygonRearrangement.polarLEIgnoringZero
              ((A.permute upsilon).edge p.1)
              ((A.permute upsilon).edge p.2) := by
          intro p hp
          rw [hAU]
          exact hdeltalinear p hp
        have hAsort : A.IsCyclicCCWEdgeSort upsilon := by
          refine ⟨0, ?_⟩
          intro p hp
          simpa [MathLab.PolygonRearrangement.ClosedWalk.permute] using
            hAlinear p hp
        have hAupsilon : A.IsCyclicCCWEdgeSort υ := by
          simpa [A, S, T] using hυ
        have hsortEq :
            (A.sortedCompanion υ).signedArea =
              (A.sortedCompanion upsilon).signedArea :=
          signedArea_sortedCompanion_eq_of_two_sorts
            A υ hAupsilon upsilon hAsort
        have hout : (A.sortedCompanion upsilon).signedArea =
            (B.permute delta).signedArea := by
          simpa [MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion] using
            congrArg MathLab.PolygonRearrangement.ClosedWalk.signedArea hAU
        have hSarea : S0.signedArea = S.signedArea := by
          simpa [S0, rho] using S.signedArea_permute_finRotate_pow k
        have hTarea : T0.signedArea = T.signedArea := by
          simpa [T0, theta] using T.signedArea_permute_finRotate_pow q
        obtain ⟨b, hb⟩ :=
          exists_closedWalkHull_eq_vadd_permute_finRotate_pow T hm q
        have hT0compact : IsCompact (closedWalkHull T0) := by
          rw [closedWalkHull]
          exact (Set.finite_range _).isCompact_convexHull ℝ
        have hT0nonempty : (closedWalkHull T0).Nonempty := by
          rw [closedWalkHull]
          let z : Fin m := ⟨0, hm⟩
          refine ⟨T0.toPolygon.vertices z, ?_⟩
          apply subset_convexHull ℝ
          exact ⟨z, rfl⟩
        have hsupport_vadd (a : Point) (K : Set Point)
            (hKcp : IsCompact K) (hKne : K.Nonempty) (z : Point) :
            supportValue (a +ᵥ K) z =
              inner ℝ a z + supportValue K z := by
          have hAcp : IsCompact (a +ᵥ K) := by
            change IsCompact ((fun x : Point => a + x) '' K)
            exact hKcp.image (continuous_const.add continuous_id)
          have hAne : (a +ᵥ K).Nonempty := by
            obtain ⟨x, hx⟩ := hKne
            refine ⟨a + x, ?_⟩
            change a + x ∈ (fun y : Point => a + y) '' K
            exact ⟨x, hx, rfl⟩
          obtain ⟨x, hx, hxEq, hxMax⟩ :=
            exists_supportPoint hKcp hKne z
          obtain ⟨y, hy, hyEq, hyMax⟩ :=
            exists_supportPoint hAcp hAne z
          apply le_antisymm
          · change y ∈ (fun x : Point => a + x) '' K at hy
            obtain ⟨x', hx', rfl⟩ := hy
            rw [hyEq, hxEq, inner_add_left]
            exact add_le_add_right (hxMax x' hx') _
          · rw [hxEq]
            have hax : a + x ∈ a +ᵥ K := by
              change a + x ∈ (fun y : Point => a + y) '' K
              exact ⟨x, hx, rfl⟩
            calc
              inner ℝ a z + inner ℝ x z = inner ℝ (a + x) z :=
                (inner_add_left a x z).symm
              _ ≤ supportValue (a +ᵥ K) z :=
                inner_le_supportValue hAcp hAne hax
        have hedge_vadd (a : Point) (K : Set Point)
            (hKcp : IsCompact K) (hKne : K.Nonempty)
            {l : ℕ} (W : MathLab.PolygonRearrangement.ClosedWalk l) :
            edgeSupportSum (a +ᵥ K) W = edgeSupportSum K W := by
          rw [edgeSupportSum, edgeSupportSum]
          simp_rw [hsupport_vadd a K hKcp hKne]
          rw [Finset.sum_add_distrib]
          have hcoord0 : (∑ i : Fin l, (W.edge i) 0) = 0 := by
            have h := congrArg (fun x : Point => x 0) W.sum_edge_eq_zero
            simpa only [WithLp.ofLp_sum, Finset.sum_apply,
              PiLp.zero_apply] using h
          have hcoord1 : (∑ i : Fin l, (W.edge i) 1) = 0 := by
            have h := congrArg (fun x : Point => x 1) W.sum_edge_eq_zero
            simpa only [WithLp.ofLp_sum, Finset.sum_apply,
              PiLp.zero_apply] using h
          have hinner :
              (∑ i : Fin l, inner ℝ a (outwardNormal (W.edge i))) = 0 := by
            have hformula (e : Point) :
                inner ℝ a (outwardNormal e) =
                  a 0 * e 1 - a 1 * e 0 := by
              simp [outwardNormal, PiLp.inner_apply, Fin.sum_univ_two]
              ring
            simp_rw [hformula]
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum, hcoord1, hcoord0]
            ring
          rw [hinner, zero_add]
        have hedge_translation :
            edgeSupportSum (closedWalkHull T) S =
              edgeSupportSum (closedWalkHull T0) S := by
          rw [hb]
          exact hedge_vadd b (closedWalkHull T0)
            hT0compact hT0nonempty S
        have hedge_permutation :
            edgeSupportSum (closedWalkHull T0) S0 =
              edgeSupportSum (closedWalkHull T0) S := by
          simpa [edgeSupportSum, S0,
            MathLab.PolygonRearrangement.ClosedWalk.edge_permute] using
              Equiv.sum_comp rho (fun i : Fin n =>
                supportValue (closedWalkHull T0)
                  (outwardNormal (S.edge i)))
        have hedge_transport :
            edgeSupportSum (closedWalkHull T0) S0 =
              edgeSupportSum (closedWalkHull T) S := by
          rw [hedge_permutation]
          exact hedge_translation.symm
        change (A.sortedCompanion υ).signedArea =
          S.signedArea + T.signedArea +
            edgeSupportSum (closedWalkHull T) S
        rw [hsortEq, hout, hcoeff0, hSarea, hTarea, hedge_transport]


/-- **FINITE POLYGONAL BOUNDARY-WALK CERTIFICATE.**  Every nonempty finite
convex hull is, up to translation, the hull of a cyclically sorted closed edge
walk.  The positive length permits the point case (`m = 1`) and segment case
(`m = 2`) while excluding the empty-range junk value. -/
private theorem exists_sortedCompanion_vadd_eq_of_isPolygonalConvex
    (K : Set Point) (hKne : K.Nonempty) (hKpoly : IsPolygonalConvex K) :
    ∃ (m : ℕ) (R : MathLab.PolygonRearrangement.ClosedWalk m)
        (τ : Equiv.Perm (Fin m)) (a : Point),
      0 < m ∧ R.IsCyclicCCWEdgeSort τ ∧ K = a +ᵥ companionHull R τ := by
  obtain ⟨W, hK⟩ := hKpoly
  have hWne : W.Nonempty := by
    by_contra hWne
    have hWempty : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hWne
    subst W
    simp only [Finset.coe_empty, convexHull_empty] at hK
    rw [hK] at hKne
    exact not_nonempty_empty hKne
  obtain ⟨m, F, hm, hsort, hhull⟩ :=
    exists_ccwBoundaryPolygon_convexHull_finset W hWne
  refine ⟨m, MathLab.PolygonRearrangement.closedWalkOfPolygon F,
    Equiv.refl (Fin m), F ⟨0, hm⟩, hm, hsort, ?_⟩
  calc
    K = convexHull ℝ (W : Set Point) := hK
    _ = convexHull ℝ (range F.vertices) := hhull
    _ = F ⟨0, hm⟩ +ᵥ companionHull
        (MathLab.PolygonRearrangement.closedWalkOfPolygon F)
        (Equiv.refl (Fin m)) :=
      (vadd_companionHull_closedWalkOfPolygon_refl F hm).symm

/-- **FINITE ANGULAR-MERGE AREA CERTIFICATE.**  Stable angular merging of
two nonempty cyclically sorted closed edge walks traces their Minkowski-sum
hull.  Expanding the merged pair-determinant shoelace formula leaves exactly
the support sum of the second hull against the first walk.  Zero edges,
codirected ties, repeated edges, and lower-dimensional hulls are included. -/
private theorem areaReal_add_companionHull_eq
    {n m : ℕ} (Q : MathLab.PolygonRearrangement.ClosedWalk n)
    (σ : Equiv.Perm (Fin n)) (hσ : Q.IsCyclicCCWEdgeSort σ) (hn : 0 < n)
    (R : MathLab.PolygonRearrangement.ClosedWalk m)
    (τ : Equiv.Perm (Fin m)) (hτ : R.IsCyclicCCWEdgeSort τ) (hm : 0 < m) :
    areaReal (companionHull Q σ + companionHull R τ) =
      areaReal (companionHull Q σ) + areaReal (companionHull R τ) +
        edgeSupportSum (companionHull R τ) (Q.sortedCompanion σ) := by
  obtain ⟨υ, a, hυ, hhull⟩ :=
    exists_stableAngularMergeHull Q σ hσ hn R τ hτ hm
  have hcoeff :=
    signedArea_sortedAppend_eq_add_add_edgeSupportSum
      Q σ hσ hn R τ hτ hm υ hυ
  calc
    areaReal (companionHull Q σ + companionHull R τ) =
        areaReal (companionHull
          (appendClosedWalk (Q.sortedCompanion σ) (R.sortedCompanion τ)) υ) := by
      rw [hhull, areaReal_vadd]
    _ = ((appendClosedWalk (Q.sortedCompanion σ)
          (R.sortedCompanion τ)).sortedCompanion υ).signedArea :=
      areaReal_companionHull_eq_signedArea _ υ hυ
    _ = (Q.sortedCompanion σ).signedArea +
          (R.sortedCompanion τ).signedArea +
            edgeSupportSum (companionHull R τ) (Q.sortedCompanion σ) := hcoeff
    _ = areaReal (companionHull Q σ) + areaReal (companionHull R τ) +
          edgeSupportSum (companionHull R τ) (Q.sortedCompanion σ) := by
      rw [areaReal_companionHull_eq_signedArea Q σ hσ,
        areaReal_companionHull_eq_signedArea R τ hτ]

/-- Trap-2/5 witness for the boundary-walk statement's point stratum. -/
private example :
    let K : Set Point := {0}
    K.Nonempty ∧ IsPolygonalConvex K := by
  dsimp
  exact ⟨singleton_nonempty 0, ⟨{0}, by simp⟩⟩

/-- Trap-2 witness for the angular-merge statement: two genuine positive-area
triangle walks inhabit both sortedness and positive-length hypotheses. -/
private example :
    let Q := MathLab.PolygonRearrangement.closedWalkOfPolygon
      MathLab.PolygonRearrangement.triangle
    Q.IsCyclicCCWEdgeSort (Equiv.refl (Fin 3)) ∧ 0 < (3 : ℕ) ∧
      Q.IsCyclicCCWEdgeSort (Equiv.refl (Fin 3)) ∧ 0 < (3 : ℕ) := by
  dsimp
  exact ⟨MathLab.PolygonRearrangement.triangle_isCyclicCCWEdgeSort, by norm_num,
    MathLab.PolygonRearrangement.triangle_isCyclicCCWEdgeSort, by norm_num⟩

/-- **POLYGONAL SUPPORT/MIXED-AREA (S1 variant).**  For the cyclically sorted
companion, the edge-support sum is twice the polarized mixed area of its
convex hull and the polygonal body `K`.  This is only the sorted-companion
variant required by S1, not the unrestricted compact-convex theorem. -/
theorem edgeSupportSum_eq_two_planarMixedArea
    (K : Set Point) (hKcv : Convex ℝ K) (hKcp : IsCompact K) (hKne : K.Nonempty)
    (hKpoly : IsPolygonalConvex K) {n : ℕ} (F : Polygon Point n)
    (hF : MathLab.PolygonRearrangement.IsSimplePositiveCycle F)
    (σ : Equiv.Perm (Fin n))
    (hσ : (MathLab.PolygonRearrangement.closedWalkOfPolygon F).IsCyclicCCWEdgeSort σ) :
    edgeSupportSum K
        ((MathLab.PolygonRearrangement.closedWalkOfPolygon F).sortedCompanion σ) =
      2 * planarMixedArea
        (companionHull (MathLab.PolygonRearrangement.closedWalkOfPolygon F) σ) K := by
  let Q := MathLab.PolygonRearrangement.closedWalkOfPolygon F
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) hF.1
  obtain ⟨m, R, τ, a, hm, hτ, hK⟩ :=
    exists_sortedCompanion_vadd_eq_of_isPolygonalConvex K hKne hKpoly
  have hRcompact : IsCompact (companionHull R τ) :=
    companionHull_isCompact R τ
  have hRnonempty : (companionHull R τ).Nonempty :=
    companionHull_nonempty R τ hm
  have hsupport_vadd (b : Point) (A : Set Point)
      (hAcp : IsCompact A) (hAne : A.Nonempty) (z : Point) :
      supportValue (b +ᵥ A) z = inner ℝ b z + supportValue A z := by
    have hBcp : IsCompact (b +ᵥ A) := by
      change IsCompact ((fun x : Point => b + x) '' A)
      exact hAcp.image (continuous_const.add continuous_id)
    have hBne : (b +ᵥ A).Nonempty := by
      obtain ⟨x, hx⟩ := hAne
      refine ⟨b + x, ?_⟩
      change b + x ∈ (fun y : Point => b + y) '' A
      exact ⟨x, hx, rfl⟩
    obtain ⟨x, hx, hxEq, hxMax⟩ := exists_supportPoint hAcp hAne z
    obtain ⟨y, hy, hyEq, hyMax⟩ := exists_supportPoint hBcp hBne z
    apply le_antisymm
    · change y ∈ (fun x : Point => b + x) '' A at hy
      obtain ⟨x', hx', rfl⟩ := hy
      rw [hyEq, hxEq, inner_add_left]
      exact add_le_add_right (hxMax x' hx') _
    · rw [hxEq]
      have hbx : b + x ∈ b +ᵥ A := by
        change b + x ∈ (fun y : Point => b + y) '' A
        exact ⟨x, hx, rfl⟩
      calc
        inner ℝ b z + inner ℝ x z = inner ℝ (b + x) z :=
          (inner_add_left b x z).symm
        _ ≤ supportValue (b +ᵥ A) z :=
          inner_le_supportValue hBcp hBne hbx
  have hedge_vadd (b : Point) (A : Set Point)
      (hAcp : IsCompact A) (hAne : A.Nonempty)
      {l : ℕ} (W : MathLab.PolygonRearrangement.ClosedWalk l) :
      edgeSupportSum (b +ᵥ A) W = edgeSupportSum A W := by
    rw [edgeSupportSum, edgeSupportSum]
    simp_rw [hsupport_vadd b A hAcp hAne]
    rw [Finset.sum_add_distrib]
    have hcoord0 : (∑ i : Fin l, (W.edge i) 0) = 0 := by
      have h := congrArg (fun x : Point => x 0) W.sum_edge_eq_zero
      simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] using h
    have hcoord1 : (∑ i : Fin l, (W.edge i) 1) = 0 := by
      have h := congrArg (fun x : Point => x 1) W.sum_edge_eq_zero
      simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] using h
    have hinner :
        (∑ i : Fin l, inner ℝ b (outwardNormal (W.edge i))) = 0 := by
      have hformula (e : Point) :
          inner ℝ b (outwardNormal e) = b 0 * e 1 - b 1 * e 0 := by
        simp [outwardNormal, PiLp.inner_apply, Fin.sum_univ_two]
        ring
      simp_rw [hformula]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hcoord1, hcoord0]
      ring
    rw [hinner, zero_add]
  have hedgeK :
      edgeSupportSum K (Q.sortedCompanion σ) =
        edgeSupportSum (companionHull R τ) (Q.sortedCompanion σ) := by
    rw [hK]
    exact hedge_vadd a (companionHull R τ) hRcompact hRnonempty _
  have hsum_vadd :
      companionHull Q σ + K =
        a +ᵥ (companionHull Q σ + companionHull R τ) := by
    rw [hK]
    simpa using vadd_set_add_vadd_set (0 : Point) a
      (companionHull Q σ) (companionHull R τ)
  have harea_sum :
      areaReal (companionHull Q σ + K) =
        areaReal (companionHull Q σ + companionHull R τ) := by
    rw [hsum_vadd, areaReal_vadd]
  have harea_K : areaReal K = areaReal (companionHull R τ) := by
    rw [hK, areaReal_vadd]
  have hmerge := areaReal_add_companionHull_eq Q σ hσ hn R τ hτ hm
  change edgeSupportSum K (Q.sortedCompanion σ) =
    2 * planarMixedArea (companionHull Q σ) K
  rw [hedgeK]
  unfold planarMixedArea
  rw [harea_sum, harea_K, hmerge]
  ring

/-- **POLYGONAL NONNEGATIVITY (S1 variant).**  Polarized mixed area is
nonnegative for nonempty compact convex polygons.  No unrestricted
compact-convex claim is made here. -/
theorem planarMixedArea_nonneg
    (A B : Set Point) (hAcv : Convex ℝ A) (hAcp : IsCompact A) (hAne : A.Nonempty)
    (hApoly : IsPolygonalConvex A) (hBcv : Convex ℝ B) (hBcp : IsCompact B)
    (hBne : B.Nonempty) (hBpoly : IsPolygonalConvex B) :
    0 ≤ planarMixedArea A B := by
  have hABcp : IsCompact (A + B) := hAcp.add hBcp
  have hAfin : volume A ≠ ∞ := hAcp.measure_lt_top.ne
  have hBfin : volume B ≠ ∞ := hBcp.measure_lt_top.ne
  have hABfin : volume (A + B) ≠ ∞ := hABcp.measure_lt_top.ne
  have hArfin : volume A ^ (2 : ℝ)⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hAfin
  have hBrfin : volume B ^ (2 : ℝ)⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hBfin
  have hABrfin : volume (A + B) ^ (2 : ℝ)⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hABfin
  have hBM := MathLab.PlanarBrunnMinkowski.planar_brunn_minkowski
    hAne hAcp.measurableSet hBne hBcp.measurableSet hABcp.measurableSet
  have hBMreal :
      (volume A ^ (2 : ℝ)⁻¹).toReal + (volume B ^ (2 : ℝ)⁻¹).toReal ≤
        (volume (A + B) ^ (2 : ℝ)⁻¹).toReal := by
    rw [← ENNReal.toReal_add hArfin hBrfin]
    exact (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hArfin, hBrfin⟩)
      hABrfin).2 hBM
  have hBMroot :
      Real.sqrt (areaReal A) + Real.sqrt (areaReal B) ≤
        Real.sqrt (areaReal (A + B)) := by
    simpa [areaReal, Real.sqrt_eq_rpow, div_eq_mul_inv,
      ENNReal.toReal_rpow] using hBMreal
  have ha0 : 0 ≤ areaReal A := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ areaReal B := ENNReal.toReal_nonneg
  have hab0 : 0 ≤ areaReal (A + B) := ENNReal.toReal_nonneg
  have hsa0 : 0 ≤ Real.sqrt (areaReal A) := Real.sqrt_nonneg _
  have hsb0 : 0 ≤ Real.sqrt (areaReal B) := Real.sqrt_nonneg _
  have hsab0 : 0 ≤ Real.sqrt (areaReal (A + B)) := Real.sqrt_nonneg _
  have hsqA : Real.sqrt (areaReal A) ^ 2 = areaReal A := Real.sq_sqrt ha0
  have hsqB : Real.sqrt (areaReal B) ^ 2 = areaReal B := Real.sq_sqrt hb0
  have hsqAB : Real.sqrt (areaReal (A + B)) ^ 2 = areaReal (A + B) :=
    Real.sq_sqrt hab0
  have hquad :
      areaReal A + areaReal B +
          2 * (Real.sqrt (areaReal A) * Real.sqrt (areaReal B)) ≤
        areaReal (A + B) := by
    nlinarith
  unfold planarMixedArea
  nlinarith [mul_nonneg hsa0 hsb0]

/-- **POLYGONAL MINKOWSKI (S1 variant).**  The square of mixed area dominates
the product of ordinary areas for nonempty compact convex polygons.  This is
the finite-hull specialization sufficient for S1. -/
theorem planarMixedArea_sq_ge
    (A B : Set Point) (hAcv : Convex ℝ A) (hAcp : IsCompact A) (hAne : A.Nonempty)
    (hApoly : IsPolygonalConvex A) (hBcv : Convex ℝ B) (hBcp : IsCompact B)
    (hBne : B.Nonempty) (hBpoly : IsPolygonalConvex B) :
    areaReal A * areaReal B ≤ planarMixedArea A B ^ 2 := by
  have hABcp : IsCompact (A + B) := hAcp.add hBcp
  have hAfin : volume A ≠ ∞ := hAcp.measure_lt_top.ne
  have hBfin : volume B ≠ ∞ := hBcp.measure_lt_top.ne
  have hABfin : volume (A + B) ≠ ∞ := hABcp.measure_lt_top.ne
  have hArfin : volume A ^ (2 : ℝ)⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hAfin
  have hBrfin : volume B ^ (2 : ℝ)⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hBfin
  have hABrfin : volume (A + B) ^ (2 : ℝ)⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hABfin
  have hBM := MathLab.PlanarBrunnMinkowski.planar_brunn_minkowski
    hAne hAcp.measurableSet hBne hBcp.measurableSet hABcp.measurableSet
  have hBMreal :
      (volume A ^ (2 : ℝ)⁻¹).toReal + (volume B ^ (2 : ℝ)⁻¹).toReal ≤
        (volume (A + B) ^ (2 : ℝ)⁻¹).toReal := by
    rw [← ENNReal.toReal_add hArfin hBrfin]
    exact (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hArfin, hBrfin⟩)
      hABrfin).2 hBM
  have hBMroot :
      Real.sqrt (areaReal A) + Real.sqrt (areaReal B) ≤
        Real.sqrt (areaReal (A + B)) := by
    simpa [areaReal, Real.sqrt_eq_rpow, div_eq_mul_inv,
      ENNReal.toReal_rpow] using hBMreal
  have ha0 : 0 ≤ areaReal A := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ areaReal B := ENNReal.toReal_nonneg
  have hab0 : 0 ≤ areaReal (A + B) := ENNReal.toReal_nonneg
  have hsa0 : 0 ≤ Real.sqrt (areaReal A) := Real.sqrt_nonneg _
  have hsb0 : 0 ≤ Real.sqrt (areaReal B) := Real.sqrt_nonneg _
  have hsab0 : 0 ≤ Real.sqrt (areaReal (A + B)) := Real.sqrt_nonneg _
  have hsqA : Real.sqrt (areaReal A) ^ 2 = areaReal A := Real.sq_sqrt ha0
  have hsqB : Real.sqrt (areaReal B) ^ 2 = areaReal B := Real.sq_sqrt hb0
  have hsqAB : Real.sqrt (areaReal (A + B)) ^ 2 = areaReal (A + B) :=
    Real.sq_sqrt hab0
  have hquad :
      areaReal A + areaReal B +
          2 * (Real.sqrt (areaReal A) * Real.sqrt (areaReal B)) ≤
        areaReal (A + B) := by
    nlinarith
  have hr0 : 0 ≤ Real.sqrt (areaReal A) * Real.sqrt (areaReal B) :=
    mul_nonneg hsa0 hsb0
  have hm :
      Real.sqrt (areaReal A) * Real.sqrt (areaReal B) ≤ planarMixedArea A B := by
    unfold planarMixedArea
    nlinarith
  have hm0 : 0 ≤ planarMixedArea A B := hr0.trans hm
  have hsq :
      (Real.sqrt (areaReal A) * Real.sqrt (areaReal B)) ^ 2 ≤
        planarMixedArea A B ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (add_nonneg hm0 hr0)]
  calc
    areaReal A * areaReal B =
        (Real.sqrt (areaReal A) * Real.sqrt (areaReal B)) ^ 2 := by
      rw [mul_pow, hsqA, hsqB]
    _ ≤ planarMixedArea A B ^ 2 := hsq

/-- **Polygonal B12 layer.**  The local proof uses the audited B99
strict-radial specialization of the virtual-hull certificate. -/
theorem polygonal_b12 (K : Set Point) (hKcv : Convex ℝ K) (hKcp : IsCompact K)
    (hKne : K.Nonempty) (hKpoly : IsPolygonalConvex K)
    (V : Finset Point) (hVne : V.Nonempty)
    (hKV : K ⊆ convexHull ℝ (V : Set Point)) :
    2 * volume K * volume (convexHull ℝ (V : Set Point))
      ≤ volume (capUnion K V) ^ 2 + volume K * volume (capUnion K V) := by
  classical
  by_cases hK0 : volume K = 0
  · exact b12_of_volume_eq_zero K V hK0
  have hKpos : 0 < volume K := pos_iff_ne_zero.2 hK0
  have hKint : (interior K).Nonempty :=
    nonempty_interior_of_volume_ne_zero hKcv hKcp hKpos.ne'
  obtain ⟨o, hoK⟩ := hKint
  have hoCap : ∀ v ∈ V, o ∈ interior (cap K v) := by
    intro v hv
    exact interior_mono (subset_cap K v) hoK
  obtain ⟨n, F, hF, _hBoundary, hRegion0, hHull0, hCommonSide,
    hFanCover, hFanAEDisjoint⟩ :=
    exists_simplePositiveCycle_iUnion_polygonalConvex_of_common_interior
      V hVne (cap K) o
      (fun v hv => convex_cap K v)
      (fun v hv => isPolygonalConvex_cap hKpoly v) hoCap
  have hRegion : MathLab.PolygonRearrangement.enclosedRegion F = capUnion K V := by
    simpa [capUnion] using hRegion0
  have hHull : convexHull ℝ (range F.vertices) = convexHull ℝ (V : Set Point) := by
    calc
      convexHull ℝ (range F.vertices) = convexHull ℝ (capUnion K V) := by
        simpa [capUnion] using hHull0
      _ = convexHull ℝ (V : Set Point) := convexHull_capUnion hKV
  have hside : ∀ i : Fin n, ∀ y ∈ K,
      ⟪y, outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)⟫_ℝ ≤
        ⟪F i, outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)⟫_ℝ := by
    intro i y hyK
    exact hCommonSide i y (fun v hv => subset_cap K v hyK)
  have hEdgeNe (i : Fin n) :
      MathLab.PolygonRearrangement.edgeVec F i ≠ 0 := by
    apply sub_ne_zero.mpr
    exact (hF.2.2.1 i).symm
  have hNormalNe (i : Fin n) :
      outwardNormal (MathLab.PolygonRearrangement.edgeVec F i) ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : Point => z 0) h
    have h1 := congrArg (fun z : Point => z 1) h
    simp only [outwardNormal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, neg_eq_zero] at h0 h1
    apply hEdgeNe i
    ext q
    fin_cases q
    · exact neg_eq_zero.mp h1
    · exact h0
  have hstrict (i : Fin n) :
      ⟪o, outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)⟫_ℝ <
        ⟪F i, outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)⟫_ℝ := by
    have hoi := hside i o (interior_subset hoK)
    apply lt_of_le_of_ne hoi
    intro heq
    let v : Point := outwardNormal (MathLab.PolygonRearrangement.edgeVec F i)
    have hv : v ≠ 0 := hNormalNe i
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior o hoK
    have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t : ℝ := ε / (2 * ‖v‖)
    have ht : 0 < t := by
      dsimp [t]
      positivity
    let y : Point := o + t • v
    have hyball : y ∈ Metric.ball o ε := by
      rw [Metric.mem_ball]
      change dist (o + t • v) o < ε
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      dsimp [t]
      field_simp
      nlinarith
    have hyK : y ∈ K := interior_subset (hball hyball)
    have hy := hside i y hyK
    have hvv : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
    dsimp [y] at hy
    rw [inner_add_left, real_inner_smul_left] at hy
    dsimp [v] at heq hy
    nlinarith
  have hRadial (i : Fin n) :
      0 < MathLab.PlanarArea.det2 (F i - o) (F (finRotate n i) - o) := by
    have h := hstrict i
    simp only [outwardNormal, MathLab.PolygonRearrangement.edgeVec,
      MathLab.PlanarArea.det2, PiLp.inner_apply, Fin.sum_univ_two,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Real.inner_apply] at h ⊢
    nlinarith
  have hSignedArea : MathLab.PolygonRearrangement.signedArea F =
      areaReal (capUnion K V) := by
    apply signedArea_eq_areaReal_of_radialFan F o (capUnion K V)
    · intro i
      exact hCommonSide i o (fun v hv => interior_subset (hoCap v hv))
    · simpa [capUnion] using hFanCover
    · exact hFanAEDisjoint
  obtain ⟨σ, hσ⟩ :=
    MathLab.PolygonRearrangement.exists_isCyclicCCWEdgeSort
      (MathLab.PolygonRearrangement.closedWalkOfPolygon F)
  let H : Set Point :=
    companionHull (MathLab.PolygonRearrangement.closedWalkOfPolygon F) σ
  have hHcv : Convex ℝ H := convex_convexHull ℝ _
  have hHcp : IsCompact H := by
    exact (Set.finite_range _).isCompact_convexHull ℝ
  have hHne : H.Nonempty := by
    have hn : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 3) hF.1
    let i : Fin n := ⟨0, hn⟩
    exact ⟨((MathLab.PolygonRearrangement.closedWalkOfPolygon F).sortedCompanion σ).toPolygon i,
      subset_convexHull ℝ _ ⟨i, rfl⟩⟩
  have hHpoly : IsPolygonalConvex H := by
    refine ⟨Finset.univ.image
      ((MathLab.PolygonRearrangement.closedWalkOfPolygon F).sortedCompanion σ).toPolygon.vertices,
      ?_⟩
    apply congrArg (convexHull ℝ)
    ext y
    simp [H, companionHull]

  let Q := MathLab.PolygonRearrangement.closedWalkOfPolygon F
  obtain ⟨τ, hτ⟩ :=
    MathLab.PolygonRearrangement.exists_virtualHullBlockReversal_of_strictRadialFan
      F o hF hRadial hFanAEDisjoint
  let ρ : Equiv.Perm (Fin n) := σ.trans τ.symm
  have hρ : (Q.permute τ).IsCyclicCCWEdgeSort ρ := by
    rcases hσ with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    intro p hp
    simpa only [Q, ρ, MathLab.PolygonRearrangement.ClosedWalk.edge_permute,
      Equiv.trans_apply, Equiv.apply_symm_apply] using hk p hp
  have hwalk : (Q.permute τ).sortedCompanion ρ = Q.sortedCompanion σ := by
    cases Q
    simp [MathLab.PolygonRearrangement.ClosedWalk.sortedCompanion,
      MathLab.PolygonRearrangement.ClosedWalk.permute, ρ]
  have hcomp : (Q.permute τ).companionArea ρ = Q.companionArea σ := by
    simp only [MathLab.PolygonRearrangement.ClosedWalk.companionArea, hwalk]
  have hSignedCVX :
      2 * MathLab.PolygonRearrangement.hullArea F ≤
        MathLab.PolygonRearrangement.signedArea F + Q.companionArea σ := by
    have hbound :
        2 * MathLab.PolygonRearrangement.hullArea F -
            MathLab.PolygonRearrangement.signedArea F ≤ Q.companionArea σ := by
      rw [← hτ]
      exact (MathLab.PolygonRearrangement.edgeSortMax (Q.permute τ) ρ hρ).trans_eq hcomp
    linarith
  have hCVX :
      2 * areaReal (convexHull ℝ (V : Set Point)) ≤
        areaReal (capUnion K V) + areaReal H := by
    simpa [areaReal, H, companionHull, Q,
      MathLab.PolygonRearrangement.hullArea,
      MathLab.PolygonRearrangement.ClosedWalk.companionArea,
      hSignedArea, hHull] using hSignedCVX
  have hSupport0 := edgeSupportSum_le_two_signedArea K hKcp hKne F hside
  have hSupport :
      edgeSupportSum K (MathLab.PolygonRearrangement.closedWalkOfPolygon F) ≤
        2 * areaReal (capUnion K V) := by
    simpa [hSignedArea] using hSupport0
  have hMixedId :=
    edgeSupportSum_eq_two_planarMixedArea K hKcv hKcp hKne hKpoly F hF σ hσ
  have hPerimeterInvariant :=
    edgeSupportSum_sortedCompanion K
      (MathLab.PolygonRearrangement.closedWalkOfPolygon F) σ
  have hMixed_le : planarMixedArea H K ≤ areaReal (capUnion K V) := by
    have htwice : 2 * planarMixedArea H K ≤ 2 * areaReal (capUnion K V) := by
      calc
        2 * planarMixedArea H K =
            edgeSupportSum K
              ((MathLab.PolygonRearrangement.closedWalkOfPolygon F).sortedCompanion σ) := by
          simpa [H] using hMixedId.symm
        _ = edgeSupportSum K (MathLab.PolygonRearrangement.closedWalkOfPolygon F) :=
          hPerimeterInvariant
        _ ≤ 2 * areaReal (capUnion K V) := hSupport
    linarith
  have hMixed_nonneg : 0 ≤ planarMixedArea H K :=
    planarMixedArea_nonneg H K hHcv hHcp hHne hHpoly hKcv hKcp hKne hKpoly
  have hMinkowski :
      areaReal H * areaReal K ≤ planarMixedArea H K ^ 2 :=
    planarMixedArea_sq_ge H K hHcv hHcp hHne hHpoly hKcv hKcp hKne hKpoly
  have hMixed_sq_le :
      planarMixedArea H K ^ 2 ≤ areaReal (capUnion K V) ^ 2 := by
    have hu0 : 0 ≤ areaReal (capUnion K V) := ENNReal.toReal_nonneg
    nlinarith
  have hProduct :
      areaReal K * areaReal H ≤ areaReal (capUnion K V) ^ 2 := by
    calc
      areaReal K * areaReal H = areaReal H * areaReal K := mul_comm _ _
      _ ≤ planarMixedArea H K ^ 2 := hMinkowski
      _ ≤ areaReal (capUnion K V) ^ 2 := hMixed_sq_le
  have hFinalReal :
      2 * areaReal K * areaReal (convexHull ℝ (V : Set Point)) ≤
        areaReal (capUnion K V) ^ 2 + areaReal K * areaReal (capUnion K V) := by
    have hk0 : 0 ≤ areaReal K := ENNReal.toReal_nonneg
    have hscaled :
        0 ≤ areaReal K *
          (areaReal (capUnion K V) + areaReal H -
            2 * areaReal (convexHull ℝ (V : Set Point))) :=
      mul_nonneg hk0 (sub_nonneg.2 hCVX)
    nlinarith
  have hKtop : volume K ≠ ⊤ := hKcp.measure_lt_top.ne
  have hCtop : volume (convexHull ℝ (V : Set Point)) ≠ ⊤ :=
    (V.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne
  have hUtop : volume (capUnion K V) ≠ ⊤ := capUnion_volume_ne_top hKV
  have hLtop :
      2 * volume K * volume (convexHull ℝ (V : Set Point)) ≠ ⊤ := by
    simp [ENNReal.mul_ne_top, hKtop, hCtop]
  have hRtop :
      volume (capUnion K V) ^ 2 + volume K * volume (capUnion K V) ≠ ⊤ := by
    simp [ENNReal.mul_ne_top, hKtop, hUtop, sq]
  apply (ENNReal.toReal_le_toReal hLtop hRtop).mp
  simpa [areaReal, ENNReal.toReal_mul, ENNReal.toReal_add,
    ENNReal.toReal_pow, ENNReal.mul_ne_top, hKtop, hUtop, sq] using hFinalReal

/-- **Compact-export statement layer.**  Polygonal B12 for all finite convex
hulls implies B12 for arbitrary nonempty compact convex `K`, with the same
fixed generator set throughout the approximation. -/
theorem compact_export
    (hpoly : ∀ (K : Set Point), Convex ℝ K → IsCompact K → K.Nonempty →
      IsPolygonalConvex K → ∀ (V : Finset Point), V.Nonempty →
      K ⊆ convexHull ℝ (V : Set Point) →
      2 * volume K * volume (convexHull ℝ (V : Set Point))
        ≤ volume (capUnion K V) ^ 2 + volume K * volume (capUnion K V))
    (K : Set Point) (hKcv : Convex ℝ K) (hKcp : IsCompact K) (hKne : K.Nonempty)
    (V : Finset Point) (hVne : V.Nonempty)
    (hKV : K ⊆ convexHull ℝ (V : Set Point)) :
    2 * volume K * volume (convexHull ℝ (V : Set Point))
      ≤ volume (capUnion K V) ^ 2 + volume K * volume (capUnion K V) := by
  classical
  by_cases hK0 : volume K = 0
  · exact b12_of_volume_eq_zero K V hK0
  -- In the positive-volume branch, convexity forces a genuine interior point.
  have hKint : (interior K).Nonempty :=
    nonempty_interior_of_volume_ne_zero hKcv hKcp hK0
  obtain ⟨x, hxKint⟩ := hKint
  obtain ⟨b, hxb, hbK⟩ :=
    exists_mem_interior_convexHull_affineBasis (mem_interior_iff_mem_nhds.mp hxKint)
  -- Adjoin one fixed interior simplex to finite prefixes of a dense sequence.
  let _ : Nonempty K := hKne.to_subtype
  let d : ℕ → K := TopologicalSpace.denseSeq K
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq K
  let dp : ℕ → Point := fun n => d n
  let B : Finset Point := Finset.univ.image b
  let W : ℕ → Finset Point := fun n => B ∪ (Finset.range (n + 1)).image dp
  let P : ℕ → Set Point := fun n => convexHull ℝ (W n : Set Point)
  -- The resulting polygonal bodies are increasing, compact, nonempty, and lie in `K`.
  have hWsub : ∀ n, (W n : Set Point) ⊆ K := by
    intro n y hy
    simp only [W, B, Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hy
    rcases hy with hy | hy
    · obtain ⟨i, -, rfl⟩ := hy
      exact hbK (subset_convexHull ℝ _ ⟨i, rfl⟩)
    · obtain ⟨j, -, rfl⟩ := hy
      exact (d j).property
  have hWmono : ∀ ⦃n m⦄, n ≤ m → (W n : Set Point) ⊆ (W m : Set Point) := by
    intro n m hnm y hy
    simp only [W, Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hy ⊢
    rcases hy with hy | hy
    · exact Or.inl hy
    · obtain ⟨j, hj, rfl⟩ := hy
      exact Or.inr ⟨j, Finset.mem_range.2
        (lt_of_lt_of_le (Finset.mem_range.1 hj) (Nat.add_le_add_right hnm 1)), rfl⟩
  have hPcv (n : ℕ) : Convex ℝ (P n) := convex_convexHull ℝ _
  have hPsub (n : ℕ) : P n ⊆ K := convexHull_min (hWsub n) hKcv
  have hPmono : Monotone P := by
    intro n m hnm
    exact convexHull_mono (hWmono hnm)
  have hPcp (n : ℕ) : IsCompact (P n) :=
    (W n).finite_toSet.isCompact_convexHull ℝ
  have hPne (n : ℕ) : (P n).Nonempty := by
    refine ⟨dp 0, subset_convexHull ℝ _ ?_⟩
    simp only [W, Finset.mem_coe, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨0, by simp, rfl⟩
  have hPpoly (n : ℕ) : IsPolygonalConvex (P n) := ⟨W n, rfl⟩
  -- Their union is convex and dense in `K`.
  let A : Set Point := ⋃ n, P n
  have hAcv : Convex ℝ A := by
    exact convex_iUnion_of_monotone P hPcv hPmono
  have hAsub : A ⊆ K := by
    intro y hy
    obtain ⟨n, hyn⟩ := mem_iUnion.1 hy
    exact hPsub n hyn
  have hRangeA : range dp ⊆ A := by
    rintro _ ⟨n, rfl⟩
    apply mem_iUnion.2
    refine ⟨n, subset_convexHull ℝ _ ?_⟩
    simp only [W, Finset.mem_coe, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨n, by simp, rfl⟩
  have hClosureRange : closure (range dp) = K := by
    calc
      closure (range dp) = closure (((↑) : K → Point) '' range d) := by
        change closure (range (fun n => ((d n : K) : Point))) = _
        rw [range_comp']
      _ = ((↑) : K → Point) '' closure (range d) :=
        hKcp.isClosed.isClosedEmbedding_subtypeVal.closure_image_eq _
      _ = K := by rw [hd.closure_range, image_univ, Subtype.range_coe]
  have hKAclosure : K ⊆ closure A := by
    rw [← hClosureRange]
    exact closure_mono hRangeA
  have hClosureA : closure A = K := by
    exact subset_antisymm (closure_minimal hAsub hKcp.isClosed) hKAclosure
  -- The fixed simplex identifies interiors, so the omitted part is boundary-null.
  have hSimplexP0 : convexHull ℝ (range b) ⊆ P 0 := by
    apply convexHull_mono
    rintro _ ⟨i, rfl⟩
    apply Finset.mem_coe.2
    apply Finset.mem_union_left
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  have hAint : (interior A).Nonempty := by
    refine ⟨x, interior_mono (subset_iUnion P 0) (interior_mono hSimplexP0 hxb)⟩
  have hInteriorA : interior K = interior A := by
    rw [← hClosureA]
    exact hAcv.interior_closure_eq_interior_of_nonempty_interior hAint
  have hKsdiffA : volume (K \ A) = 0 := by
    apply measure_mono_null (t := frontier K) ?_ (hKcv.addHaar_frontier volume)
    intro y hy
    rw [hKcp.isClosed.frontier_eq]
    refine ⟨hy.1, ?_⟩
    rw [hInteriorA]
    exact fun hyint => hy.2 (interior_subset hyint)
  have hVolumeA : volume A = volume K :=
    measure_eq_measure_of_null_sdiff hAsub hKsdiffA
  have hVolumeP : Tendsto (fun n => volume (P n)) atTop (𝓝 (volume K)) := by
    have h := tendsto_measure_iUnion_atTop (μ := volume) hPmono
    simpa only [Function.comp_def, A, hVolumeA] using h
  -- Apply the same closure/frontier argument to every fixed cap apex.
  let Q : Point → ℕ → Set Point := fun v n => cap (P n) v
  let D : Point → Set Point := fun v => ⋃ n, Q v n
  have hQmono (v : Point) : Monotone (Q v) := by
    intro n m hnm
    exact cap_mono (hPmono hnm) v
  have hDcv (v : Point) : Convex ℝ (D v) := by
    exact convex_iUnion_of_monotone (Q v) (fun n => convex_cap (P n) v) (hQmono v)
  have hDsubCap (v : Point) : D v ⊆ cap K v := by
    intro y hy
    obtain ⟨n, hyn⟩ := mem_iUnion.1 hy
    exact cap_mono (hPsub n) v hyn
  have hAsubD (v : Point) : A ⊆ D v := by
    intro y hy
    obtain ⟨n, hyn⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨n, subset_cap (P n) v hyn⟩
  have hCapSubClosureD (v : Point) : cap K v ⊆ closure (D v) := by
    apply convexHull_min ?_ (hDcv v).closure
    intro y hy
    rcases hy with hyv | hyK
    · subst y
      exact subset_closure (mem_iUnion.2 ⟨0, generator_mem_cap (P 0) v⟩)
    · exact closure_mono (hAsubD v) (hKAclosure hyK)
  have hCapDiffD (v : Point) : volume (cap K v \ D v) = 0 := by
    apply measure_mono_null (t := frontier (D v)) ?_ ((hDcv v).addHaar_frontier volume)
    intro y hy
    exact ⟨hCapSubClosureD v hy.1, fun hyint => hy.2 (interior_subset hyint)⟩
  have hVolumeD (v : Point) : volume (D v) = volume (cap K v) :=
    volume_eq_of_convex_between_closure (hDcv v) (hDsubCap v) (hCapSubClosureD v)
  have hVolumeQ (v : Point) :
      Tendsto (fun n => volume (Q v n)) atTop (𝓝 (volume (cap K v))) := by
    have h := tendsto_measure_iUnion_atTop (μ := volume) (hQmono v)
    simpa only [Function.comp_def, D, hVolumeD v] using h
  -- A finite union of the capwise exceptional null sets is still null.
  let U : ℕ → Set Point := fun n => capUnion (P n) V
  let E : Set Point := ⋃ n, U n
  have hUmono : Monotone U := by
    intro n m hnm
    exact capUnion_mono (hPmono hnm) V
  have hEsub : E ⊆ capUnion K V := by
    intro y hy
    obtain ⟨n, hyn⟩ := mem_iUnion.1 hy
    exact capUnion_mono (hPsub n) V hyn
  have hExceptionalNull :
      volume (⋃ v ∈ (V : Set Point), cap K v \ D v) = 0 := by
    apply (measure_biUnion_null_iff V.countable_toSet).2
    intro v hv
    exact hCapDiffD v
  have hCapUnionDiffE : volume (capUnion K V \ E) = 0 := by
    apply measure_mono_null (t := ⋃ v ∈ (V : Set Point), cap K v \ D v) ?_
      hExceptionalNull
    intro y hy
    obtain ⟨v, hv, hyCap⟩ := mem_capUnion.1 hy.1
    have hyD : y ∉ D v := by
      intro hyv
      obtain ⟨n, hyn⟩ := mem_iUnion.1 hyv
      exact hy.2 (mem_iUnion.2 ⟨n, mem_capUnion.2 ⟨v, hv, hyn⟩⟩)
    exact mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨hv, ⟨hyCap, hyD⟩⟩⟩
  have hVolumeE : volume E = volume (capUnion K V) :=
    measure_eq_measure_of_null_sdiff hEsub hCapUnionDiffE
  have hVolumeU : Tendsto (fun n => volume (U n)) atTop (𝓝 (volume (capUnion K V))) := by
    have h := tendsto_measure_iUnion_atTop (μ := volume) hUmono
    simpa only [Function.comp_def, E, hVolumeE] using h
  -- All limiting factors are finite, so ENNReal multiplication is continuous here.
  have hKtop : volume K ≠ ⊤ := hKcp.measure_lt_top.ne
  have hCtop : volume (convexHull ℝ (V : Set Point)) ≠ ⊤ :=
    (V.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne
  have hUtop : volume (capUnion K V) ≠ ⊤ := capUnion_volume_ne_top hKV
  -- Take limits in the polygonal inequalities.
  have hTwoP : Tendsto (fun n => 2 * volume (P n)) atTop (𝓝 (2 * volume K)) :=
    ENNReal.Tendsto.const_mul hVolumeP (Or.inr (by norm_num))
  have hLeft :
      Tendsto (fun n => 2 * volume (P n) * volume (convexHull ℝ (V : Set Point)))
        atTop (𝓝 (2 * volume K * volume (convexHull ℝ (V : Set Point)))) :=
    ENNReal.Tendsto.mul_const hTwoP (Or.inr hCtop)
  have hSquare :
      Tendsto (fun n => volume (U n) ^ 2) atTop (𝓝 (volume (capUnion K V) ^ 2)) := by
    simpa only [pow_two] using
      ENNReal.Tendsto.mul hVolumeU (Or.inr hUtop) hVolumeU (Or.inr hUtop)
  have hMixed :
      Tendsto (fun n => volume (P n) * volume (U n)) atTop
        (𝓝 (volume K * volume (capUnion K V))) :=
    ENNReal.Tendsto.mul hVolumeP (Or.inr hUtop) hVolumeU (Or.inr hKtop)
  have hRight :
      Tendsto (fun n => volume (U n) ^ 2 + volume (P n) * volume (U n)) atTop
        (𝓝 (volume (capUnion K V) ^ 2 + volume K * volume (capUnion K V))) :=
    hSquare.add hMixed
  -- The order relation on `ℝ≥0∞` is closed.
  apply le_of_tendsto_of_tendsto' hLeft hRight
  intro n
  simpa only [U] using
    hpoly (P n) (hPcv n) (hPcp n) (hPne n) (hPpoly n) V hVne
      ((hPsub n).trans hKV)

#print axioms convexHull_capUnion
#print axioms body_subset_visibilityKernel
#print axioms exists_supportPoint
#print axioms b12_of_companion_and_product
#print axioms b12_of_volume_eq_zero
#print axioms exists_capUnion_isSimplePositiveCycle
#print axioms exists_ccwBoundaryPolygon_convexHull_finset
#print axioms exists_sortedCompanion_vadd_eq_of_isPolygonalConvex
#print axioms closedWalkHull_permute_append_eq_add_of_linearPolarSort
#print axioms exists_stableAngularMergeHull
#print axioms signedArea_permute_append_eq_add_add_edgeSupportSum_of_linearPolarSort
#print axioms signedArea_sortedAppend_eq_add_add_edgeSupportSum
#print axioms areaReal_add_companionHull_eq
#print axioms edgeSupportSum_eq_two_planarMixedArea
#print axioms polygonal_b12
#print axioms compact_export

end MathLab.P5.CapUnion
