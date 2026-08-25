/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonAlternatingCrosscutScratch
import MathLab.Geometry.PolygonRearrangement
import MathLab.Geometry.PolygonJordanBridgeScratch

/-!
# Radial spokes beyond convex-hull extreme points

This module records the convex-geometric part of the outer-crosscut route to
B116.  From a point in the hull, a ray can meet the hull beyond an extreme
point only at parameter at most one.  Consequently, outward spokes from
distinct extreme points have distinct directions and miss the hull after
their initial endpoints.

The results are deliberately independent of any cyclic-order conclusion.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonHullRadialSpokeScratch

open PolygonJordanBridgeScratch

private theorem inside_modelCurve_eq_openSquare :
    Schoenflies.inside Schoenflies.modelCurve =
      Schoenflies.Plane.openSquare 0 1 := by
  rw [Schoenflies.modelCurve_eq_frontier]
  exact Schoenflies.inside_frontier_closedSquare 0 1

/-- Radially project a nonzero vector to the boundary of the model square. -/
def squareRadialPoint (v : E) : E :=
  (Schoenflies.Plane.supNorm v)⁻¹ • v

/-- Translate by `o` and shrink by the positive scale `R`. -/
def shrinkFrom (o : E) (R : ℝ) (x : E) : E :=
  R⁻¹ • (x - o)

/-- A simple finite radius strictly larger than every translated listed
vertex.  Using a sum avoids any arg-max choices. -/
def hullShrinkScale {n : ℕ} (F : Polygon E n) (o : E) : ℝ :=
  1 + ∑ i : Fin n, Schoenflies.Plane.supNorm (F i - o)

/-- The affine map underlying `shrinkFrom`. -/
def shrinkAffine (o : E) (R : ℝ) : E →ᵃ[ℝ] E where
  toFun := shrinkFrom o R
  linear := R⁻¹ • LinearMap.id
  map_vadd' p v := by
    simp only [shrinkFrom, vadd_eq_add, LinearMap.smul_apply,
      LinearMap.id_apply, vsub_eq_sub]
    module

@[simp] theorem shrinkAffine_apply (o : E) (R : ℝ) (x : E) :
    shrinkAffine o R x = shrinkFrom o R x := rfl

/-- The closed outward spoke from a shrunk point to the model square. -/
def outwardSpoke (o : E) (R : ℝ) (p : E) : Set E :=
  segment ℝ (shrinkFrom o R p) (squareRadialPoint (p - o))

/-- A source arc, shrunk into the model square and extended to the square
boundary by its two outward spokes. -/
def radialCrosscutSet (A : Set E) (o : E) (R : ℝ) (p q : E) : Set E :=
  (outwardSpoke o R p ∪ (shrinkFrom o R '' A)) ∪ outwardSpoke o R q

theorem supNorm_pos_of_ne_zero {v : E} (hv : v ≠ 0) :
    0 < Schoenflies.Plane.supNorm v := by
  apply lt_of_le_of_ne (Schoenflies.Plane.supNorm_nonneg v)
  intro hzero
  apply hv
  ext i
  fin_cases i
  · have hle := Schoenflies.Plane.abs_zero_le_supNorm v
    rw [← hzero] at hle
    simpa using abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  · have hle := Schoenflies.Plane.abs_one_le_supNorm v
    rw [← hzero] at hle
    simpa using abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

/-- Radial projection really lands on `modelCurve`. -/
theorem squareRadialPoint_mem_modelCurve {v : E} (hv : v ≠ 0) :
    squareRadialPoint v ∈ Schoenflies.modelCurve := by
  change Schoenflies.Plane.supNorm
      ((Schoenflies.Plane.supNorm v)⁻¹ • v) = 1
  rw [Schoenflies.Plane.supNorm_smul,
    abs_of_pos (inv_pos.mpr (supNorm_pos_of_ne_zero hv)),
    inv_mul_cancel₀ (ne_of_gt (supNorm_pos_of_ne_zero hv))]

/-- Shrinking by a scale larger than the sup norm puts a point strictly in
the model square. -/
theorem shrinkFrom_mem_openSquare {o x : E} {R : ℝ}
    (hR : Schoenflies.Plane.supNorm (x - o) < R) :
    shrinkFrom o R x ∈ Schoenflies.Plane.openSquare 0 1 := by
  have hRpos : 0 < R :=
    lt_of_le_of_lt (Schoenflies.Plane.supNorm_nonneg _) hR
  rw [Schoenflies.mem_openSquare_zero_one]
  simp only [shrinkFrom, Schoenflies.Plane.supNorm_smul,
    abs_of_pos (inv_pos.mpr hRpos)]
  exact (inv_mul_lt_one₀ hRpos).2 hR

theorem hullShrinkScale_pos {n : ℕ} (F : Polygon E n) (o : E) :
    0 < hullShrinkScale F o := by
  dsimp only [hullShrinkScale]
  have hsum : 0 ≤ ∑ i : Fin n,
      Schoenflies.Plane.supNorm (F i - o) :=
    Finset.sum_nonneg fun _ _ => Schoenflies.Plane.supNorm_nonneg _
  linarith

theorem vertex_supNorm_lt_hullShrinkScale {n : ℕ}
    (F : Polygon E n) (o : E) (i : Fin n) :
    Schoenflies.Plane.supNorm (F i - o) < hullShrinkScale F o := by
  have hle : Schoenflies.Plane.supNorm (F i - o) ≤
      ∑ j : Fin n, Schoenflies.Plane.supNorm (F j - o) := by
    exact Finset.single_le_sum
      (fun j _ => Schoenflies.Plane.supNorm_nonneg (F j - o))
      (Finset.mem_univ i)
  dsimp only [hullShrinkScale]
  linarith

/-- After the canonical shrink, the entire finite vertex hull lies strictly
inside the model square. -/
theorem shrinkFrom_convexHull_subset_openSquare {n : ℕ}
    (F : Polygon E n) (o : E) {x : E}
    (hx : x ∈ convexHull ℝ (Set.range F.vertices)) :
    shrinkFrom o (hullShrinkScale F o) x ∈
      Schoenflies.Plane.openSquare 0 1 := by
  have hpre : Convex ℝ
      ((shrinkAffine o (hullShrinkScale F o)) ⁻¹'
        Schoenflies.Plane.openSquare 0 1) :=
    (Schoenflies.Plane.convex_openSquare 0 1).affine_preimage _
  have hrange : Set.range F.vertices ⊆
      (shrinkAffine o (hullShrinkScale F o)) ⁻¹'
        Schoenflies.Plane.openSquare 0 1 := by
    rintro y ⟨i, rfl⟩
    exact shrinkFrom_mem_openSquare
      (vertex_supNorm_lt_hullShrinkScale F o i)
  exact convexHull_min hrange hpre hx

theorem boundary_subset_convexHull_range {n : ℕ} (F : Polygon E n) :
    F.boundary ℝ ⊆ convexHull ℝ (Set.range F.vertices) := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
  exact (convex_convexHull ℝ (Set.range F.vertices)).segment_subset
    (subset_convexHull ℝ _ ⟨i, rfl⟩)
    (subset_convexHull ℝ _ ⟨finRotate n i, rfl⟩)
    (by simpa only [Polygon.edgeSet, affineSegment_eq_segment] using hxi)

theorem shrinkFrom_continuous (o : E) (R : ℝ) :
    Continuous (shrinkFrom o R) := by
  unfold shrinkFrom
  fun_prop

theorem shrinkFrom_injective (o : E) {R : ℝ} (hR : R ≠ 0) :
    Function.Injective (shrinkFrom o R) := by
  intro x y hxy
  have hscaled := congrArg (fun z : E => R • z) hxy
  simp only [shrinkFrom, smul_smul, mul_inv_cancel₀ hR, one_smul] at hscaled
  exact sub_left_injective hscaled

/-- Affine shrinking carries a polyline to the polyline on the mapped vertex
list. -/
theorem image_shrinkFrom_poly (o : E) (R : ℝ) :
    ∀ vs : List E,
      shrinkFrom o R '' Schoenflies.poly vs =
        Schoenflies.poly (vs.map (shrinkFrom o R))
  | [] => by simp [Schoenflies.poly]
  | [a] => by simp [Schoenflies.poly]
  | a :: b :: rest => by
      rw [Schoenflies.poly_cons_cons, Set.image_union,
        image_shrinkFrom_poly o R (b :: rest),
        show shrinkFrom o R '' segment ℝ a b =
            segment ℝ (shrinkFrom o R a) (shrinkFrom o R b) by
          change (shrinkAffine o R : E → E) '' segment ℝ a b =
            segment ℝ (shrinkAffine o R a) (shrinkAffine o R b)
          exact image_segment ℝ (shrinkAffine o R) a b]
      simp only [List.map_cons, Schoenflies.poly_cons_cons]

theorem IsPolygonal.image_shrinkFrom {A : Set E}
    (hA : Schoenflies.IsPolygonal A) (o : E) (R : ℝ) :
    Schoenflies.IsPolygonal (shrinkFrom o R '' A) := by
  rcases hA with ⟨vs, rfl⟩
  exact ⟨vs.map (shrinkFrom o R), image_shrinkFrom_poly o R vs⟩

theorem IsArcBetween.image_shrinkFrom {A : Set E} {p q : E}
    (hA : Schoenflies.IsArcBetween A p q) (o : E) {R : ℝ}
    (hR : R ≠ 0) :
    Schoenflies.IsArcBetween (shrinkFrom o R '' A)
      (shrinkFrom o R p) (shrinkFrom o R q) := by
  rcases hA with ⟨f, hfc, hfi, hfim, hf0, hf1⟩
  refine ⟨shrinkFrom o R ∘ f, ?_, ?_, ?_, ?_, ?_⟩
  · exact (shrinkFrom_continuous o R).continuousOn.comp hfc
      (fun _ _ => Set.mem_univ _)
  · intro s hs t ht hst
    exact hfi hs ht (shrinkFrom_injective o hR hst)
  · change (fun x => shrinkFrom o R (f x)) '' Set.Icc (0 : ℝ) 1 =
      shrinkFrom o R '' A
    rw [← Set.image_image, hfim]
  · simp only [Function.comp_apply, hf0]
  · simp only [Function.comp_apply, hf1]

/-- Apart from its endpoint on `modelCurve`, a radial spoke from a strictly
smaller square radius lies in the open model square. -/
theorem segment_shrink_squareRadialPoint_diff_subset_openSquare
    {v : E} (hv : v ≠ 0) {R : ℝ}
    (hR : Schoenflies.Plane.supNorm v < R) :
    segment ℝ (R⁻¹ • v) (squareRadialPoint v) \
        {squareRadialPoint v} ⊆ Schoenflies.Plane.openSquare 0 1 := by
  have hr : 0 < Schoenflies.Plane.supNorm v := supNorm_pos_of_ne_zero hv
  have hRpos : 0 < R := lt_trans hr hR
  intro x hx
  rcases hx.1 with ⟨a, b, ha, hb, hab, hxab⟩
  have haPos : 0 < a := by
    rcases lt_or_eq_of_le ha with haPos | ha0
    · exact haPos
    · have hb1 : b = 1 := by linarith
      subst a
      subst b
      simp only [zero_smul, one_smul, zero_add] at hxab
      exact False.elim (hx.2 (hxab.symm ▸ Set.mem_singleton _))
  let c : ℝ := a * R⁻¹ +
    b * (Schoenflies.Plane.supNorm v)⁻¹
  have hc : 0 ≤ c := by
    dsimp only [c]
    exact add_nonneg
      (mul_nonneg ha (inv_nonneg.mpr hRpos.le))
      (mul_nonneg hb (inv_nonneg.mpr hr.le))
  have hxCoeff : x = c • v := by
    rw [← hxab]
    simp only [squareRadialPoint]
    dsimp only [c]
    module
  rw [Schoenflies.mem_openSquare_zero_one, hxCoeff,
    Schoenflies.Plane.supNorm_smul, abs_of_nonneg hc]
  have hratio : Schoenflies.Plane.supNorm v / R < 1 :=
    (div_lt_one hRpos).2 hR
  have heq :
      c * Schoenflies.Plane.supNorm v =
        a * (Schoenflies.Plane.supNorm v / R) + b := by
    dsimp only [c]
    field_simp [ne_of_gt hRpos, ne_of_gt hr]
    <;> ring
  rw [heq]
  nlinarith

/-- A ray based at a point of a set cannot continue through an extreme point
and remain in the set.  Convexity is not required: this is exactly the
defining open-segment property of an extreme point. -/
theorem ray_parameter_le_one_of_extreme {K : Set E} {o p : E}
    (ho : o ∈ K) (hp : p ∈ extremePoints ℝ K) (hop : o ≠ p)
    {t : ℝ} (ht : 0 < t) (hmem : o + t • (p - o) ∈ K) :
    t ≤ 1 := by
  by_contra hnot
  have ht1 : 1 < t := lt_of_not_ge hnot
  let y : E := o + t • (p - o)
  have hpOpen : p ∈ openSegment ℝ o y := by
    refine ⟨1 - t⁻¹, t⁻¹, ?_, ?_, ?_, ?_⟩
    · have hinv : t⁻¹ < 1 := (inv_lt_one₀ ht).2 ht1
      linarith
    · positivity
    · ring
    · dsimp only [y]
      rw [smul_add, smul_smul]
      rw [inv_mul_cancel₀ (ne_of_gt ht)]
      module
  have hoEq : o = p := hp.2 ho hmem hpOpen
  exact hop hoEq

/-- Strict form of `ray_parameter_le_one_of_extreme`: every point strictly
beyond an extreme point on the ray from `o` lies outside the set. -/
theorem ray_beyond_extreme_not_mem {K : Set E} {o p : E}
    (ho : o ∈ K) (hp : p ∈ extremePoints ℝ K) (hop : o ≠ p)
    {t : ℝ} (ht : 1 < t) :
    o + t • (p - o) ∉ K := by
  intro hmem
  have := ray_parameter_le_one_of_extreme ho hp hop (t := t)
    (lt_trans zero_lt_one ht) hmem
  linarith

/-- Positive radial directions from an interior/base point to distinct
extreme points are distinct.  The proof uses only that the base point and
both extreme points belong to the same set. -/
theorem extreme_eq_of_positive_smul_sub_eq_smul_sub {K : Set E} {o p q : E}
    (ho : o ∈ K) (hp : p ∈ extremePoints ℝ K)
    (hq : q ∈ extremePoints ℝ K) (hop : o ≠ p) (hoq : o ≠ q)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (heq : t • (p - o) = s • (q - o)) :
    p = q := by
  rcases lt_trichotomy t s with hts | hts | hst
  · have hratio : 1 < s / t := (one_lt_div ht).2 hts
    have hpRay : p = o + (s / t) • (q - o) := by
      have hscaled : p - o = (s / t) • (q - o) := by
        calc
          p - o = t⁻¹ • (t • (p - o)) := by
            rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
          _ = t⁻¹ • (s • (q - o)) := by rw [heq]
          _ = (s / t) • (q - o) := by
            rw [smul_smul]
            congr 1
            field_simp
      rw [← hscaled]
      module
    exact False.elim
      ((ray_beyond_extreme_not_mem ho hq hoq hratio) (hpRay ▸ hp.1))
  · have hsub : p - o = q - o := by
      have heq' : t • (p - o) = t • (q - o) := by
        simpa only [hts] using heq
      have hcancel := congrArg (fun z : E => t⁻¹ • z) heq'
      simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
        using hcancel
    exact sub_left_injective hsub
  · have hratio : 1 < t / s := (one_lt_div hs).2 hst
    have hqRay : q = o + (t / s) • (p - o) := by
      have hscaled : q - o = (t / s) • (p - o) := by
        calc
          q - o = s⁻¹ • (s • (q - o)) := by
            rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul]
          _ = s⁻¹ • (t • (p - o)) := by rw [heq]
          _ = (t / s) • (p - o) := by
            rw [smul_smul]
            congr 1
            field_simp
      rw [← hscaled]
      module
    exact False.elim
      ((ray_beyond_extreme_not_mem ho hp hop hratio) (hqRay ▸ hq.1))

/-- The outward square-radial spoke based at an extreme point meets a
shrunk copy of the set only at that extreme point. -/
theorem outward_spoke_inter_shrink_image_eq_singleton
    {K : Set E} {o p : E}
    (ho : o ∈ K) (hp : p ∈ extremePoints ℝ K) (hop : o ≠ p)
    {R : ℝ} (hR : Schoenflies.Plane.supNorm (p - o) < R) :
    segment ℝ (shrinkFrom o R p) (squareRadialPoint (p - o)) ∩
        (shrinkFrom o R '' K) =
      {shrinkFrom o R p} := by
  have hv : p - o ≠ 0 := sub_ne_zero.mpr (Ne.symm hop)
  have hr : 0 < Schoenflies.Plane.supNorm (p - o) :=
    supNorm_pos_of_ne_zero hv
  have hRpos : 0 < R := lt_trans hr hR
  apply Set.Subset.antisymm
  · rintro x ⟨hxSeg, y, hyK, hyx⟩
    rcases hxSeg with ⟨a, b, ha, hb, hab, hx⟩
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      subst a
      subst b
      simp only [one_smul, zero_smul, add_zero] at hx
      exact hx ▸ Set.mem_singleton _
    · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      let t : ℝ :=
        R * (a * R⁻¹ +
          b * (Schoenflies.Plane.supNorm (p - o))⁻¹)
      have htEq :
          t = a + b * (R / Schoenflies.Plane.supNorm (p - o)) := by
        dsimp only [t]
        field_simp [ne_of_gt hRpos, ne_of_gt hr]
        <;> ring
      have hratio : 1 < R / Schoenflies.Plane.supNorm (p - o) :=
        (one_lt_div hr).2 hR
      have ht : 1 < t := by
        rw [htEq]
        nlinarith
      have hxCoeff :
          x = (a * R⁻¹ +
            b * (Schoenflies.Plane.supNorm (p - o))⁻¹) • (p - o) := by
        rw [← hx]
        simp only [shrinkFrom, squareRadialPoint]
        module
      have hySub : y - o = R • x := by
        calc
          y - o = R • (R⁻¹ • (y - o)) := by
            rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hRpos), one_smul]
          _ = R • x := by
            change R • shrinkFrom o R y = R • x
            rw [hyx]
      have hyRay : y = o + t • (p - o) := by
        rw [sub_eq_iff_eq_add] at hySub
        rw [hySub, hxCoeff]
        simp only [smul_smul]
        dsimp only [t]
        module
      exact False.elim
        ((ray_beyond_extreme_not_mem ho hp hop ht) (hyRay ▸ hyK))
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact ⟨left_mem_segment ℝ _ _, ⟨p, hp.1, rfl⟩⟩

/-- Outward radial spokes from two distinct extreme points are disjoint. -/
theorem disjoint_outward_spokes_of_extreme_ne
    {K : Set E} {o p q : E}
    (ho : o ∈ K) (hp : p ∈ extremePoints ℝ K)
    (hq : q ∈ extremePoints ℝ K) (hop : o ≠ p) (hoq : o ≠ q)
    (hpq : p ≠ q) {R : ℝ}
    (hRp : Schoenflies.Plane.supNorm (p - o) < R)
    (hRq : Schoenflies.Plane.supNorm (q - o) < R) :
    Disjoint
      (segment ℝ (shrinkFrom o R p) (squareRadialPoint (p - o)))
      (segment ℝ (shrinkFrom o R q) (squareRadialPoint (q - o))) := by
  have hvp : p - o ≠ 0 := sub_ne_zero.mpr (Ne.symm hop)
  have hvq : q - o ≠ 0 := sub_ne_zero.mpr (Ne.symm hoq)
  have hrp : 0 < Schoenflies.Plane.supNorm (p - o) :=
    supNorm_pos_of_ne_zero hvp
  have hrq : 0 < Schoenflies.Plane.supNorm (q - o) :=
    supNorm_pos_of_ne_zero hvq
  have hRpos : 0 < R := lt_trans hrp hRp
  rw [Set.disjoint_left]
  intro x hxp hxq
  rcases hxp with ⟨a, b, ha, hb, hab, hxp⟩
  rcases hxq with ⟨c, d, hc, hd, hcd, hxq⟩
  let tp : ℝ := a * R⁻¹ +
    b * (Schoenflies.Plane.supNorm (p - o))⁻¹
  let tq : ℝ := c * R⁻¹ +
    d * (Schoenflies.Plane.supNorm (q - o))⁻¹
  have htp : 0 < tp := by
    dsimp only [tp]
    rcases lt_or_eq_of_le ha with haPos | ha0
    · exact add_pos_of_pos_of_nonneg
        (mul_pos haPos (inv_pos.mpr hRpos))
        (mul_nonneg hb (inv_nonneg.mpr hrp.le))
    · have hd1 : b = 1 := by linarith
      subst b
      simp only [one_mul]
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg ha (inv_nonneg.mpr hRpos.le))
        (inv_pos.mpr hrp)
  have htq : 0 < tq := by
    dsimp only [tq]
    rcases lt_or_eq_of_le hc with hcPos | hc0
    · exact add_pos_of_pos_of_nonneg
        (mul_pos hcPos (inv_pos.mpr hRpos))
        (mul_nonneg hd (inv_nonneg.mpr hrq.le))
    · have hd1 : d = 1 := by linarith
      subst d
      simp only [one_mul]
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg hc (inv_nonneg.mpr hRpos.le))
        (inv_pos.mpr hrq)
  have hxp' : x = tp • (p - o) := by
    rw [← hxp]
    simp only [shrinkFrom, squareRadialPoint]
    dsimp only [tp]
    module
  have hxq' : x = tq • (q - o) := by
    rw [← hxq]
    simp only [shrinkFrom, squareRadialPoint]
    dsimp only [tq]
    module
  apply hpq
  apply extreme_eq_of_positive_smul_sub_eq_smul_sub
    ho hp hq hop hoq htp htq
  rw [← hxp', ← hxq']

/-- An extreme-point spoke is disjoint from the shrunken image of a subset
that does not contain its base point. -/
theorem disjoint_outwardSpoke_shrink_image_of_extreme_not_mem
    {K A : Set E} {o p : E}
    (ho : o ∈ K) (hp : p ∈ extremePoints ℝ K) (hop : o ≠ p)
    (hAK : A ⊆ K) (hpA : p ∉ A) {R : ℝ}
    (hRp : Schoenflies.Plane.supNorm (p - o) < R) :
    Disjoint (outwardSpoke o R p) (shrinkFrom o R '' A) := by
  have hRne : R ≠ 0 := ne_of_gt
    (lt_trans (supNorm_pos_of_ne_zero
      (sub_ne_zero.mpr (Ne.symm hop))) hRp)
  rw [Set.disjoint_left]
  rintro z hzSp ⟨y, hyA, hyz⟩
  have hzInter : z ∈
      segment ℝ (shrinkFrom o R p) (squareRadialPoint (p - o)) ∩
        (shrinkFrom o R '' K) := by
    exact ⟨hzSp, ⟨y, hAK hyA, hyz⟩⟩
  have hzBase : z = shrinkFrom o R p := by
    rw [outward_spoke_inter_shrink_image_eq_singleton ho hp hop hRp,
      Set.mem_singleton_iff] at hzInter
    exact hzInter
  have hyp : y = p :=
    shrinkFrom_injective o hRne (hyz.trans hzBase)
  apply hpA
  simpa only [hyp] using hyA

/-- Injective shrinking preserves disjointness. -/
theorem disjoint_image_shrinkFrom {A B : Set E} {o : E} {R : ℝ}
    (hR : R ≠ 0) (hAB : Disjoint A B) :
    Disjoint (shrinkFrom o R '' A) (shrinkFrom o R '' B) := by
  rw [Set.disjoint_left]
  rintro z ⟨x, hxA, hxz⟩ ⟨y, hyB, hyz⟩
  have hxy : x = y :=
    shrinkFrom_injective o hR (hxz.trans hyz.symm)
  exact Set.disjoint_left.mp hAB hxA (by simpa only [hxy] using hyB)

/-- Two disjoint source arcs with four distinct extreme endpoints remain
disjoint after shrinking and adjoining their outward spokes. -/
theorem disjoint_radialCrosscutSet_of_disjoint_arcs
    {K A B : Set E} {o p q r s : E} {R : ℝ}
    (ho : o ∈ K)
    (hp : p ∈ extremePoints ℝ K) (hq : q ∈ extremePoints ℝ K)
    (hr : r ∈ extremePoints ℝ K) (hs : s ∈ extremePoints ℝ K)
    (hop : o ≠ p) (hoq : o ≠ q) (hor : o ≠ r) (hos : o ≠ s)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hA : Schoenflies.IsArcBetween A p q)
    (hB : Schoenflies.IsArcBetween B r s)
    (hAK : A ⊆ K) (hBK : B ⊆ K) (hAB : Disjoint A B)
    (hRp : Schoenflies.Plane.supNorm (p - o) < R)
    (hRq : Schoenflies.Plane.supNorm (q - o) < R)
    (hRr : Schoenflies.Plane.supNorm (r - o) < R)
    (hRs : Schoenflies.Plane.supNorm (s - o) < R) :
    Disjoint (radialCrosscutSet A o R p q)
      (radialCrosscutSet B o R r s) := by
  let Sp : Set E := outwardSpoke o R p
  let Sq : Set E := outwardSpoke o R q
  let Sr : Set E := outwardSpoke o R r
  let Ss : Set E := outwardSpoke o R s
  let A' : Set E := shrinkFrom o R '' A
  let B' : Set E := shrinkFrom o R '' B
  have hpB : p ∉ B := fun hpB =>
    Set.disjoint_left.mp hAB hA.left_mem hpB
  have hqB : q ∉ B := fun hqB =>
    Set.disjoint_left.mp hAB hA.right_mem hqB
  have hrA : r ∉ A := fun hrA =>
    Set.disjoint_left.mp hAB hrA hB.left_mem
  have hsA : s ∉ A := fun hsA =>
    Set.disjoint_left.mp hAB hsA hB.right_mem
  have hSpSr : Disjoint Sp Sr :=
    disjoint_outward_spokes_of_extreme_ne
      ho hp hr hop hor hpr hRp hRr
  have hSpSs : Disjoint Sp Ss :=
    disjoint_outward_spokes_of_extreme_ne
      ho hp hs hop hos hps hRp hRs
  have hSqSr : Disjoint Sq Sr :=
    disjoint_outward_spokes_of_extreme_ne
      ho hq hr hoq hor hqr hRq hRr
  have hSqSs : Disjoint Sq Ss :=
    disjoint_outward_spokes_of_extreme_ne
      ho hq hs hoq hos hqs hRq hRs
  have hSpB : Disjoint Sp B' := by
    exact disjoint_outwardSpoke_shrink_image_of_extreme_not_mem
      ho hp hop hBK hpB hRp
  have hSqB : Disjoint Sq B' := by
    exact disjoint_outwardSpoke_shrink_image_of_extreme_not_mem
      ho hq hoq hBK hqB hRq
  have hASr : Disjoint A' Sr := by
    exact (disjoint_outwardSpoke_shrink_image_of_extreme_not_mem
      ho hr hor hAK hrA hRr).symm
  have hASs : Disjoint A' Ss := by
    exact (disjoint_outwardSpoke_shrink_image_of_extreme_not_mem
      ho hs hos hAK hsA hRs).symm
  have hRne : R ≠ 0 := ne_of_gt
    (lt_trans (supNorm_pos_of_ne_zero
      (sub_ne_zero.mpr (Ne.symm hop))) hRp)
  have hAB' : Disjoint A' B' :=
    disjoint_image_shrinkFrom hRne hAB
  have hCoreCore : Disjoint (Sp ∪ A') (Sr ∪ B') :=
    (hSpSr.union_right hSpB).union_left
      (hASr.union_right hAB')
  have hCoreSs : Disjoint (Sp ∪ A') Ss :=
    hSpSs.union_left hASs
  have hSqCore : Disjoint Sq (Sr ∪ B') :=
    hSqSr.union_right hSqB
  have hCoreRight : Disjoint (Sp ∪ A') ((Sr ∪ B') ∪ Ss) :=
    hCoreCore.union_right hCoreSs
  have hSqRight : Disjoint Sq ((Sr ∪ B') ∪ Ss) :=
    hSqCore.union_right hSqSs
  simpa only [radialCrosscutSet, Sp, Sq, Sr, Ss, A', B'] using
    hCoreRight.union_left hSqRight

theorem squareRadialPoint_ne_of_extreme_ne
    {K : Set E} {o p q : E}
    (ho : o ∈ K) (hp : p ∈ extremePoints ℝ K)
    (hq : q ∈ extremePoints ℝ K) (hop : o ≠ p) (hoq : o ≠ q)
    (hpq : p ≠ q) :
    squareRadialPoint (p - o) ≠ squareRadialPoint (q - o) := by
  intro heq
  apply hpq
  apply extreme_eq_of_positive_smul_sub_eq_smul_sub
    ho hp hq hop hoq
    (inv_pos.mpr (supNorm_pos_of_ne_zero
      (sub_ne_zero.mpr (Ne.symm hop))))
    (inv_pos.mpr (supNorm_pos_of_ne_zero
      (sub_ne_zero.mpr (Ne.symm hoq))))
  simpa only [squareRadialPoint] using heq

theorem shrinkFrom_ne_squareRadialPoint {o p : E} {R : ℝ}
    (hp : p - o ≠ 0)
    (hR : Schoenflies.Plane.supNorm (p - o) < R) :
    shrinkFrom o R p ≠ squareRadialPoint (p - o) := by
  intro heq
  have hs := shrinkFrom_mem_openSquare (o := o) (x := p) hR
  rw [Schoenflies.mem_openSquare_zero_one, heq] at hs
  have hb := squareRadialPoint_mem_modelCurve hp
  change Schoenflies.Plane.supNorm (squareRadialPoint (p - o)) = 1 at hb
  linarith

/-- The outer-spoke construction turns any polygonal source subarc between
two extreme points into a genuine crosscut of `modelCurve`.  The source arc
may touch the boundary of its own convex hull; all of it is strictly inside
the *outer* model square, which is the point of this construction. -/
theorem radialCrosscutSet_isCrosscut
    {K A : Set E} {o p q : E} {R : ℝ}
    (ho : o ∈ K) (hp : p ∈ extremePoints ℝ K)
    (hq : q ∈ extremePoints ℝ K) (hop : o ≠ p) (hoq : o ≠ q)
    (hpq : p ≠ q)
    (hA : Schoenflies.IsArcBetween A p q)
    (hApoly : Schoenflies.IsPolygonal A) (hAK : A ⊆ K)
    (hRp : Schoenflies.Plane.supNorm (p - o) < R)
    (hRq : Schoenflies.Plane.supNorm (q - o) < R)
    (hShrinkK : shrinkFrom o R '' K ⊆
      Schoenflies.Plane.openSquare 0 1) :
    Schoenflies.IsCrosscut Schoenflies.modelCurve
      (radialCrosscutSet A o R p q)
      (squareRadialPoint (p - o)) (squareRadialPoint (q - o)) := by
  let Sp : Set E := outwardSpoke o R p
  let Sq : Set E := outwardSpoke o R q
  let A' : Set E := shrinkFrom o R '' A
  have hvp : p - o ≠ 0 := sub_ne_zero.mpr (Ne.symm hop)
  have hvq : q - o ≠ 0 := sub_ne_zero.mpr (Ne.symm hoq)
  have hRpos : 0 < R :=
    lt_trans (supNorm_pos_of_ne_zero hvp) hRp
  have hSpArc : Schoenflies.IsArcBetween Sp
      (squareRadialPoint (p - o)) (shrinkFrom o R p) := by
    dsimp only [Sp, outwardSpoke]
    rw [segment_symm]
    exact Schoenflies.isArcBetween_segment
      (Ne.symm (shrinkFrom_ne_squareRadialPoint hvp hRp))
  have hSqArc : Schoenflies.IsArcBetween Sq
      (shrinkFrom o R q) (squareRadialPoint (q - o)) := by
    dsimp only [Sq, outwardSpoke]
    exact Schoenflies.isArcBetween_segment
      (shrinkFrom_ne_squareRadialPoint hvq hRq)
  have hA'Arc : Schoenflies.IsArcBetween A'
      (shrinkFrom o R p) (shrinkFrom o R q) := by
    dsimp only [A']
    exact IsArcBetween.image_shrinkFrom hA o (ne_of_gt hRpos)
  have hA'imageK : A' ⊆ shrinkFrom o R '' K := by
    rintro z ⟨x, hxA, rfl⟩
    exact ⟨x, hAK hxA, rfl⟩
  have hSpMeetA' : ∀ z ∈ Sp, z ∈ A' → z = shrinkFrom o R p := by
    intro z hzSp hzA
    have hzInter : z ∈
        segment ℝ (shrinkFrom o R p) (squareRadialPoint (p - o)) ∩
          (shrinkFrom o R '' K) := by
      exact ⟨hzSp, hA'imageK hzA⟩
    have hinter := outward_spoke_inter_shrink_image_eq_singleton
      ho hp hop hRp
    rw [hinter, Set.mem_singleton_iff] at hzInter
    exact hzInter
  have hFirstArc : Schoenflies.IsArcBetween (Sp ∪ A')
      (squareRadialPoint (p - o)) (shrinkFrom o R q) :=
    hSpArc.concatenate hA'Arc hSpMeetA'
  have hSpSq : Disjoint Sp Sq := by
    exact disjoint_outward_spokes_of_extreme_ne
      ho hp hq hop hoq hpq hRp hRq
  have hA'MeetSq : ∀ z ∈ A', z ∈ Sq → z = shrinkFrom o R q := by
    intro z hzA hzSq
    have hzInter : z ∈
        segment ℝ (shrinkFrom o R q) (squareRadialPoint (q - o)) ∩
          (shrinkFrom o R '' K) := by
      exact ⟨hzSq, hA'imageK hzA⟩
    have hinter := outward_spoke_inter_shrink_image_eq_singleton
      ho hq hoq hRq
    rw [hinter, Set.mem_singleton_iff] at hzInter
    exact hzInter
  have hFirstMeetSq : ∀ z ∈ Sp ∪ A', z ∈ Sq →
      z = shrinkFrom o R q := by
    intro z hz hzSq
    rcases hz with hzSp | hzA
    · exact False.elim (Set.disjoint_left.mp hSpSq hzSp hzSq)
    · exact hA'MeetSq z hzA hzSq
  have hFullArc : Schoenflies.IsArcBetween ((Sp ∪ A') ∪ Sq)
      (squareRadialPoint (p - o)) (squareRadialPoint (q - o)) :=
    hFirstArc.concatenate hSqArc hFirstMeetSq
  have hSpPoly : Schoenflies.IsPolygonal Sp := by
    exact Schoenflies.isPolygonal_segment _ _
  have hSqPoly : Schoenflies.IsPolygonal Sq := by
    exact Schoenflies.isPolygonal_segment _ _
  have hA'Poly : Schoenflies.IsPolygonal A' := by
    exact IsPolygonal.image_shrinkFrom hApoly o R
  have hFirstPoly : Schoenflies.IsPolygonal (Sp ∪ A') := by
    apply hSpPoly.union hA'Poly
    exact ⟨shrinkFrom o R p, hSpArc.right_mem, hA'Arc.left_mem⟩
  have hFullPoly : Schoenflies.IsPolygonal ((Sp ∪ A') ∪ Sq) := by
    apply hFirstPoly.union hSqPoly
    exact ⟨shrinkFrom o R q, Or.inr hA'Arc.right_mem, hSqArc.left_mem⟩
  have hSpOpen : Sp \ {squareRadialPoint (p - o)} ⊆
      Schoenflies.Plane.openSquare 0 1 := by
    simpa only [Sp, outwardSpoke, shrinkFrom] using
      (segment_shrink_squareRadialPoint_diff_subset_openSquare hvp hRp)
  have hSqOpen : Sq \ {squareRadialPoint (q - o)} ⊆
      Schoenflies.Plane.openSquare 0 1 := by
    simpa only [Sq, outwardSpoke, shrinkFrom] using
      (segment_shrink_squareRadialPoint_diff_subset_openSquare hvq hRq)
  refine {
    curve := Schoenflies.isJordanCurve_modelCurve
    arc := ?_
    polygonal := ?_
    left_mem := squareRadialPoint_mem_modelCurve hvp
    right_mem := squareRadialPoint_mem_modelCurve hvq
    sdiff_subset := ?_
  }
  · simpa only [radialCrosscutSet, Sp, Sq, A'] using hFullArc
  · simpa only [radialCrosscutSet, Sp, Sq, A'] using hFullPoly
  · intro z hz
    rw [inside_modelCurve_eq_openSquare]
    have hzneP : z ≠ squareRadialPoint (p - o) := by
      intro h
      exact hz.2 (Or.inl h)
    have hzneQ : z ≠ squareRadialPoint (q - o) := by
      intro h
      exact hz.2 (Or.inr h)
    have hzmem : z ∈ (Sp ∪ A') ∪ Sq := by
      simpa only [radialCrosscutSet, Sp, Sq, A'] using hz.1
    rcases hzmem with (hzSp | hzA) | hzSq
    · exact hSpOpen ⟨hzSp, by simpa only [Set.mem_singleton_iff]⟩
    · exact hShrinkK (hA'imageK hzA)
    · exact hSqOpen ⟨hzSq, by simpa only [Set.mem_singleton_iff]⟩

/-- Project specialization: every proper source arc between two hull-extreme
vertices extends by outward spokes to a crosscut of the model square. -/
theorem toPrePolygon_arc_radialCrosscut_isCrosscut {m : ℕ}
    (F : Polygon E (m + 3))
    (hInjective : Function.Injective F.vertices)
    (hEdges : ∀ i j : Fin (m + 3), i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j)
    (o : E)
    (ho : o ∈ interior (convexHull ℝ (Set.range F.vertices)))
    (a : ZMod (m + 3)) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ m + 2)
    (hp : (toPrePolygon F hInjective hEdges).vertex a ∈
      extremePoints ℝ (convexHull ℝ (Set.range F.vertices)))
    (hq : (toPrePolygon F hInjective hEdges).vertex (a + k) ∈
      extremePoints ℝ (convexHull ℝ (Set.range F.vertices))) :
    Schoenflies.IsCrosscut Schoenflies.modelCurve
      (radialCrosscutSet
        ((toPrePolygon F hInjective hEdges).arc a k)
        o (hullShrinkScale F o)
        ((toPrePolygon F hInjective hEdges).vertex a)
        ((toPrePolygon F hInjective hEdges).vertex (a + k)))
      (squareRadialPoint
        ((toPrePolygon F hInjective hEdges).vertex a - o))
      (squareRadialPoint
        ((toPrePolygon F hInjective hEdges).vertex (a + k) - o)) := by
  let K : Set E := convexHull ℝ (Set.range F.vertices)
  let P := toPrePolygon F hInjective hEdges
  have hoK : o ∈ K := interior_subset ho
  have hop : o ≠ P.vertex a := by
    intro hopEq
    exact Set.disjoint_left.mp (disjoint_interior_extremePoints K)
      ho (by simpa only [K, P, hopEq] using hp)
  have hoq : o ≠ P.vertex (a + k) := by
    intro hoqEq
    exact Set.disjoint_left.mp (disjoint_interior_extremePoints K)
      ho (by simpa only [K, P, hoqEq] using hq)
  have hkcast : (k : ZMod (m + 3)) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
    omega
  have hpq : P.vertex a ≠ P.vertex (a + k) := by
    intro h
    have hind := P.vertex_inj h
    apply hkcast
    have hadd : a + (k : ZMod (m + 3)) = a + 0 := by
      simpa using hind.symm
    exact add_left_cancel hadd
  have hArc : Schoenflies.IsArcBetween (P.arc a k)
      (P.vertex a) (P.vertex (a + k)) :=
    P.isArcBetween_arc a hk1 hk2
  have hPoly : Schoenflies.IsPolygonal (P.arc a k) :=
    P.isPolygonal_arc a hk1
  have hArcK : P.arc a k ⊆ K := by
    intro x hx
    apply boundary_subset_convexHull_range F
    rw [← toPrePolygon_carrier_eq_boundary F hInjective hEdges]
    exact P.arc_subset_carrier a k hx
  have hRp : Schoenflies.Plane.supNorm (P.vertex a - o) <
      hullShrinkScale F o := by
    have hOpen := shrinkFrom_convexHull_subset_openSquare F o hp.1
    rw [Schoenflies.mem_openSquare_zero_one] at hOpen
    change Schoenflies.Plane.supNorm
      ((hullShrinkScale F o)⁻¹ • (P.vertex a - o)) < 1 at hOpen
    rw [Schoenflies.Plane.supNorm_smul,
      abs_of_pos (inv_pos.mpr (hullShrinkScale_pos F o))] at hOpen
    exact (inv_mul_lt_one₀ (hullShrinkScale_pos F o)).mp hOpen
  have hRq : Schoenflies.Plane.supNorm (P.vertex (a + k) - o) <
      hullShrinkScale F o := by
    have hOpen := shrinkFrom_convexHull_subset_openSquare F o hq.1
    rw [Schoenflies.mem_openSquare_zero_one] at hOpen
    change Schoenflies.Plane.supNorm
      ((hullShrinkScale F o)⁻¹ •
        (P.vertex (a + (k : ZMod (m + 3))) - o)) < 1 at hOpen
    rw [Schoenflies.Plane.supNorm_smul,
      abs_of_pos (inv_pos.mpr (hullShrinkScale_pos F o))] at hOpen
    exact (inv_mul_lt_one₀ (hullShrinkScale_pos F o)).mp hOpen
  have hShrinkK : shrinkFrom o (hullShrinkScale F o) '' K ⊆
      Schoenflies.Plane.openSquare 0 1 := by
    rintro z ⟨x, hxK, rfl⟩
    exact shrinkFrom_convexHull_subset_openSquare F o hxK
  simpa only [P, K] using
    (radialCrosscutSet_isCrosscut hoK hp hq hop hoq hpq hArc hPoly hArcK
      hRp hRq hShrinkK)

#print axioms ray_parameter_le_one_of_extreme
#print axioms ray_beyond_extreme_not_mem
#print axioms extreme_eq_of_positive_smul_sub_eq_smul_sub
#print axioms outward_spoke_inter_shrink_image_eq_singleton
#print axioms disjoint_outward_spokes_of_extreme_ne

end MathLab.PolygonRearrangement.PolygonHullRadialSpokeScratch
