/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.FiniteCyclicAdjacencyRigidityScratch
import MathLab.Geometry.PolygonAlternatingCrosscutScratch
import MathLab.Geometry.ModelCurveRadialCutPairScratch
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# A determinant anchor for the hull radial orientation

Local adjacency identifies a source successor with one of the two neighbours
in the radial cyclic order.  This module isolates the smallest
orientation-sensitive datum needed to choose the forward neighbour: at one
index, the source edge turns positively, while the radial predecessor turns
positively *into* that index.  Alternation of the planar determinant makes
the reverse assignment impossible.

The geometric B91 proof can instantiate `v i` with `P i - o`.  Thus the
remaining geometric obligation is stated without smuggling in a hull-order
premise: produce one support-minimum extreme head at which those two strict
determinant inequalities hold.
-/

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonHullOrientationAnchorScratch

open Set
open FiniteCyclicAdjacencyRigidityScratch
open PolygonAlternatingCrosscutScratch
open ModelCurveRadialCutPairScratch
open PolygonHullRadialSpokeScratch

/-! ## Convex truncation domains -/

/-- Ambient homeomorphisms carry Jordan curves to Jordan curves. -/
theorem isJordanCurve_image_homeomorph {C : Set E}
    (hC : Schoenflies.IsJordanCurve C) (e : E ≃ₜ E) :
    Schoenflies.IsJordanCurve (e '' C) := by
  obtain ⟨f, hf, himage⟩ := hC
  refine ⟨fun t => e (f t), ?_, ?_⟩
  · refine ⟨e.continuous.continuousOn.comp hf.continuousOn
      (fun _ _ => Set.mem_univ _), ?_, ?_⟩
    · exact congrArg e hf.closes
    · intro s hs t ht hst
      exact hf.injOn hs ht (e.injective hst)
  · simpa only [Set.image_image] using
      congrArg (fun S : Set E => e '' S) himage

/-- The frontier of a compact convex planar set with nonempty interior is a
Jordan curve.  This is obtained from Mathlib's ambient gauge-rescaling
homeomorphism to the closed model square. -/
theorem isJordanCurve_frontier_of_convex_isCompact (K : Set E)
    (hConvex : Convex ℝ K) (hCompact : IsCompact K)
    (hInterior : (interior K).Nonempty) :
    Schoenflies.IsJordanCurve (frontier K) := by
  let S : Set E := Schoenflies.Plane.closedSquare 0 1
  have hSInterior : (interior S).Nonempty := by
    rw [show interior S = Schoenflies.Plane.openSquare 0 1 by
      exact Schoenflies.interior_closedSquare_zero_one]
    exact ⟨0, Schoenflies.Plane.mem_openSquare_self (by norm_num)⟩
  obtain ⟨e, -, -, hFrontier⟩ := exists_homeomorph_image_eq
    hConvex hInterior
      (NormedSpace.isVonNBounded_of_isBounded ℝ hCompact.isBounded)
    (Schoenflies.Plane.convex_closedSquare 0 1) hSInterior
      (NormedSpace.isVonNBounded_of_isBounded ℝ
        (Schoenflies.Plane.isBounded_closedSquare 0 1))
  have hImage : e '' frontier K = Schoenflies.modelCurve := by
    rw [hFrontier]
    exact Schoenflies.modelCurve_eq_frontier.symm
  have hJordanImage :
      Schoenflies.IsJordanCurve (e '' frontier K) := by
    rw [hImage]
    exact Schoenflies.isJordanCurve_modelCurve
  have hJordanBack :=
    isJordanCurve_image_homeomorph hJordanImage e.symm
  have hBack : e.symm '' (e '' frontier K) = frontier K := by
    exact e.symm_image_image (frontier K)
  rw [hBack] at hJordanBack
  exact hJordanBack

/-- For a compact convex planar set with nonempty interior, the bounded
component selected by `Schoenflies.inside` is exactly the ordinary convex
interior.  This statement is independent of any boundary orientation. -/
theorem inside_frontier_eq_interior_of_convex_isCompact (K : Set E)
    (hConvex : Convex ℝ K) (hCompact : IsCompact K)
    (hInterior : (interior K).Nonempty) :
    Schoenflies.inside (frontier K) = interior K := by
  have hClosed : IsClosed K := hCompact.isClosed
  have hFrontier : frontier K = K \ interior K := by
    rw [frontier, hClosed.closure_eq]
  have hFrontierSubset : frontier K ⊆ K := by
    rw [hFrontier]
    exact Set.sdiff_subset
  have hCompl : (frontier K)ᶜ = interior K ∪ Kᶜ := by
    rw [hFrontier, Set.sdiff_eq, Set.compl_inter, compl_compl]
    exact Set.union_comm _ _
  have hIntBounded : ∀ x ∈ interior K,
      Bornology.IsBounded (connectedComponentIn (frontier K)ᶜ x) := by
    intro x hx
    have hxCompl : x ∈ (frontier K)ᶜ := by
      rw [hCompl]
      exact Or.inl hx
    have hDisjoint : Disjoint (interior K) Kᶜ :=
      Set.disjoint_left.mpr fun z hzInt hzOut => hzOut (interior_subset hzInt)
    have hCover : connectedComponentIn (frontier K)ᶜ x ⊆
        interior K ∪ Kᶜ := by
      rw [← hCompl]
      exact connectedComponentIn_subset _ _
    rcases isPreconnected_connectedComponentIn.subset_or_subset
        isOpen_interior hClosed.isOpen_compl hDisjoint hCover with
      hSub | hSub
    · exact hCompact.isBounded.subset (hSub.trans interior_subset)
    · exact absurd (interior_subset hx)
        (hSub (mem_connectedComponentIn hxCompl))
  obtain ⟨a, haInt⟩ := hInterior
  have haK : a ∈ K := interior_subset haInt
  have hOutUnbounded : ∀ x : E, x ∉ K →
      ¬Bornology.IsBounded (connectedComponentIn (frontier K)ᶜ x) := by
    intro x hx hBounded
    obtain ⟨g, u, hgx, hSep⟩ :=
      geometric_hahn_banach_point_closed hConvex hClosed hx
    have hga : u < g a := hSep a haK
    have hgd : g (x - a) < 0 := by
      rw [map_sub]
      linarith
    have hdne : x - a ≠ 0 := by
      intro hzero
      rw [hzero, map_zero] at hgd
      exact lt_irrefl 0 hgd
    have hdnorm : 0 < ‖x - a‖ := norm_pos_iff.mpr hdne
    have hHalfConvex : Convex ℝ {y : E | g y < u} :=
      convex_halfSpace_lt ⟨map_add g, map_smul g⟩ u
    have hHalfSubset : {y : E | g y < u} ⊆ (frontier K)ᶜ := by
      intro y hy hyFrontier
      have hyK : y ∈ K := hFrontierSubset hyFrontier
      simp only [Set.mem_ofPred_eq] at hy
      exact absurd (hSep y hyK) (not_lt.mpr hy.le)
    have hxHalf : x ∈ {y : E | g y < u} := hgx
    have hHalfComponent : {y : E | g y < u} ⊆
        connectedComponentIn (frontier K)ᶜ x :=
      hHalfConvex.isPreconnected.subset_connectedComponentIn
        hxHalf hHalfSubset
    obtain ⟨B, hB⟩ := hBounded.exists_norm_le
    have hRay : ∀ s : ℝ, 0 ≤ s →
        x + s • (x - a) ∈ {y : E | g y < u} := by
      intro s hs
      have hMap : g (x + s • (x - a)) =
          g x + s * g (x - a) := by
        rw [map_add, map_smul, smul_eq_mul]
      simp only [Set.mem_ofPred_eq, hMap]
      have hNonpos : s * g (x - a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hs hgd.le
      linarith
    have hxNorm : ‖x‖ ≤ B := hB x (hHalfComponent hxHalf)
    let s : ℝ := (B + ‖x‖ + 1) / ‖x - a‖
    have hs : 0 ≤ s := by
      dsimp only [s]
      apply div_nonneg _ hdnorm.le
      linarith [norm_nonneg x]
    have hyNorm : ‖x + s • (x - a)‖ ≤ B :=
      hB _ (hHalfComponent (hRay s hs))
    have hSmulNorm : ‖s • (x - a)‖ = s * ‖x - a‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs]
    have hLow : s * ‖x - a‖ - ‖x‖ ≤ ‖x + s • (x - a)‖ := by
      have hTriangle := norm_sub_le (x + s • (x - a)) x
      rw [add_sub_cancel_left, hSmulNorm] at hTriangle
      linarith
    have hMul : s * ‖x - a‖ = B + ‖x‖ + 1 := by
      dsimp only [s]
      exact div_mul_cancel₀ _ (ne_of_gt hdnorm)
    rw [hMul] at hLow
    linarith
  ext x
  constructor
  · intro hxInside
    have hxData := (Schoenflies.mem_inside_iff).mp hxInside
    have hxCompl : x ∈ (frontier K)ᶜ := hxData.1
    rw [hCompl] at hxCompl
    rcases hxCompl with hxInt | hxOut
    · exact hxInt
    · exact False.elim (hOutUnbounded x hxOut hxData.2)
  · intro hxInt
    apply (Schoenflies.mem_inside_iff).mpr
    refine ⟨?_, hIntBounded x hxInt⟩
    intro hxFrontier
    rw [hFrontier] at hxFrontier
    exact hxFrontier.2 hxInt

/-! ## Antipodal circle-order bridge -/

@[simp] theorem circleVector_neg (z : Circle) :
    circleVector (-z) = -circleVector z := by
  change planeComplex.symm (↑(-z) : ℂ) = -planeComplex.symm (z : ℂ)
  rw [Circle.coe_neg, map_neg]

/-- The determinant of two unit-circle vectors is the sine of their
counterclockwise angular difference. -/
theorem det2_circleVector_eq_sin_angleDiff (z w : Circle) :
    PlanarArea.det2 (circleVector z) (circleVector w) =
      Real.sin (Circle.angleDiff z w) := by
  have hplaneComplex_det (u v : E) :
      PlanarArea.det2 u v =
        (star (planeComplex u) * planeComplex v).im := by
    dsimp only [planeComplex]
    rw [Complex.orthonormalBasisOneI_repr_symm_apply,
      Complex.orthonormalBasisOneI_repr_symm_apply]
    simp only [PlanarArea.det2, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, zero_add, neg_mul]
    ring
  have hconj_mul_angleDiff (a b : Circle) :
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
        rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
        norm_num
  rw [hplaneComplex_det]
  rw [show planeComplex (circleVector z) = (z : ℂ) by
      exact planeComplex.apply_symm_apply _,
    show planeComplex (circleVector w) = (w : ℂ) by
      exact planeComplex.apply_symm_apply _]
  change (star (z : ℂ) * (w : ℂ)).im = _
  rw [hconj_mul_angleDiff]
  simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im,
    Complex.sin_ofReal_im, Complex.sin_ofReal_re, zero_mul, zero_add,
    add_zero, mul_one]

/-- The counterclockwise angular distance from a circle point to its antipode
is exactly `π`. -/
theorem angleDiff_neg_self (z : Circle) :
    Circle.angleDiff z (-z) = Real.pi := by
  have hExpPi : Circle.exp Real.pi = (-1 : Circle) := by
    apply Subtype.ext
    simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.cos_pi,
      Complex.sin_pi, zero_mul, add_zero, Circle.coe_neg, Circle.coe_one]
  have hExp : Circle.exp (Circle.angleDiff z (-z)) =
      Circle.exp Real.pi := by
    rw [hExpPi]
    apply mul_right_cancel (b := z)
    simpa only [neg_mul, one_mul] using
      (Circle.exp_angleDiff_mul (x := z) (y := -z))
  exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by norm_num)
    ⟨Circle.angleDiff_nonneg _ _, Circle.angleDiff_lt_two_pi _ _⟩
    ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ hExp

/-- A positive determinant puts the second circle vector strictly within the
counterclockwise open semicircle based at the first. -/
theorem circleStrictlyBetween_self_neg_of_det2_pos {z w : Circle}
    (hdet : 0 < PlanarArea.det2 (circleVector z) (circleVector w)) :
    CircleStrictlyBetween z (-z) w := by
  have hzw : z ≠ w := by
    intro h
    subst w
    simp only [PlanarArea.det2] at hdet
    nlinarith
  have hAnglePos : 0 < Circle.angleDiff z w :=
    Circle.angleDiff_pos hzw
  have hSinPos : 0 < Real.sin (Circle.angleDiff z w) := by
    rwa [← det2_circleVector_eq_sin_angleDiff]
  have hAngleLtPi : Circle.angleDiff z w < Real.pi := by
    by_contra hnot
    have hPiLe : Real.pi ≤ Circle.angleDiff z w := le_of_not_gt hnot
    have hLtTwoPi := Circle.angleDiff_lt_two_pi z w
    have hSubNonpos : Circle.angleDiff z w - 2 * Real.pi ≤ 0 := by
      linarith
    have hNegPiLe :
        -Real.pi ≤ Circle.angleDiff z w - 2 * Real.pi := by
      linarith [Real.pi_pos]
    have hSinNonpos : Real.sin (Circle.angleDiff z w) ≤ 0 := by
      rw [← Real.sin_periodic.sub_eq]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le hSubNonpos hNegPiLe
    exact (not_lt_of_ge hSinNonpos) hSinPos
  exact ⟨hAnglePos, by simpa only [angleDiff_neg_self] using hAngleLtPi⟩

/-- If two endpoint pairs are antipodal, one positive determinant gives both
strict circle-betweenness statements required by the alternating-crosscut
consumer. -/
theorem antipodal_circleStrictlyBetween_of_det2_pos
    {z₁ z₂ w₁ w₂ : Circle}
    (hz₂ : z₂ = -z₁) (hw₂ : w₂ = -w₁)
    (hdet : 0 < PlanarArea.det2 (circleVector z₁) (circleVector w₁)) :
    CircleStrictlyBetween z₁ z₂ w₁ ∧
      CircleStrictlyBetween z₂ z₁ w₂ := by
  subst z₂
  subst w₂
  refine ⟨circleStrictlyBetween_self_neg_of_det2_pos hdet, ?_⟩
  have hdetNeg :
      0 < PlanarArea.det2 (circleVector (-z₁)) (circleVector (-w₁)) := by
    rw [circleVector_neg, circleVector_neg]
    convert hdet using 1
    simp only [PlanarArea.det2, PiLp.neg_apply]
    ring
  simpa only [neg_neg] using
    (circleStrictlyBetween_self_neg_of_det2_pos hdetNeg)

/-- Seen from an interior point of an open segment, its two endpoints have
antipodal unit-circle directions.  The explicit nonzero arguments are the
proofs required by `vectorDirection`; in applications they follow from the
strict segment membership and distinct endpoints. -/
theorem vectorDirection_sub_eq_neg_of_mem_openSegment
    {A C o : E} (ho : o ∈ openSegment ℝ A C)
    (hCo : C - o ≠ 0) (hAo : A - o ≠ 0) :
    vectorDirection (C - o) hCo =
      -vectorDirection (A - o) hAo := by
  obtain ⟨a, b, ha, hb, hab, hoeq⟩ := ho
  have hCoEq : C - o = a • (C - A) := by
    have ha' : a = 1 - b := by linarith
    rw [← hoeq, ha']
    module
  have hAoEq : A - o = b • (A - C) := by
    have hb' : b = 1 - a := by linarith
    rw [← hoeq, hb']
    module
  have hNormC :
      NormedSpace.normalize (C - o) =
        NormedSpace.normalize (C - A) := by
    rw [hCoEq, NormedSpace.normalize_smul_of_pos ha]
  have hNormA :
      NormedSpace.normalize (A - o) =
        -NormedSpace.normalize (C - A) := by
    rw [hAoEq, NormedSpace.normalize_smul_of_pos hb]
    have hsub : A - C = -(C - A) := by module
    rw [hsub, NormedSpace.normalize_neg]
  apply Subtype.ext
  change planeComplex (NormedSpace.normalize (C - o)) =
    -planeComplex (NormedSpace.normalize (A - o))
  rw [hNormC, hNormA, map_neg, neg_neg]

/-! A trap-2 witness for the open-segment direction bridge. -/

example :
    let A : E := !₂[(-1 : ℝ), 0]
    let C : E := !₂[(1 : ℝ), 0]
    let o : E := AffineMap.lineMap A C (1 / 2 : ℝ)
    o ∈ openSegment ℝ A C ∧ C - o ≠ 0 ∧ A - o ≠ 0 := by
  dsimp
  refine ⟨lineMap_mem_openSegment ℝ _ _ (by norm_num), ?_, ?_⟩ <;>
    intro h <;> have h0 := congrArg (fun v : E => v 0) h <;>
    norm_num [AffineMap.lineMap_apply_module] at h0

/-- At a single index, positive source turn and positive radial incoming turn
rule out assigning the source successor to the radial predecessor. -/
theorem conjugateFinRotate_forward_at_of_det_anchor {m : ℕ}
    (v : Fin m → E) (enum : Fin m ≃ Fin m) (i : Fin m)
    (hAdjacentAt :
      finRotate m i = conjugateFinRotate enum i ∨
        finRotate m i = (conjugateFinRotate enum).symm i)
    (hSourceTurn :
      0 < PlanarArea.det2 (v i) (v (finRotate m i)))
    (hRadialIncomingTurn :
      0 < PlanarArea.det2
        (v ((conjugateFinRotate enum).symm i)) (v i)) :
    finRotate m i = conjugateFinRotate enum i := by
  rcases hAdjacentAt with hForward | hReverse
  · exact hForward
  · exfalso
    have hSkew :
        PlanarArea.det2 (v i)
            (v ((conjugateFinRotate enum).symm i)) =
          -PlanarArea.det2
            (v ((conjugateFinRotate enum).symm i)) (v i) := by
      simp only [PlanarArea.det2]
      ring
    rw [hReverse, hSkew] at hSourceTurn
    linarith

/-- One determinant anchor upgrades local adjacency everywhere to the forward
conjugated cyclic order. -/
theorem conjugateFinRotate_forward_of_det_anchor {m : ℕ}
    (hm : 3 ≤ m) (v : Fin m → E) (enum : Fin m ≃ Fin m)
    (hAdjacent : ∀ i : Fin m,
      finRotate m i = conjugateFinRotate enum i ∨
        finRotate m i = (conjugateFinRotate enum).symm i)
    (hDetAnchor : ∃ i : Fin m,
      0 < PlanarArea.det2 (v i) (v (finRotate m i)) ∧
        0 < PlanarArea.det2
          (v ((conjugateFinRotate enum).symm i)) (v i)) :
    ∀ i : Fin m, finRotate m i = conjugateFinRotate enum i := by
  obtain ⟨i, hSourceTurn, hRadialIncomingTurn⟩ := hDetAnchor
  apply conjugateFinRotate_forward_of_anchor hm enum hAdjacent
  exact ⟨i, conjugateFinRotate_forward_at_of_det_anchor
    v enum i (hAdjacent i) hSourceTurn hRadialIncomingTurn⟩

/-- Convenient global-sign interface: forward positivity in the radial order,
together with one positive source edge, supplies the determinant anchor. -/
theorem conjugateFinRotate_forward_of_positive_det {m : ℕ}
    (hm : 3 ≤ m) (v : Fin m → E) (enum : Fin m ≃ Fin m)
    (hAdjacent : ∀ i : Fin m,
      finRotate m i = conjugateFinRotate enum i ∨
        finRotate m i = (conjugateFinRotate enum).symm i)
    (hRadialForward : ∀ i : Fin m,
      0 < PlanarArea.det2 (v i)
        (v (conjugateFinRotate enum i)))
    (hSourcePositive : ∃ i : Fin m,
      0 < PlanarArea.det2 (v i) (v (finRotate m i))) :
    ∀ i : Fin m, finRotate m i = conjugateFinRotate enum i := by
  obtain ⟨i, hSourceTurn⟩ := hSourcePositive
  apply conjugateFinRotate_forward_of_det_anchor hm v enum hAdjacent
  refine ⟨i, hSourceTurn, ?_⟩
  simpa only [Equiv.apply_symm_apply] using
    hRadialForward ((conjugateFinRotate enum).symm i)

/-! ## Unoriented alternating-crosscut interface -/

/-- A reverse local assignment is impossible if it would make two disjoint
source arcs alternate on the boundary of a truncation domain.

This is the exact topological consumer for the support-line route.  The first
source arc is presented as a crosscut `P`; `A₁,A₂` are the two boundary arcs
it cuts out.  The geometric provider need only prove that the reverse cyclic
assignment puts the endpoints of the disjoint second source arc `Q` in the
two opposite open boundary arcs. -/
theorem conjugateFinRotate_forward_at_of_reverse_alternating_crosscuts
    {m : ℕ} (enum : Fin m ≃ Fin m) (i : Fin m)
    {C P A₁ A₂ Q : Set E} {p q w₁ w₂ : E}
    (hAdjacentAt :
      finRotate m i = conjugateFinRotate enum i ∨
        finRotate m i = (conjugateFinRotate enum).symm i)
    (hP : Schoenflies.IsCrosscut C P p q)
    (hCut : Schoenflies.IsCutPair C p q A₁ A₂)
    (hQ : Schoenflies.IsArcBetween Q w₁ w₂)
    (hQInside : Q \ {w₁, w₂} ⊆ Schoenflies.inside C)
    (hDisjoint : Disjoint P Q)
    (hReverseAlternates :
      finRotate m i = (conjugateFinRotate enum).symm i →
        w₁ ∈ A₁ ∧ w₁ ∉ A₂ ∧ w₂ ∈ A₂ ∧ w₂ ∉ A₁) :
    finRotate m i = conjugateFinRotate enum i := by
  rcases hAdjacentAt with hForward | hReverse
  · exact hForward
  · exfalso
    obtain ⟨hw₁A₁, hw₁A₂, hw₂A₂, hw₂A₁⟩ :=
      hReverseAlternates hReverse
    have hInter : (Q ∩ P).Nonempty :=
      hP.arc_inter_nonempty_of_alternating hCut hQ hQInside
        hw₁A₁ hw₁A₂ hw₂A₂ hw₂A₁
    obtain ⟨x, hxQ, hxP⟩ := hInter
    exact Set.disjoint_left.mp hDisjoint hxP hxQ

/-- One alternating-crosscut anchor upgrades local adjacency everywhere to the
forward conjugated radial order.  Constructing such an anchor is genuinely
orientation-sensitive: two adjacent truncated source arcs do not alternate
in either global orientation. -/
theorem conjugateFinRotate_forward_of_reverse_alternating_crosscuts
    {m : ℕ} (hm : 3 ≤ m) (enum : Fin m ≃ Fin m)
    (hAdjacent : ∀ i : Fin m,
      finRotate m i = conjugateFinRotate enum i ∨
        finRotate m i = (conjugateFinRotate enum).symm i)
    (i : Fin m)
    {C P A₁ A₂ Q : Set E} {p q w₁ w₂ : E}
    (hP : Schoenflies.IsCrosscut C P p q)
    (hCut : Schoenflies.IsCutPair C p q A₁ A₂)
    (hQ : Schoenflies.IsArcBetween Q w₁ w₂)
    (hQInside : Q \ {w₁, w₂} ⊆ Schoenflies.inside C)
    (hDisjoint : Disjoint P Q)
    (hReverseAlternates :
      finRotate m i = (conjugateFinRotate enum).symm i →
        w₁ ∈ A₁ ∧ w₁ ∉ A₂ ∧ w₂ ∈ A₂ ∧ w₂ ∉ A₁) :
    ∀ j : Fin m, finRotate m j = conjugateFinRotate enum j := by
  apply conjugateFinRotate_forward_of_anchor hm enum hAdjacent
  refine ⟨i, ?_⟩
  exact conjugateFinRotate_forward_at_of_reverse_alternating_crosscuts
    enum i (hAdjacent i) hP hCut hQ hQInside hDisjoint hReverseAlternates

/-- Circle-order specialization of the alternating-crosscut anchor.  The
geometric provider only has to put the first endpoint of `Q` strictly on the
counterclockwise model arc from `z₁` to `z₂`, and its second endpoint strictly
on the complementary arc, under the reverse local assignment. -/
theorem conjugateFinRotate_forward_at_of_reverse_circle_alternating_crosscuts
    {m : ℕ} (enum : Fin m ≃ Fin m) (i : Fin m)
    {z₁ z₂ w₁ w₂ : Circle} {P Q : Set E}
    (hAdjacentAt :
      finRotate m i = conjugateFinRotate enum i ∨
        finRotate m i = (conjugateFinRotate enum).symm i)
    (hz₁z₂ : z₁ ≠ z₂)
    (hP : Schoenflies.IsCrosscut Schoenflies.modelCurve P
      (circleToModel z₁) (circleToModel z₂))
    (hQ : Schoenflies.IsCrosscut Schoenflies.modelCurve Q
      (circleToModel w₁) (circleToModel w₂))
    (hDisjoint : Disjoint P Q)
    (hReverseAlternates :
      finRotate m i = (conjugateFinRotate enum).symm i →
        CircleStrictlyBetween z₁ z₂ w₁ ∧
          CircleStrictlyBetween z₂ z₁ w₂) :
    finRotate m i = conjugateFinRotate enum i := by
  let A₁ : Set E := modelArc z₁ z₂
  let A₂ : Set E := modelArc z₂ z₁
  have hCut : Schoenflies.IsCutPair Schoenflies.modelCurve
      (circleToModel z₁) (circleToModel z₂) A₁ A₂ := by
    simpa only [A₁, A₂] using isCutPair_modelArc hz₁z₂
  apply conjugateFinRotate_forward_at_of_reverse_alternating_crosscuts
    enum i hAdjacentAt hP hCut hQ.arc hQ.sdiff_subset hDisjoint
  intro hReverse
  obtain ⟨hw₁Between, hw₂Between⟩ := hReverseAlternates hReverse
  have hw₁ := circleToModel_mem_diff_modelArc_of_strictlyBetween
    hz₁z₂ hw₁Between
  have hw₂ := circleToModel_mem_diff_modelArc_of_strictlyBetween
    hz₁z₂.symm hw₂Between
  exact ⟨hw₁.1, hw₁.2, hw₂.1, hw₂.2⟩

/-- Radial-spoke specialization for two disjoint polygonal arcs in one convex
domain.  All topology, endpoint-distinctness bookkeeping, and construction of
the two outer model-square crosscuts are discharged here.  The sole remaining
order input is the pair of strict circle-betweenness facts produced by the
four-extreme-point order in the geometric application.

The incoming arc is deliberately oriented from `xPrev` to `qPrev` (the
reverse of its source traversal), while the outgoing arc is oriented from
`xNext` to `qNext`.  Thus the alternating order
`xPrev, xNext, qPrev, qNext` has exactly the form consumed below. -/
theorem conjugateFinRotate_forward_at_of_reverse_radialArc_alternation
    {m : ℕ} (enum : Fin m ≃ Fin m) (i : Fin m)
    {K Qin Qout : Set E}
    {o xPrev qPrev xNext qNext : E} {R : ℝ}
    (hAdjacentAt :
      finRotate m i = conjugateFinRotate enum i ∨
        finRotate m i = (conjugateFinRotate enum).symm i)
    (ho : o ∈ interior K)
    (hxPrevExtreme : xPrev ∈ extremePoints ℝ K)
    (hqPrevExtreme : qPrev ∈ extremePoints ℝ K)
    (hxNextExtreme : xNext ∈ extremePoints ℝ K)
    (hqNextExtreme : qNext ∈ extremePoints ℝ K)
    (hQin : Schoenflies.IsArcBetween Qin xPrev qPrev)
    (hQout : Schoenflies.IsArcBetween Qout xNext qNext)
    (hQinPoly : Schoenflies.IsPolygonal Qin)
    (hQoutPoly : Schoenflies.IsPolygonal Qout)
    (hQinK : Qin ⊆ K) (hQoutK : Qout ⊆ K)
    (hArcsDisjoint : Disjoint Qin Qout)
    (hRxPrev : Schoenflies.Plane.supNorm (xPrev - o) < R)
    (hRqPrev : Schoenflies.Plane.supNorm (qPrev - o) < R)
    (hRxNext : Schoenflies.Plane.supNorm (xNext - o) < R)
    (hRqNext : Schoenflies.Plane.supNorm (qNext - o) < R)
    (hShrinkK : shrinkFrom o R '' K ⊆
      Schoenflies.Plane.openSquare 0 1)
    (hReverseAlternates :
      finRotate m i = (conjugateFinRotate enum).symm i →
        CircleStrictlyBetween
            (vectorDirection (xPrev - o) (by
              exact sub_ne_zero.mpr (Ne.symm (by
                intro hox
                exact Set.disjoint_left.mp
                  (disjoint_interior_extremePoints K) ho
                  (hox ▸ hxPrevExtreme)))))
            (vectorDirection (qPrev - o) (by
              exact sub_ne_zero.mpr (Ne.symm (by
                intro hoq
                exact Set.disjoint_left.mp
                  (disjoint_interior_extremePoints K) ho
                  (hoq ▸ hqPrevExtreme)))))
            (vectorDirection (xNext - o) (by
              exact sub_ne_zero.mpr (Ne.symm (by
                intro hox
                exact Set.disjoint_left.mp
                  (disjoint_interior_extremePoints K) ho
                  (hox ▸ hxNextExtreme))))) ∧
          CircleStrictlyBetween
            (vectorDirection (qPrev - o) (by
              exact sub_ne_zero.mpr (Ne.symm (by
                intro hoq
                exact Set.disjoint_left.mp
                  (disjoint_interior_extremePoints K) ho
                  (hoq ▸ hqPrevExtreme)))))
            (vectorDirection (xPrev - o) (by
              exact sub_ne_zero.mpr (Ne.symm (by
                intro hox
                exact Set.disjoint_left.mp
                  (disjoint_interior_extremePoints K) ho
                  (hox ▸ hxPrevExtreme)))))
            (vectorDirection (qNext - o) (by
              exact sub_ne_zero.mpr (Ne.symm (by
                intro hoq
                exact Set.disjoint_left.mp
                  (disjoint_interior_extremePoints K) ho
                  (hoq ▸ hqNextExtreme)))))) :
    finRotate m i = conjugateFinRotate enum i := by
  have hoK : o ∈ K := interior_subset ho
  have hoxPrev : o ≠ xPrev := by
    intro hox
    exact Set.disjoint_left.mp (disjoint_interior_extremePoints K)
      ho (hox ▸ hxPrevExtreme)
  have hoqPrev : o ≠ qPrev := by
    intro hoq
    exact Set.disjoint_left.mp (disjoint_interior_extremePoints K)
      ho (hoq ▸ hqPrevExtreme)
  have hoxNext : o ≠ xNext := by
    intro hox
    exact Set.disjoint_left.mp (disjoint_interior_extremePoints K)
      ho (hox ▸ hxNextExtreme)
  have hoqNext : o ≠ qNext := by
    intro hoq
    exact Set.disjoint_left.mp (disjoint_interior_extremePoints K)
      ho (hoq ▸ hqNextExtreme)
  have hvxPrev : xPrev - o ≠ 0 :=
    sub_ne_zero.mpr hoxPrev.symm
  have hvqPrev : qPrev - o ≠ 0 :=
    sub_ne_zero.mpr hoqPrev.symm
  have hvxNext : xNext - o ≠ 0 :=
    sub_ne_zero.mpr hoxNext.symm
  have hvqNext : qNext - o ≠ 0 :=
    sub_ne_zero.mpr hoqNext.symm
  have hxPrev_xNext : xPrev ≠ xNext := by
    intro h
    exact Set.disjoint_left.mp hArcsDisjoint hQin.left_mem
      (h ▸ hQout.left_mem)
  have hxPrev_qNext : xPrev ≠ qNext := by
    intro h
    exact Set.disjoint_left.mp hArcsDisjoint hQin.left_mem
      (h ▸ hQout.right_mem)
  have hqPrev_xNext : qPrev ≠ xNext := by
    intro h
    exact Set.disjoint_left.mp hArcsDisjoint hQin.right_mem
      (h ▸ hQout.left_mem)
  have hqPrev_qNext : qPrev ≠ qNext := by
    intro h
    exact Set.disjoint_left.mp hArcsDisjoint hQin.right_mem
      (h ▸ hQout.right_mem)
  let Pin : Set E := radialCrosscutSet Qin o R xPrev qPrev
  let Pout : Set E := radialCrosscutSet Qout o R xNext qNext
  have hPin : Schoenflies.IsCrosscut Schoenflies.modelCurve Pin
      (circleToModel (vectorDirection (xPrev - o) hvxPrev))
      (circleToModel (vectorDirection (qPrev - o) hvqPrev)) := by
    simpa only [Pin, circleToModel_vectorDirection] using
      (radialCrosscutSet_isCrosscut hoK hxPrevExtreme hqPrevExtreme
        hoxPrev hoqPrev hQin.ne hQin hQinPoly hQinK
        hRxPrev hRqPrev hShrinkK)
  have hPout : Schoenflies.IsCrosscut Schoenflies.modelCurve Pout
      (circleToModel (vectorDirection (xNext - o) hvxNext))
      (circleToModel (vectorDirection (qNext - o) hvqNext)) := by
    simpa only [Pout, circleToModel_vectorDirection] using
      (radialCrosscutSet_isCrosscut hoK hxNextExtreme hqNextExtreme
        hoxNext hoqNext hQout.ne hQout hQoutPoly hQoutK
        hRxNext hRqNext hShrinkK)
  have hPinPout : Disjoint Pin Pout := by
    dsimp only [Pin, Pout]
    exact disjoint_radialCrosscutSet_of_disjoint_arcs
      hoK hxPrevExtreme hqPrevExtreme hxNextExtreme hqNextExtreme
      hoxPrev hoqPrev hoxNext hoqNext
      hxPrev_xNext hxPrev_qNext hqPrev_xNext hqPrev_qNext
      hQin hQout hQinK hQoutK hArcsDisjoint
      hRxPrev hRqPrev hRxNext hRqNext
  have hz₁z₂ :
      vectorDirection (xPrev - o) hvxPrev ≠
        vectorDirection (qPrev - o) hvqPrev := by
    intro hdir
    have hmodel := congrArg circleToModel hdir
    rw [circleToModel_vectorDirection, circleToModel_vectorDirection]
      at hmodel
    exact (squareRadialPoint_ne_of_extreme_ne
      hoK hxPrevExtreme hqPrevExtreme hoxPrev hoqPrev hQin.ne) hmodel
  apply conjugateFinRotate_forward_at_of_reverse_circle_alternating_crosscuts
    enum i hAdjacentAt hz₁z₂ hPin hPout hPinPout
  simpa only using hReverseAlternates

/-! ## Oriented crosscut-side propagation -/

/-- A preconnected region which avoids a crosscut and meets one labelled side
of it lies wholly in that side.  Consequently, every set contained in the
closure of the region misses the open part `A₂ \ A₁` of the opposite boundary
arc.

This is the topology-only content of the C4 "no source region on the right"
step.  Its orientation-sensitive input is exactly `hUSide`: a local-left or
winding argument must identify which of the two otherwise symmetric crosscut
sides contains the source interior. -/
theorem disjoint_oppositeArc_of_preconnected_crosscut_side
    {C P A₁ A₂ U F : Set E} {p q : E}
    (hP : Schoenflies.IsCrosscut C P p q)
    (hCut : Schoenflies.IsCutPair C p q A₁ A₂)
    (hUPreconnected : IsPreconnected U)
    (hUSubset : U ⊆ Schoenflies.inside C \ P)
    (hUSide : (U ∩ Schoenflies.inside (A₁ ∪ P)).Nonempty)
    (hFClosure : F ⊆ closure U) :
    Disjoint F (A₂ \ A₁) := by
  obtain ⟨z, hzU, hzSide⟩ := hUSide
  have hUComponent :
      U ⊆ connectedComponentIn (Schoenflies.inside C \ P) z :=
    hUPreconnected.subset_connectedComponentIn hzU hUSubset
  have hSideComponent :
      connectedComponentIn (Schoenflies.inside C \ P) z =
        Schoenflies.inside (A₁ ∪ P) :=
    hP.side_isComponent
      (fun _ hJordan => Schoenflies.jordan_curve_theorem hJordan)
      hCut z hzSide
  have hUSideSubset : U ⊆ Schoenflies.inside (A₁ ∪ P) := by
    rw [hSideComponent] at hUComponent
    exact hUComponent
  have hFSideClosure :
      F ⊆ closure (Schoenflies.inside (A₁ ∪ P)) :=
    hFClosure.trans (closure_mono hUSideSubset)
  rw [Set.disjoint_left]
  intro x hxF hxOpposite
  have hxCurve : x ∈ C := hCut.snd_subset hxOpposite.1
  have hxOwnArc : x ∈ A₁ := by
    have hxInter :
        x ∈ closure (Schoenflies.inside (A₁ ∪ P)) ∩ C :=
      ⟨hFSideClosure hxF, hxCurve⟩
    rw [hP.closure_side_inter
      (fun _ hJordan => Schoenflies.jordan_curve_theorem hJordan) hCut]
      at hxInter
    exact hxInter
  exact hxOpposite.2 hxOwnArc

/-- The oriented crosscut-side consequence selects the forward local radial
neighbour as soon as the reverse assignment would place a source point on the
forbidden open boundary arc.  Compared with the unoriented alternation
interface above, `hUSide` is the indispensable signed input. -/
theorem conjugateFinRotate_forward_at_of_oriented_crosscut_side
    {m : ℕ} (enum : Fin m ≃ Fin m) (i : Fin m)
    {C P A₁ A₂ U F : Set E} {p q : E}
    (hAdjacentAt :
      finRotate m i = conjugateFinRotate enum i ∨
        finRotate m i = (conjugateFinRotate enum).symm i)
    (hP : Schoenflies.IsCrosscut C P p q)
    (hCut : Schoenflies.IsCutPair C p q A₁ A₂)
    (hUPreconnected : IsPreconnected U)
    (hUSubset : U ⊆ Schoenflies.inside C \ P)
    (hUSide : (U ∩ Schoenflies.inside (A₁ ∪ P)).Nonempty)
    (hFClosure : F ⊆ closure U)
    (hReverseHitsOpposite :
      finRotate m i = (conjugateFinRotate enum).symm i →
        (F ∩ (A₂ \ A₁)).Nonempty) :
    finRotate m i = conjugateFinRotate enum i := by
  rcases hAdjacentAt with hForward | hReverse
  · exact hForward
  · exfalso
    obtain ⟨x, hxF, hxOpposite⟩ := hReverseHitsOpposite hReverse
    exact Set.disjoint_left.mp
      (disjoint_oppositeArc_of_preconnected_crosscut_side
        hP hCut hUPreconnected hUSubset hUSide hFClosure)
      hxF hxOpposite

/-- The crosscut-side hypotheses are nonvacuous for either labelled side of
every genuine crosscut: take that side itself as `U` and its closure as `F`.
This witness does not assert the orientation-sensitive geometric provider
needed by the hull-order application. -/
example {C P A₁ A₂ : Set E} {p q : E}
    (hP : Schoenflies.IsCrosscut C P p q)
    (hCut : Schoenflies.IsCutPair C p q A₁ A₂) :
    ∃ U F : Set E,
      IsPreconnected U ∧
      U ⊆ Schoenflies.inside C \ P ∧
      (U ∩ Schoenflies.inside (A₁ ∪ P)).Nonempty ∧
      F ⊆ closure U := by
  let U : Set E := Schoenflies.inside (A₁ ∪ P)
  let F : Set E := closure U
  have hJordan : ∀ S : Set E,
      Schoenflies.IsJordanCurve S → Schoenflies.IsSeparating S :=
    fun _ h => Schoenflies.jordan_curve_theorem h
  have hUNonempty : U.Nonempty := by
    simpa only [U] using hP.side_nonempty hJordan hCut
  refine ⟨U, F, ?_, ?_, ?_, Set.Subset.rfl⟩
  · exact (hP.isConnected_side hJordan hCut).isPreconnected
  · simpa only [U] using hP.side_subset hJordan hCut
  · obtain ⟨z, hz⟩ := hUNonempty
    exact ⟨z, hz, by simpa only [U] using hz⟩

/-! ## Trap-2 witness -/

/-- The determinant-anchor hypotheses are simultaneously inhabited by three
counterclockwise rays and the identity enumeration. -/
example :
    ∃ (v : Fin 3 → E) (enum : Fin 3 ≃ Fin 3),
      (∀ i : Fin 3,
        finRotate 3 i = conjugateFinRotate enum i ∨
          finRotate 3 i = (conjugateFinRotate enum).symm i) ∧
      ∃ i : Fin 3,
        0 < PlanarArea.det2 (v i) (v (finRotate 3 i)) ∧
          0 < PlanarArea.det2
            (v ((conjugateFinRotate enum).symm i)) (v i) := by
  let v : Fin 3 → E :=
    ![!₂[(1 : ℝ), 0], !₂[0, 1], !₂[-1, -1]]
  refine ⟨v, Equiv.refl (Fin 3), ?_, ?_⟩
  · intro i
    left
    rfl
  · refine ⟨0, ?_, ?_⟩
    · norm_num [v, finRotate_apply, PlanarArea.det2]
    · change 0 < PlanarArea.det2 (v (-1 : Fin 3)) (v 0)
      rw [show (-1 : Fin 3) = 2 by decide]
      norm_num [v, PlanarArea.det2]
      change (-1 : ℝ) < 0
      norm_num

#print axioms isJordanCurve_image_homeomorph
#print axioms isJordanCurve_frontier_of_convex_isCompact
#print axioms inside_frontier_eq_interior_of_convex_isCompact
#print axioms det2_circleVector_eq_sin_angleDiff
#print axioms angleDiff_neg_self
#print axioms circleStrictlyBetween_self_neg_of_det2_pos
#print axioms antipodal_circleStrictlyBetween_of_det2_pos
#print axioms vectorDirection_sub_eq_neg_of_mem_openSegment
#print axioms conjugateFinRotate_forward_at_of_det_anchor
#print axioms conjugateFinRotate_forward_of_det_anchor
#print axioms conjugateFinRotate_forward_of_positive_det
#print axioms conjugateFinRotate_forward_at_of_reverse_alternating_crosscuts
#print axioms conjugateFinRotate_forward_of_reverse_alternating_crosscuts
#print axioms conjugateFinRotate_forward_at_of_reverse_circle_alternating_crosscuts
#print axioms conjugateFinRotate_forward_at_of_reverse_radialArc_alternation
#print axioms disjoint_oppositeArc_of_preconnected_crosscut_side
#print axioms conjugateFinRotate_forward_at_of_oriented_crosscut_side

end MathLab.PolygonRearrangement.PolygonHullOrientationAnchorScratch
