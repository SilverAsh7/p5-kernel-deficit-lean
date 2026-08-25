/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.B91Scratch
import MathLab.Geometry.PolygonCrosscutClosureScratch
import MathLab.Geometry.PolygonEarSelectorGeometryScratch
import MathLab.Geometry.PolygonJordanBridgeScratch
import MathLab.Geometry.PositiveEarFlatGeometryScratch

/-!
# Positive-ear removal proof campaign (off-umbrella scratch)

Kernel-clean infrastructure for the exact audited B95 statement.  This file
imports only the production polygon development and an axiom-clean scratch
module supplying the unit-square nontriviality witness.  It deliberately does
not import `PolygonRearrangementResearch`, keeping the supporting proof DAG
independent of the aggregate that exports the completed theorem.
-/

open MeasureTheory Set

noncomputable section

namespace MathLab.PolygonRearrangement.PositiveEarRemovalProofScratch

open B91Scratch
open PolygonCrosscutClosureScratch
open PolygonEarSelectorGeometryScratch
open PolygonJordanBridgeScratch
open PositiveEarFlatGeometryScratch

/-! ## Vendored Jordan-region bridge -/

/-- A production simple positive cycle has the vendored package's separating
literal boundary.  This is the exact entry point needed before constructing
an ear shortcut as a crosscut. -/
theorem isSeparating_boundary_of_isSimplePositiveCycle {n : ℕ}
    (F : Polygon E n) (hF : IsSimplePositiveCycle F) :
    Schoenflies.IsSeparating (F.boundary ℝ) := by
  exact isSeparating_boundary_of_three_le F hF.1 hF.2.1 hF.2.2.2.1

/-- Consequently the frozen closed region is literally the closure of the
vendored bounded open side, with no area or almost-everywhere replacement. -/
theorem enclosedRegion_eq_closure_inside_of_isSimplePositiveCycle {n : ℕ}
    (F : Polygon E n) (hF : IsSimplePositiveCycle F) :
    enclosedRegion F = closure (Schoenflies.inside (F.boundary ℝ)) := by
  exact enclosedRegion_eq_closure_inside F
    (isSeparating_boundary_of_isSimplePositiveCycle F hF)

/-! ## Algebraic deletion infrastructure -/

/-- Deleting old index zero lists precisely the old positive indices. -/
@[simp] private theorem eraseVertex_zero_apply {n : ℕ}
    (F : Polygon E (n + 2)) (j : Fin (n + 1)) :
    eraseVertex F 0 j = F j.succ := by
  rfl

/-- Away from the closing edge, cyclic advancement commutes with the `succ`
embedding used by deletion of old index zero. -/
private theorem succ_finRotate_castSucc {n : ℕ} (j : Fin n) :
    (finRotate (n + 1) j.castSucc).succ =
      finRotate (n + 2) j.castSucc.succ := by
  apply Fin.ext
  simp only [Fin.val_succ]
  rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last j),
    coe_finRotate_of_ne_last
      ((Fin.succ_ne_last_iff j.castSucc).mpr (Fin.castSucc_ne_last j))]
  simp

/-- The shoelace split for deletion of cyclic index zero, including the
closing-edge shortcut.  This is the wrap case that is easiest to get subtly
wrong in an informal `Fin.succAbove` calculation. -/
theorem signedArea_eraseVertex_zero {n : ℕ} (F : Polygon E (n + 2)) :
    signedArea F =
      signedArea (eraseVertex F 0) +
        triangleFaceDet F (earTriple (0 : Fin (n + 2))) / 2 := by
  simp only [signedArea]
  rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_castSucc]
  conv_rhs =>
    lhs
    rw [Fin.sum_univ_castSucc]
  simp only [eraseVertex_zero_apply]
  have hterm (j : Fin n) :
      PlanarArea.det2 (F j.castSucc.succ)
          (F (finRotate (n + 1) j.castSucc).succ) =
        PlanarArea.det2 (F j.castSucc.succ)
          (F (finRotate (n + 2) j.castSucc.succ)) := by
    rw [succ_finRotate_castSucc]
  simp_rw [hterm]
  rw [finRotate_last]
  simp only [Fin.zero_succAbove, Fin.val_zero, Fin.succ_zero_eq_one]
  have hlastSucc : (Fin.last n).succ = Fin.last (n + 1) := by
    apply Fin.ext
    simp
  rw [hlastSucc]
  have hpred : (finRotate (n + 2)).symm (0 : Fin (n + 2)) =
      Fin.last (n + 1) := by
    apply (finRotate (n + 2)).injective
    simp
  simp only [triangleFaceDet, earTriple, hpred, finRotate_apply_zero,
    finRotate_last]
  simp only [PlanarArea.det2, PiLp.sub_apply]
  ring

/-- Deleting old index zero preserves the literal boundary whenever that
vertex is a straight subdivision of the predecessor--successor segment. -/
theorem boundary_eraseVertex_zero_eq_of_wbtw {n : ℕ}
    (F : Polygon E (n + 2))
    (hflat : Wbtw ℝ (F (Fin.last (n + 1))) (F 0) (F 1)) :
    (eraseVertex F 0).boundary ℝ = F.boundary ℝ := by
  have hunion : segment ℝ (F (Fin.last (n + 1))) (F 0) ∪
      segment ℝ (F 0) (F 1) =
      segment ℝ (F (Fin.last (n + 1))) (F 1) :=
    segment_union_segment_eq_of_wbtw _ _ _ hflat
  have hlastSucc : (Fin.last n).succ = Fin.last (n + 1) := by
    apply Fin.ext
    simp
  ext x
  simp only [Polygon.boundary]
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨j, hjx⟩
    by_cases hjlast : j = Fin.last n
    · subst j
      have hxShortcut :
          x ∈ segment ℝ (F (Fin.last (n + 1))) (F 1) := by
        simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          eraseVertex_zero_apply, finRotate_last, hlastSucc,
          Fin.succ_zero_eq_one] using hjx
      rw [← hunion] at hxShortcut
      rcases hxShortcut with hxPred | hxSucc
      · exact Set.mem_iUnion_of_mem (Fin.last (n + 1)) (by
          simpa only [Polygon.edgeSet, affineSegment_eq_segment,
            finRotate_last] using hxPred)
      · exact Set.mem_iUnion_of_mem (0 : Fin (n + 2)) (by
          simpa only [Polygon.edgeSet, affineSegment_eq_segment,
            finRotate_apply_zero] using hxSucc)
    · let k : Fin n := j.castPred hjlast
      have hj : k.castSucc = j := Fin.castSucc_castPred j hjlast
      rw [← hj] at hjx
      apply Set.mem_iUnion_of_mem k.castSucc.succ
      simpa only [Polygon.edgeSet, affineSegment_eq_segment,
        eraseVertex_zero_apply, succ_finRotate_castSucc] using hjx
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hkx⟩
    by_cases hk0 : k = 0
    · subst k
      have hxSucc : x ∈ segment ℝ (F 0) (F 1) := by
        simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          finRotate_apply_zero] using hkx
      have hxShortcut :
          x ∈ segment ℝ (F (Fin.last (n + 1))) (F 1) := by
        rw [← hunion]
        exact Or.inr hxSucc
      apply Set.mem_iUnion_of_mem (Fin.last n)
      simpa only [Polygon.edgeSet, affineSegment_eq_segment,
        eraseVertex_zero_apply, finRotate_last, hlastSucc,
        Fin.succ_zero_eq_one] using hxShortcut
    · by_cases hklast : k = Fin.last (n + 1)
      · subst k
        have hxPred :
            x ∈ segment ℝ (F (Fin.last (n + 1))) (F 0) := by
          simpa only [Polygon.edgeSet, affineSegment_eq_segment,
            finRotate_last] using hkx
        have hxShortcut :
            x ∈ segment ℝ (F (Fin.last (n + 1))) (F 1) := by
          rw [← hunion]
          exact Or.inl hxPred
        apply Set.mem_iUnion_of_mem (Fin.last n)
        simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          eraseVertex_zero_apply, finRotate_last, hlastSucc,
          Fin.succ_zero_eq_one] using hxShortcut
      · let j : Fin (n + 1) := k.pred hk0
        have hjsucc : j.succ = k := Fin.succ_pred k hk0
        have hjlast : j ≠ Fin.last n := by
          intro h
          apply hklast
          rw [← hjsucc, h]
          apply Fin.ext
          simp
        have hjcast : (j.castPred hjlast).castSucc = j :=
          Fin.castSucc_castPred j hjlast
        have hk : (j.castPred hjlast).castSucc.succ = k := by
          rw [hjcast, hjsucc]
        rw [← hk] at hkx
        apply Set.mem_iUnion_of_mem j
        rw [← hjcast]
        simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          eraseVertex_zero_apply, succ_finRotate_castSucc] using hkx

/-- Deleting the old last index lists the old initial indices unchanged. -/
@[simp] private theorem eraseVertex_last_apply {n : ℕ}
    (F : Polygon E (n + 2)) (j : Fin (n + 1)) :
    eraseVertex F (Fin.last (n + 1)) j = F j.castSucc := by
  simp only [eraseVertex_apply, Fin.succAbove_last_apply]

/-- Away from the new closing edge, cyclic advancement commutes with the
`castSucc` embedding used by deletion of the old last index. -/
private theorem castSucc_finRotate_castSucc {n : ℕ} (j : Fin n) :
    (finRotate (n + 1) j.castSucc).castSucc =
      finRotate (n + 2) j.castSucc.castSucc := by
  apply Fin.ext
  simp only [Fin.val_castSucc]
  rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last j),
    coe_finRotate_of_ne_last (Fin.castSucc_ne_last j.castSucc)]
  simp only [Fin.val_castSucc]

/-- The shoelace split for deletion of the cyclic last index, the second wrap
case of the audited algebraic field. -/
theorem signedArea_eraseVertex_last {n : ℕ} (F : Polygon E (n + 2)) :
    signedArea F =
      signedArea (eraseVertex F (Fin.last (n + 1))) +
        triangleFaceDet F (earTriple (Fin.last (n + 1))) / 2 := by
  simp only [signedArea]
  rw [Fin.sum_univ_castSucc]
  conv_lhs =>
    rhs
    rw [Fin.sum_univ_castSucc]
  conv_rhs =>
    lhs
    rw [Fin.sum_univ_castSucc]
  simp only [eraseVertex_last_apply]
  have hterm (j : Fin n) :
      PlanarArea.det2 (F j.castSucc.castSucc)
          (F (finRotate (n + 1) j.castSucc).castSucc) =
        PlanarArea.det2 (F j.castSucc.castSucc)
          (F (finRotate (n + 2) j.castSucc.castSucc)) := by
    rw [castSucc_finRotate_castSucc]
  simp_rw [hterm]
  rw [finRotate_last, finRotate_last]
  have hlastCast : (Fin.last n).castSucc =
      (finRotate (n + 2)).symm (Fin.last (n + 1)) := by
    apply (finRotate (n + 2)).injective
    simp
  simp only [triangleFaceDet, earTriple, hlastCast, finRotate_last,
    Equiv.apply_symm_apply, Fin.castSucc_zero]
  simp only [PlanarArea.det2, PiLp.sub_apply]
  ring

/-- Deleting the old last index preserves the literal boundary whenever that
vertex is a straight subdivision of the predecessor--zero closing segment. -/
theorem boundary_eraseVertex_last_eq_of_wbtw {n : ℕ}
    (F : Polygon E (n + 2))
    (hflat : Wbtw ℝ (F (Fin.last n).castSucc)
      (F (Fin.last (n + 1))) (F 0)) :
    (eraseVertex F (Fin.last (n + 1))).boundary ℝ = F.boundary ℝ := by
  have hunion : segment ℝ (F (Fin.last n).castSucc)
        (F (Fin.last (n + 1))) ∪
      segment ℝ (F (Fin.last (n + 1))) (F 0) =
      segment ℝ (F (Fin.last n).castSucc) (F 0) :=
    segment_union_segment_eq_of_wbtw _ _ _ hflat
  have hrotPred :
      finRotate (n + 2) (Fin.last n).castSucc = Fin.last (n + 1) := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last (Fin.last n))]
    simp
  ext x
  simp only [Polygon.boundary]
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨j, hjx⟩
    by_cases hjlast : j = Fin.last n
    · subst j
      have hxShortcut :
          x ∈ segment ℝ (F (Fin.last n).castSucc) (F 0) := by
        simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          eraseVertex_last_apply, finRotate_last, Fin.castSucc_zero] using hjx
      rw [← hunion] at hxShortcut
      rcases hxShortcut with hxPred | hxSucc
      · exact Set.mem_iUnion_of_mem (Fin.last n).castSucc (by
          simpa only [Polygon.edgeSet, affineSegment_eq_segment,
            hrotPred]
            using hxPred)
      · exact Set.mem_iUnion_of_mem (Fin.last (n + 1)) (by
          simpa only [Polygon.edgeSet, affineSegment_eq_segment,
            finRotate_last] using hxSucc)
    · let k : Fin n := j.castPred hjlast
      have hj : k.castSucc = j := Fin.castSucc_castPred j hjlast
      rw [← hj] at hjx
      apply Set.mem_iUnion_of_mem k.castSucc.castSucc
      simpa only [Polygon.edgeSet, affineSegment_eq_segment,
        eraseVertex_last_apply, castSucc_finRotate_castSucc] using hjx
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hkx⟩
    by_cases hklast : k = Fin.last (n + 1)
    · subst k
      have hxSucc :
          x ∈ segment ℝ (F (Fin.last (n + 1))) (F 0) := by
        simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          finRotate_last] using hkx
      have hxShortcut :
          x ∈ segment ℝ (F (Fin.last n).castSucc) (F 0) := by
        rw [← hunion]
        exact Or.inr hxSucc
      apply Set.mem_iUnion_of_mem (Fin.last n)
      simpa only [Polygon.edgeSet, affineSegment_eq_segment,
        eraseVertex_last_apply, finRotate_last, Fin.castSucc_zero]
        using hxShortcut
    · by_cases hkpred : k = (Fin.last n).castSucc
      · subst k
        have hxPred : x ∈ segment ℝ (F (Fin.last n).castSucc)
            (F (Fin.last (n + 1))) := by
          simpa only [Polygon.edgeSet, affineSegment_eq_segment,
            hrotPred]
            using hkx
        have hxShortcut :
            x ∈ segment ℝ (F (Fin.last n).castSucc) (F 0) := by
          rw [← hunion]
          exact Or.inl hxPred
        apply Set.mem_iUnion_of_mem (Fin.last n)
        simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          eraseVertex_last_apply, finRotate_last, Fin.castSucc_zero]
          using hxShortcut
      · let j : Fin (n + 1) := k.castPred hklast
        have hjcast : j.castSucc = k := Fin.castSucc_castPred k hklast
        have hjlast : j ≠ Fin.last n := by
          intro h
          apply hkpred
          rw [← hjcast, h]
        let l : Fin n := j.castPred hjlast
        have hlcast : l.castSucc = j := Fin.castSucc_castPred j hjlast
        have hlold : l.castSucc.castSucc = k := by
          rw [hlcast, hjcast]
        rw [← hlold] at hkx
        apply Set.mem_iUnion_of_mem j
        rw [← hlcast]
        simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          eraseVertex_last_apply, castSucc_finRotate_castSucc] using hkx

/-! ### The interior deletion case and uniform shoelace split -/

/-- Except at the new predecessor of a deleted interior vertex, cyclic
advancement commutes with the order-preserving `succAbove` embedding. -/
private theorem succAbove_finRotate_of_interior_ne_pred {n : ℕ}
    (i : Fin (n + 2)) (hi0 : i ≠ 0)
    (hilast : i ≠ Fin.last (n + 1)) (j : Fin (n + 1))
    (hj : j ≠ i.pred hi0) :
    i.succAbove (finRotate (n + 1) j) =
      finRotate (n + 2) (i.succAbove j) := by
  let p : Fin (n + 1) := i.pred hi0
  by_cases hjlast : j = Fin.last n
  · subst j
    rw [finRotate_last]
    have hzero : (0 : Fin (n + 1)).castSucc < i := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_zero]
      exact Fin.pos_iff_ne_zero.mpr hi0
    rw [Fin.succAbove_of_castSucc_lt _ _ hzero]
    have hile : i ≤ (Fin.last n).castSucc := by
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_last]
      have hi_le : i.val ≤ n + 1 := i.is_le
      have hi_ne : i.val ≠ n + 1 := by
        intro h
        apply hilast
        apply Fin.ext
        simpa using h
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hile]
    have hsuccLast : (Fin.last n).succ = Fin.last (n + 1) := by
      apply Fin.ext
      simp
    rw [hsuccLast, finRotate_last]
    rfl
  · by_cases hjlt : j < p
    · have hj_i : j.castSucc < i := by
        simp only [Fin.lt_def, Fin.val_castSucc, p] at hjlt ⊢
        simp only [Fin.val_pred] at hjlt
        omega
      have hrot_i : (finRotate (n + 1) j).castSucc < i := by
        simp only [Fin.lt_def, Fin.val_castSucc]
        rw [coe_finRotate_of_ne_last hjlast]
        have hjval : j.val < i.val - 1 := by
          simpa only [Fin.lt_def, p, Fin.val_pred] using hjlt
        omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hrot_i,
        Fin.succAbove_of_castSucc_lt _ _ hj_i]
      apply Fin.ext
      simp only [Fin.val_castSucc]
      rw [coe_finRotate_of_ne_last hjlast,
        coe_finRotate_of_ne_last (Fin.castSucc_ne_last j)]
      simp only [Fin.val_castSucc]
    · have hpj : p < j := (lt_or_gt_of_ne hj).resolve_left hjlt
      have hi_j : i ≤ j.castSucc := by
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc]
        have hpjval : i.val - 1 < j.val := by
          simpa only [Fin.lt_def, p, Fin.val_pred] using hpj
        have hiPos : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi0
        omega
      have hi_rot : i ≤ (finRotate (n + 1) j).castSucc := by
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc]
        rw [coe_finRotate_of_ne_last hjlast]
        have hpjval : i.val - 1 < j.val := by
          simpa only [Fin.lt_def, p, Fin.val_pred] using hpj
        have hiPos : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi0
        omega
      rw [Fin.succAbove_of_le_castSucc _ _ hi_rot,
        Fin.succAbove_of_le_castSucc _ _ hi_j]
      apply Fin.ext
      simp only [Fin.val_succ]
      rw [coe_finRotate_of_ne_last hjlast]
      rw [coe_finRotate_of_ne_last]
      · rfl
      · intro hlast
        have hjval : j.val < n := Fin.val_lt_last hjlast
        have : j.val + 1 = n + 1 := by
          simpa only [Fin.val_succ, Fin.val_last] using congrArg Fin.val hlast
        omega

/-- At the new predecessor index, cyclic advancement is precisely the new
shortcut from the old predecessor to the old successor. -/
private theorem succAbove_finRotate_pred {n : ℕ} (i : Fin (n + 2))
    (hi0 : i ≠ 0) (hilast : i ≠ Fin.last (n + 1)) :
    i.succAbove (finRotate (n + 1) (i.pred hi0)) =
      finRotate (n + 2) i := by
  have hpLast : i.pred hi0 ≠ Fin.last n := by
    intro h
    apply hilast
    apply Fin.ext
    have hiPos : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi0
    have hv : i.val - 1 = n := by
      simpa only [Fin.val_last, Fin.val_pred] using congrArg Fin.val h
    simp only [Fin.val_last]
    omega
  have hrot : finRotate (n + 1) (i.pred hi0) = i.castPred hilast := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last hpLast]
    simp only [Fin.val_pred, Fin.coe_castPred]
    have hiPos : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi0
    omega
  rw [hrot]
  have hle : i ≤ (i.castPred hilast).castSucc := by
    apply Fin.le_iff_val_le_val.mpr
    simp
  rw [Fin.succAbove_of_le_castSucc _ _ hle]
  apply Fin.ext
  simp only [Fin.val_succ]
  rw [coe_finRotate_of_ne_last hilast]
  simp only [Fin.coe_castPred]

/-- The old cyclic predecessor of a nonzero index is its `succAbove` image
of the new linear predecessor index. -/
private theorem finRotate_symm_eq_succAbove_pred {n : ℕ}
    (i : Fin (n + 2)) (hi0 : i ≠ 0) :
    (finRotate (n + 2)).symm i = i.succAbove (i.pred hi0) := by
  apply (finRotate (n + 2)).injective
  rw [Equiv.apply_symm_apply]
  rw [Fin.succAbove_pred_self]
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last _)]
  simp only [Fin.val_castSucc, Fin.val_pred]
  have hiPos : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi0
  omega

/-- Deleting a non-wrap interior index preserves the literal boundary when
the deleted vertex is a straight subdivision of its neighbour segment. -/
theorem boundary_eraseVertex_interior_eq_of_wbtw {n : ℕ}
    (F : Polygon E (n + 2)) (i : Fin (n + 2))
    (hi0 : i ≠ 0) (hilast : i ≠ Fin.last (n + 1))
    (hflat : Wbtw ℝ (F ((finRotate (n + 2)).symm i)) (F i)
      (F (finRotate (n + 2) i))) :
    (eraseVertex F i).boundary ℝ = F.boundary ℝ := by
  let p : Fin (n + 1) := i.pred hi0
  let a : Fin (n + 2) := (finRotate (n + 2)).symm i
  let c : Fin (n + 2) := finRotate (n + 2) i
  have hpred : i.succAbove p = a := by
    exact (finRotate_symm_eq_succAbove_pred i hi0).symm
  have hshortcut : i.succAbove (finRotate (n + 1) p) = c := by
    exact succAbove_finRotate_pred i hi0 hilast
  have hunion : segment ℝ (F a) (F i) ∪ segment ℝ (F i) (F c) =
      segment ℝ (F a) (F c) :=
    segment_union_segment_eq_of_wbtw _ _ _ hflat
  ext x
  simp only [Polygon.boundary]
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨j, hjx⟩
    by_cases hjp : j = p
    · subst j
      have hxShortcut : x ∈ segment ℝ (F a) (F c) := by
        simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          eraseVertex_apply, hpred, hshortcut] using hjx
      rw [← hunion] at hxShortcut
      rcases hxShortcut with hxPred | hxSucc
      · exact Set.mem_iUnion_of_mem a (by
          simpa only [Polygon.edgeSet, affineSegment_eq_segment, a,
            Equiv.apply_symm_apply] using hxPred)
      · exact Set.mem_iUnion_of_mem i (by
          simpa only [Polygon.edgeSet, affineSegment_eq_segment, c]
            using hxSucc)
    · apply Set.mem_iUnion_of_mem (i.succAbove j)
      simpa only [Polygon.edgeSet, affineSegment_eq_segment,
        eraseVertex_apply,
        succAbove_finRotate_of_interior_ne_pred i hi0 hilast j hjp]
        using hjx
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hkx⟩
    by_cases hki : k = i
    · subst k
      have hxSucc : x ∈ segment ℝ (F i) (F c) := by
        simpa only [Polygon.edgeSet, affineSegment_eq_segment, c] using hkx
      have hxShortcut : x ∈ segment ℝ (F a) (F c) := by
        rw [← hunion]
        exact Or.inr hxSucc
      apply Set.mem_iUnion_of_mem p
      simpa only [Polygon.edgeSet, affineSegment_eq_segment,
        eraseVertex_apply, hpred, hshortcut] using hxShortcut
    · by_cases hka : k = a
      · subst k
        have hxPred : x ∈ segment ℝ (F a) (F i) := by
          simpa only [Polygon.edgeSet, affineSegment_eq_segment, a,
            Equiv.apply_symm_apply] using hkx
        have hxShortcut : x ∈ segment ℝ (F a) (F c) := by
          rw [← hunion]
          exact Or.inl hxPred
        apply Set.mem_iUnion_of_mem p
        simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          eraseVertex_apply, hpred, hshortcut] using hxShortcut
      · have hisucc : (i.pred hi0).succ = i := Fin.succ_pred i hi0
        have hki' : k ≠ (i.pred hi0).succ := fun h => hki (h.trans hisucc)
        let j : Fin (n + 1) := (i.pred hi0).predAbove k
        have hmap : i.succAbove j = k := by
          rw [← hisucc]
          exact Fin.succ_succAbove_predAbove hki'
        have hjp : j ≠ p := by
          intro hj
          apply hka
          rw [← hmap, hj, hpred]
        apply Set.mem_iUnion_of_mem j
        simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          eraseVertex_apply,
          succAbove_finRotate_of_interior_ne_pred i hi0 hilast j hjp,
          hmap] using hkx

/-- Uniform flat-deletion boundary identity, with the two cyclic wrap cases
handled explicitly. -/
theorem boundary_eraseVertex_eq_of_wbtw {n : ℕ}
    (F : Polygon E (n + 2)) (i : Fin (n + 2))
    (hflat : Wbtw ℝ (F ((finRotate (n + 2)).symm i)) (F i)
      (F (finRotate (n + 2) i))) :
    (eraseVertex F i).boundary ℝ = F.boundary ℝ := by
  by_cases hi0 : i = 0
  · subst i
    have hpred : (finRotate (n + 2)).symm (0 : Fin (n + 2)) =
        Fin.last (n + 1) := by
      apply (finRotate (n + 2)).injective
      simp
    apply boundary_eraseVertex_zero_eq_of_wbtw F
    simpa only [hpred, finRotate_apply_zero] using hflat
  by_cases hilast : i = Fin.last (n + 1)
  · subst i
    have hpred : (finRotate (n + 2)).symm (Fin.last (n + 1)) =
        (Fin.last n).castSucc := by
      apply (finRotate (n + 2)).injective
      simp
    apply boundary_eraseVertex_last_eq_of_wbtw F
    simpa only [hpred, finRotate_last] using hflat
  exact boundary_eraseVertex_interior_eq_of_wbtw F i hi0 hilast hflat

/-- The shoelace split for deletion of a non-wrap cyclic index. -/
theorem signedArea_eraseVertex_interior {n : ℕ} (F : Polygon E (n + 2))
    (i : Fin (n + 2)) (hi0 : i ≠ 0)
    (hilast : i ≠ Fin.last (n + 1)) :
    signedArea F = signedArea (eraseVertex F i) +
      triangleFaceDet F (earTriple i) / 2 := by
  let oldTerm : Fin (n + 2) → ℝ := fun j =>
    PlanarArea.det2 (F j) (F (finRotate (n + 2) j))
  let newTerm : Fin (n + 1) → ℝ := fun j =>
    PlanarArea.det2 ((eraseVertex F i) j)
      ((eraseVertex F i) (finRotate (n + 1) j))
  let p : Fin (n + 1) := i.pred hi0
  have htail (k : Fin n) :
      newTerm (p.succAbove k) =
        oldTerm (i.succAbove (p.succAbove k)) := by
    simp only [newTerm, oldTerm, eraseVertex_apply]
    rw [succAbove_finRotate_of_interior_ne_pred i hi0 hilast]
    exact Fin.succAbove_ne p k
  have hpred : i.succAbove p = (finRotate (n + 2)).symm i := by
    exact (finRotate_symm_eq_succAbove_pred i hi0).symm
  have hshortcut :
      i.succAbove (finRotate (n + 1) p) = finRotate (n + 2) i := by
    exact succAbove_finRotate_pred i hi0 hilast
  simp only [signedArea]
  rw [Fin.sum_univ_succAbove oldTerm i]
  rw [Fin.sum_univ_succAbove (fun j => oldTerm (i.succAbove j)) p]
  rw [Fin.sum_univ_succAbove newTerm p]
  simp_rw [htail]
  change (1 / 2 : ℝ) *
      (oldTerm i + (oldTerm (i.succAbove p) +
        ∑ k, oldTerm (i.succAbove (p.succAbove k)))) =
    (1 / 2 : ℝ) *
      (newTerm p + ∑ k, oldTerm (i.succAbove (p.succAbove k))) +
      triangleFaceDet F (earTriple i) / 2
  simp only [oldTerm, newTerm, eraseVertex_apply, hpred, hshortcut,
    triangleFaceDet, earTriple, Equiv.apply_symm_apply]
  simp only [PlanarArea.det2, PiLp.sub_apply]
  ring

/-- Uniform shoelace split for deletion at every cyclic index.  The proof
explicitly dispatches both wraps and the order-preserving interior case. -/
theorem signedArea_eraseVertex {n : ℕ} (F : Polygon E (n + 2))
    (i : Fin (n + 2)) :
    signedArea F = signedArea (eraseVertex F i) +
      triangleFaceDet F (earTriple i) / 2 := by
  by_cases hi0 : i = 0
  · subst i
    exact signedArea_eraseVertex_zero F
  by_cases hilast : i = Fin.last (n + 1)
  · subst i
    exact signedArea_eraseVertex_last F
  exact signedArea_eraseVertex_interior F i hi0 hilast

/-- A zero ear determinant makes deletion preserve shoelace signed area. -/
theorem signedArea_eraseVertex_eq_of_det_eq_zero {n : ℕ}
    (F : Polygon E (n + 2)) (i : Fin (n + 2))
    (hdet : triangleFaceDet F (earTriple i) = 0) :
    signedArea (eraseVertex F i) = signedArea F := by
  have hsplit := signedArea_eraseVertex F i
  rw [hdet] at hsplit
  linarith

/-! ## Literal-region and null-ear reductions -/

/-- The frozen bounded-component region depends only on the literal boundary
set.  Thus the flat-ear region field becomes definitional once the two
subdivided segments are proved to have the same union as their shortcut. -/
theorem enclosedRegion_eq_of_boundary_eq {m n : ℕ}
    (F : Polygon E m) (G : Polygon E n)
    (hboundary : F.boundary ℝ = G.boundary ℝ) :
    enclosedRegion F = enclosedRegion G := by
  simp only [enclosedRegion, hboundary]

/-- A straight subdivision deletion preserves the frozen literal closed
region because it preserves the literal boundary. -/
theorem enclosedRegion_eraseVertex_eq_of_wbtw {n : ℕ}
    (F : Polygon E (n + 2)) (i : Fin (n + 2))
    (hflat : Wbtw ℝ (F ((finRotate (n + 2)).symm i)) (F i)
      (F (finRotate (n + 2) i))) :
    enclosedRegion (eraseVertex F i) = enclosedRegion F := by
  exact enclosedRegion_eq_of_boundary_eq _ _
    (boundary_eraseVertex_eq_of_wbtw F i hflat)

/-- A weakly-between ear triangle degenerates exactly to the shortcut
segment. -/
theorem triangleFace_earTriple_eq_segment_of_wbtw {m : ℕ}
    (F : Polygon E m) (i : Fin m)
    (hflat : Wbtw ℝ (F ((finRotate m).symm i)) (F i)
      (F (finRotate m i))) :
    triangleFace F (earTriple i) =
      segment ℝ (F ((finRotate m).symm i)) (F (finRotate m i)) := by
  simpa only [triangleFace, earTriple] using
    (convexHull_triple_eq_segment_of_wbtw
      (F ((finRotate m).symm i)) (F i) (F (finRotate m i)) hflat)

/-- The shortcut of a straight subdivision is contained in the old literal
boundary. -/
theorem ear_shortcut_subset_boundary_of_wbtw {m : ℕ}
    (F : Polygon E m) (i : Fin m)
    (hflat : Wbtw ℝ (F ((finRotate m).symm i)) (F i)
      (F (finRotate m i))) :
    segment ℝ (F ((finRotate m).symm i)) (F (finRotate m i)) ⊆
      F.boundary ℝ := by
  rw [← segment_union_segment_eq_of_wbtw _ _ _ hflat]
  apply Set.union_subset
  · intro x hx
    apply Set.mem_iUnion_of_mem ((finRotate m).symm i)
    simpa only [Polygon.edgeSet, affineSegment_eq_segment,
      Equiv.apply_symm_apply] using hx
  · intro x hx
    apply Set.mem_iUnion_of_mem i
    simpa only [Polygon.edgeSet, affineSegment_eq_segment] using hx

/-- The polygon boundary is definitionally contained in its frozen closed
region. -/
theorem boundary_subset_enclosedRegion {m : ℕ} (F : Polygon E m) :
    F.boundary ℝ ⊆ enclosedRegion F := by
  exact Set.subset_union_left

/-- In the flat case the required literal cover is just absorption of the
degenerate ear segment into the unchanged closed region. -/
theorem enclosedRegion_eq_union_triangleFace_of_wbtw {n : ℕ}
    (F : Polygon E (n + 2)) (i : Fin (n + 2))
    (hflat : Wbtw ℝ (F ((finRotate (n + 2)).symm i)) (F i)
      (F (finRotate (n + 2) i))) :
    enclosedRegion F = enclosedRegion (eraseVertex F i) ∪
      triangleFace F (earTriple i) := by
  rw [enclosedRegion_eraseVertex_eq_of_wbtw F i hflat,
    triangleFace_earTriple_eq_segment_of_wbtw F i hflat]
  symm
  apply Set.union_eq_left.mpr
  exact (ear_shortcut_subset_boundary_of_wbtw F i hflat).trans
    (boundary_subset_enclosedRegion F)

/-! ## Structural simplicity under flat deletion -/

/-- The listed endpoint set of an edge is contained in the closed edge. -/
theorem edgeEndpoints_subset_edgeSet {m : ℕ} (F : Polygon E m)
    (i : Fin m) : edgeEndpoints F i ⊆ F.edgeSet ℝ i := by
  intro x hx
  simp only [edgeEndpoints, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  simp only [Polygon.edgeSet, affineSegment_eq_segment]
  rcases hx with rfl | rfl
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

/-- Replacing two consecutive simple edges by their union cannot create a
new intersection with an edge which has neither occurrence of the deleted
middle point as endpoint. -/
theorem union_adjacent_inter_eq_shortcut_endpoints_inter
    (a q c u v : E) (hqu : q ≠ u) (hqv : q ≠ v)
    (hleft : segment ℝ a q ∩ segment ℝ u v =
      ({a, q} : Set E) ∩ ({u, v} : Set E))
    (hright : segment ℝ q c ∩ segment ℝ u v =
      ({q, c} : Set E) ∩ ({u, v} : Set E)) :
    (segment ℝ a q ∪ segment ℝ q c) ∩ segment ℝ u v =
      ({a, c} : Set E) ∩ ({u, v} : Set E) := by
  rw [Set.union_inter_distrib_right, hleft, hright]
  ext x
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  aesop

/-- Cyclic advancement has no fixed point as soon as at least two indices
are present. -/
theorem finRotate_ne_self_of_two_le {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    finRotate m i ≠ i := by
  intro h
  have hm0 : 0 < m := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm0)
  by_cases hilast : i = Fin.last k
  · subst i
    have hval := congrArg Fin.val h
    simp only [finRotate_last, Fin.val_zero, Fin.val_last] at hval
    omega
  · have hval := congrArg Fin.val h
    rw [coe_finRotate_of_ne_last hilast] at hval
    omega

/-- Injective listed vertices on a cyclic list of size at least two force all
cyclic edges to be nondegenerate. -/
theorem hasNondegenerateEdges_of_injective {m : ℕ} (F : Polygon E m)
    (hm : 2 ≤ m) (hInject : Function.Injective F.vertices) :
    F.HasNondegenerateEdges := by
  intro i hEq
  exact finRotate_ne_self_of_two_le hm i (hInject hEq).symm

/-- It is enough to prove the nontrivial inclusion in the exact closed-edge
intersection clause; common listed endpoints always lie on both edges. -/
theorem edge_inter_eq_endpoints_inter_of_subset {m : ℕ}
    (F : Polygon E m)
    (hinter : ∀ i j : Fin m, i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j ⊆
        edgeEndpoints F i ∩ edgeEndpoints F j) :
    ∀ i j : Fin m, i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j := by
  intro i j hij
  apply Set.Subset.antisymm (hinter i j hij)
  exact Set.inter_subset_inter (edgeEndpoints_subset_edgeSet F i)
    (edgeEndpoints_subset_edgeSet F j)

/-- An open diagonal disjoint from a retained old edge meets that edge, as a
closed segment, exactly at whichever diagonal endpoints are also endpoints of
the retained edge.  Old simplicity is used only to turn incidence of each
diagonal endpoint into listed-endpoint incidence. -/
theorem segment_inter_edge_eq_endpoints_inter_of_disjoint_openSegment
    {m : ℕ} (F : Polygon E m)
    (hCross : ∀ i j : Fin m, i ≠ j →
      F.edgeSet ℝ i ∩ F.edgeSet ℝ j =
        edgeEndpoints F i ∩ edgeEndpoints F j)
    (a c : E) (sa sc k : Fin m)
    (ha : a ∈ F.edgeSet ℝ sa) (hc : c ∈ F.edgeSet ℝ sc)
    (hsak : sa ≠ k) (hsck : sc ≠ k)
    (hdiag : Disjoint (openSegment ℝ a c) (F.edgeSet ℝ k)) :
    segment ℝ a c ∩ F.edgeSet ℝ k =
      ({a, c} : Set E) ∩ edgeEndpoints F k := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxseg, hxedge⟩
    have hxends : x = a ∨ x = c := by
      rw [← insert_endpoints_openSegment] at hxseg
      rcases hxseg with hxa | hxc | hxopen
      · exact Or.inl hxa
      · exact Or.inr hxc
      · exact False.elim (Set.disjoint_left.mp hdiag hxopen hxedge)
    refine ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff]
      using hxends, ?_⟩
    rcases hxends with hxa | hxc
    · subst x
      have hx : a ∈ F.edgeSet ℝ sa ∩ F.edgeSet ℝ k := ⟨ha, hxedge⟩
      rw [hCross sa k hsak] at hx
      exact hx.2
    · subst x
      have hx : c ∈ F.edgeSet ℝ sc ∩ F.edgeSet ℝ k := ⟨hc, hxedge⟩
      rw [hCross sc k hsck] at hx
      exact hx.2
  · rintro x ⟨hxends, hxendpoint⟩
    refine ⟨?_, edgeEndpoints_subset_edgeSet F k hxendpoint⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxends
    rcases hxends with hxa | hxc
    · subst x
      exact left_mem_segment ℝ a c
    · subst x
      exact right_mem_segment ℝ a c

/-- At deletion index zero, every non-closing new edge is the corresponding
old edge one index later. -/
theorem edgeSet_eraseVertex_zero_eq {n : ℕ} (F : Polygon E (n + 2))
    (j : Fin (n + 1)) (hj : j ≠ Fin.last n) :
    (eraseVertex F 0).edgeSet ℝ j = F.edgeSet ℝ j.succ := by
  let k : Fin n := j.castPred hj
  have hcast : k.castSucc = j := Fin.castSucc_castPred j hj
  rw [← hcast]
  simp only [Polygon.edgeSet, affineSegment_eq_segment,
    eraseVertex_zero_apply, succ_finRotate_castSucc]

/-- Endpoint counterpart of `edgeSet_eraseVertex_zero_eq`. -/
theorem edgeEndpoints_eraseVertex_zero_eq {n : ℕ}
    (F : Polygon E (n + 2)) (j : Fin (n + 1)) (hj : j ≠ Fin.last n) :
    edgeEndpoints (eraseVertex F 0) j = edgeEndpoints F j.succ := by
  let k : Fin n := j.castPred hj
  have hcast : k.castSucc = j := Fin.castSucc_castPred j hj
  rw [← hcast]
  simp only [edgeEndpoints, eraseVertex_zero_apply,
    succ_finRotate_castSucc]

/-- At deletion index zero, the new closing edge is the union of the two old
edges incident to the deleted flat vertex. -/
theorem edgeSet_eraseVertex_zero_last_eq_union_of_wbtw {n : ℕ}
    (F : Polygon E (n + 2))
    (hflat : Wbtw ℝ (F (Fin.last (n + 1))) (F 0) (F 1)) :
    (eraseVertex F 0).edgeSet ℝ (Fin.last n) =
      F.edgeSet ℝ (Fin.last (n + 1)) ∪ F.edgeSet ℝ 0 := by
  have hlastSucc : (Fin.last n).succ = Fin.last (n + 1) := by
    apply Fin.ext
    simp
  simp only [Polygon.edgeSet, affineSegment_eq_segment,
    eraseVertex_zero_apply, finRotate_last, hlastSucc,
    Fin.succ_zero_eq_one]
  exact (segment_union_segment_eq_of_wbtw _ _ _ hflat).symm

/-- Endpoint form of the zero-deletion shortcut. -/
theorem edgeEndpoints_eraseVertex_zero_last {n : ℕ}
    (F : Polygon E (n + 2)) :
    edgeEndpoints (eraseVertex F 0) (Fin.last n) =
      ({F (Fin.last (n + 1)), F 1} : Set E) := by
  have hlastSucc : (Fin.last n).succ = Fin.last (n + 1) := by
    apply Fin.ext
    simp
  simp only [edgeEndpoints, eraseVertex_zero_apply, finRotate_last,
    hlastSucc, Fin.succ_zero_eq_one]

/-- The zero-deletion shortcut has exactly the permitted endpoint
intersection with every retained edge. -/
theorem edgeSet_eraseVertex_zero_last_inter {n : ℕ}
    (F : Polygon E (n + 2)) (hF : IsSimplePositiveCycle F)
    (hflat : Wbtw ℝ (F (Fin.last (n + 1))) (F 0) (F 1))
    (j : Fin (n + 1)) (hj : j ≠ Fin.last n) :
    (eraseVertex F 0).edgeSet ℝ (Fin.last n) ∩
        (eraseVertex F 0).edgeSet ℝ j =
      edgeEndpoints (eraseVertex F 0) (Fin.last n) ∩
        edgeEndpoints (eraseVertex F 0) j := by
  have hInject := hF.2.1
  have hCross := hF.2.2.2.1
  have hlastSucc : (Fin.last n).succ = Fin.last (n + 1) := by
    apply Fin.ext
    simp
  have hlastj : (Fin.last (n + 1)) ≠ j.succ := by
    intro h
    apply hj
    apply Fin.succ_injective
    rw [hlastSucc]
    exact h.symm
  have hzeroj : (0 : Fin (n + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  let k : Fin n := j.castPred hj
  have hcast : k.castSucc = j := Fin.castSucc_castPred j hj
  have hnext : finRotate (n + 2) j.succ =
      (finRotate (n + 1) j).succ := by
    rw [← hcast]
    exact (succ_finRotate_castSucc k).symm
  have hzeroNext : (0 : Fin (n + 2)) ≠ finRotate (n + 2) j.succ := by
    rw [hnext]
    exact (Fin.succ_ne_zero _).symm
  have hqu : F 0 ≠ F j.succ := hInject.ne hzeroj
  have hqv : F 0 ≠ F (finRotate (n + 2) j.succ) :=
    hInject.ne hzeroNext
  have hleft := hCross (Fin.last (n + 1)) j.succ hlastj
  have hright := hCross (0 : Fin (n + 2)) j.succ hzeroj
  simp only [Polygon.edgeSet, affineSegment_eq_segment, edgeEndpoints,
    finRotate_last] at hleft
  simp only [Polygon.edgeSet, affineSegment_eq_segment, edgeEndpoints,
    finRotate_apply_zero] at hright
  have hinter := union_adjacent_inter_eq_shortcut_endpoints_inter
    (F (Fin.last (n + 1))) (F 0) (F 1) (F j.succ)
    (F (finRotate (n + 2) j.succ)) hqu hqv hleft hright
  rw [edgeSet_eraseVertex_zero_last_eq_union_of_wbtw F hflat,
    edgeSet_eraseVertex_zero_eq F j hj,
    edgeEndpoints_eraseVertex_zero_last F,
    edgeEndpoints_eraseVertex_zero_eq F j hj]
  simpa only [Polygon.edgeSet, affineSegment_eq_segment, edgeEndpoints,
    finRotate_last, finRotate_apply_zero] using hinter

/-- Two retained edges after deleting zero inherit their exact intersection
law from their corresponding old edges. -/
theorem edgeSet_eraseVertex_zero_inter_of_ne_last {n : ℕ}
    (F : Polygon E (n + 2)) (hF : IsSimplePositiveCycle F)
    (j k : Fin (n + 1)) (hj : j ≠ Fin.last n)
    (hk : k ≠ Fin.last n) (hjk : j ≠ k) :
    (eraseVertex F 0).edgeSet ℝ j ∩ (eraseVertex F 0).edgeSet ℝ k =
      edgeEndpoints (eraseVertex F 0) j ∩
        edgeEndpoints (eraseVertex F 0) k := by
  rw [edgeSet_eraseVertex_zero_eq F j hj,
    edgeSet_eraseVertex_zero_eq F k hk,
    edgeEndpoints_eraseVertex_zero_eq F j hj,
    edgeEndpoints_eraseVertex_zero_eq F k hk]
  exact hF.2.2.2.1 j.succ k.succ ((Fin.succ_injective _).ne hjk)

/-- Deleting a determinant-zero vertex at cyclic index zero preserves the
entire exact simple-positive-cycle structure. -/
theorem eraseVertex_zero_isSimplePositiveCycle_of_flat {n : ℕ}
    (F : Polygon E (n + 2)) (hcard : 4 ≤ n + 2)
    (hF : IsSimplePositiveCycle F)
    (hdet : triangleFaceDet F (earTriple (0 : Fin (n + 2))) = 0) :
    IsSimplePositiveCycle (eraseVertex F 0) := by
  have hsbtw := flat_ear_sbtw F hcard hF (0 : Fin (n + 2)) hdet
  have hpred : (finRotate (n + 2)).symm (0 : Fin (n + 2)) =
      Fin.last (n + 1) := by
    apply (finRotate (n + 2)).injective
    simp
  have hflat : Wbtw ℝ (F (Fin.last (n + 1))) (F 0) (F 1) := by
    simpa only [hpred, finRotate_apply_zero] using hsbtw.wbtw
  have hInject : Function.Injective (eraseVertex F 0).vertices :=
    hF.2.1.comp Fin.succAbove_right_injective
  refine ⟨by omega, hInject,
    hasNondegenerateEdges_of_injective _ (by omega) hInject, ?_, ?_⟩
  · intro j k hjk
    by_cases hj : j = Fin.last n
    · subst j
      exact edgeSet_eraseVertex_zero_last_inter F hF hflat k hjk.symm
    by_cases hk : k = Fin.last n
    · subst k
      rw [Set.inter_comm ((eraseVertex F 0).edgeSet ℝ j),
        Set.inter_comm (edgeEndpoints (eraseVertex F 0) j)]
      exact edgeSet_eraseVertex_zero_last_inter F hF hflat j hj
    exact edgeSet_eraseVertex_zero_inter_of_ne_last F hF j k hj hk hjk
  · rw [signedArea_eraseVertex_eq_of_det_eq_zero F 0 hdet]
    exact hF.2.2.2.2

/-- At deletion of the old last vertex, every non-closing new edge is the
same old edge under `castSucc`. -/
theorem edgeSet_eraseVertex_last_eq {n : ℕ} (F : Polygon E (n + 2))
    (j : Fin (n + 1)) (hj : j ≠ Fin.last n) :
    (eraseVertex F (Fin.last (n + 1))).edgeSet ℝ j =
      F.edgeSet ℝ j.castSucc := by
  let k : Fin n := j.castPred hj
  have hcast : k.castSucc = j := Fin.castSucc_castPred j hj
  rw [← hcast]
  simp only [Polygon.edgeSet, affineSegment_eq_segment,
    eraseVertex_last_apply, castSucc_finRotate_castSucc]

/-- Endpoint counterpart of `edgeSet_eraseVertex_last_eq`. -/
theorem edgeEndpoints_eraseVertex_last_eq {n : ℕ}
    (F : Polygon E (n + 2)) (j : Fin (n + 1)) (hj : j ≠ Fin.last n) :
    edgeEndpoints (eraseVertex F (Fin.last (n + 1))) j =
      edgeEndpoints F j.castSucc := by
  let k : Fin n := j.castPred hj
  have hcast : k.castSucc = j := Fin.castSucc_castPred j hj
  rw [← hcast]
  simp only [edgeEndpoints, eraseVertex_last_apply,
    castSucc_finRotate_castSucc]

/-- At deletion of the old last vertex, the new closing edge is the union of
the two old incident edges. -/
theorem edgeSet_eraseVertex_last_last_eq_union_of_wbtw {n : ℕ}
    (F : Polygon E (n + 2))
    (hflat : Wbtw ℝ (F (Fin.last n).castSucc)
      (F (Fin.last (n + 1))) (F 0)) :
    (eraseVertex F (Fin.last (n + 1))).edgeSet ℝ (Fin.last n) =
      F.edgeSet ℝ (Fin.last n).castSucc ∪
        F.edgeSet ℝ (Fin.last (n + 1)) := by
  have hrotPred :
      finRotate (n + 2) (Fin.last n).castSucc = Fin.last (n + 1) := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last (Fin.last n))]
    simp
  simp only [Polygon.edgeSet, affineSegment_eq_segment,
    eraseVertex_last_apply, finRotate_last, Fin.castSucc_zero, hrotPred]
  exact (segment_union_segment_eq_of_wbtw _ _ _ hflat).symm

/-- Endpoint form of the last-deletion shortcut. -/
theorem edgeEndpoints_eraseVertex_last_last {n : ℕ}
    (F : Polygon E (n + 2)) :
    edgeEndpoints (eraseVertex F (Fin.last (n + 1))) (Fin.last n) =
      ({F (Fin.last n).castSucc, F 0} : Set E) := by
  simp only [edgeEndpoints, eraseVertex_last_apply, finRotate_last,
    Fin.castSucc_zero]

/-- The last-deletion shortcut has exactly the permitted endpoint
intersection with every retained edge. -/
theorem edgeSet_eraseVertex_last_last_inter {n : ℕ}
    (F : Polygon E (n + 2)) (hF : IsSimplePositiveCycle F)
    (hflat : Wbtw ℝ (F (Fin.last n).castSucc)
      (F (Fin.last (n + 1))) (F 0))
    (j : Fin (n + 1)) (hj : j ≠ Fin.last n) :
    (eraseVertex F (Fin.last (n + 1))).edgeSet ℝ (Fin.last n) ∩
        (eraseVertex F (Fin.last (n + 1))).edgeSet ℝ j =
      edgeEndpoints (eraseVertex F (Fin.last (n + 1))) (Fin.last n) ∩
        edgeEndpoints (eraseVertex F (Fin.last (n + 1))) j := by
  have hInject := hF.2.1
  have hCross := hF.2.2.2.1
  have hpredj : (Fin.last n).castSucc ≠ j.castSucc :=
    (Fin.castSucc_injective _).ne hj.symm
  have hlastj : (Fin.last (n + 1)) ≠ j.castSucc :=
    (Fin.castSucc_ne_last j).symm
  let k : Fin n := j.castPred hj
  have hcast : k.castSucc = j := Fin.castSucc_castPred j hj
  have hnext : finRotate (n + 2) j.castSucc =
      (finRotate (n + 1) j).castSucc := by
    rw [← hcast]
    exact (castSucc_finRotate_castSucc k).symm
  have hlastNext : (Fin.last (n + 1)) ≠
      finRotate (n + 2) j.castSucc := by
    rw [hnext]
    exact (Fin.castSucc_ne_last _).symm
  have hqu : F (Fin.last (n + 1)) ≠ F j.castSucc :=
    hInject.ne hlastj
  have hqv : F (Fin.last (n + 1)) ≠
      F (finRotate (n + 2) j.castSucc) := hInject.ne hlastNext
  have hleft := hCross (Fin.last n).castSucc j.castSucc hpredj
  have hright := hCross (Fin.last (n + 1)) j.castSucc hlastj
  have hrotPred :
      finRotate (n + 2) (Fin.last n).castSucc = Fin.last (n + 1) := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last (Fin.last n))]
    simp
  simp only [Polygon.edgeSet, affineSegment_eq_segment, edgeEndpoints,
    hrotPred] at hleft
  simp only [Polygon.edgeSet, affineSegment_eq_segment, edgeEndpoints,
    finRotate_last] at hright
  have hinter := union_adjacent_inter_eq_shortcut_endpoints_inter
    (F (Fin.last n).castSucc) (F (Fin.last (n + 1))) (F 0)
    (F j.castSucc) (F (finRotate (n + 2) j.castSucc))
    hqu hqv hleft hright
  rw [edgeSet_eraseVertex_last_last_eq_union_of_wbtw F hflat,
    edgeSet_eraseVertex_last_eq F j hj,
    edgeEndpoints_eraseVertex_last_last F,
    edgeEndpoints_eraseVertex_last_eq F j hj]
  simpa only [Polygon.edgeSet, affineSegment_eq_segment, edgeEndpoints,
    hrotPred, finRotate_last] using hinter

/-- Two retained edges after deleting the old last vertex inherit their exact
intersection law. -/
theorem edgeSet_eraseVertex_last_inter_of_ne_last {n : ℕ}
    (F : Polygon E (n + 2)) (hF : IsSimplePositiveCycle F)
    (j k : Fin (n + 1)) (hj : j ≠ Fin.last n)
    (hk : k ≠ Fin.last n) (hjk : j ≠ k) :
    (eraseVertex F (Fin.last (n + 1))).edgeSet ℝ j ∩
        (eraseVertex F (Fin.last (n + 1))).edgeSet ℝ k =
      edgeEndpoints (eraseVertex F (Fin.last (n + 1))) j ∩
        edgeEndpoints (eraseVertex F (Fin.last (n + 1))) k := by
  rw [edgeSet_eraseVertex_last_eq F j hj,
    edgeSet_eraseVertex_last_eq F k hk,
    edgeEndpoints_eraseVertex_last_eq F j hj,
    edgeEndpoints_eraseVertex_last_eq F k hk]
  exact hF.2.2.2.1 j.castSucc k.castSucc
    ((Fin.castSucc_injective _).ne hjk)

/-- Deleting a determinant-zero cyclic last vertex preserves the entire
exact simple-positive-cycle structure. -/
theorem eraseVertex_last_isSimplePositiveCycle_of_flat {n : ℕ}
    (F : Polygon E (n + 2)) (hcard : 4 ≤ n + 2)
    (hF : IsSimplePositiveCycle F)
    (hdet : triangleFaceDet F
      (earTriple (Fin.last (n + 1))) = 0) :
    IsSimplePositiveCycle (eraseVertex F (Fin.last (n + 1))) := by
  have hsbtw := flat_ear_sbtw F hcard hF (Fin.last (n + 1)) hdet
  have hpred : (finRotate (n + 2)).symm (Fin.last (n + 1)) =
      (Fin.last n).castSucc := by
    apply (finRotate (n + 2)).injective
    simp
  have hflat : Wbtw ℝ (F (Fin.last n).castSucc)
      (F (Fin.last (n + 1))) (F 0) := by
    simpa only [hpred, finRotate_last] using hsbtw.wbtw
  have hInject : Function.Injective
      (eraseVertex F (Fin.last (n + 1))).vertices :=
    hF.2.1.comp Fin.succAbove_right_injective
  refine ⟨by omega, hInject,
    hasNondegenerateEdges_of_injective _ (by omega) hInject, ?_, ?_⟩
  · intro j k hjk
    by_cases hj : j = Fin.last n
    · subst j
      exact edgeSet_eraseVertex_last_last_inter F hF hflat k hjk.symm
    by_cases hk : k = Fin.last n
    · subst k
      rw [Set.inter_comm
          ((eraseVertex F (Fin.last (n + 1))).edgeSet ℝ j),
        Set.inter_comm
          (edgeEndpoints (eraseVertex F (Fin.last (n + 1))) j)]
      exact edgeSet_eraseVertex_last_last_inter F hF hflat j hj
    exact edgeSet_eraseVertex_last_inter_of_ne_last F hF j k hj hk hjk
  · rw [signedArea_eraseVertex_eq_of_det_eq_zero F
      (Fin.last (n + 1)) hdet]
    exact hF.2.2.2.2

/-- For an interior deletion, every new edge except the shortcut is exactly
the old edge at its `succAbove` image. -/
theorem edgeSet_eraseVertex_interior_eq {n : ℕ}
    (F : Polygon E (n + 2)) (i : Fin (n + 2))
    (hi0 : i ≠ 0) (hilast : i ≠ Fin.last (n + 1))
    (j : Fin (n + 1)) (hj : j ≠ i.pred hi0) :
    (eraseVertex F i).edgeSet ℝ j = F.edgeSet ℝ (i.succAbove j) := by
  simp only [Polygon.edgeSet, affineSegment_eq_segment, eraseVertex_apply]
  rw [succAbove_finRotate_of_interior_ne_pred i hi0 hilast j hj]

/-- Endpoint counterpart of `edgeSet_eraseVertex_interior_eq`. -/
theorem edgeEndpoints_eraseVertex_interior_eq {n : ℕ}
    (F : Polygon E (n + 2)) (i : Fin (n + 2))
    (hi0 : i ≠ 0) (hilast : i ≠ Fin.last (n + 1))
    (j : Fin (n + 1)) (hj : j ≠ i.pred hi0) :
    edgeEndpoints (eraseVertex F i) j =
      edgeEndpoints F (i.succAbove j) := by
  simp only [edgeEndpoints, eraseVertex_apply]
  rw [succAbove_finRotate_of_interior_ne_pred i hi0 hilast j hj]

/-- The interior-deletion shortcut is the union of the two old incident
edges at a flat vertex. -/
theorem edgeSet_eraseVertex_interior_pred_eq_union_of_wbtw {n : ℕ}
    (F : Polygon E (n + 2)) (i : Fin (n + 2))
    (hi0 : i ≠ 0) (hilast : i ≠ Fin.last (n + 1))
    (hflat : Wbtw ℝ (F ((finRotate (n + 2)).symm i)) (F i)
      (F (finRotate (n + 2) i))) :
    (eraseVertex F i).edgeSet ℝ (i.pred hi0) =
      F.edgeSet ℝ ((finRotate (n + 2)).symm i) ∪ F.edgeSet ℝ i := by
  have hpred : i.succAbove (i.pred hi0) =
      (finRotate (n + 2)).symm i :=
    (finRotate_symm_eq_succAbove_pred i hi0).symm
  have hshortcut : i.succAbove (finRotate (n + 1) (i.pred hi0)) =
      finRotate (n + 2) i := succAbove_finRotate_pred i hi0 hilast
  simp only [Polygon.edgeSet, affineSegment_eq_segment, eraseVertex_apply,
    hpred, hshortcut, Equiv.apply_symm_apply]
  exact (segment_union_segment_eq_of_wbtw _ _ _ hflat).symm

/-- Endpoint form of the interior-deletion shortcut. -/
theorem edgeEndpoints_eraseVertex_interior_pred {n : ℕ}
    (F : Polygon E (n + 2)) (i : Fin (n + 2))
    (hi0 : i ≠ 0) (hilast : i ≠ Fin.last (n + 1)) :
    edgeEndpoints (eraseVertex F i) (i.pred hi0) =
      ({F ((finRotate (n + 2)).symm i),
        F (finRotate (n + 2) i)} : Set E) := by
  have hpred : i.succAbove (i.pred hi0) =
      (finRotate (n + 2)).symm i :=
    (finRotate_symm_eq_succAbove_pred i hi0).symm
  have hshortcut : i.succAbove (finRotate (n + 1) (i.pred hi0)) =
      finRotate (n + 2) i := succAbove_finRotate_pred i hi0 hilast
  simp only [edgeEndpoints, eraseVertex_apply, hpred, hshortcut]

/-- The interior-deletion shortcut has exactly the permitted endpoint
intersection with every retained edge. -/
theorem edgeSet_eraseVertex_interior_pred_inter {n : ℕ}
    (F : Polygon E (n + 2)) (hF : IsSimplePositiveCycle F)
    (i : Fin (n + 2)) (hi0 : i ≠ 0)
    (hilast : i ≠ Fin.last (n + 1))
    (hflat : Wbtw ℝ (F ((finRotate (n + 2)).symm i)) (F i)
      (F (finRotate (n + 2) i)))
    (j : Fin (n + 1)) (hj : j ≠ i.pred hi0) :
    (eraseVertex F i).edgeSet ℝ (i.pred hi0) ∩
        (eraseVertex F i).edgeSet ℝ j =
      edgeEndpoints (eraseVertex F i) (i.pred hi0) ∩
        edgeEndpoints (eraseVertex F i) j := by
  let p : Fin (n + 1) := i.pred hi0
  let a : Fin (n + 2) := (finRotate (n + 2)).symm i
  let c : Fin (n + 2) := finRotate (n + 2) i
  let k : Fin (n + 2) := i.succAbove j
  have hpred : i.succAbove p = a :=
    (finRotate_symm_eq_succAbove_pred i hi0).symm
  have hnext : finRotate (n + 2) k =
      i.succAbove (finRotate (n + 1) j) := by
    exact (succAbove_finRotate_of_interior_ne_pred i hi0 hilast j hj).symm
  have hak : a ≠ k := by
    rw [← hpred]
    exact (show Function.Injective i.succAbove from
      Fin.succAbove_right_injective).ne hj.symm
  have hik : i ≠ k := Fin.ne_succAbove i j
  have hiNext : i ≠ finRotate (n + 2) k := by
    rw [hnext]
    exact Fin.ne_succAbove i _
  have hInject := hF.2.1
  have hqu : F i ≠ F k := hInject.ne hik
  have hqv : F i ≠ F (finRotate (n + 2) k) := hInject.ne hiNext
  have hleft := hF.2.2.2.1 a k hak
  have hright := hF.2.2.2.1 i k hik
  simp only [Polygon.edgeSet, affineSegment_eq_segment, edgeEndpoints, a,
    c, k, Equiv.apply_symm_apply] at hleft hright
  have hinter := union_adjacent_inter_eq_shortcut_endpoints_inter
    (F a) (F i) (F c) (F k) (F (finRotate (n + 2) k))
    hqu hqv hleft hright
  rw [show i.pred hi0 = p by rfl,
    edgeSet_eraseVertex_interior_pred_eq_union_of_wbtw
      F i hi0 hilast hflat,
    edgeSet_eraseVertex_interior_eq F i hi0 hilast j hj,
    edgeEndpoints_eraseVertex_interior_pred F i hi0 hilast,
    edgeEndpoints_eraseVertex_interior_eq F i hi0 hilast j hj]
  simpa only [Polygon.edgeSet, affineSegment_eq_segment, edgeEndpoints, a,
    c, k, Equiv.apply_symm_apply] using hinter

/-- Two retained edges after an interior deletion inherit their exact
intersection law. -/
theorem edgeSet_eraseVertex_interior_inter_of_ne_pred {n : ℕ}
    (F : Polygon E (n + 2)) (hF : IsSimplePositiveCycle F)
    (i : Fin (n + 2)) (hi0 : i ≠ 0)
    (hilast : i ≠ Fin.last (n + 1))
    (j k : Fin (n + 1)) (hj : j ≠ i.pred hi0)
    (hk : k ≠ i.pred hi0) (hjk : j ≠ k) :
    (eraseVertex F i).edgeSet ℝ j ∩ (eraseVertex F i).edgeSet ℝ k =
      edgeEndpoints (eraseVertex F i) j ∩
        edgeEndpoints (eraseVertex F i) k := by
  rw [edgeSet_eraseVertex_interior_eq F i hi0 hilast j hj,
    edgeSet_eraseVertex_interior_eq F i hi0 hilast k hk,
    edgeEndpoints_eraseVertex_interior_eq F i hi0 hilast j hj,
    edgeEndpoints_eraseVertex_interior_eq F i hi0 hilast k hk]
  exact hF.2.2.2.1 (i.succAbove j) (i.succAbove k)
    ((show Function.Injective i.succAbove from
      Fin.succAbove_right_injective).ne hjk)

/-- Deleting a determinant-zero non-wrap vertex preserves the entire exact
simple-positive-cycle structure. -/
theorem eraseVertex_interior_isSimplePositiveCycle_of_flat {n : ℕ}
    (F : Polygon E (n + 2)) (hcard : 4 ≤ n + 2)
    (hF : IsSimplePositiveCycle F) (i : Fin (n + 2))
    (hi0 : i ≠ 0) (hilast : i ≠ Fin.last (n + 1))
    (hdet : triangleFaceDet F (earTriple i) = 0) :
    IsSimplePositiveCycle (eraseVertex F i) := by
  have hsbtw := flat_ear_sbtw F hcard hF i hdet
  have hflat := hsbtw.wbtw
  have hInject : Function.Injective (eraseVertex F i).vertices :=
    hF.2.1.comp Fin.succAbove_right_injective
  refine ⟨by omega, hInject,
    hasNondegenerateEdges_of_injective _ (by omega) hInject, ?_, ?_⟩
  · intro j k hjk
    by_cases hj : j = i.pred hi0
    · subst j
      exact edgeSet_eraseVertex_interior_pred_inter
        F hF i hi0 hilast hflat k hjk.symm
    by_cases hk : k = i.pred hi0
    · subst k
      rw [Set.inter_comm ((eraseVertex F i).edgeSet ℝ j),
        Set.inter_comm (edgeEndpoints (eraseVertex F i) j)]
      exact edgeSet_eraseVertex_interior_pred_inter
        F hF i hi0 hilast hflat j hj
    exact edgeSet_eraseVertex_interior_inter_of_ne_pred
      F hF i hi0 hilast j k hj hk hjk
  · rw [signedArea_eraseVertex_eq_of_det_eq_zero F i hdet]
    exact hF.2.2.2.2

/-- Uniform structural preservation under deletion of a zero-determinant
flat vertex. -/
theorem eraseVertex_isSimplePositiveCycle_of_flat {n : ℕ}
    (F : Polygon E (n + 2)) (hcard : 4 ≤ n + 2)
    (hF : IsSimplePositiveCycle F) (i : Fin (n + 2))
    (hdet : triangleFaceDet F (earTriple i) = 0) :
    IsSimplePositiveCycle (eraseVertex F i) := by
  by_cases hi0 : i = 0
  · subst i
    exact eraseVertex_zero_isSimplePositiveCycle_of_flat F hcard hF hdet
  by_cases hilast : i = Fin.last (n + 1)
  · subst i
    exact eraseVertex_last_isSimplePositiveCycle_of_flat F hcard hF hdet
  exact eraseVertex_interior_isSimplePositiveCycle_of_flat
    F hcard hF i hi0 hilast hdet

/-- A selected determinant-zero vertex supplies every field of the exact
positive-ear-removal certificate. -/
theorem positiveEarRemoval_of_flat {n : ℕ}
    (F : Polygon E (n + 2)) (hcard : 4 ≤ n + 2)
    (hF : IsSimplePositiveCycle F) (i : Fin (n + 2))
    (hdet : triangleFaceDet F (earTriple i) = 0) :
    Nonempty (PositiveEarRemoval F) := by
  have hsbtw := flat_ear_sbtw F hcard hF i hdet
  refine ⟨{
    ear := i
    remaining_isSimplePositiveCycle :=
      eraseVertex_isSimplePositiveCycle_of_flat F hcard hF i hdet
    earDet_nonneg := by rw [hdet]
    cover := enclosedRegion_eq_union_triangleFace_of_wbtw F i hsbtw.wbtw
    aeDisjoint := AEDisjoint.of_null_right (by
      rw [triangleFace,
        PlanarArea.volume_convexHull_triangle_degenerate]
      exact hdet)
    signedArea_eq := signedArea_eraseVertex F i }⟩

/-- The entire flat branch of the frozen B95 statement, in its original
`n + 1` indexing. -/
theorem exists_positiveEarRemoval_of_exists_flat {n : ℕ}
    (F : Polygon E (n + 1)) (hcard : 4 ≤ n + 1)
    (hF : IsSimplePositiveCycle F)
    (hflat : ∃ i : Fin (n + 1),
      triangleFaceDet F (earTriple i) = 0) :
    Nonempty (PositiveEarRemoval F) := by
  obtain ⟨i, hi⟩ := hflat
  have hn : 0 < n := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact positiveEarRemoval_of_flat F hcard hF i hi

/-! ## Reusable strict-diagonal structural lemmas -/

/-- At deletion index zero, an open shortcut disjoint from every old edge has
the exact permitted intersection with each retained new edge. -/
theorem edgeSet_eraseVertex_zero_last_inter_of_diagonal {n : ℕ}
    (F : Polygon E (n + 2)) (hF : IsSimplePositiveCycle F)
    (hdiag : ∀ k : Fin (n + 2),
      Disjoint (openSegment ℝ (F (Fin.last (n + 1))) (F 1))
        (F.edgeSet ℝ k))
    (j : Fin (n + 1)) (hj : j ≠ Fin.last n) :
    (eraseVertex F 0).edgeSet ℝ (Fin.last n) ∩
        (eraseVertex F 0).edgeSet ℝ j =
      edgeEndpoints (eraseVertex F 0) (Fin.last n) ∩
        edgeEndpoints (eraseVertex F 0) j := by
  have hlastSucc : (Fin.last n).succ = Fin.last (n + 1) := by
    apply Fin.ext
    simp
  have hlastj : (Fin.last (n + 1)) ≠ j.succ := by
    intro h
    apply hj
    apply Fin.succ_injective
    rw [hlastSucc]
    exact h.symm
  have hzeroj : (0 : Fin (n + 2)) ≠ j.succ :=
    (Fin.succ_ne_zero j).symm
  have hinter :=
    segment_inter_edge_eq_endpoints_inter_of_disjoint_openSegment
      F hF.2.2.2.1 (F (Fin.last (n + 1))) (F 1)
      (Fin.last (n + 1)) 0 j.succ
      (by simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          finRotate_last]
        using left_mem_segment ℝ (F (Fin.last (n + 1))) (F 0))
      (by simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          finRotate_apply_zero]
        using right_mem_segment ℝ (F 0) (F 1))
      hlastj hzeroj (hdiag j.succ)
  rw [edgeSet_eraseVertex_zero_eq F j hj,
    edgeEndpoints_eraseVertex_zero_last F,
    edgeEndpoints_eraseVertex_zero_eq F j hj]
  simpa only [Polygon.edgeSet, affineSegment_eq_segment,
    eraseVertex_zero_apply, finRotate_last, hlastSucc,
    Fin.succ_zero_eq_one] using hinter

/-- Structural preservation at deletion index zero from a genuine internal
open diagonal and a separately supplied positive orientation of the
remainder. -/
theorem eraseVertex_zero_isSimplePositiveCycle_of_diagonal {n : ℕ}
    (F : Polygon E (n + 2)) (hcard : 4 ≤ n + 2)
    (hF : IsSimplePositiveCycle F)
    (hdiag : ∀ k : Fin (n + 2),
      Disjoint (openSegment ℝ (F (Fin.last (n + 1))) (F 1))
        (F.edgeSet ℝ k))
    (harea : 0 < signedArea (eraseVertex F 0)) :
    IsSimplePositiveCycle (eraseVertex F 0) := by
  have hInject : Function.Injective (eraseVertex F 0).vertices :=
    hF.2.1.comp Fin.succAbove_right_injective
  refine ⟨by omega, hInject,
    hasNondegenerateEdges_of_injective _ (by omega) hInject, ?_, harea⟩
  intro j k hjk
  by_cases hj : j = Fin.last n
  · subst j
    exact edgeSet_eraseVertex_zero_last_inter_of_diagonal F hF hdiag k
      hjk.symm
  by_cases hk : k = Fin.last n
  · subst k
    rw [Set.inter_comm ((eraseVertex F 0).edgeSet ℝ j),
      Set.inter_comm (edgeEndpoints (eraseVertex F 0) j)]
    exact edgeSet_eraseVertex_zero_last_inter_of_diagonal F hF hdiag j hj
  exact edgeSet_eraseVertex_zero_inter_of_ne_last F hF j k hj hk hjk

/-- Last-index counterpart of
`edgeSet_eraseVertex_zero_last_inter_of_diagonal`. -/
theorem edgeSet_eraseVertex_last_last_inter_of_diagonal {n : ℕ}
    (F : Polygon E (n + 2)) (hF : IsSimplePositiveCycle F)
    (hdiag : ∀ k : Fin (n + 2),
      Disjoint (openSegment ℝ (F (Fin.last n).castSucc) (F 0))
        (F.edgeSet ℝ k))
    (j : Fin (n + 1)) (hj : j ≠ Fin.last n) :
    (eraseVertex F (Fin.last (n + 1))).edgeSet ℝ (Fin.last n) ∩
        (eraseVertex F (Fin.last (n + 1))).edgeSet ℝ j =
      edgeEndpoints (eraseVertex F (Fin.last (n + 1))) (Fin.last n) ∩
        edgeEndpoints (eraseVertex F (Fin.last (n + 1))) j := by
  have hpredj : (Fin.last n).castSucc ≠ j.castSucc :=
    (Fin.castSucc_injective _).ne hj.symm
  have hlastj : (Fin.last (n + 1)) ≠ j.castSucc :=
    (Fin.castSucc_ne_last j).symm
  have hinter :=
    segment_inter_edge_eq_endpoints_inter_of_disjoint_openSegment
      F hF.2.2.2.1 (F (Fin.last n).castSucc) (F 0)
      (Fin.last n).castSucc (Fin.last (n + 1)) j.castSucc
      (by
        simpa only [Polygon.edgeSet, affineSegment_eq_segment] using
          (left_mem_segment ℝ (F (Fin.last n).castSucc)
            (F (finRotate (n + 2) (Fin.last n).castSucc))))
      (by simpa only [Polygon.edgeSet, affineSegment_eq_segment,
          finRotate_last]
        using right_mem_segment ℝ (F (Fin.last (n + 1))) (F 0))
      hpredj hlastj (hdiag j.castSucc)
  rw [edgeSet_eraseVertex_last_eq F j hj,
    edgeEndpoints_eraseVertex_last_last F,
    edgeEndpoints_eraseVertex_last_eq F j hj]
  simpa only [Polygon.edgeSet, affineSegment_eq_segment,
    eraseVertex_last_apply, finRotate_last, Fin.castSucc_zero] using hinter

/-- Structural preservation at the cyclic last index from a genuine internal
open diagonal and a positive remainder orientation. -/
theorem eraseVertex_last_isSimplePositiveCycle_of_diagonal {n : ℕ}
    (F : Polygon E (n + 2)) (hcard : 4 ≤ n + 2)
    (hF : IsSimplePositiveCycle F)
    (hdiag : ∀ k : Fin (n + 2),
      Disjoint (openSegment ℝ (F (Fin.last n).castSucc) (F 0))
        (F.edgeSet ℝ k))
    (harea : 0 < signedArea
      (eraseVertex F (Fin.last (n + 1)))) :
    IsSimplePositiveCycle (eraseVertex F (Fin.last (n + 1))) := by
  have hInject : Function.Injective
      (eraseVertex F (Fin.last (n + 1))).vertices :=
    hF.2.1.comp Fin.succAbove_right_injective
  refine ⟨by omega, hInject,
    hasNondegenerateEdges_of_injective _ (by omega) hInject, ?_, harea⟩
  intro j k hjk
  by_cases hj : j = Fin.last n
  · subst j
    exact edgeSet_eraseVertex_last_last_inter_of_diagonal F hF hdiag k
      hjk.symm
  by_cases hk : k = Fin.last n
  · subst k
    rw [Set.inter_comm
        ((eraseVertex F (Fin.last (n + 1))).edgeSet ℝ j),
      Set.inter_comm
        (edgeEndpoints (eraseVertex F (Fin.last (n + 1))) j)]
    exact edgeSet_eraseVertex_last_last_inter_of_diagonal F hF hdiag j hj
  exact edgeSet_eraseVertex_last_inter_of_ne_last F hF j k hj hk hjk

/-- Interior-index counterpart of the strict shortcut intersection lemma. -/
theorem edgeSet_eraseVertex_interior_pred_inter_of_diagonal {n : ℕ}
    (F : Polygon E (n + 2)) (hF : IsSimplePositiveCycle F)
    (i : Fin (n + 2)) (hi0 : i ≠ 0)
    (hilast : i ≠ Fin.last (n + 1))
    (hdiag : ∀ k : Fin (n + 2),
      Disjoint
        (openSegment ℝ (F ((finRotate (n + 2)).symm i))
          (F (finRotate (n + 2) i)))
        (F.edgeSet ℝ k))
    (j : Fin (n + 1)) (hj : j ≠ i.pred hi0) :
    (eraseVertex F i).edgeSet ℝ (i.pred hi0) ∩
        (eraseVertex F i).edgeSet ℝ j =
      edgeEndpoints (eraseVertex F i) (i.pred hi0) ∩
        edgeEndpoints (eraseVertex F i) j := by
  let p : Fin (n + 1) := i.pred hi0
  let a : Fin (n + 2) := (finRotate (n + 2)).symm i
  let c : Fin (n + 2) := finRotate (n + 2) i
  let k : Fin (n + 2) := i.succAbove j
  have hpred : i.succAbove p = a :=
    (finRotate_symm_eq_succAbove_pred i hi0).symm
  have hak : a ≠ k := by
    rw [← hpred]
    exact (show Function.Injective i.succAbove from
      Fin.succAbove_right_injective).ne hj.symm
  have hik : i ≠ k := Fin.ne_succAbove i j
  have hinter :=
    segment_inter_edge_eq_endpoints_inter_of_disjoint_openSegment
      F hF.2.2.2.1 (F a) (F c) a i k
      (by simpa only [Polygon.edgeSet, affineSegment_eq_segment, a,
          Equiv.apply_symm_apply]
        using left_mem_segment ℝ (F a) (F (finRotate (n + 2) a)))
      (by simpa only [Polygon.edgeSet, affineSegment_eq_segment, c]
        using right_mem_segment ℝ (F i) (F c))
      hak hik (hdiag k)
  rw [show i.pred hi0 = p by rfl,
    edgeSet_eraseVertex_interior_eq F i hi0 hilast j hj,
    edgeEndpoints_eraseVertex_interior_pred F i hi0 hilast,
    edgeEndpoints_eraseVertex_interior_eq F i hi0 hilast j hj]
  have hshortcut : i.succAbove (finRotate (n + 1) p) = c :=
    succAbove_finRotate_pred i hi0 hilast
  simpa only [Polygon.edgeSet, affineSegment_eq_segment, eraseVertex_apply,
    hpred, hshortcut, edgeEndpoints, a, c, k] using hinter

/-- Structural preservation at a non-wrap index from a genuine internal open
diagonal and a positive remainder orientation. -/
theorem eraseVertex_interior_isSimplePositiveCycle_of_diagonal {n : ℕ}
    (F : Polygon E (n + 2)) (hcard : 4 ≤ n + 2)
    (hF : IsSimplePositiveCycle F) (i : Fin (n + 2))
    (hi0 : i ≠ 0) (hilast : i ≠ Fin.last (n + 1))
    (hdiag : ∀ k : Fin (n + 2),
      Disjoint
        (openSegment ℝ (F ((finRotate (n + 2)).symm i))
          (F (finRotate (n + 2) i)))
        (F.edgeSet ℝ k))
    (harea : 0 < signedArea (eraseVertex F i)) :
    IsSimplePositiveCycle (eraseVertex F i) := by
  have hInject : Function.Injective (eraseVertex F i).vertices :=
    hF.2.1.comp Fin.succAbove_right_injective
  refine ⟨by omega, hInject,
    hasNondegenerateEdges_of_injective _ (by omega) hInject, ?_, harea⟩
  intro j k hjk
  by_cases hj : j = i.pred hi0
  · subst j
    exact edgeSet_eraseVertex_interior_pred_inter_of_diagonal
      F hF i hi0 hilast hdiag k hjk.symm
  by_cases hk : k = i.pred hi0
  · subst k
    rw [Set.inter_comm ((eraseVertex F i).edgeSet ℝ j),
      Set.inter_comm (edgeEndpoints (eraseVertex F i) j)]
    exact edgeSet_eraseVertex_interior_pred_inter_of_diagonal
      F hF i hi0 hilast hdiag j hj
  exact edgeSet_eraseVertex_interior_inter_of_ne_pred
    F hF i hi0 hilast j k hj hk hjk

/-- Uniform structural strict-diagonal deletion lemma.  The topological
selector supplies `hdiag`; the shared orientation layer supplies `harea`. -/
theorem eraseVertex_isSimplePositiveCycle_of_diagonal {n : ℕ}
    (F : Polygon E (n + 2)) (hcard : 4 ≤ n + 2)
    (hF : IsSimplePositiveCycle F) (i : Fin (n + 2))
    (hdiag : ∀ k : Fin (n + 2),
      Disjoint
        (openSegment ℝ (F ((finRotate (n + 2)).symm i))
          (F (finRotate (n + 2) i)))
        (F.edgeSet ℝ k))
    (harea : 0 < signedArea (eraseVertex F i)) :
    IsSimplePositiveCycle (eraseVertex F i) := by
  by_cases hi0 : i = 0
  · subst i
    have hpred : (finRotate (n + 2)).symm (0 : Fin (n + 2)) =
        Fin.last (n + 1) := by
      apply (finRotate (n + 2)).injective
      simp
    apply eraseVertex_zero_isSimplePositiveCycle_of_diagonal
      F hcard hF
    · simpa only [hpred, finRotate_apply_zero] using hdiag
    · exact harea
  by_cases hilast : i = Fin.last (n + 1)
  · subst i
    have hpred : (finRotate (n + 2)).symm (Fin.last (n + 1)) =
        (Fin.last n).castSucc := by
      apply (finRotate (n + 2)).injective
      simp
    apply eraseVertex_last_isSimplePositiveCycle_of_diagonal
      F hcard hF
    · simpa only [hpred, finRotate_last] using hdiag
    · exact harea
  exact eraseVertex_interior_isSimplePositiveCycle_of_diagonal
    F hcard hF i hi0 hilast hdiag harea

/-- A determinant-zero indexed ear triangle is literally volume-null. -/
theorem volume_triangleFace_eq_zero_of_det_eq_zero {n : ℕ}
    (F : Polygon E n) (t : Fin n × Fin n × Fin n)
    (hdet : triangleFaceDet F t = 0) :
    volume (triangleFace F t) = 0 := by
  rw [triangleFace, PlanarArea.volume_convexHull_triangle_degenerate]
  exact hdet

/-- Consequently a determinant-zero ear is almost disjoint from every set;
no topology or measurability premise is needed for this certificate field. -/
theorem aeDisjoint_triangleFace_of_det_eq_zero {n : ℕ}
    (F : Polygon E n) (t : Fin n × Fin n × Fin n)
    (s : Set E) (hdet : triangleFaceDet F t = 0) :
    MeasureTheory.AEDisjoint volume s (triangleFace F t) := by
  exact AEDisjoint.of_null_right
    (volume_triangleFace_eq_zero_of_det_eq_zero F t hdet)

/-- Every closed planar segment is volume-null, derived from the already
formalized determinant formula rather than from a generic dimension API. -/
theorem volume_segment_eq_zero (a b : E) :
    volume (segment ℝ a b) = 0 := by
  rw [← convexHull_pair]
  have hset : ({a, b} : Set E) = {a, a, b} := by simp
  rw [hset]
  exact PlanarArea.volume_convexHull_triangle_degenerate a a b (by
    simp [PlanarArea.det2])

/-- Exact overlap on (or merely contained in) the shortcut segment is enough
for the strict-ear `AEDisjoint` field. -/
theorem aeDisjoint_of_inter_subset_segment (s t : Set E) (a b : E)
    (hinter : s ∩ t ⊆ segment ℝ a b) :
    MeasureTheory.AEDisjoint volume s t := by
  exact measure_mono_null hinter (volume_segment_eq_zero a b)

/-! ## Exact conditional completion at the two cyclic wraps -/

/-- Once the four genuinely geometric/topological facts are supplied at an
arbitrary cyclic index, all remaining fields of `PositiveEarRemoval` are
kernel-clean.  In particular the uniform `Fin.succAbove` shoelace algebra and
the planar-null overlap implication no longer belong to the topology
obligation. -/
theorem positiveEarRemoval_of_topology {n : ℕ}
    (F : Polygon E (n + 2)) (i : Fin (n + 2))
    (hremain : IsSimplePositiveCycle (eraseVertex F i))
    (hdet : 0 ≤ triangleFaceDet F (earTriple i))
    (hcover : enclosedRegion F =
      enclosedRegion (eraseVertex F i) ∪ triangleFace F (earTriple i))
    (hoverlap : enclosedRegion (eraseVertex F i) ∩
        triangleFace F (earTriple i) ⊆
      segment ℝ (F ((finRotate (n + 2)).symm i))
        (F (finRotate (n + 2) i))) :
    Nonempty (PositiveEarRemoval F) := by
  refine ⟨{
    ear := i
    remaining_isSimplePositiveCycle := hremain
    earDet_nonneg := hdet
    cover := hcover
    aeDisjoint := ?_
    signedArea_eq := signedArea_eraseVertex F i }⟩
  exact aeDisjoint_of_inter_subset_segment _ _ _ _ hoverlap

/-- Strict-ear completion directly in the vendored crosscut language.  The
finite selector supplies the open-diagonal edge disjointness and positive
corner determinant; the shared orientation layer supplies positivity of the
erased traversal; and the two side identifications are the only remaining
polygon-specific boundary bookkeeping.  The vendored crosscut theorem then
supplies both the literal closed cover and the exact shortcut overlap. -/
theorem positiveEarRemoval_of_crosscut_sides {n : ℕ}
    (F : Polygon E (n + 2)) (hcard : 4 ≤ n + 2)
    (hF : IsSimplePositiveCycle F) (i : Fin (n + 2))
    (hdiag : ∀ k : Fin (n + 2),
      Disjoint
        (openSegment ℝ (F ((finRotate (n + 2)).symm i))
          (F (finRotate (n + 2) i)))
        (F.edgeSet ℝ k))
    (harea : 0 < signedArea (eraseVertex F i))
    (hdet : 0 < triangleFaceDet F (earTriple i))
    (A₁ A₂ : Set E)
    (hcross : Schoenflies.IsCrosscut (F.boundary ℝ)
      (segment ℝ (F ((finRotate (n + 2)).symm i))
        (F (finRotate (n + 2) i)))
      (F ((finRotate (n + 2)).symm i))
      (F (finRotate (n + 2) i)))
    (hcut : Schoenflies.IsCutPair (F.boundary ℝ)
      (F ((finRotate (n + 2)).symm i))
      (F (finRotate (n + 2) i)) A₁ A₂)
    (hremainClosure : enclosedRegion (eraseVertex F i) =
      closure (Schoenflies.inside
        (A₁ ∪ segment ℝ (F ((finRotate (n + 2)).symm i))
          (F (finRotate (n + 2) i)))))
    (hearClosure : triangleFace F (earTriple i) =
      closure (Schoenflies.inside
        (A₂ ∪ segment ℝ (F ((finRotate (n + 2)).symm i))
          (F (finRotate (n + 2) i))))) :
    Nonempty (PositiveEarRemoval F) := by
  have hremain := eraseVertex_isSimplePositiveCycle_of_diagonal
    F hcard hF i hdiag harea
  have hsplit := closure_inside_eq_union_closure_sides hcross hcut
  rw [← hremainClosure, ← hearClosure] at hsplit
  have hcover : enclosedRegion F =
      enclosedRegion (eraseVertex F i) ∪ triangleFace F (earTriple i) :=
    (enclosedRegion_eq_closure_inside_of_isSimplePositiveCycle F hF).trans hsplit
  have hinter := closure_sides_inter_eq_crosscut hcross hcut
  rw [← hremainClosure, ← hearClosure] at hinter
  apply positiveEarRemoval_of_topology F i hremain hdet.le hcover
  rw [hinter]

/-- Once the four genuinely geometric/topological facts are supplied at old
index zero, all remaining fields of `PositiveEarRemoval` are kernel-clean.
In particular neither shoelace algebra nor almost-disjointness remains part
of the topology obligation. -/
theorem positiveEarRemoval_zero_of_topology {n : ℕ}
    (F : Polygon E (n + 2))
    (hremain : IsSimplePositiveCycle (eraseVertex F 0))
    (hdet : 0 ≤ triangleFaceDet F (earTriple (0 : Fin (n + 2))))
    (hcover : enclosedRegion F =
      enclosedRegion (eraseVertex F 0) ∪
        triangleFace F (earTriple (0 : Fin (n + 2))))
    (hoverlap : enclosedRegion (eraseVertex F 0) ∩
        triangleFace F (earTriple (0 : Fin (n + 2))) ⊆
      segment ℝ (F ((finRotate (n + 2)).symm 0))
        (F (finRotate (n + 2) 0))) :
    Nonempty (PositiveEarRemoval F) := by
  refine ⟨{
    ear := 0
    remaining_isSimplePositiveCycle := hremain
    earDet_nonneg := hdet
    cover := hcover
    aeDisjoint := ?_
    signedArea_eq := signedArea_eraseVertex_zero F }⟩
  exact aeDisjoint_of_inter_subset_segment _ _ _ _ hoverlap

/-- Symmetric conditional completion at the old last index. -/
theorem positiveEarRemoval_last_of_topology {n : ℕ}
    (F : Polygon E (n + 2))
    (hremain : IsSimplePositiveCycle
      (eraseVertex F (Fin.last (n + 1))))
    (hdet : 0 ≤ triangleFaceDet F (earTriple (Fin.last (n + 1))))
    (hcover : enclosedRegion F =
      enclosedRegion (eraseVertex F (Fin.last (n + 1))) ∪
        triangleFace F (earTriple (Fin.last (n + 1))))
    (hoverlap : enclosedRegion (eraseVertex F (Fin.last (n + 1))) ∩
        triangleFace F (earTriple (Fin.last (n + 1))) ⊆
      segment ℝ
        (F ((finRotate (n + 2)).symm (Fin.last (n + 1))))
        (F (finRotate (n + 2) (Fin.last (n + 1))))) :
    Nonempty (PositiveEarRemoval F) := by
  refine ⟨{
    ear := Fin.last (n + 1)
    remaining_isSimplePositiveCycle := hremain
    earDet_nonneg := hdet
    cover := hcover
    aeDisjoint := ?_
    signedArea_eq := signedArea_eraseVertex_last F }⟩
  exact aeDisjoint_of_inter_subset_segment _ _ _ _ hoverlap

/-! ## Trap-2 witness -/

/-- The exact four-or-more-vertex hypothesis package is inhabited. -/
example :
    ∃ (n : ℕ) (F : Polygon E (n + 1)),
      4 ≤ n + 1 ∧ IsSimplePositiveCycle F := by
  exact ⟨3, square, by norm_num, square_isSimplePositiveCycle⟩

end MathLab.PolygonRearrangement.PositiveEarRemovalProofScratch

#print axioms MathLab.PolygonRearrangement.PositiveEarRemovalProofScratch.signedArea_eraseVertex_zero
#print axioms MathLab.PolygonRearrangement.PositiveEarRemovalProofScratch.signedArea_eraseVertex_last
#print axioms MathLab.PolygonRearrangement.PositiveEarRemovalProofScratch.signedArea_eraseVertex_interior
#print axioms MathLab.PolygonRearrangement.PositiveEarRemovalProofScratch.signedArea_eraseVertex
#print axioms MathLab.PolygonRearrangement.PositiveEarRemovalProofScratch.enclosedRegion_eq_of_boundary_eq
#print axioms MathLab.PolygonRearrangement.PositiveEarRemovalProofScratch.aeDisjoint_of_inter_subset_segment
#print axioms MathLab.PolygonRearrangement.PositiveEarRemovalProofScratch.positiveEarRemoval_of_topology
#print axioms MathLab.PolygonRearrangement.PositiveEarRemovalProofScratch.positiveEarRemoval_zero_of_topology
#print axioms MathLab.PolygonRearrangement.PositiveEarRemovalProofScratch.positiveEarRemoval_last_of_topology
