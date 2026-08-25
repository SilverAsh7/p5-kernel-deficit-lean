/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonSupportCornerProofScratch
import MathLab.Geometry.PositiveEarStrictSelectorScratch
import MathLab.Geometry.PolygonSplitEarLiftScratch
import MathLab.Geometry.PolygonSplitOrientationScratch
import MathLab.Geometry.PolygonFinZModBridgeScratch

/-!
# Edge-avoiding ear induction

Every positively oriented `PrePolygon` has an ear avoiding the endpoints of
any prescribed boundary edge.  The induction cuts at an internal diagonal and
recurses on the child not containing the prescribed edge.  Avoiding the
child's closing diagonal makes the recursive ear an interior child vertex, so
the exact split-ear lemmas lift it back to the parent.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonEarInductionProofScratch

open PolygonDiagonalSplitScratch
open PolygonDirectionCoordinateScratch
open PolygonDirectionalLocalLeftScratch
open PolygonEarSelectorGeometryScratch
open PolygonFinZModBridgeScratch
open PolygonJordanBridgeScratch
open PolygonSplitEarLiftScratch
open PolygonSplitOrientationScratch
open PolygonSupportCornerProofScratch
open PositiveEarStrictSelectorScratch

/-- Every positive, locally-left polygon has an ear away from both endpoints
of any prescribed boundary edge. -/
theorem ear_avoiding :
    ∀ (m : ℕ) (P : Schoenflies.PrePolygon m),
      0 < prePolygonShoelace P →
      BoundaryInsideLocallyLeft P →
      ∀ e : ZMod (m + 3),
        ∃ i : ZMod (m + 3), IsEarVertex P i ∧ i ≠ e ∧ i ≠ e + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
      intro P hArea hLeft e
      let _ : NeZero (m + 3) := ⟨by omega⟩
      let _ : Fact (1 < m + 3) := ⟨by omega⟩
      obtain ⟨w, hwconv, hwe, hwe1⟩ :=
        exists_strictConvexCorner_avoiding_edge P hArea hLeft e
      rcases ear_or_internalDiagonal_at P w hwconv hLeft with hear |
          ⟨v, hdiag, _hvTriangle, hinside⟩
      · exact ⟨w, hear, hwe, hwe1⟩
      · have hdiag' := isDiagonal_symm hdiag
        obtain ⟨hAreaL, hAreaR⟩ :=
          splitPrePolygon_shoelace_pos P hdiag hinside hArea
        obtain ⟨hLeftL, hLeftR⟩ :=
          splitPrePolygon_boundaryInsideLocallyLeft P hdiag hinside hArea
        have hnLlt : splitParameter w v < m := by
          have hcard := split_card_lt P hdiag
          omega
        have hnRlt : splitParameter v w < m := by
          have hcard := split_card_lt P hdiag'
          omega
        have hwv : w ≠ v := hdiag.1
        have hwv0 : v - w ≠ 0 :=
          sub_ne_zero.mpr (Ne.symm hwv)
        have hsum : (v - w).val + (w - v).val = m + 3 := by
          rw [show w - v = -(v - w) by ring, ZMod.neg_val, if_neg hwv0]
          have hlt := ZMod.val_lt (v - w)
          omega
        have hpe1eq : (e + 1 - w).val = (e - w).val + 1 := by
          have hpene : (e - w).val ≠ m + 3 - 1 := by
            intro h
            apply hwe1
            have hsucc0 : (((m + 3 - 1 : ℕ) : ZMod (m + 3)) + 1) = 0 := by
              calc
                (((m + 3 - 1 : ℕ) : ZMod (m + 3)) + 1) =
                    ((m + 3 - 1 + 1 : ℕ) : ZMod (m + 3)) := by
                      push_cast
                      ring
                _ = ((m + 3 : ℕ) : ZMod (m + 3)) := by rfl
                _ = 0 := ZMod.natCast_self (m + 3)
            have hew : e - w = ((m + 3 - 1 : ℕ) : ZMod (m + 3)) := by
              rw [← ZMod.natCast_zmod_val (e - w), h]
            have hez : (e - w) + 1 = 0 := by
              rw [hew]
              exact hsucc0
            linear_combination -hez
          rw [show e + 1 - w = (e - w) + 1 by ring, ZMod.val_add,
            ZMod.val_one,
            Nat.mod_eq_of_lt (by
              have hlt := ZMod.val_lt (e - w)
              omega)]
        by_cases hcase : (e - w).val < (v - w).val
        · let closingR : ZMod (splitParameter v w + 3) :=
            ((splitParameter v w + 3 - 1 : ℕ) :
              ZMod (splitParameter v w + 3))
          obtain ⟨iR, hearR, hiRa, hiRb⟩ :=
            IH (splitParameter v w) hnRlt
              (splitPrePolygon P hdiag') hAreaR hLeftR closingR
          obtain ⟨hloR, hhiR⟩ :=
            zmod_val_interior_of_avoiding_closingEdge
              (N := splitParameter v w + 3) (by omega) iR hiRa hiRb
          have hP_ear :
              IsEarVertex P (liftSplitIndex (i := v) (j := w) iR) :=
            isEarVertex_of_reverseSplitInterior_of_localLeft
              P hdiag hinside iR hloR hhiR hearR hLeftR
          have hparamR := splitParameter_add_three
            (diagonal_span_two_le P hdiag')
          simp only [splitCount] at hparamR
          have hiRn : iR.val < m + 3 := by
            have hval := ZMod.val_lt iR
            have hcard := split_card_lt P hdiag'
            omega
          have hiRlt : iR.val < (w - v).val := by omega
          have hsumlt : (v - w).val + iR.val < m + 3 := by omega
          have hposR :
              (liftSplitIndex (i := v) (j := w) iR - w).val =
                (v - w).val + iR.val := by
            simp only [liftSplitIndex]
            rw [show v + ((iR.val : ℕ) : ZMod (m + 3)) - w =
                (v - w) + ((iR.val : ℕ) : ZMod (m + 3)) by ring,
              ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hiRn,
              Nat.mod_eq_of_lt hsumlt]
          refine ⟨liftSplitIndex (i := v) (j := w) iR, hP_ear, ?_, ?_⟩
          · intro hc
            have h :
                (liftSplitIndex (i := v) (j := w) iR - w).val =
                  (e - w).val := by rw [hc]
            rw [hposR] at h
            omega
          · intro hc
            have h :
                (liftSplitIndex (i := v) (j := w) iR - w).val =
                  (e + 1 - w).val := by rw [hc]
            rw [hposR, hpe1eq] at h
            omega
        · push Not at hcase
          let closingL : ZMod (splitParameter w v + 3) :=
            ((splitParameter w v + 3 - 1 : ℕ) :
              ZMod (splitParameter w v + 3))
          obtain ⟨iL, hearL, hiLa, hiLb⟩ :=
            IH (splitParameter w v) hnLlt
              (splitPrePolygon P hdiag) hAreaL hLeftL closingL
          obtain ⟨hloL, hhiL⟩ :=
            zmod_val_interior_of_avoiding_closingEdge
              (N := splitParameter w v + 3) (by omega) iL hiLa hiLb
          have hP_ear : IsEarVertex P (liftSplitIndex (i := w) (j := v) iL) :=
            isEarVertex_of_splitInterior_of_localLeft
              P hdiag hinside iL hloL hhiL hearL hLeftL
          have hparamL := splitParameter_add_three
            (diagonal_span_two_le P hdiag)
          simp only [splitCount] at hparamL
          have hiLn : iL.val < m + 3 := by
            have hval := ZMod.val_lt iL
            have hcard := split_card_lt P hdiag
            omega
          have hposL :
              (liftSplitIndex (i := w) (j := v) iL - w).val = iL.val := by
            simp only [liftSplitIndex]
            rw [show w + ((iL.val : ℕ) : ZMod (m + 3)) - w =
                ((iL.val : ℕ) : ZMod (m + 3)) by ring,
              ZMod.val_natCast, Nat.mod_eq_of_lt hiLn]
          refine ⟨liftSplitIndex (i := w) (j := v) iL, hP_ear, ?_, ?_⟩
          · intro hc
            have h :
                (liftSplitIndex (i := w) (j := v) iL - w).val =
                  (e - w).val := by rw [hc]
            rw [hposL] at h
            omega
          · intro hc
            have h :
                (liftSplitIndex (i := w) (j := v) iL - w).val =
                  (e + 1 - w).val := by rw [hc]
            rw [hposL, hpe1eq] at h
            omega

/-- Dropping the edge-avoidance witnesses gives an ordinary ear. -/
theorem exists_ear {m : ℕ} (P : Schoenflies.PrePolygon m)
    (hArea : 0 < prePolygonShoelace P)
    (hLeft : BoundaryInsideLocallyLeft P) :
    ∃ i : ZMod (m + 3), IsEarVertex P i := by
  obtain ⟨i, hi, _, _⟩ := ear_avoiding m P hArea hLeft 0
  exact ⟨i, hi⟩

/-- Production-index form of ear existence for a polygon whose cardinality is
written as `m + 3`.  This is an exact representation bridge, not a weakened
replacement for the subsequent `PositiveEarRemoval` packaging. -/
theorem exists_finEarVertex_of_isSimplePositiveCycle {m : ℕ}
    (F : Polygon E (m + 3)) (hF : IsSimplePositiveCycle F) :
    ∃ i : Fin (m + 3), IsFinEarVertex F i := by
  let P := toPrePolygon F hF.2.1 hF.2.2.2.1
  have hPreArea : 0 < prePolygonShoelace P := by
    dsimp only [P]
    rw [prePolygonShoelace_toPrePolygon]
    exact hF.2.2.2.2
  have hPreLeft : BoundaryInsideLocallyLeft P :=
    boundaryInsideLocallyLeft_of_shoelace_pos P hPreArea
  obtain ⟨k, hk⟩ := exists_ear P hPreArea hPreLeft
  refine ⟨zmodToFin k, ?_⟩
  apply (isEarVertex_toPrePolygon_iff
    F hF.2.1 hF.2.2.2.1 (zmodToFin k)).mp
  simpa only [finToZMod_zmodToFin] using hk

#print axioms ear_avoiding
#print axioms exists_ear
#print axioms exists_finEarVertex_of_isSimplePositiveCycle

end MathLab.PolygonRearrangement.PolygonEarInductionProofScratch
