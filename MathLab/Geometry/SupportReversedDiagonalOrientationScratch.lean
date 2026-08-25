/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonDirectionCoordinateScratch

/-!
# The strict crossing forced by a reversed support pairing

At a strict support minimum, two nearby cutpoints on a common height line
inherit a strict left-to-right order from the positive source corner.  If two
far endpoints are paired in the reverse hull-neighbour order, the two support
inequalities put those endpoints in the opposite order.  This file isolates
the resulting four strict orientation inequalities; the purely affine
open-segment crossing lemma is packaged separately.
-/

noncomputable section

namespace MathLab.PolygonRearrangement.SupportReversedDiagonalOrientationScratch

open PolygonDirectionCoordinateScratch

private theorem det2_eq_cross_directionCoords_sub (u : E)
    (hu : Schoenflies.Plane.IsDirection u) (a b p : E) :
    PlanarArea.det2 (a - p) (b - p) =
      PolygonWindingOrientationScratch.RealCycle.cross
        (directionCoords u a - directionCoords u p)
        (directionCoords u b - directionCoords u p) := by
  rw [← directionCoords_sub, ← directionCoords_sub,
    directionCoords_cross u hu]

/-- Cutting the two incident source edges at interior points preserves the
strict sign of the corner, with the incoming ray reversed. -/
theorem cutpointDet_neg_of_positiveCorner
    (vPrev p vNext xPrev xNext : E)
    (hxPrev : xPrev ∈ openSegment ℝ vPrev p)
    (hxNext : xNext ∈ openSegment ℝ p vNext)
    (hcorner : 0 < PlanarArea.det2 (p - vPrev) (vNext - p)) :
    PlanarArea.det2 (xPrev - p) (xNext - p) < 0 := by
  rcases hxPrev with ⟨a, b, ha, hb, hab, hxPrev⟩
  rcases hxNext with ⟨d, e, hd, he, hde, hxNext⟩
  have hPrevSub : xPrev - p = a • (vPrev - p) := by
    rw [← hxPrev]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.sub_apply]
    have hab' : b = 1 - a := by linarith
    rw [hab']
    ring
  have hNextSub : xNext - p = e • (vNext - p) := by
    rw [← hxNext]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.sub_apply]
    have hde' : d = 1 - e := by linarith
    rw [hde']
    ring
  rw [hPrevSub, hNextSub]
  have hscale :
      PlanarArea.det2 (a • (vPrev - p)) (e • (vNext - p)) =
        -(a * e) * PlanarArea.det2 (p - vPrev) (vNext - p) := by
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul,
      PiLp.sub_apply]
    ring
  rw [hscale]
  have hae : 0 < a * e := mul_pos ha he
  nlinarith [mul_pos hae hcorner]

/-- A same-level positively ordered near pair and reverse support inequalities
force the two corresponding diagonals to have strictly alternating endpoint
orientations. -/
theorem reversedSupport_diagonal_orientations
    (u p xPrev xNext qPrev qNext : E) (c : ℝ)
    (hu : Schoenflies.Plane.IsDirection u)
    (hpc : Schoenflies.hgt u p < c)
    (hxPrev : Schoenflies.hgt u xPrev = c)
    (hxNext : Schoenflies.hgt u xNext = c)
    (hqPrev : c < Schoenflies.hgt u qPrev)
    (hqNext : c < Schoenflies.hgt u qNext)
    (hcut : PlanarArea.det2 (xPrev - p) (xNext - p) < 0)
    (hRight : 0 ≤ PlanarArea.det2 (qPrev - p) (xNext - p))
    (hLeft : PlanarArea.det2 (qNext - p) (xPrev - p) ≤ 0) :
    PlanarArea.det2 (qPrev - xPrev) (xNext - xPrev) < 0 ∧
      0 < PlanarArea.det2 (qPrev - xPrev) (qNext - xPrev) ∧
      0 < PlanarArea.det2 (qNext - xNext) (xPrev - xNext) ∧
      PlanarArea.det2 (qNext - xNext) (qPrev - xNext) < 0 := by
  let P := directionCoords u p
  let A := directionCoords u xPrev
  let B := directionCoords u xNext
  let C := directionCoords u qPrev
  let D := directionCoords u qNext
  let delta : ℝ := c - P.2
  let xa : ℝ := A.1 - P.1
  let xb : ℝ := B.1 - P.1
  let xc : ℝ := C.1 - P.1
  let xd : ℝ := D.1 - P.1
  let yc : ℝ := C.2 - P.2
  let yd : ℝ := D.2 - P.2
  have hdelta : 0 < delta := by
    dsimp only [delta, P]
    simpa only [directionCoords_snd] using sub_pos.mpr hpc
  have hA2 : A.2 - P.2 = delta := by
    dsimp only [A, P, delta]
    simp only [directionCoords_snd, hxPrev]
  have hB2 : B.2 - P.2 = delta := by
    dsimp only [B, P, delta]
    simp only [directionCoords_snd, hxNext]
  have hyc : delta < yc := by
    dsimp only [delta, yc, C, P]
    simpa only [directionCoords_snd] using sub_lt_sub_right hqPrev _
  have hyd : delta < yd := by
    dsimp only [delta, yd, D, P]
    simpa only [directionCoords_snd] using sub_lt_sub_right hqNext _
  have hcut' : xa * delta - delta * xb < 0 := by
    rw [det2_eq_cross_directionCoords_sub u hu] at hcut
    simpa only [PolygonWindingOrientationScratch.RealCycle.cross,
      Prod.fst_sub, Prod.snd_sub, xa, xb, A, B, P, hA2, hB2] using hcut
  have hxab : xa < xb := by nlinarith
  have hRight' : 0 ≤ xc * delta - yc * xb := by
    rw [det2_eq_cross_directionCoords_sub u hu] at hRight
    simpa only [PolygonWindingOrientationScratch.RealCycle.cross,
      Prod.fst_sub, Prod.snd_sub, xb, xc, yc, B, C, P, hB2] using hRight
  have hLeft' : xd * delta - yd * xa ≤ 0 := by
    rw [det2_eq_cross_directionCoords_sub u hu] at hLeft
    simpa only [PolygonWindingOrientationScratch.RealCycle.cross,
      Prod.fst_sub, Prod.snd_sub, xa, xd, yd, A, D, P, hA2] using hLeft
  have hycPos : 0 < yc := hdelta.trans hyc
  have hydPos : 0 < yd := hdelta.trans hyd
  have hxbxa : 0 < xb - xa := sub_pos.mpr hxab
  have hycGap : 0 < yc - delta := sub_pos.mpr hyc
  have hydGap : 0 < yd - delta := sub_pos.mpr hyd
  have hCChord : xa * (yc - delta) < delta * (xc - xa) := by
    have hstrict : 0 < yc * (xb - xa) := mul_pos hycPos hxbxa
    nlinarith
  have hDChord : delta * (xd - xa) ≤ xa * (yd - delta) := by
    nlinarith
  have hDChordB : delta * (xd - xb) < xb * (yd - delta) := by
    have hstrict : 0 < yd * (xb - xa) := mul_pos hydPos hxbxa
    nlinarith
  have hCChordB : xb * (yc - delta) ≤ delta * (xc - xb) := by
    nlinarith
  have hACB :
      PlanarArea.det2 (qPrev - xPrev) (xNext - xPrev) < 0 := by
    rw [det2_eq_cross_directionCoords_sub u hu]
    have hA2' : B.2 - A.2 = 0 := by
      dsimp only [A, B]
      simp only [directionCoords_snd, hxPrev, hxNext, sub_self]
    have hC2 : C.2 - A.2 = yc - delta := by
      dsimp only [C, A, yc, delta, P]
      simp only [directionCoords_snd, hxPrev]
      ring
    have hB1 : B.1 - A.1 = xb - xa := by
      dsimp only [B, A, xb, xa, P]
      ring
    change (C.1 - A.1) * (B.2 - A.2) -
      (C.2 - A.2) * (B.1 - A.1) < 0
    rw [hA2', hC2, hB1]
    nlinarith
  have hACD :
      0 < PlanarArea.det2 (qPrev - xPrev) (qNext - xPrev) := by
    rw [det2_eq_cross_directionCoords_sub u hu]
    have hC1 : C.1 - A.1 = xc - xa := by
      dsimp only [C, A, xc, xa, P]
      ring
    have hD1 : D.1 - A.1 = xd - xa := by
      dsimp only [D, A, xd, xa, P]
      ring
    have hC2 : C.2 - A.2 = yc - delta := by
      dsimp only [C, A, yc, delta, P]
      simp only [directionCoords_snd, hxPrev]
      ring
    have hD2 : D.2 - A.2 = yd - delta := by
      dsimp only [D, A, yd, delta, P]
      simp only [directionCoords_snd, hxPrev]
      ring
    change (C.1 - A.1) * (D.2 - A.2) -
      (C.2 - A.2) * (D.1 - A.1) > 0
    rw [hC1, hD1, hC2, hD2]
    have hCScaled := mul_lt_mul_of_pos_right hCChord hydGap
    have hDScaled := mul_le_mul_of_nonneg_left hDChord hycGap.le
    have hMain :
        (yc - delta) * (delta * (xd - xa)) <
          delta * (xc - xa) * (yd - delta) := by
      calc
        (yc - delta) * (delta * (xd - xa)) ≤
            (yc - delta) * (xa * (yd - delta)) := hDScaled
        _ = xa * (yc - delta) * (yd - delta) := by ring
        _ < delta * (xc - xa) * (yd - delta) := hCScaled
    have hDeltaPos :
        0 < delta *
          ((xc - xa) * (yd - delta) - (yc - delta) * (xd - xa)) := by
      calc
        0 < delta * (xc - xa) * (yd - delta) -
            (yc - delta) * (delta * (xd - xa)) := sub_pos.mpr hMain
        _ = delta *
            ((xc - xa) * (yd - delta) -
              (yc - delta) * (xd - xa)) := by ring
    rcases mul_pos_iff.mp hDeltaPos with hPos | hNeg
    · exact hPos.2
    · exact False.elim ((not_lt_of_ge hdelta.le) hNeg.1)
  have hBDA :
      0 < PlanarArea.det2 (qNext - xNext) (xPrev - xNext) := by
    rw [det2_eq_cross_directionCoords_sub u hu]
    have hA2' : A.2 - B.2 = 0 := by
      dsimp only [A, B]
      simp only [directionCoords_snd, hxPrev, hxNext, sub_self]
    have hD2 : D.2 - B.2 = yd - delta := by
      dsimp only [D, B, yd, delta, P]
      simp only [directionCoords_snd, hxNext]
      ring
    have hA1 : A.1 - B.1 = xa - xb := by
      dsimp only [A, B, xa, xb, P]
      ring
    change (D.1 - B.1) * (A.2 - B.2) -
      (D.2 - B.2) * (A.1 - B.1) > 0
    rw [hA2', hD2, hA1]
    nlinarith
  have hBDC :
      PlanarArea.det2 (qNext - xNext) (qPrev - xNext) < 0 := by
    rw [det2_eq_cross_directionCoords_sub u hu]
    have hD1 : D.1 - B.1 = xd - xb := by
      dsimp only [D, B, xd, xb, P]
      ring
    have hC1 : C.1 - B.1 = xc - xb := by
      dsimp only [C, B, xc, xb, P]
      ring
    have hD2 : D.2 - B.2 = yd - delta := by
      dsimp only [D, B, yd, delta, P]
      simp only [directionCoords_snd, hxNext]
      ring
    have hC2 : C.2 - B.2 = yc - delta := by
      dsimp only [C, B, yc, delta, P]
      simp only [directionCoords_snd, hxNext]
      ring
    change (D.1 - B.1) * (C.2 - B.2) -
      (D.2 - B.2) * (C.1 - B.1) < 0
    rw [hD1, hC1, hD2, hC2]
    have hDScaled := mul_lt_mul_of_pos_right hDChordB hycGap
    have hCScaled := mul_le_mul_of_nonneg_left hCChordB hydGap.le
    have hMain :
        delta * (xd - xb) * (yc - delta) <
          (yd - delta) * (delta * (xc - xb)) := by
      calc
        delta * (xd - xb) * (yc - delta) <
            xb * (yd - delta) * (yc - delta) := hDScaled
        _ = (yd - delta) * (xb * (yc - delta)) := by ring
        _ ≤ (yd - delta) * (delta * (xc - xb)) := hCScaled
    have hDeltaNeg :
        delta *
          ((xd - xb) * (yc - delta) - (yd - delta) * (xc - xb)) < 0 := by
      calc
        delta *
            ((xd - xb) * (yc - delta) -
              (yd - delta) * (xc - xb)) =
            delta * (xd - xb) * (yc - delta) -
              (yd - delta) * (delta * (xc - xb)) := by ring
        _ < 0 := sub_neg.mpr hMain
    rcases mul_neg_iff.mp hDeltaNeg with hPosNeg | hNegPos
    · exact hPosNeg.2
    · exact False.elim ((not_lt_of_ge hdelta.le) hNegPos.1)
  exact ⟨hACB, hACD, hBDA, hBDC⟩

#print axioms reversedSupport_diagonal_orientations
#print axioms cutpointDet_neg_of_positiveCorner

end MathLab.PolygonRearrangement.SupportReversedDiagonalOrientationScratch
