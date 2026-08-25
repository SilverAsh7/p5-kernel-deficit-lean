/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.ModelCurveRadialCutPairScratch
import MathLab.Geometry.PolygonAlternatingCrosscutScratch

/-!
# Disjoint radial crosscuts do not alternate

This module is the geometric consumer of the finite cyclic-alternation
predicate.  A strict increasing enumeration by principal argument identifies
the two complementary model-square boundary arcs.  The Jordan crosscut
theorem then excludes alternating endpoints for disjoint crosscuts.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonRadialCrosscutNoAlternationScratch

open ModelCurveRadialCutPairScratch
open PolygonCrosscutCyclicAdjacencyScratch
open PolygonAlternatingCrosscutScratch

/-- Two crosscuts of the model square with disjoint carriers cannot have
alternating endpoint ranks in a strictly argument-sorted enumeration. -/
theorem not_finCyclicAlternates_of_disjoint_crosscuts {m : ℕ}
    (direction : Fin m → Circle) (enum : Fin m ≃ Fin m)
    (hEnum : StrictMono (fun r : Fin m =>
      Complex.arg (direction (enum.symm r))))
    {i q r s : Fin m} (hiq : direction i ≠ direction q)
    {P Q : Set E}
    (hP : Schoenflies.IsCrosscut Schoenflies.modelCurve P
      (circleToModel (direction i)) (circleToModel (direction q)))
    (hQ : Schoenflies.IsCrosscut Schoenflies.modelCurve Q
      (circleToModel (direction r)) (circleToModel (direction s)))
    (hPQ : Disjoint P Q) :
    ¬ finCyclicAlternates (enum i) (enum q) (enum r) (enum s) := by
  intro hAlt
  let Aiq : Set E := modelArc (direction i) (direction q)
  let Aqi : Set E := modelArc (direction q) (direction i)
  have hcut : Schoenflies.IsCutPair Schoenflies.modelCurve
      (circleToModel (direction i)) (circleToModel (direction q)) Aiq Aqi := by
    simpa only [Aiq, Aqi] using isCutPair_modelArc hiq
  have hdisjoint : ¬ (Q ∩ P).Nonempty := by
    intro hnonempty
    obtain ⟨x, hxQ, hxP⟩ := hnonempty
    exact Set.disjoint_left.mp hPQ hxP hxQ
  rcases hAlt with hForward | hReverse
  · have hrBetween : CircleStrictlyBetween
        (direction i) (direction q) (direction r) :=
      circleStrictlyBetween_of_finCyclicBetween direction enum hEnum hiq
        hForward.1
    have hsBetween : CircleStrictlyBetween
        (direction q) (direction i) (direction s) :=
      circleStrictlyBetween_of_finCyclicBetween direction enum hEnum hiq.symm
        hForward.2
    have hrSide : circleToModel (direction r) ∈ Aiq \ Aqi := by
      simpa only [Aiq, Aqi] using
        circleToModel_mem_diff_modelArc_of_strictlyBetween hiq hrBetween
    have hsSide : circleToModel (direction s) ∈ Aqi \ Aiq := by
      simpa only [Aiq, Aqi] using
        circleToModel_mem_diff_modelArc_of_strictlyBetween hiq.symm hsBetween
    apply hdisjoint
    exact hP.arc_inter_nonempty_of_alternating hcut hQ.arc hQ.sdiff_subset
      hrSide.1 hrSide.2 hsSide.1 hsSide.2
  · have hrBetween : CircleStrictlyBetween
        (direction q) (direction i) (direction r) :=
      circleStrictlyBetween_of_finCyclicBetween direction enum hEnum hiq.symm
        hReverse.2
    have hsBetween : CircleStrictlyBetween
        (direction i) (direction q) (direction s) :=
      circleStrictlyBetween_of_finCyclicBetween direction enum hEnum hiq
        hReverse.1
    have hrSide : circleToModel (direction r) ∈ Aqi \ Aiq := by
      simpa only [Aiq, Aqi] using
        circleToModel_mem_diff_modelArc_of_strictlyBetween hiq.symm hrBetween
    have hsSide : circleToModel (direction s) ∈ Aiq \ Aqi := by
      simpa only [Aiq, Aqi] using
        circleToModel_mem_diff_modelArc_of_strictlyBetween hiq hsBetween
    apply hdisjoint
    exact hP.arc_inter_nonempty_of_alternating hcut.symm hQ.arc hQ.sdiff_subset
      hrSide.1 hrSide.2 hsSide.1 hsSide.2

#print axioms not_finCyclicAlternates_of_disjoint_crosscuts

end MathLab.PolygonRearrangement.PolygonRadialCrosscutNoAlternationScratch
