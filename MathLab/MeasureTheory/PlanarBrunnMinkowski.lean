/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.External.HoBrunnMinkowski.BrunnMinkowski
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Planar Brunn--Minkowski statement layer

This file exposes the exact dimension-two Brunn--Minkowski interface needed
by `MathLab.P5.CapUnion`.  Its proof specializes the vendored, Apache-2.0
development of Jonathan Ho at pinned commit
`29768f8beeaf17295cdf3853d37da35d7e2b0a5f`.

The exponent is an `ENNReal.rpow` exponent.  Since `(2 : ℝ)⁻¹ = 1/2`, this
is the usual square-root form of Brunn--Minkowski in the Euclidean plane.
-/

open MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace MathLab.PlanarBrunnMinkowski

/-- The ambient Euclidean plane. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- Trap-2 witness: two genuine open planar balls simultaneously satisfy all
hypotheses of the planar Brunn--Minkowski statement. -/
example :
    (Metric.ball (0 : Point) 1).Nonempty ∧
      MeasurableSet (Metric.ball (0 : Point) 1) ∧
      (Metric.ball (0 : Point) 1).Nonempty ∧
      MeasurableSet (Metric.ball (0 : Point) 1) ∧
      MeasurableSet (Metric.ball (0 : Point) 1 + Metric.ball (0 : Point) 1) := by
  refine ⟨Metric.nonempty_ball.2 zero_lt_one, Metric.isOpen_ball.measurableSet,
    Metric.nonempty_ball.2 zero_lt_one, Metric.isOpen_ball.measurableSet, ?_⟩
  rw [ball_add_ball (by norm_num) (by norm_num)]
  exact Metric.isOpen_ball.measurableSet

/-- **Planar Brunn--Minkowski.**  For nonempty measurable planar sets whose
Minkowski sum is measurable, the square root of area is superadditive under
Minkowski addition. -/
theorem planar_brunn_minkowski
    {A B : Set Point}
    (hA_nonempty : A.Nonempty) (hA_measurable : MeasurableSet A)
    (hB_nonempty : B.Nonempty) (hB_measurable : MeasurableSet B)
    (hAB_measurable : MeasurableSet (A + B)) :
    volume A ^ (2 : ℝ)⁻¹ + volume B ^ (2 : ℝ)⁻¹ ≤
      volume (A + B) ^ (2 : ℝ)⁻¹ := by
  have h := MathLab.External.HoBrunnMinkowski.brunn_minkowski_euclideanSpace
    (d := 1) hA_nonempty hA_measurable hB_nonempty hB_measurable hAB_measurable
  norm_num at h ⊢
  exact h

end MathLab.PlanarBrunnMinkowski
