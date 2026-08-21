/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import Mathlib

/-!
# P6 / B70 — scalar necessity certificates for the sorted `T2` cells

This file is the statement-first formalization of the load-bearing scalar
squeezes in §7 of `workspace/2026-08-18-P6-EQ3-T012-proof.md`.

The six nonnegative lengths of type `T2` are written `(A,b,c,P,Q,R)` after
the proof's two finite relabelings: the spokes satisfy `b ≥ c`, and the
three actual parallel labels satisfy `P ≥ Q ≥ R`.  The statements below
assume only the normalized scalar data, the relevant shortest-path cell, and
the particular route-score upper bounds `≤ 1/2` used in the informal proof.

This is **not** a formalization of a continuous metric graph, a diameter, the
exhaustiveness of the metric cells, restoration of the original labels, the
master/whisker sufficiency argument, or the full B70 classification.  Those
are separate formalization targets.  In particular, the score-cap hypotheses
here are inputs; deriving them from `D = 1/4` belongs to the missing metric
layer.

The statements below passed their statement-first audit before proof effort.
The six scalar certificates are now kernel-checked; the intentional scope
boundary from the audit remains unchanged.
-/

namespace MathLab.P6.EQ3T2Algebra

noncomputable section

/-- Sorted scalar data for `T2`: `a` is the loop `A`, `b,c` are the two
spokes, and `p,q,r` are the sorted parallel lengths `P,Q,R`. -/
structure SortedData where
  a : ℝ
  b : ℝ
  c : ℝ
  p : ℝ
  q : ℝ
  r : ℝ

/-- Nonnegative normalized data with the sorting conventions (7.1). -/
def Admissible (d : SortedData) : Prop :=
  0 ≤ d.a ∧ 0 ≤ d.b ∧ 0 ≤ d.c ∧
  0 ≤ d.p ∧ 0 ≤ d.q ∧ 0 ≤ d.r ∧
  d.c ≤ d.b ∧ d.r ≤ d.q ∧ d.q ≤ d.p ∧
  d.a + d.b + d.c + d.p + d.q + d.r = 1

/-- Cell I of (7.2), including both equality boundaries. -/
def CellI (d : SortedData) : Prop := d.r ≤ d.b + d.c ∧ d.b ≤ d.c + d.r

/-- Cell II of (7.2). -/
def CellII (d : SortedData) : Prop := d.b + d.c < d.r

/-- Cell III of (7.2). -/
def CellIII (d : SortedData) : Prop := d.c + d.r < d.b

/-! ## The exact scalar scores used in §7 -/

/-- `Q₀=A+P+b+c` in cells I and II. -/
def score0I_II (d : SortedData) : ℝ := d.a + d.p + d.b + d.c

/-- The parallel-pair score `Q_PQ=P+Q`. -/
def parallelScore (d : SortedData) : ℝ := d.p + d.q

/-- `Q₀=A+P+2c+R` in cell III, equation (7.9). -/
def score0III (d : SortedData) : ℝ := d.a + d.p + 2 * d.c + d.r

/-- `Q₁=b+P+min(c,R)` in cell III. -/
def score1III (d : SortedData) : ℝ := d.b + d.p + min d.c d.r

/-- The loop-to-long-spoke route score in cell III before `c=0` is known:
`A+b+d(0,1)=A+b+c+R`.  After the squeeze gives `c=0`, this is (7.15). -/
def loopLongSpokeScoreIII (d : SortedData) : ℝ := d.a + d.b + d.c + d.r

/-! ## Exact fallback identities -/

/-- Equation (7.3), after normalization: the excess of `2 Q₀` over one is
the sum of the three nonnegative cell-I terms. -/
theorem cellI_score_identity (d : SortedData) (hd : Admissible d) :
    2 * score0I_II d - 1 = d.a + (d.p - d.q) + (d.b + d.c - d.r) := by
  rcases hd with ⟨_, _, _, _, _, _, _, _, _, hsum⟩
  unfold score0I_II
  linarith

/-- The exact subtraction identity (7.6) used in cell II. -/
theorem cellII_fallback_identity (d : SortedData) (hd : Admissible d) :
    (2 * parallelScore d - 1) - 2 * (d.p - d.r) =
      (d.q + d.r) - score0I_II d := by
  rcases hd with ⟨_, _, _, _, _, _, _, _, _, hsum⟩
  unfold parallelScore score0I_II
  linarith

/-- The exact subtraction identity (7.10) used in cell III. -/
theorem cellIII_fallback_identity (d : SortedData) (hd : Admissible d) :
    (2 * score1III d - 1) -
        2 * (d.p - d.q + d.c + min d.c d.r) =
      (d.b + d.q) - (d.a + d.p + 3 * d.c + d.r) := by
  rcases hd with ⟨_, _, _, _, _, _, _, _, _, hsum⟩
  unfold score1III
  linarith

/-! ## The three necessity squeezes (7.4)--(7.16) -/

/-- Cell I: the score caps force the `a=0` master face, equations
(7.4)--(7.5). -/
theorem cellI_necessity (d : SortedData) (hd : Admissible d) (hcell : CellI d)
    (hscore0 : score0I_II d ≤ 1 / 2) (hparallel : parallelScore d ≤ 1 / 2) :
    d.a = 0 ∧ d.p = d.q ∧ d.r = d.b + d.c ∧
      d.p = 1 / 4 ∧ d.q = 1 / 4 ∧ d.r = 1 / 4 ∧ d.b + d.c = 1 / 4 := by
  have hid := cellI_score_identity d hd
  rcases hd with ⟨ha, hb, hc, hp, hq, hr, hcb, hrq, hqp, hsum⟩
  rcases hcell with ⟨hrbc, _⟩
  unfold score0I_II at hid hscore0
  unfold parallelScore at hparallel
  have ha0 : d.a = 0 := by linarith
  have hpq : d.p = d.q := by linarith
  have hrbc_eq : d.r = d.b + d.c := by linarith
  have hpquarter : d.p = 1 / 4 := by linarith
  have hqquarter : d.q = 1 / 4 := by linarith
  have hrquarter : d.r = 1 / 4 := by linarith
  have hbcquarter : d.b + d.c = 1 / 4 := by linarith
  exact ⟨ha0, hpq, hrbc_eq, hpquarter, hqquarter, hrquarter, hbcquarter⟩

/-- Cell II: the fallback subtraction forces equality in `Q₀`, then all
three parallel lengths equal `1/4`, equations (7.7)--(7.8). -/
theorem cellII_necessity (d : SortedData) (hd : Admissible d) (_hcell : CellII d)
    (hscore0 : score0I_II d ≤ 1 / 2) (hparallel : parallelScore d ≤ 1 / 2) :
    score0I_II d = 1 / 2 ∧ d.q + d.r = 1 / 2 ∧
      d.p = 1 / 4 ∧ d.q = 1 / 4 ∧ d.r = 1 / 4 ∧
      d.a + d.b + d.c = 1 / 4 := by
  have hfb := cellII_fallback_identity d hd
  rcases hd with ⟨ha, hb, hc, hp, hq, hr, hcb, hrq, hqp, hsum⟩
  simp only [parallelScore, score0I_II] at hfb hscore0 hparallel ⊢
  have hscore0eq : d.a + d.p + d.b + d.c = 1 / 2 := by
    linarith
  have hqrsum : d.q + d.r = 1 / 2 := by
    linarith
  have hpquarter : d.p = 1 / 4 := by
    linarith
  have hqquarter : d.q = 1 / 4 := by
    linarith
  have hrquarter : d.r = 1 / 4 := by
    linarith
  have habcquarter : d.a + d.b + d.c = 1 / 4 := by
    linarith
  exact ⟨hscore0eq, hqrsum, hpquarter, hqquarter, hrquarter, habcquarter⟩

/-- Cell III: the two fallback score caps force exactly the sorted whisker,
recording the intermediate equations (7.11)--(7.15) and final (7.16).

The hypothesis on `loopLongSpokeScoreIII` is the pre-`c=0` score bound.  Once
the conclusion gives `c=0`, it specializes literally to (7.15). -/
theorem cellIII_necessity (d : SortedData) (hd : Admissible d) (_hcell : CellIII d)
    (hscore0 : score0III d ≤ 1 / 2) (hscore1 : score1III d ≤ 1 / 2)
    (hparallel : parallelScore d ≤ 1 / 2)
    (hloopSpoke : loopLongSpokeScoreIII d ≤ 1 / 2) :
    score0III d = 1 / 2 ∧
      d.b + d.q = d.a + d.p + 3 * d.c + d.r ∧
      d.p = d.q ∧ d.c = 0 ∧
      d.a + d.p + d.r = 1 / 2 ∧ d.b + d.p = 1 / 2 ∧
      d.b = 1 / 4 ∧ d.p = 1 / 4 ∧ d.q = 1 / 4 ∧ d.a + d.r = 1 / 4 := by
  have hfb := cellIII_fallback_identity d hd
  rcases hd with ⟨ha, hb, hc, hp, hq, hr, hcb, hrq, hqp, hsum⟩
  simp only [score0III, score1III, parallelScore, loopLongSpokeScoreIII] at hfb hscore0 hscore1 hparallel hloopSpoke
  have hmin : 0 ≤ min d.c d.r := le_min hc hr
  have hbridge : d.b + d.q ≤ d.a + d.p + 3 * d.c + d.r := by
    linarith
  have hscore0eq_raw : d.a + d.p + 2 * d.c + d.r = 1 / 2 := by
    linarith
  have hbridgeEq : d.b + d.q = d.a + d.p + 3 * d.c + d.r := by
    linarith
  have hgapzero : d.p - d.q + d.c + min d.c d.r = 0 := by
    linarith
  have hpq : d.p = d.q := by
    linarith
  have hc0 : d.c = 0 := by
    linarith
  have hapr : d.a + d.p + d.r = 1 / 2 := by
    linarith
  have hbp : d.b + d.p = 1 / 2 := by
    linarith
  have hbquarter : d.b = 1 / 4 := by
    linarith
  have hpquarter : d.p = 1 / 4 := by
    linarith
  have hqquarter : d.q = 1 / 4 := by
    linarith
  have harquarter : d.a + d.r = 1 / 4 := by
    linarith
  have hscore0eq : score0III d = 1 / 2 := by
    simpa only [score0III] using hscore0eq_raw
  exact ⟨hscore0eq, hbridgeEq, hpq, hc0, hapr, hbp, hbquarter,
    hpquarter, hqquarter, harquarter⟩

/-! ## Nontriviality witnesses (house trap 2) -/

/-- An equality datum on the cell-I boundary (`a=0` master face). -/
def cellIWitness : SortedData where
  a := 0
  b := 1 / 8
  c := 1 / 8
  p := 1 / 4
  q := 1 / 4
  r := 1 / 4

example :
    Admissible cellIWitness ∧ CellI cellIWitness ∧
      score0I_II cellIWitness ≤ 1 / 2 ∧ parallelScore cellIWitness ≤ 1 / 2 := by
  norm_num [Admissible, CellI, score0I_II, parallelScore, cellIWitness]

/-- A strict cell-II master datum. -/
def cellIIWitness : SortedData where
  a := 1 / 4
  b := 0
  c := 0
  p := 1 / 4
  q := 1 / 4
  r := 1 / 4

example :
    Admissible cellIIWitness ∧ CellII cellIIWitness ∧
      score0I_II cellIIWitness ≤ 1 / 2 ∧ parallelScore cellIIWitness ≤ 1 / 2 := by
  norm_num [Admissible, CellII, score0I_II, parallelScore, cellIIWitness]

/-- A strict cell-III whisker datum with both loop and short parallel edge
positive. -/
def cellIIIWitness : SortedData where
  a := 1 / 8
  b := 1 / 4
  c := 0
  p := 1 / 4
  q := 1 / 4
  r := 1 / 8

example :
    Admissible cellIIIWitness ∧ CellIII cellIIIWitness ∧
      score0III cellIIIWitness ≤ 1 / 2 ∧ score1III cellIIIWitness ≤ 1 / 2 ∧
      parallelScore cellIIIWitness ≤ 1 / 2 ∧
      loopLongSpokeScoreIII cellIIIWitness ≤ 1 / 2 := by
  norm_num [Admissible, CellIII, score0III, score1III, parallelScore,
    loopLongSpokeScoreIII, cellIIIWitness]

#print axioms cellI_necessity
#print axioms cellII_necessity
#print axioms cellIII_necessity

end

end MathLab.P6.EQ3T2Algebra
