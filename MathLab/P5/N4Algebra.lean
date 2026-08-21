/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import Mathlib

/-!
# P5 / B68 — scalar algebra on the positive `N4` corner domain

This file is the statement-first formalization of the denominator-positive
algebraic certificate in equations (5.3)--(5.9) of
`workspace/2026-08-18-P5-N4-proof.md`.

Its scope is deliberately smaller than B68.  It does **not** define the unit
square, the eight half-planes, the canonical octagon, area, mixed area, or the
geometric live-chamber clauses.  The inputs are the twelve scalar corner
coordinates `(t_j, R_j, L_j)` on the larger positive corner domain

`R_j + L_j + 2 t_j = 1`, with every coordinate strictly positive.

On that domain, `rationalDeficit` is the rational continuation of the
geometric deficit appearing in (4.6).  It agrees with the actual geometric
deficit only after the separate geometric part of B68 has supplied the live
canonical-octagon interpretation.  No such geometric conclusion is asserted
here.

The statement-auditor passed this algebraic scope with an intentional delta:
it is the scalar subcertificate, not full geometric B68.  All declarations
below now have kernel-checked proofs; a final statement re-audit is still
required before the scoped result can be called `FORMALIZED+`.
-/

namespace MathLab.P5.N4Algebra

noncomputable section

/-- The scalar corner data.  Lower-case fields `rj` and `lj` encode the
informal coordinates `R_j` and `L_j`. -/
structure CornerData where
  t0 : ℝ
  t1 : ℝ
  t2 : ℝ
  t3 : ℝ
  r0 : ℝ
  r1 : ℝ
  r2 : ℝ
  r3 : ℝ
  l0 : ℝ
  l1 : ℝ
  l2 : ℝ
  l3 : ℝ

/-- The positive corner domain used by the rational argument: all twelve
corner coordinates are positive and the four affine relations (2.2) hold. -/
def PositiveCornerDomain (d : CornerData) : Prop :=
  0 < d.t0 ∧ 0 < d.t1 ∧ 0 < d.t2 ∧ 0 < d.t3 ∧
  0 < d.r0 ∧ 0 < d.r1 ∧ 0 < d.r2 ∧ 0 < d.r3 ∧
  0 < d.l0 ∧ 0 < d.l1 ∧ 0 < d.l2 ∧ 0 < d.l3 ∧
  d.r0 + d.l0 + 2 * d.t0 = 1 ∧
  d.r1 + d.l1 + 2 * d.t1 = 1 ∧
  d.r2 + d.l2 + 2 * d.t2 = 1 ∧
  d.r3 + d.l3 + 2 * d.t3 = 1

/-! ## Definitions from (2.4), (4.1), and (5.1)--(5.2) -/

def h0 (d : CornerData) : ℝ := d.r0 * d.l1 + d.t0 * d.l1 + d.t1 * d.r0
def h1 (d : CornerData) : ℝ := d.r1 * d.l2 + d.t1 * d.l2 + d.t2 * d.r1
def h2 (d : CornerData) : ℝ := d.r2 * d.l3 + d.t2 * d.l3 + d.t3 * d.r2
def h3 (d : CornerData) : ℝ := d.r3 * d.l0 + d.t3 * d.l0 + d.t0 * d.r3

def w0 (d : CornerData) : ℝ := d.t0 + d.t1
def w1 (d : CornerData) : ℝ := d.t1 + d.t2
def w2 (d : CornerData) : ℝ := d.t2 + d.t3
def w3 (d : CornerData) : ℝ := d.t3 + d.t0

def p0 (d : CornerData) : ℝ := d.t0 * d.r0 + d.t1 * d.l1
def p1 (d : CornerData) : ℝ := d.t1 * d.r1 + d.t2 * d.l2
def p2 (d : CornerData) : ℝ := d.t2 * d.r2 + d.t3 * d.l3
def p3 (d : CornerData) : ℝ := d.t3 * d.r3 + d.t0 * d.l0

def gamma0 (d : CornerData) : ℝ := p0 d + (w0 d) ^ 2
def gamma1 (d : CornerData) : ℝ := p1 d + (w1 d) ^ 2
def gamma2 (d : CornerData) : ℝ := p2 d + (w2 d) ^ 2
def gamma3 (d : CornerData) : ℝ := p3 d + (w3 d) ^ 2

def evenDepth (d : CornerData) : ℝ := d.t0 + d.t2
def oddDepth (d : CornerData) : ℝ := d.t1 + d.t3
def totalDepth (d : CornerData) : ℝ := evenDepth d + oddDepth d

def sumGamma (d : CornerData) : ℝ :=
  gamma0 d + gamma1 d + gamma2 d + gamma3 d

def harmonicQ (d : CornerData) : ℝ :=
  d.r0 * d.l1 / h0 d + d.r1 * d.l2 / h1 d +
    d.r2 * d.l3 / h2 d + d.r3 * d.l0 / h3 d

/-- The scalar `v_4=(2-T)/2`.  In this file it is only an abbreviation; no
mixed-area interpretation is asserted. -/
def scalarV (d : CornerData) : ℝ := (2 - totalDepth d) / 2

/-- The rational expression in the first form of (4.6).  Outside the geometric
live chamber it is a rational continuation, not an area deficit. -/
def rationalDeficit (d : CornerData) : ℝ :=
  2 * scalarV d - (2 - scalarV d) / 2 * harmonicQ d

/-- The six-square sum in the right side of Cauchy's identity (5.6), before
the outer factor `1 / S`. -/
def cauchySquares (d : CornerData) : ℝ :=
  (w0 d * gamma1 d - w1 d * gamma0 d) ^ 2 / (gamma0 d * gamma1 d) +
  (w0 d * gamma2 d - w2 d * gamma0 d) ^ 2 / (gamma0 d * gamma2 d) +
  (w0 d * gamma3 d - w3 d * gamma0 d) ^ 2 / (gamma0 d * gamma3 d) +
  (w1 d * gamma2 d - w2 d * gamma1 d) ^ 2 / (gamma1 d * gamma2 d) +
  (w1 d * gamma3 d - w3 d * gamma1 d) ^ 2 / (gamma1 d * gamma3 d) +
  (w2 d * gamma3 d - w3 d * gamma2 d) ^ 2 / (gamma2 d * gamma3 d)

/-- The four local tangent-square terms in (5.7), before their coefficient in
(5.9). -/
def tangentSquares (d : CornerData) : ℝ :=
  d.t0 * d.t1 * (d.r0 - d.l1) ^ 2 / (gamma0 d * h0 d) +
  d.t1 * d.t2 * (d.r1 - d.l2) ^ 2 / (gamma1 d * h1 d) +
  d.t2 * d.t3 * (d.r2 - d.l3) ^ 2 / (gamma2 d * h2 d) +
  d.t3 * d.t0 * (d.r3 - d.l0) ^ 2 / (gamma3 d * h3 d)

/-- The complete positive rational remainder on the right side of (5.9). -/
def rationalRemainder (d : CornerData) : ℝ :=
  totalDepth d * (evenDepth d - oddDepth d) ^ 2 / sumGamma d +
  (totalDepth d + 2) / (4 * sumGamma d) * cauchySquares d +
  (totalDepth d + 2) / 4 * tangentSquares d

/-- The exact scalar zero conditions (6.1).  The last three equations are a
chain expressing equality of all four ratios `Gamma_j / w_j`. -/
def EqualityCondition (d : CornerData) : Prop :=
  evenDepth d = oddDepth d ∧
  d.r0 = d.l1 ∧ d.r1 = d.l2 ∧ d.r2 = d.l3 ∧ d.r3 = d.l0 ∧
  gamma0 d / w0 d = gamma1 d / w1 d ∧
  gamma1 d / w1 d = gamma2 d / w2 d ∧
  gamma2 d / w2 d = gamma3 d / w3 d

/-! ## Lemma decomposition -/

/-- All denominators used in (5.3)--(5.9), and the elementary depth factors,
are strictly positive on the positive corner domain. -/
theorem denominators_positive (d : CornerData) (hd : PositiveCornerDomain d) :
    0 < w0 d ∧ 0 < w1 d ∧ 0 < w2 d ∧ 0 < w3 d ∧
    0 < h0 d ∧ 0 < h1 d ∧ 0 < h2 d ∧ 0 < h3 d ∧
    0 < gamma0 d ∧ 0 < gamma1 d ∧ 0 < gamma2 d ∧ 0 < gamma3 d ∧
    0 < sumGamma d ∧ 0 < totalDepth d ∧ totalDepth d < 2 ∧
    0 < totalDepth d + 2 ∧ 0 < 2 - scalarV d := by
  rcases hd with
    ⟨ht0, ht1, ht2, ht3, hr0, hr1, hr2, hr3, hl0, hl1, hl2, hl3,
      ha0, ha1, ha2, ha3⟩
  have hw0 : 0 < w0 d := by unfold w0; positivity
  have hw1 : 0 < w1 d := by unfold w1; positivity
  have hw2 : 0 < w2 d := by unfold w2; positivity
  have hw3 : 0 < w3 d := by unfold w3; positivity
  have hh0 : 0 < h0 d := by unfold h0; positivity
  have hh1 : 0 < h1 d := by unfold h1; positivity
  have hh2 : 0 < h2 d := by unfold h2; positivity
  have hh3 : 0 < h3 d := by unfold h3; positivity
  have hp0 : 0 < p0 d := by unfold p0; positivity
  have hp1 : 0 < p1 d := by unfold p1; positivity
  have hp2 : 0 < p2 d := by unfold p2; positivity
  have hp3 : 0 < p3 d := by unfold p3; positivity
  have hg0 : 0 < gamma0 d := by unfold gamma0; positivity
  have hg1 : 0 < gamma1 d := by unfold gamma1; positivity
  have hg2 : 0 < gamma2 d := by unfold gamma2; positivity
  have hg3 : 0 < gamma3 d := by unfold gamma3; positivity
  have hS : 0 < sumGamma d := by unfold sumGamma; positivity
  have hT : 0 < totalDepth d := by
    unfold totalDepth evenDepth oddDepth
    positivity
  have ht0half : d.t0 < 1 / 2 := by nlinarith [ha0]
  have ht1half : d.t1 < 1 / 2 := by nlinarith [ha1]
  have ht2half : d.t2 < 1 / 2 := by nlinarith [ha2]
  have ht3half : d.t3 < 1 / 2 := by nlinarith [ha3]
  have hTlt : totalDepth d < 2 := by
    unfold totalDepth evenDepth oddDepth
    nlinarith
  have hTplus : 0 < totalDepth d + 2 := by nlinarith
  have hvden : 0 < 2 - scalarV d := by
    unfold scalarV
    nlinarith
  exact ⟨hw0, hw1, hw2, hw3, hh0, hh1, hh2, hh3, hg0, hg1, hg2, hg3,
    hS, hT, hTlt, hTplus, hvden⟩

/-- Equation (5.3): `S = T + 2 E O`. -/
theorem sumGamma_identity (d : CornerData) (hd : PositiveCornerDomain d) :
    sumGamma d = totalDepth d + 2 * evenDepth d * oddDepth d := by
  rcases hd with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, ha0, ha1, ha2, ha3⟩
  unfold sumGamma gamma0 gamma1 gamma2 gamma3 p0 p1 p2 p3
    w0 w1 w2 w3 totalDepth evenDepth oddDepth
  linear_combination d.t0 * ha0 + d.t1 * ha1 + d.t2 * ha2 + d.t3 * ha3

/-- The four instances of the local tangent identity (5.4). -/
theorem local_tangent_identities (d : CornerData) (hd : PositiveCornerDomain d) :
    p0 d / gamma0 d - d.r0 * d.l1 / h0 d =
        d.t0 * d.t1 * (d.r0 - d.l1) ^ 2 / (gamma0 d * h0 d) ∧
    p1 d / gamma1 d - d.r1 * d.l2 / h1 d =
        d.t1 * d.t2 * (d.r1 - d.l2) ^ 2 / (gamma1 d * h1 d) ∧
    p2 d / gamma2 d - d.r2 * d.l3 / h2 d =
        d.t2 * d.t3 * (d.r2 - d.l3) ^ 2 / (gamma2 d * h2 d) ∧
    p3 d / gamma3 d - d.r3 * d.l0 / h3 d =
        d.t3 * d.t0 * (d.r3 - d.l0) ^ 2 / (gamma3 d * h3 d) := by
  rcases denominators_positive d hd with
    ⟨_, _, _, _, hh0, hh1, hh2, hh3, hg0, hg1, hg2, hg3, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [ne_of_gt hh0, ne_of_gt hg0]
    simp only [p0, gamma0, w0, h0]
    ring
  · field_simp [ne_of_gt hh1, ne_of_gt hg1]
    simp only [p1, gamma1, w1, h1]
    ring
  · field_simp [ne_of_gt hh2, ne_of_gt hg2]
    simp only [p2, gamma2, w2, h2]
    ring
  · field_simp [ne_of_gt hh3, ne_of_gt hg3]
    simp only [p3, gamma3, w3, h3]
    ring

/-- The four-term Cauchy remainder (5.6). -/
theorem cauchy_remainder_identity (d : CornerData) (hd : PositiveCornerDomain d) :
    (w0 d) ^ 2 / gamma0 d + (w1 d) ^ 2 / gamma1 d +
        (w2 d) ^ 2 / gamma2 d + (w3 d) ^ 2 / gamma3 d -
          (w0 d + w1 d + w2 d + w3 d) ^ 2 / sumGamma d =
      1 / sumGamma d * cauchySquares d := by
  rcases denominators_positive d hd with
    ⟨_, _, _, _, _, _, _, _, hg0, hg1, hg2, hg3, hS, _⟩
  unfold cauchySquares sumGamma
  field_simp [ne_of_gt hg0, ne_of_gt hg1, ne_of_gt hg2,
    ne_of_gt hg3, ne_of_gt hS]
  ring

/-- Equation (5.7), assembled from the local and Cauchy remainders. -/
theorem harmonicQ_decomposition (d : CornerData) (hd : PositiveCornerDomain d) :
    harmonicQ d =
      4 - 4 * (totalDepth d) ^ 2 / sumGamma d -
        1 / sumGamma d * cauchySquares d - tangentSquares d := by
  rcases denominators_positive d hd with
    ⟨_, _, _, _, _, _, _, _, hg0, hg1, hg2, hg3, _, _⟩
  rcases local_tangent_identities d hd with ⟨hl0, hl1, hl2, hl3⟩
  have hQ : harmonicQ d =
      p0 d / gamma0 d + p1 d / gamma1 d + p2 d / gamma2 d + p3 d / gamma3 d -
        tangentSquares d := by
    unfold harmonicQ tangentSquares
    linarith
  have hp0 : p0 d / gamma0 d = 1 - (w0 d) ^ 2 / gamma0 d := by
    field_simp [ne_of_gt hg0]
    simp only [gamma0]
    ring
  have hp1 : p1 d / gamma1 d = 1 - (w1 d) ^ 2 / gamma1 d := by
    field_simp [ne_of_gt hg1]
    simp only [gamma1]
    ring
  have hp2 : p2 d / gamma2 d = 1 - (w2 d) ^ 2 / gamma2 d := by
    field_simp [ne_of_gt hg2]
    simp only [gamma2]
    ring
  have hp3 : p3 d / gamma3 d = 1 - (w3 d) ^ 2 / gamma3 d := by
    field_simp [ne_of_gt hg3]
    simp only [gamma3]
    ring
  have hP :
      p0 d / gamma0 d + p1 d / gamma1 d + p2 d / gamma2 d + p3 d / gamma3 d =
        4 - ((w0 d) ^ 2 / gamma0 d + (w1 d) ^ 2 / gamma1 d +
          (w2 d) ^ 2 / gamma2 d + (w3 d) ^ 2 / gamma3 d) := by
    linarith
  have hsumw : w0 d + w1 d + w2 d + w3 d = 2 * totalDepth d := by
    unfold w0 w1 w2 w3 totalDepth evenDepth oddDepth
    ring
  have hc := cauchy_remainder_identity d hd
  rw [hsumw] at hc
  have hsq : (2 * totalDepth d) ^ 2 / sumGamma d =
      4 * (totalDepth d) ^ 2 / sumGamma d := by ring
  rw [hsq] at hc
  linarith

/-- The parity comparison (5.8). -/
theorem parity_remainder_identity (d : CornerData) (hd : PositiveCornerDomain d) :
    4 * scalarV d / (2 - scalarV d) -
        (4 - 4 * (totalDepth d) ^ 2 / sumGamma d) =
      4 * totalDepth d * (evenDepth d - oddDepth d) ^ 2 /
        ((totalDepth d + 2) * sumGamma d) := by
  rcases denominators_positive d hd with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hS, _, _, hTplus, hvden⟩
  have hSid := sumGamma_identity d hd
  have hS' : 0 < totalDepth d + 2 * evenDepth d * oddDepth d := by
    rw [← hSid]
    exact hS
  rw [hSid]
  field_simp [ne_of_gt hS', ne_of_gt hTplus, ne_of_gt hvden]
  unfold scalarV totalDepth
  ring

/-- The denominator-positive global identity (5.9), interpreted purely as a
scalar rational identity. -/
theorem global_rational_identity (d : CornerData) (hd : PositiveCornerDomain d) :
    rationalDeficit d = rationalRemainder d := by
  rcases denominators_positive d hd with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hS, _, _, hTplus, hvden⟩
  have hQ := harmonicQ_decomposition d hd
  have hpar := parity_remainder_identity d hd
  have hfactor : rationalDeficit d =
      (2 - scalarV d) / 2 *
        (4 * scalarV d / (2 - scalarV d) - harmonicQ d) := by
    unfold rationalDeficit
    field_simp [ne_of_gt hvden]
    ring
  have hbracket :
      4 * scalarV d / (2 - scalarV d) - harmonicQ d =
        4 * totalDepth d * (evenDepth d - oddDepth d) ^ 2 /
            ((totalDepth d + 2) * sumGamma d) +
          1 / sumGamma d * cauchySquares d + tangentSquares d := by
    rw [hQ]
    linarith
  have hcoef : (2 - scalarV d) / 2 = (totalDepth d + 2) / 4 := by
    unfold scalarV
    ring
  rw [hfactor, hbracket, hcoef]
  unfold rationalRemainder
  field_simp [ne_of_gt hS, ne_of_gt hTplus]

/-- Algebraic nonnegativity of the rational continuation.  This becomes the
geometric B68 inequality only after the separate live-chamber geometry has
identified `rationalDeficit` with the actual area deficit. -/
theorem rationalDeficit_nonnegative (d : CornerData) (hd : PositiveCornerDomain d) :
    0 ≤ rationalDeficit d := by
  rw [global_rational_identity d hd]
  have hden := denominators_positive d hd
  rcases hd with
    ⟨ht0, ht1, ht2, ht3, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hden with
    ⟨_, _, _, _, hh0, hh1, hh2, hh3, hg0, hg1, hg2, hg3, hS, hT, _, hTplus, _⟩
  unfold rationalRemainder cauchySquares tangentSquares
  positivity

/-- A positive denominator introduces no spurious zero into a square quotient. -/
private theorem square_div_eq_zero_iff {x y : ℝ} (hy : 0 < y) :
    x ^ 2 / y = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h' := h
    field_simp [ne_of_gt hy] at h'
    simp only [mul_zero] at h'
    exact sq_eq_zero_iff.mp h'
  · rintro rfl
    norm_num

/-- A strictly positive scalar and denominator introduce no spurious zero
into a weighted square quotient. -/
private theorem pos_mul_square_div_eq_zero_iff {a x y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    a * x ^ 2 / y = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h' := h
    field_simp [ne_of_gt hy] at h'
    simp only [mul_zero] at h'
    have hx2 : x ^ 2 = 0 :=
      (mul_eq_zero.mp h').resolve_left (ne_of_gt ha)
    exact sq_eq_zero_iff.mp hx2
  · rintro rfl
    norm_num

/-- The exact zero locus (6.1) of the scalar rational certificate. -/
theorem rationalDeficit_eq_zero_iff (d : CornerData) (hd : PositiveCornerDomain d) :
    rationalDeficit d = 0 ↔ EqualityCondition d := by
  have hden := denominators_positive d hd
  have hdpos := hd
  rcases hdpos with
    ⟨ht0, ht1, ht2, ht3, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hden with
    ⟨hw0, hw1, hw2, hw3, hh0, hh1, hh2, hh3, hg0, hg1, hg2, hg3,
      hS, hT, _, hTplus, _⟩
  have hcs_nonneg : 0 ≤ cauchySquares d := by
    unfold cauchySquares
    positivity
  have htan_nonneg : 0 ≤ tangentSquares d := by
    unfold tangentSquares
    positivity
  constructor
  · intro hzero
    have hrem : rationalRemainder d = 0 := by
      rw [← global_rational_identity d hd]
      exact hzero
    let parityTerm : ℝ :=
      totalDepth d * (evenDepth d - oddDepth d) ^ 2 / sumGamma d
    let cauchyTerm : ℝ :=
      (totalDepth d + 2) / (4 * sumGamma d) * cauchySquares d
    let tangentTerm : ℝ :=
      (totalDepth d + 2) / 4 * tangentSquares d
    have hsum : parityTerm + cauchyTerm + tangentTerm = 0 := by
      simpa [parityTerm, cauchyTerm, tangentTerm, rationalRemainder] using hrem
    have hpar_nonneg : 0 ≤ parityTerm := by
      dsimp [parityTerm]
      positivity
    have hcauch_nonneg : 0 ≤ cauchyTerm := by
      dsimp [cauchyTerm]
      positivity
    have htanTerm_nonneg : 0 ≤ tangentTerm := by
      dsimp [tangentTerm]
      positivity
    have hpar0 : parityTerm = 0 := by
      linarith only [hsum, hpar_nonneg, hcauch_nonneg, htanTerm_nonneg]
    have hcauch0 : cauchyTerm = 0 := by
      linarith only [hsum, hpar_nonneg, hcauch_nonneg, htanTerm_nonneg]
    have htanTerm0 : tangentTerm = 0 := by
      linarith only [hsum, hpar_nonneg, hcauch_nonneg, htanTerm_nonneg]
    have hEO : evenDepth d = oddDepth d := by
      have h' : totalDepth d * (evenDepth d - oddDepth d) ^ 2 / sumGamma d = 0 := by
        simpa [parityTerm] using hpar0
      field_simp [ne_of_gt hS] at h'
      simp only [mul_zero] at h'
      have hsq : (evenDepth d - oddDepth d) ^ 2 = 0 :=
        (mul_eq_zero.mp h').resolve_left (ne_of_gt hT)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hcs0 : cauchySquares d = 0 := by
      have h' := hcauch0
      dsimp [cauchyTerm] at h'
      have hcoef : 0 < (totalDepth d + 2) / (4 * sumGamma d) := by positivity
      exact (mul_eq_zero.mp h').resolve_left (ne_of_gt hcoef)
    have htan0 : tangentSquares d = 0 := by
      have h' := htanTerm0
      dsimp [tangentTerm] at h'
      have hcoef : 0 < (totalDepth d + 2) / 4 := by positivity
      exact (mul_eq_zero.mp h').resolve_left (ne_of_gt hcoef)
    have htq0 : 0 ≤
        d.t0 * d.t1 * (d.r0 - d.l1) ^ 2 / (gamma0 d * h0 d) := by positivity
    have htq1 : 0 ≤
        d.t1 * d.t2 * (d.r1 - d.l2) ^ 2 / (gamma1 d * h1 d) := by positivity
    have htq2 : 0 ≤
        d.t2 * d.t3 * (d.r2 - d.l3) ^ 2 / (gamma2 d * h2 d) := by positivity
    have htq3 : 0 ≤
        d.t3 * d.t0 * (d.r3 - d.l0) ^ 2 / (gamma3 d * h3 d) := by positivity
    unfold tangentSquares at htan0
    have htq0z :
        d.t0 * d.t1 * (d.r0 - d.l1) ^ 2 / (gamma0 d * h0 d) = 0 := by
      linarith only [htan0, htq0, htq1, htq2, htq3]
    have htq1z :
        d.t1 * d.t2 * (d.r1 - d.l2) ^ 2 / (gamma1 d * h1 d) = 0 := by
      linarith only [htan0, htq0, htq1, htq2, htq3]
    have htq2z :
        d.t2 * d.t3 * (d.r2 - d.l3) ^ 2 / (gamma2 d * h2 d) = 0 := by
      linarith only [htan0, htq0, htq1, htq2, htq3]
    have htq3z :
        d.t3 * d.t0 * (d.r3 - d.l0) ^ 2 / (gamma3 d * h3 d) = 0 := by
      linarith only [htan0, htq0, htq1, htq2, htq3]
    have hr0l1 : d.r0 = d.l1 := sub_eq_zero.mp <|
      (pos_mul_square_div_eq_zero_iff (mul_pos ht0 ht1) (mul_pos hg0 hh0)).mp htq0z
    have hr1l2 : d.r1 = d.l2 := sub_eq_zero.mp <|
      (pos_mul_square_div_eq_zero_iff (mul_pos ht1 ht2) (mul_pos hg1 hh1)).mp htq1z
    have hr2l3 : d.r2 = d.l3 := sub_eq_zero.mp <|
      (pos_mul_square_div_eq_zero_iff (mul_pos ht2 ht3) (mul_pos hg2 hh2)).mp htq2z
    have hr3l0 : d.r3 = d.l0 := sub_eq_zero.mp <|
      (pos_mul_square_div_eq_zero_iff (mul_pos ht3 ht0) (mul_pos hg3 hh3)).mp htq3z
    have hc01 : 0 ≤
        (w0 d * gamma1 d - w1 d * gamma0 d) ^ 2 / (gamma0 d * gamma1 d) := by
      positivity
    have hc02 : 0 ≤
        (w0 d * gamma2 d - w2 d * gamma0 d) ^ 2 / (gamma0 d * gamma2 d) := by
      positivity
    have hc03 : 0 ≤
        (w0 d * gamma3 d - w3 d * gamma0 d) ^ 2 / (gamma0 d * gamma3 d) := by
      positivity
    have hc12 : 0 ≤
        (w1 d * gamma2 d - w2 d * gamma1 d) ^ 2 / (gamma1 d * gamma2 d) := by
      positivity
    have hc13 : 0 ≤
        (w1 d * gamma3 d - w3 d * gamma1 d) ^ 2 / (gamma1 d * gamma3 d) := by
      positivity
    have hc23 : 0 ≤
        (w2 d * gamma3 d - w3 d * gamma2 d) ^ 2 / (gamma2 d * gamma3 d) := by
      positivity
    unfold cauchySquares at hcs0
    have hc01z :
        (w0 d * gamma1 d - w1 d * gamma0 d) ^ 2 / (gamma0 d * gamma1 d) = 0 := by
      linarith only [hcs0, hc01, hc02, hc03, hc12, hc13, hc23]
    have hc12z :
        (w1 d * gamma2 d - w2 d * gamma1 d) ^ 2 / (gamma1 d * gamma2 d) = 0 := by
      linarith only [hcs0, hc01, hc02, hc03, hc12, hc13, hc23]
    have hc23z :
        (w2 d * gamma3 d - w3 d * gamma2 d) ^ 2 / (gamma2 d * gamma3 d) = 0 := by
      linarith only [hcs0, hc01, hc02, hc03, hc12, hc13, hc23]
    have hcross01 : w0 d * gamma1 d - w1 d * gamma0 d = 0 :=
      (square_div_eq_zero_iff (mul_pos hg0 hg1)).mp hc01z
    have hcross12 : w1 d * gamma2 d - w2 d * gamma1 d = 0 :=
      (square_div_eq_zero_iff (mul_pos hg1 hg2)).mp hc12z
    have hcross23 : w2 d * gamma3 d - w3 d * gamma2 d = 0 :=
      (square_div_eq_zero_iff (mul_pos hg2 hg3)).mp hc23z
    have hratio01 : gamma0 d / w0 d = gamma1 d / w1 d := by
      field_simp [ne_of_gt hw0, ne_of_gt hw1]
      linarith only [hcross01]
    have hratio12 : gamma1 d / w1 d = gamma2 d / w2 d := by
      field_simp [ne_of_gt hw1, ne_of_gt hw2]
      linarith only [hcross12]
    have hratio23 : gamma2 d / w2 d = gamma3 d / w3 d := by
      field_simp [ne_of_gt hw2, ne_of_gt hw3]
      linarith only [hcross23]
    exact ⟨hEO, hr0l1, hr1l2, hr2l3, hr3l0, hratio01, hratio12, hratio23⟩
  · intro heq
    rcases heq with
      ⟨hEO, hr0l1, hr1l2, hr2l3, hr3l0, hratio01, hratio12, hratio23⟩
    have hratio02 := hratio01.trans hratio12
    have hratio03 := hratio02.trans hratio23
    have hratio13 := hratio12.trans hratio23
    have hcross01 : w0 d * gamma1 d - w1 d * gamma0 d = 0 := by
      have h := hratio01
      field_simp [ne_of_gt hw0, ne_of_gt hw1] at h
      linarith only [h]
    have hcross02 : w0 d * gamma2 d - w2 d * gamma0 d = 0 := by
      have h := hratio02
      field_simp [ne_of_gt hw0, ne_of_gt hw2] at h
      linarith only [h]
    have hcross03 : w0 d * gamma3 d - w3 d * gamma0 d = 0 := by
      have h := hratio03
      field_simp [ne_of_gt hw0, ne_of_gt hw3] at h
      linarith only [h]
    have hcross12 : w1 d * gamma2 d - w2 d * gamma1 d = 0 := by
      have h := hratio12
      field_simp [ne_of_gt hw1, ne_of_gt hw2] at h
      linarith only [h]
    have hcross13 : w1 d * gamma3 d - w3 d * gamma1 d = 0 := by
      have h := hratio13
      field_simp [ne_of_gt hw1, ne_of_gt hw3] at h
      linarith only [h]
    have hcross23 : w2 d * gamma3 d - w3 d * gamma2 d = 0 := by
      have h := hratio23
      field_simp [ne_of_gt hw2, ne_of_gt hw3] at h
      linarith only [h]
    rw [global_rational_identity d hd]
    unfold rationalRemainder cauchySquares tangentSquares
    rw [hEO, hcross01, hcross02, hcross03, hcross12, hcross13, hcross23,
      hr0l1, hr1l2, hr2l3, hr3l0]
    norm_num

/-! ## Nontriviality witness (house trap 2) -/

/-- A strictly positive symmetric corner datum. -/
def symmetricQuarter : CornerData where
  t0 := 1 / 4
  t1 := 1 / 4
  t2 := 1 / 4
  t3 := 1 / 4
  r0 := 1 / 4
  r1 := 1 / 4
  r2 := 1 / 4
  r3 := 1 / 4
  l0 := 1 / 4
  l1 := 1 / 4
  l2 := 1 / 4
  l3 := 1 / 4

/-- The positive corner hypotheses are simultaneously inhabited away from
every zero denominator. -/
example : PositiveCornerDomain symmetricQuarter := by
  norm_num [PositiveCornerDomain, symmetricQuarter]

/-! ## Axiom report -/

#print axioms global_rational_identity
#print axioms rationalDeficit_nonnegative
#print axioms rationalDeficit_eq_zero_iff

end

end MathLab.P5.N4Algebra
